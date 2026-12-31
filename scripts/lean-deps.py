#!/usr/bin/env python3
"""The repository's Lean modules that Lean files import, built before the files are checked.

    python3 -B scripts/lean-deps.py [--build] FILE_OR_DIR...
    python3 -B scripts/lean-deps.py --all
    python3 -B scripts/lean-deps.py --importers MODULE...
    python3 -B scripts/lean-deps.py --files
    python3 -B scripts/lean-deps.py --elaborate [--jobs N] [--mem-mib M]
    python3 -B scripts/lean-deps.py --precompiled check|write
    python3 -B scripts/lean-deps.py --runtime-root check
    python3 -B scripts/lean-deps.py --prune-orphans
    python3 -B scripts/lean-deps.py --lean [LEAN-OPTION...] FILE.lean [ARG...]

Prints the imports of the given `.lean` files (a directory: every `.lean` file below it) that are
modules of this package's libraries (`lakefile.toml`; `import ZigLean.Sep.Fsym.Auto` with
`ZigLean/Sep/Fsym/Auto.lean` present), one per line, sorted. Imports of other modules (Lean's own,
a fixture's own modules, generated files under a check's work directory) are left out. `--build`
runs `lake build` on them instead (nothing if there are none). `--all` prints every target of the
full build (`all_targets`; scripts/full-build.sh builds them).

`--files` prints the standalone Lean files (`standalone_files`): every tracked `.lean` file outside
the libraries' directories whose imports are Lean's own or modules of this package. `lake env lean
FILE` elaborates each of them with no extra setup (the strength logs, the proof-client fixtures,
the tutorials), so the build alone does not cover them. `--elaborate` does (scripts/full-build.sh
runs it): it elaborates every one, in parallel, with the native code a Lake build of it would load
(`native_options`: precompiled `fsym`), and fails when a file that should check does not,
when a file listed under `reject` in `assurance/lean-files.json` (a negative control: a false
theorem Lean must refuse) checks after all, or when a tracked file imports a library module that
does not exist (a renamed or split module). A negative control that imports its fixture's modules is
listed there too, with the errors that scripts/theorem_universe.py audit requires. A result is remembered under the key of the file, its
library imports' sources (transitively), the toolchain and the lakefile (`$AIR2LEAN_CAS_DIR/
lean-files/`, else `.lake/lean-files/`), so only files whose inputs changed are elaborated again.
A file with imports of a fixture's own modules is elaborated by the check of that fixture.
A package's `lakefile.lean` is no standalone file: only Lake elaborates its DSL, when it loads the
package.

`--precompiled check|write` checks (or writes) the `globs` of each library `<P>Deps` of
`lakefile.toml`: the modules that the precompiled library P's modules import, transitively
(`precompiled_deps`; docs/build-cache.md#precompiled-fsym).

`--runtime-root check` reads `assurance/runtime-root.json`: the runtime root (the module generated
code imports) and the translator, each with its theory floor. A module is proof-only when its import
closure contains a floor module; the check fails, with the import chain, when a root's closure
reaches one. The mutation script builds the roots as they are (docs/ci.md#runtime-root).

`--prune-orphans` deletes, in every tracked Lake package (`lakefile.toml`), the compiled outputs of
modules that have no source there any more (`orphan_outputs`), and prints them;
scripts/full-build.sh runs it first.

`--lean ARGS` is `lake env $LEAN ARGS` (LEAN: a build guard's Lean, else `lean`) with the native
code a Lake build of the first `.lean` argument would load (`native_options`), for a check script's
`lean_cmd`: the library modules among the file's imports decide it, so a file that reaches `fsym`
only through a module of the check's own work directory still runs it interpreted (the same terms,
slower). With `--run` it adds nothing: the file's code is evaluated by the interpreter as before.

A check that runs `lake env lean` on test files builds their imports first with `--build`: the
modules are derived from the files, so the list cannot drift, and a stale `.olean` (a merge that
changed a library module without a rebuild) is never tested silently.
"""

import hashlib
import importlib.util
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tomllib
from typing import NamedTuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
REGISTRY = ROOT / "assurance" / "lean-files.json"
BUILTIN = {"Init", "Std", "Lean", "Lake"}
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9'!?]*(?:\.[A-Za-z_][A-Za-z_0-9'!?]*)*")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(.+?)\s*$")


def lean_files(args: list[str]) -> list[pathlib.Path]:
    out = []
    for a in args:
        p = pathlib.Path(a)
        out.extend(sorted(f for f in p.rglob("*.lean") if f.is_file()) if p.is_dir() else [p])
    return out


def imports(path: pathlib.Path) -> set[str]:
    return source_imports(path.read_bytes())


def source_imports(source: bytes) -> set[str]:
    mods = set()
    for line in source.decode("utf-8", errors="replace").splitlines():
        if m := IMPORT.match(line):
            mods.update(m.group(1).split())
    return mods


def lib_roots(root: pathlib.Path | None = None, *, strict_sources: bool = False) -> set[str]:
    """Library module roots; strict source selection also overapproximates each glob by its
    first component and rejects unsupported nondefault source directories."""
    root = ROOT if root is None else root
    lake = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    if strict_sources:
        for config in [lake, *lake.get('lean_lib', [])]:
            source_dir = config.get('srcDir', '.')
            if not isinstance(source_dir, str) or pathlib.Path(source_dir) != pathlib.Path('.'):
                raise ValueError(f'unsupported Lake srcDir for library source binding: {source_dir!r}')
    roots = set()
    for lib in lake.get("lean_lib", []):
        for r in lib.get("roots", [lib.get("root", lib["name"])]):
            roots.add(r.split(".")[0])
        if strict_sources:
            for glob in lib.get('globs', []):
                top = glob.split('.')[0] if isinstance(glob, str) else ''
                if not top or top in {'*', '+'}:
                    raise ValueError(f'unsupported Lake source glob: {glob!r}')
                roots.add(top)
    return roots


def all_targets() -> list[str]:
    """Every target of the full build: the package's libraries and executables (`lakefile.toml`)
    and every tracked module under a library's directory (ZigLean/, Air2Lean/, Proofs/), whether
    or not a library root imports it; a library with explicit `roots` by those roots."""
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    out = [lib["name"] for lib in lake.get("lean_lib", [])]
    out += [exe["name"] for exe in lake.get("lean_exe", [])]
    dirs = [lib["name"] for lib in lake.get("lean_lib", []) if "roots" not in lib]
    tracked = subprocess.run(["git", "ls-files", "-z", "--", *(f"{d}/*.lean" for d in dirs)],
                             cwd=ROOT, check=True, capture_output=True, text=True).stdout
    out += sorted(f[:-5].replace("/", ".") for f in tracked.split("\0") if f)
    return out


def repo_modules(files: list[pathlib.Path]) -> list[str]:
    mods = set().union(*(imports(f) for f in files))
    roots = lib_roots()
    return sorted(m for m in mods if m.split(".")[0] in roots
                  and (ROOT / (m.replace(".", "/") + ".lean")).is_file())


def module_file(mod: str) -> pathlib.Path:
    return ROOT / (mod.replace(".", "/") + ".lean")


def package_sources(package: pathlib.Path) -> list[pathlib.Path]:
    """The source directories of the Lake package `package` (`lakefile.toml`): the package's
    `srcDir` and, below it, each library's and executable's own."""
    lake = tomllib.loads((package / "lakefile.toml").read_text(encoding="utf-8"))
    base = package / lake.get("srcDir", ".")
    return sorted({base, *(base / target.get("srcDir", ".")
                           for target in [*lake.get("lean_lib", []), *lake.get("lean_exe", [])])})


def has_source(sources: list[pathlib.Path], module: str) -> bool:
    """Whether the module at the relative path `module` (`A/B` for `A.B`) has a source in one of
    `sources` (`package_sources`)."""
    return any((source / (module + ".lean")).is_file() for source in sources)


MODULE_OUTPUTS = {"olean", "ilean", "c", "setup"}  # M.olean, M.ilean, ir/M.c, ir/M.setup.json


def orphan_outputs(package: pathlib.Path) -> list[pathlib.Path]:
    """The files of `package/.lake/build/lib/lean` (oleans, ileans, traces, hashes) and
    `.lake/build/ir` (C code, objects) of modules with no source in `package` (`package_sources`):
    what an older build compiled from a module deleted or renamed since. Lake never removes them,
    nor can it build them again, while `leanchecker` takes its argument as a prefix and checks
    every olean below it (scripts/assumptions.py `checked_modules`), a plain `lean` on LEAN_PATH
    imports them, and a proof receipt refuses them (scripts/proof-receipt.py `compiled`). A
    module's outputs are the files `M.*` beside one of `MODULE_OUTPUTS`; others (a precompiled
    module's `<pkg>_<M>.dylib`, named after no file) are left alone."""
    sources = package_sources(package)
    orphans = []
    for build in (package / ".lake/build/lib/lean", package / ".lake/build/ir"):
        groups: dict[pathlib.Path, list[pathlib.Path]] = {}
        for path in build.rglob("*") if build.is_dir() else []:
            if path.is_file() and "." in path.name:
                groups.setdefault(path.parent / path.name.split(".", 1)[0], []).append(path)
        for stem, files in groups.items():
            module = any(f.name.split(".")[1] in MODULE_OUTPUTS for f in files)
            if module and not has_source(sources, stem.relative_to(build).as_posix()):
                orphans += files
    return sorted(orphans)


def library_files() -> list[str]:
    """The tracked files of the libraries' directories (`all_targets` names their modules)."""
    return [t.replace(".", "/") + ".lean" for t in all_targets() if "." in t]


def fixture_tools():
    spec = importlib.util.spec_from_file_location("air2lean_fixtures", pathlib.Path(__file__).with_name("fixtures.py"))
    fixtures = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixtures)
    return fixtures


def fixture_files() -> list[str]:
    """The modules of the proof-fixture package, built with Lake by their checks."""
    return fixture_tools().files(ROOT)


def importers(modules: list[str]) -> list[str]:
    """Plan a focused build from literal imports in root and proof-fixture sources.

    Lake still resolves the forward dependencies. Standalone checks, executable
    linking and dependencies declared through Lake's needs are outside this plan.
    """
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    lib_roots(strict_sources=True)  # Reject non-default source directories before scanning.
    names = {r for lib in lake.get("lean_lib", []) for r in lib.get("roots", [lib["name"]])}
    names.update(exe["root"] for exe in lake.get("lean_exe", []) if "root" in exe)
    for lib in lake.get("lean_lib", []):
        if "roots" not in lib:
            names.update(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / lib["name"]).rglob("*.lean"))
    sources = {m: module_file(m) for m in names if module_file(m).is_file()}
    for file, src in fixture_tools().source_roots(ROOT).items():
        name = ".".join(pathlib.Path(file).relative_to(src).with_suffix("").parts)
        if sources.setdefault(name, ROOT / file) != ROOT / file:
            raise ValueError(f"ambiguous module: {name}")
    if not modules:
        raise ValueError("--importers needs at least one module")
    if missing := set(modules) - sources.keys():
        raise ValueError("unknown root or proof-fixture modules: " + ", ".join(sorted(missing)))
    reverse: dict[str, set[str]] = {}
    for name, path in sources.items():
        for dep in imports(path):
            reverse.setdefault(dep, set()).add(name)
    seen, todo = set(modules), list(modules)
    while todo:
        for name in reverse.get(todo.pop(), ()):
            if name not in seen:
                seen.add(name)
                todo.append(name)
    return sorted(seen)


def classify() -> tuple[list[str], list[str]]:
    """(standalone files, errors): the tracked `.lean` files outside the libraries, split by their
    imports (see the module docstring). An import of a library root that names no file is an error
    for every file, standalone or not."""
    roots = lib_roots()
    owned = set(library_files()) | set(fixture_files())
    tracked = subprocess.run(["git", "ls-files", "-z", "--", "*.lean", ":!lakefile.lean",
                              ":!*/lakefile.lean"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.split("\0")
    files, errors = [], []
    for f in sorted(t for t in tracked if t and t not in owned and (ROOT / t).is_file()):
        mods = imports(ROOT / f)
        missing = sorted(m for m in mods if m.split(".")[0] in roots and not module_file(m).is_file())
        errors += [f"{f}: imports {m}, which is no module of this package" for m in missing]
        if mods and not missing and all(m.split(".")[0] in BUILTIN | roots for m in mods):
            files.append(f)
    return files, errors


def standalone_files() -> list[str]:
    files, errors = classify()
    if errors:
        raise SystemExit("\n".join(errors))
    return files


def lake_query(targets: list[str]) -> list:
    """`lake query --json TARGET...` in the package: one JSON value per target. Lake is the
    authority on a module's imports (its own header parser) and on which library owns a module."""
    done = subprocess.run(["lake", "query", "--json", *targets], cwd=ROOT, text=True, capture_output=True)
    values = [json.loads(line) for line in done.stdout.splitlines() if line.strip()]
    if done.returncode or len(values) != len(targets):
        raise SystemExit(f"lean-deps: lake query {' '.join(targets)} failed:\n{done.stdout}{done.stderr}")
    return values


DEPS_GLOBS = re.compile(r'(\[\[lean_lib\]\]\nname = "(?P<name>[^"]+)"\n(?:[^\[\n].*\n|\n)*?)globs = \[[^\]]*\]')


def precompiled_libs() -> dict[str, list[str]]:
    """{P: its modules} for every library P with `precompileModules` (docs/build-cache.md
    #precompiled-fsym); its `globs` must name its modules one by one."""
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    if lake.get("precompileModules"):
        raise SystemExit("lean-deps: a package-wide precompileModules is not supported; set it on a library")
    out = {}
    for lib in lake.get("lean_lib", []):
        if not lib.get("precompileModules"):
            continue
        mods = sorted(set(lib.get("globs", [])))
        if not mods or any(not module_file(m).is_file() for m in mods):
            raise SystemExit(f"lean-deps: precompiled library {lib['name']}: globs must name "
                             f"existing modules, got {mods}")
        out[lib["name"]] = mods
    return out


def precompiled_deps(libs: dict[str, list[str]]) -> dict[str, list[str]]:
    """{`<P>Deps`: its globs} for every precompiled library P of `libs` (`precompiled_libs`): the
    modules P's modules import, transitively (Lake's `transImports`). Lake links P's shared
    library against `<P>Deps`'s, so that one must hold the native code of all of them."""
    out = {}
    for name, mods in libs.items():
        below = set().union(*(set(v) for v in lake_query([f"{m}:transImports" for m in mods])))
        out[name + "Deps"] = sorted(below - set(mods))
    return out


def precompiled(write: bool) -> int:
    path = ROOT / "lakefile.toml"
    text = path.read_text(encoding="utf-8")
    current = {lib["name"]: lib.get("globs") for lib in tomllib.loads(text).get("lean_lib", [])}
    precompiled_mods = precompiled_libs()
    expected = precompiled_deps(precompiled_mods)
    stale = [deps for deps, globs in expected.items() if current.get(deps) != globs]
    if write and stale:
        for deps in stale:
            body = "".join(f'  "{m}",\n' for m in expected[deps])
            hits = [m for m in DEPS_GLOBS.finditer(text) if m["name"] == deps]
            if len(hits) == 1 and current.get(deps) is not None:
                text = text[:hits[0].start()] + f'{hits[0].group(1)}globs = [\n{body}]' + text[hits[0].end():]
            else:
                raise SystemExit(f"lean-deps: lakefile.toml needs a library {deps} (`[[lean_lib]]`, "
                                 f'then `name = "{deps}"`) with a `globs = [...]` line to write')
        path.write_text(text, encoding="utf-8")
        return precompiled(write=False)
    for deps in stale:
        print(f"lean-deps: lakefile.toml: the globs of {deps} are not the import closure of its "
              f"precompiled library; regenerate with: python3 -B scripts/lean-deps.py --precompiled write",
              file=sys.stderr)
    if stale:
        return 1
    # What Lake builds: each library's modules (a library listed before ZigLean, or an overlapping
    # glob of a later library, would hand the modules to another library).
    want = {**precompiled_mods, **expected}
    libs = list(want)
    owned = dict(zip(libs, lake_query([f"{n}:modules" for n in libs])))
    wrong = [n for n in libs if sorted(owned[n]) != want[n]]
    for n in wrong:
        print(f"lean-deps: Lake builds {sorted(owned[n])} as library {n}, not its globs {want[n]}; "
              f"keep {n} after ZigLean in lakefile.toml and no other library's globs on its modules",
              file=sys.stderr)
    return 1 if wrong else 0


class ModuleInputs(NamedTuple):
    digest: bytes
    imports: set[str]


def library_closure(f: str, memo: dict[str, ModuleInputs]) -> set[str]:
    """Scan each library source once per batch. Standalone and overlay files can change
    between calls, so always read their direct imports afresh."""
    roots = lib_roots()
    seen, todo = set(), sorted(imports(ROOT / f))
    while todo:
        m = todo.pop()
        if m in seen or m.split(".")[0] not in roots:
            continue
        seen.add(m)
        if m not in memo:
            path = module_file(m)
            source = path.read_bytes() if path.is_file() else b""
            memo[m] = ModuleInputs(hashlib.sha256(source).digest(), source_imports(source))
        todo.extend(memo[m].imports)
    return seen


def runtime_root_violations(declaration: dict) -> list[str]:
    """One message per floor module that the import closure of its declared root holds, with the
    import chain from the root; a malformed declaration is a message too."""
    entries = declaration.get("roots")
    if not isinstance(entries, list) or not entries or not all(isinstance(e, dict) for e in entries):
        return ["assurance/runtime-root.json: needs a non-empty `roots` list"]
    return [error for entry in entries for error in root_violations(entry)]


def root_violations(entry: dict) -> list[str]:
    """`runtime_root_violations` of one root. Library modules only (`lib_roots`)."""
    root, floor = entry.get("root"), entry.get("theory_floor")
    if not isinstance(root, str) or not isinstance(floor, list) or not floor \
            or not all(isinstance(m, str) for m in floor):
        return ["assurance/runtime-root.json: each root needs a `root` module and a non-empty `theory_floor` list"]
    roots = lib_roots()
    errors = [f"assurance/runtime-root.json: module {m} has no source file"
              for m in [root, *floor] if not module_file(m).is_file()]
    if errors:
        return errors
    # Breadth-first from the root: `parent` is the shortest import chain to each module. A module
    # is proof-only when its closure holds a floor module, and its closure lies inside the
    # root's, so the root reaches a proof-only module exactly when it reaches a floor module.
    parent: dict[str, str | None] = {root: None}
    queue = [root]
    for m in queue:
        for i in sorted(imports(module_file(m))):
            if i.split(".")[0] in roots and module_file(i).is_file() and i not in parent:
                parent[i] = m
                queue.append(i)
    errors = []
    for m in sorted(floor):
        if m in parent:
            chain, n = [], m
            while n is not None:
                chain.append(n)
                n = parent[n]
            errors.append(f"proof-only module {m} is reachable from the root {root}: "
                          + " <- ".join(chain))
    return errors


def runtime_root_check() -> int:
    path = ROOT / "assurance" / "runtime-root.json"
    errors = runtime_root_violations(json.loads(path.read_text(encoding="utf-8")))
    for e in errors:
        print(f"lean-deps: {e}", file=sys.stderr)
    return 1 if errors else 0


def input_key(f: str, toolchain: bytes, memo: dict[str, ModuleInputs]) -> str:
    """Hash of everything that decides whether `lake env lean f` checks: the file, the sources of
    the library modules it imports (transitively), the lakefile and the toolchain."""
    h = hashlib.sha256(toolchain)
    h.update((ROOT / f).read_bytes())
    for m in sorted(library_closure(f, memo)):
        h.update(m.encode() + b"\0" + memo[m].digest)
    return h.hexdigest()


_NATIVE: dict[tuple, list[str]] = {}
_NATIVE_LOCK = threading.Lock()


def native_code(lake_imports) -> list[str]:
    """The `lean` options that load the native code Lake loads into a build of a module whose
    import closure has the Lake modules `lake_imports`: `lake setup-file` computes the shared
    libraries of their precompiled imports (fsym's engine, docs/build-cache.md#precompiled-fsym)
    in Lake's load order. With them a file runs the same native tactic code as its Lake build and
    spends the heartbeats that build spends; interpreted, `fsym` spends more, and a budget the Lake
    build meets can time out. The elaborated terms are the same."""
    key = tuple(sorted(set(lake_imports)))
    with _NATIVE_LOCK:  # parallel callers: one Lake run (which may build the libraries) at a time
        if key in _NATIVE:
            return _NATIVE[key]
        header = {'imports': [{'module': m, 'importAll': False, 'isExported': True, 'isMeta': False}
                              for m in key], 'isModule': False}
        # With a header, Lake reads no source: the file names no module of the workspace.
        result = subprocess.run(['lake', 'setup-file', 'universe-unit.lean', json.dumps(header)],
                                cwd=ROOT, text=True, capture_output=True)
        try:
            setup = json.loads(result.stdout) if not result.returncode else None
        except ValueError:
            setup = None
        if (not isinstance(setup, dict) or not isinstance(setup.get('dynlibs'), list)
                or not isinstance(setup.get('plugins'), list)
                or any(not isinstance(p, dict) or p.get('initFn?') or p.get('initFn')
                       for p in setup['plugins'])):
            raise RuntimeError(f'lake setup-file gave no supported module setup for {list(key)}:\n'
                               f'{result.stdout[-2000:]}{result.stderr[-2000:]}')
        _NATIVE[key] = ([f'--load-dynlib={(ROOT / path).absolute()}' for path in setup['dynlibs']]
                        + [f'--plugin={(ROOT / p["path"]).absolute()}' for p in setup['plugins']])
        return _NATIVE[key]


def precompiled_modules() -> set[str]:
    """The modules of the precompiled libraries (`precompiled_libs`)."""
    return set().union(*precompiled_libs().values())


def native_options(f: str, memo: dict[str, ModuleInputs], precompiled_mods: set[str]) -> list[str]:
    """`native_code` for the file f: Lake loads a precompiled library into every elaboration whose
    import closure has one of its modules (`precompiled_mods`), so the precompiled modules of the
    file's library closure decide it (one Lake query per set). Without them `fsym` runs in Lean's
    interpreter: the same proof terms, several times slower and with more heartbeats."""
    mods = sorted(library_closure(f, memo) & precompiled_mods)
    return native_code(mods) if mods else []


def elaborate(jobs: int | None, mem_mib: int) -> int:
    sys.path.insert(0, str(ROOT / "scripts"))
    import par
    listed = json.loads(REGISTRY.read_text(encoding="utf-8"))["reject"]
    # A control of a fixture (`fails`) needs the fixture's modules: `theorem_universe.py audit` checks it.
    reject = [f for f in listed if isinstance(listed[f], str)]
    files, errors = classify()
    errors += [f"{f}: a standalone file, so its entry under reject in {REGISTRY.relative_to(ROOT)} is its reason alone"
               for f in sorted(set(files) & set(listed) - set(reject))]
    errors += [f"{f}: listed under reject in {REGISTRY.relative_to(ROOT)} but not a standalone file"
               for f in sorted(set(reject) - set(files))]
    store = pathlib.Path(os.environ["AIR2LEAN_CAS_DIR"]).expanduser() / "lean-files" \
        if os.environ.get("AIR2LEAN_CAS_DIR") else ROOT / ".lake" / "lean-files"
    toolchain = (ROOT / "lean-toolchain").read_bytes() + (ROOT / "lakefile.toml").read_bytes()
    memo: dict[str, ModuleInputs] = {}
    todo, keys, stats = [], {}, []
    for f in files:
        keys[f] = input_key(f, toolchain, memo) + ("-reject" if f in reject else "")
        if not (store / keys[f]).exists():
            todo.append(f)
    if todo:
        logs = pathlib.Path(tempfile.mkdtemp(prefix="air2lean-lean-files."))
        names = {f: f"{i}-{par.safe_name(f)[-100:]}" for i, f in enumerate(todo)}
        # $LEAN: the Lean of a --lean-processes guard (build-guard.py `lean_processes_env`), which
        # `lake env` would put behind the toolchain's own bin on PATH.
        lean = os.environ.get("LEAN") or "lean"
        # Lake's native code for each file, asked before the parallel runs (one Lake at a time).
        precompiled_mods = precompiled_modules()
        native = {f: native_options(f, memo, precompiled_mods) for f in todo}
        with open(os.devnull, "wb") as null:
            statuses = par.run([par.Job(names[f], ["lake", "env", lean, *native[f], f], cwd=str(ROOT))
                                for f in todo],
                               par.workers(jobs, mem_mib, len(todo)), out=null, err=null, log_dir=logs,
                               stats=stats)
        store.mkdir(parents=True, exist_ok=True)
        for f, status in zip(todo, statuses):
            # A negative control is rejected by Lean (exit 1), not stopped by a signal or a guard.
            if (status == 1 if f in reject else status == 0):
                (store / keys[f]).touch()
                continue
            log = logs / (names[f] + ".log")
            tail = log.read_text(errors="replace").strip().splitlines()[:12] if log.is_file() else []
            why = ("does not check" if f not in reject else "checks, but is listed under reject"
                   if status == 0 else f"exited {status}, not rejected by Lean (listed under reject)")
            errors.append(f"{f}: {why}" + "".join("\n    " + l for l in tail))
        shutil.rmtree(logs, ignore_errors=True)
    print(f"lean-deps: {len(files)} standalone Lean files, {len(todo)} elaborated, "
          f"{len(files) - len(todo)} unchanged since their last pass")
    # The files that size this phase's guard (sampled peak RSS of each file's process group and its descendants).
    peaks = sorted(((s["peak_rss_kib"], s["elapsed_s"], f) for f, s in zip(todo, stats) if s), reverse=True)
    if peaks:
        print("lean-deps: largest peaks (MiB, wall s): "
              + ", ".join(f"{kib // 1024} {wall:g} {f}" for kib, wall, f in peaks[:5]))
    for e in errors:
        print("lean-deps: " + e, file=sys.stderr)
    return 1 if errors else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["--importers"]:
        try:
            print("\n".join(importers(argv[1:])))
        except ValueError as error:
            print(f"lean-deps: {error}", file=sys.stderr)
            return 2
        return 0
    if argv == ["--all"]:
        print("\n".join(all_targets()))
        return 0
    if argv == ["--files"]:
        print("\n".join(standalone_files()))
        return 0
    if argv[:1] == ["--precompiled"]:
        if argv[1:] not in (["check"], ["write"]):
            print("usage: lean-deps.py --precompiled check|write", file=sys.stderr)
            return 2
        return precompiled(argv[1] == "write")
    if argv[:1] == ["--runtime-root"]:
        if argv[1:] != ["check"]:
            print("usage: lean-deps.py --runtime-root check", file=sys.stderr)
            return 2
        return runtime_root_check()
    if argv == ["--prune-orphans"]:
        tracked = subprocess.run(["git", "ls-files", "-z", "--", "lakefile.toml", "*/lakefile.toml"],
                                 cwd=ROOT, check=True, capture_output=True, text=True).stdout
        for lakefile in filter(None, tracked.split("\0")):
            for path in orphan_outputs((ROOT / lakefile).parent):
                print(f"lean-deps: removing {path} (its module has no source)")
                path.unlink(missing_ok=True)  # another prune of this tree may have removed it
        return 0
    if argv[:1] == ["--lean"]:
        files = [a for a in argv[1:] if a.endswith(".lean")]
        if not files:
            print("usage: lean-deps.py --lean [LEAN-OPTION...] FILE.lean [ARG...]", file=sys.stderr)
            return 2
        # `--run` evaluates the file's code: it stays in the interpreter, as in a plain `lake env lean`.
        # The file is named relative to the caller's directory, not necessarily the repository's.
        native = [] if "--run" in argv else \
            native_options(str(pathlib.Path(files[0]).resolve()), {}, precompiled_modules())
        lean = os.environ.get("LEAN") or "lean"
        os.execvp("lake", ["lake", "env", lean, *native, *argv[1:]])
        return 127  # not reached: execvp replaces this process or raises
    if argv[:1] == ["--elaborate"]:
        opts = dict(zip(argv[1::2], argv[2::2]))
        if set(opts) - {"--jobs", "--mem-mib"} or len(argv) % 2 == 0:
            print("usage: lean-deps.py --elaborate [--jobs N] [--mem-mib M]", file=sys.stderr)
            return 2
        return elaborate(int(opts["--jobs"]) if "--jobs" in opts else None,
                         int(opts.get("--mem-mib", 3000)))
    build = bool(argv) and argv[0] == "--build"
    args = argv[1:] if build else argv
    if not args:
        print(__doc__.strip().splitlines()[2].strip(), file=sys.stderr)
        return 2
    mods = repo_modules(lean_files(args))
    if not build:
        print("\n".join(mods))
        return 0
    if not mods:
        return 0
    return subprocess.call(["lake", "build", *mods], cwd=ROOT)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
