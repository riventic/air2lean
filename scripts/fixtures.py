#!/usr/bin/env python3
"""The proof-fixture Lake package (tests/roadmap/lakefile.toml, docs/build-cache.md#proof-fixtures).

    python3 -B scripts/fixtures.py build [TARGET...]
    python3 -B scripts/fixtures.py with-runtime COMMAND [ARG...]
    python3 -B scripts/fixtures.py audit MODULE... [--declaration NAME]... [--output FILE]
    python3 -B scripts/fixtures.py audit --library LIB [MODULE...] [--declaration NAME]...
    python3 -B scripts/fixtures.py mutant NAME --src DIR --fails MODULE [--expect TEXT]... [--messages FILE] [--reuse]
    python3 -B scripts/fixtures.py workspace NAME --src DIR [MODULE...]
    python3 -B scripts/fixtures.py axioms [--workspace NAME] MODULE...
    python3 -B scripts/fixtures.py instance PRIMARY --subst OLD=NEW... [--rename OLD=NEW...] [--write]
    python3 -B scripts/fixtures.py version-names RETAINED_GEN FRESH_GEN OUTDIR SOURCE...
    python3 -B scripts/fixtures.py run [--workspace NAME] OUTDIR MODULE:DECL...
    python3 -B scripts/fixtures.py files

Every Lean file of a converted fixture is elaborated by Lake, in one mode:

- `build`: `lake build TARGET...` (fixture libraries or modules, or modules of the root package;
  no target: every library) in the fixtures package, through the shared artifact cache
  (`scripts/cas.py run`). Lake's trace decides what is elaborated again; nothing else is reused.
  Lake builds only one of two modules with the same name, silently (both libraries "pass"), so
  the build first checks that every module-name root (the first component, and each library's
  `roots`) belongs to one library and is no root of the root package's libraries.
- `with-runtime`: share the installed toolchain digest across one guarded fixture command
  and its subprocesses. Rehash at exit. An enclosing fixture run owns its final rehash.
- `audit`: the normal canonical Lake producer snapshots sources before its cached build, then
  audits those exact built outputs; an explicit custom `lib` stays graph-only. Axioms are read by
  `scripts/assumptions.py --all-declarations` (kernel replay included; in a fixture-checks run
  through the run's one replay cache, AIR2LEAN_FIXTURE_REPLAY_CACHE), not from a message log.
  Fails unless every theorem of the modules depends on the standard axioms only (propext,
  Classical.choice, Quot.sound), no declaration depends on `sorry`, the report has no violation
  in the modules (an axiom, opaque or unsafe declaration outside the policy, a float-semantics
  label issue: docs/float-semantics.md), and each
  `--declaration` (a theorem or a definition whose value carries proofs) is one of them and
  reaches only the standard axioms in the extractor's dependency graph. `--library LIB` audits
  every module of LIB too, and fails when a `.lean` file below LIB's directory is no module of
  it: a fixture whose every file is a module leaves none unaudited. `--theorem-roots`: only the
  theorems are graph roots (the extractor without `--all-declarations`), for a check that
  compares the report of that mode; every other requirement is the same.
- `mutant`: a negative check. DIR holds a fixture's sources with one mutation (module paths as in
  the fixture). They are built as a workspace of their own (`tests/roadmap/.lake/mutants/NAME`)
  with the fixture package's name, so an unchanged copy has the same Lake trace as the fixture's
  module (an artifact-cache hit), while the mutated module and its dependents have their own.
  `lake build MODULE` must fail on MODULE itself: Lake's list of failed targets is exactly
  MODULE (so its imports built) and an error is reported in MODULE's source; each `--expect`
  text must occur in the output. A failed import, a missing module or a killed process is not a
  rejection of the mutant. `--messages FILE`: also writes Lake's output with each message's
  location as Lean prints it (`PATH:LINE:COL: error: ...`), for a check that requires the error
  in a named theorem. `--reuse` (used by `interfaces` only): Lake keeps the rejection of MODULE as
  the output of a target of its own (scripts/rejection/lakefile.lean) with MODULE's trace, so
  MODULE is elaborated again exactly when one of its inputs changes. Only the elaboration is
  reused: the requirements above and the caller's read the recorded messages on every run. A
  module without a recordable rejection is judged by `lake build MODULE` as without `--reuse`,
  and so is every module when kills are recorded (AIR2LEAN_MUTATION_KILL_LOG): kill evidence
  comes from an elaboration of that run.
- `workspace`: a positive check of a fixture's sources with some modules replaced (another Zig
  version's translation under the module names of the first), built as `mutant` builds a mutant
  (`tests/roadmap/.lake/workspaces/NAME`): `lake build MODULE...` (default: every module of DIR)
  must succeed.
- `axioms`: every constant of the built MODULEs depends on the standard axioms only
  (`collectAxioms`, what `#print axioms` prints): the check of a fixture whose modules are no
  theorem-universe claims (`audit` adds the kernel replay and the policy). `--workspace NAME`:
  modules of that `workspace`.
- `instance`: a module stated once for several Zig versions or targets (one module per
  translation, as Lake needs distinct module names). PRIMARY is the hand-written instance;
  another instance is PRIMARY with each OLD identifier token (`V0_17_1`, a whole name component)
  replaced by NEW, in its text and its path. A dotted NEW (`PointerWidth.V0_17_1`) nests the
  instance one namespace and one directory deeper (a primary that predates the versioned
  layout). Fails unless the instance file equals that text
  byte for byte (`--write`: writes it). Every OLD must occur in both text and path. A `--rename`
  OLD (a generated name that differs between the versions' translations) need occur only in the
  text. A value that differs between the instances (a version's own byte layout, a value the
  model leaves `.unspecified` at one version) is no part of the shared statement: it lives in
  the primary's sibling module `Expected.lean`, which the primary imports by its versioned name
  and which is written for each instance; an instance fails unless its sibling exists and is
  not the primary's sibling renamed.
- `run`: runs each DECL (an `IO Unit`, of the built fixture MODULE) in one `lean --run` of the
  fixture package (`--workspace NAME`: of that `workspace`), its standard output to
  OUTDIR/DECL.txt. The modules must be up to date in
  Lake's trace (`lake build --no-build`), so a run never loads a stale module.
- `files`: the repository paths of the package's modules (scripts/lean-deps.py: they are not
  standalone files).
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "tests" / "roadmap"
NAME = "fixtures"


def libraries(package: Path) -> list[dict]:
    return tomllib.loads((package / "lakefile.toml").read_text(encoding="utf-8")).get("lean_lib", [])


def source_dir(package: Path, lib: dict) -> Path:
    """The library's source directory; one outside the package (`../diff`) without the `..`, so
    that a module's repository path is the file's own."""
    return Path(os.path.normpath(package / lib.get("srcDir", ".")))


def lake_modules(package: Path, libs: list[dict]) -> dict[str, list[str]]:
    """Each library's modules, as Lake enumerates them (`lake query LIB:modules`)."""
    if not libs:
        return {}
    done = subprocess.run(["lake", "query", "--json", *(f"{lib['name']}:modules" for lib in libs)],
                          cwd=package, text=True, capture_output=True)
    lines = done.stdout.splitlines()
    if done.returncode or len(lines) != len(libs):
        raise SystemExit(f"fixtures: lake query failed in {package}:\n{done.stdout}{done.stderr}")
    return {lib["name"]: json.loads(line) for lib, line in zip(libs, lines)}


def check_names(package: Path, root: Path | None = None) -> dict[str, list[str]]:
    """Fail unless every module-name root belongs to one library of `package` and is no root of
    the root package's (`root`, default ROOT) libraries; returns each library's modules."""
    reserved = {"Init", "Std", "Lean", "Lake"} | {r.split(".")[0] for lib in libraries(root or ROOT)
                                                  for r in lib.get("roots", [lib.get("root", lib["name"])])}
    libs = libraries(package)
    modules = lake_modules(package, libs)
    owner, problems = {}, []
    for lib in libs:
        name = lib["name"]
        for first in sorted({r.split(".")[0] for r in lib.get("roots", [name])}
                            | {m.split(".")[0] for m in modules[name]}):
            if first in reserved:
                problems.append(f"{name}: module root {first} is a root of the root package")
            elif owner.setdefault(first, name) != name:
                problems.append(f"module root {first} is in libraries {owner[first]} and {name}")
    if problems:
        raise SystemExit("fixtures: Lake would build only one of two same-named modules:\n  "
                         + "\n  ".join(problems))
    return modules


def lake(package: Path, args: list[str], capture: bool = False) -> subprocess.CompletedProcess:
    """`lake ARGS` in `package` through the shared artifact cache (scripts/cas.py run)."""
    command = [sys.executable, "-B", str(Path(__file__).with_name("cas.py")), "run", "--", "lake", *args]
    if not capture:
        return subprocess.run(command, cwd=package)
    return subprocess.run(command, cwd=package, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def build(targets: list[str]) -> int:
    modules = check_names(PACKAGE)
    selected = list(targets or modules)
    # Claims audits witness companions that no library imports. Include them in
    # the same Lake graph for both standalone and shared fixture builds, before
    # any reader snapshots the compiled modules.
    if "Claims" in selected:
        selected.extend(".".join(path.relative_to(ROOT).with_suffix("").parts)
                        for path in sorted((ROOT / "ZigLean/Witnesses").rglob("*.lean")))
    return lake(PACKAGE, ["build", *selected]).returncode


def source_modules(root: Path | None = None) -> dict[str, tuple[str, str]]:
    """Lake's configured module -> (repository source, source root), with collision checks."""
    root = root or ROOT
    package = root / PACKAGE.relative_to(ROOT)
    if not (package / "lakefile.toml").is_file():
        return {}
    out, modules = {}, check_names(package, root)
    for lib in libraries(package):
        src = source_dir(package, lib)
        for module in modules[lib["name"]]:
            out[module] = ((src / (module.replace(".", "/") + ".lean")).relative_to(root).as_posix(),
                           src.relative_to(root).as_posix())
    return out


def source_roots(root: Path | None = None) -> dict[str, str]:
    """`source_modules` without Lake (the source scan runs where no Lean is installed): each
    configured module's repository source -> its library's source root, read from the lakefile's
    `srcDir` and `globs` (else `roots`), read as Lake does (Lake/Config/Glob.lean): `M` is M,
    `M.+` its submodules, `M.*` M and its submodules. A file in two libraries (nested source
    roots) fails."""
    root = root or ROOT
    package = root / PACKAGE.relative_to(ROOT)
    if not (package / "lakefile.toml").is_file():
        return {}
    out: dict[str, str] = {}
    for lib in libraries(package):
        src = source_dir(package, lib)
        for pattern in lib.get("globs") or lib.get("roots") or [lib["name"]]:
            base = pattern.removesuffix(".+").removesuffix(".*")
            directory = src / base.replace(".", "/")
            paths = [] if pattern.endswith(".+") else [directory.with_suffix(".lean")]
            if pattern != base:
                paths += sorted(directory.rglob("*.lean"))
            for path in filter(Path.is_file, paths):
                rel, source_root = path.relative_to(root).as_posix(), src.relative_to(root).as_posix()
                if out.setdefault(rel, source_root) != source_root:
                    raise ValueError(f"{rel} is in two fixture libraries ({out[rel]}, {source_root})")
    return out


def files(root: Path | None = None) -> list[str]:
    """The repository-relative source paths of the configured fixture modules."""
    return sorted(file for file, _ in source_modules(root).values())


def library_modules(name: str) -> list[str]:
    """Every module of the library `name`; fails unless each `.lean` file below its directory is
    one of them."""
    lib = next((lib for lib in libraries(PACKAGE) if lib["name"] == name), None)
    if lib is None:
        raise SystemExit(f"fixtures: no library {name} in {PACKAGE / 'lakefile.toml'}")
    modules = check_names(PACKAGE)[name]
    src = source_dir(PACKAGE, lib)
    stray = sorted(str(p.relative_to(ROOT)) for p in src.rglob("*.lean")
                   if ".".join(p.relative_to(src).with_suffix("").parts) not in modules)
    if stray or not modules:
        raise SystemExit(f"fixtures: {name}: Lean files that are no module of the library: "
                         f"{', '.join(stray) or 'none, and no modules'}")
    return sorted(modules)


def reached_axioms(name: str, nodes: dict[str, dict]) -> set[str]:
    """The axioms `name` reaches in the extractor's dependency graph (types and values, as
    `collectAxioms`; an unresolved constant counts as a non-standard one)."""
    seen, pending, axioms = set(), [name], set()
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        node = nodes.get(current, {"kind": "unresolved", "dependencies": []})
        if node["kind"] in ("axiom", "unresolved"):
            axioms.add(current)
        pending.extend(node["dependencies"])
    return axioms


def scripts_on_path() -> None:
    """Lazy imports of the sibling scripts (assumptions, theorem_universe)."""
    if str(Path(__file__).resolve().parent) not in sys.path:
        sys.path.insert(0, str(Path(__file__).resolve().parent))


def audit(modules: list[str], declarations: list[str], output: Path | None, lib: Path | None = None,
          package: Path | None = None, all_declarations: bool = True) -> int:
    """`declarations`: theorems or definitions that must exist and use the standard axioms only;
    `lib`: the directory of the built modules (default: the fixture package's). An audit with a
    Lake package (`package`, else the fixture package when `lib` is not given) has Lake build the
    extractor's driver on that package (scripts/assumptions.py --extract-in); a fixture Unit
    audit only while Lake resolves exactly its compiler-owned lookup path."""
    scripts_on_path()
    import assurance_report
    from assumptions import LAKE_ROOTS, STANDARD_AXIOMS  # Lazy: scripts/lean-deps.py loads this file for `files`.
    import theorem_universe
    work = Path(tempfile.mkdtemp(prefix="air2lean-fixtures-audit."))
    try:
        report_path = output or work / "assurance.json"
        report_path.unlink(missing_ok=True)
        context = None
        if lib is None and package is None:
            # This producer owns the canonical Lake outputs. Snapshot before the ordinary
            # cached build, rather than attaching source names to a pre-existing artifact.
            context = theorem_universe.prepare_fixture_compilation(modules)
            if context is not None:
                done = lake(PACKAGE, ["--rehash", "build", *modules], capture=True)
                if done.returncode:
                    raise RuntimeError(f"fixture build failed:\n{done.stdout[-4000:]}")
                for unit in context['units'].values():
                    unit['outputs'] = theorem_universe.compiled_output(Path(unit['output_path']))
                theorem_universe.seal_compilation(context)
        extract_in = package or (None if lib else PACKAGE)
        lib = lib or extract_in / ".lake" / "build" / "lib" / "lean"
        # The kernel replays of this run's other audits (scripts/fixture-checks.py), else its own.
        replay_cache = Path(os.environ.get("AIR2LEAN_FIXTURE_REPLAY_CACHE") or work / "replay-cache.json")
        # --all-declarations: every declaration of the modules is a graph root, so a definition
        # whose value carries proofs (a `ResetLedger` instance) is audited like a theorem.
        if context is None:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(lib), os.environ.get("LEAN_PATH")])))
            command = [sys.executable, "-B", str(ROOT / "scripts" / "assumptions.py"), "--no-build",
                       *(["--all-declarations"] if all_declarations else []), "--replay-cache", str(replay_cache),
                       *(["--extract-in", str(extract_in)] if extract_in else []),
                       "--output", str(report_path)]
            for module in modules:
                command += ["--module", module]
            done = subprocess.run(command, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            audit_code, audit_output = done.returncode, done.stdout
        else:
            result = theorem_universe.audit_modules(sorted(set(modules)), [], report_path,
                                                   replay_cache, all_declarations=all_declarations,
                                                   compiled_units=context, extract_in=extract_in)
            audit_code, audit_output = result['exit_code'], ''
        report = assurance_report.load(report_path) if report_path.is_file() else {"status": "error"}
        problems = []
        if report.get("status") == "error":
            problems.append(f"assumptions.py exited {audit_code}: {report.get('error')}")
        else:
            if (report.get("kernel_replay") or {}).get("status") != "pass":
                problems.append("kernel replay did not pass: "
                                + json.dumps((report.get("kernel_replay") or {}).get("rejected"))[:2000])
            # The audited oleans are the built ones: `lake env` puts the root build directory
            # first on LEAN_PATH, where a stray same-named olean would shadow a fixture module. A
            # module not built here must be a root-package one (assumptions.py checks its trace).
            oleans = {row["module"]: (ROOT / row["olean"]).resolve() for row in report["freshness"]["artifacts"]}
            for m in modules:
                built = lib.resolve() / (m.replace(".", "/") + ".olean")
                if built.is_file() and oleans.get(m) != built:
                    problems.append(f"{m}: audited {oleans.get(m)}, not the built {built}")
                elif not built.is_file() and m.split(".")[0] not in LAKE_ROOTS:
                    problems.append(f"{m}: not built in {lib}")
            audited = [t for t in report["theorems"] if t["module"] in modules]
            problems += [f"{t['name']}: axioms {sorted(set(t['axioms']) - STANDARD_AXIOMS)}"
                         for t in audited if not set(t["axioms"]) <= STANDARD_AXIOMS]
            # A sorry anywhere, and every violation of an audited module (an axiom, opaque or unsafe
            # declaration outside the policy, a float-semantics label issue), as theorem_universe's gate.
            problems += [f"{v['name']} ({v['module']}): {v['trust_class']}: {v['reason']}"
                         for v in report["violations"] if v["trust_class"] == "sorry" or v["module"] in modules]
            nodes = {n["name"]: n for n in report["nodes"]}
            for name in declarations:
                node = nodes.get(name)
                if node is None or node["module"] not in modules:
                    problems.append(f"{name}: no such declaration in {', '.join(modules)}")
                elif not (axioms := reached_axioms(name, nodes)) <= STANDARD_AXIOMS:
                    problems.append(f"{name}: axioms {sorted(axioms - STANDARD_AXIOMS)}")
        if problems:
            sys.stdout.write(audit_output[-4000:])
            print("fixtures audit: FAILED\n  " + "\n  ".join(problems), file=sys.stderr)
            return 1
        print(f"fixtures audit: {len(audited)} theorems and {len(declarations)} named declarations of "
              f"{', '.join(modules)}: standard axioms only "
              f"(kernel replay of {len(report['kernel_replay']['modules'])} modules passed)")
        return 0
    except (OSError, ValueError, KeyError, RuntimeError) as error:
        print(f"fixtures audit: FAILED\n  {error}", file=sys.stderr)
        return 1
    finally:
        shutil.rmtree(work, ignore_errors=True)


MANIFEST = """# Generated by scripts/fixtures.py mutant or workspace: a fixture's sources with a change, built apart.
# The package name is the fixture package's, so an unchanged copy has the fixture module's trace.
name = "{name}"

[[require]]
name = "air2lean"
path = {root}

[[lean_lib]]
name = "Mutant"
srcDir = "src"
globs = {globs}
"""
REJECTION = """
[[require]]
name = "rejection"
path = "rejection"
"""
REJECTION_LAKEFILE = Path(__file__).with_name("rejection") / "lakefile.lean"


def make_workspace(kind: str, name: str, src: Path, rejections: bool = False) -> tuple[Path, list[str]]:
    """The sources SRC as a workspace of their own (`tests/roadmap/.lake/KIND/NAME`), and their modules;
    REJECTIONS: with the facet `rejection`, copied so that Lake writes nothing beside the tracked file."""
    if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
        raise SystemExit(f"fixtures: invalid workspace name {name!r}")
    workspace = PACKAGE / ".lake" / kind / name
    shutil.rmtree(workspace / "src", ignore_errors=True)
    shutil.copytree(src, workspace / "src")
    modules = sorted(".".join(p.relative_to(workspace / "src").with_suffix("").parts)
                     for p in (workspace / "src").rglob("*.lean"))
    # The compiled modules are on every import path of the workspace: one whose source is gone would
    # still satisfy an import, in Lake's build too.
    lib = workspace / ".lake" / "build" / "lib" / "lean"
    for path in sorted(lib.rglob("*"), reverse=True):  # a directory after its files
        if path.is_dir():
            if not any(path.iterdir()):
                path.rmdir()
        elif ".".join((*path.parent.relative_to(lib).parts, path.name.split(".")[0])) not in modules:
            path.unlink()
    (workspace / "lakefile.toml").write_text(MANIFEST.format(
        name=NAME, root=json.dumps(str(ROOT)), globs=json.dumps(modules)) + (REJECTION if rejections else ""))
    if rejections:
        (workspace / "rejection").mkdir(exist_ok=True)
        shutil.copy(REJECTION_LAKEFILE, workspace / "rejection")
    # The toolchain of the root package: Lake would write it and then stop to be started again, which
    # it does by itself only under Elan.
    shutil.copy(ROOT / "lean-toolchain", workspace)
    # Lake's record of the requirements, which may be those of an earlier manifest: Lake writes it again.
    (workspace / "lake-manifest.json").unlink(missing_ok=True)
    check_names(workspace)
    return workspace, modules


def build_workspace(name: str, src: Path, targets: list[str]) -> int:
    workspace, modules = make_workspace("workspaces", name, src)
    if unknown := sorted(set(targets) - set(modules)):
        raise SystemExit(f"fixtures workspace: {', '.join(unknown)} not among {modules}")
    done = lake(workspace, ["build", *(targets or modules)], capture=True)
    if done.returncode:
        sys.stdout.write(done.stdout[-6000:])
        print(f"fixtures workspace {name}: FAILED", file=sys.stderr)
        return 1
    print(f"fixtures workspace {name}: {', '.join(targets) or f'{len(modules)} modules'} built")
    return 0


def lean_messages(output: str) -> str:
    """Lake's OUTPUT with each located message as Lean prints it: `error: PATH:LINE:COL: TEXT`
    becomes `PATH:LINE:COL: error: TEXT`."""
    return re.sub(r"^(error|warning|info): (\S[^:\n]*:\d+:\d+): ", r"\2: \1: ", output, flags=re.M)


def rejection(workspace: Path, module: str) -> tuple[str, bool] | None:
    """Lean's messages rejecting MODULE, and whether Lake reused them (scripts/rejection/lakefile.lean);
    None without a recorded rejection of its present inputs."""
    done = lake(workspace, ["build", f"{module}:rejection"], capture=True)
    if done.returncode:
        return None
    out = (workspace / ".lake/build/ir" / (module.replace(".", "/") + ".rejection")).read_text(encoding="utf-8")
    return out, f"Built {NAME}/{module}:rejection" not in done.stdout


def mutant(name: str, src: Path, fails: list[str], expect: list[str], messages: Path | None = None,
           reuse: bool = False) -> int:
    reuse = reuse and not os.environ.get("AIR2LEAN_MUTATION_KILL_LOG")
    workspace, modules = make_workspace("mutants", name, src, reuse)
    problems, outputs = [], []
    for module in fails:
        if module not in modules:
            raise SystemExit(f"fixtures mutant: {module} is not among {modules}")
        source = "src/" + module.replace(".", "/") + ".lean"
        recorded = rejection(workspace, module) if reuse else None
        if recorded:
            (out, reused), returncode, failed = recorded, 1, {module}
        else:
            done = lake(workspace, ["build", module], capture=True)
            out, reused, returncode = done.stdout, False, done.returncode
            failed = re.search(r"^Some required targets logged failures:\n((?:- .*\n?)*)", out, re.M)
            failed = {line[2:].strip() for line in failed.group(1).splitlines()} if failed else set()
        outputs.append(out)
        if returncode == 0:
            problems.append(f"{module} still builds")
        elif failed != {module}:
            problems.append(f"{module}: failed targets {sorted(failed)}, not {module} alone (an import or the build failed)")
        elif not re.search(r"^error: " + re.escape(source) + r":\d+:\d+:", out, re.M):
            problems.append(f"{module}: no error reported in {source}")
        problems += [f"{module}: no {text!r} in the build output" for text in expect if text not in out]
        if problems:
            sys.stdout.write(out[-6000:])
            break
        print(f"fixtures mutant {name}: {module} rejected" + (" (recorded, same inputs)" if reused else ""))
    if messages:
        messages.write_text(lean_messages("".join(outputs)), encoding="utf-8")
    if problems:
        print(f"fixtures mutant {name}: FAILED\n  " + "\n  ".join(problems), file=sys.stderr)
        return 1
    return 0


IDENT = r"[A-Za-z_][A-Za-z0-9_]*"
# The sibling module of an instanced primary that holds the values written for each instance.
EXPECTED = "Expected.lean"


def token(name: str) -> re.Pattern:
    """`name` as a whole identifier component (not part of a longer identifier)."""
    return re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])")


def imports_file(text: str, path: Path) -> bool:
    """Whether `text` imports the module of the file `path` (an import whose components are the
    last components of `path` without its suffix)."""
    parts = path.with_suffix("").parts
    return any(tuple(name.split(".")) == parts[-len(name.split(".")):]
               for name in re.findall(r"^import\s+(\S+)", text, re.M))


def instance(primary: Path, substs: list[str], write: bool, renames: tuple[str, ...] | list[str] = ()) -> int:
    """`primary` with each OLD replaced by its NEW (all at once, so substitutions never chain).
    A primary that already names a NEW (the 0.17.1 model importing the 0.16.0 translation) would
    make the instance agree while checking the wrong version, so it is refused. A `renames`
    pair (a generated name that differs between the versions' translations, such as an
    anonymous std instance) need occur only in the text."""
    text, path = primary.read_text(encoding="utf-8"), primary.as_posix()
    mapping = {}
    for subst, in_path in [(s, True) for s in substs] + [(s, False) for s in renames]:
        old, sep, new = subst.partition("=")
        if not (sep and re.fullmatch(IDENT, old) and re.fullmatch(rf"{IDENT}(\.{IDENT})*", new)):
            raise SystemExit(f"fixtures instance: --subst/--rename needs OLD=NEW identifiers, not {subst!r}")
        if mapping.setdefault(old, new) != new:
            raise SystemExit(f"fixtures instance: {old} is substituted twice")
        if not token(old).search(text) or (in_path and not token(old).search(path)):
            where = " and its path" if in_path else ""
            raise SystemExit(f"fixtures instance: {old} does not occur in {primary}{where}")
    for old, new in mapping.items():
        if new != old and (token(new).search(text) or token(new).search(path)):
            raise SystemExit(f"fixtures instance: {primary} already names {new}")
    if all(old == new for old, new in mapping.items()):
        raise SystemExit(f"fixtures instance: {' '.join(substs)} leaves {primary} unchanged")
    combined = re.compile("|".join(token(old).pattern for old in sorted(mapping, key=len, reverse=True)))
    source, text = text, combined.sub(lambda m: mapping[m.group(0)], text)
    path = combined.sub(lambda m: mapping[m.group(0)].replace(".", "/"), path)
    target = Path(path)
    # The values that differ between the instances: the primary's sibling EXPECTED, which the
    # primary imports, written for each instance (never an instance). Each instance states its
    # own, not the primary's renamed. Another primary of the directory does not read them.
    expected = primary.with_name(EXPECTED)
    if expected.is_file() and imports_file(source, expected):
        own = target.with_name(EXPECTED)
        renamed = combined.sub(lambda m: mapping[m.group(0)], expected.read_text(encoding="utf-8"))
        if not own.is_file():
            raise SystemExit(f"fixtures instance: {own} is missing: write the values of this "
                             f"instance that differ from {expected}'s")
        if own.read_text(encoding="utf-8") == renamed:
            raise SystemExit(f"fixtures instance: {own} is {expected} renamed: values the "
                             f"instances share belong in {primary}")
    if write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        return 0
    if not target.is_file() or target.read_bytes() != text.encode("utf-8"):
        print(f"fixtures instance: {target} is not {primary} with {' '.join(substs)} "
              f"(fixtures.py instance {primary} {' '.join('--subst ' + s for s in substs)} --write)",
              file=sys.stderr)
        return 1
    return 0


def version_names(retained: Path, fresh: Path, outdir: Path, sources: list[Path]) -> int:
    """Each SOURCE written for the RETAINED translation, with that translation's generic
    instances named as in FRESH (another Zig version's translation of the same program): to
    OUTDIR/<name>, only for a source that changes. An instance is named by its key
    (`<fn>__anon_<key>`, Air2Lean/Air/Anon.lean), which covers its comptime arguments, so one
    instance can have another name in another version (0.14.1's `alignedAlloc(u8, 4, n)` takes a
    `u29` where later versions take a `mem.Alignment`). A name that FRESH lacks becomes FRESH's
    instance of the same function only when each translation has exactly one instance of it;
    otherwise the instances cannot be matched and the command fails."""
    def instances(gen: Path) -> dict[str, list[str]]:
        out: dict[str, list[str]] = {}
        for name in re.findall(rf"^def ({IDENT})", gen.read_text(encoding="utf-8"), re.M):
            fn, sep, _ = name.partition("__anon_")
            if sep:
                out.setdefault(fn, []).append(name)
        return out
    old, new = instances(retained), instances(fresh)
    defined = {n for names in new.values() for n in names}
    for source in sources:
        text = source.read_text(encoding="utf-8")
        renames = {}
        for fn, names in old.items():
            for name in names:
                if name in defined or not token(name).search(text):
                    continue
                if len(names) != 1 or len(new.get(fn, [])) != 1:
                    print(f"fixtures version-names: {source} uses {name}; {retained} has "
                          f"{len(names)} and {fresh} {len(new.get(fn, []))} instance(s) of {fn}",
                          file=sys.stderr)
                    return 1
                renames[name] = new[fn][0]
        if renames:
            combined = re.compile("|".join(token(n).pattern for n in renames))
            outdir.mkdir(parents=True, exist_ok=True)
            (outdir / source.name).write_text(combined.sub(lambda m: renames[m.group(0)], text), encoding="utf-8")
            print(f"fixtures version-names: {source.name}: "
                  + " ".join(f"{a}={b}" for a, b in sorted(renames.items())), file=sys.stderr)
    return 0


def lean_driver(package: Path, modules: list[str], text: str, *options: str) -> subprocess.CompletedProcess | None:
    """Lean (with OPTIONS) on the file TEXT, which imports the built MODULES of `package`; None
    unless they are up to date in Lake's trace (`lake build --no-build`)."""
    check_names(package)
    done = lake(package, ["build", "--no-build", *modules], capture=True)
    if done.returncode:
        sys.stdout.write(done.stdout[-4000:])
        print(f"fixtures: {', '.join(modules)} not up to date (fixtures.py build first)", file=sys.stderr)
        return None
    with tempfile.TemporaryDirectory(prefix="air2lean-fixtures-run.") as work:
        driver = Path(work) / "Run.lean"
        driver.write_text("".join(f"import {m}\n" for m in modules) + text, encoding="utf-8")
        return lake(package, ["env", "lean", *options, str(driver)], capture=True)


def run(outdir: Path, specs: list[str], package: Path | None = None) -> int:
    mains = []
    for spec in specs:
        module, sep, decl = spec.partition(":")
        if not (sep and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", module) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", decl)):
            raise SystemExit(f"fixtures run: expected MODULE:DECL, not {spec!r}")
        mains.append((module, decl))
    if len({d.casefold() for _, d in mains}) != len(mains):  # OUTDIR/DECL.txt, case-insensitive on macOS
        raise SystemExit("fixtures run: a DECL is named twice")
    outdir = outdir.resolve()
    outdir.mkdir(parents=True, exist_ok=True)
    lines = ["def runTo (path : System.FilePath) (act : IO Unit) : IO Unit := do",
             "  let h ← IO.FS.Handle.mk path .write",
             "  let old ← IO.setStdout (IO.FS.Stream.ofHandle h)",
             "  try act finally h.flush; discard (IO.setStdout old)",
             "def main : IO Unit := do",
             *(f"  runTo {json.dumps(str(outdir / (d + '.txt')))} {d}" for _, d in mains)]
    done = lean_driver(package or PACKAGE, sorted({m for m, _ in mains}), "\n".join(lines) + "\n", "--run")
    if done is None:
        return 1
    if done.returncode:
        sys.stdout.write(done.stdout[-4000:])
        print(f"fixtures run: FAILED ({', '.join(d for _, d in mains)})", file=sys.stderr)
        return 1
    sys.stdout.write(done.stdout)
    return 0


# No constant is skipped by its name: `isInternalDetail` also holds of names a source can declare
# (`eq_1`, `match_1`).
AXIOMS = """
open Lean Elab Command in
run_cmd
  let env ← getEnv
  for module in ([%s] : List Name) do
    let some index := env.getModuleIdx? module | throwError "no module {module}"
    let names := env.header.moduleData[index.toNat]!.constNames
    for name in names do
      let extra := (← collectAxioms name).filter
        (!([``propext, ``Classical.choice, ``Quot.sound] : List Name).contains ·)
      unless extra.isEmpty do throwError "{name} ({module}): axioms {extra.toList}"
    logInfo m!"{module}: {names.size} constants, standard axioms only"
"""


def axioms(modules: list[str], package: Path | None = None) -> int:
    done = lean_driver(package or PACKAGE, sorted(set(modules)),
                       "import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n"
                       + AXIOMS % ", ".join(f"`{m}" for m in sorted(set(modules))))
    if done is None or done.returncode:
        sys.stdout.write(done.stdout[-4000:] if done else "")
        print(f"fixtures axioms: FAILED ({', '.join(modules)})", file=sys.stderr)
        return 1
    print("\n".join(re.findall(r"(\S+: \d+ constants, standard axioms only)$", done.stdout, re.M)))
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("build")
    p.add_argument("targets", nargs="*")
    p = sub.add_parser("with-runtime")
    p.add_argument("program")
    p.add_argument("args", nargs=argparse.REMAINDER)
    p = sub.add_parser("audit")
    p.add_argument("modules", nargs="*")
    p.add_argument("--library")
    p.add_argument("--theorem-roots", action="store_true")
    p.add_argument("--declaration", action="append", default=[])
    p.add_argument("--output", type=Path)
    p = sub.add_parser("mutant")
    p.add_argument("name")
    p.add_argument("--src", type=Path, required=True)
    p.add_argument("--fails", action="append", required=True)
    p.add_argument("--expect", action="append", default=[])
    p.add_argument("--messages", type=Path)
    p.add_argument("--reuse", action="store_true")
    p = sub.add_parser("workspace")
    p.add_argument("name")
    p.add_argument("modules", nargs="*")
    p.add_argument("--src", type=Path, required=True)
    p = sub.add_parser("axioms")
    p.add_argument("modules", nargs="+")
    p.add_argument("--workspace")
    p = sub.add_parser("instance")
    p.add_argument("primary", type=Path)
    p.add_argument("--subst", action="append", required=True)
    p.add_argument("--rename", action="append", default=[])
    p.add_argument("--write", action="store_true")
    p = sub.add_parser("version-names")
    p.add_argument("retained", type=Path)
    p.add_argument("fresh", type=Path)
    p.add_argument("outdir", type=Path)
    p.add_argument("sources", type=Path, nargs="+")
    p = sub.add_parser("run")
    p.add_argument("--workspace")
    p.add_argument("outdir", type=Path)
    p.add_argument("mains", nargs="+")
    sub.add_parser("files")
    a = parser.parse_args(argv)
    # Every Lake of this command runs in one mode: its own builds (`lake`, through cas.py run)
    # and the extractor's (scripts/assumptions.py, plain `lake`). With AIR2LEAN_CAS_DIR set
    # that is the shared artifact cache's (as build-guard.py's lake_cache_env): in one checkout
    # Lake can judge a module up to date with the cache and stale without it, and a plain build
    # then rebuilt root modules inside an audit's compiler-owned binding.
    if os.environ.get("AIR2LEAN_CAS_DIR"):
        spec = importlib.util.spec_from_file_location("air2lean_cas", Path(__file__).with_name("cas.py"))
        cas = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cas)
        os.environ.update(cas.lake_env())
    if a.command == "build":
        return build(a.targets)
    workspace = PACKAGE / ".lake" / "workspaces" / a.workspace if getattr(a, "workspace", None) else None
    if a.command == "audit":
        modules = sorted(set(a.modules) | set(library_modules(a.library) if a.library else []))
        if not modules:
            parser.error("audit: name MODULEs or --library LIB")
    if a.command in ("audit", "with-runtime"):
        scripts_on_path()
        from assumptions import runtime_run
        try:
            # One toolchain-runtime digest for the command, hashed again at its end.
            with runtime_run():
                if a.command == "with-runtime":
                    return subprocess.run([a.program, *a.args]).returncode
                return audit(modules, a.declaration, a.output, all_declarations=not a.theorem_roots)
        except (OSError, ValueError, RuntimeError) as error:
            print(f"fixtures {a.command}: FAILED\n  {error}", file=sys.stderr)
            return 1
    if a.command == "mutant":
        return mutant(a.name, a.src, a.fails, a.expect, a.messages, a.reuse)
    if a.command == "workspace":
        return build_workspace(a.name, a.src, a.modules)
    if a.command == "instance":
        return instance(a.primary, a.subst, a.write, a.rename)
    if a.command == "version-names":
        return version_names(a.retained, a.fresh, a.outdir, a.sources)
    if a.command == "run":
        return run(a.outdir, a.mains, workspace)
    if a.command == "axioms":
        return axioms(a.modules, workspace)
    print("\n".join(files()))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
