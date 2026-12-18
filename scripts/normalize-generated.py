#!/usr/bin/env python3
"""Keep profile provenance while comparing generated semantics against legacy goldens.

The check pipeline calls `report` only after the real translator succeeds. Consumers
verify the report's full generated hash before permitting metadata-only normalization.
This receipt records checked inputs; it is not a semantic preservation theorem.
"""
import argparse
import functools
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

PREFIX = b"-- air2lean-profile: "
VERSIONS = {"0.14.1", "0.15.2", "0.16.0", "0.17.1"}
RAW_FIELDS = {"name", "target_triple", "pointer_bits", "endian", "abi", "zig_version",
              "backend", "cpu", "features", "build_mode", "float_mode", "error_set_bits",
              "error_layout", "error_tracing", "export_stage"}


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def parse_json(text):
    return json.loads(text, object_pairs_hook=unique_object)


def digest(data):
    return hashlib.sha256(data).hexdigest()


# `Target.requiredFeatures` (Air2Lean/Air/Dialect.lean) by architecture: the CPU features a
# profile must list. aarch64: the float rules need the float instructions; x86_64: SSE, not x87.
# tests/roadmap/profiles/test_required_features.py fails when this copy and the Lean rows differ.
REQUIRED_FEATURES = {"aarch64": ("fp_armv8",), "x86_64": ("sse", "sse2")}
# Mirror Target.featureSweep independently of the records. Missing evidence fails closed.
SWEPT_ARCHES = {"aarch64"}
# `Target.sweptFeatures`: the CPU features a profile of a swept target may list, per Zig
# version (docs/architecture-audit/unprobed-cpu-feature-sets.md). Read from the translator's own
# generated module, not copied: `tests/roadmap/aarch64-abi/feature_sweep.py emit` writes it from
# the feature-sweep records.
SWEPT_FEATURES = Path(__file__).resolve().parent.parent / "Air2Lean/Air/CpuFeatures.lean"


def swept_features(text=None):
    """{target triple: {zig version: admitted features}} of `Target.sweptFeatures`."""
    out, target, version = {}, None, None
    for line in (SWEPT_FEATURES.read_text(encoding="utf-8") if text is None else text).splitlines():
        if m := re.fullmatch(r'  \("(\w+-\w+-\w+)", \[', line):
            target = out.setdefault(m.group(1), {})
            version = None
        elif m := re.fullmatch(r"    \(\.v(\d+)_(\d+)_(\d+), \[", line):
            version = ".".join(m.groups())
            target[version] = frozenset()
        elif target is not None and version is not None and line.startswith("      \""):
            target[version] |= frozenset(re.findall(r'"([^"]+)"', line))
    if not out:
        raise ValueError(f"{SWEPT_FEATURES}: no Target.sweptFeatures rows")
    return out


@functools.lru_cache(maxsize=None)
def committed_swept_features():
    """`swept_features()` of the committed module, read once per process."""
    return swept_features()


def profile_for_air(doc):
    """Check metadata again when binding a real translation receipt to its AIR files."""
    if not isinstance(doc, dict):
        raise ValueError("AIR file must be an object")
    schema, version = doc.get("schema"), doc.get("zig_version")
    if (type(schema) is not int or not 1 <= schema <= 12 or
            not isinstance(version, str) or version not in VERSIONS):
        raise ValueError("unsupported AIR schema or zig_version")
    # Big endian needs a schema-12 profile of a qualified big-endian target (below, T03).
    if "target_endian" in doc and not (doc["target_endian"] == "little" or
                                       (doc["target_endian"] == "big" and schema == 12)):
        raise ValueError("target_endian is outside the little-endian memory model")
    if schema < 12:
        if "profile" in doc:
            raise ValueError("profile metadata requires AIR schema 12")
        return dict(name="legacy-abi64-le", schema=schema, zig_version=version,
                    target_triple="unverified", pointer_bits=64, endian="little", abi="unverified",
                    backend="unverified", cpu="unverified", features=[], build_mode="unverified",
                    float_mode="unverified", error_set_bits=16, error_layout="reference-model",
                    error_tracing=None, export_stage="unverified")
    p = doc.get("profile")
    if not isinstance(p, dict) or set(p) != RAW_FIELDS:
        raise ValueError("schema 12 requires exactly the supported profile fields")
    string_fields = RAW_FIELDS - {"pointer_bits", "error_set_bits", "error_tracing", "features"}
    if any(not isinstance(p[k], str) or not p[k] for k in string_fields):
        raise ValueError("profile string fields must not be empty or malformed")
    # As `BuildProfile.collect` (Air2Lean/Air/Profile.lean): 64-bit x86_64-linux/aarch64-macos/
    # aarch64-linux (gnu, Zig 0.14.1-0.16.0: `Target.qualified`), 32-bit wasm32-freestanding/
    # wasm32-wasi pointers or the 64-bit big-endian s390x-linux and mips64-linux models (named
    # `abi64-be-v1` by the exporter), and a 1..32-bit error integer.
    big = p["endian"] == "big"
    if (p["name"] != ("abi64-be-v1" if big else "abi64-le-v1") or p["zig_version"] != version or
            type(p["pointer_bits"]) is not int or p["pointer_bits"] not in (32, 64) or
            p["endian"] not in ("little", "big") or type(p["error_set_bits"]) is not int or
            not 0 < p["error_set_bits"] <= 32):
        raise ValueError("incompatible target profile")
    if "target_endian" in doc and doc["target_endian"] != p["endian"]:
        raise ValueError("incompatible target profile: target_endian differs from profile.endian")
    triple = p["target_triple"].split("-")
    target = (triple[0], triple[1].split(".")[0]) if len(triple) == 3 else None
    if (len(triple) != 3 or triple[2].split(".")[0] != p["abi"] or
            target not in {("x86_64", "linux"), ("aarch64", "macos"), ("aarch64", "linux"),
                           ("s390x", "linux"), ("mips64", "linux"), ("wasm32", "freestanding"),
                           ("wasm32", "wasi")}):
        raise ValueError("target triple is outside the supported model ABI scope")
    if target == ("aarch64", "linux") and (p["abi"] != "gnu" or
                                           version not in ("0.14.1", "0.15.2", "0.16.0", "0.17.1")):
        raise ValueError("target triple is outside the supported model ABI scope")
    if p["pointer_bits"] != (32 if target[0] == "wasm32" else 64):
        raise ValueError("incompatible target profile")
    if big != (target in {("s390x", "linux"), ("mips64", "linux")}) or (
            big and p["backend"] != "stage2_llvm"):
        raise ValueError("incompatible target profile")
    fs = p["features"]
    if (not isinstance(fs, list) or any(not isinstance(f, str) or not f for f in fs) or
            len(fs) != len(set(fs)) or type(p["error_tracing"]) is not bool):
        raise ValueError("invalid profile features or error_tracing")
    for feature in REQUIRED_FEATURES.get(target[0], ()):
        if feature not in fs:
            raise ValueError(f"incompatible target profile: the {target[0]} model needs the CPU feature {feature}")
    if target[0] in SWEPT_ARCHES:
        key = "-".join((*target, p["abi"]))
        swept = committed_swept_features().get(key, {})
        if version not in swept:
            raise ValueError(f"incompatible target profile: the {key} model has no feature-sweep "
                             f"record for Zig {version}")
        for feature in fs:
            if feature not in swept[version]:
                raise ValueError(f"incompatible target profile: the CPU feature {feature} is outside "
                                 f"the {key} model at Zig {version}")
    if (p["build_mode"] not in {"Debug", "ReleaseSafe", "ReleaseFast", "ReleaseSmall"} or
            p["float_mode"] != "per-instruction" or p["error_layout"] != "type-table" or
            p["export_stage"] != "analyzed-air"):
        raise ValueError("unsupported build/profile claim")
    return dict(p, schema=schema)


# Audited Zig 0.15.2/0.16.0 x86_64 baseline models, including sse2's sse dependency.
BASELINE_FEATURES = {"64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion",
                     "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2",
                     "vzeroupper", "x87"}


def fresh_linux_profile(doc, expected_version):
    """Validate one fresh Linux/baseline ReleaseSafe export, with a caller-pinned version."""
    profile = profile_for_air(doc)
    if doc.get("schema") != 12 or doc.get("zig_version") != expected_version:
        raise ValueError("fresh AIR requires current schema 12 and matching version")
    arch, os_version, _ = profile["target_triple"].split("-")
    if (doc.get("target_endian") != "little" or arch != "x86_64" or
            os_version.split(".")[0] != "linux" or profile["abi"] not in {"gnu", "musl"} or
            profile["backend"] != "stage2_llvm" or profile["cpu"] != "x86_64" or
            set(profile["features"]) != BASELINE_FEATURES or
            profile["build_mode"] != "ReleaseSafe" or profile["error_tracing"] is not False):
        raise ValueError("fresh AIR profile differs from Linux/baseline ReleaseSafe flags")
    return profile


# In the translator's recording order (`Air2Lean/Main.lean` `optIns`); the header lists a subset.
ADMISSION_ORDER = ["unqualified-build-mode", "no-libc", "asm-cpu-features", "weak-exports"]


def valid_admission(value):
    parts = value.split(",") if isinstance(value, str) else []
    return bool(parts) and all(a in ADMISSION_ORDER for a in parts) and \
        parts == [a for a in ADMISSION_ORDER if a in parts]


def valid_asm_cpu_features(metadata):
    """`asm_cpu_features` (the features that `--assume-asm-cpu-features` admits, premise ASM-09):
    present exactly with the admission `asm-cpu-features`, a sorted list of distinct names."""
    admitted = "asm-cpu-features" in str(metadata.get("admission", "")).split(",")
    features = metadata.get("asm_cpu_features")
    if features is None:
        return not admitted
    return admitted and isinstance(features, list) and bool(features) and \
        all(isinstance(f, str) and f for f in features) and features == sorted(set(features))


def split_generated(data, required=False):
    first, newline, body = data.partition(b"\n")
    if not first.startswith(PREFIX):
        if required:
            raise ValueError("generated output has no first-line profile record")
        return None, data
    if not newline:
        raise ValueError("profile record must end with a newline")
    metadata = parse_json(first[len(PREFIX):].decode("utf-8"))
    # `admission` is present only when the translator was given an admission opt-in, in this
    # order: `--allow-unqualified-build-mode` (docs/build-modes.md), `--assume-no-libc`
    # (docs/floats.md §Targets), `--assume-asm-cpu-features <f,...>` (premise ASM-09, with the
    # admitted features in `asm_cpu_features`), `--assume-weak-exports` (premise EXT-07).
    # `allocator_model` is present only under `--allocator-model translated`
    # (docs/allocator-model.md): its trust base is the OS boundary (OSM-01).
    if (not isinstance(metadata, dict) or
            set(metadata) - {"admission", "allocator_model", "asm_cpu_features"} !=
            {"profile", "float_semantics", "correspondence"} or
            not valid_admission(metadata.get("admission", "no-libc")) or
            not valid_asm_cpu_features(metadata) or
            metadata.get("allocator_model", "translated") != "translated" or
            not isinstance(metadata["float_semantics"], str) or
            metadata["float_semantics"] not in {"ieee", "compiler-rt"} or metadata["correspondence"] != "model"):
        raise ValueError("unsupported generated profile record")
    p = metadata["profile"]
    if not isinstance(p, dict) or set(p) != RAW_FIELDS | {"schema"}:
        raise ValueError("malformed normalized profile record")
    raw = {k: v for k, v in p.items() if k != "schema"}
    doc = dict(schema=p["schema"], zig_version=p["zig_version"])
    if p["schema"] == 12:
        doc["profile"] = raw
    if profile_for_air(doc) != p:
        raise ValueError("generated profile differs from the supported profile contract")
    return metadata, body


def load_report(path):
    report = parse_json(Path(path).read_text(encoding="utf-8"))
    if (not isinstance(report, dict) or report.get("format") != "air2lean-check-report-v1" or
            report.get("profile_validation") != "translator-and-input-match"):
        raise ValueError("unsupported check report")
    return report


def checked_generated(path, report_path):
    data = Path(path).read_bytes()
    report = load_report(report_path)
    metadata, body = split_generated(data, required=True)
    if digest(data) != report["generated_sha256"] or metadata != report["metadata"]:
        raise ValueError("generated artifact does not match validated check report")
    return data, body, metadata


def proof_api_base(source):
    """`Air2Lean.proofApiName`: the injective UTF-8 byte encoding of a source identity."""
    return "air2lean_api" + "".join("_" + str(byte) for byte in source.encode("utf-8"))


def proof_api_records(body, metadata, sources):
    """Index opt-in normalized scalar IR facts; raw source/artifact hashes stay separate."""
    interfaces = []
    names = set()
    for line in body.splitlines():
        prefix = b"-- air2lean-proof-api: "
        if not line.startswith(prefix):
            continue
        record = parse_json(line[len(prefix):].decode("utf-8"))
        fields = {"format", "source", "definition", "model", "unfold", "facts", "source_map"}
        if (not isinstance(record, dict) or set(record) != fields or
                record["format"] != "air2lean-proof-api-v1" or
                any(not isinstance(record[key], str) or not record[key]
                    for key in ("source", "definition", "model", "unfold"))):
            raise ValueError("malformed proof interface record")
        source = record["source"]
        expected = proof_api_base(source)
        if record["model"] != expected + "_model" or record["unfold"] != expected + "_unfold":
            raise ValueError("proof interface identity differs from source encoding")
        if source not in sources or source in names:
            raise ValueError("proof interface has missing or duplicate source identity")
        names.add(source)
        facts = record["facts"]
        if (not isinstance(facts, dict) or
                set(facts) != {"format", "source", "parameters", "return", "instructions"} or
                facts["format"] != "air2lean-scalar-ir-v1" or facts["source"] != source or
                not isinstance(facts["parameters"], list) or not isinstance(facts["instructions"], list) or
                not isinstance(record["source_map"], list)):
            raise ValueError("malformed normalized scalar facts")
        # Canonical JSON of structural IR facts and checked profile assumptions. Neither
        # generated whitespace nor source/debug locations participate in this digest.
        semantic = dict(facts=facts, metadata=metadata)
        encoded = json.dumps(semantic, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":"), allow_nan=False).encode("utf-8")
        interfaces.append(dict(record, semantic_sha256=digest(encoded),
                               raw_air=dict(sources[source])))
    return sorted(interfaces, key=lambda item: item["source"])


def proof_lemma_records(body, sources):
    """Index `--proof-api` lemma names of every emitted function (`air2lean-proof-lemmas-v1`).
    Names must follow the source-identity encoding and loop pre-order indices exactly."""
    lemmas, seen = [], set()
    prefix = b"-- air2lean-proof-lemmas: "
    for line in body.splitlines():
        if not line.startswith(prefix):
            continue
        record = parse_json(line[len(prefix):].decode("utf-8"))
        if (not isinstance(record, dict) or record.get("format") != "air2lean-proof-lemmas-v1" or
                not set(record) <= {"format", "source", "definition", "model", "unfold", "loops"} or
                not {"format", "source", "definition", "model", "unfold"} <= set(record) or
                any(not isinstance(record[key], str) or not record[key]
                    for key in ("source", "definition", "model", "unfold"))):
            raise ValueError("malformed proof lemma record")
        source = record["source"]
        base = proof_api_base(source)
        loops = record.get("loops", [])
        expected_loops = [dict(body=f"{base}_loop{k}_body", again=f"{base}_loop{k}_again",
                               body_unfold=f"{base}_loop{k}_body_unfold", step=f"{base}_loop{k}_step",
                               spec=f"{base}_loop{k}_spec")
                          for k in range(len(loops))] if isinstance(loops, list) else None
        if (record["model"] != base + "_model" or record["unfold"] != base + "_unfold" or
                not isinstance(loops, list) or loops != expected_loops or
                ("loops" in record and not loops)):
            raise ValueError("proof lemma names differ from source encoding")
        # A generic instance is renumbered before emission (Air2Lean/Air/Anon.lean): its
        # identity must name an instance of a generic that the AIR inputs contain.
        generic, marker, number = source.rpartition("__anon_")
        known = source in sources or (marker and number.isdecimal() and any(
            name.startswith(generic + marker) for name in sources))
        if not known or source in seen:
            raise ValueError("proof lemma record has missing or duplicate source identity")
        seen.add(source)
        lemmas.append(record)
    return sorted(lemmas, key=lambda item: item["source"])


def write_report(generated, air_dir, output):
    data = Path(generated).read_bytes()
    metadata, body = split_generated(data, required=True)
    inputs = []
    sources = {}
    paths = sorted(Path(air_dir).glob("*.json"))
    if not paths:
        raise ValueError("no AIR files to bind to generated profile")
    for path in paths:
        raw = path.read_bytes()
        doc = parse_json(raw.decode("utf-8"))
        if profile_for_air(doc) != metadata["profile"]:
            raise ValueError(f"{path}: AIR profile differs from generated profile")
        entry = dict(file=path.name, sha256=digest(raw))
        inputs.append(entry)
        name = doc.get("name")
        if not isinstance(name, str) or not name or name in sources:
            raise ValueError("AIR report requires unique full function identities")
        sources[name] = entry
    report = dict(format="air2lean-check-report-v1", profile_validation="translator-and-input-match",
                  metadata=metadata, generated_sha256=digest(data), body_sha256=digest(body), air=inputs)
    interfaces = proof_api_records(body, metadata, sources)
    if interfaces:
        report["proof_api"] = dict(format="air2lean-proof-api-index-v1", interfaces=interfaces,
                                   qualification="normalized-model-unfolding; no compiler preservation claim")
    lemmas = proof_lemma_records(body, sources)
    if lemmas:
        report["proof_lemmas"] = dict(format="air2lean-proof-lemmas-index-v1", functions=lemmas)
    Path(output).write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def compare(baseline, generated, report):
    _, current, _ = checked_generated(generated, report)
    _, expected = split_generated(Path(baseline).read_bytes())
    if current != expected:
        raise ValueError(f"{baseline} differs from the translator output (generated semantics changed)")


def check_proof_status():
    """check.sh compares and builds the working tree's translations: in CI they must be HEAD's."""
    result = subprocess.run(["git", "status", "--porcelain", "-z", "--untracked-files=all", "--",
                             "Proofs", "tests/golden"], check=True, capture_output=True)
    changed = [entry[3:].decode("utf-8") for entry in result.stdout.split(b"\0") if entry]
    if changed:
        raise ValueError(f"{changed[0]}: proofs or committed translations differ from HEAD in CI")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("proof-status")
    report = sub.add_parser("report")
    report.add_argument("generated"); report.add_argument("air_dir"); report.add_argument("output")
    compared = sub.add_parser("compare")
    compared.add_argument("baseline"); compared.add_argument("generated"); compared.add_argument("report")
    args = parser.parse_args()
    try:
        if args.command == "proof-status":
            check_proof_status()
        elif args.command == "report":
            write_report(args.generated, args.air_dir, args.output)
        else:
            compare(args.baseline, args.generated, args.report)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"error: {error}\n")


if __name__ == "__main__":
    main()
