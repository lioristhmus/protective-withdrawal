#!/usr/bin/env python3
"""Build the v1.1 mathematical companion in a new directory and require all three kernels."""
# Copyright 2026 Lior Isthmus
# SPDX-License-Identifier: Apache-2.0

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

NS = "ProtectiveWithdrawal.Cards."
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
INDEX_SHA256 = "0bf9b712345bb22482e2df55f0eedaa54cc93a9f07b02c69137a500c60488aaa"
REVISION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MODULES = ("Challenge", "Solution")
KERNELS = ("con-ron", "nanoda", "Lean default")


def require(ok, why):
    if not ok:
        raise ValueError(str(why))


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def pinned_json(path, expected):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected, f"Digest mismatch in {path.name}")
    return json.loads(raw)


def source_texts(folder, book):
    base = folder.resolve(strict=True)
    for name, h in book["sources"].items():
        file = base / name
        require(file.resolve(strict=True) == file and base in file.parents and file.is_file(), name)
        require(digest(file) == h, "Different input: " + name)


def expected_config(book):
    return dict(challenge_module="Challenge", solution_module="Solution",
                theorem_names=[t["name"] for t in book["targets"]], definition_names=[],
                permitted_axioms=AXIOMS)


def check_source(folder):
    book = pinned_json(folder / "proof-index.json", INDEX_SHA256)
    source_texts(folder, book)
    sources = {s for s in book["sources"] if s.endswith(".lean")}
    require(len(sources) == 470 and len(book["proofs"]) == 146, "Incomplete library")
    names = [t["name"] for t in book["targets"]]
    require(len(names) == len(set(names)) == 48, "Unexpected target list")
    require({t["claim"] for t in book["targets"]} ==
            {f"claim-{i:02}" for i in range(1, 12)}, "Missing paper group")
    require(json.loads((folder / "comparator.json").read_bytes()) == expected_config(book),
            "Configuration does not match the proof index")
    require((folder / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "Wrong toolchain file")
    bodies = {m: (folder / (m + ".lean")).read_text(encoding="utf-8") for m in MODULES}
    require(re.findall(r"^public import (\S+)", bodies["Solution"], re.M) ==
            ["ProtectiveWithdrawal"], "Unexpected solution imports")
    imports = re.findall(r"^(?:public )?import (\S+)", bodies["Challenge"], re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports),
            "Challenge must only import the external library")
    defs = [NS + s for s in re.findall(r"^(?:noncomputable )?(?:def|abbrev) (\S+)",
                                       bodies["Challenge"], re.M)]
    require(defs == book["definitions"] and len(set(defs)) == 84, "Unexpected model definitions")
    for m in MODULES:
        require([NS + s for s in re.findall(r"^theorem (\S+)", bodies[m], re.M)] == names, m)
    for t in book["targets"]:
        short = t["name"].removeprefix(NS)
        for m in MODULES:
            i = t[m.lower() + "_line"]
            require(bodies[m].splitlines()[i - 1].startswith("theorem " + short + " :"), short)
        suffix = " := " + t["proof"].removeprefix(NS)
        require(bodies["Solution"].count(suffix + "\n") == 1, "Missing proof " + short)
    reached = set()
    stack = [t["proof"] for t in book["targets"]]
    while stack:
        proof = stack.pop()
        if proof in reached:
            continue
        reached.add(proof)
        row = book["proofs"][proof]
        name = proof.removeprefix(NS + "C_")
        text = (folder / f"ProtectiveWithdrawal/Cards/Closed/C_{name}.lean").read_text(encoding="utf-8")
        match = re.search(rf"^theorem C_{name} : T_{name} := S_{name}_v1(.*)$", text, re.M)
        require(match and sorted(NS + n for n in match[1].split()) == row["uses"], proof)
        require(set(row["axioms"]) <= set(AXIOMS), "Unexpected axiom " + proof)
        stack.extend(row["uses"])
    require(reached == set(book["proofs"]), "Unreachable closed proof")
    return book


def audit_input(book):
    expected = {n: v["axioms"] for n, v in book["proofs"].items()}
    for row in book["targets"]:
        expected[row["name"]] = expected[row["proof"]]
    return "import Solution\n" + "".join("#print axioms " + n + "\n" for n in expected), expected


def check_audit(out, expected):
    seen = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
        if m:
            require(m[1] not in seen, "Duplicate axiom result")
            seen[m[1]] = sorted(a.strip() for a in m[2].split(","))
        elif line.strip():
            raise ValueError("Unexpected axiom audit output: " + line[:180])
    require(seen == expected, "The axiom report differs from the indexed reports")
    return len(seen)


def export_names(config):
    # Lean 4.35.0, src/lake/Lake/CLI/Check.lean, compareIt, lines 439-498.
    primitives = [
        "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
        "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
        "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
        "optParam", "autoParam", "semiOutParam", "outParam",
    ]
    return (["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + config["theorem_names"] +
            config["permitted_axioms"] + primitives + config["definition_names"])


def inspect_export(lines, module, book, write=None):
    """Read declaration records in the actual NDJSON input to the kernels, without loading its DAG."""
    required = {row["name"] for row in book["targets"]}
    expected = set(book["proofs"])
    statements = {NS + "T_" + n.removeprefix(NS + "C_") for n in expected}
    solvers = {NS + "S_" + n.removeprefix(NS + "C_") + "_v1" for n in expected}
    wanted = required | expected | statements | solvers | set(book["definitions"])
    prefixes = {".".join(n.split(".")[:i]) for n in wanted for i in range(1, len(n.split(".")))}
    names = {0: ""}
    found = {"thm": set(), "def": set()}
    h = hashlib.sha256()
    size = 0
    for line in lines:
        h.update(line)
        size += len(line)
        if write is not None:
            write(line)
        if b'"in":' in line and b'"str":' in line:
            entry = json.loads(line)
            if "in" in entry and "str" in entry:
                stem = names.get(entry["str"]["pre"])
                if stem is not None:
                    full = (stem + "." if stem else "") + entry["str"]["str"]
                    if full in wanted or full in prefixes:
                        names[entry["in"]] = full
        elif b'"thm":' in line or b'"def":' in line:
            entry = json.loads(line)
            for kind in ("thm", "def"):
                if kind in entry:
                    name = names.get(entry[kind]["name"])
                    if name in wanted:
                        require(name not in found[kind], "Duplicate declaration " + name)
                        found[kind].add(name)
    missing = required - found["thm"]
    require(not missing, f"{module} lacks target declarations {sorted(missing)[:5]}")
    if module == "Solution":
        for kind, group in [("thm", expected), ("thm", solvers), ("def", statements)]:
            missing = group - found[kind]
            require(not missing, f"Absent from the proof export: {sorted(missing)[:8]}")
    else:
        require(not ((expected | solvers | statements) & (found["thm"] | found["def"])),
                "The comparison statement depends on project proofs")
    return dict(sha256=h.hexdigest(), bytes=size, targets=sorted(required),
                definitions=sorted(found["def"] & set(book["definitions"])),
                closed=sorted(found["thm"] & expected), constructions=sorted(found["thm"] & solvers),
                propositions=sorted(found["def"] & statements))


def protected_config(config, prefix, alias=None):
    require("external_kernels" not in config, "Unexpected external kernel configuration")
    if alias is not None:
        require(re.fullmatch(r'PalomarCanonical[a-f0-9]{24}\.Challenge', alias), 'Invalid module alias')
        config = dict(config, challenge_module=alias)
    return dict(config, external_kernels={"con-ron": [str(prefix / "bin/con-ron")],
                                          "nanoda": [str(prefix / "bin/nanoda_bin")]})


def comparator_args(prefix, directory):
    return [str(prefix / "bin/lake"), "comparator", "--config", str(directory / "protected.json"),
            "--challenge-from-export", str(directory / "Challenge.export"),
            "--solution-from-export", str(directory / "Solution.export")]


def check_verdict(code, log):
    require(code == 0, f"Comparator exited with status {code}")
    lines = [s.strip() for s in log.splitlines()]
    require(lines.count("Your solution is okay!") == 1 and "Sandbox disabled" not in log,
            "Missing trusted Comparator success")
    for k in KERNELS:
        require(lines.count(k + " kernel accepts the solution") == 1,
                "No unique acceptance from " + k)
    require("kernel rejected" not in log, "Kernel rejected the proof")
    return list(KERNELS)


def check_warnings(text, kind, expected_holes):
    warnings = [s for s in text.splitlines() if "warning:" in s]
    holes = [s for s in warnings if "Challenge.lean:" in s and
             re.search(r"declaration uses .sorry.", s)]
    require(len(holes) == len(warnings) == expected_holes,
            f"Unexpected warnings for {kind}: {warnings[:3]}")


def run(args, cwd, env, echo=False):
    # Stream the normal build log. Keep just a bounded tail in a failure report.
    print("+", Path(args[0]).name, *args[1:3], flush=True)
    log = []
    with subprocess.Popen(args, cwd=cwd, env=env, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            if echo:
                print(line, end="", flush=True)
            log.append(line)
            if len(log) > 50000:
                proc.kill()
                raise ValueError("Unexpectedly long build transcript")
        status = proc.wait()
    require(status == 0, f"Command exited with status {status}\n" + "".join(log[-25:]))
    return "".join(log)


def dependencies(project, packages, env):
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    pins = manifest["packages"]
    require(len(pins) == 9, "Unexpected dependency set")
    result = {}
    for pin in pins:
        n = pin["name"]
        src = (packages / n).resolve(strict=True)
        require(pin["type"] == "git" and (src / ".git").exists(), f"Missing Git checkout for {n}")
        rev = run(["git", "--no-optional-locks", "rev-parse", "HEAD"], src, env).strip()
        require(rev == pin["rev"], f"Wrong revision of {n}")
        status = run(["git", "--no-optional-locks", "status", "--porcelain",
                      "--untracked-files=normal"], src, env)
        require(not status.strip(), "Changed dependency " + n)
        result[n] = rev
    return result


def clean_build(project, book, prefix, env, temp):
    lake = str(prefix / "bin/lake")
    libs = project / ".lake/build/lib/lean"
    require(not (project / ".lake/build").exists(), "A local build directory already exists")
    for kind in ("ProtectiveWithdrawal", "Challenge", "Solution"):
        args = [lake, "--no-cache", "--fail-fast", "build"]
        if kind != "ProtectiveWithdrawal":
            args.append("+" + kind + ":olean")
        text = run(args, project, env)
        check_warnings(text, kind, len(book["targets"]) if kind == "Challenge" else 0)
        require((libs / (kind + ".olean")).is_file() and "Built " + kind + " " in text,
                "Module was not rebuilt: " + kind)
        print("Built", kind, flush=True)
    expected = {str(Path(n).with_suffix(".olean")) for n in book["sources"] if n.endswith(".lean")}
    actual = {str(p.relative_to(libs)) for p in libs.rglob("*.olean")}
    require(actual == expected, "Project .olean inventory does not match the source list")
    run([lake, "--no-cache", "--no-build", "--fail-fast", "build",
         "+ProtectiveWithdrawal:olean", "+Challenge:olean", "+Solution:olean"], project, env)
    source, axioms = audit_input(book)
    audit = temp / "Axioms.lean"
    audit.write_text(source, encoding="utf-8")
    out = run([lake, "env", "lean", "-j1", str(audit)], project, env)
    n = check_audit(out, axioms)
    print(f"Fresh project: {len(actual)} modules. Axioms checked for {n} declarations.", flush=True)
    return {"modules": len(actual), "axioms": axioms}


def compile_specification(project, prefix, env, temp, expected, invoke):
    """Compile the reviewed source directly with no project build output on the search path."""
    parts = [Path(p).absolute() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    local = project / ".lake/build/lib/lean"
    core = prefix / "lib/lean"
    external = [p for p in parts if p not in (local, core)]
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    pins = {x["name"] for x in manifest["packages"]}
    require(local in parts and core in parts and len(external) == len(pins) == 9, "Lean path")
    require(all(p.parts[-4:] == (".lake", "build", "lib", "lean") for p in external),
            "Unexpected external library directory")
    require({p.parts[-5] for p in external} == pins, "Unrecognized external dependency")
    trusted = os.pathsep.join(str(p) for p in [core, *external])
    # Use a fresh top-level module path as in the Palomar checker.
    alias = "PalomarCanonical" + secrets.token_hex(12)
    dest = temp / "standalone"
    leaf = dest / alias
    scratch = temp / "standalone-build" / alias
    scratch.mkdir(parents=True)
    exports = scratch / "Challenge.olean"
    log = invoke([str(prefix / "bin/lean"), "-j1", "-o", str(exports), "Challenge.lean"],
                 dict(env, LEAN_PATH=trusted))
    check_warnings(log, "separate specification", expected)
    children = {"Challenge.olean", "Challenge.olean.server", "Challenge.olean.private", "Challenge.ir"}
    # Only publish the four module parts. Keep auxiliary compiler files out of LEAN_PATH.
    leaf.mkdir(parents=True)
    hashes = {}
    for name in sorted(children):
        raw = scratch / name
        require(raw.is_file() and not raw.is_symlink(), "Missing module part: " + name)
        f = leaf / name
        shutil.copyfile(raw, f)
        f.chmod(0o444)
        hashes[name] = digest(f)
        require(hashes[name] == digest(raw), "Corrupted module part")
    require({p.name for p in leaf.iterdir()} == children and list(dest.iterdir()) == [leaf],
            "Unexpected files in the standalone search path")
    return alias + ".Challenge", dict(env, LEAN_PATH=str(dest) + os.pathsep + trusted), hashes


def materialize(project, book, prefix, env, temp, config):
    paths = run([str(prefix / "bin/lake"), "env", "/usr/bin/printenv", "LEAN_PATH", "PATH"],
                project, env).strip().splitlines()
    require(len(paths) == 2, "Could not resolve the Lean environment")
    exporter_env = dict(env, LEAN_PATH=paths[0], PATH=paths[1], LEAN_ABORT_ON_PANIC="1")
    alias, standalone_env, files = compile_specification(
        project, prefix, exporter_env, temp, len(book["targets"]),
        lambda args, e: run(args, project, e))
    entries = {"standalone": {"alias": alias, "artifacts": files}}
    for m in MODULES:
        path = temp / (m + ".export")
        module = alias if m == "Challenge" else m
        search = standalone_env if m == "Challenge" else exporter_env
        args = [str(prefix / "bin/leanexport"), module, "--", *export_names(config)]
        with path.open("xb") as f, subprocess.Popen(args, cwd=project, env=search,
                                                    stdout=subprocess.PIPE) as proc:
            try:
                entries[m] = inspect_export(proc.stdout, m, book, f.write)
            except BaseException:
                proc.kill()
                raise
            require(proc.wait() == 0, "Official export failed for " + m)
        path.chmod(0o444)
        require(digest(path) == entries[m]["sha256"], "Export changed on disk")
        print(m, "export:", entries[m]["bytes"], "bytes", entries[m]["sha256"], flush=True)
    require(entries["Challenge"]["definitions"] == entries["Solution"]["definitions"] ==
            sorted(book["definitions"]),
            "The exports do not cover the 84 model definitions")
    return entries


def compare(project, prefix, env, temp, config, entries):
    protected = protected_config(config, prefix, entries["standalone"]["alias"])
    settings = temp / "protected.json"
    settings.write_text(json.dumps(protected, indent=2) + "\n", encoding="utf-8")
    settings.chmod(0o444)
    out = run(comparator_args(prefix, temp), project, env, echo=True)
    verdict = check_verdict(0, out)
    for m in MODULES:
        require(digest(temp / (m + ".export")) == entries[m]["sha256"], "Export changed")
    require(json.loads(settings.read_bytes()) == protected, "Comparator configuration changed")
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", type=Path, required=True,
                        help="root of the official Lean 4.35.0 Linux distribution")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--packages", type=Path, help="trusted prepared .lake/packages directory")
    mode.add_argument("--fetch", action="store_true",
                      help="download the pinned dependencies and Mathlib cache into scratch space")
    parser.add_argument("--receipt", type=Path, help="write a new JSON file on success only")
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    book = check_source(src)
    paper = src.parent / "protective-withdrawal-v1.1.md"
    if paper.exists():
        require(digest(paper) == book["paper_sha256"], "Paper and proof index do not match")
    prefix = args.toolchain.resolve(strict=True)
    require(sys.platform == "linux", "Use a Linux VM with unprivileged user namespaces and bubblewrap")
    require(sys.version_info >= (3, 10), "Use Python 3.10 or newer")
    require(src not in (prefix, *prefix.parents) and os.pathsep not in str(prefix), "Invalid toolchain")
    if args.receipt:
        require(not args.receipt.exists() and not args.receipt.is_symlink(), "Receipt already exists")
    system = "/usr/bin:/bin:/usr/local/bin"
    for exe in ("bwrap", "git", "env"):
        require(shutil.which(exe, path=system), "Missing prerequisite " + exe)
    tools = {}
    for name in ("lean", "lake", "leanexport", "leanchecker", "con-ron", "nanoda_bin"):
        exe = (prefix / "bin" / name).resolve(strict=True)
        require(prefix in exe.parents and exe.is_file() and os.access(exe, os.X_OK), name)
        tools[name] = digest(exe)
    with tempfile.TemporaryDirectory(prefix="withdrawal-") as work:
        root = Path(work).resolve()
        home, project, temp = (root / x for x in ("home", "project", "check"))
        for d in (home, project, temp):
            d.mkdir()
        env = {"HOME": str(home), "PATH": str(prefix / "bin") + os.pathsep + system,
               "LEAN_NUM_THREADS": "1", "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1",
               "LC_ALL": "C.UTF-8", "TMPDIR": str(temp)}
        version = run([str(prefix / "bin/lean"), "--version"], root, env).strip()
        require("version 4.35.0," in version and REVISION[:12] in version, version)
        print(version, flush=True)
        # No project object, Lake configuration cache or downloaded build of this library is copied.
        for name in book["sources"]:
            dest = project / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src / name, dest)
        source_texts(project, book)
        if args.fetch:
            seed = root / "external"
            seed.mkdir()
            for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                shutil.copyfile(project / f, seed / f)
            run([str(prefix / "bin/lake"), "exe", "cache", "get"], seed, env, echo=True)
            packages = seed / ".lake/packages"
        else:
            packages = args.packages.resolve(strict=True)
        pins = dependencies(project, packages, env)
        (project / ".lake").mkdir()
        (project / ".lake/packages").symlink_to(packages, target_is_directory=True)
        config = expected_config(book)
        build = clean_build(project, book, prefix, env, temp)
        source_texts(project, book)
        results = materialize(project, book, prefix, env, temp, config)
        verdict = compare(project, prefix, env, temp, config, results)
        source_texts(project, book)
        source_texts(src, book)
        require(dependencies(project, packages, env) == pins, "Changed dependencies")
        require(all(digest(prefix / "bin" / n) == h for n, h in tools.items()), "Tool changed")
        receipt = dict(status="verified", project_build="empty at start", index_sha256=INDEX_SHA256,
                       verifier_sha256=digest(Path(__file__)), version=version, tools=tools,
                       packages=pins, build=build, exports=results, kernels=verdict,
                       paper_sha256=book["paper_sha256"])
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8") as out:
            json.dump(receipt, out, indent=2, sort_keys=True)
            out.write("\n")
    print("PASS: 11 paper groups, 48 target theorems, 146 closed proofs, three kernels.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"Verification failed: {exc}")
