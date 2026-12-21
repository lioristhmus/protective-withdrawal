"""Export a code-only Palomar candidate from this Lean companion. No Git operations."""
import argparse
import hashlib
import json
from pathlib import Path
import re

LICENSE_SHA = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"
FILES = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
         "formalization.yaml", "verify-comparator.py", ".gitignore", "Challenge.lean", "Solution.lean", "ProtectiveWithdrawal.lean"}
MODULE = re.compile(r"ProtectiveWithdrawal/Cards/(?:Closed|Definitions|Theorems|Solutions)/[A-Za-z0-9_]+\.lean")

def require(ok, reason):
    if not ok:
        raise SystemExit(str(reason))

def read(base, name):
    file = base / name
    require(file.is_file() and not file.is_symlink() and file.resolve() == file,
            f"Missing or indirect file {name}")
    require(file.stat().st_size <= 1_048_576, f"Unexpected file size for {name}")
    return file.read_bytes()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def check_modules(files):
    sources = {name[5:-5].replace("/", "."): body.decode("utf-8")
               for name, body in files.items() if name.startswith("lean/") and name.endswith(".lean")}
    def imports(name):
        return re.findall(r"^(?:public )?(?:meta )?import (\S+)", sources[name], re.M)
    require(len(sources) == 449, "Incomplete Lean inventory")
    direct = imports("Challenge")
    require(direct and all(d.startswith("Mathlib.") for d in direct), "Unexpected Challenge imports")
    require(imports("Solution") == ["ProtectiveWithdrawal.Cards.Closed.C_eligibility"], "Unexpected proof target")
    remaining = ["ProtectiveWithdrawal"]
    reached = set()
    while remaining:
        name = remaining.pop()
        if name in reached:
            continue
        require(name in sources, "Missing local module " + name)
        reached.add(name)
        for dep in imports(name):
            require(dep not in {"Challenge", "Solution"}, "Interface imported by default target")
            if dep.startswith("ProtectiveWithdrawal."):
                remaining.append(dep)
    require(reached == set(sources) - {"Challenge", "Solution"}, "Unreachable proof module")

def payload(base, licence):
    legal = read(licence.parent, licence.name)
    require(digest(legal) == LICENSE_SHA, "Expected the complete Apache 2.0 text from the paper repository")
    result = {"LICENSE": legal}
    seen = set()
    for line in read(base, "SHA256SUMS").decode().splitlines():
        checksum, name = line.split("  ", 1)
        require(name not in seen and re.fullmatch("[a-f0-9]{64}", checksum), "Invalid inventory")
        seen.add(name)
        if name not in FILES and not MODULE.fullmatch(name):
            require(name in {"README.md", "LICENSE", "claims.yaml", "blueprint.md",
                             "PALOMAR.md", "prepare-palomar.py"}, name)
            continue
        data = read(base, name)
        require(checksum == digest(data), f"Checksum mismatch for {name}")
        require(not data.startswith(b"version "), name)
        if name.endswith(".lean"):
            require(data.startswith(b"module\n") and len(data.splitlines()) <= 10000, name)
        if name == "Challenge.lean":
            require(len(data.splitlines()) <= 100 and len(data) <= 32768, name)
        result["lean/"+name] = data
    require(FILES <= seen and any(MODULE.fullmatch(name) for name in seen), "Incomplete source inventory")
    cfg = json.loads(result["lean/comparator.json"])
    check_modules(result)
    require(cfg == {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": ["ProtectiveWithdrawal.Cards.recurring_relief"], "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
    }, "Unexpected Comparator configuration")
    require(result["lean/lean-toolchain"].strip() == b"leanprover/lean4:v4.35.0", "Unexpected release")
    for dep in json.loads(result["lean/lake-manifest.json"])["packages"]:
        require(dep["type"] == "git" and re.fullmatch("[0-9a-f]{40}", dep["rev"]), dep["name"])
        require(re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", dep["url"]), dep["url"])
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory outside the repository")
    parser.add_argument("--license-file", type=Path, help="path to the original LICENSE-APACHE-2.0")
    parser.add_argument("--check", action="store_true", help="only compare an existing export")
    a = parser.parse_args()
    base = Path(__file__).resolve().parent
    licence = a.license_file.absolute() if a.license_file else base.parent / "LICENSE-APACHE-2.0"
    files = payload(base, licence)
    require(not a.output.is_symlink(), "Refusing a symlink destination")
    out = a.output.resolve()
    require(out.resolve() == out and out != base.parent and base.parent not in out.parents,
            "Use a direct path outside the source tree")
    if not a.check:
        out.mkdir(exist_ok=False)
        for name, data in files.items():
            dst = out / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            with dst.open("xb") as f:
                f.write(data)
    require(out.is_dir(), "Missing export")
    found = set()
    for entry in out.rglob("*"):
        name = entry.relative_to(out).as_posix()
        require(not entry.is_symlink(), name)
        if entry.is_dir():
            require(any(path.startswith(name+"/") for path in files), name)
            continue
        require(name in files and read(out, name) == files[name], name)
        found.add(name)
    require(found == set(files), "Incorrect export")
    print(f"Verified {len(found)} files, including {sum(n.endswith('.lean') for n in found)} Lean sources.")
    print("The license is byte-identical to the Apache-2.0 file distributed with the paper. No Git changes.")

if __name__ == "__main__":
    main()
