"""Compare Theorem 3.1 using the installed release and a prepared project cache."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", type=Path, required=True, help="installed Lean 4.35.0 prefix containing bin")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    if sys.platform != "linux":
        raise SystemExit("Use an isolated Linux environment with networking disabled.")
    prefix = args.toolchain.resolve()
    if os.pathsep in str(prefix) or here == prefix or here in prefix.parents:
        raise SystemExit("Use a trusted toolchain outside the submitted project.")
    tools = ("lean", "lake", "leanexport", "leanchecker", "nanoda_bin", "con-ron")
    missing = [name for name in tools if not (prefix / "bin" / name).is_file()
               or not os.access(prefix / "bin" / name, os.X_OK)]
    if missing:
        raise SystemExit("Specify an installed full release with --toolchain. Missing " + ", ".join(missing))
    if any(here in (prefix / "bin" / tool).resolve().parents for tool in tools):
        raise SystemExit("A tool resolves to a path in the submitted project.")
    system_path = os.pathsep.join(["/usr/bin", "/bin", "/usr/local/bin"])
    for exe in ("bwrap", "git", "env"):
        if not shutil.which(exe, path=system_path):
            raise SystemExit(f"Missing system prerequisite {exe}")
    if (here / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise SystemExit("This script expects Lean 4.35.0.")
    pins = {
        "lake-manifest.json": "d9a0a01a044eb4aa4bfbe1012a752a65d25992baac716dacdb9f41bccd8337fb",
        "lakefile.toml": "c03eebea67131daeafe0c34d1085a4762a3e616774ad768f885999dbbc1edd90",
    }
    for name, digest in pins.items():
        p = here / name
        if p.is_symlink() or p.stat().st_size > 16384 or hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Unexpected pinned project file {name}")
    overrides = here / ".lake" / "package-overrides.json"
    if overrides.exists() or overrides.is_symlink():
        raise SystemExit("Remove workspace overrides in the isolated comparison checkout.")
    dependencies = json.loads((here / "lake-manifest.json").read_bytes())["packages"]
    if not all((here / ".lake" / "packages" / dep["name"]).is_dir() for dep in dependencies):
        raise SystemExit("Prepare the pinned project dependencies and their cache first.")
    config = json.loads((here / "comparator.json").read_bytes())
    if config != {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": ["ProtectiveWithdrawal.Cards.recurring_relief"], "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
    }:
        raise SystemExit("Unexpected Comparator configuration for Theorem 3.1.")
    config["external_kernels"] = {"nanoda": [str(prefix / "bin" / "nanoda_bin")],
                                  "con-ron": [str(prefix / "bin" / "con-ron")]}
    with tempfile.TemporaryDirectory() as tmp:
        env = {"HOME": tmp, "PATH": str(prefix / "bin") + os.pathsep + system_path,
               "LEAN_NUM_THREADS": "1", "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1"}
        version = subprocess.check_output([prefix / "bin" / "lean", "--version"], cwd=here, env=env, text=True)
        if "version 4.35.0," not in version or "eb6cafb7290e" not in version:
            raise SystemExit("Toolchain revision mismatch.")
        cfg = Path(tmp) / "comparator.json"
        cfg.write_text(json.dumps(config, indent=2) + "\n")
        subprocess.run([prefix / "bin" / "lake", "comparator", "--config", cfg], cwd=here, env=env, check=True)


if __name__ == "__main__":
    main()
