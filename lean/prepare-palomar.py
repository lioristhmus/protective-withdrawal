#!/usr/bin/env python3
"""Write a code-only snapshot to a new directory. This program never invokes Git or a service."""
# Copyright 2026 Lior Isthmus
# SPDX-License-Identifier: Apache-2.0

from pathlib import Path
import argparse
import hashlib
import json
import re
import runpy

LICENSE_SHA256 = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"


def check(test, reason):
    if not test:
        raise ValueError(reason)


def read(base, name, expected):
    f = base / name
    check(f.resolve(strict=True) == f and f.is_file() and base in f.parents, name)
    check(f.stat().st_size < 2**20, name)
    data = f.read_bytes()
    check(hashlib.sha256(data).hexdigest() == expected, "Checksum mismatch: " + name)
    return data


def payload(base):
    hashes = {}
    for line in (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, n = line.split("  ", 1)
        check(n not in hashes and re.fullmatch("[0-9a-f]{64}", h), "Invalid checksum record")
        hashes[n] = h
    verifier = "verify-all.py"
    read(base, verifier, hashes[verifier])
    book = runpy.run_path(str(base / verifier))["check_source"](base)
    keep = set(book["sources"]) | {verifier, "formalization.yaml", "proof-index.json", ".gitignore"}
    check(keep <= set(hashes), "Missing files in the manifest")
    output = {"LICENSE": read(base.parent, "LICENSE-APACHE-2.0", LICENSE_SHA256)}
    for n in sorted(keep):
        data = read(base, n, hashes[n])
        check(not data.startswith(b"version https://git-lfs.github.com/"), n)
        if n.endswith(".lean"):
            check(data.startswith(b"module\n") and len(data.splitlines()) <= 10000, n)
        if n == "Challenge.lean":
            check(len(data.splitlines()) <= 1000 and len(data) <= 100 * 1024, n)
        if n == "formalization.yaml":
            check(len(data) <= 256 * 1024 and b'license: "Apache-2.0"' in data, n)
        output["lean/" + n] = data
    conf = json.loads(output["lean/comparator.json"])
    check(len(conf["theorem_names"]) == 48 and not conf["definition_names"], "Incomplete target set")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new directory outside this repository")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    destination = args.output.resolve()
    check(base.parent not in (destination, *destination.parents), "Choose a sibling or another directory")
    files = payload(base)
    destination.mkdir(exist_ok=False)
    for name, data in files.items():
        f = destination / name
        f.parent.mkdir(parents=True, exist_ok=True)
        with f.open("xb") as out:
            out.write(data)
        check(f.read_bytes() == data, name)
    print(f"Wrote {len(files)} files. Project directory: lean/")


if __name__ == "__main__":
    main()
