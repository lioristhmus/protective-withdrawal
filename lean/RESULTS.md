# Verification record

This record covers the extended Lean companion to [version 1.1](../protective-withdrawal-v1.1.pdf). The paper and its [archived supplement](https://doi.org/10.5281/zenodo.25473359) predate the complete comparison. The [machine-readable record](verification.json) gives the input hashes, the proof inventory and the kernel results for two complete comparisons.

## What passed locally

| Test | Result |
|---|---|
| Scope | All 11 groups in the [paper index](claims.yaml), including the five numbered theorems |
| Clean project build | 467 internal modules, the library root, the specification and the solution |
| Separate specification | 4,497 modules in the import closure, including the specification, with zero project imports |
| Statement check | 84 model definitions and 48 theorem types agree after ignoring binder names and metadata |
| Axioms | 146 closed proofs and 48 comparison theorems match their indexed axiom lists |
| Proof export | All 146 propositions, 146 constructions and 146 closed theorems occur in the solution export |
| Comparator | All 48 targets in one invocation, exit status 0 on both runs |
| Kernels | con-ron, NanoDa and Lean's default kernel each accepted the solution |
| Negative test | Changing the even-cycle hypothesis from $1\le k$ to $2\le k$ on one side caused rejection |

The negative test ran on a scratch copy. It changed one statement and left the proof alone. The resulting type mismatch was rejected before proof acceptance. The production solution and library have no proof holes. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Each full comparison used the exact `theorem_names` list in [comparator.json](comparator.json).

## What the comparison covers

Each of the 48 statements has an explicit type in [Challenge.lean](Challenge.lean). The [solution](Solution.lean) gives those types in the library's environment. An independent run of the Lean compiler built the specification with no library from this project on the search path. The proof inventory was read from the actual exports. [The declaration table](../paper-lean-v1.1.tsv) has 49 rows because two passages use one calculation. A reader can use the table to assess the translation of the paper into mathematics and Lean.

## First run with a staged build

On Linux ARM64 we used the [official Lean 4.35.0 tools](https://github.com/leanprover/lean4/releases/tag/v4.35.0) and the nine pinned external dependencies. The first rebuild started with no project artifacts and used read-only external packages with temporary Lake path overrides. The build was split across resource-limited jobs. Each checked module was reused only after its source and artifact hashes had been verified. A subsequent `--no-build` pass checked that Lake considered the build current. The solution and library compiled without warnings. Only the specification emitted the expected 48 placeholder warnings.

The same [verifier](verify-all.py) supplied the input checks, declaration audit, export target order, standalone compilation, protected kernel configuration and strict acceptance test. Two official `leanexport` runs produced 89,235,597 bytes for the statement and 392,436,249 bytes for the solution. The official `lake comparator` read both inputs inside a separate offline Linux guest, with Bubblewrap active. The inputs were mounted read-only and their checksums were verified before and after the run. Exact byte counts and hashes refer to this run. Different installations can serialize equivalent inputs differently.

## Second run from an empty project

We also ran the [verification driver](verify-all.py) with `--packages` in one supervised offline job on Linux ARM64. The build received zero project artifacts. Lake resolved the nine pinned, read-only external packages through temporary path overrides. A writable scratch directory held the cache metadata that Lake needed. Git could read each checkout’s shared object directory. No project module came from that cache. Lake built all 468 library modules including the root, then compiled the specification and solution. The verifier obtained the same 194 axiom lists and checked the same inventory of exported declarations.

The local container could not create the namespaces that Bubblewrap requires. A local adapter routed the final command to an isolated Linux guest with all input files mounted read-only. Both runs used the official binaries. We checked the file hashes again at the guest boundary. The two runs produced identical SHA-256 digests for both exports. The second run took 12,975.9 seconds, including 10,861.5 seconds for the guest comparison. These times reflect a single CPU and software emulation.

[Run the command](README.md#reproduce-the-comparison) directly inside a Linux VM where Bubblewrap works. Our tests used preinstalled dependencies. The networked `--fetch` setup and the registry's own infrastructure were outside these tests.

### Local resource use

Both comparison jobs ran offline with one CPU, a 5 GiB memory limit and no swap. The cgroup peak reached that limit in each run, including temporary files and file cache. Neither job incurred an out-of-memory kill. The first job, using a staged library, took 11,034.5 seconds. The second included the clean build. An earlier clean attempt ran out of temporary space on an 832 MiB working volume during export. The complete run used a 984 MiB working volume with the external dependencies stored separately. These measurements describe the test environment. Leave headroom for a different platform or dependency cache.

### Additional test with writable packages

In a separate test we created nine fresh Git checkouts using local objects at the same pinned revisions. We used the standard package layout without Lake path overrides. The test checked 70 direct Mathlib imports against the prepared dependency cache. The standalone export covered all 48 theorem statements and all 84 definitions. Its SHA-256 digest matched the first run. This test stopped at the specification export.

### Acceptance lines from the second run

The following lines come from the official comparison. The declaration count includes dependencies and auxiliary results. Both runs checked the same 48 target names. The [machine-readable record](verification.json) includes the acceptance lines and times for each run.

```text
Running con-ron kernel on solution
con-ron: accepted 30325 declarations (--verified)
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Registry preparation

The local source checks used [PalomarSubmission at the recorded revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92). The license detector recognized Apache 2.0 in the code snapshot. The source and metadata checks accepted 470 Lean files and a configuration with 48 target names. The statement file is above the suggested review size and below both hard limits. See [how to prepare the snapshot](PALOMAR.md) for details.

These findings cover formal statements and their proofs. They do not decide whether those statements express the intended mathematics, settle Questions 5.1 or 6.2, certify the separate Python programs or establish any historical or normative claim. The [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000204&version=1) documents the subsequent [registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51070287571) and automated review. Registration does not establish independent scholarly peer review.
