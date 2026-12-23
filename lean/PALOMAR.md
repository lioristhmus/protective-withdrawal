# Comparing the complete set of results

[Palomar registered all 48 statements](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000204&version=1) on 22 December 2026 under `PALOMAR-2026-12-22-000204`, version 1. The [formatted specification](https://palomar-registry.org/render?id=PALOMAR-2026-12-22-000204&version=1) lists the comparison targets. The [solution](https://github.com/lioristhmus/protective-withdrawal/blob/5c60ed96401a4938688ec94e6df218f255e536e5/lean/Solution.lean) supplies the proofs.

[Paper on Hexagon](https://hexagonmath.org/2612.06372v1) · [Paper archive](https://doi.org/10.5281/zenodo.25473359) · [Extended Lean companion](https://github.com/lioristhmus/protective-withdrawal/releases/tag/lean-v1.1.2)

[Run the verifier](README.md#reproduce-the-comparison) · [Verification record](RESULTS.md) · [Specification](Challenge.lean) · [Solution](Solution.lean) · [Configuration](comparator.json) · [Metadata](formalization.yaml)

## Local verification

One configuration names all 48 conclusions. The specification reproduces the reviewed definitions and proposition types in a separate module. It defines the model and writes out every theorem type. It imports only Mathlib modules. The solution imports the library and proves the same statements by applying its closed theorems. The setting `definition_names: []` leaves no missing definitions for a solver to fill. Definitions reached from the theorem statements retain their bodies. See the [Lean 4.35.0 comparison code](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/CLI/Check.lean#L439-L538).

Run [verify-all.py](verify-all.py) with the [documented prerequisites](README.md#reproduce-the-comparison). The verifier compiles the specification with no project modules on the Lean search path. It exposes the four compiled module files to `leanexport` under a fresh top-level alias. It registers the two bundled external kernels in a temporary configuration, using the paths inside the selected toolchain. `comparator.json` itself contains no executable paths. An independent reader should compare the specification with the [statement index](blueprint.md#paper-and-proof-index), especially the order of the quantifiers in the deadline results.

## Prepare a single snapshot

The release repository holds CC BY 4.0 material and Apache 2.0 code. The [submission rules](https://palomar-registry.org/how-to-submit) require a single detectable repository license for the submitted snapshot. Preserve the paper repository and release tags. From `lean/` the following command writes the licensed code and metadata into a **new sibling directory**.

```sh
python3 -IB prepare-palomar.py ../../withdrawal-code
```

The [preparation script](prepare-palomar.py) reads an explicit file list, verifies hashes and creates 479 files. The snapshot has a single root `LICENSE` with the full Apache 2.0 text and the same source files, configuration, metadata and verification script in `lean/`. The paper, figures and narrative documentation remain in the companion under their original terms. In the code-only snapshot the verifier reports the reference hash of the absent manuscript. Use the full companion to check the manuscript itself. This script creates no commit and sends no data.

## Registered snapshot

| Field | Value |
|---|---|
| Source | [5c60ed96401a4938688ec94e6df218f255e536e5](https://github.com/lioristhmus/protective-withdrawal/tree/5c60ed96401a4938688ec94e6df218f255e536e5) |
| Project directory | `lean` |
| Configuration in that directory | `comparator.json` |
| Metadata from the repository root | `lean/formalization.yaml` |
| Modules | `Challenge` and `Solution` |
| License | `Apache-2.0` |
| Scope | All 48 entries of `theorem_names` in one configuration |

The two modules share the namespace `ProtectiveWithdrawal.Cards`. Every Lean source begins with `module`. The specification has 987 physical lines and 65,286 bytes. It exceeds the suggested review size of 300 lines or 32 KiB and stays within the hard limits of 1,000 lines and 100 KiB. The [official policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) also applies to unused files and transitive imports. The [Tau Ceti example](https://github.com/TauCetiProject/TauCeti/blob/2dff457a7e804ea7005581a0250ae2bf38c2f644/TauCeti/GameTheory/PureNash.lean) informed the formulation of equilibrium. The project has no Tau Ceti import.

The [preflight run](https://github.com/lioristhmus/protective-withdrawal/actions/runs/51058070472) and [registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51070287571) checked the same source commit. The registry records the comparison and its [automated review](https://palomar-registry.org/about). Readers can use the [proof guide](blueprint.md#paper-and-proof-index) to compare the hypotheses of each formal statement with the paper.
