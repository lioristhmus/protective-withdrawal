# Comparing the complete set of results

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

## Fields for a future submission

| Field | Value |
|---|---|
| Source | A public repository snapshot containing the prepared files at an immutable full commit ID |
| Project directory | `lean` |
| Configuration in that directory | `comparator.json` |
| Metadata from the repository root | `lean/formalization.yaml` |
| Modules | `Challenge` and `Solution` |
| License | `Apache-2.0` |
| Scope | All 48 entries of `theorem_names` in one configuration |

The two modules share the namespace `ProtectiveWithdrawal.Cards`. Every Lean source begins with `module`. The specification has 987 physical lines and 65,286 bytes. It exceeds the suggested review size of 300 lines or 32 KiB and stays within the hard limits of 1,000 lines and 100 KiB. The [official policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) also applies to unused files and transitive imports. The [Tau Ceti example](https://github.com/TauCetiProject/TauCeti/blob/2dff457a7e804ea7005581a0250ae2bf38c2f644/TauCeti/GameTheory/PureNash.lean) informed the formulation of equilibrium. The project has no Tau Ceti import.

If publication is authorized, use a separate code snapshot, for example a branch of the paper repository containing exactly these files. Verify the public commit against the prepared files before supplying its identifier. Recheck the current rules, review any public identity and consent fields and confirm the complete theorem list in the registry record. A future submission must pass the service's own build and review. Time and memory limits on that service can differ. [Palomar describes what its review establishes](https://palomar-registry.org/about). A local run carries no external decision.
