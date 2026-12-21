# Theorem 3.1 for Palomar

This is a local submission candidate for [Palomar](https://palomar-registry.org/about). Its only comparison target is `ProtectiveWithdrawal.Cards.recurring_relief`, the scheduling theorem in [Lior Isthmus, *When Protection Requires Withdrawal*, v1.0](https://github.com/lioristhmus/protective-withdrawal/blob/c46cc513720dff00a2daa8a61ed858d044b280c9/protective-withdrawal-v1.0.md). The [formalization metadata](formalization.yaml) records authorship, automation, review, sources, and the scope of the larger library.

## What to read

On a cycle of $2k+1$ readers with $k\ge 1$, each potential requester needs enough eligible allowance holders. The time between requests is at least $g\ge 3$ rounds, even when different readers ask. A holder can be authorized for a reader only if that reader is at odd clockwise distance from the holder. Their number decides whether a causal policy can keep the loads bounded. Their positions decide whether the least possible capacity equals the sharp lower bound when everyone may request relief.

- [Challenge](Challenge.lean) gives the model and all hypotheses independently, importing three Mathlib modules. Its one intentional `sorry` marks the statement to be compared. All definitions have bodies. At 100 lines and under 32 KiB, the statement meets the size conditions for inline display.
- [Solution](Solution.lean) imports the [closed theorem](ProtectiveWithdrawal/Cards/Closed/C_eligibility.lean) and applies it directly. It repeats the name and the full type in the Challenge. The two interfaces must be built and inspected separately because they declare the same names.
- [Comparator configuration](comparator.json) selects one theorem and permits only `propext`, `Quot.sound` and `Classical.choice`. The [default library](ProtectiveWithdrawal.lean) has no dependency on either interface.
- The count test and the upper bound allow any set of requesters, including the empty set. For the sharp test, a cyclic window can wrap around the origin and revisit positions. A singleton has gap equal to the cycle length. An empty eligible set fails the test.

## How the proof fits together

The quantifier order matters. In `PWFeasible`, the policy is chosen before the request stream. Causality applies even to two streams whose later requests differ. For a request in round $t$, the roster responds in round $t$. A second request is legal at $t+g$.

1. **Count.** Let one reader [ask every $g$ rounds](ProtectiveWithdrawal/Cards/Solutions/S_policy_count_v1.lean). Bounded loads force enough distinct eligible holders. Conversely, [choosing a least-used eligible holder](ProtectiveWithdrawal/Cards/Solutions/S_greedy_count_v1.lean) keeps the prefix counts of any two holders within two. Taking differences of prefixes gives an interval discrepancy of at most four. The [load estimate](ProtectiveWithdrawal/Cards/Solutions/S_spread_load_v1.lean) yields capacity $4k(k+1)$. Since loads are integral, the [least feasible integer](ProtectiveWithdrawal/Cards/Solutions/S_eligibility_v1.lean) also minimizes over real capacities.
2. **Necessity at the lower bound.** Among all legal histories, choose one at which the [sum of the loads is maximal](ProtectiveWithdrawal/Cards/Solutions/S_quiet_tail_v1.lean). No later recovery can be wasted. After a quiet continuation, compare the next $g$ quiet rounds with a branch that starts with a request. Assume $B\le 4k+1$. On the quiet tail a load must reach $3k+1$. The requirement that another $k$ units fit then forces $B=4k+1$. Separately, the [quiet holders move around the cycle in a fixed direction](ProtectiveWithdrawal/Cards/Solutions/S_quiet_window_v1.lean). The holder chosen for the request must occur among those $g$ holders, giving the window condition.
3. **Sufficiency at the lower bound.** Start from a [rotation](ProtectiveWithdrawal/Cards/Solutions/S_rotation_v1.lean). On a request, [move the first eligible date to the front](ProtectiveWithdrawal/Cards/Solutions/S_window_lift_v1.lean) and catch up before the next possible request. An auxiliary load path bounds the actual loads from zero by $4k+1$.

The [assembly](ProtectiveWithdrawal/Cards/Closed/C_eligibility.lean) applies the six proved ingredients to the statement in [T_eligibility](ProtectiveWithdrawal/Cards/Theorems/T_eligibility.lean). The two comparison modules expose that statement directly.

## Local verification

On 21 December 2026, Lean 4.35.0's `lake comparator` matched the Challenge and Solution for `ProtectiveWithdrawal.Cards.recurring_relief` and checked the permitted axioms. In the same run, con-ron, nanoda and Lean's default kernel each accepted the exported proof. Comparator exited with status 0. A control run with different theorem statements failed at the comparison step.

The local check used the [export input mode](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/CLI/Check.lean#L690-L744). The two modules were built separately in an offline Linux environment, with local paths to the nine pinned packages. The release's `leanexport` produced both inputs using Comparator's declaration list. After a SHA-256 check, the files were passed to `lake comparator` with `--challenge-from-export` and `--solution-from-export`. Bubblewrap isolated the kernel checks. The [reproduction script](verify-comparator.py) lets Comparator build and export both modules itself.

Lean reported the same theorem type and the same bodies and types for all eleven local definitions. The proof term in Solution points directly to `C_eligibility`. The transitive imports of Challenge comprised 2,455 external modules and no other module from this project. Every external name matched Lean core or the source inventory of Mathlib and its pinned dependencies.

A separate local test used `Lean.Kernel.Environment.replay` on Solution and its 34 local dependencies. The starting environment contained only their external imports. Lean checked 350 declarations, including the two theorems `C_eligibility` and `recurring_relief`. Its replay procedure skips one compiler-generated implementation helper, `counts._unsafe_rec`. The check accepted a proof of `True` and rejected the same term offered as a proof of `False`.

## Reproduce the builds and check the axioms

In a prepared Linux environment with the pinned toolchain and dependencies, run these commands from the Lean project. The first command checks the companion library. The other two check the interfaces separately. The Challenge emits one expected placeholder warning.

```sh
export LEAN_NUM_THREADS=1
lake --no-cache build
lake --no-cache build +Solution:olean
lake --no-cache build +Challenge:olean
```

To check the proof's axioms, save the following as a separate Lean file and run `lake env lean -j1` with its path. The expected list contains only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import Solution
#print axioms ProtectiveWithdrawal.Cards.recurring_relief
```

## Run Comparator

[verify-comparator.py](verify-comparator.py) follows the [Palomar starter](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh). It expects a prepared cache, Linux namespaces, Bubblewrap and the full release toolchain including `leanexport`, `leanchecker`, `nanoda_bin` and `con-ron`. It registers the two external kernels only in a temporary configuration. Use an isolated Linux environment without network access, credentials or private mounts. Have Git and `env` available along with the pinned packages in `.lake/packages`. Set `LEAN_PREFIX` to the trusted release directory containing `bin`. Use a fresh checkout without workspace overrides. The script checks the Lakefile and manifest against their pinned hashes. It uses a temporary home directory and supplies a restricted environment to its subprocesses.

```sh
python3 -I -B verify-comparator.py --toolchain "$LEAN_PREFIX"
```

The [policy snapshot](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md) and [starter](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) were checked on 20 December 2026. Palomar's own verification, licence detection, rendering and review remain outstanding. The [minimum supported version](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) was 4.35.0-rc2 at preparation. The pinned 4.35.0 release meets it and matches Mathlib. Rendering is best effort outside the current [Verso support window](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json).

## Prepare the repository snapshot

The paper repository has a dual-licence notice at its root. Palomar checks the repository root even when the selected project is a subdirectory. To retain both licences, use a separate code-only branch in the same repository for the proposed registration. The branch should contain precisely the following export, with a single complete Apache-2.0 `LICENSE` at the root and the project in `lean/`. Keep the CC BY 4.0 manuscript, figures and companion reports in the paper branch. The v1.0 tag continues to identify the paper.

From this directory in the paper checkout, choose an unused path outside the repository and run

```sh
python3 -I -B prepare-palomar.py ../../protective-withdrawal-palomar
python3 -I -B prepare-palomar.py --check ../../protective-withdrawal-palomar
```

[The exporter](prepare-palomar.py) checks the selected files against [SHA256SUMS](SHA256SUMS) and copies the paper repository's [Apache licence](../LICENSE-APACHE-2.0) verbatim. It does not create or modify a Git branch. Check a fresh export before adding Git metadata or build output. The exported tree contains the substantive formalization and the local Comparator script. It needs no separate proof repository.

## Submission fields

Once the author elects to publish that snapshot, record its public commit and use [the submission form and instructions](https://palomar-registry.org/how-to-submit). Recheck the [current policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), especially sections 2, 3, 4 and 6. Paths below are relative to the repository root.

| Field | Value |
|---|---|
| Repository | [lioristhmus/protective-withdrawal](https://github.com/lioristhmus/protective-withdrawal) |
| Revision | Full 40-character lowercase SHA of the public code snapshot |
| Selected project | `lean` |
| Comparator path | `lean/comparator.json` |
| Metadata path | `lean/formalization.yaml` |
| Licence | `Apache-2.0` |
| Author and responsible maintainer | Lior Isthmus |
| Submission kind | Ordinary substantive development |

Use the paper revision only as the bibliographic source. Check the preview against the one theorem above. The authorised human submitter must confirm the requested declarations at submission. No submission or registration is claimed here.
