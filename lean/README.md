# When Protection Requires Withdrawal

Lean companion to [Lior Isthmus, *When Protection Requires Withdrawal*, v1.1](../protective-withdrawal-v1.1.pdf)

[Proof guide](blueprint.md) · [Paper passages](../paper-lean-v1.1.tsv) · [Claim index](claims.yaml) · [Verification record](RESULTS.md) · [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000204&version=1) · [Registration details](PALOMAR.md)

## Reproduce the comparison

Use an ordinary account in a Linux VM with Python 3.10 or newer, Git, curl, SHA-256 utilities, Bubblewrap and the [official Lean 4.35.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.35.0). Bubblewrap needs unprivileged user namespaces. Some container configurations block them. Use a VM that supports them and keep sandboxing enabled.

Run **one** of the commands below in `lean/` with the pinned toolchain on `PATH`. Choose a new name for the optional receipt. The [driver](verify-all.py) copies the indexed sources into a fresh directory and removes the temporary build on exit. Both modes start with zero compiled project modules. Set `TMPDIR` on a filesystem with room for a new build, temporary files and both proof exports (about 482 MB for the two exports in our run).

The [local measurements](RESULTS.md#local-resource-use) include a complete run with a 984 MiB working volume, preinstalled external dependencies stored separately and a 5 GiB memory limit. A smaller 832 MiB volume filled up during export. Plan for additional space, especially when fetching dependencies.

### With prepared dependencies

We used this mode for the [clean verification](RESULTS.md). Set `PACKAGES` to a prepared `.lake/packages` directory containing the nine [pinned packages](lake-manifest.json) as siblings, including Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Supply clean Git checkouts with compatible external build artifacts. The toolchain and the external build cache are trusted inputs. Use a disposable, writable copy. Lake can refresh small files such as `package-lock.json.hash` even when the compiled dependencies are current. If the checkouts use shared Git object directories, those directories must also be visible inside the VM.

```sh
python3 -IB verify-all.py --toolchain "$(lean --print-prefix)" --packages "$PACKAGES" --receipt proof-receipt.json
```

### With downloads

If the nine external packages are unavailable locally, this mode asks Lake to obtain them and their cache in a separate temporary workspace. It needs network access and additional free space for the package cache. Our offline tests did not exercise the download step.

```sh
python3 -IB verify-all.py --toolchain "$(lean --print-prefix)" --fetch --receipt proof-receipt.json
```

### Checking the result

The verifier checks package revisions and Git status before and after the run. Its only output in the source directory is the receipt, if you choose to write it there.

From the root of the full companion, run `sha256sum -c SHA256SUMS` to check the paper, documentation and code. In this directory the same command checks the Lean companion alone.

A successful run ends with

```text
PASS: 11 paper groups, 48 target theorems, 146 closed proofs, three kernels.
```

The [local record](RESULTS.md) describes which path was exercised and which software was used. A failure in any step stops the run. The receipt records the hashes of the verifier, [proof index](proof-index.json), checker binaries and exports. It lists the package revisions, the 194 axiom reports, the indexed declarations found in the exports and the three kernel verdicts. The index contains the individual source hashes. In the full companion the driver checks the manuscript against the recorded paper hash. A code-only snapshot omits the manuscript, so its receipt carries that hash as a reference value. A successful `lake build` by itself establishes only the library build.

## What the command checks

1. Match the project sources and configuration against the [proof index](proof-index.json). Follow all explicit proof arguments from the 48 conclusions to all 146 closed proofs. The five numbered theorems and six supporting groups are all required.
2. Build the library, [specification](Challenge.lean) and [solution](Solution.lean) in that order. Check that the 470 expected project modules were produced and that Lake can revisit them with `--no-build`. The default library and the solution have no holes. Only the specification has 48 intentional `sorry` bodies marking the statements to compare. Its imports are restricted to Mathlib.
3. Run `#print axioms` on all 146 library conclusions and the 48 solution theorems. Compare each result with its recorded list. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
4. Recompile `Challenge.lean` with only Lean and the nine pinned dependencies on its search path. Expose the four resulting module files to `leanexport` under a fresh alias. Use the toolchain's `leanexport` to write the two inputs, starting from the [complete list](comparator.json) and the same primitive declarations as [Lean's comparison command](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/CLI/Check.lean#L439-L499). Require all 84 model definitions on both sides. Check the actual exported declarations for each statement and proof. The specification must have no dependency on a project proof.
5. Run the official `lake comparator` on those exports with Bubblewrap enabled. Require distinct acceptances from con-ron, NanoDa and Lean's default kernel, the Comparator success message and a zero exit status. Hash the exports again before recording success.

## Reading a proof

Pick a passage in the [proof guide](blueprint.md#paper-and-proof-index). The [specification](Challenge.lean) gives the hypotheses and quantifiers in terms of 84 definitions. The [solution](Solution.lean) gives the same types and applies the proofs. Within `ProtectiveWithdrawal.Cards`, `T_` names the proposition, `S_` proves it from explicit prerequisites, and `C_` supplies those prerequisites. The [dependency table](blueprint.md#proof-dependencies) lists them in proof order.

### A short route through the project

| Question | Check the statement | Read the closed proof |
|---|---|---|
| When does recurring relief fit a finite capacity? | [Theorem 3.1](ProtectiveWithdrawal/Cards/Theorems/T_eligibility.lean) | [`C_eligibility`](ProtectiveWithdrawal/Cards/Closed/C_eligibility.lean) |
| What changes when recovery is increased? | [Section 3.3](ProtectiveWithdrawal/Cards/Theorems/T_recovery.lean) | [`C_recovery`](ProtectiveWithdrawal/Cards/Closed/C_recovery.lean) |
| When can departments commit in advance? | [Theorem 4.1](ProtectiveWithdrawal/Cards/Theorems/T_commitment.lean) | [`C_commitment`](ProtectiveWithdrawal/Cards/Closed/C_commitment.lean) |
| How much time does a truthful mechanism need? | [Theorem C.1](ProtectiveWithdrawal/Cards/Theorems/T_delay.lean) | [`C_delay`](ProtectiveWithdrawal/Cards/Closed/C_delay.lean) |
| How does tolerance affect the delay? | [Theorem D.1](ProtectiveWithdrawal/Cards/Theorems/T_erasure.lean) | [`C_erasure`](ProtectiveWithdrawal/Cards/Closed/C_erasure.lean) |
| When can a reader decline a check? | [Theorem 6.1](ProtectiveWithdrawal/Cards/Theorems/T_followup.lean) | [`C_followup`](ProtectiveWithdrawal/Cards/Closed/C_followup.lean) |

The verifier removes its temporary build when it exits. For this optional inspection, use a separate working copy with the pinned dependencies. Run `lake build` in its `lean/` directory to keep a local library build. Save the following example outside the source tree and use `lake env lean -j1 /path/to/Inspect.lean` from that directory with the path to your file.

```lean
import ProtectiveWithdrawal

open ProtectiveWithdrawal.Cards
#print T_followup
#print axioms C_followup
```

The first query expands the proposition. The second lists the axioms used through its proof. The verification command makes the latter query for all the closed proofs and comparison theorems in a fresh project.

## Scope and proof choices

Use the [paper](../protective-withdrawal-v1.1.md) to judge whether the definitions and assumptions express the intended claims. The comparisons concern the mathematical results of Sections 2–6 and Appendices A–D. They leave the historical narrative, ethical judgments and the answers to Questions 5.1 and 6.2 open to separate examination. The five-reader result proves $2\le D_{\min}\le24$. Its exact value remains open.

### Interpreting three passages

* In [§4.1](../protective-withdrawal-v1.1.md#L358), [the negotiation theorem](ProtectiveWithdrawal/Cards/Theorems/T_negotiation.lean) gives a strict gain from dropping a nonempty list for every legal profile in which the other department stays within budget. Averaging strict gains over its finite support gives the same conclusion against any mixture of those actions. The [mixed equilibrium proof](ProtectiveWithdrawal/Cards/Solutions/S_mixed_zero_v1.lean) uses this argument.
* [Question 5.1](../protective-withdrawal-v1.1.md#L434-L442) asks about an exponent. In [Theorem D.1](ProtectiveWithdrawal/Cards/Theorems/T_erasure.lean) the lower bound has logarithmic coefficient $(K-1)/v+\gamma$. It exceeds the proposed $K/v$ by $\gamma-1/v$ when $\gamma>1/v$. The bounded remainder cannot close that gap as $a$ grows. For one offer per department the theorem includes the endpoint. The question for multiple offers remains open.
* [Question 6.2](../protective-withdrawal-v1.1.md#L519-L527) asks for the least deadline. The [five-reader proof](ProtectiveWithdrawal/Cards/Theorems/T_five.lean) gives both bounds. The [queue proof](ProtectiveWithdrawal/Cards/Theorems/T_five_backlog.lean) covers the construction of [Appendix B.4](../protective-withdrawal-v1.1.md#L730-L738).

### Model and constructions

- **Strategic decisions.** A unilateral deviation changes one reader's action with the allowance held fixed. A separate condition enforces the coordinator's capacity constraint. The [even-cycle example](ProtectiveWithdrawal/Cards/Closed/C_even.lean) shows why parity matters. The formulation draws on [Tau Ceti's pure-strategy equilibrium criterion](https://github.com/TauCetiProject/TauCeti/blob/2dff457a7e804ea7005581a0250ae2bf38c2f644/TauCeti/GameTheory/PureNash.lean). Its code is not imported. The rotation for Section 2.1 traverses the labels in the opposite direction from the paper’s construction and attains the same capacity.
- **Recovery.** At recovery 10.5, the [capacity theorem](ProtectiveWithdrawal/Cards/Closed/C_recovery.lean) gives the exact minimum 24.5. The value 29 in Section 3.1 concerns a different recovery rule. The calculation in Appendix A.3 has its own proof guide below.
- **Mechanisms.** Appendix C.5 uses finite differences for monotonicity. A single [mechanism](ProtectiveWithdrawal/Cards/Definitions/D_mechanism_v1.lean) must work on all permitted reports. The [erasure condition](ProtectiveWithdrawal/Cards/Definitions/D_erasure_v1.lean) compares joint laws of the roster and date. The lower bound at positive tolerance uses equal groups and leaves any remaining departments silent. The [finite count of rosters](ProtectiveWithdrawal/Cards/Closed/C_exact_names.lean) gives the first deadline satisfying that construction’s discount inequality. Other mechanisms may start earlier.
- **Work and scheduling.** The [expected-work calculation](ProtectiveWithdrawal/Cards/Theorems/T_work_process.lean) uses countable labels for possible reviews and assigns one parent to each follow-up. The [scheduling model](ProtectiveWithdrawal/Cards/Definitions/D_schedule_v1.lean) has no stochastic input. Each decision uses requests through the current day and refusals through the previous day. A matrix routes whole checks to individual workers. A check costs the original reader one slot and a substitute both slots. Returned checks require a substitute. Within each queue the relative deadline is the same for every check. The [FIFO theorem](ProtectiveWithdrawal/Cards/Closed/C_fifo.lean) identifies the cumulative queue test with a matching in arrival order for the same policy. Number arrivals and completions from zero within each queue. If $A(t)$ counts arrivals before day $t$, a check arriving on that day has a number $j$ with $A(t) \le j < A(t+1)$. The completion with number $j$ occurs on the unique day $u$ with $S(u) \le j < S(u+1)$, where $S$ counts completions. It satisfies $t+1 \le u \le t+D$. Conversely every completion has a matching arrival. The [realization lemma](ProtectiveWithdrawal/Cards/Theorems/T_realize.lean) turns sufficient reservations into actual completions while preserving first readings.
- **Block construction.** Low dates reserve a worker for a handover. [Figure 3](ProtectiveWithdrawal/Cards/Theorems/T_handover_example.lean) instantiates the slot rules with workers A, B and C at positions 0, 2 and 4. These are separate examples of the three types of shifts. The illustration does not prescribe three consecutive dates. When arrivals are below nominal demand the proof reduces only the first readings. In the five-reader example, blocks begin on days 0, 10, 20 and so on. Each block begins with a low date, whereas the paper places the low date at the end and treats day zero separately. A double reading can coincide with that date. This alignment preserves the bound of 19 days for returned checks and 24 days for all checks.

The [joint guarantee](ProtectiveWithdrawal/Cards/Closed/C_five_backlog.lean) gives both deadlines and the queue bound for a single policy in each case. In the general construction each reader has at most $4m+n$ pending ordinary checks. For five readers at rate $29/10$, the bound is seven. Separate results give the [queue estimates](ProtectiveWithdrawal/Cards/Closed/C_queue_sizes.lean), the [general deadlines](ProtectiveWithdrawal/Cards/Closed/C_uniform_blocks.lean) and the [bounds on the least five-reader deadline](ProtectiveWithdrawal/Cards/Closed/C_five.lean).

## The finite game in Appendix A.3

The state has fifteen loads in units of 3.5. A quiet round permits any allowance holder. A forced round specifies the holder and leaves four rounds of free choice. The loads must stay at most six throughout and return to at most four before the next possible request. A [winning state](ProtectiveWithdrawal/Cards/Closed/C_winning_states.lean) admits a single causal policy against all legal requests starting from that state. Every such state survives all the tests below. This argument does not assume that zero is winning.

1. The [quiet fixed point](ProtectiveWithdrawal/Cards/Closed/C_quiet_fixed.lean) follows from an [exact description by boxes](ProtectiveWithdrawal/Cards/Closed/C_quiet_boxes.lean). Each box contains all vectors bounded coordinate by coordinate by one corner. The proof checks both inclusions at every step and uses the same list for the fifth and sixth iterates. The [diagram checker](ProtectiveWithdrawal/Cards/Closed/C_box_count.lean) counts a union of boxes, including points in overlapping boxes just once. Applying it to the [fifteen layers](ProtectiveWithdrawal/Cards/Closed/C_quiet_data.lean) gives [1,918,868,854 distinct starting states](ProtectiveWithdrawal/Cards/Closed/C_quiet_count.lean).
2. From zero, [exactly 252 continuations](ProtectiveWithdrawal/Cards/Closed/C_all_replies.lean) after each first holder survive the five-day test and finish in the quiet fixed point. This counts distinct ordered words even when their final loads coincide.
3. The [packed representation](ProtectiveWithdrawal/Cards/Closed/C_packed_stages.lean) agrees with the original iteration. The [corner tests](ProtectiveWithdrawal/Cards/Closed/C_checked_corners.lean) certify that one family succeeds and the reflected family fails. At stage ten the [two box volumes](ProtectiveWithdrawal/Cards/Closed/C_wide_boxes.lean) are 30,181,884 and 30,487,396,241. Their sum is exactly $5^{15}$. The [counting argument](ProtectiveWithdrawal/Cards/Closed/C_count_from_corners.lean) rules out missing states and gives [30,181,884 survivors at stage ten](ProtectiveWithdrawal/Cards/Closed/C_stage_ten.lean) and [128,948 at stage eleven](ProtectiveWithdrawal/Cards/Closed/C_stage_eleven.lean).
4. A search supplies a table of natural-number ranks. The kernel checks the [first](ProtectiveWithdrawal/Cards/Closed/C_ranks_first.lean) and [second](ProtectiveWithdrawal/Cards/Closed/C_ranks_last.lean) ranges of slots. Each lookup checks the full stored state. A successful response to the indicated move must strictly decrease the rank. The [depth bound](ProtectiveWithdrawal/Cards/Closed/C_depth_barrier.lean) and downward closure then give [emptiness after twelve full iterations](ProtectiveWithdrawal/Cards/Closed/C_terminal.lean) on the original load vectors. The [policy argument](ProtectiveWithdrawal/Cards/Closed/C_lower_bridge.lean) explains why any feasible causal policy below 24.5 would have to survive these tests.

The [Python program](../verify-recovery.py) and its [recorded checkpoints](../VERIFICATION.md) give a separate computation. Lean verifies the mathematical checkpoints directly. The proof of emptiness by ranks is independent of both the intermediate counts and the Python implementation. The source code of the Python program has no correctness theorem here.

## Provenance and licenses

The archived [v1.1 paper and companion](https://doi.org/10.5281/zenodo.25473359) describe the earlier comparison of Theorem 3.1. This extension adds direct proofs for the cyclic gap convention, the real recovery estimates, the worked recovery example, the arbitrary outside-name construction, the finite bound for offers, the one-offer lower bounds and Figure 3. Three other existing results now have their own comparison targets. These cover the two exclusions, the three residues in each window and the passage from reservations to exact service.

The [formalization summary](formalization.yaml) records the role of AI and the scope of internal review. External peer review and registry admission are separate processes. The Lean and Python code, configuration and formalization metadata, including the machine input [proof-index.json](proof-index.json), use [Apache 2.0](../LICENSE-APACHE-2.0). The documentation and reports use [CC BY 4.0](../LICENSE-CC-BY-4.0.txt). See [LICENSE](LICENSE).
