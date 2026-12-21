# When Protection Requires Withdrawal

Lean companion to [Lior Isthmus, *When Protection Requires Withdrawal*, v1.0](../protective-withdrawal-v1.0.pdf). The [manuscript](../protective-withdrawal-v1.0.md) fixes the numbering and the meanings of the parameters.

[Proof guide](blueprint.md) · [Paper-to-Lean index](claims.yaml) · [Verification summary](formalization.yaml) · [Palomar candidate](PALOMAR.md) · [Checksums](SHA256SUMS)

## Reading a proof

Start with a result in the [proof guide](blueprint.md). Open its statement to see every quantifier and hypothesis. Each `T_` declaration names a proposition. The corresponding `S_` theorem proves it using explicitly listed lemmas. The `C_` theorem supplies those proofs and gives the final result. All three use the namespace `ProtectiveWithdrawal.Cards`.

The project uses Lean 4.35.0 and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [Lake manifest](lake-manifest.json) pins the direct and transitive dependencies. In an isolated environment with this toolchain and the dependencies already available, run the following from the directory containing this file. The first command checks the files against the inventory.

```sh
sha256sum -c SHA256SUMS
LEAN_NUM_THREADS=1 lake --no-cache build
```

The default target contains all the proved mathematical results. [Solution](Solution.lean) gives Theorem 3.1 with its full type for separate comparison. [Challenge](Challenge.lean) states the same result independently and has one intentional placeholder. Neither interface is imported by the default target. The [comparison guide](PALOMAR.md) records the successful local check of Theorem 3.1 by Comparator and three kernels, and explains how to repeat it.

### A short route through the project

| Question | Check the statement | Read the closed proof |
|---|---|---|
| When does recurring relief fit a finite capacity? | [Theorem 3.1](ProtectiveWithdrawal/Cards/Theorems/T_eligibility.lean) | [`C_eligibility`](ProtectiveWithdrawal/Cards/Closed/C_eligibility.lean) |
| What changes when recovery is increased? | [Section 3.3](ProtectiveWithdrawal/Cards/Theorems/T_recovery.lean) | [`C_recovery`](ProtectiveWithdrawal/Cards/Closed/C_recovery.lean) |
| When can departments commit in advance? | [Theorem 4.1](ProtectiveWithdrawal/Cards/Theorems/T_commitment.lean) | [`C_commitment`](ProtectiveWithdrawal/Cards/Closed/C_commitment.lean) |
| How much time does a truthful mechanism need? | [Theorem C.1](ProtectiveWithdrawal/Cards/Theorems/T_delay.lean) | [`C_delay`](ProtectiveWithdrawal/Cards/Closed/C_delay.lean) |
| How does tolerance affect the delay? | [Theorem D.1](ProtectiveWithdrawal/Cards/Theorems/T_erasure.lean) | [`C_erasure`](ProtectiveWithdrawal/Cards/Closed/C_erasure.lean) |
| When can a reader decline a check? | [Theorem 6.1](ProtectiveWithdrawal/Cards/Theorems/T_followup.lean) | [`C_followup`](ProtectiveWithdrawal/Cards/Closed/C_followup.lean) |

To inspect one result, save the following as a Lean file outside the source tree. After the build, run `lake env lean -j1` with the path to that file from this directory.

```lean
import ProtectiveWithdrawal

open ProtectiveWithdrawal.Cards
#print T_followup
#print axioms C_followup
```

The first query expands the proposition. The second lists the axioms used through the entire proof. For the full audit, keep the import and namespace line, then include one `#print axioms` command for every file in `ProtectiveWithdrawal/Cards/Closed/`. For example, [C_followup.lean](ProtectiveWithdrawal/Cards/Closed/C_followup.lean) supplies the declaration `C_followup`.

## Scope and proof choices

The index groups the five numbered theorems with six supporting results. It covers the mathematical assertions in ordinary Lean and Mathlib. The account of the public exchange, the narrative and [Open Questions 5.1 and 6.2](../protective-withdrawal-v1.0.md) lie outside the formal claims. In particular, the five-reader construction bounds the least deadline between 2 and 24. Its exact value remains open.

- **Strategic decisions.** A unilateral deviation changes one reader's action with the allowance held fixed. A separate condition enforces the coordinator's capacity constraint. The [even-cycle example](ProtectiveWithdrawal/Cards/Closed/C_even.lean) shows why parity matters. The formulation draws on [Tau Ceti's pure-strategy equilibrium criterion](https://github.com/TauCetiProject/TauCeti/blob/2dff457a7e804ea7005581a0250ae2bf38c2f644/TauCeti/GameTheory/PureNash.lean). Its code is not imported. The rotation for Section 2.1 traverses the labels in the opposite direction from the paper’s construction and attains the same capacity.
- **Recovery.** At recovery 10.5, the [capacity theorem](ProtectiveWithdrawal/Cards/Closed/C_recovery.lean) gives the exact minimum 24.5. The value 29 in Section 3.1 concerns a different recovery rule. The calculation in Appendix A.3 has its own proof guide below.
- **Mechanisms.** A single [mechanism](ProtectiveWithdrawal/Cards/Definitions/D_mechanism_v1.lean) must work on all permitted reports. The [erasure condition](ProtectiveWithdrawal/Cards/Definitions/D_erasure_v1.lean) compares joint laws of the roster and date. The lower bound at positive tolerance uses equal groups and leaves any remaining departments silent. The [finite count of rosters](ProtectiveWithdrawal/Cards/Closed/C_exact_names.lean) gives the first deadline satisfying that construction’s discount inequality. Other mechanisms may start earlier.
- **Work and scheduling.** The [expected-work calculation](ProtectiveWithdrawal/Cards/Theorems/T_work_process.lean) uses countable labels for possible reviews and assigns one parent to each follow-up. The [scheduling model](ProtectiveWithdrawal/Cards/Definitions/D_schedule_v1.lean) has no stochastic input. Each decision uses requests through the current day and refusals through the previous day. A matrix routes whole checks to individual workers. A check costs the original reader one slot and a substitute both slots. Returned checks require a substitute. Within each queue the relative deadline is the same for every check. The [FIFO theorem](ProtectiveWithdrawal/Cards/Closed/C_fifo.lean) identifies the cumulative queue test with a matching in arrival order for the same policy. Number arrivals and completions from zero within each queue. If $A(t)$ counts arrivals before day $t$, a check arriving on that day has a number $j$ with $A(t) \le j < A(t+1)$. The completion with number $j$ occurs on the unique day $u$ with $S(u) \le j < S(u+1)$, where $S$ counts completions. It satisfies $t+1 \le u \le t+D$. Conversely every completion has a matching arrival. The [realization lemma](ProtectiveWithdrawal/Cards/Theorems/T_realize.lean) turns sufficient reservations into actual completions while preserving first readings.
- **Block construction.** Low dates reserve a worker for a handover. When arrivals are below nominal demand the proof reduces only the first readings. In the five-reader example, blocks begin on days 0, 10, 20 and so on. Each block begins with a low date, whereas the paper places the low date at the end and treats day zero separately. A double reading can coincide with that date. This alignment preserves the bound of 19 days for returned checks and 24 days for all checks.

The [joint guarantee](ProtectiveWithdrawal/Cards/Closed/C_five_backlog.lean) gives both deadlines and the queue bound for a single policy in each case. In the general construction each reader has at most $4m+n$ pending ordinary checks. For five readers at rate $29/10$, the bound is seven. Separate results give the [queue estimates](ProtectiveWithdrawal/Cards/Closed/C_queue_sizes.lean), the [general deadlines](ProtectiveWithdrawal/Cards/Closed/C_uniform_blocks.lean) and the [bounds on the least five-reader deadline](ProtectiveWithdrawal/Cards/Closed/C_five.lean).

## The finite game in Appendix A.3

The state has fifteen loads in units of 3.5. A quiet round permits any allowance holder. A forced round specifies the holder and leaves four rounds of free choice. The loads must stay at most six throughout and return to at most four before the next possible request. A [winning state](ProtectiveWithdrawal/Cards/Closed/C_winning_states.lean) admits a single causal policy against all legal requests starting from that state. Every such state survives all the tests below. This argument does not assume that zero is winning.

1. The [quiet fixed point](ProtectiveWithdrawal/Cards/Closed/C_quiet_fixed.lean) follows from an [exact description by boxes](ProtectiveWithdrawal/Cards/Closed/C_quiet_boxes.lean). Each box contains all vectors bounded coordinate by coordinate by one corner. The proof checks both inclusions at every step and uses the same list for the fifth and sixth iterates. The [diagram checker](ProtectiveWithdrawal/Cards/Closed/C_box_count.lean) counts a union of boxes, including points in overlapping boxes just once. Applying it to the [fifteen layers](ProtectiveWithdrawal/Cards/Closed/C_quiet_data.lean) gives [1,918,868,854 distinct starting states](ProtectiveWithdrawal/Cards/Closed/C_quiet_count.lean).
2. From zero, [exactly 252 continuations](ProtectiveWithdrawal/Cards/Closed/C_all_replies.lean) after each first holder survive the five-day test and finish in the quiet fixed point. This counts distinct ordered words even when their final loads coincide.
3. The [packed representation](ProtectiveWithdrawal/Cards/Closed/C_packed_stages.lean) agrees with the original iteration. The [corner tests](ProtectiveWithdrawal/Cards/Closed/C_checked_corners.lean) certify that one family succeeds and the reflected family fails. At stage ten the [two box volumes](ProtectiveWithdrawal/Cards/Closed/C_wide_boxes.lean) are 30,181,884 and 30,487,396,241. Their sum is exactly $5^{15}$. The [counting argument](ProtectiveWithdrawal/Cards/Closed/C_count_from_corners.lean) rules out missing states and gives [30,181,884 survivors at stage ten](ProtectiveWithdrawal/Cards/Closed/C_stage_ten.lean) and [128,948 at stage eleven](ProtectiveWithdrawal/Cards/Closed/C_stage_eleven.lean).
4. A search supplies a table of natural-number ranks. The kernel checks the [first](ProtectiveWithdrawal/Cards/Closed/C_ranks_first.lean) and [second](ProtectiveWithdrawal/Cards/Closed/C_ranks_last.lean) ranges of slots. Each lookup checks the full stored state. A successful response to the indicated move must strictly decrease the rank. The [depth bound](ProtectiveWithdrawal/Cards/Closed/C_depth_barrier.lean) and downward closure then give [emptiness after twelve full iterations](ProtectiveWithdrawal/Cards/Closed/C_terminal.lean) on the original load vectors. The [policy argument](ProtectiveWithdrawal/Cards/Closed/C_lower_bridge.lean) explains why any feasible causal policy below 24.5 would have to survive these tests.

The [Python program](../verify-recovery.py) and its [recorded checkpoints](../VERIFICATION.md) give a separate computation. Lean verifies the mathematical checkpoints directly. The proof of emptiness by ranks is independent of both the intermediate counts and the Python implementation. The source code of the Python program has no correctness theorem here.

## Verification and licenses

The default library was rebuilt from source with networking disabled. Its 446 supporting modules matched the original checked sources byte for byte. The rebuild used the distributed Lakefile and Git manifest, with temporary Lake workspace overrides for local copies of the nine pinned dependencies. The default build completed without warnings. A second build with `--no-build` confirmed that every target was up to date.

After importing the root, the axiom lists of all 139 `C_` theorems matched the individual checks. Their union is `propext`, `Quot.sound` and `Classical.choice`. No proof in the library depends on a placeholder. The [comparison guide](PALOMAR.md) reports the separate checks on Theorem 3.1. Rebuilding the library requires no external certificate or Python program. The published [finite checks](../VERIFICATION.md) can be run independently.

The [formalization summary](formalization.yaml) records the use of Codex and the scope of the review. Independent readings by separate AI agents are internal checks. The Lean and Python code in this directory, configuration and formalization metadata use the [Apache License 2.0](../LICENSE-APACHE-2.0). The text and reports use [CC BY 4.0](../LICENSE-CC-BY-4.0.txt).
