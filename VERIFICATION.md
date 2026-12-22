# Reproducing the paper and the finite checks

[Paper, version 1.1](protective-withdrawal-v1.1.pdf) · [Contents of the repository](README.md)

## Paper and Lean

Use the [single verification command](lean/README.md#reproduce-the-comparison) to rebuild the Lean library from source and run the official Comparator. For a mathematical review, follow the [proof guide](lean/blueprint.md#paper-and-proof-index) from a passage to the quantifiers in the [independent specification](lean/Challenge.lean), then inspect the [solution](lean/Solution.lean) and its proof dependencies. The [local record](lean/RESULTS.md) distinguishes these checks from the historical v1.1 run.

The [claim index](lean/claims.yaml) identifies both the [v1.0 Markdown](protective-withdrawal-v1.0.md) and the [v1.1 Markdown](protective-withdrawal-v1.1.md) by SHA-256. The ranges below are inclusive. The five numbered theorem statements are identical in both editions. The prose in §§3.1, 4.1 and 6.2 and in the proof of Theorem D.1 has been clarified. The account of the public exchange and the answers to Questions 5.1 and 6.2 lie outside the proved claims.

The [declaration table](paper-lean-v1.1.tsv) gives the relevant passage for each formal result, the Lean proposition (`T_`), its construction (`S_`), its closed proof (`C_`), the comparison name and the line numbers in both comparison modules. The 49 rows lead to 48 distinct targets because §3.1 and Appendix A.2 both use `C_fifteen`. All 146 closed proofs, including the supporting lemmas, appear in the [dependency table](lean/blueprint.md#proof-dependencies).

### Main passages

| Result | v1.1 pages | v1.1 lines | v1.0 lines | First proof in the index |
| --- | --- | --- | --- | --- |
| §§2–2.1 | 5–6 | 114–166 | 94–146 | [`C_public_model`](lean/ProtectiveWithdrawal/Cards/Closed/C_public_model.lean) |
| Theorem 3.1 | 7 | 176–190 | 156–170 | [`C_eligibility`](lean/ProtectiveWithdrawal/Cards/Closed/C_eligibility.lean) |
| §3.1 | 7–9 | 193–230 | 173–210 | [`C_fifteen`](lean/ProtectiveWithdrawal/Cards/Closed/C_fifteen.lean) |
| §3.3 | 11–12 | 290–330 | 270–310 | [`C_recovery`](lean/ProtectiveWithdrawal/Cards/Closed/C_recovery.lean) |
| Theorem 4.1 | 14 | 372–380 | 352–360 | [`C_commitment`](lean/ProtectiveWithdrawal/Cards/Closed/C_commitment.lean) |
| §6.1 | 17 | 448–475 | 428–455 | [`C_second_question`](lean/ProtectiveWithdrawal/Cards/Closed/C_second_question.lean) |
| Theorem 6.1 | 18 | 490–498 | 470–478 | [`C_followup`](lean/ProtectiveWithdrawal/Cards/Closed/C_followup.lean) |
| A.1 | 21 | 569–577 | 549–557 | [`C_departments`](lean/ProtectiveWithdrawal/Cards/Closed/C_departments.lean) |
| A.2 | 21–22 | 581–605 | 561–585 | [`C_affordable`](lean/ProtectiveWithdrawal/Cards/Closed/C_affordable.lean) |
| Theorem C.1 | 27–28 | 748–767 | 728–747 | [`C_delay`](lean/ProtectiveWithdrawal/Cards/Closed/C_delay.lean) |
| Theorem D.1 | 32 | 900–914 | 880–894 | [`C_erasure`](lean/ProtectiveWithdrawal/Cards/Closed/C_erasure.lean) |

For the upper bound in Theorem 3.1 with a restricted set of requesters, see the balancing argument in §3.2, lines 246–260 in v1.1 and 226–240 in v1.0.

### Where the clarifications enter

| Passage in v1.1 | What to check in Lean |
| --- | --- |
| §3.1, lines 214 and 224–230 | [The example](lean/ProtectiveWithdrawal/Cards/Theorems/T_fifteen.lean) distinguishes the allowance holder from the reader covering a check. [The forced edge](lean/ProtectiveWithdrawal/Cards/Theorems/T_both_rules.lean) explains the repeated-request obstruction. The [finite-capacity](lean/ProtectiveWithdrawal/Cards/Theorems/T_affordable.lean) and [minimum-capacity](lean/ProtectiveWithdrawal/Cards/Theorems/T_minimal_pool.lean) bounds on exceptions use `Finset.univ` for the set of potential requesters. |
| §4.1, lines 358–360 | [The negotiation](lean/ProtectiveWithdrawal/Cards/Theorems/T_negotiation.lean) gives the strict payoff comparison for every nonempty action when the other department stays within its budget. Averaging over those actions gives the stated best response. |
| §6.2, line 482 | [The scheduling condition](lean/ProtectiveWithdrawal/Cards/Definitions/D_schedule_v1.lean) uses `PWLegal g Finset.univ` and [the reflected load rule](lean/ProtectiveWithdrawal/Cards/Definitions/D_eligibility_v1.lean). In [Theorem 6.1](lean/ProtectiveWithdrawal/Cards/Theorems/T_followup.lean) the single deadline is chosen before the play. |
| Appendix D, line 938 | [The group reduction](lean/ProtectiveWithdrawal/Cards/Solutions/S_shrink_v1.lean) uses the same one-step inequality as Appendix C.4. For successive mean discounts `x` and `y` it uses `y * v ≤ x * v - x / s` in `stepPower` and takes powers to obtain a telescoping bound. |

### Related passages

| Result | Passage | v1.1 lines | v1.0 lines |
| --- | --- | --- | --- |
| Theorem 3.1 | Section 3.2 | 234–286 | 214–266 |
| §3.1 | Section 3.2, Figure 2 | 280–286 | 260–266 |
| §3.3 | Appendix A.3 | 609–641 | 589–621 |
| Theorem 4.1 | Section 4.1 | 346–360 | 326–340 |
| Theorem 4.1 | Section 4.2 | 364–368 | 344–348 |
| Theorem 6.1 | Section 6.2, model | 478–486 | 458–466 |
| Theorem 6.1 | Section 6.2, proof and examples | 500–529 | 480–509 |
| Theorem 6.1 | Appendices B.1–B.4 | 645–738 | 625–718 |
| A.2 | Section 3.1 | 193–230 | 173–210 |
| Theorem C.1 | Section 5.1 | 388–420 | 368–400 |
| Theorem C.1 | Appendices C.1–C.5 | 771–884 | 751–864 |
| Theorem D.1 | Section 5.2 | 424–432 | 404–412 |
| Theorem D.1 | Appendix D, proof | 916–956 | 896–936 |
| Theorem D.1 | Appendix D.1 | 962–974 | 942–954 |

Appendix A.3 (pp. 22–23 in v1.1) explains the finite computation in §3.3. The [Lean proofs of the finite checks](lean/README.md#the-finite-game-in-appendix-a3) establish the state counts and emptiness directly. The Python implementation is a separate way to reproduce them.

## What each program checks

**[verify-recovery.py](verify-recovery.py) · §3.3 and Appendix A.3.** Both departmental rules apply, requests are at least five rounds apart and a break removes up to 10.5 units. The program works in units of 3.5. It checks the quiet step and all fifteen choices of the first holder in the four-row table for scaled capacity seven. For the lower bound, it represents sets of states by shared decision diagrams and iterates the two operators in Appendix A.3 at scaled capacity six.

| Checkpoint | Result |
| --- | ---: |
| States after five quiet iterations | 1,918,868,854 |
| States after six quiet iterations, with the same set as after five | 1,918,868,854 |
| Retained four-round continuations per forced holder | 252 |
| States after ten iterations of $\Phi$ from $S_0$ | 30,181,884 |
| States after eleven iterations | 128,948 |
| States after twelve iterations | 0 |

Appendix A.3 explains why every winning state survives each iteration. Emptiness excludes scaled capacity six. The upper bound and the integral scaling give the minimum of 24.5 for this recovery rule. The value 29 in §3.1 concerns the original recovery rule.

**[verify-pools.py](verify-pools.py) · §§3.1, A.2 and C.3.** The program constructs eligible holders from the break sets and tests all 4,096 subsets of the twelve departmental names, keeping the three outside readers available. The minimum addition for some finite capacity is four names, with 30 possibilities. The minimum at capacity 29 is six names, with three possibilities.

**[verify-figures.py](verify-figures.py) · Figures 1–3.** This reads the TikZ sources. For the two rows of Figure 2 the largest gaps for reader 1 are six and four. Across all fifteen readers and fifteen cyclic starting positions, the numbers of empty windows are ten and zero. Figure 3 allocates six slots per date and admits three, two and three new claims in the three examples.

These programs check finite cases. The paper and its Lean companion give the general arguments.

## Running a check

The three programs and their inputs are unchanged from v1.0. The recorded runs used Python 3.12.13 on Linux with the standard library and assertions enabled. All three programs exited successfully. The programs use no network services or external datasets. Timing and memory figures printed by the scripts depend on the machine.

Run one check at a time in a resource-limited container. The commands below assume Docker with cgroup v2, the image already present locally and the repository root as the working directory. On a shared machine, reserve the machine's calculation slot first and release it only after the container has stopped. Set `check` to `figures`, `pools` or `recovery`. The recovery check is the largest.

```sh
check=figures
docker run --rm --pull=never --network=none \
  --cpus=1 --memory=1536m --memory-swap=1536m --pids-limit=16 \
  --read-only --user=65534:65534 --cap-drop=ALL \
  --security-opt=no-new-privileges --log-driver=none \
  --ulimit core=0:0 --ulimit fsize=1048576:1048576 \
  --mount "type=bind,source=$PWD/verify-$check.py,target=/check.py,readonly" \
  --mount "type=bind,source=$PWD/figures,target=/figures,readonly" \
  python:3.12-slim-bookworm timeout --signal=KILL 710s sh -ec '
    cd /sys/fs/cgroup
    test "$(cat memory.max)" = 1610612736
    test "$(cat memory.swap.max)" = 0
    test "$(cat cpu.max)" = "100000 100000"
    test "$(cat pids.max)" = 16
    exec python3 -I -B -u /check.py
  '
```

## Rebuilding the PDF

The [LaTeX source](protective-withdrawal-v1.1.tex) contains the typeset bibliography. It uses the three vector PDFs under [figures](figures/). The [Markdown source](protective-withdrawal-v1.1.md) uses PNG previews and [CSL JSON](references-v1.1.json). For the typeset paper, run these commands from a clean copy of the repository with TeX Live 2026 and Latin Modern installed.

```sh
for pass in 1 2 3
do
  SOURCE_DATE_EPOCH=1797811200 pdflatex -no-shell-escape -interaction=nonstopmode \
    -halt-on-error protective-withdrawal-v1.1.tex || exit 1
done
```

Three passes reproduced the distributed PDF byte for byte with pdfTeX 1.40.29. Other TeX installations may produce different bytes. The source includes a fallback for older versions of `unicode-math` that select a missing set difference glyph in Appendix D under XeTeX. For the [v1.0 source](protective-withdrawal-v1.0.tex), use `SOURCE_DATE_EPOCH=1797552000` and the v1.0 filename. To regenerate a figure, run pdfLaTeX on its standalone TikZ source from the figures directory. The following example regenerates the first figure and its preview in a working copy.

```sh
(
  cd figures || exit 1
  SOURCE_DATE_EPOCH=1797552000 pdflatex -no-shell-escape -halt-on-error allowance-cycle.tex &&
  pdftocairo -singlefile -png -r 320 allowance-cycle.pdf allowance-cycle
)
```

## Checking the distribution

Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` in the repository root before rebuilding. The [root manifest](SHA256SUMS) covers every other file in the source tree, including the [Lean manifest](lean/SHA256SUMS). The ZIP is a separate release asset.
