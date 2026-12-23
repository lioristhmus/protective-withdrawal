# When Protection Requires Withdrawal

*Individual agency, institutional authority and the dispute over Levent Alpöge’s Lean releases*

**Lior Isthmus** · [ORCID](https://orcid.org/0009-0004-7908-9876) · Paper version 1.1 · 21 December 2026

[Zenodo DOI 10.5281/zenodo.25473359](https://doi.org/10.5281/zenodo.25473359) · [Hexagon 2612.06372v1](https://hexagonmath.org/2612.06372v1) · [Palomar 000204 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000204&version=1)

[Read the paper (PDF, 36 pages)](protective-withdrawal-v1.1.pdf) · [Markdown](protective-withdrawal-v1.1.md) · [LaTeX](protective-withdrawal-v1.1.tex) · [References](references-v1.1.json) · [Lean proofs](lean/README.md) · [Verification](VERIFICATION.md)

Could the mathematician who explained a proof have left the work to someone else? The paper asks when a group can promise any reader a break, even if requests recur and the group has to decide who works before it knows the next request.

## Verify all eleven groups

The extended [Lean companion](lean/README.md) gives [one command](lean/README.md#reproduce-the-comparison) for a clean project build and three-kernel checking. [Start with the paper](lean/blueprint.md#paper-and-proof-index) to trace any of the 48 formal conclusions to its assumptions, proof and comparison target. The proof graph includes all 146 closed results. [Local verification record](lean/RESULTS.md) · [Statement of scope](lean/formalization.yaml) · [Claim table](paper-lean-v1.1.tsv)

The paper and [Zenodo archive](https://doi.org/10.5281/zenodo.25473359) describe the original Comparator check for Theorem 3.1. The [extended Lean companion](https://github.com/lioristhmus/protective-withdrawal/releases/tag/lean-v1.1.2) compares all 48 statements in one run. On 22 December 2026, [Palomar registered the results](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000204&version=1) after Lean, con-ron and NanoDa accepted the proofs. [Read the 48 statements](https://palomar-registry.org/render?id=PALOMAR-2026-12-22-000204&version=1) or [inspect the registered source](https://github.com/lioristhmus/protective-withdrawal/tree/5c60ed96401a4938688ec94e6df218f255e536e5/lean).

## What changed in v1.1

The note dated 21 December in §1.1 (p. 3) records Daniel Litt’s response to the petition and Levent Alpöge’s explanation and apology. It describes Luke Sernau’s shorter version of the proofs with Claude and Andrew Sutherland’s [derivations from that version](https://math.mit.edu/~drew/abc-lean/bridges/index.html). Several passages clarify the model and proofs. The five theorem statements, the results and §7 are unchanged.

The archived Lean proofs cover Theorems 3.1, 4.1, 6.1, C.1 and D.1 and six groups of supporting results. In particular, Lean proves the finite results of Appendix A.3 independently of the Python program.

The [index](lean/claims.yaml) and [verification guide](VERIFICATION.md#paper-and-lean) give line numbers in the v1.1 and [v1.0 manuscripts](protective-withdrawal-v1.0.md). The [v1.0 PDF](protective-withdrawal-v1.0.pdf), [LaTeX](protective-withdrawal-v1.0.tex) and [bibliography](references.json) remain available.

## Fifteen readers

![Three cycles with reader 1 requesting a break. Seven readers can receive the allowance without restrictions, four can receive it under the first rule, and only reader 9 can receive it under both.](figures/allowance-cycle.png)

*Figure 1, page 8.* Reader 1 asks for a break. Reader 0 covers the check. The filled symbols show who can receive the service allowance. Each departmental rule on its own preserves the minimum load bound. With both rules in force, reader 9 must receive the allowance every time reader 1 asks. The group can still grant any single request, but it cannot keep the promise indefinitely at five-round spacing.

## Where to look

| Question | Paper | Supporting material |
| --- | --- | --- |
| When does the number of eligible readers suffice, and when do their positions matter? | Theorem 3.1, pp. 7–11 | [Figure 2](figures/registration-window.pdf) · [Pool enumeration](verify-pools.py) |
| What changes if each break removes more load? | §3.3, pp. 11–12 and Appendix A.3, pp. 22–23 | [Exact finite computation](verify-recovery.py) |
| Who must commit, and what can an unused offer reveal? | §§4–5 and Appendices C–D | [Window tests](verify-pools.py) for the fifteen-reader example |
| What if the first reader declines a follow-up check? | Theorem 6.1 and Appendix B | [Figure 3](figures/handover-slots.pdf) · [Figure checks](verify-figures.py) |

The two open questions are in §§5.2 and 6.2. Section 7 returns to the deadline in the opening example. Page 34 describes the Lean formalization and the use of AI and other tools.

## Figures and reproduction

To compile the paper, download the complete LaTeX source from [GitHub](https://github.com/lioristhmus/protective-withdrawal/releases/download/v1.1/protective-withdrawal-v1.1-hexagon.zip) or [Zenodo](https://zenodo.org/api/records/25473359/files/protective-withdrawal-v1.1-hexagon.zip/content). Both archives contain `manuscript.tex` and the three figure PDFs. The [Hexagon source download](https://hexagonmath.org/src/2612.06372v1) currently contains the TeX file alone.

| Figure | Editable TikZ | Vector PDF | Markdown preview |
| --- | --- | --- | --- |
| 1. Eligible allowance holders | [Source](figures/allowance-cycle.tex) | [PDF](figures/allowance-cycle.pdf) | [PNG](figures/allowance-cycle.png) |
| 2. Replacing one volunteer | [Source](figures/registration-window.tex) | [PDF](figures/registration-window.pdf) | [PNG](figures/registration-window.png) |
| 3. Two handovers | [Source](figures/handover-slots.tex) | [PDF](figures/handover-slots.pdf) | [PNG](figures/handover-slots.png) |

[Verification and build instructions](VERIFICATION.md) cover the exact computation, the two example checks, the PDF build and the [SHA-256 manifest](SHA256SUMS). The PDF uses vector figures. The Markdown uses local PNG previews.

## Citation and licenses

Lior Isthmus. *When Protection Requires Withdrawal*. Version 1.1, 2026. [10.5281/zenodo.25473359](https://doi.org/10.5281/zenodo.25473359) · [BibTeX](citation.bib) · [CITATION.cff](CITATION.cff)

The paper, figures and documentation use [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The Lean and Python code uses [Apache 2.0](LICENSE-APACHE-2.0). See [LICENSE](LICENSE) and [lean/LICENSE](lean/LICENSE) for the terms that apply to each file.
