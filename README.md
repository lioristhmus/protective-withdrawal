# When Protection Requires Withdrawal

*Individual agency, institutional authority and the dispute over Levent Alpöge’s Lean releases*

**Lior Isthmus** · Version 1.0 · 18 December 2026

[Read the paper (PDF, 35 pages)](protective-withdrawal-v1.0.pdf) · [Markdown](protective-withdrawal-v1.0.md) · [LaTeX](protective-withdrawal-v1.0.tex) · [References](references.json) · [Computational checks](VERIFICATION.md)

Could the mathematician who explained a proof have left the work to someone else? The paper asks when a group can promise any reader a break, even if requests recur and the group has to decide who works before it knows the next request.

## Fifteen readers

![Three cycles with reader 1 requesting a break. Seven readers can receive the allowance without restrictions, four can receive it under the first rule, and only reader 9 can receive it under both.](figures/allowance-cycle.png)

*Figure 1, page 7.* Reader 1 asks for a break. Reader 0 covers the check. The filled symbols show who can receive the service allowance. Each departmental rule on its own preserves the minimum load bound. With both rules in force, reader 9 must receive the allowance every time reader 1 asks. The group can still grant any single request, but it cannot keep the promise indefinitely at five-round spacing.

## Where to look

| Question | Paper | Supporting material |
| --- | --- | --- |
| When does the number of eligible readers suffice, and when do their positions matter? | Theorem 3.1, pp. 6–10 | [Figure 2](figures/registration-window.pdf) · [Pool enumeration](verify-pools.py) |
| What changes if each break removes more load? | §3.3, pp. 10–11 and Appendix A.3, pp. 21–22 | [Exact finite computation](verify-recovery.py) |
| Who must commit, and what can an unused offer reveal? | §§4–5 and Appendices C–D | [Window tests](verify-pools.py) for the fifteen-reader example |
| What if the first reader declines a follow-up check? | Theorem 6.1 and Appendix B | [Figure 3](figures/handover-slots.pdf) · [Figure checks](verify-figures.py) |

The two open questions are in §§5.2 and 6.2. Section 7 returns to the deadline in the opening example. The AI and tool use disclosure is on page 33.

## Figures and reproduction

| Figure | Editable TikZ | Vector PDF | Markdown preview |
| --- | --- | --- | --- |
| 1. Eligible allowance holders | [Source](figures/allowance-cycle.tex) | [PDF](figures/allowance-cycle.pdf) | [PNG](figures/allowance-cycle.png) |
| 2. Replacing one volunteer | [Source](figures/registration-window.tex) | [PDF](figures/registration-window.pdf) | [PNG](figures/registration-window.png) |
| 3. Two handovers | [Source](figures/handover-slots.tex) | [PDF](figures/handover-slots.pdf) | [PNG](figures/handover-slots.png) |

[Verification and build instructions](VERIFICATION.md) cover the exact computation, the two example checks, the PDF build and the [SHA-256 manifest](SHA256SUMS). The PDF uses vector figures. The Markdown uses local PNG previews.

## Citation and licenses

Lior Isthmus. *When Protection Requires Withdrawal*. Version 1.0, 2026. [BibTeX](citation.bib) · [CITATION.cff](CITATION.cff)

The paper, figures and documentation use [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The Python verification programs use [Apache 2.0](LICENSE-APACHE-2.0). See [LICENSE](LICENSE) for the file scopes.
