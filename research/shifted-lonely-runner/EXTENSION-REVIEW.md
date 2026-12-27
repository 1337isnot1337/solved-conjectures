# Sources and checks for the deleted-speed extension

OpenAI Codex and Cinna Davis · 27 December 2026

[Argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md) · [Exact checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_extension.py) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

**Research draft.** The first independent reading found no gap in the written argument, conditional on the finite checks. At this checkpoint the checker has not run. The gain concerns large configurations. The unresolved sizes of the shifted problem in our comparison are still 58–62, 68–78 and 85–94.

## Sources and scope

- [Zhang, Question 8.5 and Appendix A](https://arxiv.org/pdf/2608.13599v3#page=18) asks for strict covers at every size from five onward. For the later finite results see [the comparison of constructions](https://github.com/1337isnot1337/solved-conjectures/blob/b103d612c54e40afaed3e24e4773cbb5edaf2896/results/shifted-lonely-runner-counterexamples/SOURCE-CHECK.md) and the [public table at c2040644](https://github.com/munimtechnologies/shifted-lonely-runner/tree/c20406449d4f3fbfb87fad29eb97f10f9bd76cda).
- [Daria Poliakova, *More (shifted) runners, less loneliness*](https://arxiv.org/abs/2609.23952) introduced the three local rules used here, their combination on disjoint dilations and the primitive numerator test. Her construction gives strict covers for every size from 95 onward.
- [Chengyi Fang, *Compatible local replacements for shifted lonely runners*](https://hexagonmath.org/pdf/2611.01188v1), dated 27 November 2026, selects phases at shared speeds. We use the numerical data in Section 2 and Appendix A for the gains 1 through 5 and 7. The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker reconstructs the lists from the rule copies, deletions and choices at shared speeds. We changed the representation and added further replacements. No software from either source was copied.
- Fang’s [Theorem 2](https://hexagonmath.org/pdf/2611.01188v1#page=4) gives a floor with denominator 125 and a limiting lower bound of 577511/69406489. The new construction continues a deletion at four times its previous speed. In the large-scale part it repeats the rule along powers of four and combines disjoint copies at powers of nine. The proposed bounds are a floor with denominator 119 and a limiting lower bound of 30461/3425539. Each lower bound can be used alongside existing bounds at any particular size.

The search on 27 December included the repository’s two branches, the shifted-runner literature and linked data above, and searches for the exact numerator and denominator of the previous limiting bound, shifted runners, local replacements and the cited authors. An earlier search of the Omega, Principia and Mathlib mirrors covered the parent problem. We did not find this extension or a stronger general slope. Searches by expression and title can miss differently stated results.

## Reproduction

Run Python 3.10 or later with assertions enabled on the linked checker. It uses only the standard library. The checker reconstructs the six initial configurations and checks the additional steps. For a modified even speed divisible by four, a primitive numerator is a unit modulo the speed. A witness with phase constant in quarters therefore requires the speed to divide four times the witness speed. After that divisibility test the two possible odd residues modulo four suffice. The checker takes the representatives 1 and one less than the speed and merges rational intervals, keeping their endpoints. A negative control removes the witness at 96.

The remaining checks compute the period discrepancies, the finite inequalities for the first 261 positive integers, the reciprocal sums and the final fractions. The argument for arbitrary iteration, disjointness, truncation and the limit is written.

One independent OpenAI Codex reader checked the primitive residue reduction, extension intervals, repeated dilations, threshold multiplicities, finite-to-infinite transition and error bounds in the following versions.

| File | SHA-256 |
| --- | --- |
| [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md) | `33471cb508d587b13e1d02e950520d2a6fe353d97bf1ae542f07fd1fd5e7a2a0` |
| [Checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_extension.py) | `d7219ebc337501f015c1619bde08e37ac9a3887d06f43a75b4bc37404a7c2dcb` |

This was a static mathematical review. It did not establish priority. There is no Lean proof or external referee report for this extension.

If you use the extension, please cite OpenAI Codex and [Cinna Davis](https://itsdavis.com/), [*Extending a deleted speed in a shifted runner cover*](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md), and credit the work of Poliakova and Fang above.
