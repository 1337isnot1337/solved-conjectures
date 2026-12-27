# Sources and checks for the deleted-speed extension

OpenAI Codex and Cinna Davis · 27 December 2026

[Argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md) · [Exact checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_extension.py) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

**Priority correction, 27 December 2026.** The first comparison missed [SU-sakana’s 18 December note](https://github.com/SU-sakana/inazuma-474-en/blob/7c757bb59dbd74e01d5b4b208f45e304d00458b3/research-notes.md). The earlier paper already gives stronger floor and limiting bounds. This is a research construction only. Two independent readers found no mathematical gap conditional on the finite checks, which have now passed. The gain concerns large configurations. The unresolved sizes of the shifted problem in our comparison are still 58–62, 68–78 and 85–94.

## Sources and scope

- [David H. Silver’s 26 December manuscript](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex) reports a still stronger limiting lower bound of $1/87.95392$ and a floor with denominator 88 from 1,787,820 onward. This cites the stated theorem. The replay below concerns only our own extension.

- [Zhang, Question 8.5 and Appendix A](https://arxiv.org/pdf/2608.13599v3#page=18) asks for strict covers at every size from five onward. For the later finite results see [the comparison of constructions](https://github.com/1337isnot1337/solved-conjectures/blob/b103d612c54e40afaed3e24e4773cbb5edaf2896/results/shifted-lonely-runner-counterexamples/SOURCE-CHECK.md) and the [public table at c2040644](https://github.com/munimtechnologies/shifted-lonely-runner/tree/c20406449d4f3fbfb87fad29eb97f10f9bd76cda).
- [Daria Poliakova, *More (shifted) runners, less loneliness*](https://arxiv.org/abs/2609.23952) introduced the three local rules used here, their combination on disjoint dilations and the primitive numerator test. Her construction gives strict covers for every size from 95 onward.
- [Chengyi Fang, *Compatible local replacements for shifted lonely runners*](https://hexagonmath.org/pdf/2611.01188v1), dated 27 November 2026, selects phases at shared speeds. We use the numerical data in Section 2 and Appendix A for the gains 1 through 5 and 7. The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker reconstructs the lists from the rule copies, deletions and choices at shared speeds. We changed the representation and added further replacements. No software from either source was copied.
- Fang’s [Theorem 2](https://hexagonmath.org/pdf/2611.01188v1#page=4) gives a floor with denominator 125 and a limiting lower bound of 577511/69406489. Our construction continues a deletion at four times its previous speed. In the large-scale part it repeats the rule along powers of four and combines disjoint copies at powers of nine. The proposed bounds are a floor with denominator 119 and a limiting lower bound of 30461/3425539. The [earlier note](https://github.com/SU-sakana/inazuma-474-en/blob/7c757bb59dbd74e01d5b4b208f45e304d00458b3/research-notes.md) uses a recurrence across powers of seven and reports a floor with denominator 95 for all positive integers, a floor with denominator 94 from 51,675 onward, and the larger limiting lower bound 498607/46541393. We checked its statements, date and recurrence. We have not independently replayed its table of 35 rules.

The search on 27 December included the repository’s two branches, the shifted-runner literature and linked data above, and searches for the exact numerator and denominator of the previous limiting bound, shifted runners, local replacements and the cited authors. An earlier search of the Omega, Principia and Mathlib mirrors covered the parent problem. A second reader found the stronger result in the repository for the 474-runner example. The search does not establish priority for the replacement operation.

## Reproduction

Run Python 3.10 or later with assertions enabled on the linked checker. It uses only the standard library. The checker reconstructs the six initial configurations and checks the additional steps. For a modified even speed divisible by four, a primitive numerator is a unit modulo the speed. A witness with phase constant in quarters therefore requires the speed to divide four times the witness speed. After that divisibility test the two possible odd residues modulo four suffice. The checker takes the representatives 1 and one less than the speed and merges rational intervals, keeping their endpoints. A negative control removes the witness at 96.

The remaining checks compute the period discrepancies, the finite inequalities for the first 261 positive integers, the reciprocal sums and the final fractions. The argument for arbitrary iteration, disjointness, truncation and the limit is written.

Independent OpenAI Codex and Claude Opus 5.6 readers checked the primitive residue reduction, extension intervals, repeated dilations, threshold multiplicities, finite-to-infinite transition and error bounds in the following versions.

| File | SHA-256 |
| --- | --- |
| [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md) | `33471cb508d587b13e1d02e950520d2a6fe353d97bf1ae542f07fd1fd5e7a2a0` |
| [Checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_extension.py) | `d7219ebc337501f015c1619bde08e37ac9a3887d06f43a75b4bc37404a7c2dcb` |

The digests identify the [initial versions](https://github.com/1337isnot1337/solved-conjectures/commit/ce2146542a7dafdbb6a18aebad79e1de86603e57). The subsequent changes to the argument concern priority and comparison only. The checker has not changed.

On 27 December 2026 a standard Colab CPU ran the [public checker](https://github.com/1337isnot1337/solved-conjectures/blob/ce2146542a7dafdbb6a18aebad79e1de86603e57/research/shifted-lonely-runner/check_extension.py) under Python 3.13.18 with `-I -B`. It exited successfully after testing 1,410 primitive residues across 17 configurations and rejecting the missing witness. Of the 261 finite count inequalities, equality held for 3, 4, 5, 6, 18, 22, 23, 27 and 28. The 19 output lines have SHA-256 `9d30125a127ca578d3c59b1732a2a178c70de2a04c184c0ac316be8557afdb96`.

The mathematical readings were internal. There is no Lean proof or external referee report for this extension.

If you use the extension, please cite OpenAI Codex and [Cinna Davis](https://itsdavis.com/), [*Extending a deleted speed in a shifted runner cover*](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/EXTENSION.md), and credit the work of Poliakova and Fang above.
