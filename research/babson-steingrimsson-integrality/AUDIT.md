# Source and proof audit

## Exact target

Question 7 of Eric Babson and Einar Steingrímsson, *Mahonian pattern functions, nonnegative and integral representations* (arXiv:2612.05763v1, 3 December 2026), asks about extending the integrality result beyond quadratic mean growth. Remark 6 explicitly preserves the cutoff $d$ on the lengths of the open patterns. The proved counterexamples refute this extension in every mean degree $j\ge 4$. The question also asks about possible additional hypotheses. [Source](https://arxiv.org/html/2612.05763#Thmquestion7)

## Prior-solution search

On 5 December 2026, exact-title, author-pair and statement searches were made using “higher degree,” “integrality,” “vincular,” “Question 7” and the arXiv identifier. Coverage included arXiv, aiXiv, Hexagon, public GitHub results and the Is It Solved? index, where the question is entry `posed-5360`. Searches of the destination catalogue found no matching result. The inspected refs were main at `f80374b50ee926c3324ab5b2e51ea6b87f142292` and research at `1e3b1b31f2c55ba020142755c09c9ddf0952cdd2`. Three name matches on main concern pattern packing, stack sorting and rank unimodality. No earlier resolution was located in this search. [Preprint](https://arxiv.org/abs/2612.05763) · [Destination catalogue](https://github.com/1337isnot1337/solved-conjectures) · [Posed-problem index](https://isitsolved.com/posed)

## Proof checks

- The table uses a fixed numbering convention. Zero rows eliminate coefficients using nonnegativity alone. The remaining combinations are integer identities and produce the parity contradiction $2x_{60}=1$.
- Every repeated half-weight term counts an ordinary open pattern. The extension chooses exactly one filler in each nonempty gap and imposes its adjacency only on the chosen side.
- The lower bound applies to every proposed nonnegative term up to the cutoff. In a tester, standardizing an occurrence of the term gives a smaller input on which the statistic must be positive. This forces an eligible marker to survive the restriction.
- The tester marker has a unique decreasing subsequence of the required low-letter length. The marker thresholds then lie in forced positions, so the residual choice consists of one filler per gap.
- The Python verifier exhausts all 64 table rows, all 64 testers, all 26-position selections from each tester, and the exact cylinder restriction for each of the eight filler layouts. This is the base-case check for the argument quantified over all permutations and all mean degrees from four upward.

This is an internal source and proof audit. Independent mathematical review is invited.
