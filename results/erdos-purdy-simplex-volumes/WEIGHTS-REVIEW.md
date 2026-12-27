# Review of repeated deletion for equal-volume simplices

27 December 2026. Written partial result for [the higher-dimensional question](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8111424468).

## Statement and scope

Given $`n`$ distinct points in $`\mathbb R^{2k+2}`$, how many unordered $`k`$-simplices of a single prescribed positive $`k`$-volume can they determine? In the first conjectural display on [p. 248 of P. Erdős and G. Purdy, *Some extremal problems in geometry*](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>, Oppenheim's application of the Lenz construction is proposed to be asymptotically optimal. We use the lowercase function defined on [p. 247](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2), with no extra prescribed vertex.

The proof gives the maximum as

```math
(1+o(1))\left(\frac n{k+1}\right)^{k+1}
```

for $`k=9,10`$. The project has [earlier cases through seven](https://itsdavis.com/solved-conjectures/results/erdos-purdy-simplex-volumes/) and a [proof for eight](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md). The [general exponential estimate](https://github.com/1337isnot1337/solved-conjectures/blob/94a250bc55482b5193bb4c4c0e739389f6de120a/research/erdos-purdy-simplex-volumes/SHARP.md) does not give this leading term. The new argument needs an inequality for ordered ellipse systems at positive height. It allows repeated projection and gives an explicit entropy loss for dispersed weights through order nine and the unpenalized bound at order ten. The two new simplex dimensions are cases of the same question. Taken on its own, the proof leaves $`k\ge11`$, the separate function with a prescribed vertex, the problem one ambient dimension lower and the [planar area problem](https://www.erdosproblems.com/1086) unresolved.

## Bounded prior-resolution check

The [source and venue check](https://github.com/1337isnot1337/solved-conjectures/blob/94a250bc55482b5193bb4c4c0e739389f6de120a/research/erdos-purdy-simplex-volumes/SHARP-REVIEW.md#bounded-prior-resolution-search) for this claim applies here. In particular, the citation screen for the 1971 paper returned 85 records from Semantic Scholar, 37 with abstracts. The OpenAlex forward list was rate limited. I also checked the current catalogue, project branches, issue and pull request records, and searched for these dimensions with combinations of Oppenheim, Lenz, Erdős, Erdos, Purdy, simplices, equal volume, same volume, nine-simplices, twenty dimensions and $`2k+2`$. The [MendozaLab project](https://github.com/MendozaLab/erdos-purdy-simplex-counts) treats triangles in six dimensions and tetrahedra in eight. The [regular simplices result](https://arxiv.org/abs/2507.19841) imposes additional equalities on distances. These bounded searches found no prior proof for the two unpinned cases here. This is a search report, with limited access to full texts.

## Checks

The reviewed text has SHA-256 `4fd67109f2972c9cf83f1e95a385abb4b5917d39f037a71fb2e3fcf580804582` and the accompanying Python certificate has SHA-256 `d12c473fd07a911a2ed5238642a943fab71a8db99663349ec2fd1e0b7c835017`. The dependencies are the finite reduction and ellipse structure proved in the appendices of the [order-eight paper](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md).

* An independent OpenAI Codex session reviewed §§1–3 conditional on the initial matrix identity and disjointness of the initial planes in pairs. It checked the scaled height normal, persistence of the other coefficients, the common left inverse for protected vectors, the one-center obstruction, the last projecting center and both absent-plane cases. The text specifies that the surviving labels are those on the retained edges.
* Another session checked §§4–5 assuming the geometric assertions. It checked the normalizer, the chord bound, the weighted Hessian contraction, the factorial moment including the case $`u>1`$ and the completion of the square in (13). It subsequently checked §6 and read the Python certificate. It checked the cancellation of $`z`$, signs and endpoints in the two bounds, denominators, rational arithmetic, full subdivision of each failed rectangle and the rows in the induction. This was a static review. The order-one argument is explicit in §6.
* A third session checked the complete deduction from the two earlier lemmas and read the certificate. It checked in particular the two-successor rank bound, the projection with the deleted mass at the origin, the use of a fresh minimum support in that link, the unpinned blocker cases and the strict weight bound. It also checked the lifted protection in the induction and the two signs of $`g`$ in the certificate. The reviewer did not reprove the cited lemmas or execute the program.

These reviews found no remaining gap in their stated scopes. They are separate model reviews. There has been no external refereeing or Lean verification of the new argument.

The author ran `python3 -B check_weights.py` with the standard library. It verified the six rows in §6. The counts of rectangles requiring a logarithm comparison were 5, 26, 706, 159, 246 and 396, respectively. It also checked the two rational comparisons at the end of §7. Exploratory floating-point optimization suggested the constants. The certificate uses only the displayed table and integer and rational arithmetic. No unverified numerical search output is used in the proof.
