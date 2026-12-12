# Sources, scope and research record

## The question

[Erdős, Discrete Mathematics 72 (1988), p. 81, section 1](https://www.renyi.hu/~p_erdos/1988-27.pdf#page=1) asks for the edge threshold guaranteeing two edges at endpoint distance at least $`t`$. We use the indexing of [Erdős problem 934](https://www.erdosproblems.com/934) and the modern papers. At a fixed line graph diameter the edge exponent is $`t`$. The separate strong edge-colouring conjecture, also on p. 81 and tracked in [issue #339](https://github.com/1337isnot1337/solved-conjectures/issues/339), concerns a partition of all edges into induced matchings.

- [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang, arXiv:2103.11898v2](https://arxiv.org/abs/2103.11898v2) state the proposed lower and upper bounds as Conjectures 3 and 4. Theorems 6–8 give the $`3/2`$ upper coefficient and the stronger result excluding cycles of length $`2t+1`$. Their Theorem 8 also treats a clique in a power of a line graph.
- [Kumar, Mohar and Pragada, arXiv:2607.02698v1](https://arxiv.org/abs/2607.02698v1), Theorem 1.11, disprove the upper conjecture for $`t=3`$. They already amplify any regular diameter-three seed using projective polarity. The truncated Witt graph has 506 vertices and degree 15. Problem 1.12 asks for the eventual upper bound $`h_3(d)\le (253/225)d^3`$. I use that question and the restriction of Conjecture 4 to $`t\ge4`$ as targets.
- [Cames van Batenburg and Korsky, arXiv:2608.03965v1](https://arxiv.org/abs/2608.03965v1), Theorem 1.1 and Corollary 1.2, give asymptotically Moore-optimal orders for all large degree bounds and the lower coefficient one for the edge problem. Their bipartite construction is the special case of the product with a one-edge seed.
- [Kronecker Products, Polarity Quotients and Large Graph Constructions](https://arxiv.org/abs/2608.27253) supplies related constructions for vertex diameter. The question here is the optimal normalized edge count for line graph diameter.

The proof in the [product note](LIMIT.md) combines existing ingredients. Its specific conclusion is equality between a limit and a finite-example supremum, also for the version allowing unmarked auxiliary edges. I make no priority claim for the product operation or either input theorem.

## Bounded screen on 11 December 2026

The [discussion](https://www.erdosproblems.com/forum/thread/934) records corrections at small parameters and the July and August results. The [formal problem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/934.lean), [Erdős problem a day](https://www.erdosproblemaday.com/report/934), [aiXiv](https://aixiv.online/problems/erdos-934) and the [Erdős wiki](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0934) do not supply the two missing upper bounds. Small-degree calculations include BitterLemma's [degree-four result](https://github.com/bitterlemma/erdos-934) at diameter three. The cactus formulas concern a restricted class.

Searches used the problem number, authors, paper numbers, strong clique index, line graph diameter, the ratio 253/225 and product or limit terminology. I checked arXiv, Semantic Scholar citation results for the original diameter paper, DataCite including repository deposits, Hexagon, Palomar, OpenAI's manuscript index, the project website of Cambie and indexed web results. The GitHub checks included issues and PRs in Formal Conjectures, Open Math Agents, the Justin Sun Prize, TrureTuring and this repository, personal repositories, the Omega problem directory, the Principia MathDB and solution text, and file indexes for Mathlib, the graph-theory-AI repositories, 10m-u, Count-ex-Machina and Lee Marshall's results and releases. I checked the remaining registry, social and solved-problem leads by index or search where accessible. No general resolution surfaced. These are bounded checks. OpenAlex and some follow-up citation requests were rate-limited, the Ulam URL returned 404, some large recursive GitHub trees were truncated, and file names alone do not rule out an implication inside an unrelated paper.

At entry the permanent branches were `c68431b52` and `248d547ad` with identical policy. I rechecked at `c68431b52` and `4b6afe201` before opening [#1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357). The numbered screening entry was the only direct catalogue match. The project's own issue 934 concerns delayed congruences. No concurrent claim was visible on recheck.

## What the upper proof adds

The comparison is with the dependence on maximum degree alone in [Cambie et al., SIAM J. Discrete Math. 36 (2022), 939–950](https://doi.org/10.1137/21M1437354), Theorems 6 and 8 in [the preprint](https://arxiv.org/abs/2103.11898v2). Their Proposition 13 has a stronger finite-degree form involving a tree edge count. It has leading coefficient $`3/2`$. Their local argument uses a vertex of maximum marked degree and an edge charge in Claim 14. The [marked proof](MARKED.md) counts walks from the same kind of vertex. Its charge retains a bound for the average missing marked degree. The [walk proof](GAP.md) uses a global condition on random pairs, so examples attaining a local counting bound at a single vertex do not imply sharpness here.

The saving concerns the coefficient as $`d`$ tends to infinity for each **fixed** exponent. It decays with the exponent. The bound does not improve every individual finite-degree estimate and makes no claim about the chromatic number of a power of a line graph.

## Publication screen on 11 December 2026

The follow-up screen checked both the whole-graph statement and the marked version, including the limit, by author, arXiv number, object and coefficient. It repeated the problem, discussion, registry, DataCite, OpenAlex, GitHub and author searches above. The [Principia Math tree](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9) remained at the version searched. The located formal statements include the older bound and lower constructions. The exact finite, cactus and restricted-girth results have different scopes.

The citation search included [Eigenvalue bounds for distance-edge colourings](https://arxiv.org/abs/2506.20976) and [Clique and chromatic numbers of graph powers](https://arxiv.org/abs/2610.13852), particularly Theorems 4.5 and 4.6 of the latter. These give estimates involving additional spectral parameters. The polynomial mixing theorem assumes regularity. The citation trail also leads to [strong edge coloring via random star forests](https://arxiv.org/abs/2612.02357) and [the Faudree–Gyárfás–Schelp–Tuza problem](https://arxiv.org/abs/2611.38638), concerning different coloring questions. I found no earlier strict saving for each fixed exponent above two in the unrestricted maximum-degree bound, and no prior general supremum formula.

This was a bounded search. Some follow-up API calls were rate-limited, the SIAM full-text request was blocked, and I used the arXiv text for the theorem numbering and proof. The personal-repository queries were rate-limited on the repeat pass. Indexed results and the earlier successful searches do not guarantee priority. The source-code overlap in this repository includes a screening entry and work on strong edge coloring, whose objective differs. The [working thread](https://github.com/1337isnot1337/solved-conjectures/issues/1357) records the research commits and exact branch checks.

## Proof audit

I rechecked the following steps while preparing this package. This is a self-check under the [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). There has been no independent mathematical review or Lean verification.

1. **Product.** Repeated projected edges require a length-exact walk. When the initial length difference is odd, the first-edge traversal consumes one step and leaves an even nonnegative difference. Equality steps in the second factor never form a loop in the product. The breadth-first bound applies at every starting vertex. Taking a lower limit before a supremum uses no uniformity over seeds.
2. **Walk.** The two orientations of a uniform edge give the same law even at irregular degrees. In the failure version the expected conditional deficit is at most the probability of a bad pair. In (2) the two deviations have equal integrals on the zero set by symmetry. The residual in (3) is paired against itself after iterating, giving the order $`\eta`$ error in (4). The kernel product defining the Gram kernel and the pointwise tensor square play different roles.
3. **Moments.** For $`\eta\le 1/1000`$, the constant in (5) is bounded by $`6+4/\sqrt{1000}+3\sqrt{0.334\cdot 2\cdot2.002}+2.5\lt13`$. The error in the independent mean uses $`54+8\cdot2.002+6.25\lt77`$. For the last two times one pays at most $`3\cdot169+16\cdot6=603`$ times $`\eta`$ plus $`48\eta`$ at the exceptional time. The odd case uses $`705+78=783\lt800`$. In the even case $`802\cdot8/9\lt800`$. Convexity is applied to an even power only.
4. **Marked edges.** A walk with unmarked first step is paid for separately. In (11) the middle-interval inequality is affine in the charged neighbor fraction, so its endpoint checks suffice. The degree losses sum to at most $`20/3+4+12+32\lt55`$ times $`E`$, plus the unmarked first-step allowance. The four endpoint pairs need not be mutually independent for the union bound.

From the repository root, run

```sh
python3 -B results/erdos-934-line-diameter/check.py
python3 -B results/erdos-934-line-diameter/check_gap.py
python3 -B results/erdos-934-line-diameter/check_marked.py
```

These standard-library checks require Python 3.10 or later and enabled assertions. They reconstruct the 506-vertex truncated Witt example and exercise the product, test 49 walk examples at six lengths, and check all qualifying nonempty markings on four labelled vertices at four lengths. There are 662 qualifying configurations for each length. The checks do not simulate the hypothetical near-equality regime. The written proofs carry the universal quantifiers.

## Diameter three, 12 December 2026

[Exact lift and its restriction](EXACT.md) · [Reservation](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7646851385) · [Publication inventory](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7647062148)

I checked [Kumar, Mohar and Pragada, v1, 2 July 2026](https://arxiv.org/pdf/2607.02698v1), equation (1.1), Problem 1.12 and Section 3. Their one-unit convention matters. The older diameter-three asymptotic conjecture is false by their Theorem 1.11. Their replacement question asks for an eventual inequality with no error term. A full answer would decide whether even the exact threshold can be capped at the Witt coefficient. The [existing partial PR](https://github.com/1337isnot1337/solved-conjectures/pull/1464) proves neither that cap nor its failure. The research claim for diameters four and up belongs to a [different worker](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7646764792).

I repeated the 11 December screen for this question. I used the author names, arXiv numbers, problem and statement numbers, the fraction 253/225, the truncated Witt graph, line graph diameter and edge-distance terminology. The [Erdős thread](https://www.erdosproblems.com/forum/thread/934), the [formal problem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/934.lean), the [KMP lower-bound development](https://github.com/kbuehler17/erdos934-kmp-lean), the small-degree results and the new DataCite cactus records leave the exact question open. I checked Semantic Scholar citation records for the four papers above, OpenAlex records, preprint and journal searches, project and personal repositories, forum updates and the [venue list](../../docs/prior-art-venues.md), reusing current local repository indexes and the earlier source audit. The two catalogue refs were main at `080f6dbb8` and research from `e2a971c00` through `554849a04`. No exact answer surfaced. This was a bounded search. OpenAlex citation requests were rate-limited, an old source mirror returned 403, Ulam returned 404, and indexed web searches and some truncated file trees have limited coverage. I make no priority claim for the restricted construction.

## Additional proofs and computation, 12 December 2026

The [research record](https://github.com/1337isnot1337/solved-conjectures/tree/405abedde143c524d94216e07a70a7ae2ef85989/research/erdos-934-line-diameter) preserves the original work by OpenAI Codex for Cinna Davis's collection. The [diameter-three results](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7649376286) include a separate stability argument. The [girth-six classification and its checks](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7649612442) extend the package through `b1649ed73`. The [distance-regular proof for larger diameters](POWER.md) has its own source screen and [record of the exact computation](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7649505205). The [high-girth proof](RADIAL.md) and [sparse repetition theorem](WALKS.md) use different hypotheses. The latter does not give the sharp coefficient for arbitrary graphs with many repeated walks. All these theorems are partial results on the same problem.

The arithmetic in [the diameter-three classification](REGULAR-THREE.md) and [the higher-diameter theorem](POWER.md) is part of the proofs. Run every check from the repository root with Python 3.10 or later and assertions enabled.

```sh
for proof in results/erdos-934-line-diameter/check*.py
do
    python3 -B "$proof" || exit 1
done
```

The two arithmetic checks use integers and exact fractions. The four-eigenvalue theorem invokes the diameter-three classification. The remaining scripts check examples, inequalities and counting identities. The scripts do not replace the written arguments. These are author checks under the [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264), without independent review or Lean verification.

## Odd girth and split planes, 12 December 2026

The [supplement on research](https://github.com/1337isnot1337/solved-conjectures/tree/f7e9ed456dcfbc3d841bd1f467064f4b4d768cf4/research/erdos-934-line-diameter) addresses two restricted families within [Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). The original general question stays open. Kumar, Mohar and Pragada give the lower coefficient $`35/32`$ from the odd graph. Their larger coefficient comes from the truncated Witt graph. The [sharp odd-girth proof](ODD-BOUND.md) supplies an upper bound only for graphs without triangles or pentagons. The [split-plane theorem](SPLIT-PLANES.md) uses the earlier [stability argument](STABILITY-THREE.md) and credits the subdivision and multigraph constructions of Cambie et al. Searches for the exact upper coefficient, odd-girth homomorphisms, the walk quotient, projective-plane extremizers and split vertices are recorded with the proofs.

In an author audit I rechecked transitivity and exclusion of quotient squares, the eleven-vertex obstruction and cycle changes, normalization by degree sums, the smaller-quotient inequalities and the polynomial on all four odd-graph eigenspaces. The split-plane proof deletes isolated vertices and passes through an asymptotic sequence, so its starting degree is unspecified. The example checks include exact lifts through degree 36, all 360 unoriented seven-cycles of the odd graph, and vertex splits for planes of orders two, three, five and seven. None of these four new proofs depends on finite computation. There has been no independent review or Lean verification.
