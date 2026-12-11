# Scope, sources and self-audit

[Main proof](PROOF.md) · [Tree estimate](TREE.md) · [Exact checks](check.py) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

**11 December 2026.** This is a written disproof with optional exact checks. It has not been independently reviewed, refereed or verified in Lean. Publication follows the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

## Exact question

[Xizhi Liu and Dhruv Mubayi, *The number 4/9 is a non-jump for 3-graphs*, Conjecture 1.2, p. 3](https://arxiv.org/pdf/2605.13567v1#page=3) predict that every density below $`4/9`$ is a jump for 3-graphs and that every density from $`4/9`$ to one, excluding one, is a non-jump. The proof gives infinitely many counterexamples to the first assertion in $`(5/12,3/7)`$. A single one disproves the conjunction.

The proof does not determine the smallest non-jump. The status of $`2/9`$ in [Erdős 1075](https://www.erdosproblems.com/1075) and the classification in [Erdős 837](https://www.erdosproblems.com/837) are separate questions. The graph for a given cut count is explicit. The choice of a sufficiently deep initial chain and the values of the non-jumps use existence arguments.

## Comparison with previous results

* [Baber and Talbot](https://arxiv.org/abs/1004.3733) found jump intervals above $`2/9`$. Their intervals are below the range used here.
* [Shaw](https://arxiv.org/abs/2506.09620) bounds a finite-pattern method and constructs small non-jumps. The proof here uses an unbounded number of distinct cuts. The graph supporting them is countable and the supremums are approximated on finite supports.
* Liu and Mubayi prove the endpoint $`4/9`$ in Theorem 1.1 using a cone over a sparse triple system. Their discussion of the complete shadow explains the difficulty with lower densities. Our construction partitions the link at each controlling vertex into two sides, with different cuts for different vertices. There is no universal vertex covering all pairs on the side bearing the extra edge.
* [Liu and Pikhurko](https://arxiv.org/abs/2605.25914) obtain a terminal interval. [Li and Liu v2, Theorem 1.1(iii)](https://arxiv.org/pdf/2610.07049v2#page=2) establish the upper interval asked about by Liu and Mubayi. Neither supplies the lower assertion.
* [Gu, version 7](https://zenodo.org/records/22667633) treats higher uniformities by a cycle with an extra edge. [Gillott and Shaw](https://arxiv.org/abs/2612.05804) give constructions increasing the uniformity. The work here shares the strategy of approaching a threshold from above by Lagrangians. The role of the binary tree is to turn a small deficit into simultaneous lower bounds on a growing list of vertex weights.
* The [four-uniform endpoint](https://github.com/1337isnot1337/solved-conjectures/issues/1383) and the [initial interval from uniformity five onward](https://github.com/1337isnot1337/solved-conjectures/issues/1413) need different arguments. No unproved result from those projects, or from another manuscript, is an input to this proof.

## Checks on the argument

1. **The tree alone.** Allowing weights at depth far below the root is necessary. The induction bounds a tree with any finitely supported weighting, even one whose root has mass zero. The value for a child subtree in (1) uses normalized weights. The contribution from its root and its proper descendants in the parent's link is quadratic in the subtree mass.
2. **The attachment.** An unanchored copy of the tree could concentrate in a proper subtree. The comparison at the two endpoints in (3) forces positive mass on the tree and a large enough ratio at its root. Local replacement of a normalized subtree changes only its internal triples and the part of its parent's link seeing the root fraction. No attainment of an infinite maximum is needed. The exponent twelve comes from cubing the lower mass bound along a breadth-first prefix.
3. **The two independent parameters.** The chain controls the improvement available to a weighting even if it loses every cut constraint. Its depth is fixed large enough that the small-deficit implication applies uniformly in the number of cuts. Varying this depth also gives strictly increasing target values. The cut count tends to infinity for each fixed target.
4. **Splitting and regrouping.** Outside the distinguished cell each old vertex has left and right clones. This includes the second cone's apex. The last edge has all three vertices in one clone class, so is new. On regrouping into three vertices, their total mass is preserved and their product can only increase. No cross triples are used in this comparison of the two internal polynomials.
5. **Strict lower and upper bounds.** For any fixed number of cuts the terminal mass in the test weighting is positive. One can approximate the first supremum to a smaller error than the terminal gain. For the upper bound the deficit is estimated by the cube of the actual tail mass and independently by consecutive chain values. If the deficit vanishes, the cut estimate applies all the way to the last level.
6. **Densities.** All optimizations in the proof use total mass one. Multiplying by six takes an edge-polynomial supremum to a limiting ordinary density. The finite blow-up proof first fixes the proposed jump size, then the cut count and the finite graph, and finally the size of the induced subgraph to exclude.

## Reproduction

Run `python3 check.py` with Python 3 and assertions enabled in this directory. The standard-library script verifies the coefficient identities by evaluating the degree-bounded polynomials at sufficiently many rational points, checks the margins, expands the tree and tests the local replacement formula. It tests the split graph at balanced and asymmetric weights for three cut lengths and two chain lengths. The argument for the infinite family is by hand.

## Bounded prior-resolution search

The initial screen used both permanent branches (including `68cd93d75` on main and `13ea0c925` on research), issue and PR histories including closed records, project reservations, the Erdős 837 and 1075 discussions and claims, the authors' pages, the paper identifier, the conjecture number, minimum non-jumps, ordinary Turán densities, Lagrangians, jumping constants, $`4/9`$ and the three-uniform specialization. The codegree spectrum and uniform Turán densities in the forward citations are different notions. The Semantic Scholar citing list returned those two topics, Gillott–Shaw and Liu–Pikhurko. The OpenAlex forward request was rate-limited.

I checked arXiv, including 250 recent combinatorics records filtered for the relevant topics, DataCite including Zenodo, figshare, ResearchGate and the Valency prefix, Zenodo directly, Hexagon, Palomar, Valency Hub, aiXiv and the Problem a Day material. The checks included the Omega tracker, Principia sources, Lee Marshall's results and releases, Mathlib, formal-conjectures, Justin Sun Prize, personal repositories, OpenAI's manuscript list, mathdiscoveries.org, graph-theory-AI, open-problems-catalog and count-ex-machina. The [open-math-agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/161230) includes results on the established lower range below $`2/9`$ and a reduction of the endpoint theorem. It leaves the range at issue undecided.

I found no earlier proof or counterexample settling the lower assertion. Some metadata listings and repository trees were truncated, Ulam returned 404 for the 837 report, and social, personal and forum coverage is incomplete. The search cannot guarantee priority.
