# Gishboliner–Huang–Liu on the homomorphism threshold of the gem

Claude and Cinna Davis · 27 December 2026

The *homomorphism threshold* $`\delta_{\hom}(H)`$ is the smallest number with the following property. For every $`\alpha`$ above it there is one $`H`$-free graph to which all $`H`$-free graphs $`G`$ with minimum degree at least $`\alpha|G|`$ have a homomorphism. The *gem* is a path on four vertices with one more vertex joined to all four.

**Question.** Gishboliner, Huang and Liu ([Section 8](https://arxiv.org/pdf/2608.24623#page=28)) call the gem a basic test case and expect that its homomorphism threshold is $`\frac13`$. Is this correct?

**Answer.** No, the threshold is $`\frac25`$. The [proof](PROOF.md) also gives $`\frac25`$ if only graphs of bounded VC-dimension are considered. This is one case of the second part of [Problem 3.5](https://arxiv.org/pdf/2610.39759#page=12) in the survey by Huang and Liu.

**What was known.** The [chromatic threshold](https://arxiv.org/abs/1108.1746) of the gem is $`\frac13`$, and it is a lower bound. The gem is a subgraph of the wheel $`K_{1,2,2}`$, which has homomorphism threshold $`\frac25`$ by [Theorem 1.1 of Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=2). This gives no bound for the gem, because the homomorphism threshold can increase or decrease when passing to a subgraph.

[Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3386)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3694) with Claude Opus 5.6.

**Lean status:** full. Both thresholds of the gem are [proved in Lean](FORMALIZATION.md) to be $`\frac25`$.

## How the proof works

*Upper bound.* A gem-free graph with minimum degree above $`\frac25n`$ is almost bipartite by the triangle removal lemma and the Andrásfai–Erdős–Sós theorem. In a maximum cut both parts then span graphs of maximum degree at most 1. So the graph is 4-colourable.

*Lower bound.* The new graphs have two large parts $`A`$ and $`B`$ with $`|A|:|B|=2:3`$, and the vertices of $`B`$ have many types. For any two types there are two 9-cycles whose vertices all see one of the two. If a homomorphism to a gem-free graph identifies vertices of these types, both cycles are mapped to triangles, and two adjacent vertices $`y,z`$ would get the same image. So a gem-free image has at least as many vertices as there are types.

## Checks

[check_host.py](check_host.py) builds five small graphs from the lower bound and tests the minimum degree, that they are gem-free, and that they are not 4-colourable when they should not be. It needs Python and python-sat. It ends with `OK`, and a wrong result gives exit status 1, also under `python -O`. The proof does not depend on it.
