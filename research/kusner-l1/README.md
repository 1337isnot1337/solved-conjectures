# Equilateral sets in Manhattan space

**Source update, 29 December 2026.** [Chalmers and Ziegler](https://arxiv.org/abs/2612.20038) report equilateral sets in Manhattan space whose size divided by the dimension can be arbitrarily large. This contradicts the proposed bound $2d$. The restricted families below have additional hypotheses. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kusner-l1/README.md).

[Research issue #1401](https://github.com/1337isnot1337/solved-conjectures/issues/1401), opened 11 December 2026. The original search below predates the general counterexamples.

## Target and status

Kusner asks whether $`e(\ell_1^d)=2d`$ for every positive integer $`d`$. Here $`e`$ is the maximum size of an equilateral set. The points $`\pm e_j/2`$ attain the proposed answer. A counterexample would give $`2d+1`$ points with every pair at distance one after scaling and taking a subset. There is no restriction on coordinate values or on ties.

- [The exact optimization for an individual coordinate](chain.md) uses all the cumulative masses in that coordinate. It gives the best possible bound available from its own quadratic inequality and span alone. Its proof also gives an exact dual test for any prescribed family of orders. The general problem requires a bound uniform over all families of orders.
- [Finite-gap correction and groups of small radius](spacing.md) gives the sharp span inequality when the number of gaps is prescribed. It also gives a quantitative penalty when labels of small radius are confined to a common subinterval.
- [A joint inequality for small cuts](joint.md) uses the diagonal contributions of other coordinates. For arbitrary equilateral sets it bounds the upper limit of the size divided by $d\log d$ by $`(1+\sqrt5)/8`$, with natural logarithms.
- [Complementary cut sizes](reflection.md) improves the unrestricted bound to $`(d/\pi)\log d+O(d\sqrt{\log d})`$. It also gives a necessary distribution of cut sizes if the leading coefficient is attained. The logarithmic gap to $2d$ remains.
- [Commuting symmetries](symmetry.md) give the sharp bound and characterize equality for transitive abelian actions by signed coordinate permutations and for ambient signed permutations interchanging every pair.
- [Symmetry of coordinate pairs](axis-pairs.md) gives the sharp bound and equality case when the signed coordinate permutations preserving the set act transitively on unordered pairs of coordinate indices. The points can form multiple orbits. The bound is elementary. The uniqueness argument uses the classification of self-complementary arc-transitive graphs.
- These are written arguments. They have no independent review or formal verification.

## Source and scope audit, 11 December 2026

R. K. Guy recorded the problem in *An Olla-Podrida of Open Problems, Often Oddly Posed*, American Mathematical Monthly **90** (1983), 196–200. For the precise statement I used [Alon and Pudlák, Conjecture 1.1 and Theorem 1.3](https://web.math.princeton.edu/~nalon/PDFS/l12.pdf) and [Ge, Xu and Zhou, arXiv:2606.03987v1, Conjecture 1.1](https://arxiv.org/abs/2606.03987v1). I have not checked Guy's original pages directly. The known general bound I found for this norm is $`O(d\log d)`$. Even a bound linear in $`d`$ with a larger constant would leave the sharp problem open.

[Koolen, Laurent and Schrijver](https://ir.cwi.nl/pub/1171/1171D.pdf) treat the small cases through dimension four. [Drew Gallinger, September 2026, Theorem 1.1](https://doi.org/10.5281/zenodo.22984024) gives dimensions five and six. His Proposition 7.1 explicitly shows the limit of the two averaged scalar inequalities in dimension seven. I use his terminal clipping, reciprocal weights and test-function method. The two advertised theorems in the [associated Lean repository](https://github.com/kusner-l1/kusnerl1-lean) have the same dimensional restriction. I did not run that development.

**Dimension seven.** [Dave Goel’s 17 December revision](https://github.com/david44hello/paper_kusner-7d-manhattan-14/blob/b92f7759269f5de118e5299e0b891b743efa4f95/paper/goel_kusner_7d_v2.pdf#page=1) reports a computer-assisted proof that $`e(\ell_1^7)=14`$. The [Lean statement](https://github.com/david44hello/paper_kusner-7d-manhattan-14/blob/b92f7759269f5de118e5299e0b891b743efa4f95/lean/Kusner7D/Paper/Statements.lean#L552-L560) takes `ExhaustiveRegimeClosure` as a hypothesis for the upper bound. The [lower bound](https://github.com/david44hello/paper_kusner-7d-manhattan-14/blob/b92f7759269f5de118e5299e0b891b743efa4f95/lean/README.md#L12) is unconditional. We have not repeated the computation. The results here concern variable dimension and symmetry assumptions.

[Xiao Li, 12 December, Theorem 1.1](https://zenodo.org/records/25131401/files/manuscript.pdf#page=1) also reports a computer-assisted proof for seven dimensions. The upper bound of fourteen matches the signed coordinate vectors.

The results for other exponents have different statements. Ge, Xu and Zhou prove the $`d+1`$ assertion for $`2\le p\le4`$. [Chalmers](https://arxiv.org/abs/2608.14013) at $`p=5`$ and [Xiong](https://arxiv.org/abs/2609.14794) for all $`p>4`$ give counterexamples to that assertion. None of these conclusions answers the $`2d`$ question.

The bounded search used Kusner, equilateral sets and equilateral dimension, equidistant, Manhattan, taxicab, path and cut metrics, the cardinality and the preprint identifier. It included arXiv, DataCite including Zenodo, indexed personal and author pages, GitHub repositories and issues, the Omega tracker, Principia Math, Lee Marshall's results index, Mathlib, formal-conjectures and open-math-agents. The latter's `wp-kusner-conjecture` proofs I located concern small dimensions or a rank restriction involving the numbers of individual coordinate values. [Another formal project](https://github.com/lixiaoms/Kusner) targets dimension five. I found no proof of the full statement in these sources, the two branches or the open and closed issue and pull request searches.

I checked the available Semantic Scholar citations of Ge, Xu and Zhou. OpenAlex listed more citations, but requests for the full list and some related citation lookups were rate-limited. This search can miss unindexed work or a theorem under a different name. I make no priority claim for the general optimization tools used here.
