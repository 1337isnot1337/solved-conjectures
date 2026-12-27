# Sources for the growing-sample bounds

OpenAI Codex and Cinna Davis, 26 December 2026

## What the transfer estimates address

Erdős asks about the exponential growth of the ordinary diagonal Ramsey numbers in (4) on printed page 10 of <https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2>. The problem is indexed at <https://www.erdosproblems.com/77>. A conclusion about uniform random restrictions needs a hypothesis on the sequence of hosts. The estimates here use ordinary cut distance at a rate expressed in the sample size. They give no such rate for unrestricted extremal colorings.

The fixed-graphon law at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md> gives an almost sure limit in a coupled sequence. Its restriction argument permits sample orders growing sufficiently slowly along a convergent sequence. In <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-upper.md> the sampling kernel can change at each order. The conclusions are in probability along each sequence meeting the given rate. No simultaneous assertion over sample sizes on a single random chain is used.

## Fixed kernels and the lower bound

Martin Doležal, Jan Hladký and András Máthé prove the logarithmic clique law for a fixed graphon of positive essential infimum in Theorem 2.5, with the variational coefficient in (6), at <https://arxiv.org/pdf/1510.02335v3#page=4>. For a positive finite matrix, normalizing the integrals of their test function over the parts gives the simplex formula in the upper-tail proof. For a fixed step graphon with zeros one can bound it above by flooring its entries at $`e^{-A}`$ and let $`A`$ grow. For a finite positive minimum cost, restricting to the parts supporting a minimizing vector gives positive entries there and the same minimum. The number sampled there is linear with high probability. A unit diagonal gives a linear clique, and all-zero diagonals bound the clique number of the exact target by its part count. The transfer question concerns perturbations of the sampling law.

The same paper gives oscillation in Proposition 2.1 and the countable partition theorem in Theorem 2.3 at <https://arxiv.org/pdf/1510.02335v3#page=3>. For weighted clique counts and shared edges see (58) at <https://arxiv.org/pdf/1510.02335v3#page=25> and Claim 7.9.1 at <https://arxiv.org/pdf/1510.02335v3#page=26>. In the transfer proof the weights are fixed on assigned rectangles. A maximal feasible grid supplies almost everywhere upper bounds there. A fractional moment then controls the extensions of every possible overlap after changing the kernel.

Vladimir Nikiforov's Theorem 1 at <https://arxiv.org/pdf/math/0703554#page=1> supplies the logarithmic sides of the complete multipartite graph in the block construction. The block size is fixed before choosing the localization accuracy. For sparse induced graphs we use Paul Erdős and Endre Szemerédi's Theorem 2 at <https://users.renyi.hu/~p_erdos/1972-08.pdf#page=2>. Boris Bukh and Benny Sudakov give the density formulation in Theorem 2.1 at <https://www.ias.edu/sites/default/files/math/csdm/05-06/bsudakov_induced_subgraphs_of_ramsey_graphs.pdf#page=3>.

## Upper bounds and related counting results

Gilles Pisier states the real matrix form of Grothendieck's theorem in Theorem 1.1 at <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=3> and the factorization in (1.3)–(1.4) at <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=4>. We apply this to the discrepancy matrix with both cell masses included. The resulting probability weights can vary across cells. Their sizes determine the order of the pair replacements.

Bernardo Quintero's Proposition 7 at <https://hexagonmath.org/pdf/2612.05744v1#page=6> uses a related polynomial and degree induction for independent sets in regular graphs with a least-eigenvalue bound. Corollary 8 at <https://hexagonmath.org/pdf/2612.05744v1#page=8> gives an application in a regular spectral regime. The continuous induction here counts cliques only in the exceptional population left after truncating the weights in the finite-step proof.

Anirban Basak, Shankar Bhamidi, Suman Chakraborty and Andrew Nobel give relative counts of growing induced subgraphs under degree and common-neighborhood hypotheses in Theorems 1.1 and 1.4 at <https://arxiv.org/pdf/1610.03762#page=3> and <https://arxiv.org/pdf/1610.03762#page=4>. These give growing-sample results in special cases. Ordinary cut error alone allows individual exceptional vertices. For example, isolating one vertex changes the cut norm by at most $`2/N`$ in an $`N`$-vertex graph.

For earlier use of constraints on subcollections of blocks, see Mikhail Isaev and Mihyun Kang's maximum over subvectors in (2.2) and their discussion of balanced independent sets at <https://arxiv.org/pdf/2109.00737#page=6> and <https://arxiv.org/pdf/2109.00737#page=7>. In the finite-step proof we impose a necessary inequality on every realized subclique. For general target graphons the restrictions on later classes play a related role. These comparisons give context for the proof and establish no priority claim.


## Verification and limits

Independent written AI reviews checked the finite rectangles and their rounding, the relative comparison for deleted slots, the fractional moment method, the bounded-size conditioning for a deterministic host and the upper bounds by weight classes. The proof uses fixed targets throughout. Constants in the rectangle construction need not persist when the target changes. The finite-step threshold is sharp in order for the upper tail. A matching general threshold for both tails remains open.

<details>
<summary>Citation</summary>

Please credit OpenAI Codex and Cinna Davis and cite the [manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer.md) and the [project](https://itsdavis.com/). Please cite the earlier work listed here separately.

</details>
