# Check of the four-clique iteration

**Author's review, 12 December 2026.** The proposed [bound](scale-budget.md) is partial. The target in [#1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531) is constant-factor order. The proposed denominator for four has an extra $(\log\log t)^{9/2}$. Neither independent mathematical review nor Lean verification has been performed.

## Parameter checks

Let $D$ be the **scheduled bound**, $Y=\log\sigma$, $\sigma=\log q$, $\lambda\le\log Y$ tending to infinity, $K=DY$, $P=\lambda K$, $\kappa=Y^{3/2}\lambda^{12}$. The full-range [geometric lemma](sparse-pairs.md) uses $Y\le K\le C\sigma/(\sqrt Y\lambda^{12})$ here. In particular $\lambda^2 K=o(\sigma)$ and the moment order goes to infinity. The separate [variance lemma](local-pairs.md) has a local parameter $h$ which need only be at least one.

Here are the relevant ratios, ignoring fixed constants. The bounds hold uniformly for $1\le D\le C\sigma/\kappa$.

| Quantity | Bound |
| --- | --- |
| Fraction of each block used in either exposure history | $\lambda^{-2}$ |
| Incomplete block loss divided by $k$ | $m/k=O(D/(\sigma\sqrt Y\lambda^8))$ |
| Loss of all blocks at the ends of the tree cuts, divided by $k$ | $O(m\sigma/(Kk))=O(1/\kappa)\lambda^4$ |
| Mean trimming rate from deficits | $D/K=1/Y$ |
| Information charge for unusable blocks | $q\lambda^2 D/T\le1/Y$ |
| Integer guard width times $m/k$ | $O(\lambda^4/\kappa)$ |
| Number of blocks needed for the last integer guards | $O(1+\sigma/K)$ |
| Sum of the sparse deletions divided by $k$, over all steps | $O(\lambda^{-2})$ |
| Cost $qP\sigma$ divided by $kD$ | $O(1/(\sqrt Y\lambda^{11}))$ |
| Sparse-node cost $qP\sigma\sqrt Y$ divided by $kD$ | $O(\lambda^{-11})$ |
| Dense-node cost $q\sigma D Y^{3/2}\lambda^3$ divided by $kD$ | $O(\lambda^{-9})$ |

The deterministic schedule has $o(Y)$ performed steps. No union bound over steps is needed for sparse deletions. Formula (3) of [the tree argument](pivot-tree.md) already counts their sum. The constant $`C_*`$ in the schedule can absorb fixed per-slot costs. In particular even very slow growth of $\lambda$ suffices.

## Points checked in the argument

1. **Marginal sizes.** Inverting the two endpoints of a poor reversed slot changes $u$ to $4\sigma-u$. All open slots can consequently use one orientation. The projection to a block label uses retained probability and incidence mixing on the adjacent donors. It could fail for a block with a large drop, whose cost is explicitly counted.
2. **Selection of the common index.** The one-pass estimates only require that, given the used indices, the fresh one is uniform among those unused in that pass. Uniform disjoint histories followed by one common fresh index have this property after marginalizing the other history. All one-pass errors are summed before choosing a pass or a pair using both histories. Pointwise tests are sampled later, independently of those histories and actual targets once the supports are fixed.
3. **Sparse charges.** The charge to a fixed interval starts at the first step that marks it. A later slot deleted there had to survive that first step, with a controlling label in its triple. A label at an integer state could go to a different integer state freely, which is why the charged intervals have margins from every integer. The dyadic length is at least $C_6\lambda^2 K$, enough even for one-step uncertainty from the preceding context. Each actual deletion counts a slot only once at each charged interval.
4. **Gaps and identical labels.** The tree uses time order even at equal labels. Its children can have a common boundary point. The central fifth is strictly inside the node, so its label bin is intact at nonterminal nodes. A gap cut passes only the appropriate one-sided cap, and the two boundary tests start from the incoming domains. Intersections along any path therefore use donors on the correct side of every remaining target.
5. **Interior variance.** On two distinct planes through a center the products of the conditional means cancel in the covariance. The remaining terms all contain a positive power of the overlap. Hölder applied to the sum over pairs gives a gain even when that power is one. For positive $g$ the integrated radial count is divided by $B^2e^{-L_3/2}$, with $B=q^3/n'$, leaving $O(n e^{-L_3/2})$ bad centers. In the plane reduction the lift threshold is essential for preserving the two domain gaps. The ambient test uses a union estimate only within the known domain.
6. **Integer classes.** The proof of the two-representative selection uses independent choices across blocks under a single history. The union bound is made before selecting usable representatives. A high chance of incidence from a specific donor is handled by a separate flag test. The test for low hits is used only where its binomial threshold is justified.
7. **Dependencies.** The construction and entropy bounds use [the original credited inputs](sources.md). At large gaps or special sizes the proof still depends on OAI's high-moment enumeration with the [fixed-batch alteration](sparse-pairs.md). The smaller-domain argument by itself does not imply the new result. A separate audit of the imported geometric arguments and the interaction of the two exposure histories would be valuable.

## Reproducible finite check

Run `python3 check_tree.py` in this directory with assertions enabled. The [script](check_tree.py) exercises the time-order rules, boundary clipping, identical labels, hidden gaps, removal of singleton bins and assignment of targets to pairs. It enumerates 8,007 sorted lists of lengths one through six with repetition from a ten-coordinate grid, then uses 1,500 seeded lists with varying target masks. The checked run visited 51,309 nodes, including 22,005 central gaps and 3,817 clipped singleton cases. It checks a particular choice of central pairs. It does not verify the probability estimates, the asymptotic recurrence, or the theorem.
