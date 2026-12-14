# Initial-run log-concavity and a sharp rank-sweep criterion

14 December 2026. Follow-up to #2255. Written proof, no independent mathematical review or priority claim. This is not a full resolution. Uses [Stanley’s rank theorem](https://math.mit.edu/~rstan/pubs/pubfiles/48.pdf).

In a two-chain seam, let q_i denote the mass of extensions in which b_1 occurs after exactly i A labels, for 0≤i≤p. Then (q_0,...,q_(p−1)) is log-concave. Indeed for i<p there is a later A, so all right vertices outside B are after b_1 because they follow that A. All left vertices outside A precede b_1, and no B precedes b_1. Thus this cell is exactly the event that the rank of b_1 is |L outside A|+i+1. Conversely that rank forces the same cell: if all A are already before b_1 its rank is at least |L|+1, whereas the stated rank is at most |L|. Stanley applies to these consecutive ranks. The final cell i=p can pool several ranks and is deliberately excluded.

There is a sharper factorization of consecutive slopes. Replace L by the induced chain A (delete L outside A), keeping R intact. The surviving cross board is unchanged; in the reduced poset the left survival factor is identically one. Its initial-run probabilities, up to a common positive normalization, are q_i/alpha(p−i). Therefore both sequences (alpha(p),...,alpha(1)) and (q_0/alpha(p),...,q_(p−1)/alpha(1)) are log-concave, by the [survival theorem](https://github.com/1337isnot1337/solved-conjectures/blob/eecfc78cceb94e6aff2c4a4dc8a758b25de1dd46/research/one-third-two-thirds-interface-survival-log-concavity.md) and the same rank argument in the reduced poset. Both have interval support where applicable; q_0 is positive since b_1 can be placed before all A in the projected shuffle. In particular if p≥2 and q_1≤q_0 every later proper jump is dominated by its accumulated left mass. If q_1>q_0, then writing lambda=q_0/q_1 yields, at every step i<p, the bound u_i≥q_i(lambda+...+lambda^i) for u_i=q_0+...+q_(i−1). This follows by iterating the nonincreasing successive ratios. For lambda>1/2 this again leaves only a bounded initial window. Compared with the [survival-weighted sweep](SURVIVAL-WEIGHTED-SWEEP.md), this test uses just the first adjacent probability ratio and not the entire survival profile, and the [exact reinsertion identity](https://github.com/1337isnot1337/solved-conjectures/blob/2ddb041247c74da2cb754e915649e59c0a4d03ae/research/one-third-two-thirds-interface-exact-jump-factor.md) computes that ratio from one suffix ratio and one reduced right-weighted expectation.

The first ratio cannot simply be assumed at least one: the published crossing obstruction has q_0/q_1=3/4. Its early jump remains the barrier. No computation was used.

## The pooled no-crossing tail

The omitted mass q_p is exactly the upper rank tail starting at rank |L|+1. If p≥2 and the last proper slope r=q_(p−1)/q_(p−2) is less than one, the same rank log-concavity bounds every later point ratio by r. Thus

```math
q_p\le q_{p-1}\frac{r}{1-r}.
```

The geometric sum is an upper bound, not an equality for finite support and r>0. In particular if r≤1/2 the pooled no-crossing cell is at most the last proper cell. This controls when the final pooled cell can be large; it does not assert log-concavity across that pooled cell.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/68774bb531d740d1b56f43e142df43feae053cc2/research/one-third-two-thirds-interface-rank-sweep.md).
