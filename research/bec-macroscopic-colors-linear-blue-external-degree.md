# BEC packing with macroscopic red color pools and linear blue external degree

**Status.** Restricted exact-threshold theorem, directly author-audited. No independent review, Lean formalization, or priority claim. The unrestricted Bollobás–Eldridge–Catlin conjecture is not resolved. See [issue #156](https://github.com/1337isnot1337/solved-conjectures/issues/156).

## Statement

For every fixed $\gamma>0$ there is an $\eta=\eta(\gamma)>0$ with the following property for sufficiently large $s$. Let $R,B$ be graphs of order $Ls$, where $L\ge s+2$. Suppose $\Delta(R)\le s$ and $R$ has a proper coloring with every nonempty color class of size at least $\gamma s^2$. Suppose $B$ is partitioned into $L$ clusters of size $s$ and every blue vertex has at most $\eta s$ neighbors outside its cluster. Then $R$ and $B$ pack. This has no quotient-degree, per-interface, parity, or red divisibility requirement. If $L=s+2$ and both actual graph maxima are $s$, the product is exactly $Ls+1$.

In contrast to the [small-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/bd3129027c017c205d6b9d4e8d98602af1e11fe0/research/bec-large-color-pools-growing-external-degree.md), here all bulk colors stay as single permutation blocks. Only the nondivisible remainders are assigned to clusters individually. This change permits a *fixed positive fraction* of external neighbors, rather than an $o(s)$ bound, for macroscopic colors.

## Prepare the red blocks

Write $d$ for the maximum external blue degree, and take $\eta\le1/4$. If $L>3s$, then $2\Delta(R)\Delta(B)\le 2s(s-1+d)\lt Ls$, and [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0) gives a packing. Thus assume $L\le3s$. Without loss of generality $0<\gamma\le1$. There are at most $k_0=\lceil3/\gamma\rceil$ nonempty color pools. Set aside a color as a common reserve. Pad the remainder of every other color whose size is nondivisible by $s$ to make an independent set of size $s$, as follows. Throughout, the unused reserve $A$ has size at least $(\gamma/2)s^2$ for sufficiently large $s$, since it loses at most $k_0s$ vertices.

For a color $C$ with remainder size $r>0$, sample an $r$-subset $X$ of $C$ uniformly. Each $a\in A$ has at most $s$ red neighbors in $C$, so the probability that $a$ has no neighbor in $X$ is at least $\exp(-4/\gamma)$ for sufficiently large $s$. Indeed, in each of at most $s$ draws, conditional on previous avoidance, the probability of a neighbor is at most $s/(\gamma s^2-s)$; multiply the avoidance probabilities and use $\log(1-x)\ge-2x$ for $0\le x\le1/2$. Let $A_X$ be the safe reserve left by $X$. Then $\mathbb E|A_X|\ge b s^2$, where $b=(\gamma/2)\exp(-4/\gamma)$.

Demand in addition that the number of red edges from $X$ to each earlier padded group $I$ be at most $Ks$. To see that this can be done, the whole color has at most $s^2$ edges to $I$ by the red degree cap and $|I|=s$. The sample inclusion probability is at most $1/(\gamma s)$, so the expected edge count is at most $s/\gamma$. By Markov's inequality and a union bound, the probability that any constraint fails is at most $k_0/(\gamma K)$. Choose $K=K(\gamma)$ large enough that this is at most $b/12$. Since $|A|\le3s^2$, the contribution of failing samples to the safe-set expectation is at most $(b/4)s^2$. Some sample satisfying all constraints thus has $|A_X|\ge(b/2)s^2$.

From this fixed safe set draw a uniform $(s-r)$-subset $Y$. Each earlier padded group again has at most $s^2$ edges to the whole safe set, so the expected edge count to $Y$ is at most $2s/b$. Make $K$ larger if necessary so that $2k_0/(bK)<1$. Markov and the union bound give a choice of $Y$ with at most $Ks$ red edges to each earlier padded group. The new group $X\cup Y$ is independent by construction. All pairs of padded groups now have at most $2Ks$ red edges between them. Remove $Y$ from the reserve and continue. This argument conditions only on previously fixed groups and the current safe set, not on unproved sample independence.

Each remaining color is still independent and has size at least $(\gamma/2)s^2$. Its size is divisible by $s$: for ordinary colors by removal of their remainder, and for the reserve by subtraction from the total available order. These large remaining pools and the at most $k_0$ padded groups give the red blocks.

## Prepare the blue blocks

Use one blue cluster per padded group, chosen greedily so that between every pair of chosen clusters the blue edge count is at most $4k_0d$. When $d=0$ all choices work. When $d>0$, for a previously chosen cluster the count of other clusters with more than $4k_0d$ edges to it is at most $s/(4k_0)$, since its total external incidence is at most $ds$. Even after excluding the chosen clusters themselves there is a free choice, since $L\ge s+2$ and $k_0$ is fixed. Arbitrarily split the remaining blue clusters into unions of whole clusters whose sizes match the large red pools. Each red block is matched to a blue block of the same size. Every blue vertex has at most $d$ edges to other blue blocks because no cluster was split.

## Block-scale local lemma

Choose independent uniform bijections between corresponding blocks. Write $m_A$ for the size of a block $A$ and $e_R(A,B)$, $e_B(A,B)$ for the red and blue cross counts in corresponding blocks. A canonical collision event $E$ specifies two assignments mapping an interblock red edge onto a blue edge with the same pair of blocks; it has probability $p_E=1/(m_A m_B)$. Join events if they share a red vertex or a blue slot. This is the canonical lopsided dependency graph: from the conditional bijections given $E$, swap each specified image independently with a uniform slot in its own block. The output is uniform in each block (every resulting permutation has a unique release slot and preimage permutation in each affected block). Newly created assignments involve only the red vertices or blue slots named in $E$, so nonneighbor avoidances survive release. Bayes' rule gives the required lopsided bound; see also [Lu–Székely](https://doi.org/10.37236/981).

For a red vertex $u$ of block $A$, the total probability weight of events using it is
```math
\sum_{B\ne A}\deg_R(u,B)\frac{e_B(A,B)}{m_A m_B}.
```
For terms with $B$ large, the blue fraction is at most $d/m_B\le 2d/(\gamma s^2)$, since $e_B(A,B)\le dm_A$. For $A$ large and $B$ small, use $e_B(A,B)\le dm_B$ for the same bound. When both are small, the blue fraction is at most $4k_0d/s^2$ by their placement. Because $\sum_B\deg_R(u,B)\le s$, the incidence weight is at most $\max(2/\gamma,4k_0)d/s$.

For a blue slot $a$ of block $A$, the total weight sums $e_R(A,B)/(m_A m_B)$ over its external blue edges to blocks $B$. When either block is large, $e_R(A,B)\le s\min(m_A,m_B)$ and the fraction is at most $2/(\gamma s)$. When both are small, the bound $2Ks$ on their red cross count gives at most $2K/s$. There are at most $d$ external blue edges at $a$. So the total weight is bounded by $\max(2/\gamma,2K)d/s$.

Let $M=\max(2/\gamma,4k_0,2K)$ and choose $\eta\le 1/(16M)$. Each event touches four endpoints, so the sum of all its neighbor probabilities is at most $4Md/s\le1/4$. Take the asymmetric lopsided local lemma parameters $x_E=2p_E$, which lie strictly between zero and one for large $s$. For each event $E$,
```math
\prod_{F\in\Gamma(E)}(1-x_F)\ge 1-\sum_{F\in\Gamma(E)}x_F\ge 1/2.
```
Thus $p_E\le x_E\prod_{F\in\Gamma(E)}(1-x_F)$, and collision-free bijections exist. Within blocks there is no red edge, so this packs both graphs regardless of the blue interiors.

## Scope audit

The small–small terms need *two different controls*: blue interface counts for the red endpoint weights, and red interface counts for the blue slot weights. Only constantly many clusters are reserved for the small blocks. No lower bound on the size of individual interfaces is needed. In the large blocks the number of events is not artificially bounded by the order of a single cluster; an event carries its actual inverse block-size product. None of this uses a bounded actual graph maximum or positive slack in the degree product.

Primary scope check, December 12: [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give sufficiently-large-order exact results with a bounded actual maximum degree. Kim–Liu's general result uses constant relative slack. Their introduction records Kun's announced exact large-order result without an available manuscript; a valid proof of that announcement would subsume this special case on the exact gate. The source check and author audit do not establish independent review or priority.
