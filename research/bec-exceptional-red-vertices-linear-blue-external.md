# BEC packing with sublinear-chromatic exceptional vertices and linear blue external degree

**Scope.** A structural partial of the Bollobás–Eldridge–Catlin conjecture. Direct author audit only; no independent review, Lean verification, or priority claim.

**Theorem.** Fix constants $\gamma,F>0$. For sufficiently large $s$, take $L\ge s+2$ and graphs $R,B$ of order $Ls$. Suppose $\Delta(R)\le s$. Assume there is a set $Z$ of at most $Fs$ red vertices with $\chi(R[Z])\le F\sqrt{s}$ such that $R-Z$ has a proper coloring whose nonempty classes have size at least $\gamma s^2$. If $B$ has a partition into clusters of size $s$ in which the external degree is at most $\eta s$, for a sufficiently small fixed $\eta=\eta(\gamma,F)>0$, then $R,B$ pack. In particular a bounded-chromatic red coloring can have any number of small colors compatible with these exceptional-set bounds; edges within and incident to the exceptional set need not be sparse. Neither quotient degree, interface shapes, nor red divisibility are restricted. At $L=s+2$ and both actual maxima $s$, the BEC product is exactly $Ls+1$.

The construction uses the [block-scale packing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/8aa4d3f15844f7e4372a960008736f50ab135e6d/research/bec-macroscopic-colors-linear-blue-external-degree.md), but the number of individually assigned clusters now grows. A local constraint on the blue incidence inside their union replaces the old pairwise constraints.

## Red partition

Let $d$ be the maximum blue external degree, and choose $\eta\le1/4$. By [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0), $L>3s$ is immediate for large $s$, since $\Delta(B)\le s-1+d$; hence assume $L\le3s$. The number of macroscopic colors is at most $3/\gamma$ and at least one exists for large $s$. Choose one as a reserve. Take the remainder modulo $s$ out of each other macroscopic color. Refine the original color classes of $R[Z]$ and each of these remainders into nonempty independent pieces of size at most $q=\lceil\sqrt{s}\rceil$. Write the pieces as $X_1,\ldots,X_b$. There are $O_{\gamma,F}(s)$ vertices in the pieces, and the initial number of independent sets to refine is at most $F\sqrt{s}+3/\gamma$. Splitting an independent set of size $m$ costs at most $m/q+1$ pieces. Therefore $b=O_{\gamma,F}(\sqrt{s})$.

Pad each $X_i$ to an independent block of size $s$ using $s-|X_i|$ unused vertices $Y_i$ from the common reserve avoiding all of $X_i$. At most $bs$ reserve vertices were used earlier and at most $qs$ are excluded by edges from the current piece. Thus the available safe pool at every step has size at least $(\gamma/2)s^2$ for large $s$.

We impose two conditions when choosing $Y_i$ as a uniform subset of that safe pool.
1. For every other piece $X_j$, the red edge count between $Y_i$ and $X_j$ is at most $As$, with a fixed constant $A=A(\gamma,F)$. The expected count is at most $(2/(\gamma s))|X_j|s\le 2q/\gamma$ by the red degree cap and the inclusion probability. Markov and the union bound over $b=O_{\gamma,F}(\sqrt{s})$ pieces put the total failure probability below $1/4$ by taking $A$ large enough.
2. For every red vertex $u$, the number of its neighbors in $Y_i$ is at most $q$. The probability of even $q$ neighbors is at most $(2e/(\gamma q))^q$: union bound over the possible neighbor $q$-sets and use that the probability each is included in the sample is at most $(2/(\gamma s))^q$. A union bound over at most $3s^2$ vertices is $o(1)$.

Thus such $Y_i$ exists given every already chosen padding. The small blocks $X_i\cup Y_i$ are independent. Each red vertex has at most $2q$ neighbors in any one of them. Two distinct small blocks have at most $q^2+2As=O_{\gamma,F}(s)$ red edges between them: the $X$–$`X`$ board has at most $q^2$ entries, the two $X$–$`Y`$ boards were controlled, and the common reserve has no red edges. Remove all padding from the reserve. The remaining big colors are independent and of size at least $(\gamma/2)s^2$. Their sizes are multiples of $s$, including the reserve by subtracting the sizes of all other blocks from $Ls$.

## Blue partition

If $b=0$, only large blocks are needed. If $b>0$ and $d=0$, any $b$ clusters work. Otherwise choose $2b$ distinct blue clusters uniformly; this is possible for large $s$. The expected number of intercluster blue edges within this selection is at most
```math
\frac{Lsd}{2}\frac{2b(2b-1)}{L(L-1)}\le 2d b^2,
```
using $L-1\ge s$. Some choice has at most that many edges. The sum of internal incidence over the selected clusters is then at most $4db^2$. Fewer than $b$ clusters have more than $4db$ incident edges to the other selected clusters. Delete those clusters, and keep any $b$ of the remainder. Map the small blocks to these clusters arbitrarily. Each chosen small cluster sends at most $4db$ edges to the other small clusters. Allocate all other blue clusters in whole-cluster unions to match the remaining big red blocks. Every blue slot still has at most $d$ edges to other blocks.

## Permutation lift

Use the predecessor's canonical-event lopsided dependency graph and weights $p_E=1/(m_I m_J)$ for events on blocks $I,J$ of sizes $m_I,m_J$. Recall the two endpoint counts: the weight at a red vertex $u$ in block $I$ is the sum of $\deg_R(u,J)e_B(I,J)/(m_I m_J)$ over other blocks, and the weight at a blue slot in $I$ is the sum of $e_R(I,J)/(m_I m_J)$ over its external blue edges to $J$.

Whenever at least one block in a term is big, the normalized blue and red edge counts are at most $2d/(\gamma s^2)$ and $2/(\gamma s)$, respectively, by applying the degree bound from the smaller block. Thus those terms contribute at most $2d/(\gamma s)$ per endpoint (at most $s$ red neighbors or $d$ external blue neighbors).

For terms between two small blocks, at a red vertex $u$ the degree to each other small block is at most $2q$ and the total blue incidence from its cluster to the other small clusters is at most $4db$. Thus the red weight from these terms is at most $8qbd/s^2=O_{\gamma,F}(d/s)$. At a blue slot there are at most $d$ external edges; each has normalized red board cost at most $(q^2+2As)/s^2=O_{\gamma,F}(1/s)$. Its total weight is also $O_{\gamma,F}(d/s)$.

Take $\eta$ small enough that every endpoint has weight at most $1/16$. An event has four endpoints, so the total probability weight of its neighbors is at most $1/4$. In the [canonical-injection lopsided local lemma](https://doi.org/10.37236/981), take $x_E=2p_E$; then the product of $1-x_F$ over its neighbors is at least $1-2/4=1/2$. The local-lemma condition is satisfied. There are no intrablock red edges, completing the packing.

## Direct checks

The size and color restrictions govern only the exceptional set and the reserve, not the red graph's edges across them. The $O(s)$ exceptional order and $O(\sqrt{s})$ exceptional chromatic bound both enter the number of pieces; an exceptional clique of linear size is not covered. The blue selection requires only a bound on total incidence within the selected family, not independence between chosen pairs. The probabilities for padding are conditional on all previously chosen pads; the safe-pool lower bound holds deterministically at every step. This does not prove unrestricted BEC.

## Prior-art boundary, December 12, 2026

[Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) treat bounded actual maximum degree at the exact bound; Kim–Liu treat the asymptotic general bound with fixed slack and record Kun's unpublished exact large-order announcement. [ABSS v2, Theorem 1](https://arxiv.org/html/2607.17808v2) has a bipartite input and maximum degree at most a constant times the fifth root of the order, not the present exact growing-degree regime. Their forthcoming bounded-chromatic extension by D. Y. Kang and J. Kim is cited in Kim–Liu; no primary manuscript located in this screen.

[Hideto Ishihara's 2025 technical report](https://doi.org/10.11517/jsaisigtwo.2025.AGI-031_01), PDF §2.240, Theorem 146, was inspected directly after the title turned up in a current search. The printed hypothesis is the strict product inequality with right-hand side n+1, so it omits equality, which is the exact regime of the present BEC program. Its brief argument does not justify the existence of the two disjoint color-defined spanning copies it requires. I do not rely on it as an established result even in the strict regime, and its statement does not subsume the exact-bound claim. This is a bounded prior-art screen, not a priority certification.
