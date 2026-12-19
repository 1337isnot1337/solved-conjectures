# From marginal distributions to an almost perfect matching

[Sampling assertion](packing.md#1-sampling-assertion) · [Projection estimate](moments.md) · [Scope](README.md)

We deduce the packing theorem from the sampling assertion. We include the random rounding argument to specify exactly which uniformity is needed.

## 1. Making a sample close to uniform on each interval

For a fixed $P$ take the four densities from the sampling assertion as a vector in the Hilbert space $L^2(\nu)^4$. They converge weakly to four copies of the density of $\nu_P$, the reference law conditioned on squarefreeness above $P$. Indeed the convergence holds against bounded functions and the norms are bounded. For every starting index we can take a **finite mixture** of later samples whose four densities are simultaneously arbitrarily close in $L^1$ to those of $\nu_P$. To see this, subtract the limit. Choose successively vectors of this weakly null sequence whose inner products with all earlier choices have absolute value below a prescribed $\epsilon$. The squared norm of the average of $L$ choices is at most the squared norm bound divided by $L$, plus $\epsilon$. This gives the claim by Cauchy–Schwarz.

Fix $Y$ and a desired error $\delta>0$. Use $c=(-1,1,1,1)$, $b=(1,3,3,3)$. Choose $P>Y$ large enough that $\nu_P$ is within $\delta$ in total variation of $\nu$, possible by the bound $`\sum_{p>P}p^{-2}`$ for failure of squarefreeness. Take the mixtures with $L^1$ error below $\delta$ at this fixed $P$. There is no need to bound the original $L^2$ norms uniformly in $P$.

Take a fixed interval $I=(a,b']$ with $0<a<b'\le1$. Write $I_0=I/3$ and $I_j=I$ for $1\le j\le3$. Choose the ratio tolerance $\eta$ so small that for every sample the intervals $`(M_i/M_0)I_0`$ and $I_i$ differ in length of symmetric difference by at most $\delta|I_i|$. For each component $H$ of a finite mixture and each outcome, take $g$ uniformly among positive integers with

```math
 g M_0/N\in I_0,\qquad p\nmid g\quad(P\lt p\le Z_H).
```

For sufficiently large $N$ there are such integers by periodicity. Form $n_i=gM_i$. They satisfy (1) of [the packing theorem](packing.md) and multiplication by $g$ preserves all nontrivial marks, merely shifting the exponents of prime powers witnessing them.

Given $H$ and the sample, $n_i$ is uniform in its scaled interval with its prescribed valuations on $`(P,Z_H]`$. Indeed division by $M_i$ recovers the allowed integers $g$. Moving this marginal interval to $I_i$ costs $O(\delta)+o_N(1)$ in total variation, by counting the periodic class in each interval and their intersection. All the mixtures and outcomes are finite before $N$ grows.

To compare different $H$ use the largest $Z_H$ in the mixture. For the moved interval, valuations at the extra primes are asymptotically independent with law $\nu$, by periodicity. This convergence is in total variation, since there are finitely many primes and the tail of any one valuation has arbitrarily small mass by counting multiples. Given the enlarged list of valuations, the integer is uniform on its cell for each component. Thus the mixture estimate above, and the same periodicity for an unconditioned integer in $NI_i$, give a marginal within $O(\delta)+o_N(1)$ in total variation of uniform on $NI_i$. Discard outcomes with any position outside its prescribed interval. The resulting subprobability changes the marginals in total mass by at most $O(\delta)+o_N(1)$.

## 2. A fractional matching with small pair degrees

Use finitely many intervals $`I=9^{-j}(1/3,1]`$, $0\le j<J$. Together with their thirds they partition $`(9^{-J},1]`$. Choose $9^{-J}\le\delta$. Multiply the subprobability for each $I$ by $N|I|/3$ and add the resulting weights on the four-element subsets, recording one witnessing order for each. In $NI/3$ the intended vertex degrees are one from the root. In $NI$ they are one from the three tail positions together. Rounding the interval sizes costs $O_J(1)$ in total. Therefore the sum over vertices of the absolute difference of weighted degree from one is at most $O(\delta N)+o_N(N)$. Here the constants for the marginal errors can be taken absolute by the relative symmetric difference bound.

Reduce the weights to give maximum degree at most one. Process the vertices in turn, reducing incident weights by the current excess over one if positive. The total weight lost is at most the original sum of excesses, so the total deficit is still $O(\delta N)+o_N(N)$.

Repeat this finite construction in $L$ layers. At each new layer start all mixtures so far out that the three-position witnesses exceed all $Z_H$ from earlier layers. **A pair of distinct integers cannot occur in edges from two layers.** In any two positions a prime witnessing the triple that omits the first divides just the second of those positions. It survives in the reduced ratio, even after multiplication by $g$. In the earlier layer every prime of the reduced ratio lies below the new witness.

Now average the $L$ layers. The maximum weighted degree is at most one, the total deficit is $O(\delta N)+o_N(N)$, and the sum of weights on edges containing any fixed pair is at most $1/L$. Taking $\delta$ to zero and $L$ to infinity sufficiently slowly gives the hypotheses of the following lemma for every sufficiently large $N$. Explicitly one may use $\delta=1/j$, $L=j$ after a sufficiently large increasing sequence of thresholds depending on $j$.

## 3. Random rounding

**Lemma.** In a sequence of hypergraphs on $N$ vertices with fixed edge size $r\ge2$, suppose nonnegative weights give maximum degree at most one, total degree $N-o(N)$ and maximum pair degree $o(1)$. Then there are disjoint edges covering $N-o(N)$ vertices.

Fix $A>0$, $0<\tau<1$ and run $s=\lceil A/\tau\rceil$ rounds. In each round select the current edges independently with probabilities $\tau w_e$ using their current weights. Keep as matching edges those selected edges meeting no other selected edge. Remove **all** vertices touched by selections, including collisions. Multiply weights on surviving edges by $`e^{(r-1)\tau}`$. The maximum degree is bounded deterministically by $`B=e^{(r-1)(A+1)}`$ and the maximum pair degree stays $o(1)$ throughout, for fixed parameters. Each edge weight is at most the corresponding pair bound, so the probabilities are valid for large $N$.

We verify inductively that on the current vertex set $V$ with degrees $d_v$,

```math
 \mathbb E\sum_{v\in V}|d_v-1|=o(N)
 \tag{1}
```

at each round. Condition on the current hypergraph. For a set $S$ of at most $2r$ vertices the probability that all survive is

```math
 \prod_{e:e\cap S\ne\varnothing}(1-\tau w_e)
 =\exp\left(-\tau\sum_{v\in S}d_v+o(1)\right)
 \tag{2}
```

uniformly. Multiple counting costs $o(1)$ by the pair bound and the sum of squared incident weights is $o(1)$ by the maximum edge and degree bounds. In particular the expected number of survivors is $e^{-\tau}\mathbb E|V|+o(N)$ by (1) and (2).

For a vertex $v$ condition also on its survival, which by (2) has probability bounded below. Its new degree is the rescaled sum of weights on incident edges whose other vertices all survive. Dividing (2) for the edge by (2) for $v$ shows that its conditional mean differs from $d_v$ by at most

```math
 O_{A,r}\left(\sum_{e\ni v}w_e
            \sum_{u\in e\setminus\{v\}}|d_u-1|\right)+o(1).
```

The sum over $v$ of the main error is at most a constant times $`\sum_u d_u|d_u-1|`$. The conditional variance is $o(1)$ uniformly. Indeed two incident edges sharing only $v$ have conditional covariance of their survival indicators $o(1)$ by (2) on their union. The sum of products of weights on ordered pairs sharing another vertex is $`\sum_{e\ni v} w_e\,o(1)=o(1)`$ as an upper bound, by the pair condition, including identical edges. The bounded rescaling preserves the estimate. Cauchy–Schwarz now bounds the expected absolute fluctuation by $o(1)$ per vertex. Together with the previous mean bound and the induction hypothesis this proves (1) for the next round.

The expected number left after all rounds is at most $e^{-A}N+o(N)$. Vertices removed in collisions cost at most $`2r\tau^2\sum_v d_v^2\le2r\tau^2 B^2 N`$ in expectation per round, by summing over intersecting selected pairs. Thus the expected uncovered proportion is at most

```math
 e^{-A}+2r(A+1)\tau B^2+o(1).
```

Choose $A$ large, then $\tau$ small at that $A$, and finally $N$ large. Some outcome achieves arbitrarily small uncovered proportion, proving the lemma. Applying it with $r=4$ finishes the packing theorem.
