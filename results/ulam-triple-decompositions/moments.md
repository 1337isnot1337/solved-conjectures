# Aligning link graphs in several systems

We prove the remaining lemma for [the intermediate estimate](simultaneous.md). The idea is to align two vertex classes at random. At a vertex of the third class, many possible choices in the other systems can then give more hits than a single random choice would give. A second moment calculation will let us use different third-class vertices for different choices.

## Hypotheses

Use K = k−1 ≥ 3, $`L=\log n`$, $`a=1/(1000k^2)`$, $`b=a/(100k)`$, and the parameters from [the proposition](simultaneous.md). In particular
```math
 s=np^{1/3},\quad B=n\sqrt p,\quad m=s^3=nB^2,\quad
 \mu=s^2p^K,\quad W=1+\log(L/\mu),\qquad
 L^{1-2(K+2/3)}\le\mu\le L .
```
There are k tripartite systems A and $`R_1,\ldots,R_K`$ with classes X,Y,Z, padded to n points each. Each system has at least cm triples for a fixed c > 0. The link of a row y in Y is a bipartite graph on X,Z. Throughout, rows are those with nonempty links. We use the following conditions.

- In A all three classes have at most 3sL points on edges. Every row has degree d between cs²/L and 12s².
- In each R every row has degree between cB² and $`4B^2 n^b`$. Every row link has maximum degree at most $`B n^{2b}`$. In at least one R, all row links have maximum degree at most $`B n^{-a}`$.
- In at least one R every xz pair occurs in at most $`n^{1-a}`$ rows. This can be a different R.

**Lemma.** These systems have a common piece with at least a constant times sL/W edges, for all sufficiently large n.

## Sampling a witness for a row

Align X and Z in each R with X and Z in A by independent uniform bijections. Leave these maps random for now. Fix a row y of A of degree d. Put
```math
 \rho=d/s^2,\qquad r=\left\lceil\eta\rho L/W\right\rceil ,
```
where η is a sufficiently small constant in (0,1), independent of n. In each R independently choose a uniform row. There are at least $`(c/4)n^{1-b}`$ available rows in every R by the bounds on total edges and row degrees.

For each of these rows and the fixed y, choose independently a uniform ordered matching of r edges in its link. Equivalently take r independent uniform edges in the link and condition on distinct X endpoints and distinct Z endpoints. The probability of this conditioning event is $`1-o(1)`$, uniformly. Indeed the probability two edges touch is at most twice the maximum degree divided by the number of edges. This is $`O(L^2/s)`$ in A and $`O(n^{2b}/B)`$ in the other systems, while r = O(L).

A sample succeeds if its ordered matchings agree pointwise under the random maps. For any fixed sample, the probability of success over the maps is
```math
 P=(n)_r^{-2K},
```
where the subscript denotes a falling factorial. For fixed maps let T be the success probability over the samples divided by P. Let $`T_i(u)`$ be the same normalized probability with the additional requirement that the chosen row of $`R_i`$ is u. Thus $`\mathbb E T=1`$ and $`\sum_u T_i(u)=T`$. We prove, uniformly in the chosen y,
```math
 \mathbb E T^2\le 1+o(1),\qquad
 \mathbb E\sum_u T_i(u)^2\ll n^{-1+b+a/10}\quad(1\le i\le K).
```

## Comparing two samples

Take two independent samples for the same y. For each coordinate X or Z record coincidences from the second ordered matching to the first. The record is a partial injection of positions for each coordinate, since both samples are matchings. For joint success these two partial injections must be identical across all systems. Call the pair of partial injections the pattern. If they specify a total of h coincidences, the ratio of the probability of joint success given these matchings to P² is at most
```math
 (1+o(1))n^{Kh}.
```
In fact a coordinate with j coincidences contributes $`((n)_r^2/(n)_{2r-j})^K`$. All falling factorial replacements have relative error $`1+O_k(r^2/n)`$. The pattern with no coincidences therefore contributes at most $`1+o(1)`$.

Divide the touched positions of the second matching into three kinds.

- At u positions both endpoints come from the same first edge.
- At v positions only one endpoint is prescribed.
- At w positions both endpoints are prescribed but from different first edges.

Thus h = 2u+v+2w. First condition on all row choices. To bound the probability of a given pattern from above, ignore any required inequalities and initially sample edges independently with replacement. Passing back to ordered matchings costs a factor $`1+o(1)`$ for the whole estimate by the conditioning calculation. We may keep the requirement that the first sample has distinct endpoints when useful.

Given the first edges in A, the probability of each two-endpoint prescription is at most 1/d. For a one-endpoint prescription it is at most $`3sL/d`$. Thus the contribution in A is at most
```math
 s^{-h}\rho^{-(u+v+w)}(3L)^v .
```

In each R a two-endpoint prescription has probability at most $`1/(cB^2)`$ and is impossible unless the prescribed edge belongs to the second row link. A one-endpoint prescription has probability at most $`n^{2b}/(cB)`$, improved to $`n^{-a}/(cB)`$ in the system with the smaller maximum link degree.

In that last system we also gain from the w crossed prescriptions. Each uses two distinct indices of the first matching, and each first index occurs in at most two prescriptions, once per coordinate. By greedily selecting disjoint pairs of indices, at least w/3 of the prescriptions can be kept. For one kept pair, the two requested endpoints come from independent first edges in our sampling with replacement. Each marginal point probability is at most $`n^{-a}/(cB)`$. The chance that the requested pair is an edge in the second link is therefore at most
```math
 4B^2 n^b\left(n^{-a}/(cB)\right)^2=4c^{-2}n^{-2a+b}.
```
The kept tests are independent since their first indices are disjoint. This gain holds even if the two rows coincide.

Multiply over all systems and include the alignment ratio. We use
```math
 n^K/(sB^K)=\mu^{-1/2},\qquad
 -a+2b(K-1)\le -a/2,\qquad (-2a+b)/3\le -a/2 .
```
For a constant C depending only on k and c, the contribution of a specified pattern, conditional on any row choices, is bounded by
```math
 (1+o(1))
 \left(\frac{C}{\rho\mu}\right)^u
 \left(\frac{CL n^{-a/2}}{\rho\sqrt\mu}\right)^v
 \left(\frac{C n^{-a/2}}{\rho\mu}\right)^w .
```

## Summing the patterns

There are at most
```math
 \binom ru r^u (2r^2)^v (r^3)^w
```
patterns of the specified type. For u choose the positions in the second list and one first index per position. For each of the other prescriptions specify its position and the coordinate and index, or both indices. This overcount is harmless.

The factors for v and w, including their counts, are each at most $`n^{-a/3}`$ per position for large n since r, $`1/\rho`$ and $`1/\mu`$ are bounded above by fixed powers of L. For u the sum is bounded by
```math
 \left(1+\frac{Cr}{\rho\mu}\right)^r\le n^{a/10}.
```
For r = 1 the left side grows at most as a fixed power of L. For r ≥ 2 we have $`r\le 2\eta\rho L/W`$, so
```math
 \log(1+Cr/(\rho\mu))\le \log(1+2C e^{W-1}/W)\ll W .
```
Since ρ ≤ 12, choosing η sufficiently small proves the displayed bound. The constants in the pattern count were independent of η.

Consequently all patterns with v+w positive contribute o(1) in total, uniformly over the row choices. All patterns together contribute $`O(n^{a/10})`$ even with rows fixed. The event that the two samples choose the same row in system i has probability $`O(n^{-1+b})`$. Imposing it gives the desired bound for $`\mathbb E\sum_u T_i(u)^2`$.

For the unrestricted second moment it remains to handle u positive with v = w = 0. Use the system with xz codegree at most $`n^{1-a}`$. Fix its first row and first edges. For one of the u copied edges the second row has to contain that xz pair. A uniform second row does so with probability at most
```math
 n^{1-a}/((c/4)n^{1-b})=O(n^{-a+b}).
```
This factor multiplies the preceding bound, since the probability of the prescribed second edges given the row was bounded uniformly and is zero if this containment fails. Even after multiplication by $`n^{a/10}`$ the contribution tends to zero. Together with the empty pattern this proves both moment assertions.

## Making the row choices consistent

For fixed maps call y good if T ≥ 1/2 and for each i
```math
 \sum_u T_i(u)^2\le n^{-1+a/2}.
```
The moment estimates, Chebyshev's inequality and Markov's inequality show that each y is good with probability $`1-o(1)`$. By linearity fix maps for which good rows carry at least half the total degree of A.

Independently for each good y take a sample conditional on success with these maps. In any $`R_i`$ its row distribution is $`T_i(u)/T`$, with sum of squares at most $`4n^{-1+a/2}`$. By Cauchy–Schwarz two good rows choose the same row in a particular R with probability at most this bound, even when their degrees and chosen matching sizes differ. Discard every row involved in any collision. A given row is discarded with probability at most
```math
 3sL\cdot K\cdot 4 n^{-1+a/2}=o(1).
```
There is a choice retaining a constant fraction of the degree sum. The common X and Z maps and the surviving Y correspondences are now consistent. Each surviving row contributes r edges, disjoint as edges across rows. The total is at least
```math
 \sum_{\text{surviving }y}\frac{\eta L d_y}{s^2 W}\gg\frac{sL}{W}.
```
This proves the lemma.
