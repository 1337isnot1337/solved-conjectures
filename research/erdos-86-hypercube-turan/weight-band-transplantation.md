# Repeating weight bands and excluding finite facet palettes

There is an equivalent band formulation of the full Erdős #86 threshold. It uses any fixed odd number of consecutive edge layers near the center of a large cube. A band with enough edges can be repeated by changing its fixed coordinates and separating the copies by one empty edge layer. The band bound also gives a density cost for almost fully retained layers.

## The band formulation

An edge has rank $w$ if its lower endpoint has Hamming weight $w$. Write $r_w(G)$ for the fraction of rank-$`w`$ edges present in $G$. For a positive integer $q$, let $s_q(N)$ be the maximum, over square-free $G\subseteq Q_N$ and over intervals of $q$ ranks lying within $N^{2/3}$ of $(N-1)/2$, of the sum of $r_w(G)$ on the interval. Write $p_N$ and $`p_*`$ for the finite maximum density and its limit. Then

```math
p_*=\sup_{q\ge1}\frac{\limsup_{N\to\infty}s_q(N)}{q+1}.
```

In particular a sequence of central bands of any fixed width $q$, with limiting sum greater than $(q+1)/2$, disproves the full conjecture. Conversely if $`p_*>1/2`$ such a width and sequence exist. The earlier [three-vertex-layer gain](middle-three-layers.md) concerns $q=2$ edge ranks. Its gain would need to bring the sum above $3/2$ to meet this criterion. In fact $r_w+r_{w+1}\le3/2$ for every square-free graph, by averaging the number of retained edges in squares with bottom weight $w$.

### Copying an interval

In fact for any source interval $w,\ldots,w+q-1$ in $Q_N$, the following inequality holds for every integer $1\le d\le\min(w+1,N-w-q+1)$.

```math
\sum_{j=0}^{q-1}r_{w+j}(G)\le(q+1)p_d.
```

Put $h=N-d$. For each target interval $t,\ldots,t+q-1$ intersecting the edge ranks of $Q_d$, choose $h$ coordinates of $Q_N$ to fix and an assignment of weight $w-t$ on them. The target start ranges from $-(q-1)$ to $d-1$, so the condition on $d$ guarantees $0\le w-t\le h$. When the fixed set and its weight-constrained assignment are sampled uniformly, a uniform edge at valid target rank $t+j$ maps to a uniform edge at source rank $w+j$ by permutation invariance. There is therefore a coordinate restriction whose total retained count on the valid target ranks is at least the sum of their ambient rank sizes times the respective source densities. For a target interval crossing a boundary, use only the ranks in the cube.

Place these restricted bands in the same $Q_d$, relabeling their free coordinates separately. For each of the $q+1$ offsets, choose all target starts in that residue class modulo $q+1$, leaving one empty rank between consecutive intervals. Any full square would lie entirely in one of the copied bands, where it is forbidden. For a fixed target rank $\ell$ and each $`j\in\{0,\ldots,q-1\}`$, exactly one offset maps $\ell$ to the source rank $w+j$. The final offset leaves $\ell$ empty. The mean of the lower bounds on the $q+1$ constructed densities is exactly $(q+1)^{-1}\sum_jr_{w+j}(G)$. This proves the inequality.

For each fixed $q$, the available $d$ tends to infinity uniformly over central source bands. Since $`p_d\to p_*`$, this proves $`\limsup_N s_q(N)\le(q+1)p_*`$. The proof works for bands at any ranks whose distance from the two ends tends to infinity. It constructs cube graphs of unbounded dimension with a fixed excess from any strict excess in the band criterion.

For the reverse inequality, take an extremizer in $Q_N$ and divide its central ranks into intervals of length $q$, discarding at most two short end intervals. In each interval the binomial rank proportions are within a factor $1+o(1)$ of one another because $q$ is fixed and the ranks are central. The discarded ranks and the tails have vanishing mass. Thus $p_N\le s_q(N)/q+o(1)$, which gives $`\liminf_N s_q(N)\ge qp_*`$. Now let $q$ increase.

### Limits and odd widths

For fixed $q$, the limit $S_q=\lim_N s_q(N)$ exists. Fix a target dimension $d$ large enough to fit $q$ central ranks and choose their start $t$. From any sufficiently large source dimension $N$, take a maximizing central interval starting at $w$. Restrict to $d$ free coordinates with the fixed bits having weight $w-t$. Averaging the unweighted sum of the rank densities over these restrictions gives exactly $s_q(N)$. At least one restriction achieves this sum or more, so $s_q(d)\ge\limsup_N s_q(N)$. This holds for all sufficiently large $d$ and proves the limit.

Two separate source bands of widths $q$ and $r$ can be restricted to two fixed intervals of the same large target cube. Place the second interval one empty rank after the first, with all $q+r+1$ ranks central. Choose the two restrictions separately to maximize their sums, and retain only the two bands. Any square crossing the seam would use an edge from the empty rank. Taking the source and target dimensions to infinity gives

```math
S_{q+r+1}\ge S_q+S_r.
```

In particular $S_{2q+1}/(2q+2)\ge S_q/(q+1)$. The supremum in the band formulation can therefore be taken over odd widths. A proof of $S_q\le(q+1)/2$ at every fixed odd width would settle the full problem. A strict excess at any width produces one at a fixed odd width.

## Almost fully retained layers have an extremal cost

Fix $0\le\delta\le1/4$. For a square-free $G\subseteq Q_N$ and any set $P$ of ranks with density at least $1-\delta$, put

```math
\alpha=\sum_{w\in P}2^{-(N-1)}\binom{N-1}{w}.
```

Uniformly over $G,P$, as $N\to\infty$ the graph's density satisfies

```math
p(G)\le p_*-\bigl(2p_*-1-2\sqrt{2\delta-\delta^2}\bigr)\alpha+o(1).
```

Choose a uniform square with bottom rank $w$. The probability that both of its bottom edges are present is at least $r_w(G)^2-O(1/N)$ for central $w$. Indeed, choose the bottom vertex, then two distinct uniform upward directions among its $d=N-w$ upward directions. Averaging the normalized count of retained pairs gives at least $(d r_w(G)^2-r_w(G))/(d-1)$ by convexity. The same argument at the top vertex uses $d=w+2$ downward directions and gives probability at least $r_{w+1}(G)^2-O(1/N)$ for both top edges. The two events are disjoint, so

```math
r_w(G)^2+r_{w+1}(G)^2\le1+O(1/N).
```

Thus central ranks in $P$ cannot be consecutive for large $N$, since $2(1-\delta)^2\ge9/8$. Each central neighbor of a rank in $P$ has density at most $b_N=\sqrt{2\delta-\delta^2}+O(N^{-1/2})$. When $\delta=0$, the stronger $O(1/N)$ bound follows by observing that at any top vertex there is at most one retained downward edge if the entire rank below is retained. The bottom-vertex argument covers the other neighbor.

Fix a large integer $D$ and divide the central region into intervals of length $D$. For a central run of $u$ ranks with $1\le u\le D$, the copying bound gives sum at most $`(u+1)(p_*+\eta_N)`$, where $\eta_N\to0$ for fixed $D$. Put $`a=p_*+\eta_N`$.

Consider one interval and suppose it contains $s\ge1$ ranks of $P$. Between consecutive such ranks separated by $g\ge2$, count the first but leave the next for the following interval. When $g\ge3$, the two neighboring ranks contribute at most $2b_N$ and leave $g-3$ free ranks. Including the first rank, the contribution is at most $1+(g-2)a+2b_N$ by the copying bound. This upper bound also holds for $g=2$, when the shared neighboring rank is the only intermediate rank. Rewrite it as $ga-(2a-1-2b_N)$. At the left and right boundary of the interval the copying bound and the final rank of $P$ cost at most a bounded amount above $a$ times their lengths. Hence the total is at most $Da-(2a-1-2b_N)s+O(1)$, with an absolute constant. If $s=0$, this follows directly from the copying bound.

Weight each interval by its ambient mass. Within an interval all binomial weights have ratio $1+o(1)$ for fixed $D$, as in the band formulation. Outside the central full intervals the total mass is $o(1)$. This gives the desired inequality up to $O(1/D)+o(1)$ for fixed $D$. Letting $D$ increase gives the uniform statement. If $`p_*>1/2`$, choose a fixed $\delta>0$ small enough that the coefficient of $\alpha$ is positive. Every sequence attaining $`p_*`$ then has vanishing ambient mass of ranks of density at least $1-\delta$, uniformly over the choice of cube origin. The full-rank cost used below is the case $\delta=0$.

## No fixed number of accurate facet templates

This extends the [three-template obstruction](perfect-matchings-and-three-templates.md) at the same per-vertex accuracy scale. Split $Q_{m+k}$ into the $A$- and $B$-directions as in that note. Assume $m,k\to\infty$, $m(p_m-p_A)\to0$ and $`p_B\to p_*`$. Suppose the $A$-facets $F_z$ satisfy

```math
\mathbb E_z\,2^{-m}|E(F_z)\triangle E(T_{\lambda(z)})|=o(1)
```

for a fixed number $r$ of templates and arbitrary assignments $\lambda(z)$. Then $`p_*=1/2`$.

Assume $`p_*>1/2`$. The matching argument of the three-template proof works for any fixed number of templates. All but a vanishing fraction of $B$-edges are good, meaning that each endpoint has discrepancy and per-vertex deficit tending to zero, and the density $\rho_f$ of its retained slots tends to $`p_*`$. On a good edge the labels are distinct. For each pair of labels $a,b$ appearing on a good edge, a fixed maximum matching of $T_a\cap T_b$ leaves an unmatched set $U_{ab}$ of proportion $`2p_*-1+o(1)`$ in the $A$-vertices. This set lies in the retained slots of every corresponding good edge except for $o(2^m)$ vertices per edge. These estimates are uniform on good edges by choosing a common threshold tending slowly to zero.

Fix a large desired face dimension $L$. By finite hypergraph Ramsey, there is a number $R$ depending on $r,L$ with the following property. In any labeled coordinate $R$-face choose its free zero corner as root and color the $j$-subsets of free coordinates by the label reached by toggling those bits. Successive Ramsey restrictions for the cardinalities $1,\ldots,L$ give $L$ free directions for which the vertex color depends only on the Hamming weight measured from that root. Take the resulting $L$-face through the root, with the unused bits fixed. One may first select a uniform $R$-face of the $B$-cube with all edges good. Such faces exist for large $k$, since $R$ is fixed and the probability of any bad edge tends to zero.

Every edge of the selected $L$-face has $`\rho_f=p_*+o(1)`$. Therefore the mean density of the $B$-fibers restricted to this face tends to $`p_*`$, irrespective of the frequency of Ramsey-homogeneous faces. The edges of a rank have the same unordered pair of labels. At least one pair accounts for at least $1/\binom r2$ of all ambient edges of this face. For all but a vanishing fraction of $U_{ab}$, the corresponding $B$-fiber contains every edge of that pair in the face, by the union bound over the finitely many edges. The case $r=1$ is already excluded because good edges have distinct labels.

Each of these fibers contains full rank layers with mass at least $1/\binom r2$. Their density is bounded by the full-layer cost, while all remaining fibers have density at most $p_L$. First let the sequence grow for fixed $L$ and then let $L$ increase. This gives

```math
p_*\le p_*-\frac{(2p_*-1)^2}{\binom r2},
```

which is impossible. This rules out bounded palettes at the stated accuracy. Establishing a suitable palette bound, or verifying the band threshold at every width, remains open in the unrestricted problem.
