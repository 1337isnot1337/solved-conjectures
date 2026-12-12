# Counting common selected neighbors with weights

[Problem and earlier proof](TWO-THRESHOLDS.md) · [Review and sources](TWO-THRESHOLDS-AUDIT.md) · [Exact checks](check_two_thresholds.py) · [Issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925)

**Stronger partial theorem, 12 December 2026.** Every nonempty finite simple graph $`G`$ containing neither $`K_4`$ nor the Moser spindle $`H_7`$ satisfies

```math
\overline d(G)\ll \alpha(G)^{11/8}.
```

Consequently, if every seven vertices of an $`n`$-vertex graph contain a triangle, the graph has a clique of order $`\gg n^{8/19}`$. The constants are absolute. The existence of examples beating the square-root exponent by a fixed power remains open.

This strengthens the earlier $`13/31`$ lower exponent. We use Sections 1–3 of the [two-threshold proof](TWO-THRESHOLDS.md), including the extending-vertex partition of [Bucić and Sudakov](https://doi.org/10.1007/s00493-023-00023-w) and the row sampling idea of [Demin](https://doi.org/10.5281/zenodo.25079451). The new quantity in the proof measures, for each selected neighbor, its total contribution to a square sum. Bounding this quantity controls both the number of pairs of tips and the number of edges within the sets from which we will select centers. We can then choose different expansion factors for different frequencies without losing a logarithm.

## 1. Notation and the one-sided form of the grid estimate

Let $`A=\alpha(G)`$, $`n=|V(G)|`$ and, **in this proof**, $`q=A^{1/8}`$. It suffices to consider large $`q`$ as every vertex has degree at most $`A(A+1)`$. As before, $`X_u\subseteq N(u)`$ is a selection, expanding by $`r\ge4`$ if every independent subset of $`X_u`$ has at least $`r`$ times its size in neighbors within $`X_u`$. Put

```math
t(uv)=|X_u\cap X_v|,\qquad
T=\frac1n\sum_{uv\in E(G)} t(uv)^2,\qquad
M=\frac1n\sum_u e(G[X_u]).
```

All unqualified edge sums count edges once. We use (1) of the earlier proof,

```math
r M\ll A^2+A\sqrt{T}. \qquad (8)
```

We will also need the following precise scope of its equation (3). Suppose $`G[X_u]`$ has maximum degree at most $`D\ge r`$ for every $`u`$. For a fixed center $`v`$ put $`a_{uv}=|X_u\cap N(v)|`$ when $`u\in N(v)`$. Then

```math
\sum_{\substack{u\in N(v)\\a_{uv}>20A/r}}a_{uv}^2
\ll A^2 D/r . \qquad (9)
```

In fact in [Section 3](TWO-THRESHOLDS.md#3-a-bound-at-a-single-center) one may take $`W_u=X_u\cap N(v)`$ throughout, instead of $`X_u\cap X_v`$. We spell out why the substitution is valid. The columns of each row still form an independent set of common neighbors of $`u,v`$, of size at most $`A`$. They still belong to $`X_u`$ for Hall's theorem. They still give supporting edges $`uw`$ inside $`N(v)`$ for the assigned vertices. The degree bound within a row uses only $`X_u`$, and the column estimate uses only triangle-freeness in $`N(w)`$. These are all the requirements on the array. No choice at $`v`$ enters (9).

For $`z\in X_u`$ define

```math
L(u,z)=\sum_{\substack{w\in N(u)\\ z\in X_w}} t(uw).
```

Summing over all such memberships gives exactly $`2nT`$. Write $`L`$ for an upper bound on every $`L(u,z)`$.

## 2. Two estimates using the weights

Use the sets $`I_v`$ of isolated extenders from [Section 1](TWO-THRESHOLDS.md#1-selections-and-extending-vertices). For any collection of rows $`S_v\subseteq N(v)`$ put

```math
s=\frac1n\sum_v |S_v|,\qquad b_{vu}=|I_v\cap X_u|,\qquad
P_j=\frac1n\sum_v\sum_{u\in S_v} b_{vu}^j .
```

### Pairs of tips

Let $`Z_2`$ be the normalized count of edges over pairs of tips from [Section 2](TWO-THRESHOLDS.md#2-counting-tips-at-a-center). For fixed $`v`$ it counts, before normalization, the sum over edges $`uw`$ of $`G[S_v]`$ of

```math
\binom{|X_u\cap X_w\cap I_v|}{2}.
```

For each $`u\in S_v`$ charge one tip $`z\in X_u\cap I_v`$ and sum over possible other endpoints $`w`$ with $`z\in X_w`$. The number of possibilities for the second tip for this edge is at most $`t(uw)`$. Thus $`Z_2\le L P_1`$. Counting each edge from both ends gives a valid upper bound.

The Turán estimate in that same section and $`b^2=2\binom b2+b`$ yield

```math
P_2\ll A^3+\sqrt{A^3 Z_2}.
```

Here the first powers cost at most $`A s\le A^2(A+1)`$. With $`P_1\le\sqrt{sP_2}`$ and absorption of the resulting fourth root we get

```math
P_2\ll A^3+A^2 L^{2/3}s^{1/3}. \qquad (10)
```

If $`t(uv)\le20A/r`$ on every chosen row, the assignment argument preceding (2) in the earlier proof gives

```math
\frac{r^2}{n}\sum_v\sum_{u\in S_v} t(uv)^2
\ll A^3+P_2. \qquad (11)
```

Indeed, assign to the $`t(uv)`$ columns in each row. The $`O(A^2)`$ assignments outside $`I_v`$ at each center contribute $`O(A^3)`$ to the sum of squared row lengths, since every row length is $`O(A)`$.

### Edges among rows

Suppose now that the rows come from an undirected subgraph $`F`$ of $`G`$, so $`S_u=N_F(u)`$. Suppose also that $`t(uv)\ge2`$ and $`t(uv)>\tau/2`$ on its edges. We claim

```math
\frac{\tau^2}{n}\sum_v e(G[S_v])\ll L(P_1+A D). \qquad (12)
```

For each edge $`uw`$ in $`G[S_v]`$ consider both orders of $`u,w`$. **Change the center to $`u`$** and view $`vw`$ as a supporting edge in $`N(u)`$. For every $`z\in (X_v\cap X_w)\setminus\{u\}`$ give this occurrence weight $`t(vw)`$. Its total weight over $`z`$ is at least $`t(vw)(t(vw)-1)\ge \tau^2/8`$, since $`vw\in E(F)`$. These vertices $`z`$ are extenders at $`u`$.

When $`z\in I_u`$, we have $`v\in S_u`$ by symmetry of $`F`$. For fixed $`u,v,z`$ all weights over $`w`$ sum to at most $`L(v,z)`$. This contributes at most $`n L P_1`$.

For $`z\notin I_u`$ the supporting edges are either at most four in number or form a star. Fixing a center $`u`$ and such a label $`z`$, the total weight over both orders of the supports is $`O(L)`$. For a star, sum at its center, which selects $`z`$ whenever the star contributes. For at most four edges use the same bound for each edge.

Finally, for fixed $`u`$ there are at most $`(2D+1)A`$ distinct contributing labels outside $`I_u`$. Choose a single contributing support $`vw`$ for each label $`z`$. Adjacent labels must have intersecting supports. Thus every neighbor of $`z`$ among these labels belongs to $`X_v`$ or $`X_w`$, both of which contain $`z`$. This gives maximum degree at most $`2D`$ and proves the assertion by greedy coloring. This finishes (12).

## 3. One improvement step

Suppose $`1\le H\ll q^{14}`$ and $`B\ge1`$. Let the selection satisfy

```math
r=q^3/B\ge4,\qquad D=q^3 B H,\qquad
L=q^7 B H,\qquad T\le q^{18} H .
```

We will prove

```math
T\ll q^{18}B^3 H^{6/7},\qquad M\ll q^{14} B^{5/2} H^{3/7}. \qquad (13)
```

### The largest values of the common selection size

Call an edge large when $`t(e)>20A/r`$. Write $`R`$ for its class's contribution to $`T`$. Since $`t(uv)\le a_{uv}`$, (9) gives

```math
R\ll A^2 D/r = q^{16} B^2 H\ll q^{18} B^2 H^{6/7},
```

using $`H^{1/7}\ll q^2`$. Edges with $`t(e)\le1`$ cost $`O(A^2)`$ in $`T`$ by the degree bound.

Put $`\tau_0=q^4 H^{1/4}`$. Take both orders of the edges with $`\tau_0\le t(e)\le20A/r`$ as rows. Then $`s\le2T/\tau_0^2\le2q^{10}H^{1/2}`$. Substituting in (10) and (11) bounds their contribution to $`T`$ by

```math
O\left(r^{-2}(A^3+A^2 L^{2/3}s^{1/3})\right)
= O(q^{18} B^{8/3} H^{5/6}).
```

### Selecting the centers at each remaining scale

For $`\lambda=1,2,4,\ldots`$ put $`\tau=\tau_0/\lambda`$. Group all remaining edges with $`\tau/2\lt t(e)\le\tau`$ into a subgraph $`F_\lambda`$ and use $`S_u=N_{F_\lambda}(u)`$. Only nonempty groups are needed. In each,

```math
s\le 8T/\tau^2\ll q^{10} H^{1/2}\lambda^2.
```

It follows from (10) that

```math
P_2\ll q^{24}B^{2/3}H^{5/6}\lambda^{2/3},\qquad
P_1\le\sqrt{sP_2}\ll q^{17} B^{1/3}H^{2/3}\lambda^{4/3}.
```

In (12) we can also use $`D'=\min(D,A)`$ as the degree bound in the proof of that inequality, since every neighborhood has maximum degree at most $`A`$. Thus $`A D'\le q^{16}`$ and

```math
\frac{\tau^2}{n}\sum_u e(G[S_u])
\ll q^{24}B^{4/3} H^{5/3}\lambda^{4/3}. \qquad (14)
```

Inside each $`S_u`$ delete all vertices whose degree there exceeds $`D_\lambda=q^6 H\lambda^{3/2}`$. Then impose expansion $`r_\lambda=q^2\lambda^{7/4}`$ by the deletion rule of [Section 1 of the earlier proof](TWO-THRESHOLDS.md#1-selections-and-extending-vertices). Write $`Y^\lambda_u`$ for what remains. We have $`D_\lambda\ge r_\lambda`$ since nonempty groups have $`\lambda\le q^4 H^{1/4}`$. This selection need not be symmetric.

Deleting a membership $`v\in S_u`$ costs at most $`\tau^2`$ in the ordered square sum. By (14) the normalized cost of the degree deletion is at most

```math
\frac{2\tau^2}{n D_\lambda}\sum_u e(G[S_u])
\ll q^{18}B^{4/3}H^{2/3}\lambda^{-1/6}.
```

The normalized cost of imposing expansion is at most

```math
\tau^2 (r_\lambda+1) A\ll q^{18} H^{1/2}\lambda^{-1/4}.
```

Both costs sum geometrically.

### One mixed count across all scales

Use $`Y_u=\bigcup_\lambda Y^\lambda_u`$ and in (2) take $`k=2`$ and all rows with $`v\in Y_u`$. The union need not have any expansion property. Its role is to ensure that every retained center appears at both endpoints of the edge in the tip count. If $`V`$ is the normalized square sum of the retained ordered pairs then

```math
r^2 V \ll A^3+\sqrt{A^3 J},\qquad
J=\frac1n\sum_{uw\in E(G)} t(uw)^2 |Y_u\cap Y_w|.
```

Large edges contribute at most $`A R\ll q^{24} B^2 H`$ to $`J`$. For each other edge order its endpoints arbitrarily and write

```math
|Y_u\cap Y_w|\le\sum_\lambda a^\lambda_{uw},
\qquad a^\lambda_{uw}=|Y^\lambda_u\cap N(w)|.
```

This bound allows a center to have been retained at two different scales. Apply (9) to each $`Y^\lambda`$ and sum over the centers $`w`$. We obtain

```math
R_\lambda =
\frac1n\sum_{\substack{uw\ {\rm ordered\ as\ above}\\a^\lambda_{uw}>20A/r_\lambda}}
 (a^\lambda_{uw})^2
\ll \frac{A^2 D_\lambda}{r_\lambda}
= q^{20} H\lambda^{-1/4}.
```

For the other values of $`a^\lambda_{uw}`$ use $`20A/r_\lambda`$. For the terms in $`R_\lambda`$ use $`t(uw)\le 20A/r`$ on one factor and Cauchy–Schwarz on the rest. It follows that

```math
\begin{aligned}
J &\ll A R+\sum_\lambda
 \left(\frac{A}{r_\lambda}T+\frac{A}{r}\sqrt{T R_\lambda}\right)
\\ &\ll q^{24}B^2 H+q^{24} H\sum_\lambda
 \left(\lambda^{-7/4}+B\lambda^{-1/8}\right)
\ll q^{24} B^2 H .
\end{aligned}
```

Consequently $`V\ll q^{18} B^3 H^{1/2}`$. Combining this with the earlier costs proves the first estimate in (13). Equation (8) now proves the second.

## 4. Iterating the estimate

Start from all neighborhoods. In each step compute $`T_{\rm old},M_{\rm old}`$ from the selection before any deletions and set

```math
H=\max\{1,T_{\rm old}/q^{18},M_{\rm old}/q^{14}\}.
```

Since $`|N(u)|\le A(A+1)`$, $`t(uv)\le A`$ and the maximum degree within any neighborhood is at most $`A`$, we always have $`T_{\rm old}\ll A^4`$ and $`M_{\rm old}\ll A^3`$. In particular $`H\ll q^{14}`$.

Choose $`k=\lceil\log_{7/6}\log q\rceil`$ and take $`B=2^{k-1},2^{k-2},\ldots,1`$ in that order. These values are at most a fixed power of $`\log q`$, so $`q^3/B\ge4`$ for sufficiently large $`q`$.

Delete memberships $`z\in X_u`$ with degree in the current $`G[X_u]`$ exceeding $`q^3 B H`$ or with current $`L(u,z)>q^7 B H`$. The sums of the two quantities being tested are $`2n M_{\rm old}`$ and $`2nT_{\rm old}`$ respectively. Hence the number deleted is at most

```math
\frac{2nM_{\rm old}}{q^3 B H}+\frac{2nT_{\rm old}}{q^7 B H}
\le 4n q^{11}/B .
```

Impose expansion $`q^3/B`$ in the remaining sets at cost $`O(n q^{11}/B)`$. All deletions can only decrease the degrees, the weights of surviving memberships and $`T`$. Thus (13) applies and $`H_{\rm new}\le C B^3 H^{6/7}`$ for an absolute $`C\ge1`$. It follows that

```math
\log H_{\rm final}\le(6/7)^k\log H_{\rm initial}
+\sum_{j=0}^{k-1}(6/7)^j(\log C+3j\log2)\ll1.
```

The total number of deleted memberships is $`O(nq^{11})`$. At the last step expansion by $`q^3`$ gives at most $`2n M_{\rm final}/q^3\ll n q^{11}`$ remaining memberships. This proves $`\overline d(G)\ll q^{11}`$. [The complement argument](TWO-THRESHOLDS.md#6-the-seven-vertex-condition) now gives $`n\ll\alpha(G)^{19/8}`$ when the complement has no four-clique, and a square-root lower bound in the other case.
