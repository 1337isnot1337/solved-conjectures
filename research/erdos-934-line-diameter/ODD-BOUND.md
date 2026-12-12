# The sharp line-diameter-three coefficient without triangles or pentagons

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Quotient theorem](ODD-QUOTIENT.md) · [Classification](ODD-CORES.md) · [Exact lifts](EXACT.md) · [Checks](check_odd_bound.py)

**Theorem.** Let $`G`$ be a finite simple graph of maximum degree at most $`d\ge1`$ with no triangles or 5-cycles and with line graph diameter at most three. Then

```math
 |E(G)|\le\frac{35}{32}d^3.
```

Equality holds for $`d=4\cdot3^k`$ for every integer $`k\ge0`$. In any equality case, after dropping isolates, $`G`$ is regular of degree $`d=4a`$, with a partition into 35 fibers of $`a^2`$ vertices indexed by the triples of a seven-element set. Each vertex has exactly $`a`$ neighbors in each fiber indexed by a disjoint triple and no other neighbors. Each two-edge path with distinct endpoints in the odd graph lifts **uniquely** for every prescribed pair of vertices above its endpoints.

[Kumar, Mohar and Pragada](https://arxiv.org/pdf/2607.02698v1#page=13) obtained the lower coefficient $`35/32`$ from the odd graph and the larger unrestricted coefficient $`253/225`$ from the truncated Witt graph. The theorem proves optimality of the first coefficient under the stated exclusions. In particular every example beating it must have a triangle or a 5-cycle. This includes arbitrary multiplicities of two-step paths and arbitrary degree variation. It leaves [Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4) open in general.

## A weighted inequality on the quotient

Assume there is an edge and drop isolates. The remaining graph is connected. In the bipartite case the bound $`|E(G)|\le d^3`$ follows from [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang, Theorem 10](https://arxiv.org/pdf/2103.11898v2#page=4), since there is no 7-cycle. Otherwise our [classification](ODD-CORES.md) gives a homomorphism onto $`H=C_7,B`$ or $`O_4`$, where $`B`$ is the 12-cycle with three opposite chords at even positions. By the [lifting property](ODD-QUOTIENT.md), for each two-edge path $`ijk`$ in $`H`$ with $`i\ne k`$, **all** pairs over $`i,k`$ are joined by a two-edge path through the fiber over $`j`$.

For fibers $`X_i`$ put

```math
 w_i=\frac{1}{d^3}\sum_{x\in X_i}\deg_G(x),\qquad
 e_{ij}=\frac{|E_G(X_i,X_j)|}{d^3},\qquad
 W=\sum_i w_i=\frac{2|E(G)|}{d^3}.
```

Thus $`w_i>0`$, $`w_i=\sum_{j\sim i}e_{ij}`$ and $`|X_i|\ge d^2w_i`$. Write

```math
 M_i=\sum_{j\sim i}w_j,\qquad z_i=\sum_{\mathop{\mathrm{dist}}_H(i,k)=2}w_k .
```

We claim

```math
 M_i\le1,\qquad z_i+\frac{w_i}{M_i}\le1 .
 \tag{1}
```

For an edge $`ij`$ and $`y\in X_j`$, let $`p_y`$ be the fraction of the neighbors of $`y`$ in $`X_i`$. Count two-step paths from $`X_i`$ through $`X_j`$ to fibers other than $`X_i`$. The lifting property and concavity of $`p(1-p)`$, with weights proportional to degree, give

```math
\begin{aligned}
 d^4 w_i(M_j-w_i)
 &\le |X_i|\sum_{k\sim j,\ k\ne i}|X_k|
 \\ &\le \sum_{y\in X_j}\deg_G(y)^2p_y(1-p_y)
 \\ &\le d^4 e_{ij}\left(1-\frac{e_{ij}}{w_j}\right).
\end{aligned}
\tag{2}
```

In particular $`M_j-w_i\le1`$ since $`e_{ij}\le w_i`$. Every vertex has a neighbor with a second neighbor, so all $`w_i\le1`$.

Fix $`j`$ and choose its lightest neighbor $`i`$. Write $`u=w_i`$ and $`s=e_{ij}/u\in[0,1]`$. Since $`w_j\le1`$, (2) gives $`M_j-u\le s-us^2`$. If $`u\gt1/2`$, the right side is at most $`1/(4u)\lt u`$ whereas the left is at least $`u`$. Hence $`u\le1/2`$ and the right side is maximized at $`s=1`$. This proves $`M_j\le1`$.

For fixed $`i`$, the other neighbors of $`j`$ as $`j`$ ranges over $`N_H(i)`$ partition the distance-two layer by girth. Summing (2) and applying Cauchy–Schwarz gives

```math
 w_i z_i\le w_i-\sum_{j\sim i}\frac{e_{ij}^2}{w_j}
 \le w_i-\frac{w_i^2}{M_i}.
```

This proves (1).

## The two smaller quotients

Let $`S_i`$ consist of $`i`$ and its distance-two layer, and put $`M=\max_i M_i`$ and $`t=1/M-1\ge0`$. By (1)

```math
 \sum_{k\in S_i} w_k\le 1-\left(\frac1{M_i}-1\right)w_i\le 1-tw_i .
 \tag{3}
```

Label the cycle in either graph in order. Adding the three left sides of (3) at $`i-1,i,i+1`$ gives at least $`W+M_i`$. For $`C_7`$ these sets cover the cycle, with the two neighbors of $`i`$ covered twice. For $`B`$ use even shifts of

```math
 S_0=\{0,2,5,7,10\},\qquad S_1=\{1,3,6,8,11\}.
```

The sum is $`W+M_i`$ at even $`i`$ and $`W+M_i+w_{i+6}`$ at odd $`i`$.

Choose $`i`$ attaining $`M`$. If $`H=C_7`$ or $`i`$ is odd in $`B`$, then $`w_{i-1}+w_{i+1}=M`$. Hence $`W\le 3-M-tM=2`$.

For $`B`$ with an even maximizer take $`i=0`$. Suppose $`W\ge35/16`$. Every $`S_i`$ has size five, so summing (3) gives $`(4+1/M)W\le12`$ and hence $`M\ge35/52\gt2/3`$. The three rows at $`11,0,1`$ give

```math
 W\le 3-M-t(M+w_0-w_6)=2+t(w_6-w_0).
```

Thus $`w_6\gt w_0`$ and $`w_6/M\gt1/2`$, since $`(1-M)w_6/M\ge3/16`$.

Set $`x=M_6/M\in(0,1]`$. For the opposite triple $`5,6,7`$ retain the stronger middle bound in (3). Then

```math
\begin{aligned}
 W &\le3-M_6-t(M_6+w_6-w_0)
       -\left(\frac1{M_6}-\frac1M\right)w_6
 \\ &\le 3-x-\frac12(1/x-1)
 \le \frac72-\sqrt2\lt\frac{35}{16}.
\end{aligned}
```

This contradiction excludes equality and excess on both smaller quotients.

## The odd graph

Write $`A`$ for the adjacency matrix of $`O_4`$, so $`M=Aw`$ in vector notation and $`z=(A^2-4I)w`$ since there are no 4-cycles. Multiply the second inequality of (1) by $`M_i+2w_i`$. Using $`M_i\le1`$ to complete a square gives

```math
\begin{aligned}
 (M_i+2w_i)z_i+2(w_i-M_i/4)^2
 &\le M_i+w_i-\frac{2w_i^2}{M_i}
      +\frac{2(w_i-M_i/4)^2}{M_i}
 \\ &=\frac98 M_i .
\end{aligned}
```

Sum to get

```math
 w^\top P(A)w\le\frac92 W,\qquad
 P(X)=(X+2)(X^2-4)+2(1-X/4)^2 .
 \tag{4}
```

For completeness, the eigenvalues lie among $`4,-3,2,-1`$. For a set $`T`$ of size $`j\le3`$ let $`f_T`$ be the indicator of triples containing it. Their spans for successive sizes are nested by summing over one-element enlargements, and at size three span the entire space. Counting disjoint triples gives

```math
 A f_T=(4-j)\sum_{R\subseteq T}(-1)^{|R|} f_R .
```

Thus on successive quotients the eigenvalue is $`(4-j)(-1)^j`$. On constants $`P(4)=72`$, and the other values $`P(-3),P(2),P(-1)`$ are $`9/8,1/2,1/8`$ respectively. Consequently

```math
 \frac{72}{35}W^2+\frac18\sum_i (w_i-W/35)^2
 \le\frac92 W.
```

This proves $`W\le35/16`$ and gives an explicit stability bound on the fiber degree sums.

## Equality and sharpness

Equality forces all $`w_i=1/16`$. Since $`z_i=12/16`$ and $`M_i=1/4`$, the second inequality of (1) is tight everywhere. The Cauchy–Schwarz step forces all $`e_{ij}=1/64`$ on the edges. Every inequality in (2) is then an equality. Thus $`|X_i|=d^2/16`$ for every $`i`$, every vertex has degree $`d`$, and strict concavity forces $`p_y=1/4`$ at every incidence. In particular $`a=d/4`$ is integral. Equality in the path count means every prescribed pair has exactly one lift of its two-edge path.

The odd graph itself has 70 edges and degree four. For $`k\ge1`$ apply the [exact construction](EXACT.md) with $`q=3`$ and $`a=3^k`$ to this seed, whose degree is $`q+1`$. It gives degree $`4a`$, exactly $`70a^3`$ edges and line graph diameter at most three. The projection to $`O_4`$ excludes triangles and 5-cycles, since they would give closed odd walks of length at most five. Hence the upper bound is attained at unbounded degrees.

In fact the maximum edge count divided by $`d^3`$ tends to $`35/32`$ over **all** integer degree bounds. Apply the [limit argument](README.md) to the odd graph. The products still map to the seed, so the same cyclic exclusions apply.

## Verification and scope

This is a written proof by OpenAI Codex for Cinna Davis's collection. There has been no independent mathematical review or Lean verification. The [earlier source screen](SOURCES.md) was extended on 12 December 2026 with searches for the ratio $`35/32`$, odd girth seven, line diameter three and the odd graph. The known lower coefficient is credited above. I did not find a matching upper theorem in that bounded search.

Run `python3 research/erdos-934-line-diameter/check_odd_bound.py` from the repository root. The script checks the row sums, the spectral certificate and finite examples, including equality lifts and irregular fibers. The proof is independent of these finite checks.
