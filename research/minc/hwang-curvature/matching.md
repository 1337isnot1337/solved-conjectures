# Strict log-convexity for all substochastic matching limits

Let $B=(b_{ij})$ be any finite nonnegative rectangular matrix with row and column sums at most one. View its positive entries as edge weights on a bipartite graph. Write $s_v$ for the incident weight at vertex $v$ and $S$ for the total edge weight. Define

```math
 F_B(t)=e^{t S}\sum_{M\text{ matching}}
       \prod_{e\in M} t b_e\prod_{v\notin V(M)}(1-t s_v).
```

**Theorem.** For $0\le t\le1/2$,

```math
 (\log F_B)''(t)\ \ge\ \frac{t}{50}\sum_e b_e^3 .
 \tag{1}
```

At zero the second derivative is $\sum_e b_e^2$, and the first is zero. Thus every nonzero core gives a strictly log-convex function with positive derivative away from zero. This includes all [substochastic padding limits](../inequalities/hwang_substochastic_padding.md), with zero rows or columns added for rectangular cores. For each fixed nonzero core, the strict curvature holds for every sufficiently large finite padding by the uniform convergence with two derivatives there and positivity of the limit.

For a doubly stochastic matrix of order $n$ and $z=t/(1-t)^2$, the matching law with activities $z b_e$ and matching size $K$ therefore satisfies

```math
 (1+t)^2\mathop{\mathrm{Var}}K\ge
 2nt^2+(1-2t-t^2)\mathbb E K .
 \tag{2}
```

Indeed $F_B(t)=e^{nt}(1-t)^{2n}\sum_M \prod_{e\in M} z b_e$. Differentiating twice gives (2) from nonnegative log curvature. At $z=2$ this says $`9\mathop{\mathrm{Var}}K\ge 2n-\mathbb E K`$. We directly bound the curvature, leaving the separate comparison in the [susceptibility note](../nov20-independent/inequalities/susceptibility_bridge.md) aside.

## A variance test using edge deletion

Ignore isolated vertices and take $0\lt t\le1/2$. Put $T_e=t b_e$, $r_i=t s_i$, $d_i=1-r_i$ for each vertex in either part and $w_{ij}=T_{ij}/(d_i d_j)$ on edges. Sample a matching with probability proportional to $\prod_{e\in M} w_e$. Denote its edge indicators by $I_e$ and its unmatched vertex indicators by $X_i$. Use

```math
 x_i=\mathbb E X_i,\quad b^*_{ij}=\mathbb E X_i X_j,\quad
 p_{ij}=\mathbb E I_{ij}=w_{ij}b^*_{ij},\quad
 \rho_{ij}=1-\frac{x_i x_j}{b^*_{ij}} .
```

The edge identity follows by deleting the edge. We have $\sum_{e\ni i}p_e=1-x_i$ and

```math
 p_{ij}\le\rho_{ij}\lt1. \tag{3}
```

Indeed the alternating path expansion of $`b^*_{ij}-x_i x_j`$ between opposite parts has nonnegative terms, with the single-edge term $`w_{ij}(b^*_{ij})^2`$. See the [weighted switching proof](../inequalities/hwang_matching_monotonicity.md#monomer-probabilities), which uses no regularity in this identity. Explicitly, superpose two matchings with the indicated holes in the same copy or separate copies. Switching the component of one hole pairs the two sums unless it reaches the other hole. Such paths have odd length, so they contribute in the same-copy sum. The one-edge contribution leaves two arbitrary matchings after both endpoints are deleted.

Set

```math
 U=\sum_e I_e-\sum_i (r_i/d_i) X_i,\qquad
 H=\sum_{ij\in E}(I_{ij}-w_{ij}X_i X_j).
```

All sums over edges count each edge once. Vertex sums take both parts. Log differentiation of the original weights, prior to extracting the monomer factors $d_i$, gives

```math
 t^2(\log F_B)''=\mathop{\mathrm{Var}}U-\sum_e p_e-\sum_i(r_i/d_i)^2 x_i .
 \tag{4}
```

Since $X_i=1-\sum_{e\ni i}I_e$, the coefficient of $I_{ij}$ in $U$ is $\gamma_{ij}=1+r_i/d_i+r_j/d_j$. Deleting a selected edge changes $U$ by exactly this much. Therefore $\mathbb E H=0$ and $\mathbb E[UH]=\sum_e \gamma_e p_e$.

We need the following exact second moment.

```math
 \mathbb E H^2=\sum_e p_e+\sum_i\frac{(1-x_i)^2}{x_i}
 +\sum_{ij\in E}p_{ij}\left[w_{ij}-\rho_{ij}
       \left(\frac1{x_i}+\frac1{x_j}\right)\right].
 \tag{5}
```

Two disjoint edges contribute zero to the cross moment by deleting either. At a vertex $i$, put $\alpha_j=\mathbb E[X_j\mid X_i=1]$ and $\alpha_{jk}=\mathbb E[X_j X_k\mid X_i=1]$ for distinct neighbors. Condition on the choice of edge at $i$, allowing no edge, to get

```math
 x_j=x_i\left(\alpha_j+\sum_{k\ne j}w_{ik}\alpha_{jk}\right),\qquad
 x_i\sum_j w_{ij}\alpha_j=1-x_i .
```

Multiply the first equation by $w_{ij}$ and sum over $j$. The cross terms for ordered distinct incident edges give exactly

```math
 x_i\sum_{j\ne k}w_{ij}w_{ik}\alpha_{jk}
 =\sum_j w_{ij}x_j-(1-x_i)
 =\frac{(1-x_i)^2}{x_i}-\sum_j\frac{p_{ij}\rho_{ij}}{x_i}.
```

Adding the same-edge terms $(1+w_e)p_e$ proves (5). In particular no sign estimate on same-part covariances has been lost.

## A two-vertex certificate

Write $v_i=1-x_i/d_i$. From (4), (5) and $`\mathop{\mathrm{Var}}(U-H)\ge0`$ we obtain

```math
 t^2(\log F_B)''\ge
 \sum_{ij\in E}p_{ij}
 \left[\rho_{ij}\left(\frac1{x_i}+\frac1{x_j}\right)-w_{ij}\right]
 -\sum_i v_i^2/x_i .
 \tag{6}
```

The vertex square here is $(1-x_i-r_i x_i/d_i)^2/x_i$. To apportion it we use both exact identities

```math
 1-x_i=\sum_j p_{ij},\qquad
 v_i=\sum_j p_{ij}\left[1-(1-\rho_{ij})d_j/x_j\right] .
 \tag{7}
```

For the second identity, the subtracted sum equals $\sum_j w_{ij}x_i d_j=r_i x_i/d_i$. Also $x_i\ge 1/(1+\sum_j w_{ij})\ge d_i/(2-d_i)$, by the unmatched-vertex recurrence and $d_j\ge1/2$. In particular $v_i\le1/3$ and $x_i\ge1/3$.

For each vertex add zero to (6) in the form

```math
 \frac{3v_i}{x_i}\sum_j p_{ij}
 \left[\frac{v_i}{1-x_i}-1+(1-\rho_{ij})d_j/x_j\right].
```

Use (7) to distribute the negative square with weights $p_{ij}/(1-x_i)$. On one edge abbreviate
$(v_i,v_j)=(v,w)$, $(d_i,d_j)=(d,e)$, $(x_i,x_j)=(x,y)=(d(1-v),e(1-w))$ and $\rho=\rho_{ij}$. Since $w_{ij}xy=p_{ij}(1-\rho)\le\rho(1-\rho)$, the resulting edge contribution is at least $p_{ij}R/(xy)$, with

```math
 R=\rho(\rho+x+y-1)
 +2\left(\frac{y v^2}{1-x}+\frac{x w^2}{1-y}\right)
 +3(d+e)vw-3\rho(ev+dw).
 \tag{8}
```

**Reduction to $d=e=1/2$.** Holding $v,w,\rho$ fixed, decreasing $d,e$ to $1/2$ keeps $1/3\le x,y\lt1$. The partial in $d$ is

```math
 \rho(1-v-3w)+3vw+
 \frac{2y(1-v)v^2}{(1-x)^2}+
 \frac{2(1-v)w^2}{1-y}.
```

If $vw\le0$, then $1-v-3w\ge0$. The product of the two square coefficients is $4y(1-v)^2/((1-y)(1-x)^2)\ge4$ since $1-v\ge1-x$ and either $y\ge1/2$ or $v\le0$ with $x\ge1/2$. Thus the squares absorb $3vw$. In the same-sign case only $1-v-3w\lt0$ needs consideration. Then both are positive, $\rho(1-v-3w)\ge-v$, $3vw\ge v(1-v)$ and the first square coefficient is at least one using $y\ge1/3$, $1-v\ge2/3$ and $1-x\le2/3$. This proves nonnegativity. Interchanging endpoints treats $e$.

**At the corner.** Formula (8) becomes

```math
 R=(\rho-v-w)^2+\frac{1-v-2w}{1+v}v^2+
    \frac{1-w-2v}{1+w}w^2+vw .
```

The last three terms are at least $(v^2+w^2)/16$. For two nonpositive inputs each square coefficient is at least one. For $0\le w\le v$ the coefficients are nonnegative. If $w\le v/2$ the first is at least $1/4$, and otherwise $vw\ge v^2/2$. For opposite signs take $v=a\ge0$, $w=-b\le0$. The coefficients are at least $1/2,1/3$ respectively. When $b\le a/2$ we have $a^2/2+b^2/3-ab\ge a^2/12\ge (a^2+b^2)/16$. When $b\ge a/2$ the coefficients improve to $3/4,1/2$. Use $ab\le 5a^2/8+2b^2/5$.

Consequently $R\ge \rho^2/33$ by weighted Cauchy–Schwarz. Use $p_{ij}\ge w_{ij}xy$, $\rho\ge p_{ij}$, and $x/d\ge1/(2-d)$ at each endpoint to conclude

```math
 \frac{p_{ij}R}{xy}\ge
 \frac{T_{ij}^3}{33 d(2-d)^2 e(2-e)^2}\ge \frac{T_{ij}^3}{50}.
```

Here $d(2-d)^2\le32/27$ on the required interval. Summing gives (1).

At zero, the coefficient of $t$ in the matching sum is $-S$. At second order the empty matching gives $2S^2-\sum_i s_i^2/2$, single edges give $-2S^2+\sum_i s_i^2$, and pairs give $(S^2-\sum_i s_i^2+\sum_e b_e^2)/2$. Multiplication by $e^{tS}$ gives the claimed derivatives.
