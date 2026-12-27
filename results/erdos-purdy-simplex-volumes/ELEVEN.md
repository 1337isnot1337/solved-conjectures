# A larger entropy penalty for equal-volume simplices

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** Fix $`V>0`$. Among sets of $`n`$ distinct points in $`\mathbb R^{24}`$ the maximum number of unordered eleven-simplices of eleven-volume $`V`$ is

```math
g_{24}^{(11)}(n)=(1+o(1))(n/12)^{12}\qquad(n\to\infty).
```

This is the $`k=11`$ case of the first conjectural display in [Erdős and Purdy, *Some extremal problems in geometry*, p. 248](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>. The [lowercase function](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2) uses no prescribed vertex. Dilation shows the maximum is independent of $`V`$. We extend the [two preceding cases](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md) by retaining a larger penalty when the vertex weights are dispersed. The general conjecture remains open here.

## 1. Estimates in the induction

We use the notation and the geometric and entropy reductions in [*Repeated deletion for equal-volume simplices*](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md), called **Weights** below. Equation numbers preceded by W refer to that paper. We change the induction parameters and sharpen the bounds on the blocker mass. On each edge a sink is a circle with both axes protected. At least one incidence is a sink, and at least two have a protected axis.

For a law $`\pi`$ on the edges of a positive-height system allowed in §2 of **Weights**, let $`t_i`$ be the marginal probabilities and $`Q=\sum t_i^2`$. We use the same functional

```math
\mathcal F_a=H(\pi)+\sum t_i\log t_i+a(r-Q).
```

In order $`r\ge2`$ let $`s=r-1`$. Suppose the bound $`\mathcal F_b\le0`$ holds in order $`s`$ and $`0\le a\le b\le3/10`$. As in §4 of **Weights**, suppose $`\mathcal F_a`$ has a positive maximum and take a maximizing law, discarding unused edges and labels. For a label put $`t=t_i`$, let $`x`$ be its conditional probability of being counted given membership, and take $`x>0`$. Write $`U=t+\mathbb E N`$ for the mass of the label and its blockers. The argument for (W7)–(W9) works unchanged up to $`a=3/10`$, since the quadratic remainder there has coefficient $`a-1/2\le0`$. Every blocker has marginal at most $`1-tx`$, since no blocker occurs with a counted incidence. Thus

```math
\log x\lt 1+a(1-t)^2-at-(1-a)U-atx(U-t).
\tag{1}
```

Moreover $`U\ge2+(1-2x)t`$ by the two-blocker bound. Dropping the final term in (1) and using this lower bound gives

```math
\log x\lt -(1-3a)(1-t)-2(1-a)t(1-x).
```

For $`x\ge1/2`$ the chord from $`1/2`$ to $`1`$ gives $`\log x\ge-2(1-a)(1-x)`$ since $`\log2\lt7/10`$. Therefore

```math
x\lt\max\{1/2,\exp(3a-1)\}\lt1 .
\tag{2}
```

This already closes order two. With $`Q_J`$ the sum of squares of marginals on the remaining allowed labels, the same blocker observation strengthens (W14) to

```math
\max(0,Q-U+t-t^2+tx(U-t))\le Q_J\le\min(Q-t^2,r-U).
\tag{3}
```

For any $`a\le b'\le b`$, (W13) holds with $`b'`$ in place of $`b`$ and $`2b'\lt \nu\le1`$. Indeed the smaller penalty also holds in the reduced order.

## 2. A stronger circle estimate

Fix any upper bound $`Q^+\ge Q`$. Define

```math
B=r+\frac{2aQ^+}{1-2a},\quad
d_*=\max(1,aB),\quad
H=1+2ad_*-\frac{d_*^2}{B},\quad A=1-\frac1B,
\quad p=\frac1{A+H},\quad C=1+\frac{H-A}{2H}.
```

Here $`0\lt A\le H`$. For circles with $`x>0`$ we claim

```math
U\ge 2+(1-2x)t+t(1-x)+\max(0,p-t)\min(1-x,1/C).
\tag{4}
```

The Hessian estimate (W10) still holds since $`2a\lt 1`$. Use its notation $`d_j,w_j,W,v_j`$. Now

```math
W=r+\sum_j\frac{2at_j^2}{1-2at_j}\le B,\qquad
1+2ad-\frac{d^2}W\le H\qquad(d\ge1)
```

by maximizing the quadratic with denominator $`B`$. In particular $`\|v_j\|^2\le Ht_j^2`$. Use $`K_0`$ for the number of blockers whose planes are perpendicular to the circle, $`k=\mathbb E K_0`$ and $`u=\mathbb E[K_0\mid Z_i=1]\ge1-x>0`$. With $`v_{\mathcal K}`$ the sum of the corresponding Gram vectors, the two moment estimates after (W10) now give

```math
u\le A k+\sqrt H\|v_{\mathcal K}\|,\qquad
\mathbb E[K_0(K_0-1)]\le H k^2-\|v_{\mathcal K}\|^2 .
\tag{5}
```

In the first inequality we used $`1-d_i d/W\le1-1/B=A`$. Thus $`k\ge p u`$. As in **Weights**, $`D_0=\mathbb E[(1-Z_i)(N-2)]\ge0`$ satisfies

```math
2D_0\ge k-tu,\qquad D_0\ge k-tu-\mathbb E\binom{K_0}{2}.
```

It suffices to prove $`D_0\ge(p-t)\min(1-x,1/C)`$ for $`p>t`$, since present uncounted circles have at least three blockers. If $`k\ge2pu`$ the first inequality suffices. Otherwise $`Ak\le u`$ since $`2Ap\le1`$. By (5),

```math
\begin{aligned}
\mathbb E\binom{K_0}{2}
&\le\frac12\left(Hk^2-\frac{(u-Ak)^2}H\right)
\\ &=u(k-pu)+\frac{H^2-A^2}{2H}(k-pu)^2
\le C u(k-pu),
\end{aligned}
```

using $`k-pu\le pu`$. If $`Cu\le1`$ we obtain $`D_0\ge(p-t)u`$. Otherwise add $`Cu-1`$ times the first bound on $`2D_0`$ to the second inequality. This gives

```math
(2Cu-1)D_0\ge C(p-t)u^2\ge (2Cu-1)(p-t)/C
```

by $`(Cu-1)^2\ge0`$. This proves (4).

## 3. Finite certificate

For orders one and two take $`a=3/10`$. The first is immediate by the unique-label argument of **Weights**, and the second follows from (2) since every edge has at least two counted incidences. For the next nine orders the parameters are

```math
\begin{array}{c|rrrrrrrrr}
r&3&4&5&6&7&8&9&10&11\\\hline
1000a&298&296&261&213&167&125&86&48&8 .
\end{array}
```

Throughout, $`b`$ is the parameter for order $`r-1`$. To verify the induction, use (W15) with constants $`w,z`$ that may depend on the single number $`Q`$ for the entire law. For each $`r`$ the six consecutive closed intervals of length $`r/6`$ in $`[0,r]`$ have their own pairs $`w,z`$ in the list `ROWS` in `check_eleven.py`. Both entries in a pair are scaled by $`10000`$. If $`Q`$ is an endpoint shared by two intervals either choice works. The program checks on each interval $`[q_0,q_1]`$ that $`0\lt w\le1`$, $`z\ge0`$, $`z(r-q_0)\lt 1+w`$ and

```math
r\alpha x\lt 1+w+z(Q-rt),\qquad
\alpha=\begin{cases}1&\text{on circles},\\w&\text{otherwise}.\end{cases}
\tag{6}
```

Assuming this check, multiply (6) by $`t`$ and sum over labels. The correction with $`z`$ cancels. If $`S`$ and $`R`$ are the expected numbers of sinks and counted noncircles, then $`S+wR\lt 1+w`$. This contradicts $`S\ge1`$ and $`S+R\ge2`$. Thus the asserted nonpositive functional bound holds through order eleven.

### How to verify (6)

All comparisons use rational arithmetic and the lower bound on the logarithm in [§6 of **Weights**](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md#exact-check-of-15). Choose $`x_1`$ starting at $`1/2`$ and increasing by $`1/200`$ until that lower bound at $`x_1`$ is at least $`3a-1`$. By (2), $`x\lt x_1`$. For a box $`t\in[l,L],Q\in[q,Q^+]`$ inside $`[0,1]\times[q_0,q_1]`$, skip the box if $`l^2>Q^+`$. A violation of (6) would require

```math
x_0=\frac{1+w+z(q-rL)}{r\alpha}\le x\lt x_1 .
```

Here $`x_0>0`$. Skip the box if $`x_0\ge x_1`$. Define

```math
M(x)=2+\min\{(1-2x)l,(1-2x)L\}
+\begin{cases}
l(1-x)+\max(0,p-l)\min(1-x,1/C)&\text{on circles},
\\ 0&\text{otherwise}.
\end{cases}
```

Here $`p,C`$ in §2 use the upper endpoint $`Q^+`$. Then $`U\ge M(x)>1`$. Indeed the final two terms involving $`t`$ on the right of (4) are together nondecreasing in $`t`$ because $`1-x\ge\min(1-x,1/C)`$.

Test a subinterval of $`[x_0,x_1]`$ at both endpoints. By (1) one upper bound on $`\log x`$ is

```math
1+a(1-l)^2-al-(1-a)M(x)-alx(M(x)-L).
\tag{7}
```

For another, take $`a\le b'\le b`$, $`2b'\lt \nu\le1`$ and put

```math
g=\frac{b'/2-a\nu(1-a)}{\nu(\nu/2-b')}.
```

Use only parameters with $`g+1/\nu\ge0`$. By (W13) and (3), the following gives another strict upper bound,

```math
s\log\nu+\frac{r-M(x)}\nu-s+a(r+Q^+-2l)-b's+gY
\tag{8}
```

for either of the two choices in the relevant row,

```math
\begin{array}{c|cc}
g\ge0& Q^+-l^2&r-M(x)
\\ g\lt 0&0&q-M(x)+l(1-L)+lx(M(x)-L).
\end{array}
```

Indeed, with $`U`$ in place of $`M(x)`$ these estimates follow from $`t(1-t)\ge l(1-L)`$ and $`t(U-t)\ge l(U-L)`$. The coefficient of $`U`$ in the last case is $`-1/\nu-g(1-lx)\le0`$. The other cases are also nonincreasing in $`U`$, proving the replacement.

The function $`M`$ is a minimum of finitely many affine functions of nonpositive slope. In (7) and (8) the coefficient of $`M`$ is nonpositive and nonincreasing in $`x`$. Substitution of any of the affine functions gives a convex quadratic or affine function. Taking the maximum preserves convexity. Thus if a **single** bound is at most $`\log x`$ at both endpoints, it is at most $`\log x`$ throughout by concavity of the logarithm. This contradicts strictness. For (8) the code bounds $`\log(x/\nu^s)`$ from below. The choices of $`b',\nu`$ are only trial values. Every successful test checks the same values and the same choice of $`Y`$ at both ends.

The program tries the whole interval, then two halves with separate bounds. If neither test succeeds it bisects the box in $`t`$ and $`Q`$ alternately, starting with $`t`$, and checks both children. The program raises an error if it reaches depth twenty without certifying a box. All parameter rows, including both types of label on all six subintervals, are required. A run of `python3 -B check_eleven.py` also tests the rational comparisons below.

## 4. The unpinned order

Take $`r=12`$. Suppose the unpinned polynomial $`P_H`$ in [§7 of **Weights**](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md#7-removing-the-height-condition) exceeds one at its maximum for total weight twelve. Use a maximum of minimum support. Each link of counted incidences has a realization at positive height in order eleven by the projection with a center of fixed weight. The bound $`\mathcal F_{8/1000}\le0`$ in that order implies $`P_H\le1`$ at total weight eleven for every such link by the product-law argument there. Hence (W17) applies with $`s=11`$. As there, first $`x\lt 1/2`$. Using $`U\ge2+(1-2x)t`$ now gives

```math
x\lt q_*=(10/11)^{11}.
```

For circles we also have $`f_{12}(x)\lt 0`$ for $`x>0`$, where

```math
f_{12}(x)=11x^{1/11}-10+\frac6{11}(1-x).
```

This function is strictly increasing on $`(0,1]`$. For $`c=109/500`$ and $`k_0=1741/2000`$ direct rational comparisons give

```math
k_0^{11}\lt c,\qquad 11k_0-10+\frac6{11}(1-c)>0,\qquad
\frac2c+\frac1{q_*}>12 .
```

Thus $`x\lt c`$ on circles. In the unpinned system $`S\ge2`$ and $`S+R\ge3`$ by the last three positions in the ellipse order. As $`c\lt q_*`$, summing the strict bounds gives

```math
12>\frac{S}c+\frac{R}{q_*}\ge \frac2c+\frac1{q_*}>12.
```

This contradiction proves the polynomial bound. Applying the [finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#appendix-a-from-finite-sets-to-products-of-arcs) gives the desired asymptotic upper bound. For the matching lower bound put the points as evenly as possible on twelve unit circles centered at the origin in mutually orthogonal planes. Each transversal has volume $`\sqrt{12}/11!`$ by the Gram determinant computation in **Weights**. Rescale to the desired volume.
