# Drift of the mass and conflict terms

We prove the expectation estimates in the [step lemma](PROOF.md). All starting data are fixed. We write $p'=p(1-\theta)$ and $b=\Lambda/8$. Use $N(i)$ for the conflict neighbors in the positive support. The factor $d^{o(1)}$ may vary between estimates, always uniformly over states satisfying (1) of the main proof. In particular
```math
 \theta^2 d^{o(1)}=o(E),\qquad
 \theta\mu=o(\theta^2).
```

## 1. Provisional retention

A resource is provisionally retained if it has no proposal. Write $A_s$ for this event and $T_s=\mathbf1_{A_s}/(1-\theta)$. Actual retention depends only on accepted proposals and will be handled in the [concentration argument](concentration.md). We have $\Pr(A_s)=1-\theta+O(\theta^2)$ by the first two inclusion-exclusion bounds.

When testing a resource $s$ we ignore its own survival. For $i\in s$ let $u$ be its other resource. For a cell $j$ let $s_j,u_j$ be its two resources. Define
```math
 Z_i=x_iM_i C_i/(1-\theta)^2,\qquad
 R_{i,s}=T_u C_i,\qquad R_j=T_{s_j}T_{u_j} C_j.
```
Here $C_i$ and $M_i$ are as in Section 3 of the [main proof](PROOF.md). Test
```math
\begin{aligned}
 W_s^\circ&=p\sum_{i\in s} x_iM_i R_{i,s},
 \\ Y_s^\circ&=p\sum_{i\in s} x_i M_i R_{i,s}
                 \sum_{j\sim i} x_j M_j R_j,
 \\ F_s^\circ&=Y_s^\circ+p'\sum_{i\in s}\mathbf1_{A_u}g(Z_i).
\end{aligned}
```
In the last sum $u$ depends on $i$. These expressions insert the two normalization factors at all cells, with $p'$ in front of the first endpoint. Only the retention indicator for $s$ itself is omitted. The provisional order divided by $kp'$ is the number of provisionally retained rows divided by $kp'$. Its mean is $m/(kp)+O(\theta^2/p)$ for old order $m$.

Since all conflict flags are outside the board of $i$, $\mathbb E R_{i,s}=1+O(\theta^2)$. Using (3) of the [adjustment](adjustment.md),
```math
 \mathbb E W_s^\circ=W_s-\tau p\sum_{i\in s}x_i\delta_i+O(\theta^2).
\tag{1}
```

For $j\sim i$ the two conflict tests can share flags. Their exact joint normalization is
```math
 \mathbb E C_iC_j=\prod_{v\in N(i)\cap N(j)}(1-q_v)^{-1}
 \le 1+\tau\sum_{v\in N(i)\cap N(j)}x_v+O(\theta^2\Lambda^2).
```
Here $\sum_{v\sim i}q_v\le\tau S_i\le\tau\Lambda$. Given both conflict tests pass, flags at $i,j$ are zero. These are the only forced flags on their two boards by the matching assumption. The three tested resources $u,s_j,u_j$ now have disjoint remaining flags with probability sum $3\theta-q_i-2q_j$. Thus their normalized joint retention probability is $1+O(\theta^2)$ since $\max q_i\le\tau\mu$. Consequently
```math
 \mathbb E R_{i,s}R_j
 \le1+\tau\sum_{v\in N(i)\cap N(j)}x_v+O(\theta^2\Lambda^2).
\tag{2}
```
The left side is also at least $1-O(\theta^2)$.

## 2. The entropy term

The function $g$ of the main proof is nonnegative, nondecreasing and convex. For $y\ge0$, $c\ge1$, $x>0$ and $m\ge0$,
```math
 g(cy)\le c g(y)+cy\log c,\qquad
 g(xm)\le g(x)+g'(x)x(m-1)+x f(m).
\tag{3}
```
For the first, the derivative of $g(y)/y$ is at most $1/y$ on the positive axis. For the second, $y\log y-y-g(y)$ is convex since its derivative increases up to $1/k$ and is constant thereafter. Apply the supporting-line inequality at $x$, extending to zero by continuity.

Condition on the adjustments. Put $y=x_i M_i$ and $c=1/(P_i(1-\theta)^2)$. The random argument $Z_i$ is $cy$ or zero. The event that no neighbor proposed is independent of $A_u$. By (3),
```math
 p'\,\mathbb E_{\rm prop}[\mathbf1_{A_u}g(Z_i)]
 \le p(1+O(\theta^2))\big(g(y)+y\log c\big),\qquad
 \log c\le\tau S_i+2\theta+O(\theta^2\Lambda^2).
```
Indeed $p'\Pr(A_u)P_i c=p(1+O(\theta^2))$. We have $g(y)\le d^{o(1)}x_i$ since $M_i\le2U$. Average over adjustments, using $\mathbb E M_i=1-\tau\delta_i\le1$, $g'(x_i)\ge0$, the second inequality in (3) and the first estimate in (4) of the [adjustment](adjustment.md). The result is
```math
\begin{aligned}
 \mathbb E(F_s^\circ-Y_s^\circ)
 &\le F_s-Y_s+\tau Y_s+2\theta W_s
 \\ &\quad+\tau p\sum_{i\in s} x_i
  \left(\delta_i+\sum_{a\ \mathrm{multiplier}}\rho_a f(m_{ai})\right)
  +O(\theta^2 d^{o(1)}).
\end{aligned}
\tag{4}
```

## 3. Paying for lost mass

Use (2) and the second estimate in (4) of the [adjustment](adjustment.md). The two families of flags are independent. The first-order terms in the product of the expectations have coefficients bounded by $d^{o(1)}$ because only rates touching the endpoints enter. Thus
```math
\begin{aligned}
 \mathbb E Y_s^\circ\le Y_s
 &+\tau p\sum_{i\in s}\bigg[
 t_i+x_i\sum_{j\sim i}x_j
 \left(-\delta_i-\delta_j+
 \sum_{a\ \mathrm{multiplier}}\rho_a(m_{ai}-1)(m_{aj}-1)\right)
 \bigg]+O(\theta^2d^{o(1)}).
\end{aligned}
\tag{5}
```
Here $t_i$ is the weighted triangle term in the adjustment lemma. The summed error is uniform because $Y_s\le2\Lambda$ and $W_s\le2$.

Add (4), (5) and $b(W_s-\mathbb E W_s^\circ)$ from (1). For each $i$ the multiplier terms give precisely their costs in (2) of the adjustment lemma. The drop terms at $i$, including the mass charge, give
```math
 x_i\delta_i(1+b-S_i)-x_i\sum_{j\sim i}x_j\delta_j .
```
This is at most the aggregate drop cost there because $1+b\le\Lambda$. Thus the triangle term together with all adjustment terms costs at most $Bx_iS_i$. Including the ordinary entropy cost $\tau Y_s$ yields
```math
 \mathbb E\big[F_s^\circ+b(W_s-W_s^\circ)\big]
 \le F_s+2(B+1)\theta p\,Y_s+2\theta W_s+o(E).
```
Together with (1) this proves both provisional bounds. We have used no distributional assertion conditional on $s$ actually surviving.
