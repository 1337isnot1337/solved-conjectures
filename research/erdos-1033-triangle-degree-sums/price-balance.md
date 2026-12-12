# A quadratic inequality from the two sides of the price threshold

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033).** The [regularity reduction](regularization.md) uses two measures to make a linear system. The same two measures give a quadratic restriction. The extra term in this restriction comes from counting edges separately in the two neighborhoods of a top pair.

## Two nonnegative measures

Use the finite maximizing witnesses with [unequal top labels](witnesses.md). The regularizing probability is $`\pi`$, the position law of sampled tight triangles is $`\nu`$, and
```math
 W\pi=r\mathbf 1,\qquad W\nu=q,\qquad \int q\,d\nu=b,\qquad
 \nu\le T\pi,\qquad k=\lambda^2/T,\qquad v=T/\lambda\ge1 .
```
The maximum and minimum labels are $`M,L`$ and the largest edge sum is $`M+P=1+\delta`$. Write
```math
 J=M-P,\qquad G=P-L,\qquad D=M-L,\qquad e=2r-1 .
```
In this note $`D`$ denotes the full label gap. Put
```math
 \rho=(k\pi-\nu)_+,\qquad \eta=(\nu-k\pi)_+,
 \qquad R=kr-L,\qquad Y=1-L-k(1-r).
```
Their total masses are $`R,Y`$, respectively. Indeed the row of $`Z`$, the minimum vertex of price $`T`$, is one on the support of $`\rho`$ and zero on the support of $`\eta`$ by [the price conditions](top-edge.md). Its integral against $`\rho-\eta`$ is $`kr-L`$. The total signed mass is $`k-1`$. We have $`\rho_Z=0`$ and
```math
 \rho\le (T\pi-\nu)/v^2,\qquad \eta\le f\nu,\qquad f=1-1/v^2 .
```

Define
```math
 E=b-kr+RM-YL,\qquad \Delta=R+Y-D,\qquad
 D_\rho=\int(M-q)\,d\rho,\qquad D_\eta=\int(q-L)\,d\eta .
```
Then
```math
 E=D_\rho+D_\eta,\qquad
 E-R\Delta=2D_\rho-\rho^\top W\rho+\eta^\top W\eta . \tag{1}
```
The first identity follows by integrating $`q`$ against $`\nu-k\pi`$. For the second, use
```math
 q-L=R-W\rho+W\eta
```
in both integrals and cancel the mixed terms by symmetry.

### Restrictions from one position

Write $`K=\{q=M\}`$, $`\alpha=\nu(K)`$, $`C=\nu_Z`$ and $`\alpha_0=\nu(K\cap\{\nu_i\le k\pi_i\})`$. We always have $`\alpha_0\ge C`$, and $`\alpha_0=\alpha`$ if $`2C\gt\alpha+1/3-M`$ by the [maximum test](top-edge.md#consequences). Put $`a_0=(\alpha_0-L+ke)_+`$. Then
```math
 D_\rho\ge J a_0,\qquad D_\eta\ge G(Y-f/3)_+. \tag{2}
```
Indeed a maximum vertex misses all of $`Q=\{q\gt P\}`$. Hence $`\pi(Q)\le1-r`$ and $`\rho(Q)\le k(1-r)-\alpha_0`$. This proves the first estimate. For the second, on a sampled triangle the sum of $`(P-q)_+`$ is at most $`G`$. If only one position is below $`P`$ use $`q\ge L`$. For two such positions use the sum $`M+P+L`$ and the bound $`M`$ on the third. For three use the sum directly. Thus $`\int(P-q)_+\,d\nu\le G/3`$, proving (2).

If $`P\lt b`$ then also
```math
 E\ge J(1/3-L+ke)-(J-G)f(1/3-\alpha_0). \tag{3}
```
In fact $`J\gt G`$ and every sampled triangle meets $`Q`$, so $`n=\nu(Q)\ge1/3`$. We have
```math
 \rho(Q)=k\pi(Q)-n+\eta(Q),\quad
 D_\eta\ge G\eta(Q),\quad \eta(Q)\le f(n-\alpha_0) .
```
Use $`D_\rho\ge J(R-\rho(Q))`$. The resulting lower bound for $`E`$ is nondecreasing in $`n`$.

## The quadratic restriction

Fix a top edge $`ij`$ with $`q_i=M`$, $`q_j=P`$. Let $`N`$ be the positive neighborhood of $`i`$ and write
```math
 c=\rho(N),\qquad a=R-c,\qquad
 \epsilon_\rho=(\delta-Te)/v^2,\qquad h=\max(a/D,c/G).
```
**Theorem.** There must be a value $`0\le c\le R`$ such that
```math
\begin{aligned}
 c &\le\Delta+\epsilon_\rho,\qquad Jc\le E,
 \\ E-R\Delta
 &\ge 2c(J-a)-2a\epsilon_\rho
      +2(1-h)_+J(a_0-c)_+-2(h-1)_+(E-Jc).
\end{aligned}\tag{4}
```
For example, when $`R\le D`$ and $`E\le JG`$ we have $`h\le1`$, so a consequence independent of $`c`$ is
```math
 E\ge R\Delta-2R\epsilon_\rho-(R-J)_+^2/2 .
```

**Proof.** Off $`Z`$ the two neighborhoods are disjoint. The mass missed by both rows off $`Z`$ under $`T\pi-\nu`$ is $`\delta-Te`$ by the [top edge identity](witnesses.md#choose-a-top-edge). Thus under $`\rho`$ it is at most $`\epsilon_\rho`$. This includes the shortfall of the fractional row on $`N`$, because $`\rho_Z=0`$ and the $`j`$ row vanishes on the rest of $`N`$. Consequently
```math
 c\le(W\rho)_i+\epsilon_\rho
    = kr-M+(W\eta)_i+\epsilon_\rho
    \le\Delta+\epsilon_\rho .
```
The last equality in the bound uses $`kr-M+Y=\Delta`$.

Write $`H`$ for the complement of $`N`$ in this proof. All labels on $`N`$ are at most $`P`$. Put
```math
 t_H=\int_H (M-q)\,d\rho,\qquad t_N=\int_N (P-q)\,d\rho .
```
Then $`t_H+t_N=D_\rho-Jc\ge0`$, proving $`Jc\le E`$. For an edge inside $`N`$ the two deficits $`P-q`$ sum to at least $`G`$ by using $`i`$ as the third vertex. Thus the oriented internal edge mass is at most $`2ct_N/G`$. On $`H`$ the two deficits $`M-q`$ sum to at least $`D`$ when both endpoints see $`j`$. The remaining internal edges touch a subset of $`H`$ missed by $`j`$, of $`\rho`$-mass at most $`\epsilon_\rho`$. Thus
```math
 \rho^\top W\rho
 \le 2ac+2a\epsilon_\rho+2at_H/D+2ct_N/G
 \le 2ac+2a\epsilon_\rho+2h(D_\rho-Jc).
```
In (1) use this upper bound and discard $`\eta^\top W\eta\ge0`$. The remaining term $`2(1-h)(D_\rho-Jc)`$ is bounded below by using
```math
 J(a_0-c)_+\le D_\rho-Jc\le E-Jc
```
according to the sign of $`1-h`$. This proves (4). For the consequence use $`2c(R-J-c)\le(R-J)_+^2/2`$.

## A second use of the missed mass

For the sets $`S,B,K_*`$ in [the witness estimates](witnesses.md), $`K_*\setminus S`$ is also missed by both endpoints. Every vertex in this set has price at most $`k`$. Thus when $`v\gt1`$ we get the extra bounds
```math
 \nu(K_*\setminus S)\le\frac{\delta-Te}{v^2-1},
 \qquad
 (1+\lambda)x(K_*\setminus S)\le\frac{\delta-Te}{v-1} .
```
Indeed on this set $`T\pi-\nu\ge(v^2-1)\nu`$ and $`T\pi-\nu\ge(v-1)(\lambda\pi+\nu)`$.

The [symbolic checks](check_price_balance.py) cover the algebraic identities and scalar substitutions. These necessary inequalities do not by themselves settle the original problem. No independent review or Lean verification.
