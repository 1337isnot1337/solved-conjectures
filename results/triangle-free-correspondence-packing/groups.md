# Separating common neighborhoods

This is the first supporting argument for the [packing theorem](PROOF.md). It treats a weighted graph of **positive cells**, with edges the conflicts between different boards. The graph is triangle-free. Its open neighborhoods are independent and each contains at most one cell of any given board.

Write $r=\log d$. Give cell $i$ weight $x_i>0$. Use $N(i)$ for its open neighborhood and assume that

```math
 H_i=\sum_{j\in N(i)}x_j\le R,\qquad R\asymp r.
```

The estimates below hold for sufficiently large $r$. We need a variance estimate even when different cells have many common neighbors.

## 1. Disjoint groups

Call a nonempty set $S$ eligible if it lies in one open neighborhood and, writing $h_i(S)=\sum_{j\in S\cap N(i)}x_j$, each $j\in S$ satisfies

```math
 \sum_{i\in N(j),\ h_i(S)\ge r^{-5}} x_i\ge r^{1/4}.
\tag{1}
```

Take any inclusion-maximal family $\mathcal S$ of pairwise disjoint eligible sets. In other words there is no eligible set disjoint from all the chosen ones. Write $G$ for their union. The sets and a witnessing center for each may be fixed before any random choices.

**Claim.** For every $i$, with $c_{iz}=\sum_{j\in N(i)\cap N(z)}x_j$,

```math
 V_i:=\sum_{z\notin G}x_z c_{iz}^2
 \le 2r^{7/4}+2R^2 h_i(G).
\tag{2}
```

**Proof.** Put $A=N(i)\setminus G$ and $a_z=\sum_{j\in A\cap N(z)}x_j$. Write $x(F)=\sum_{j\in F}x_j$. We first show

```math
 \sum_{z\notin G}x_z a_z^2\le r^{7/4}.
\tag{3}
```

We have $x(A)\le R$, $a_z\le R$ and $\sum_z x_z a_z\le R^2$. Terms with $a_z\lt r^{-1}$ contribute at most $R^2/r=o(r^{7/4})$. If (3) fails, one of the following two sets $B$ of cells $z\notin G$ contributes at least $r^{7/4}/3$.

* For $r^{-1}\le a_z\lt r^{1/3}$, we have $x(B)\le rR^2$ and the weight of the edges between $A$ and $B$, counting each with the product of its endpoint weights, is at least $r^{17/12}/3$. The sets are disjoint since $A$ is independent. Repeatedly remove any vertex of $A$ with less than $r^{1/4}$ weight of neighbors in the remaining $B$ or any vertex of $B$ with less than $r^{-5}$ weight of neighbors in the remaining $A$. This destroys at most $r^{1/4}R+r^{-5}rR^2=o(r^{17/12})$ edge weight. An edge remains. The remaining part of $A$ is eligible with center $i$.
* For $a_z\ge r^{1/3}$, the edge weight between $A$ and $B$ is at least $r^{7/4}/(3R)$. Some $j\in A$ thus has $B'=N(j)\cap B$ of weight at least $r^{7/4}/(3R^2)$. Between $B'$ and $A$ there is at least $r^{1/3}x(B')$ edge weight. Now remove vertices with remaining neighbor weight below $r^{1/4}$ on the $B'$ side or below $r^{-5}$ on the $A$ side. This destroys at most $r^{1/4}x(B')+r^{-5}R$, strictly less than the initial edge weight. The remaining part of $B'$ is eligible with center $j$.

Both alternatives contradict maximality. For $b_z=c_{iz}-a_z$ we have $0\le b_z\le R$ and $\sum_z x_z b_z\le R h_i(G)$. Using $(a_z+b_z)^2\le2a_z^2+2b_z^2$ proves (2). The summand $z=i$ is included when applicable.

## 2. A mean-one multiplier

Fix $0\lt\alpha\lt1/10$. Let $L=r^8$, $U=r^B$ with $B\ge 8+100/\alpha$, and $\epsilon_0=(L/U)^\alpha\le r^{-100}$. Choose a random variable $X$ with the following law.

* On $[L,U)$ its density is $\alpha L^\alpha x^{-2-\alpha}$.
* Its atom at $U$ has mass $\epsilon_0/U$.
* All remaining probability is at zero.

Indeed the integral of $x$ against this law is $1-\epsilon_0+\epsilon_0=1$. The positive part has probability at most $1/L$. Weighting the law by $X$ gives a Pareto distribution stopped at $U$. The mean is preserved, but a large portion of it can be carried by very rare events.

For $0\le h\le R$ write $`\psi(h)=\mathbb E[X\mathbf1_{\{hX>R\}}]`$. Direct integration gives

```math
 \psi(h)=
 \begin{cases}
 0 & h\le R/U,
 \\ (Lh/R)^\alpha & R/U\lt h\lt R/L,
 \\ 1 & h\ge R/L .
 \end{cases}
```

For each $h$,

```math
 \Pr(hX>R)\le\frac{h}{R}\big(\alpha\psi(h)+\epsilon_0\big).
\tag{4}
```

For $h\le R/U$ this is immediate. Otherwise the continuous tail starting at $v=\max(L,R/h)$ is at most $\alpha(L/v)^\alpha/v$, and the atom costs at most $\epsilon_0h/R$.

For $0\lt h\lt R/L$ we also have

```math
 h^2\mathbb E[X^2\mathbf1_{\{hX\le R\}}]
 \le 2Rh\big(\alpha\psi(h)+2\epsilon_0\big).
\tag{5}
```

For $R/h\lt U$, the integral is bounded by $h^2\alpha L^\alpha(R/h)^{1-\alpha}/(1-\alpha)$. For $R/h\ge U$ use $U$ as the upper limit and include the atom, bounding the result by $2h^2 U\epsilon_0$. This proves (5), including the equality case at the atom.

## 3. Effect of the random group changes

Independently for each $S\in\mathcal S$, let $Z_S$ equal one with probability $1-\beta$ and otherwise take an independent draw of $X$, where $0\lt\beta\lt1/2$. Write $Z(i)=Z_S$ if $i\in S$, and $Z(i)=1$ if $i\notin G$. Define

```math
 M_i= Z(i)\prod_{S\in\mathcal S}\mathbf1_{\{h_i(S) Z_S\le R\}},
 \qquad y_i=x_iM_i,\qquad
 d_i=\beta\sum_{S\in\mathcal S}h_i(S)\psi(h_i(S)).
\tag{6}
```

The test in (6) uses the old group weight, with the multiplier applied, before any other deletions. A member of a group has no neighbors in it. Thus $Z(i)$ is independent of every nonconstant test in its own product. In a round the choice to draw $X$ instead of one will be called a group update. Its indicator at $i$ is $b_i$, equal to zero for ungrouped cells.

The following estimates hold.

```math
\begin{aligned}
 1-\alpha d_i/R-\beta\epsilon_0 &\le\mathbb E M_i\le1,
 &\mathbb E[M_i b_i]&\le\beta\mathbf1_{\{i\in G\}},
 \\ \sum_{j\in N(i)} x_j \mathbb E[M_i M_j]
 &\le H_i-\tfrac12\big(d_i+\beta r^{1/4}\mathbf1_{\{i\in G\}}\big).
\end{aligned}
\tag{7}
```

The first line follows by (4), the union bound and $\sum_S h_i(S)\le R$. For the second, adjacent $i,j$ cannot share a group. Drop every test in $M_iM_j$ except the two testing one endpoint's group against the other. This bounds the expectation by

```math
 (1-\beta\psi(h_i(S_j)))(1-\beta\psi(h_j(S_i))),
```

where an absent group gives factor one. For $u,v\in[0,1]$ we have $(1-u)(1-v)\le1-(u+v)/2$. Sum the two losses. The first gives $d_i$, and (1) gives the second because $r^{-5}\ge R/L$. In particular every pair expectation is at most one. Two further inequalities we will use for $j\in N(i)$ are
```math
 \mathbb E[M_i M_j (m-b_j)]\le m-\beta\mathbf1_{\{j\in G\}}\quad(m\ge1),
 \qquad
 \mathbb E\!\left[M_i\left(\sum_{j\in J} y_j\right)^2\right]\le 2x(J)^2
 \quad(J\subseteq N(i),\ \beta U\le1).
\tag{8}
```

For the first, drop all tests and use independence of the endpoints' group multipliers. For the second, $Z(i)$ is independent of the collection of its neighbors' multipliers. Drop the tests and use $\mathbb E Z_S^2\le1+\beta U\le2$ and Cauchy–Schwarz. This allows two of the neighbors to belong to the same group.

## 4. Upward fluctuations of the load

Let $`\Phi(t)=(t-R_0)_+^2`$ for any fixed $R_0\ge0$, where $`u_+=\max(u,0)`$. We claim
```math
 \mathbb E\!\left[M_i\Phi\left(\sum_{j\in N(i)}y_j\right)\right]
 \le \Phi(H_i)+10\alpha R d_i+10\beta\epsilon_0 R^2.
\tag{9}
```

For an upper bound, ignore all tests in the neighboring weights $y_j$. The prefactor $Z(i)$ now averages to one. Retain the tests at $i$. Conditional on these passing, the group multipliers are still independent, each restricted to $h Z_S\le R$ for its own $h=h_i(S)$. We can drop the probability of passing, since the remaining quantity is nonnegative. For $h\ge R/L$ the surviving multiplier is at most one almost surely. Replace it by one, an increase. For $0\lt h\lt R/L$ the conditional mean is at most one, since only values above one were excluded. Its conditional variance, multiplied by $h^2$, is at most
```math
 2\beta h^2\big(1+\mathbb E[X^2\mathbf1_{\{hX\le R\}}]\big)
 \le 10\beta R h(\alpha\psi(h)+\epsilon_0).
```

Indeed the conditioning event has probability at least $1-\beta$, and we may use the mean squared distance from one. Apply (5) and $h/R\le(\psi(h)+\epsilon_0)/L$, with $1/L\le\alpha$ for sufficiently large $r$. Terms with $h=0$ have no effect. The resulting sum has mean at most $H_i$, and variance at most the sum of the displayed bounds. For any square-integrable $T$ we have $`\mathbb E\Phi(T)\le\Phi(\mathbb E T)+\mathop{\mathrm{Var}}(T)`$, by expanding about the mean and using the $2$-Lipschitz derivative. This proves (9).
