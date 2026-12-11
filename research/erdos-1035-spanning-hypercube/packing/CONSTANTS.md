# Leading constants for bipartite spanning guests

**Research draft, 11 December 2026.** This concerns [Erdős 1035](https://www.erdosproblems.com/1035) and the more general extremal threshold in [Allen–Böttcher–Skokan–Sudakov, Theorems 1 and 2](https://arxiv.org/abs/2607.17808v2). No independent review or formal verification. The original cube question remains open.

Let $\beta(d)$ be the supremum of $\beta$ such that, for every $N\ge d^3$, every graph on $N$ vertices of minimum degree at least $(1-\beta)N$ contains every bipartite graph on $N$ vertices of maximum degree at most $d$.

**Claim.** As the integer $d$ tends to infinity,

```math
\frac{\log d-2\log\log d-20}{d}\le\beta(d)
\le(2+o(1))\frac{\log d}{d}.
```

All logarithms are natural. The sufficient condition holds in particular for the $d$-cube with $N=2^d$. The obstruction for the opposite inequality will use a different bipartite guest. Thus the lower bound on $\beta$ gives progress on the cube, but the upper bound on $\beta$ says nothing against the existence of a positive constant for the cube alone.

## 1. Host split and weights

Put $q=(\log d-2\log\log d-19)/d$. The hypothesis for the first inequality is that the host has minimum degree at least $(1-q+1/d)N$. Split the bipartite guest into sides $U,V$ of sizes $a\le b$ with $b\le da$. Such a split exists. With no isolates on the larger side it follows by counting edges, and otherwise move isolates from the larger side until either this holds or the parts are as equal as possible.

There is a split of the host into $A,B$ of sizes $a,b$ such that on either side every label has at most a fraction $q$ of nonneighbors on the other side. Indeed, for every vertex count its nonneighbors including itself in each part of a uniform split. For a part of size $m$ the count has hypergeometric mean at most $(q-1/d)m$ and exceeds $qm$ with probability at most $\exp(-\Omega(m/(qd^2)))$ by the Chernoff bound for sampling without replacement. Since $m\ge N/(d+1)$ and $N\ge d^3$, this is $o(1/N)$ uniformly in $N$. Fix a good split.

Choose a uniform bijection $\sigma:U\to A$. For $x\in V$ put $h_x=|N(x)|$, where $N(x)$ denotes guest neighbors. For $j\in B$ let $P_j$ be its host neighbors in $A$ and $p_j=|P_j|/a$. Form a $b$-by-$`b`$ matrix

```math
W_{xj}=p_j^{-h_x}\mathbf 1_{\{\sigma(N(x))\subseteq P_j\}} .
```

It suffices to find a perfect matching in its support. All entries lie in $[0,K]$, where, for large $d$,

```math
K=(1-q)^{-d}\le \exp\!\left(\frac{dq}{(1-q)^2}\right)
\le \mathrm e^{-18}\frac{d}{\log^2 d}.
```

In particular $qK\le \mathrm e^{-18}/\log d$.

We seek three conditions. Every row and column must have mean at least $0.9$, and with $C_{jk}=b^{-1}\sum_x W_{xj}W_{xk}$ we want

```math
\frac1b\sum_k(C_{jk}-1)_+\le 0.01\qquad(j\in B).
```

These conditions imply Hall's criterion. In fact, for subsets of rows and columns of relative sizes $s,t$, Cauchy–Schwarz bounds the sum on the rectangle divided by $b^2$ by $\sqrt{s(t^2+0.01t)}$. This follows by summing the column products on the selected columns. If $s+t>1$ and $t\le1/2$, the complement of the row set accounts for at most $t\sqrt{0.51}$ of normalized mass on those columns, less than $0.9t$. If $s+t>1$ and $t>1/2$, the complementary columns account for at most $s\sqrt{0.51}$ of the mass on those rows, less than $0.9s$. Thus there is no empty rectangle with $s+t>1$. See also the [stronger fractional matching criterion](https://github.com/1337isnot1337/solved-conjectures/blob/7899e743e291284388023622adca9f3887d9a1e4/research/abss-triangle-free-packing/COMPLETION.md).

## 2. Individual rows

For now draw $h_x$ independent uniform labels from $A$, with replacement. After $t$ draws let $Z_t$ be the average over $j\in B$ of $p_j^{-t}$ times the indicator that all draws so far lie in $P_j$. This is a martingale starting at one.

At step $t$ first multiply each surviving summand by $1/p_j$ and then remove the terms killed by the next draw. Write $R_t$ for the removed mass, including the normalization by $b$. The increment is its conditional mean minus $R_t$. One draw kills at most $qb$ terms, so $R_t\le q(1-q)^{-t}$. Its conditional mean is at most $q Z_{t-1}/(1-q)$. Stop when the process first leaves $[0.94,1.06]$. The increments of the stopped process are bounded in absolute value by $qK$, and their total conditional variance is bounded by

```math
4q^2\sum_{t=1}^d(1-q)^{-t}\le 4qK .
```

The same estimates from step two onwards hold when we prescribe any one draw in advance and expose it first. Its first increment has absolute value at most $q/(1-q)$, which is less than $0.01$ for large $d$. Thus an exit needs a deviation of at least $0.05$ from the start of the random steps. The two-sided Freedman inequality gives exit probability at most

```math
2\exp\!\left(-\frac{1}{4000qK}\right).
```

These estimates remain sufficient after conditioning on no repeated draws. Even with one draw prescribed, this conditioning has probability at least $1-\binom d2/a\ge 1/3$ for all large $d$, since $a\ge d^3/(d+1)$. With $\delta=d^{-100}$, the probability under the bijection that the row mean is below $0.9$ is therefore at most $\delta$. This also holds given any one specified image in this row's neighborhood.

## 3. Simultaneous row guarantee

Split each bad row event into the atomic events prescribing the corresponding injection on $N(x)$. Use the negative dependency graph joining atoms sharing a domain element or an image, a supergraph of the conflicting-pairs graph from [Lu and Székely, Theorem 1](https://people.math.sc.edu/lu/papers/randinj.pdf#page=4).

For each atom the sum of probabilities of neighbors through the domain is at most $d^2\delta$, as each domain element is used by at most $d$ rows. For an image $z\in A$, the sum of probabilities of all bad atoms involving $z$ is at most

```math
\sum_{x\in V}\frac{h_x}{a}\delta\le d\delta,
```

using the one-prescribed-image estimate and the degree bound on $U$. Thus the sum through the atom's whole image is at most $d^2\delta$ as well. Apply the lopsided Lovász local lemma with parameters twice the atomic probabilities. Their neighbor sum is at most $4d^2\delta$, so the product of the complementary parameters over the neighbors exceeds $1/2$. The quantitative conclusion gives

```math
\Pr(\text{every row is good})\ge \exp(-4b\delta),
```

because the sum of all atomic probabilities is at most $b\delta$.

## 4. All columns and their products

We compare the row guarantee with an unconditional high-probability estimate. For a fixed subset $P\subseteq A$ of size $m$, the set $\sigma^{-1}(P)$ is a uniform $m$-subset of $U$. We can realize it by marking elements of $U$ independently with probability $m/a$ and conditioning on exactly $m$ marks. That count is a binomial mode, so this conditioning costs at most a factor $a+1$ in any probability bound. We perform this comparison for one column or pair at a time.

Here is the exponential bound needed before conditioning. Suppose $0\le X_x\le1$ depends just on the independent marks on $N(x)$, and put $\mu=\sum_x\mathbb E X_x$. For any real $\lambda$,

```math
\mathbb E \exp\!\left(\frac{\lambda}{d}\sum_x X_x\right)
\le\prod_x(\mathbb E e^{\lambda X_x})^{1/d}
\le\exp\!\left(\frac{(e^\lambda-1)\mu}{d}\right).
```

For the first inequality, integrate the independent marks one at a time. Each occurs in at most $d$ factors, so Hölder with exponent $d$ and extra factors of one applies. The second inequality uses convexity on $[0,1]$. This gives the usual Chernoff bounds with the exponent divided by $d$. In particular, if $\mu\le M$, then for any fixed $\xi>0$ the probability of exceeding $(1+\xi)M$ is at most $\exp(-\Omega_\xi(M/d))$. For fixed $0<\xi<1$ the probability of falling below $(1-\xi)\mu$ is at most $\exp(-\Omega_\xi(\mu/d))$.

For a single column take $P=P_j$. Its entries in the independent model are $p_j^{-h_x}$ times the indicator that all of $N(x)$ is marked. Each has mean one. Apply the bound after dividing by $K$, then condition back. The probability of column mean below $0.9$ is at most $(a+1)\exp(-\Omega(b/(dK)))$.

For a pair take $P=P_j\cap P_k$ and let $r_{jk}=|A\setminus(P_j\cup P_k)|/a$. The independent-model mean of a product of entries in row $x$ is

```math
\left(\frac{|P_j\cap P_k|}{a p_jp_k}\right)^{h_x}
\le \left(1+\frac{r_{jk}}{(1-q)^2}\right)^d
\le 1+\frac{r_{jk}}q\left(e^{dq/(1-q)^2}-1\right)=:U_{jk}.
```

The second inequality follows by convexity on $[0,q]$. This includes the diagonal $j=k$. After dividing the products by $K^2$ and conditioning back, the probability that $C_{jk}>1.001U_{jk}$ is at most $(a+1)\exp(-\Omega(b/(dK^2)))$.

For each $j$, counting common nonneighbors in both orders gives $\sum_k r_{jk}\le q^2 b$. When all product bounds hold, we therefore have

```math
\frac1b\sum_k(C_{jk}-1)_+
\le 0.001+1.001 q\left(e^{dq/(1-q)^2}-1\right)<0.01
```

for all sufficiently large $d$.

The probability that **any** column or product bound fails is at most $2b^2(a+1)\exp(-\Omega(b/(dK^2)))$. This is strictly less than $\exp(-4b\delta)$ uniformly for $b\ge d^3/2$. Indeed $b/(dK^2)$ is at least a constant times $b\log^4(d)/d^3$, which dominates $\log b$ uniformly in this range, and $1/(dK^2)\gg\delta$. Section 3 now gives a permutation satisfying all three conditions. Hall completes the embedding.

## 5. A nonembedding example for general bipartite guests

We give the other inequality for comparison. This optimizes the constant in the general obstruction by counting assignments to a small host graph. No cube structure is asserted for the guest.

Fix $\epsilon>0$, put $t=\lceil d\log d\rceil$ and $z=(2+\epsilon)\log(d)/d$. For large $d$ take a graph $F$ on $t$ points with maximum degree at most $(1+o(1))zt$ and satisfying

```math
\left|\sum_{i\in S,j\in T}(F_{ij}-z)\right|=o(zt^2)
\quad\text{uniformly for all }S,T\subseteq[t].
```

Here $F_{ij}$ is the adjacency indicator. Such a graph exists by independent edges of probability $z$. For example, with $\alpha=(\log d)^{-1/4}$ the degrees exceed $(1+\alpha)zt$ with total probability $o(1)$ by Chernoff. For a fixed rectangle the off-diagonal deviation exceeds $\alpha z t^2$ with probability at most $2\exp(-\Omega(\alpha^2 z t^2))$ by Bernstein, since every independent edge has coefficient at most two. This beats $4^t$. Omitted loops cost at most $zt$.

Choose $m=t d^4$ and take the host to be the complement of the balanced blow-up of $F$ on $2m$ vertices. Its minimum degree is at least $(1-(1+o(1))z)2m$. For the bipartite guest on sides of size $m$, take the union of $d$ independent uniform perfect matchings between the sides, merging repeated edges. The maximum degree is at most $d$.

Any embedding induces an assignment of the guest vertices to the $t$ types, with $2m/t$ vertices per type. Fix one such assignment. The two sides' distributions $a_i,b_j$ have sums one and all entries at most $2/t$. By expressing the weights as integrals of their level sets and using the rectangle estimate,

```math
\sum_{i,j} a_i b_j F_{ij}\ge (1-o(1))z .
```

In the $m$-by-$`m`$ allowed-position matrix for a matching across the guest sides, the row sums $r_i$ (now indexed by individual rows) thus have average at most $(1-(1-o(1))z)m$. Each is at least $m-2m\Delta(F)/t\ge m/2$. By Brégman's permanent inequality and Stirling's estimate the log probability that one matching avoids all conflicts is at most

```math
\begin{aligned}
\sum_{i=1}^m \frac{\log(r_i!)}{r_i}-\log(m!)
&\le \sum_{i=1}^m\log(r_i/m)+O(\log m)
\\ &\le -(1-o(1))zm .
\end{aligned}
```

The last step uses concavity and $zm\gg\log m$. There are at most $t^{2m}$ assignments. The probability that any works for all $d$ matchings is at most

```math
\exp\big(2m\log t-(1-o(1))dzm\big)=o(1).
```

This gives a nonembedding example for every fixed $\epsilon>0$ and all sufficiently large $d$, proving the claimed upper bound on $\beta(d)$.
