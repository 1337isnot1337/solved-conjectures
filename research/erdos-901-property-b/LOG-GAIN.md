# Improving the logarithmic factor in the lower bound for Property B

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate.** Let $m(n)$ be the least number of edges in a finite $n$-uniform hypergraph without a proper two-coloring. The following argument gives

```math
 m(n)>2^n\frac{\sqrt n}{(\log n)^{19/40}}
 \qquad\text{for all sufficiently large }n.                        \tag{1}
```

All logarithms are natural. This would improve the denominator $`(\log n)^{1/2}`$ of [Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2). The order $`n2^n`$ suggested by [Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) remains open.

We start from the [random greedy coloring of Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2). A failing edge needs a witness at each vertex. Many witnesses must be available at nearly the same time, and many of their sets of earlier vertices must be close. An adaptive exposure spreads the distribution of possible failing edges over the remaining vertices. Conditioning on a single witness, we compare this distribution with independent ranks. Too many other witnesses would have to appear by the end of the central rank interval.

## 1. The random order and the grid

Suppose that an obstruction $H$ has $m$ edges with

```math
 L=\log n,\qquad M=m2^{-n}\le\sqrt n\,L^{-0.475}.
```

Give the vertices independent uniform ranks in $`[0,1]`$. In increasing order give each vertex the positive sign unless doing so completes an all-positive edge, in which case give it the negative sign. Ties have probability zero. An all-negative edge $F$ must result. For every $`v\in F`$ there is an edge $E$ meeting $F$ exactly at $v$ whose other vertices are earlier than $v$. Indeed, those vertices were already positive. Call $`E\setminus\{v\}`$ a link at $v$ for $F$ whenever $`E\cap F=\{v\}`$, regardless of the ranks or signs.

Put

```math
 l=\frac12-\frac L{4n},\quad h=\frac12+\frac L{4n},\quad
 k=\lceil n L^{-0.06}\rceil,\quad \Delta=L^{-0.06}/n .
```

Choose a grid with spacing $`\Delta`$ and a uniform random offset in $`[0,\Delta)`$ independent of all ranks. Use its points $y$ in $`[l,h-L^{0.94}/n]`$. There are $`O(L^{1.06})`$ of them. At a cut $y$ call vertices early if their ranks are at most $y$, and late otherwise. For a fixed $F$, a vertex $`v\in F`$ is active if some link at $v$ is entirely early. Let $`Z_F(y)`$ count the active vertices. This depends only on the early set outside $F$.

We claim that with probability tending to one there is a grid point $y$ and an edge $F$ such that

```math
 F\text{ is entirely late},\qquad Z_F(y)\ge k.                    \tag{2}
```

The expected number of edges entirely below $l$ or entirely above $h$ is at most $`2M n^{-1/2}=o(1)`$. A failing edge with minimum rank below $l$ would have a witness at its first vertex entirely below $l$. For a failing edge with minimum in $`[h-L^{0.94}/n,h]`$, use its first vertex and a witness there. For each ordered pair meeting once the relevant probability is at most

```math
 \int_{h-L^{0.94}/n}^h y^{n-1}(1-y)^{n-1}\,dy
 \le 4^{1-n} L^{0.94}/n .
```

The sum is $`O(L^{-0.01})`$. It remains to handle minimum ranks in the grid range.

Fix $F$ and condition on ranks outside $F$. For each vertex of $F$ take the earliest completion time of a link, using 1 if no link exists. Clamp these times to $`[l,h]`$ and order them as $`b_1\le\cdots\le b_n`$, with corresponding vertex ranks $`T_i`$. A failing $F$ with minimum at least $l$ needs $`T_i\ge b_i`$ for every $i$. Set

```math
 P=\prod_i(1-b_i),\qquad R=\frac1n\sum_i(1-b_i)^n .
```

Write $d_F$ for the number of edges meeting $F$ exactly once. Integrate the derivative of $`(1-y)^n`$ and use $`\mathbb E Z_F(y)\le d_F y^{n-1}`$ to obtain

```math
 \sum_F\mathbb E R
 \le m(1-h)^n+\sum_F d_F\int_l^h y^{n-1}(1-y)^{n-1}\,dy
 =O(L^{0.05}).                                                   \tag{3}
```

Conditional on all $`T_i\ge b_i`$, the $T_i$ are independent uniforms on $`[b_i,1]`$. With $`a_i=n\log(1-b_i)`$ and $`\bar a=\log P`$, the chance that the minimum is below $`b_k+\Delta`$ is at most

```math
 3n\Delta+\frac1n\sum_{i\le k}(a_i-a_k)
 \le 3n\Delta+\frac{k}{n-k}\log\frac{nR}{kP}.                     \tag{4}
```

For the first inequality use the union bound, $`1-b_i\ge1/3`$ and $`1-e^{-x}\le x`$ for nonnegative $x$. For the second, Jensen's inequality gives $`\sum_{i\le k}(a_i-\bar a)\le k\log(nR/(kP))`$ and the remaining $`n-k`$ terms give $`(n-k)(\bar a-a_k)\le\sum_{i\le k}(a_i-\bar a)`$. Multiply (4) by $P$ and use $`P\le R`$, $`P\log(R/P)\le R/e`$. By (3) the total exceptional probability is $`O(L^{-0.01}\log L)=o(1)`$. Otherwise the grid point immediately below the minimum lies at or above $b_k$ and below $h$, proving (2). The clamping at $h$ cannot create an active vertex there.

## 2. Pivotal vertices force similar links

Fix $F$ and write $`a=n-1`$. For the product random early set outside $F$ with inclusion probability $y$, abbreviate $`Z=Z_F(y)`$. For an early vertex $x$ outside $F$ let $`m_x`$ count the active vertices that cease to be active when $x$ is removed. Put

```math
 D_F=aZ^2-\sum_x m_x^2 .
```

Choose one all-early link $C_v$ for each active vertex $v$. Every vertex pivotal for $v$ lies in $C_v$. Counting common pivotal vertices for ordered pairs gives

```math
 \sum_{v,u\ \mathrm{active}} |C_v\setminus C_u|
 \le D_F,\qquad \sum_x m_x\le aZ.                                \tag{5}
```

For $`g(y)=\mathbb E Z`$ and $`f(y)=\mathbb E Z^2`$, differentiation of a product expectation, one coordinate at a time, gives

```math
 yg'=\mathbb E\sum_x m_x,\qquad
 yf'=\mathbb E\sum_x(2Zm_x-m_x^2).
```

The factor $y$ accounts for counting only present vertices. Consequently

```math
 \mathbb E D_F=yf'-af+2\mathbb E\left[Z\left(aZ-\sum_xm_x\right)\right]
 \le yf'-af+2n(ag-yg').
```

Integrate against $`y^{-a}dy/y`$ on $`[l,h]`$. The right side integrates to the endpoint difference of $`y^{-a}(f-2ng)`$, bounded above by $`3n d_F`$ since $`f\le n g`$ and $`g\le d_F y^a`$.

The expected sum over the shifted grid equals $`1/\Delta`$ times the integral over its range. The event that $F$ is late has probability $`(1-y)^n`$ independently of $D_F$. Using $`y^{a+1}(1-y)^n\le4^{-n}`$ we obtain

```math
 \mathbb E\sum_y\sum_{F\ \mathrm{late}}D_F
 \le 3n m^2 4^{-n}/\Delta=O(n^3 L^{-0.89}).                      \tag{6}
```

Let $`r=n L^{-0.75}`$. By Markov's inequality, with probability tending to one all late $F$ at grid points have $`D_F\le k^2 r/16`$, since $`k^2r\ge n^3 L^{-0.87}`$. Thus whenever (2) holds, at least $`k/2`$ active $v$ have at least $`k/2`$ active $u$ with $`|C_u\setminus C_v|\le r`$. Indeed, at most $`k^2/16`$ ordered pairs violate the distance bound. Choose the links by a fixed tie rule using only the early set.

## 3. Exposing vertices of high conditional degree

At each grid point separately we query only whether vertices are early or late. All procedures use the same ranks. They do not share query histories. Fix $y$ and write $`p=1-y`$. Conditional on the grid, before any queries the late indicators are independent with probability $p$. For an edge $F$ write $`j_F`$ for its number of queried vertices and put

```math
 Y_F=p^{-j_F}\mathbf 1_{\{\text{all queried vertices of }F\text{ are late}\}},
 \qquad S=1+\frac1m\sum_F Y_F,\qquad d=L^{0.57}/n .
```

While an unqueried vertex $v$ satisfies

```math
 W_v=\frac1{mS}\sum_{F\ni v}Y_F>d,
```

query one such vertex using a fixed tie rule. At termination the weights $`Y_F/(mS)`$ have sum at most one and assign total mass at most $d$ to edges through each unqueried vertex.

**Exposure estimate.** With probability tending to one, at every grid point every entirely late $F$ has fewer than $`k/8`$ queried vertices.

Write $W$ for the pre-query value at each step. The multiplier of $S$ is $`1+WX`$, where $`X=\mathbf 1_{\{\mathrm{late}\}}/p-1`$. Under the original law the conditional mean of $X$ is zero. For large $n$, $`0.4\le p\le0.6`$, so $`-1\le X\le1.5`$ and its variance is at least $`2/3`$. Put $`Q=\sum W^2`$ through the current step. The inequality

```math
 \sqrt{1+z}\le1+z/2-z^2/32\qquad(-1\le z\le1.5)
```

follows by the second derivative bound. Thus $`\sqrt S\exp(Q/48)`$ is a nonnegative supermartingale starting at $`\sqrt2`$. Also $S$ is a martingale starting at two. Since $`S\ge1`$, the maximal inequalities and a union bound over the grid give, with probability tending to one,

```math
 \log S\le B,\qquad Q\le B,\qquad B=240\log L                    \tag{7}
```

throughout every procedure.

For a fixed $F$ at a fixed $y$ condition only on $F$ being entirely late. Every query in $F$ adds at least $`W/3>d/3`$ to $`\log S`$. Other queries still give fresh indicators with the original conditional law. For these steps with $`W\le1/2`$ use $`\log(1+WX)\ge WX-2W^2`$. On (7) there are at most $`4B`$ steps with $`W>1/2`$, each losing at most $B$ in the logarithm. Therefore if (7) holds and at least $`k/8`$ vertices of $F$ are queried, the sum of $WX$ on the small steps outside $F$ is at most

```math
 B+2B+4B^2-kd/24\le-kd/48
```

for large $n$. The selected steps are predictable given the history and the fixed edge. The conditional exponential moment of $`-\theta WX`$ there is at most $`\exp(\theta^2 W^2)`$ by Hoeffding's bound on an interval of length at most $`2.5W`$. Applying the exponential supermartingale on $`Q\le B`$ gives a probability at most $`\exp(-c(kd)^2/B)`$ for this negative deviation together with (7), with an absolute $`c>0`$. We have not conditioned the fresh indicators on (7).

Now $`kd\ge L^{0.51}`$, so this probability is smaller than every fixed inverse power of $n$. Multiplying by $`p^n`$ and summing over all $F$ and cuts costs only a polynomial factor, since $`mp^n\le M\sqrt n`$. Together with the unconditional probability of violating (7), this proves the exposure estimate.

## 4. Marking possible pivots

At a cut $y$ mark a late vertex if its rank is at most $h$. Conditional on the entire early set, the marks on the late vertices are independent with probability

```math
 q=(h-y)/(1-y)\ge L^{0.94}/n .
```

Call an edge live if all its ranks are at most $h$. With probability tending to one the number of live edges is at most $`n L^{-0.25}`$ since its expectation is $`mh^n\le M\sqrt n\le n L^{-0.475}`$.

For a late $F$ satisfying (2), the bound $`D_F\le k^2r/16`$ and the exposure estimate, at least $`k/4`$ unqueried active vertices $v$ have at least $`k/4`$ other unqueried active $u$ with $`|C_u\setminus C_v|\le r`$. Call those $v$ eligible. Eligibility at a cut uses only the early indicators and the query history at that cut. No condition is imposed on other cuts in the marking estimate. Except with probability $`\exp(-c kq)`$ at least $`kq/8`$ of them are marked by the binomial lower-tail bound. To sum this error, the expected number of late $F$ satisfying (2) at a fixed cut is at most

```math
 \frac1k\sum_F p^n d_F y^{n-1}
 \le \frac{C M^2}{k}.
```

Thus over the grid we pay only $`O(L^{0.17})`$ times $`\exp(-c L^{0.88})`$, which tends to zero. Throughout the proof $c,C$ denote positive absolute constants that may change.

It follows that with probability tending to one there is a cut and a late edge $F$ with at least $`kq/8`$ marked eligible vertices, while the live count is at most $`n L^{-0.25}`$. We will show that the probability tends to zero.

## 5. Conditioning on a witness and a late edge

At fixed $y$ count ordered pairs $`(E,F)`$ with the following properties.

* $`E\cap F=\{v\}`$ for an unqueried marked vertex $v$, all of $`E\setminus\{v\}`$ is early, and $F$ is late.
* At least $`k/4`$ unqueried vertices $`u\in F\setminus\{v\}`$ have an entirely early link $C_u$ disjoint from $F$ with $`|C_u\setminus E|\le r`$.
* The total live count is at most $`n L^{-0.25}`$.

Denote this count by $N_y$. The preceding conclusion implies $`N_y\ge kq/8`$ at some cut with high probability, using $`E=C_v\cup\{v\}`$ at each marked eligible vertex. Different pivots on the same $F$ give different $E$.

Fix $E$ and condition on a terminal query history at this cut. Every unqueried early indicator is still independent with probability $y$. All marks are still to be sampled. Write

```math
 X_E=y^{-j_E}\mathbf 1_{\{\text{all queried vertices of }E\text{ are early}\}},
 \qquad \mu(F)=Y_F/(mS).
```

Keep only $F$ meeting $E$ exactly once at an unqueried vertex $v$. The conditional probability of the first bullet for such a pair is

```math
 y^{n-1}p^n q X_E Y_F.                                            \tag{8}
```

If $`X_E=0`$ there is nothing to count. Otherwise, to analyze the other bullets, take $F$ with masses $`\mu(F)`$ and treat all missing mass and ineligible intersections as failure. We never divide by the mass of the retained choices.

Construct the following coupling.

1. Independently of this choice of $F$, form a base configuration with all of $E$ early. Keep every query answer fixed and sample the other unqueried vertices outside $E$ with independent early probability $y$.
2. For a retained $F$ with positive mass, overwrite every vertex of $F$ to be late, and mark the pivot $v$. Give all other late vertices independent marks of probability $q$. This preserves all query answers. It has exactly the law conditional on the history and the first bullet for the pair.

In the base configuration let $A$ consist of the unqueried late vertices $`u\notin E`$ for which there exists a hypergraph edge $`\{u\}\cup C`$ with $C$ entirely early and $`|C\setminus E|\le r`$. Here $`u\notin C`$. The set $A$ is defined before using $F$.

**Small $A$.** Suppose the second bullet holds after overwriting. Choose $`\lceil k/4\rceil`$ of its vertices $u$ using only $F$ and the overwritten configuration. Their links avoid $F$, so these links were entirely early in the base too. The discarded base indicators at these unqueried vertices of $`F\setminus E`$ are still independent, each late with probability $p$. Consequently, except with probability $`\exp(-ck)`$, at least $`k/16`$ of the chosen vertices belonged to $A$. This estimate is made before restricting the base size. For any fixed base with $`|A|\le n^2/L`$,

```math
 \sum_{F:\,|A\cap F|\ge k/16}\mu(F)
 \le \frac{16d|A|}{k}\le C L^{-0.37}.                            \tag{9}
```

This uses the degree bound at termination and independence of $F$ from the base.

**Large $A$.** For each $`u\in A`$ fix a witnessing set $C$ using the base alone. Discard $u$ if $F$ meets $`\{u\}\cup(C\setminus E)`$. Each unqueried vertex in this set costs at most $d$ in $`\mu`$-mass. A queried vertex of $`C\setminus E`$ was early, so its cost is zero. Therefore the mass of $F$ discarding at least half the candidates is at most

```math
 2(r+1)d=O(L^{-0.18}).                                           \tag{10}
```

For each remaining candidate, every vertex of its witnessing set stays early except possibly $v$, which is marked. Thus marking $u$ makes its edge live. The edges are distinct, since each had just one late vertex in the base. If $`|A|>n^2/L`$ and at least half remain, their independent marks have mean count at least $`n L^{-0.06}/2`$. The probability of the third bullet is then at most $`\exp(-c n L^{-0.06})`$ for large $n$. We used the degree bound before imposing any success condition on the marked configuration.

Combining the two cases, the sum with masses $`\mu(F)`$ of the conditional probabilities of the last two bullets given the first is $`O(L^{-0.18})`$, uniformly in the history. The small-set estimate uses that qualifying links avoid $F$. The large-set estimate allows a different choice of links, made without looking at $F$.

## 6. Summing over the witnesses

The product $`X_EY_F`$ is a nonnegative supermartingale through the queries. A query in just one of the two edges preserves its conditional expectation. A query in both makes the product zero. Since $X_E$ alone is a martingale and all query counts are bounded by the number of vertices,

```math
 \mathbb E[X_ES]\le2 .
```

Now sum (8) using $`Y_F=mS\mu(F)`$, the conditional bound and then this expectation. We get

```math
 \mathbb E N_y\le C m^2 y^{n-1}p^n q L^{-0.18}
 \le C M^2 q L^{-0.18}.
```

This estimate is uniform in the offset. Hence

```math
 \Pr\left(\exists y:\ N_y\ge kq/8\right)
 \le C L^{1.06}\frac{M^2}{k}L^{-0.18}
 = O(L^{-0.01}).
```

Here $q$ is the marking probability at the particular cut in each summand. This contradicts Section 4, proving (1).

## Scope and sources

OpenAI Codex developed this argument for Cinna Davis. It builds on the random order, the [earlier neighborhood argument](https://github.com/1337isnot1337/solved-conjectures/blob/6cf604f763a697e1dbca32693585e92652877cc3/research/erdos-901-property-b/CONTACTS.md) and [adaptive exposure](https://github.com/1337isnot1337/solved-conjectures/blob/6cf604f763a697e1dbca32693585e92652877cc3/research/erdos-901-property-b/PROOF.md). The pivotal-set integral, the change of pivot within the failing edge, the relative degree threshold and the conditional comparison in Section 5 are used together here. The proof is independent of the separate lower-bound constant argument.

The [source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943) and subsequent searches for improved bounds on unrestricted two-colorability found no earlier logarithmic gain. [Grill and Linzmayer](https://arxiv.org/pdf/2403.05674#page=3) discuss the general lower bound and improve finite cases. [Ferber and Shapira](https://arxiv.org/abs/1903.04968) count pairs meeting once. The priority search was bounded. This is an unrefereed written argument without Lean verification.
