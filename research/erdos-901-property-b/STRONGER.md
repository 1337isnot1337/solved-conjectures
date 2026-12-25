# A lower bound for Property B with logarithmic exponent arbitrarily close to one quarter

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate.** Let $m(n)$ be the least number of edges in a finite $n$-uniform hypergraph without a proper two-coloring. For every fixed $`0\lt\alpha\lt1/2`$ and all sufficiently large $n$ depending on $`\alpha`$,

```math
 m(n)>2^n\frac{\sqrt n}{(\log n)^{(1-\alpha)/2}} .
```

This gives every fixed exponent strictly above $`1/4`$. It leaves the endpoint and the asymptotic order open. The [companion argument](https://github.com/1337isnot1337/solved-conjectures/blob/f1431538d7f03b63f783b8cfa2024aaae660409b/research/erdos-901-property-b/LOG-GAIN.md) uses a grid point just before the minimum rank in a failing edge. Here we place the grid point using the probability of all its witness requirements together. The adaptive queries use a slightly lower threshold. We keep the individual requirements when we integrate over the remaining ranks.

## 1. Choosing the cut from the links

Suppose $H$ has no proper two-coloring and has $m$ edges. Write

```math
 L=\log n,\qquad M=m2^{-n}\le\sqrt n\,L^{-(1-\alpha)/2},
 \qquad k=\left\lceil\frac{n}{(\log L)^2}\right\rceil,\qquad
 r=nL^{-1/2}.
```

Use the random greedy order and the links from Section 1 of the companion. Put $`l=1/2-L/(4n)`$ and $`h=1/2+L/(4n)`$. For an edge $F$, condition on all ranks outside $F$. For each $`i\in F`$ let $b_i$ be the first time a link at $i$ is complete, clamped to $`[l,h]`$, taking $h$ if there is no link. Write $T_i$ for the rank of $i$. Except with probability $o(1)$, some all-negative $F$ satisfies

```math
 T_i\ge b_i\quad(i\in F),\qquad
 \min_{i\in F}T_i\le h-L^{1/2}/n .
```

Indeed the expected number of edges entirely below $l$ or entirely above $h$ is at most $`2M/\sqrt n`$. For a failing minimum in the top strip of width $`L^{1/2}/n`$ below $h$, the ordered pair estimate in that section costs at most $`4M^2 L^{1/2}/n=O(L^{\alpha-1/2})`$. A failing edge with minimum below $l$ requires an edge entirely below $l$.

As in the companion, put

```math
 P=\prod_{i\in F}(1-b_i),\qquad R=\frac1n\sum_{i\in F}(1-b_i)^n .
```

The bound (3) there gives $`\sum_F\mathbb E R=O(L^\alpha)`$ since the interval has length $`L/(2n)`$. The conditional probability of all $`T_i\ge b_i`$ is $P$. We can therefore discard $`P\lt L^{-1/2}R`$ at total cost $`O(L^{\alpha-1/2})`$.

Take a grid of spacing $`1/n`$ with an independent uniform offset in $`[0,1/n)`$. For each $F$ use the first grid point $y$ at or above $`y_*+1/n`$, where $`y_*=1-P^{1/n}`$. Set

```math
 p=1-y,\qquad p_0=p L^{1/(2n)},\qquad y_0=1-p_0 .
```

Then $`1/n\le y-y_*\le2/n`$, $`P\le C p^n`$ and $`0\le y-y_0=O(\log L/n)`$. Constants in the proof may depend on $`\alpha`$. We may also discard outcomes with some $`T_i\lt y_0`$. Conditional on all $`T_i\ge b_i`$, their probability is bounded by

```math
 \sum_{b_i\lt y_0}\left(1-\frac{p_0}{1-b_i}\right)
 \le \frac1n\sum_i\left(\frac{1-b_i}{p_0}\right)^n
 =\frac{R}{p_0^n}.
```

Here $`1-1/x\le\log x\le x^n/n`$ for $`x\ge1`$. Multiplying by $P$ and summing costs $`O(L^{\alpha-1/2})`$. The remaining minimum bound ensures $`y\le h-L^{1/2}/(2n)`$ for large $n$.

Use just the $`O(L)`$ grid points in $`[l,h-L^{1/2}/(2n)]`$. Call $F$ admissible at $y$ if this is its chosen point, $`P\ge L^{-1/2}R`$ and $`T_i\ge\max(b_i,y_0)`$ for every $`i\in F`$. The preceding estimates show that with probability tending to one there is an admissible edge. Given the outside ranks and the grid, admissibility at a fixed $y$ has probability at most $`C p^n`$.

At $y$ an active vertex of $F$ has a link entirely early, meaning all its ranks are at most $y$. Each admissible $F$ has at least $k$ active vertices. To see this, sort $b_i$ in increasing order and put $`a_i=n\log(1-b_i)`$ and $`\bar a=\log P`$. For $`b_i>y`$ we have $`a_i\le\bar a-1`$. If fewer than $k$ are active, the first $k$ terms must then satisfy

```math
 n-k\le\sum_{i\le k}(a_i-\bar a)
 \le k\log\frac{nR}{kP}=o(n)
```

by Jensen's inequality. This is impossible. We used $`l\le y\lt h`$ so clamping preserves activation at this cut.

## 2. Similar links and the adaptive queries

At each cut define $Z_F$ and $D_F$ by Section 2 of the companion, using the early set outside $F$ at $y$. Both depend only on the outside ranks for a fixed cut. The pivotal-vertex integral there and the conditional estimate $`C p^n`$ give

```math
 \mathbb E\sum_y\sum_{F\ \mathrm{admissible\ at}\ y} D_F
 \le C n^2 M^2
 =O(n^3 L^{-1+\alpha})=o(k^2 r).
```

Indeed the offset average contributes a factor $n$, and the integral bound is applied after dropping the choice of point and using $`y^n p^n\le4^{-n}`$. Thus with probability tending to one every admissible $F$ satisfies $`D_F\le k^2 r/16`$. Choose one early link $C_i$ per active vertex by a fixed rule using only the early set outside $F$. As in (5) of the companion, at least $`k/2`$ active vertices $v$ each have at least $`k/2`$ active vertices $u$ with $`|C_u\setminus C_v|\le r`$.

Choose constants

```math
 0\lt\gamma\lt\tfrac12-\alpha,\qquad
 0\lt\epsilon\lt\gamma,\qquad
 d=L^\gamma/n,\qquad J=\lfloor n L^{-\epsilon}\rfloor.
```

At each grid point run the query procedure of Section 3 of the companion using the test $`T_i>y_0`$ and probability $p_0$. For a history with $j_F$ queried vertices of $F$, write

```math
 Y_F=p_0^{-j_F}\mathbf 1_{\{\text{every queried vertex of }F\text{ has rank above }y_0\}},
 \qquad S=1+\frac1m\sum_F Y_F,\qquad \mu(F)=Y_F/(mS).
```

While an unqueried vertex has incident mass greater than $d$, query one by the fixed rule. Record also whether its rank is at most $y$. This extra bit plays no part in choosing the queries. Record no exact ranks.

### Stopping at the Jth query in an edge

We prove that with probability tending to one every admissible $F$ has $`j_F\lt J`$ at the end of its procedure. Restricting to admissible edges lets us pay for the estimate using a pair of edges with a common vertex.

Write $W$ for the mass of the queried vertex just before each query and put $`Q=\sum W^2`$, $`B=240\log L`$. The argument for (7) of the companion applies with $`p_0\in[0.4,0.6]`$. With probability tending to one, at all times over all cuts,

```math
 \log S\le B,\qquad Q\le B.                                      \tag{1}
```

Indeed $S$ is a martingale and $`\sqrt S\exp(Q/48)`$ a nonnegative supermartingale. The extra bit in the history is harmless since every new rank is fresh.

For each $F$, let $`\tau_F`$ be the time of query number $J in $F$, using the terminal time if this is never reached and recording whether the target was hit. These are stopping times in the same procedure, which continues normally past each hit. If an admissible $F$ hits the target, at least $`k-J\ge k/2`$ active vertices $v$ of $F$ are unqueried at $`\tau_F`$. Each gives a pair $`(E,F)`$ with $`E\cap F=\{v\}`$, $`E\setminus\{v\}`$ entirely early, and $F$ entirely above $y_0$. Count such pairs at a hit subject to (1) through $`\tau_F`$, retaining the unqueried intersection and dropping admissibility.

At any time write $`X_E=y^{-j_E}\mathbf 1_{\{\text{all queried vertices of }E\text{ are early}\}}`$. Conditional on a stopped history with the intersection unqueried, the probability of the two rank requirements is exactly

```math
 y^{n-1}p_0^n X_E(\tau_F)Y_F(\tau_F).
```

This uses independence of all unqueried ranks even after stopping. We bound the expectation of the weight on the counted histories in two parts.

**Large cumulative mass on $E$.** Put $`H_E=\sum W`$ over queries in $E$ through the current time, and $`a=Jd/100`$. The process $`X_ES\exp(H_E/2)`$ is a nonnegative supermartingale starting at two. Indeed at a query in $E$ the conditional mean multiplier of $`X_ES`$ is

```math
 1-W\left(1-\frac{y-y_0}{y p_0}\right)\le 1-W/2,
```

and elsewhere the mean multiplier is one. Also $`X_EY_F`$ is a nonnegative supermartingale for every pair, since a joint query gives mean multiplier $`(y-y_0)/(y p_0)\le1`$.

Let $`\sigma_E`$ be the first time $`H_E\ge a`$, again using the terminal time and a hit flag. On histories with $`H_E(\tau_F)\ge a`$ we have $`\sigma_E\le\tau_F`$ and the first threshold was hit. By nonnegativity we may bound the weight at $`\tau_F`$ on these histories by the weight at $`\sigma_E\vee\tau_F`$ on all histories where $`\sigma_E`$ hit. Optional sampling back to $`\sigma_E`$ bounds its expectation by that of $`X_EY_F`$ at $`\sigma_E`$ on that hit. All times are bounded by the finite vertex count. Now sum over $F$ at this common time. Since $`\sum_F Y_F\le mS`$, the total for each $E$ is at most $`2m e^{-a/2}`$.

**Small cumulative mass on $E$.** For the fixed pair use the law forcing all vertices in $`E\setminus\{v\}`$ early and all in $`F\setminus\{v\}`$ above $y_0$, independently, with $v$ unconstrained. On stopped histories avoiding $v$ the likelihood ratio is exactly $`X_EY_F`$. This follows by multiplying the ratios of the recorded outcomes at each query. We did not condition this law on avoiding $v$.

When the target is hit with $v$ unqueried, the $J$ queries in $F$ increase $`\log S`$ by at least $`Jd/3`$ in total. On $`H_E(\tau_F)\lt a`$ queries in $E$ with $`W\le1/2`$ lose at most $`2a`$ in total. On (1), at most $`4B`$ queries have $`W>1/2`$ and each loses at most $B$. At the remaining small steps outside $`E\cup F`$, write $`X=\mathbf 1_{\{T>y_0\}}/p_0-1`$ for the new observation at rank $T$. The log increment is at least $`WX-2W^2`$. As $`Jd\sim L^{\gamma-\epsilon}`$ grows faster than $`B^2`$, we must have

```math
 \sum_{\text{small steps outside }E\cup F} WX
 \le 3B+4B^2+2a-Jd/3\le -Jd/6 .
```

These steps are predictable and $X$ there is conditionally centered under the forced law. The exponential supermartingale with factors $`\exp(-\theta WX-\theta^2 W^2)`$ on just these steps, stopped at $`\tau_F`$, gives a probability at most $`\exp(-c(Jd)^2/B)`$ together with $`Q\le B`$. This uses the same bounded increment estimate as in the companion. None of the future restrictions were imposed on the increments.

Combining the estimates, multiplying the expected pair count by $`2/k`$, and summing over the grid gives a failure probability on (1) bounded by

```math
 \frac{C L M^2 L^{1/2}}{k}
 \left(e^{-Jd/200}+\exp\left(-c(Jd)^2/B\right)\right)=o(1).
```

Here $`y^{n-1}p_0^n\le C4^{-n}L^{1/2}`$, and the prefactor grows at most polynomially in $L$. This proves the assertion. We return to the common terminal history at each cut.

## 3. Counting marked vertices

Call a vertex marked here if its rank is at most $h$, and an edge live if all its vertices are marked. Put $`q=(h-y)/p\ge L^{1/2}/(2n)`$. With probability tending to one there are at most $`nL^{-1/4}`$ live edges by the first moment $`m h^n\le M\sqrt n`$.

Since $`J=o(k)`$, each admissible $F$ satisfying the two bounds in Section 2 has at least $`k/4`$ unqueried active vertices $v$, each with at least $`k/4`$ other unqueried active vertices $u$ with $`|C_u\setminus C_v|\le r`$. Conditional on outside ranks, grid and admissibility, the ranks in $F$ are independent uniforms on $`[\max(b_i,y_0),1]`$. All query choices are determined under this conditioning since they use only the test at $y_0$. In particular the indicated vertices are determined. Each of them is marked with probability at least $q$ since $`b_i\le y`$. Except with probability $`\exp(-c k q)`$, at least $`kq/8`$ are marked.

For each cut the expected number of admissible $F$ is at most $`C M^2/k`$. Indeed they have $`Z_F\ge k`$, their conditional probability is at most $`C p^n`$, and $`\mathbb E Z_F\le d_F y^{n-1}`$ where $d_F$ counts edges meeting $F$ once. Thus the marking error summed over the grid is $o(1)$. No live count bound was imposed in this conditioning.

Let $N_y$ count ordered pairs $`(E,F)`$ at this cut satisfying all the following requirements.

* $F$ is admissible, $`j_F\le J`$, and $`E\cap F=\{v\}`$ at an unqueried marked vertex $v$. All vertices of $`E\setminus\{v\}`$ are early.
* At least $`k/4`$ unqueried vertices $`u\in F\setminus\{v\}`$ have an early link $C_u$ disjoint from $F$ with $`|C_u\setminus E|\le r`$.
* There are at most $`nL^{-1/4}`$ live edges.

Taking $`E=C_v\cup\{v\}`$ at each marked choice shows that with probability tending to one $`N_y\ge kq/8`$ somewhere.

## 4. Conditioning on the two cuts

Fix the grid, $y$, an edge $E$ and a terminal history of queries at this cut. Write

```math
 X_E=y^{-j_E}\mathbf 1_{\{\text{every queried vertex of }E\text{ is early}\}}.
```

We can assume $`X_E>0`$. Keep only $F$ with $`Y_F>0`$, $`j_F\le J`$ and the required unqueried intersection $v$. The distribution of unqueried ranks is still independent uniform on $`[0,1]`$. Queried ranks are independent uniforms within their recorded intervals. This follows by following the fixed choices along the history.

Independently of the choice of $F$, make a base configuration by drawing the unqueried ranks in $E$ uniformly on $`[0,y]`$ and leaving all other conditional laws unchanged. For a retained $F$, first integrate only over ranks outside $F$ in this base. Requiring the unqueried members of $`E\setminus\{v\}`$ to be early costs the factor $`y^{n-1}X_E`$. The outside ranks determine the thresholds $b_i$ and the chosen point for $F$.

For these fixed outside ranks, the remaining probability of the first requirement is zero unless $y$ was chosen. When it was chosen, an unqueried vertex $i$ of $F$ contributes at most $`1-b_i`$. At $v$ the additional marking requirement gives the bound $`h-y_0\le C q(1-b_v)`$ since $`y-y_0=O(\log L/n)`$ and $`1-b_v\ge1/3`$. A queried member of $F$ contributes at most $`(1-b_i)/p`$. Indeed, in the interval $`(y_0,y]`$ success requires $`b_i\le y`$, when this bound is at least one. In $`(y,1]`$ the conditional probability is at most this same bound. Thus the product is at most

```math
 C q P p^{-j_F}
 \le C' q p^n Y_F,\qquad
 (p_0/p)^J=\exp\left(\frac{J\log L}{2n}\right)=1+o(1).             \tag{2}
```

We now specify which outside conditions can be retained after applying (2). The second requirement in Section 3 depends only on the history, $F$ and the outside ranks. For the last requirement use the necessary condition that there are at most $`n L^{-1/4}`$ edges which would be live even if we knew only that $v$ is marked and that queried members of $F$ in $`(y_0,y]`$ are early. In other words, count edges whose vertices outside $F$ are marked and whose vertices in $F$ are all in this indicated set. This condition also depends only on the history, $E,F$ and the outside ranks. Drop every other restriction on the outside ranks after (2).

Draw $F$ independently of the base with masses $`\mu(F)`$, treating all omitted mass and all rejected choices as contributing zero. We claim that the two retained outside conditions have combined mass, averaged over the base, at most

```math
 O\left(d n^2 L^{-1/2}/k+(r+1)d+\exp(-ck)+\exp(-cn)\right).     \tag{3}
```

To prove this, use the set $A$ of unqueried vertices $`u\notin E`$ whose base rank exceeds $y$ and which have an edge $`\{u\}\cup C`$ with $C$ entirely early and $`|C\setminus E|\le r`$. Here $`u\notin C`$. Use only early indicators to choose a witness for each such $u$.

If $`|A|\le n^2 L^{-1/2}`$ use the second requirement. When it holds, select $`\lceil k/4\rceil`$ of its vertices using only the history and outside ranks. Their links avoid $F$. The unused base ranks at the selected vertices are independent uniforms on $`[0,1]`$. Except with probability $`\exp(-ck)`$ at least $`k/16`$ of them are above $y$, hence in $A$. We make this estimate before restricting $`|A|`$. For each fixed small base set the mass of $F$ with $`|A\cap F|\ge k/16`$ is at most $`16d|A|/k`$ by the terminal degree bound.

If $`|A|>n^2 L^{-1/2}`$ discard each candidate $u$ for which $F$ contains $u$ or meets an unqueried vertex of its chosen $`C\setminus E`$. The mass discarding at least half is at most $`2(r+1)d`$ by averaging. For every remaining candidate, any member of its witness in $F$ is either $v$ or a queried member known to be early. If $u$ is marked, its edge therefore counts in the retained necessary condition. These edges are distinct since each has just one rank above $y$ in the base. Given the history, $F$ and the base early indicators, the remaining candidate ranks are independent uniforms on $`(y,1]`$. Their mean number of marks is at least $`q|A|/2\ge n/4`$. Hence the probability of the necessary condition is at most $`\exp(-cn)`$. This proves (3). In particular we did not condition the base marks on the choice of $y$ from the thresholds.

## 5. The sum over the grid

The process $`X_EY_F`$ is a nonnegative supermartingale. At a query in just one of the two edges the multiplier has conditional mean one. At a query in both the mean is

```math
 \frac{y-y_0}{y p_0}\le1
```

since $`y-y_0\le y(1-y_0)`$. Also $X_E$ is a martingale. The bounded query count gives $`\mathbb E[X_ES]\le2`$. Multiply (2) by $`y^{n-1}X_E`$, sum using $`Y_F=mS\mu(F)`$ and apply (3). We get

```math
 \mathbb E N_y\le C M^2 q L^{\gamma-1/2}(\log L)^2
```

because $`y^{n-1}p^n\le 4^{1-n}`$. Finally

```math
 \Pr\left(\exists y:\ N_y\ge kq/8\right)
 \le C L^{\alpha+\gamma-1/2}(\log L)^4=o(1).
```

This contradicts Section 3. The strict inequalities on $`\gamma`$ are possible for every fixed $`\alpha\lt1/2`$. The proof gives no uniform estimate as $`\alpha`$ approaches $`1/2`$.

OpenAI Codex developed this extension for Cinna Davis. It uses the greedy order of [Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2) and the arguments of the linked companion. This is an unrefereed partial result.
