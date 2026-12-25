# A degree bound with separate positive and negative families

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate.** On the same finite vertex set let $`\mathcal A,\mathcal B`$ be two families of $n$-element sets of sizes $a,b$. Let $`\Delta_B`$ be the largest number of members of $`\mathcal B`$ through a single vertex. Suppose every signing of the vertices has an all-positive member of $`\mathcal A`$ or an all-negative member of $`\mathcal B`$. For all sufficiently large $n$ we have

```math
 a\Delta_B\left(1+\log\left(1+\frac{ab}{n4^n}\right)\right)
 \ge 10^{-12}4^n.                                                 \tag{1}
```

Interchanging the signs gives the corresponding estimate with $`b\Delta_A`$. In particular, if a family with $m$ edges fails Property B and $`m\le 2^n\sqrt n`$, its maximum vertex degree satisfies $`m\Delta\gg 4^n`$. Hence for every fixed $D>0$, the additional assumption $`\Delta\le Dm/n`$ gives $`m\gg_D 2^n\sqrt n`$. This removes the iterated logarithm in the [general bound](https://github.com/1337isnot1337/solved-conjectures/blob/0b445174afdbe076f46cc546207b28c0e59e7453/research/erdos-901-property-b/CAPPED.md) under a degree hypothesis. The unrestricted order remains open.

Here the families can differ arbitrarily. The proof uses a logarithmic potential when the number of early positive edges might be much larger than $n$. That allows the same argument to treat both small and large products $ab$.

## 1. The first witness and the choice of a cut

Suppose (1) fails. In particular $`a\Delta_B\lt 10^{-12}4^n`$. Both families are nonempty. Give the vertices independent uniform ranks on $`[0,1]`$. As in [Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2), in increasing order give a vertex the positive sign unless it would complete a positive edge from $`\mathcal A`$. An all-negative $`F\in\mathcal B`$ must appear. At every vertex $`i\in F`$ there is a witness $`E\in\mathcal A`$ meeting $F$ just at $i$ and with its other vertices earlier.

Let $`l=1/3`$. The number of ordered pairs $`(E,F)`$ meeting in one vertex is at most $`na\Delta_B`$. Use the witness at the first vertex of $F$. The probability of a failing minimum below $l$ is at most

```math
 na\Delta_B \int_0^l y^{n-1}(1-y)^{n-1}\,dy
 \le na\Delta_B(2/9)^{n-1}=o(1).
```

For fixed $F$ condition on its outside ranks. For $`i\in F`$ let $b_i$ be the first time the other vertices of any possible witness at $i$ have all appeared, raised to $l$ if earlier. The signs of those vertices are ignored. Put $`b_i=1`$ if there is no possible witness. We need only consider edges with all $`b_i\lt1`$. A failure with minimum at least $l$ requires $`T_i\ge b_i`$ for all its vertex ranks $T_i$, a condition of probability $`P=\prod_i(1-b_i)`$ given the outside ranks.

Order the thresholds increasingly and put $`u_i=n\log(1-b_i)`$. Their transformed values have average $`\log P`$. Since $`\sum_{i=1}^n\log(n/i)\le n`$, there exists an index $k$ with

```math
 u_k\ge \log P+4\log(n/k)-4.
```

Choose the first such $k$ by outside ranks alone. Use the coordinate $`t=-n\log(1-y)`$ for a rank cut $y$. Choose a unit grid in $t$ with independent uniform offset in $`[0,1)`$. Use the first grid point at or above $`-n\log(1-b_k)`$, writing $y$ for its cut and $`p=1-y`$. It follows that

```math
 P\le e^5(k/n)^4 p^n.                                             \tag{2}
```

At least $k$ members of $F$ have a witness whose other vertices are early, meaning of rank at most $y$. Call these members active. All of this uses only the outside ranks and the grid.

## 2. Discarded cases

Define $`h=1-(10^{-6}/b)^{1/n}`$. By (2), discarding the choices $`y\ge h`$ costs at most $`e^5 b(1-h)^n=e^5 10^{-6}`$ in total probability. This also handles the case $`h\le l`$, when all choices are discarded.

To discard $`k\lt32`$, use (2) and the existence of at least one active vertex. At a fixed cut, the sum over $F$ of the expected numbers of active vertices is at most $`na\Delta_B y^{n-1}`$. All summands are nonnegative, so Tonelli’s theorem allows us to average over the entire shifted grid with measure $`dt=n\,dy/(1-y)`$. The total cost is at most

```math
 e^5(32/n)^4 n^2 a\Delta_B\int_l^1 y^{n-1}(1-y)^{n-1}\,dy
 =O(n^{-2}).
```

Let $U$ count the edges of $`\mathcal A`$ all of whose members are early. At the cut $h$ its expectation is $`a h^n\le10^6 ab/4^n`$, by $`h(1-h)\le1/4`$. Put

```math
 T=n+10^{10}ab/4^n.
```

By Markov's inequality, except with probability at most $`2\cdot10^{-4}`$, at every cut below $h$ we have $`U\le T/2`$. In particular at most $`T/2`$ early edges avoid $F$, a necessary condition on outside ranks only. The preceding bounds imply that with probability greater than $`1/2`$ some $F$ satisfies all the rank requirements at its chosen cut in $`[l,h)`$ with $`k\ge32`$ and this outside condition.

## 3. Redrawing the ranks on a candidate edge

At a fixed grid cut, integrate over ranks on $F$, using (2) and retaining the outside conditions. In a fresh ordinary sample of the ranks on $F$, at least $`k/8`$ active vertices will be early with probability at least $`1/2`$. Indeed, choose $k$ of them by outside ranks alone. Their number of early ranks has mean at least $`k/3`$ and variance at most $`k/4`$, so Chebyshev's inequality suffices for $`k\ge32`$.

In the resulting ordinary sample let $m_x$ count early edges of $`\mathcal A`$ containing $x$. The selected early witnesses meet $F$ at distinct singleton contacts. On a successful redraw we have

```math
 U\ge k/8,\qquad U-m_x\ge k/16\quad(x\in F),\qquad
 \sum_{x\in F}m_x\ge\max(k/8,U-T/2).
```

Only the last inequality uses the bound on early edges disjoint from $F$. The ordinary sample law is common to all the choices of $F$ since it simply replaces independent ranks with independent ranks of the same law.

For real $`u\ge0`$ put

```math
 \Phi(u)=\frac{u^2}{n+u}
   +u\log\left(1+\frac{\min(u,T)}n\right).
```

For $`U>0`$ define

```math
 G_x=\Phi(U)-\Phi(U-m_x)-\frac{m_x}U\Phi(U),\qquad
 G=\sum_x G_x .
```

Take zero at $`U=0`$. Each part of $`\Phi`$ contributes a nonnegative amount because its ratio to $u$ is nondecreasing. We claim that on a successful redraw,

```math
 \sum_{x\in F}G_x\ge k^2/(512n).                                  \tag{3}
```

When $`U\le T`$, the logarithmic part contributes at least

```math
 (U-m_x)\log\frac{n+U}{n+U-m_x}
 \ge \frac{m_x(U-m_x)}{n+U}.
```

If some $`x\in F`$ has $`m_x\ge U/2`$, use $`U-m_x\ge k/16`$ there. Otherwise use $`U-m_x\ge U/2`$ throughout and sum $`m_x`$ over $F$. In both cases $`U/(n+U)\ge k/(9n)`$ gives (3).

When $`U>T`$, the rational part alone gives

```math
 \sum_{x\in F}G_x
 \ge\sum_{x\in F}\frac{n m_x(U-m_x)}{(n+U)(n+U-m_x)}
 \ge\frac{nU}{2(n+U)}\frac{k}{16n+k}\ge k/68 ,
```

since $`U>T\ge n`$ and $`k\le n`$. This proves (3).

## 4. The integral

In any ordinary sample, summing (3) over eligible choices of $F$ and using $`(k/n)^4\le(k/n)^2`$ gives

```math
 \sum_{F\text{ with successful redraw}} (k(F)/n)^4
 \le\frac{512\Delta_B}{n}G .
```

This is a pointwise inequality. Each vertex occurs in at most $`\Delta_B`$ summands and the same early family from $`\mathcal A`$ defines $G$ for all $F$. By (2) and the factor two for the redraw, the probability to be bounded at this cut is at most

```math
 1024 e^5 p^n \frac{\Delta_B}{n}\,\mathbb E G .
```

For $`f(y)=\mathbb E\Phi(U)`$, differentiating the product measure of the early set one coordinate at a time gives

```math
 y f'(y)-n f(y)=\mathbb E G .
```

Indeed the loss upon deleting a present vertex is $`\Phi(U)-\Phi(U-m_x)`$, and $`\sum_x m_x=nU`$. The expectation is a polynomial in $y$ even with the truncation in $`\Phi`$. Since $`f(y)\le a y^n(1+\log(1+T/n))`$,

```math
 \int_l^1 y^{-n}\mathbb E G\,\frac{dy}{y}
 \le a(1+\log(1+T/n)).
```

Average the cut bound in the variable $t$ and use $`y^{n+1}p^{n-1}\le4^{1-n}`$. The resulting total is at most

```math
 4096 e^5 a\Delta_B 4^{-n}(1+\log(1+T/n)).
```

This is less than $`1/2`$ under the assumed failure of (1), since $`1+\log(2+10^{10}z)\le25(1+\log(1+z))`$ for $`z\ge0`$. The contradiction proves the result.

The proof is a development of [the capped second moment method](https://github.com/1337isnot1337/solved-conjectures/blob/0b445174afdbe076f46cc546207b28c0e59e7453/research/erdos-901-property-b/CAPPED.md). OpenAI Codex developed it for Cinna Davis.
