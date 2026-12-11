# A power saving for modular linear hashing in small prime universes

**Partial theorem.** This is an author-checked argument for [Zamir's modular linear hashing problem](https://arxiv.org/pdf/2608.23502v2#page=16). It is unrefereed and has no independent review or Lean verification. See the [source and audit notes](audit.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1536).

## 1. Result

Let $`p`$ be prime, $`A\subseteq\mathbb F_p`$, $`n=|A|`$ and $`2\le n\lt p`$. For $`1\le L\le p`$ and $`d\ne0`$ put
```math
 R_L(d)=\max_{x\in\mathbb F_p}
 \big|A\cap\{x+id:0\le i\lt L\}\big|.
```
Write $`\log`$ for the natural logarithm. All implicit constants are absolute.

**Theorem 1.** For $`L=\lceil p/n\rceil`$ and a uniform nonzero step $`d`$,
```math
 \mathbb E R_L(d) \ll (p\log(2n))^{2/9}.
 \tag{1}
```
The same upper bound holds for the expected maximum load when the keys in $`A`$ are mapped to $`n`$ bins by
```math
 a\longmapsto ((ua+v)\bmod p)\bmod n
```
with independent uniform $`u,v\in\mathbb F_p`$ and least nonnegative representatives.

Consequently, for each fixed $`\epsilon>0`$, the expected maximum load is $`O(n^{1/3-2\epsilon/9}(\log(2n))^{2/9})`$ for $`n\lt p\le n^{3/2-\epsilon}`$. This saves a power relative to [Knudsen's cube-root bound](https://arxiv.org/abs/1706.02783) in this range. The elementary cap $`L`$ can be stronger for smaller primes. For example, when $`p`$ is comparable to $`n^{4/3}`$ the exponent in (1) is $`8/27`$, before the logarithm.

This does not settle whether the worst-case expectation over **all** primes grows at least as a fixed positive power of $`n`$. No claim about multiply-shift hashing is made.

**Theorem 2.** If $`64\le K\le \sqrt p`$ and $`A`$ contains a full $`K`$-term progression of every nonzero step, then
```math
 n\gg\min\left\{
 \frac{p^{1/2}K^{5/4}}{(\log(2K))^{1/2}},
 \frac{p^{3/5}K^{4/5}}{(\log(2K))^{2/5}}
 \right\}.
 \tag{2}
```
In particular $`K=\lfloor p^{1/4}\rfloor`$ gives $`n\gg p^{4/5}/(\log p)^{2/5}`$ for large $`p`$. This is a bounded-length result in a prime cyclic group. The integer problem in [Green and Ruzsa](https://arxiv.org/abs/1712.02108) has different parameters.

## 2. Counting directions with many hits

Both results follow from one estimate. We use the dense arithmetic Kakeya formulation of [Zamir, Section 3](https://arxiv.org/pdf/2608.23502v2#page=7).

**Proposition.** Suppose $`64\le K\le\min(n,L)`$, $`KL\le 2p`$ and $`M`$ distinct nonzero steps satisfy $`R_L(d)\ge K`$. Then
```math
 M^3 K^9\ll n^4 L^4 (M+nL)(\log(2K))^2.
 \tag{3}
```
For each of the $`M`$ steps choose a witnessing progression $`P_d`$ with initial point $`x_d`$ and exactly $`K`$ selected points $`C_d\subseteq P_d\cap A`$. The selected indices may be arbitrary. Put
```math
 D(a)=\#\{d:a\in C_d\}.
```
Assume $`M>0`$. We will count ordered pairs of selected points for which a third selected point is an affine combination with a small rational coefficient. First we give an upper bound on their abundance in heavily used parts of $`A`$.

### 2.1. A common-neighbor estimate

For $`\lambda\in\mathbb F_p\setminus\{0,1\}`$ let $`G_\lambda\subseteq A\times A`$ consist of the pairs $`(a,b)`$ with
```math
 (1-\lambda)a+\lambda b\in A.
```
Let $`g_\lambda(a)`$ be the number of $`b`$ joined to $`a`$. We claim
```math
 \sum_{a\in A}D(a)g_\lambda(a)
 \le n\sqrt{M K(M+2Ln)}.
 \tag{4}
```
For each $`d,b`$ let $`U(d,b)`$ count the corresponding first endpoints in $`C_d`$. The left side is $`\sum_{d,b}U(d,b)`$. In the sum of squares, pairs of equal first endpoints contribute at most $`MKn`$.

For distinct first endpoints $`a,a'`$ we have $`a-a'=hd`$ with $`0\lt |h|\lt L`$. The two images in $`A`$ have difference $`(1-\lambda)hd`$. Their ordered pair determines $`b`$ once the two first endpoints are fixed, since $`\lambda\ne0`$. For fixed $`d,h`$ there are at most $`K`$ choices of the first-endpoint pair. If $`r(z)`$ counts ordered pairs of elements of $`A`$ with difference $`z`$, the remaining contribution is at most
```math
 K\sum_{0\lt |h|\lt L}\sum_d r((1-\lambda)hd)
 \le 2KLn^2.
```
Here every fixed $`h`$ gives distinct differences as $`d`$ varies, since $`L\le p`$ and $`\lambda\ne1`$. Cauchy–Schwarz over the $`Mn`$ choices of $`d,b`$ proves (4).

### 2.2. Extracting many distinct pairs

Let $`A_*=\{a:D(a)\ge MK/(4n)\}`$. At most $`MK/4`$ of the selected incidences lie outside $`A_*`$. Keep the set $`\mathcal D`$ of steps for which $`C_d^*=C_d\cap A_*`$ has size at least $`K/2`$. Thus $`|\mathcal D|\ge M/2`$.

Let $`\mathcal T`$ consist of the integers in $`[K/16,K/8]`$. It has at least $`K/32`$ members, all nonzero modulo $`p`$. For each $`d\in\mathcal D`$ and $`t\in\mathcal T`$ group the indices of $`C_d^*`$ by their residue $`r`$ modulo $`t`$. Write $`m_{d,t,r}`$ for the size of the class. At most $`2t\le K/4`$ points are in classes of size at most two. In each larger class any ordered pair of distinct points $`a,b`$ admits a third point $`c`$ in the same class. In terms of their indices $`i_a,i_b,i_c`$,
```math
 c=(1-\lambda)a+\lambda b,\qquad
 \lambda=\frac{(i_c-i_a)/t}{(i_b-i_a)/t}.
```
Let $`h=(i_b-i_a)/t`$, $`j=(i_c-i_a)/t`$ and keep the ordered integer label $`(h,j)`$, fixing one third point for each ordered pair in a class. These labels belong to
```math
 \mathcal H=\{(h,j)\in\mathbb Z^2: 1\le |h|,|j|\le16L/K,\ h\ne j\}.
```
Each label determines a valid $`\lambda=j/h`$ since $`32L/K\lt p`$. The number of labels is $`O((L/K)^2)`$.

We will count distinct labeled pairs $`(a,b,h,j)`$ with $`a\in A_*`$ and $`(a,b)\in G_{j/h}`$. The overlap argument adapts the multiplier idea of [Knudsen, Lemma 1](https://arxiv.org/pdf/1706.02783#page=2). We use all multipliers in $`\mathcal T`$ and count the overlap using their greatest common divisors.

Group the contributions by $`s=td`$. For fixed $`s`$ and $`t`$ there is at most one contributing $`d`$. Give the class $`(d,t,r)`$ weight denominator $`w_{d,t,r}`$ equal to one plus the number of other multipliers $`t'`$ in this group whose **whole** progression $`P_{s/t'}`$ meets that class of $`P_d`$. Only multipliers with $`s/t'\in\mathcal D`$ are used.

For fixed $`s,t,t'`$ with $`t\ne t'`$, at most $`\gcd(t,t')`$ classes modulo $`t`$ on the first progression can be met. In fact, subtracting two coincidences with respective index differences $`\Delta i,\Delta j`$ gives
```math
 t'\Delta i=t\Delta j\pmod p.
```
The absolute value of the difference of the two sides as integers is at most $`(t+t')(L-1)\lt p`$ by $`KL\le2p`$ and $`t,t'\le K/8`$. Thus equality holds over the integers. All first indices of coincidences are congruent modulo $`t/\gcd(t,t')`$, as claimed.

For each $`t,t'`$ at most $`M`$ values of $`s`$ can contribute. Hence
```math
 \sum_{d,t,r} w_{d,t,r}
 \le M\left(\sum_{t\in\mathcal T}t+
 \sum_{t,t'\in\mathcal T}\gcd(t,t')\right)
 \ll M K^2\log(2K).
```
Indeed the double sum is at most $`\sum_{j\le K} j\lfloor K/j\rfloor^2`$ by summing common divisors.

Sum over the classes with $`m=m_{d,t,r}\ge3`$ only. There $`\sum m\gg MK^2`$. By Cauchy–Schwarz,
```math
 \sum_{m\ge3}\frac{m(m-1)}{w_{d,t,r}}
 \ge\frac{2}{3}\frac{(\sum_{m\ge3}m)^2}{\sum_{d,t,r}w_{d,t,r}}
 \gg\frac{M K^2}{\log(2K)}.
```
For fixed $`s`$, if the same ordered pair is counted by $`v`$ multipliers, each of those weight denominators is at least $`v`$. The pair lies in at most one class per multiplier, since the progression has no repeated points. Its total contribution for this $`s`$ is at most one.

Finally $`b-a=hs`$. For each **labeled** ordered pair the nonzero $`h`$ determines $`s`$. The weight cannot occur in two different groups. We have therefore found
```math
 \gg \frac{M K^2}{\log(2K)}
 \tag{5}
```
distinct labeled pairs. Keeping the label is essential here. If we retained only the field ratio, the same pair could recur at many steps $`s`$.

### 2.3. Combining the estimates

Each labeled pair from (5) contributes at least $`MK/(4n)`$ to the sum of the left sides of (4) over the integer labels in $`\mathcal H`$, using $`\lambda=j/h`$. Even if the same ratio occurs for several labels, each label has its own term. Consequently
```math
 \frac{M^2 K^3}{n\log(2K)}
 \ll \left(\frac{L}{K}\right)^2 n\sqrt{M K(M+2Ln)}.
```
Squaring and cancelling gives (3).

## 3. Consequences

For Theorem 1 we have $`p\le nL\lt2p`$ and $`K\le n`$, so $`KL\le2p`$. Let $`M`$ count all nonzero steps with $`R_L(d)\ge K`$. Equation (3) and $`p-1\ge p/2`$ give
```math
 \Pr(R_L(d)\ge K)
 \ll \left(\frac{p^2(\log(2n))^2}{K^9}\right)^{1/3}.
```
This holds for $`K\ge64`$, with a zero left side if $`K\gt\min(n,L)`$. Set $`B=(p\log(2n))^{2/9}`$. The tail up to $`\max(64,B)`$ contributes $`O(B)`$ to the expectation. Above that threshold sum $`(B/K)^3`$ to get another $`O(B)`$, proving (1).

For $`u\ne0`$, the values of $`ua+v`$ in one bin are contained in an ordinary progression of step $`n`$ and length at most $`L`$. Taking inverse images produces a progression of step $`n/u`$, uniform among nonzero steps when $`u`$ is uniform there. This controls all bins by the same $`R_L(n/u)`$. The event $`u=0`$ adds only $`n/p`$ to the expectation. Substitution of $`p\le n^{3/2-\epsilon}`$ gives the stated range.

For Theorem 2 use $`M=p-1`$ and $`L=K`$ in (3). Its hypotheses hold since $`n\ge K`$ and $`K^2\le p`$. It gives
```math
 p^3 K^5\ll n^4(p+nK)(\log(2K))^2.
```
Using the larger of $`p`$ and $`nK`$ on the right gives (2). At $`K=\lfloor p^{1/4}\rfloor`$ the two powers of $`p`$ are $`13/16`$ and $`4/5`$, which gives the announced bound.
