# Long dense intervals and the lengths needed in Erdős's consecutive-sum problem

An increasing list of positive integers is **valid** if none of its terms equals the sum of two or more consecutive terms. Positivity forces any such summands to precede the term they represent. [Erdős, pp. 42–43, condition (19)](https://hrj.episciences.org/125/pdf#page=9) asks whether every infinite valid list has lower natural density zero, and even whether its logarithmic density must vanish. See [problem 839](https://www.erdosproblems.com/839) and [the source and scope note](geometric-sources.md).

Here are two obstructions to proving such a conclusion by local arguments. All logarithms are natural unless a base is given.

**Theorem 1.** There is an infinite valid list $A$ with upper Banach logarithmic density at least $`1/(8\log 2)`$. More precisely, for an absolute $c>0$ and arbitrarily large $X$, **every** interval $`J\subseteq[X,cX\log X]`$ of length at least $`(\log X)^7`$ satisfies

```math
 \#(A\cap J)\ \ge\ (1/8-o(1))\,|J|.
```

Here $`|J|`$ denotes length and the error is uniform. The constructed list has ordinary logarithmic density zero.

**Theorem 2.** Fix $C>0$ and a finite set $`E\subseteq[0,1/2]`$. There is one increasing list $A$ of **positive lower natural density** such that no member $n$ is a sum of $r\ge2$ consecutive terms with

```math
 n^\theta(\log n)^{-C}\ \le\ r\ \le\ n^\theta(\log n)^C
 \qquad\text{for any }\theta\in E.
```

Taking $`E=\{0\}`$ allows comparison with **every** length through $`(\log n)^C`$. One may include $`1/2`$ at the same time. Lengths beyond $`\sqrt{2n}`$ are automatically impossible. The density can depend on $C$ and $E$. Section 5 permits the ranges to move from interval to interval.

Theorem 1 allows the interval of high density to move far from the origin. Theorem 2 restricts the lengths. Neither theorem settles either original question.

## 1. Choosing the scale of a geometric progression

Write $`\|x\|`$ for distance to the nearest integer. Let $`R=2^K`$ tend to infinity and put

```math
 N=\lceil R(\log R)^3\rceil,\qquad \eta=1/\log R .
```

For a fixed integer $q\ge1$ we need $X,Q$ such that

```math
 4+\eta\ \le\ \frac X{qQ}\ \le\ 4+2\eta,\qquad
 \|Q\log p\|\le 1/N\quad(p\le R\text{ prime}).
 \qquad (1)
```

Then for positive integers $r\le R$,

```math
 R\|Q\log r\|\le \frac{R\log R}{N\log 2}=o(\eta).
 \qquad (2)
```

We give two ways to arrange (1). We use the elementary estimates $`\sum_{p\le R}\log p=O(R)`$ and $`\pi(R)=O(R/\log R)`$. Indeed, the product of the primes in $`(m,2m]`$ divides $`\binom{2m}{m}`$. Bound this coefficient by $`4^m`$, sum over dyadic intervals and split the prime count at $`\sqrt R`$.

**Choice A, for Theorem 1.** Take $q=1$. For $`M=\lceil e^R\rceil`$, apply the pigeonhole principle to the vectors

```math
 \big(\{jM\log p\}\big)_{p\le R}
 \qquad (0\le j\le N^{\pi(R)},\ p\text{ prime})
```

in boxes of side $`1/N`$. The difference of two indices gives $`1\le h\le N^{\pi(R)}`$ with $Q=hM$ satisfying the prime conditions. Take $`X=\lceil(4+\eta)Q\rceil`$. Then (1) holds for all large $R$ and

```math
 R\le \log X\ll R.
 \qquad (3)
```

**Choice B, for Theorem 2.** We can prescribe any sufficiently large $X$ for fixed $q$ and take

```math
 R=2^{\lfloor\frac14\log_2\log X\rfloor}.
 \qquad (4)
```

Average over the real interval for $Q$ in (1), of length $`\gg_q \eta X`$. Put $`m=\lceil 10\log R\rceil`$ and use the trigonometric polynomial

```math
 F(t)=\left|\frac1N\sum_{\nu=1}^{N}e^{2\pi i\nu t}\right|^{2m}.
```

Its Fourier coefficients are nonnegative, sum to one and have support in $`[-mN,mN]`$. Its constant coefficient $a$ is at least $`1/(mN+1)`$ by Cauchy–Schwarz on the distribution of a sum of $m$ independent uniform integers in $`[1,N]`$. If $`\|t\|\ge1/N`$, the geometric series bound $`1/(2N\|t\|)`$ gives $`F(t)\le4^{-m}`$.

For any subset $S$ of the primes up to $R$, the mean of $`\prod_{p\in S}F(Q\log p)`$ on the indicated interval is

```math
 a^{\#S}+O_q(X^{-1/2}).
 \qquad (5)
```

Indeed, by unique factorization the only zero frequency comes from all zero indices. Each nonzero frequency is $`\log(u/v)`$ for distinct positive integers at most $`\exp(O(mNR))=X^{o(1)}`$ by (4). Its absolute value is at least $`1/\max(u,v)`$, so integration gives the stated error, using the coefficient sum. Also $`a^{\pi(R)}\ge X^{-o(1)}`$.

If (1) failed everywhere, the full product at each point would be bounded by $`4^{-m}`$ times the sum of the products omitting one prime. Integrating and using (5) gives a contradiction since $`4^{-m}\pi(R)/a=o(1)`$. This proves Choice B.


## 2. A phase test for consecutive sums

Suppose (1) holds with $`R^3/X=o(\eta)`$, as in either choice. Put $`M_s=2^sX`$, $`Q_s=2^sQ`$, $`I_s=[M_s,2M_s)`$ for $`0\le s\lt K`$. Fix a residue $b$ modulo $q$ for the whole interval $`[X,RX)`$. In $I_s$ use the geometric progression

```math
 y_i=X\exp((i+1/2)/Q_s),\qquad i\in\mathbb Z,
 \qquad M_s+q\le y_i<2M_s-q.
```

Write $P_j$ for the sum of its first $j$ displayed points, starting with $P_0=0$. Round $P_j$ to a nearest integer congruent to $jb$ modulo $q$, obtaining $P'_j$. Use the successive differences of $P'_j$ as the list $D_s$.

Each term belongs to the class $b$ and differs from its real counterpart by at most $q$. Since the real spacing is at least $`M_s/Q_s=X/Q>4q`$, the integers increase strictly and stay in $I_s$. Crucially, every sum of consecutive terms also differs from its real counterpart by at most $q$, regardless of its length. For every subinterval $J$ of $I_s$ we have

```math
 \#(D_s\cap J)=Q_s\int_J\frac{du}{u}+O(1).
 \qquad (6)
```

This follows by counting the half-integer indices. The two trimmed margins and all rounding at the endpoints of $J$ affect only a bounded number of points.

**Separation.** No sum of at least two consecutive terms of $D_s$ belongs to any $D_t$.

Indeed, suppose such a sum equals $n\in D_t$. Necessarily $t>s$ and the length $r$ is at most $R$. Let $S$ be the corresponding sum of the $y_i$, starting at index $i$. By centering the $r$ exponents at their mean, the linear terms in the exponential expansion cancel, so

```math
 \log(S/X)=\log r + (i+r/2)/Q_s+O(r^2/Q_s^2).
```

The phase $`Q_t\log(S/X)`$ is within $`o(\eta)`$ of an integer. In fact, $`2^{t-s}(i+r/2)`$ is integral, (2) controls $`Q_t\log r`$ and $`Q_t r^2/Q_s^2\ll_q R^3/X`$. But $n$ itself came from a real point $z$ at which $`Q_t\log(z/X)`$ is a half-integer. We have $`|S-n|,|z-n|\le q`$. Hence

```math
 \tfrac12-o(\eta)
 \le Q_t|\log(S/z)|
 \le \frac{2qQ_t}{M_t-q}
 \le \frac{2}{4+\eta}+O_q(X^{-1}).
```

This is impossible for large $R$ since the right side is below $1/2$ by a fixed positive multiple of $\eta$.

## 3. Deletions at joins

We will append points from $`[X,RX)`$ to an earlier list $F$ lying below $X$. For each possible target integer $n$ we may specify the lengths $r\ge2$ that are prohibited. Process $D_0,\ldots,D_{K-1}$ in this order. Before appending a list, delete each point that is already a prohibited sum in the retained list so far. Write $d_t$ for the number deleted from $D_t$. No two terms in $I_t$ can sum to a point there. If a prohibited sum for $I_t$ uses exactly one term from $I_t$, it must end with the **first** term appended there.

To cover that last possibility without changing the first term repeatedly, use the following rule. After the initial deletions, if a first point $u$ remains, **keep it** and discard every other remaining point in $D_t$ equal to $u$ plus a nonempty suffix sum of the earlier retained list, even if its length was not prohibited. This cannot discard $u$. We use a bound $Z$ at each step for the combined cost of

* initial deletions from prohibited sums wholly in $F$ or starting in $F$ and ending in a preceding $I_j$,
* the supplementary suffix rule just described.

Then

```math
 d_t\ \le\ Z+\sum_{0\le j\lt t}4^{t+1-j}(1+d_j),
 \qquad
 \sum_{0\le t\lt K}d_t\ \le\ (Z+1)20^K.
 \qquad (7)
```

To see this, a remaining cause of initial deletion must start in a preceding $I_j$. Any such sum uses at most $`2^{t+1-j}`$ terms. If it leaves $I_j$, specify the positive numbers of terms taken through the end of the retained part of $I_j$ and after that end. If it stays in $I_j$, it must skip a deleted point by Section 2. Specify such a point and the positive numbers of retained terms on its two sides. Each pair of counts specifies at most one sum. This proves the recursion. Now $`u_t=(1+d_t)4^{-t}`$ satisfies $`u_t\le Z+1+4\sum_{j\lt t}u_j`$, so $`u_t\le(Z+1)5^t`$. Summation gives (7). This argument also handles empty lists.

## 4. One valid list with positive Banach logarithmic density

Start with the empty list. Given a valid prefix $F$, choose $R$ a sufficiently large power of two with $`R>1+\sum_{a\in F}a`$. Apply Choice A. Prohibit all lengths at least two. The list $F$ has total below $X$ and size at most $R$. A sum starting in $F$ that reaches a new interval uses a suffix of $F$ and at most $R$ new terms. The supplementary suffix rule at any step costs at most $`\#F+R`$, since any relevant suffix starting in the new stage has at most $R$ terms. Thus $`Z=R^2+2R`$ suffices. By (7), the number of deletions is

```math
 O(R^{2+\log_2 20})=o(R^7).
```

Repeat indefinitely. Every prohibited relation would occur in some finite prefix. Combining (6) over the dyadic intervals and using $`Q_s/u\ge Q/(2X)=1/8-o(1)`$ throughout each gives the uniform assertion of Theorem 1 by (3). The total endpoint error over any one stage is $O(K)$.

Before deletions, the reciprocal mass in $I_s$ is

```math
 Q_s\int_{M_s}^{2M_s}\frac{du}{u^2}+O(1/M_s)
 =\frac{Q}{2X}+O(1/M_s)
```

by partial summation of (6). The total effect of deletions on this mass is $o(1)$ over the whole stage. Consequently

```math
 \frac1{\log R}\sum_{\substack{a\in A\\ X\le a\lt RX}}\frac1a
 \ \longrightarrow\ \frac1{8\log 2}.
```

This bounds the [upper Banach logarithmic density, Definition 2.9](https://arxiv.org/pdf/1503.03810#page=7) from below, by the existence of the limit of the supremum over starting integers for a prescribed ratio. In contrast, by the end of this stage the total reciprocal sum from the origin is $O(\log R)$, since even the old list has at most $R$ terms. For all cutoffs from $X$ until the start of the next stage the normalizing logarithm is at least $R$. This proves ordinary logarithmic density zero.


## 5. Avoiding several ranges of lengths with positive lower density

Here is the more general assertion used for Theorem 2. Partition a tail of the positive axis into consecutive intervals $`[X,Y)`$ by starting with a sufficiently large integer, taking $R$ as in (4), putting $Y=RX$ and using $Y$ as the next $X$. Write $L=\log X$. Fix $h\ge1$ and $D>0$. For each such interval prescribe at most $h$ arbitrary ranges of lengths

```math
 [u,uL^D],\qquad 1\le u\le\sqrt{2Y}.
 \qquad (8)
```

The choices can vary with the interval. There is an increasing list of positive lower natural density in which no term in $`[X,Y)`$ is a sum of $r\ge2$ consecutive terms for $r$ in the prescribed ranges for that interval. We can omit finitely many initial intervals throughout.

### Which earlier intervals matter?

For a fixed target interval assign to each range (8) the region

```math
 \left[\frac{X}{uL^{D+6}},\frac{YL^6}{u}\right].
 \qquad (9)
```

Only a bounded number of earlier intervals meet these regions, with a bound depending just on $h,D$. In fact their left endpoints in (9) are at least $X^{2/5}$ for large $X$, and their endpoint ratios are at most $`L^{D+13}`$. Any earlier interval $`[V,VR(V))`$ meeting such a region has $`V\ge X^{1/3}`$, since $`R(V)\le L^{1/4}`$. Hence $`R(V)\ge L^{1/5}`$ for large $X$. All but at most two of the intervals meeting a region lie wholly inside it. This proves the bound.

Color the successive intervals greedily with a fixed number of colors so that each new interval has a color different from those of all earlier intervals meeting any of its regions (9). Use one more color than the bound just proved. Assign distinct primes $p_i$ to the colors, put $`q=\prod_i p_i`$, and use the residue $`b=q/p_i`$ on an interval of color $i$. All its terms will be nonzero modulo $p_i$. Terms on every other color will be zero modulo $p_i$. The bound on the number of colors is uniform, so $q$ is fixed before applying Choice B.

### How many old sums escape this test?

Let $F$ be the already retained list below $X$. A sum wholly in $F$ with length $r$ and value in $`[X,Y)`$ cannot hit the new residue class if its first term is at least $`X/(rL^6)`$ and its last term is at most $`YL^6/r`$, provided $r$ belongs to (8). Indeed every summand then lies in (9), so is zero modulo $p_i$.

The exceptions have small total number, even counting all lengths $`2\le r\le\sqrt{2Y}`$.

* For fixed $r$ there are at most $`X/(rL^6)`$ possible smaller first terms and each specifies at most one sum.
* For fixed $r$ there are at most $`r/L^6`$ possible last terms above $`YL^6/r`$. The sum is below $Y$, so it contains fewer than $`r/L^6`$ terms above this threshold. It starts at or below the threshold since $`r(YL^6/r)>Y`$. Thus its last term is among the first $`r/L^6`$ members of $F$ above that fixed threshold.

Longer lengths are impossible by strict increase. Summing gives $`O(YL^{-5})`$ possible initial deletions due to sums wholly in $F$.

### Completing the construction

Apply Choice B and Sections 2–3 to the next interval with the assigned residue. Sums below $Y$ crossing from $F$ into a preceding part of this interval cost at most $`\sqrt{2Y}R`$ possibilities, counting old suffix lengths and new prefix lengths. The supplementary suffix rule at a step costs at most $`\sqrt{2Y}`$ possibilities. Hence we may take $`Z=O(YL^{-5})`$. By (7) at most

```math
 O(YL^{-5}R^5)=O(XL^{-7/2})
```

points are deleted. The estimate is uniform in the old list. No later extension can spoil the property for a retained point.

By (6) the count through any $`x\in[X,Y]`$ from this interval is at least

```math
 \left(\frac1{8q}-o(1)\right)(x-X)-o(X).
```

Summing over the completed intervals and the final partial interval gives lower natural density at least $`1/(8q)>0`$. Indeed consecutive left endpoints grow by at least a factor of two, so the sum of the $o(X)$ errors up to $x$ is $o(x)$.

Finally, on $`[X,Y)`$ each range in Theorem 2 is contained, after intersecting with $`[2,\sqrt{2Y}]`$, in one range (8) with $`D=2C+3`$ for all large $X$. This follows from $`Y/X\le L^{1/4}`$ and $`\log Y\le 2L`$. Discard empty intersections. This proves Theorem 2.

[Source comparison, self-check and finite examples](geometric-sources.md)
