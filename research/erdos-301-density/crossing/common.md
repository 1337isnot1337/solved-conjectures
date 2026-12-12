# Crossing prime splits with a common position

This extends the [uniform removal theorem](../tree-removal.md) toward the [density problem](../README.md) in [issue 1487](https://github.com/1337isnot1337/solved-conjectures/issues/1487). The ordinary limit in the unrestricted problem is still open here.

Consider a relation among distinct positive integers in $[1,N]$,

```math
 \frac1{n_0}=\sum_{j=1}^{r-1}\frac1{n_j},\qquad r\ge3.
 \tag{1}
```

For each prime power $p^a$ mark the positions $j$ with $`p^a\mid n_j`$. It gives a split if its mark is nonempty and proper. Call a mark **intermediate** if it has size between $2$ and $r-2$, inclusive. We say (1) has a **common position above $P$** if some $h$ belongs to every intermediate mark from a prime $p>P$. The position can vary with the relation. It can be on either side of the equation.

**Uniform removal.** Given $P\ge1$ and $`\varepsilon>0`$, there is $Y$ such that for every $N$ we can delete at most $`\varepsilon N`$ numbers from $[1,N]$ and meet every relation (1) which has a common position above $P$ and a split from some prime greater than $Y$.

This permits crossing splits. For example, in $`1=1/2+1/3+1/6`$ the marks of 2 and 3 intersect at the last denominator and cross. At length four we allow all three different pairs through one position. More generally a family of pair marks through a fixed position can have arbitrarily many mutually crossing splits as the length grows. The theorem does not assume that all large primes divide $n_h$. A mark containing all other positions can omit it.

**Density consequence.** For fixed $P$, the extremal density has an ordinary limit if we forbid all relations that either have a common position above $P$ or have pairwise compatible splits above $P$. The limit is the corresponding infimum of the [finite divisor bounds](../proof.md#1-the-finite-bounds). As $P$ tends to infinity these limits decrease to the unrestricted upper limit $C$.

Indeed, delete for the two classes using this theorem and [the tree theorem](../tree-removal.md#1-the-two-deductions), with half the error each. In the remaining relations of either class the prime valuations above $Y$ are equal at all positions. The finite-prime optimization therefore splits into independent fibers with a common part supported on primes above $Y$. The rule within a fiber survives multiplying or dividing all entries by the same integer, since this preserves the list of distinct nontrivial marks. The argument of [the earlier proof](../proof.md#2-comparing-two-cutoffs) gives a limiting density for the relaxation to those fibers. Uniform removal gives convergence for the stated prohibition, and the upper-limit theorem identifies its limit. On divisors of a fixed integer, the rule agrees with the unrestricted rule for sufficiently large $P$, giving the last assertion.

In particular, a strict drop below $C$ along a subsequence would require linearly many disjoint relations with both a crossing and **empty intersection** of the intermediate marks above each fixed $P$. More precisely, choose $`\eta>0`$ with $`f(N)\le(C-3\eta)N`$ on the subsequence. At each sufficiently large such $N$, a maximizing set for the combined rule has at least $`(C-\eta)N`$ elements. Discard the ones below $`\eta N`$ and take a maximal disjoint family of relations. Its union has at least $`\eta N`$ elements, or removing it would contradict the bound for $f(N)$. Each relation now has at most $`1+1/\eta`$ positions.

## 1. Coordinates from the common position

Fix small $`\eta>0`$ and discard numbers below $`\eta N`$. Relation (1) bounds $`r\le1+1/\eta`$, so we work with fixed $r,h$. For a sufficiently large fixed $R\ge P$ discard multiples of $p^2$ for $p>R$. This costs at most $`N\sum_{p>R}1/p^2`$. Also bound the entire $R$-smooth part of each remaining number by a fixed constant, losing arbitrarily little density by bounding valuations at the finitely many primes.

Put $`g=\gcd_j n_j`$. Fix the bounded $R$-smooth parts $b_j$ of $n_j/g$. Write $`c_j=\mathop{\mathrm{lcm}}_i(b_i)/b_j`$. Relabel the positions other than $h$ by $`I=\{1,\dots,k\}`$ with $k=r-1$, retaining the original signs $`\epsilon_j`$ in (1). A prime $p>R$ dividing a reduced denominator occurs at least twice. A unique occurrence is impossible upon clearing (1) by the lcm and reducing modulo $p$.

If such a prime misses $h$, its mark must be exactly $I$. Let $u$ be the product of these primes. Otherwise the prime misses a nonempty proper subset $T$ of $I$. Write $x_T$ for the product of primes with exactly that missing set. Empty products are one. Clearing by the lcm now gives

```math
 n_h=g b_h\prod_T x_T,\qquad
 n_i=g b_i u\prod_{T:\,i\notin T}x_T\quad(i\in I),
 \tag{2}
```
```math
 Y_h=c_h u=\left|\sum_{i\in I}\epsilon_i Y_i\right|,
 \qquad Y_i=c_i\prod_{T:\,i\in T}x_T.
 \tag{3}
```

The $Y_j$ are the quotients of the lcm by the denominators and are within a fixed factor of one another. The tuple is determined by $g$ and the $x_T$, since (3) determines $u$. No nonempty proper subsum of the full signed relation can vanish, by positivity and the single negative term.

## 2. Logarithmic scales and the number of boxes

Use natural logarithms. By the [regularity estimate (5)](../tree-removal.md#3-two-elementary-estimates) discard an arbitrarily small proportion to have, for each remaining $n$ and uniformly up to $x=N$,

```math
 \Omega(n;x)=\log(1+\log x)+O\big(K+(\log(1+\log x))^{7/8}\big).
 \tag{4}
```

Here $`\Omega(n;x)`$ counts prime factors at most $x$ with multiplicity, and $K$ is fixed. We will bound the number of remaining tuples with

```math
 H\le \max_T\log x_T\lt 2H
 \tag{5}
```

by $`NH^{-1/30}`$ for every sufficiently large dyadic $H$, uniformly in $N$ for the fixed parameters. The maximum exists since $k\ge2$. A split at $p>Y\ge R$ implies either $p\mid x_T$ for some $T$ or $p\mid u$. In the latter case (3) bounds $u$ by a constant times the product of the $x_T$. Thus the least possible $H$ tends to infinity with $Y$. The claimed estimate is summable over dyadic $H$, proving removal by deleting one element of each tuple left over.

Write $`x_\varnothing=g`$. Group each $1+\log x_T$, including the empty index, by a dyadic interval, capping the value at $H$ before grouping. There are $`H^{o(1)}`$ such groupings. We may pass to a subsequence with fixed limiting exponents

```math
 a_T=\lim \frac{\log\min(H,1+\log x_T)}{\log H}\in[0,1].
```

Indeed if the desired estimate fails, take a largest group along a failing sequence and then a convergent subsequence. Within that group all estimates below are uniform. The cap accommodates arbitrarily large $g$. Next place each $x_T$ in a box $`[X_T,2X_T)`$ with $X_T$ a power of two. Retain only boxes containing a tuple. Thus $`\prod_T X_T\ll N`$ with the empty index included.

For $`0\lt s<1`$ away from the finitely many $a_T$, call the indices with $a_T>s$ active and write $m(s)$ for their number. Define

```math
 v_T=(\mathbf1_{i\in T}-\mathbf1_{k\in T})_{1\le i\lt k},\qquad
 d(s)=\dim_{\mathbb R}\mathop{\mathrm{span}}\{v_T:a_T>s\}.
```

Then $d(s)\ge1$ by (5). The number of retained boxes in the grouping is at most

```math
 H^{\int_0^1 (m(s)-d(s)-1)\,ds+o(1)}.
 \tag{6}
```

To see this, use columns $`(1,v_T)`$ including $`(1,0)`$ for $g$. The logarithms $`\log X_T`$ multiplied by these columns sum to $`(\log N,0)+O(1)`$ by (2) and comparability in (3). The active columns have rank $d(s)+1$. Indeed the projections $v_T$ at the largest scale have zero in their convex hull. Normalize the sum $`\sum_{T\ne\varnothing}v_T\log x_T=O(1)`$ by the sum of the nonempty logarithms and take a further limit. Indices with $a_T<1$ have vanishing weight and the denominator is at least $H$. Thus $`(1,0)`$ belongs to the span of the active columns even when $g$ is inactive.

Select independent columns greedily in decreasing order of $a_T$. They include $d(s)+1$ active columns at every such $s$. After choosing the other logarithms there are boundedly many possibilities for those on the selected columns, by linear independence and the fixed mesh $`\log 2`$. Each unselected logarithm has $`O(H^{a_T+o(1)})`$ choices. Even if $g$ is above the cap, $`\log g=\log N+O(H)`$ by (2) and (5). Integrating the number of active unselected columns gives (6).

Two more facts will be useful.

* The active incidence vectors $`\mathbf1_T`$ belong to a subspace of dimension $d(s)+1$ containing the constants. Projection to some $d(s)+1$ coordinates is injective on this subspace. It contains at most $`2^{d(s)+1}`$ binary vectors. The all-ones vector is excluded, so $`m(s)\le2^{d(s)+1}-1`$.
* If $d(s)=1$, the only possible nonempty active indices are a complementary pair $D,I\setminus D$. Both occur at exponent one, since their projected vectors must balance. They are the same pair throughout the interval where $d(s)=1$. All other nonempty logarithms are $o(H)$, and the two largest logarithms differ by $o(H)$, by comparability in (3). Both are therefore at least $H/2$ eventually.

## 3. Weights and the linear form at rank one

For each position $j$ choose weights $`z_j(s)\in(0,1]`$, constant between successive exponents. For primes $`R\lt p\le e^H`$ use $`s=\log\log p/\log H`$ (take $R>3$). Choices at endpoints are immaterial. Other primes have weight one. Let $`\rho_j(n)`$ multiply these weights over prime factors with multiplicity. Since $`e^H\le N`$, (4) gives

```math
 \prod_j\rho_j(n_j)=
 H^{\int_0^1\sum_j\log z_j(s)\,ds+o(1)}.
 \tag{7}
```

For $T$ including the empty index put $`q_T=z_h\prod_{i\in I\setminus T}z_i`$ and put $`q_u=\prod_{i\in I}z_i`$, functions of $s$. By (2) the weight (7) is the product of the corresponding prime weights on the $x_T$ and on $Y_h$ since $c_h$ has only small prime factors.

For a fixed retained box, the sum of these weights over valid tuples is at most

```math
 O(N)\ H^{\int_0^1
 \left(\sum_{a_T>s}(q_T-1)+\mathbf1_{d(s)=1}(q_u-1)\right)\,ds+o(1)}.
 \tag{8}
```

Here we use $z_i=1$ for $i\in I$ where $d(s)\ge2$, so $q_u=1$ there. We give details of the sieve to justify uniformity.

For one variable with lower endpoint $X=X_T$ and $a_T>0$, put $`L=\log H`$ and use only prime divisibility up to $`Z=\exp(\min(H,\log X)/L^2)`$. Dropping higher powers and all other primes increases the weight. At a prime the new factor is one minus $1-q_T$ on the zero residue class. The expected product of the factors over independent residues is at most

```math
 \exp\left(\sum_{R\lt p\le Z}\frac{q_T(s_p)-1}p\right)
 =H^{\int_0^{a_T}(q_T-1)\,ds+o(1)}
```

by the prime reciprocal sum formula, with $s_p=\log\log p/\log H$. This bounds the mean over the box up to negligible errors as detailed below. If $a_T=0$ use the trivial bound.

When rank one occurs, hold all variables except $x_D$ fixed. Formula (3) takes the form $`Y_h=|A x_D+B|`$ with integral $`A,B`$ and $`0\lt |AB|\le\exp(O(H))`$. The two groups of terms are nonempty proper subsums. Thus a zero coefficient or constant gives no valid tuple. Sieve the variable and the linear form together. For $`p\nmid AB`$ there are two distinct residue classes, with losses $1-q_D$ and $1-q_u$. Discard primes dividing $AB$. Their reciprocal sum is $`o(L)`$ by splitting at $H^2$ and using the size bound. Since $a_D=1$ this adds exactly the exponent $`\int_0^1(q_u-1)\,ds`$ to the upper bound. One may assign the sieved factors by divisibility even at a zero of the linear form, since this point is not a valid tuple.

For either sieve, truncate inclusion-exclusion for the product at the smallest even integer above $50L$, giving an upper bound by Bonferroni since all losses lie in $[0,1]$. The total floor error is at most $`(2Z)^{O(L)}=X^{o(1)}`$ by the Chinese remainder theorem and at most two classes per prime. The tail of the corresponding product of means costs at most $`\sum_{j>50L}(2L+O(1))^j/j!\ll e^{-20L}`$, negligible compared with the displayed bounds. This proves the asserted mean estimates. After summing $x_D$ first when necessary, the remaining variables are bounded separately. Multiplication and $`\prod_T X_T\ll N`$ prove (8).

## 4. Saving at every scale

Combining (6), (7) and (8), the exponent of $H$ in the bound relative to $N$ is at most the integral of

```math
 \sum_{a_T>s} q_T +\mathbf1_{d(s)=1}q_u
 -d(s)-1-\mathbf1_{d(s)=1}-\sum_j\log z_j
 \tag{9}
```

up to $o(1)$. Choose the weights as follows.

* At $d=d(s)\ge2$ use $`z_h=1/(2^{d+1}-1)`$ and all other weights one. By the incidence bound after (6), (9) is at most $`\log(2^{d+1}-1)-d`$. This decreases for $d\ge2$ and starts at $`\log 7-2<-1/20`$.
* At $d(s)=1$ take $`z_h=e^{-1/2}`$ and the same weight on one position in each of $D,I\setminus D$, leaving all others at one. Both nonempty active indices and the linear form have weight $e^{-1}$. The possible empty index contributes $e^{-3/2}$ at most. So (9) is at most $`3/e+e^{-3/2}-3/2<-1/10`$.

These strict margins give the asserted exponent $-1/30$ even after summing the initial groupings. This finishes the proof.

The common-position hypothesis enters in (2) and (3). If different intermediate marks omit $h$, the other lcm quotients can acquire prime factors outside $n_h$. The weighted count then has additional variables and does not give this conclusion. See [the checks and sources](README.md).
