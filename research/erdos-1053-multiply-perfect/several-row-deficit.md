# A multiplier bound for an arbitrary collection of prime-power rows

Let $`n=uv`$, $`\gcd(u,v)=1`$, and $`\sigma(n)=kn`$ with $`k`$ integral. Put

```math
h=\frac{v}{\gcd(v,\sigma(u))},\qquad s=\omega(u)+\omega(h).
```

The [large-prime-power root count](counting-long-rows.md) sharpens the bound to $`k\ll(1+s)\log(2+s)`$. The linear-forms argument below first gives, with an absolute implied constant,

```math
k\ll(1+s)^2\log(2+s).
```

Thus any chosen collection of prime-power rows either contains many prime bases or fails to supply the required valuation at many distinct primes of the complement when $`k`$ grows. This strengthens the [single-row deficit estimate](single-row-deficit.md) in a different direction: here distinct deficient primes count once, irrespective of their valuations, and the supplied part can come from several rows. On a sequence with $`k\ge c\log\log n`$, every unitary divisor satisfies $`s\gg_c\sqrt{\log\log n/\log\log\log n}`$ for large $`n`$.

Another consequence concerns the graph on the prime divisors of $`n`$ that joins two distinct primes if either divides the divisor sum of the other’s exact power. It has a matching of size $`\gg\sqrt{k/\log(2k)}-O(1)`$. Indeed the endpoints of any maximal matching form a vertex cover. Choose $`u`$ to contain their full prime powers. Every prime in the complement receives all of its input from the cover, so $`h=1`$.

## Geometric sums supported on a finite set of primes

Let $`S`$ be any set of $`s`$ primes. Count prime bases $`p\in(t,2t]`$ for which at least one $`m\ge2`$ has all prime factors of $`G_m(p)=(p^m-1)/(p-1)`$ in $`S`$. For $`t\ge2`$ this count is at most

```math
\exp(C(s+1)^2)\big(\log(2t)\big)^{(2s+3)(s+1)}
```

with an absolute constant $`C`$. In particular the Euler product over all such bases, in all intervals, is $`O((1+s)^2\log(2+s))`$.

Yamada’s Lemma 4.1 applies a linear form in logarithms first to each geometric sum, then to a relation among the exponent vectors for distinct bases. His Theorem 1.6 bounds the reciprocal contribution at each largest prime in the support; his Theorem 1.1 gives an effective bound depending on the number of output primes for a coupled pair of divisor-sum equations. We use that elimination argument, track the number of logarithms, and count all small outputs on a dyadic interval. [Yamada, *On finiteness of odd superperfect numbers*, Sections 4–5](https://www.numdam.org/item/10.5802/jtnb.1121.pdf)

Partition the bases according to the exact support of one chosen geometric sum for each base. There are at most $`2^s`$ groups. Consider a nonempty support of size $`r`$ with largest element $`Q`$, put $`A=\log(2t)`$, $`U=\log(2Q)`$, and write $`w=m\log p`$. We use the rational degree-one case of Matveev's theorem: for a nonzero linear form in $`l`$ logarithms of positive integers $`a_j>1`$ with integer coefficients of modulus at most $`B`$, its log absolute value is at least $`-e^{C l}\log(2+B)\prod_j\log(2a_j)`$. This follows from the product-form bound and $`|e^x-1|\le 2|x|`$ for small real $`x`$. The degree-one factor $`30^{l+3}l^{4.5}`$ is absorbed into $`e^{Cl}`$. Unit arguments and zero coefficients can be dropped. [Matveev, original theorem](https://www.mathnet.ru/eng/im314) · [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://doi.org/10.4007/annals.2006.163.969)

For a chosen row write $`G_m(p)=\prod_j q_j^{b_j}`$. The form $`w-\log(p-1)-\sum_j b_j\log q_j=-\log(1-p^{-m})`$ is positive and at most $`2e^{-w}`$. The coefficients $`m,b_j`$ are $`O(w)`$. Matveev gives

```math
w\ll e^{Cr} A^2 U^r\log(2+w),\qquad
\log(2+w)\ll r(1+\log A+\log U).
```

The second inequality follows by taking logarithms in the first and absorbing $`\log\log(2+w)`$. All constants here and in what follows are absolute. The heights of $`p,p-1`$ are at most $`\log(4t)\le2A`$.

Choose any $`r+1`$ rows in the group. Their $`r`$-component integral exponent vectors satisfy a nontrivial integral relation with coefficients $`c_i`$ of absolute value at most $`r!(1+\max b_{ij})^r`$. For example, choose a minimal dependent subset of columns and take its signed minors in a full-rank set of rows. Writing $`W=\max_i w_i`$ gives $`\log(2+\max|c_i|)\ll r(\log(2r)+\log(2+W))`$. The resulting form

```math
\Lambda=\sum_i c_i(m_i\log p_i-\log(p_i-1))
```

is nonzero: the largest $`p_i`$ with nonzero coefficient occurs to nonzero valuation in the associated rational product. It divides none of the smaller bases or their predecessors. The output logarithms have canceled, so $`|\Lambda|\le 2(r+1)\max|c_i|\exp(-\min_i w_i)`$. Apply Matveev once more with at most $`2r+2`$ logarithms at height at most $`2A`$, using the preceding bound for $`\log(2+W)`$ to control the coefficients $`c_i m_i`$. Absorbing factors polynomial in $`r`$ and $`\log(2r)`$ into the exponential gives

```math
\min_i w_i\le e^{Cr}A^{2r+2}(1+\log A+\log U).
```

Every chosen row uses $`Q`$, so $`\log Q\le\min_i w_i`$. Taking logarithms and absorbing $`\log(1+\log A+\log U)`$ gives $`\log U\ll r(1+\log A)`$. Substituting back shows that every selection of $`r+1`$ rows includes one with $`w_i\le W_0=e^{Cr} A^{2r+3}`$ for a single absolute constant $`C`$. Hence at most $`r`$ rows in this group exceed that bound. Groups with at most $`r`$ rows need no estimate.

For all other rows each $`b_j\le W_0/\log 2`$. There are at most $`(1+W_0/\log 2)^r`$ possible values of their output. For any one such output $`z`$ actually occurring we have $`2\le z\le e^{W_0}`$, and every associated prime $`p`$ divides $`z-1`$. This gives at most $`O(W_0)`$ possible bases per output. Summing over the support groups yields the dyadic estimate.

Let $`T_0=\exp(C_1(s+1)^2\log(2+s))`$, with $`C_1`$ a sufficiently large absolute constant. For $`t\ge T_0`$ the dyadic bound is at most $`\sqrt t`$: take logarithms and use that $`(\log\log(2t))/\log t`$ is decreasing for large $`t`$. The reciprocal sum from these intervals is $`O(T_0^{-1/2})`$. Mertens' theorem up to $`T_0`$ and this convergent tail give the asserted Euler-product bound. The same proof allows $`E`$ additional arbitrary exceptional bases, with total Euler product

```math
\ll (1+s)^2\log(2+s)+\log(2+E).
```

Indeed raise the split to $`\max(T_0,E+2)`$: the reciprocal contribution of the exceptions above it is at most one, while the product below it is $`O(\log(\max(T_0,E+2)))`$.

## Applying the bound to the complement

Let $`S`$ comprise the prime divisors of $`u h`$. If $`\ell\notin S`$, then

```math
v_\ell(\sigma(v))=v_\ell(k)+v_\ell(v)-v_\ell(\sigma(u))
\le v_\ell(k).
```

The inequality uses $`\ell\nmid h`$. Thus among the prime-power rows of $`v`$ at most $`\Omega(k)`$ have an output prime outside $`S`$. Adding the rows of $`u`$ gives at most $`E=\omega(u)+\Omega(k)`$ exceptions. The Euler product over all bases bounds $`k`$, hence

```math
k\ll(1+s)^2\log(2+s)+\log(2+s+\log(2k)).
```

The final term is $`O(\log(2+s)+\log\log(3k))`$. Absorbing its dependence on $`k`$ proves the theorem.

No bound above restricts how many different moderately sized receiving primes a near-maximal number can use. A matching of the indicated size and substantial deficits at all small collections are necessary conditions, and do not resolve Erdős’s full question.

## Allowing a cofactor that grows with the base

For a set $`S`$ of $`s`$ primes write $`b_S(z)`$ for the largest divisor of $`z`$ coprime to all primes of $`S`$. Fix $`t\ge2`$ and $`1\le H\le t`$. The number of prime bases $`p\in(t,2t]`$ having some $`m\ge2`$ with $`b_S(G_m(p))\le H`$ is at most

```math
H\exp(C(s+1)^2)\big(\log(2t)\big)^{(2s+3)(s+1)}.
```

Here the same constant can be used for all $`S,H,t`$ after enlarging it. In particular, fix $`0\le\theta\lt1`$. Across all bases having $`b_S(G_m(p))\le p^\theta`$ for some $`m\ge2`$, the Euler product is at most

```math
O\!\left(\frac{(s+1)^2}{1-\theta}
   \log\left(\frac{2+s}{1-\theta}\right)\right).
```

To prove the dyadic estimate, write $`G_m(p)=b\prod q_j^{e_j}`$ with $`b\le H`$ and group by the exact support of the part on $`S`$. This support is nonempty since $`G_m(p)>p>H`$. In the two applications of Matveev above, replace the argument $`p-1`$ by $`b(p-1)`$. Its logarithmic height is at most $`3\log(2t)`$. The individual form still equals $`-\log(1-p^{-m})`$. In the eliminated form, the largest prime base with nonzero coefficient divides none of the $`b`$ because $`b\le t`$, so its valuation still proves nonvanishing. The minor bound, the number of logarithms and the bound $`W_0`$ are unchanged after adjusting absolute constants. In counting outputs, the choice of $`b`$ costs at most $`H`$. Each $`p`$ still divides the output minus one.

For the Euler product put $`D=(s+1)^2`$, $`\delta=1-\theta`$, and $`T=\exp(C_2 D\delta^{-1}\log((2+s)/\delta))`$ with an absolute $`C_2`$ sufficiently large. For $`t\ge T`$ we have $`(2t)^\theta\le t`$, and the dyadic estimate with $`H=\lfloor(2t)^\theta\rfloor`$ bounds the count by $`t^{1-\delta/2}`$. The sum of the reciprocals in all dyadic intervals beyond $`T`$ is $`O(T^{-\delta/2}/\delta)=O(1)`$. Below $`T`$ the full Euler product is $`O(\log T)`$ by Mertens. This proves the estimate uniformly also when $`\theta`$ varies.

## How large the unsupplied factor remains after deleting more primes

Write $`n=uv`$ as above, and choose any additional set of primes $`T`$. Put $`S=T\cup\{p:p\mid u\}`$, $`s=|S|`$, $`h=v/\gcd(v,\sigma(u))`$, and $`H=b_S(h)`$. Along every sequence of such choices with $`k\to\infty`$ and $`(s+1)^2\log(2+s)=o(k)`$, we have

```math
\log\log(3H)\ge (e^{-\gamma}-o(1))k.
```

In particular, a small collection of selected rows and a small collection of discarded receiving primes still leave a doubly exponential deficit in the multiplier. The constant is the reciprocal of the ordinary maximal-order constant for abundancy.

Indeed $`b_S(\sigma(v))\mid kH`$ by the valuation identity in the preceding section. Among the bases of $`v`$, those whose actual cofactor exceeds $`\sqrt p`$ therefore satisfy $`\sum\log p\le2\log(kH)`$. Let $`Y`$ be the maximum of $`\exp(C_3(s+1)^2\log(2+s))`$ and $`\log(3kH)`$, taking $`C_3`$ as large as in the dyadic estimate for $`\theta=1/2`$. Above $`Y`$ the reciprocal sum over bases of $`u`$ is at most $`s/Y`$, that over bases of $`v`$ with cofactor at most $`\sqrt p`$ is $`O(Y^{-1/4})`$, and that over the remaining bases is at most $`2\log(kH)/(Y\log Y)`$. Their total is $`o(1)`$ since $`k\to\infty`$, $`Y\to\infty`$, and $`s=O(\sqrt{\log Y})`$. Mertens' product below $`Y`$ gives $`k\le(e^\gamma+o(1))\log Y`$. The first option for $`\log Y`$ is $`o(k)`$ by hypothesis, proving $`\log\log(3kH)\ge(e^{-\gamma}-o(1))k`$. Removing $`k`$ from the inner logarithm changes this lower bound by $`o(1)`$.

For a near-maximal sequence with $`X=\log n`$ and $`k\ge c\log X`$, the same result gives $`\log(3H)\ge X^{c e^{-\gamma}-o(1)}`$ whenever $`(s+1)^2\log(2+s)=o(k)`$. It still allows the unsupplied factors to be distributed among the other primes in the factorization.
