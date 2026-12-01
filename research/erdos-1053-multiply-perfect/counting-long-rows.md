# Counting prime bases by roots modulo large prime powers

For any set $`S`$ of $`s`$ primes, write $`b_S(z)`$ for the part of $`z`$ coprime to them, and $`G_m(p)=(p^m-1)/(p-1)`$. If $`t\ge2`$ and $`1\le H\le t`$, then the number of prime bases $`p\in(t,2t]`$ with $`b_S(G_m(p))\le H`$ for some $`m\ge2`$ is at most

```math
H(C\log(2t))^{s+1}+e^{C(s+1)}(\log(2t))^{4s+6},
```

for an absolute constant $`C`$. The Euler product over all bases having $`b_S(G_m(p))=1`$ for some $`m`$ is $`O((s+1)\log(2+s))`$. Both estimates improve the dependence on $`s`$ in the [two applications of Matveev’s theorem](several-row-deficit.md).

In particular, for every coprime split $`n=uv`$ of a multiply perfect number $`\sigma(n)=kn`$, put $`h=v/\gcd(v,\sigma(u))`$ and $`s=\omega(u)+\omega(h)`$. Then

```math
k\ll(1+s)\log(2+s).
```

Every maximal matching in the divisor-sum factor graph consequently has $`\gg k/\log(2k)-O(1)`$ edges. For a sequence with $`k\to\infty`$, the bound $`\log\log(3H')\ge(e^{-\gamma}-o(1))k`$ on the deficit $`H'`$ after deleting additional primes now holds whenever $`(s'+1)\log(2+s')=o(k)`$, where $`s'`$ counts the selected bases and the additional primes together as a union. Definitions and the deductions from the Euler product are in the [several-row note](several-row-deficit.md#how-large-the-unsupplied-factor-remains-after-deleting-more-primes).

## Large lengths force a root modulo a modulus larger than the interval

Choose one witness per prime and write $`A=\log(2t)`$. We may assume $`s\ge1`$ since $`G_m(p)>p>H`$. The [linear-forms bound](several-row-deficit.md#allowing-a-cofactor-that-grows-with-the-base) gives $`m\log p\le W=e^{Cs}A^{2s+3}`$ except for at most $`s2^s`$ rows: for each exact nonempty support inside $`S`$ there are at most as many exceptions as its size. The following count uses $`W`$ only to bound the number and sizes of possible lengths.

For $`m\le 2s+4`$ the output is at most $`(2t)^{2s+4}`$. Write it as $`b\prod_{q\in S}q^{d_q}`$ where $`1\le b\le H`$. The exponent vectors have sum at most $`(2s+4)A/\log2`$. Counting weak compositions gives at most $`(CA)^s`$ such vectors, by the binomial estimate $`\binom{l+s}{s}\le(e(l+s)/s)^s`$. There are at most $`H`$ possibilities for the cofactor and $`2s+3`$ choices of length. At each fixed length the output determines the positive base uniquely by strict monotonicity. This gives the first term after enlarging $`C`$.

For $`m>2s+4`$ put $`e_q=\max(0,v_q(G_m(p))-v_q(m))`$. Since $`G_m(p)>t^{m-1}`$ and $`H\le t`$,

```math
\prod_{q\in S}q^{e_q}>t^{m-2}/m>t^s.
```

The last inequality holds already at $`t=2`$, by $`2^{m-2-s}>m`$ in this range. Some $`q\in S`$ therefore has $`q^{e_q}>t`$. Fix $`m,q`$ and let $`j`$ be the first positive integer with $`q^j>t`$. If $`q`$ is odd, a contributing base cannot be 1 modulo $`q`$, since that would give $`v_q(G_m(p))=v_q(m)`$. At a different nonzero residue lifting the exponent shows that $`p`$ is an $`m/q^{v_q(m)}`$-th root of unity modulo $`q^j`$. There are at most $`m`$ such classes, because this exponent is coprime to $`q`$ and the unit group is cyclic. If $`q=2`$, the base is odd, $`m`$ is even, and $`e_q=v_2(p+1)-1`$, leaving at most one class modulo $`2^j`$. Each class contains at most one integer of $`(t,2t]`$. Summing $`sm`$ over $`m\le W/\log 2`$, then adding the previously exceptional rows, proves the count.

For $`H=1`$ the bound is at most $`\sqrt t`$ once $`\log t\ge C_1(s+1)\log(2+s)`$. Mertens' theorem below this threshold and the convergent dyadic tail give the Euler product. For $`H=\lfloor(2t)^{1/2}\rfloor`$ it is at most $`t^{3/4}`$ after increasing $`C_1`$. These are precisely the two exponents needed for the multiplier, matching and deficit deductions. More generally, for $`0\le\theta\lt1`$, the Euler product for cofactors at most $`p^\theta`$ is

```math
O\!\left(\frac{s+1}{1-\theta}
   \log\!\left(\frac{2+s}{1-\theta}\right)\right).
```

## Few possible small prime divisors of the lengths

There is a stronger bound if each eligible base has a witness for which the length has a prime divisor at most $`V`$, with $`V\ge2`$, and $`H=1`$. The Euler product over these bases is

```math
O\!\left(V+\pi(V)\log(2+sV)\right).
```

In particular, for a fixed $`V`$ the growth is logarithmic in $`2+s`$. For multiply perfect numbers in which each exponent successor has a prime divisor at most a fixed $`V`$, the same deduction as above gives $`k\ll_V\log(2+s)`$ for every coprime split with $`s=\omega(u)+\omega(h)`$. This forces exponentially many distinct selected or deficient primes as $`k`$ increases.

Indeed for a prime $`r\mid m`$ the factor $`G_r(p)`$ also has its prime divisors in $`S`$. At every prime $`q\notin S`$ with $`q\equiv1\pmod r`$, the base avoids all residues of order $`r`$. Use the [uniform upper sieve and the average starting indices](growing-orders.md#average-starting-points-for-primes-in-progressions) $`J_r`$. For each $`r\le V`$, sieve the zero residue at all primes up to $`z=t^{1/K}`$ and the $`r-1`$ order classes at primes $`q\equiv1\pmod r`$ above $`Y_r=\max(2^{J_r},2+sV)`$ up to $`z`$, omitting $`S`$. Here $`K`$ is an absolute constant as in that sieve: every accepted base avoids all the nonzero sieving classes. Excluding these at $`q\in S`$ reduces their reciprocal contribution by at most $`sV/Y_r\le1`$. The progression estimate gives an inverse sieve product $`\gg (\log z)^2/\log Y_r`$, including the case $`z<Y_r`$. The same dimension bound and absolute remainder as in the cited sieve give $`O(t\log Y_r/(\log t)^2+\sqrt t)`$ primes in $`(t,2t]`$. Summing over $`r\le V`$ and using $`\sum J_r\ll V`$ bounds the count by

```math
O\!\left(\frac{t}{(\log t)^2}(V+\pi(V)\log(2+sV))+\pi(V)\sqrt t\right).
```

Beyond $`T=\exp(C_2(V+\pi(V)\log(2+sV)))`$ the dyadic reciprocal sum is bounded absolutely. Mertens below $`T`$ gives the result. Adding $`E`$ exceptional bases costs an additive $`O(\log(2+E))`$ in the Euler-product bound by raising this cutoff to $`\max(T,E+2)`$. For the application to $`n`$, take $`E\le\omega(u)+\Omega(k)`$ and absorb $`O_V(\log\log(3k))`$ as before.

## A second bound using the largest allowed prime

Let $`Q=\max S`$ with $`s\ge1`$. Without a restriction on the lengths, the Euler product for fully supported rows is also $`O(s+\log\log(3Q))`$. Thus if $`\log\log(3Q)=O(s)`$, the multiplier estimate for a split improves to $`k\ll 1+s`$. In the split, $`S`$ is the set of primes dividing $`uh`$.

We may replace a fully supported $`G_m(p)`$ by $`G_r(p)`$ for any prime $`r\mid m`$. Set $`V=16s+16`$. The short prime lengths $`r\le V`$ have dyadic count $`O(st/(\log t)^2+s\sqrt t)`$ by the preceding sieve and $`\pi(V)\ll V/\log(2V)`$. For the other lengths the dyadic count, for every $`t\ge2`$, is at most

```math
O\!\left(s\sum_{q\in S}\omega(q-1)\right)\ll s^2\log(2Q).
```

To prove this bound, the large-length argument gives some $`q\in S`$ with $`q^{e_q}\ge(t^{r-1}/r)^{1/s}\ge t^{r/(2s)}`$, where $`e_q=\max(0,v_q(G_r(p))-v_q(r))`$. Necessarily $`q`$ is odd and $`r\mid q-1`$: this is the order of $`p`$ modulo $`q`$, by primality of $`r`$ and positivity of the excess after lifting. Fix $`q,r`$, put $`d=\lfloor(r-2)/(4s)\rfloor`$, and let $`j`$ be least with $`q^j>(2t)^d`$. Then $`j\le e_q`$ since $`(2t)^d\le t^{2d}<t^{r/(2s)}`$. Every assigned base is an $`r`$-th root of unity modulo $`q^j`$. If there are $`B\ge1`$ such bases, their products of exactly $`d`$ factors, with repetitions and ignoring order, are distinct integers less than $`q^j`$ in that same group. There are at least $`1+d(B-1)`$ of these: use just the powers of the first prime mixed with one other prime at a time. The group has only $`r`$ elements, so $`B\le1+(r-1)/d\ll s`$. Summing over all possible $`q,r`$ proves the count.

Take $`T=\max(\exp(C_3s),s^2\log(2Q))`$ with a sufficiently large absolute $`C_3`$. The two dyadic counts give a bounded reciprocal sum beyond $`T`$ because $`s/\log T\le1`$ and $`s^2\log(2Q)/T\le1`$. Mertens below $`T`$ gives the claimed Euler product. Allowing $`E`$ exceptional bases again costs at most an additive $`O(\log(2+E))`$ by increasing the common cutoff.

These bounds permit large sets of both selected rows and deficient primes. They give necessary conditions for the full Erdős conjecture.
