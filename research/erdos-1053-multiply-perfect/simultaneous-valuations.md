# Simultaneous incoming valuations at one prime

Let $`q`$ be an odd prime, let $`g\mid q-1`$, and take distinct prime bases $`p_i\ne q`$ satisfying $`p_i^g\equiv1\pmod q`$. Order them by nonincreasing $`b_i=v_q(p_i^g-1)`$. Put $`R=\sum_i\log p_i`$ and $`P=\max_i p_i`$ when the list is nonempty. For every integer $`h\ge1`$,

```math
\log q\sum_{i\ge h}b_i\le h g^{1/h}R.
```

There is also an absolute bound after the largest contribution is removed:

```math
\log q\sum_{i\ge2}b_i
\ll \sqrt g\log P+(1+\log g)R.
```

Both bounds allow the bases to have arbitrarily different sizes. They apply to any subset of the prime powers of a multiply perfect number, including the primes larger than a chosen threshold that can send valuations back to smaller primes.

### Products in the group of roots

For any $`h`$ distinct bases $`p_1,\ldots,p_h`$ from the list, put $`b=\min_i v_q(p_i^g-1)`$ and $`T=b\log q`$. The positive integers

```math
\prod_{i=1}^h p_i^{e_i},\qquad
0\le e_i\lt \frac{T}{h\log p_i}
```

are distinct by unique factorization, are strictly smaller than $`q^b`$, and are $`g`$-th roots of unity modulo $`q^b`$. There are exactly $`g`$ such roots, by cyclicity of the units modulo an odd prime power and $`g\mid q-1`$. In each coordinate the number of choices is at least $`T/(h\log p_i)`$. Therefore

```math
b\log q\le h g^{1/h}\left(\prod_{i=1}^h\log p_i\right)^{1/h}
\le g^{1/h}\sum_{i=1}^h\log p_i.
```

For every $`j\ge h`$ apply this inequality to the consecutive positions $`j-h+1,\ldots,j`$ in valuation order. Their minimum is $`b_j`$, and each $`\log p_i`$ is used at most $`h`$ times. Summing gives the first result.

For the second, put $`H=\max(2,\lceil\log g\rceil)`$. The first result for $`h=H`$ bounds the tail by $`O((1+\log g)R)`$. At each position $`2\le j\lt H`$, use the product bound with $`h=j`$ to get $`b_j\log q\le j g^{1/j}\log P`$. The sum of the coefficients is $`O(\sqrt g)`$: position two costs $`2\sqrt g`$, and all later positions together cost $`O(g^{1/3}(1+\log g)^2)=O(\sqrt g)`$. The same proof with any fixed $`h_0\ge2`$ instead of two gives $`O_{h_0}(g^{1/h_0}\log P+(1+\log g)R)`$ after omitting the largest $`h_0-1`$ valuations.

### Application to an arbitrary set of donor bases

For $`U\subseteq\{p:p\mid n\}`$, write $`m_p=v_p(n)+1`$, $`M_U=\prod_{p\in U}m_p`$ and $`n_U=\prod_{p\in U}p^{m_p-1}`$. For odd $`q`$, let $`D_q`$ be the bases in $`U`$ with multiplicative order $`d_p=\mathop{\mathrm{ord}}_q(p)>1`$ dividing $`m_p`$, omitting $`p=q`$. Take $`g`$ to be the least common multiple of these orders, with empty least common multiple one. Thus $`g\mid q-1`$. Lifting the exponent gives

```math
v_q(\sigma(n_U))
\le v_q(M_U)+\sum_{p\in D_q}v_q(p^g-1).
```

Indeed a base congruent to one contributes exactly $`v_q(m_p)`$. At a base of order $`d_p>1`$ dividing $`m_p`$, the valuation is $`v_q(p^{d_p}-1)+v_q(m_p)`$, and $`v_q(p^{d_p}-1)=v_q(p^g-1)`$ since $`q\nmid g`$. Every other base contributes zero. This separates ordinary lifting from the valuations of primitive roots; compare the single-base valuation formulas in [Amdeberhan, Moll, Sharma and Villamizar](https://doi.org/10.1016/j.jnt.2020.11.014).

Take $`R=\sum_{p\in D_q}\log p`$ and $`P=\max D_q`$ when $`D_q`$ is nonempty. If $`U`$ contains all prime divisors and $`\sigma(n)=kn`$, some single base $`p_*\in D_q`$ must supply at least

```math
\big(v_q(n)+v_q(k)-v_q(M_U)\big)\log q
 -O\big(\sqrt g\log P+(1+\log g)R\big)
```

in the logarithmic weight of its $`q`$-part. This is useful only if the difference is positive. If $`D_q`$ is empty, lifting alone covers the entire valuation. If the lengths $`m_p`$ divide a common integer $`m`$, one may replace $`g`$ throughout by $`\gcd(m,q-1)`$ since it is another multiple of each active order and is coprime to $`q`$.

Finally, for sufficiently large $`q`$, [Bilu, Gun and Hong, Theorem 1.4](https://arxiv.org/pdf/2108.09857) bounds the largest term with $`g\le q-1`$ by $`q e^{-0.002\log q/\log\log q}(\log P)(\log q)^2`$ after multiplication by $`\log q`$. Combining with the tail and absorbing logarithms gives the uniform estimate

```math
v_q(\sigma(n_U))\log q
\le v_q(M_U)\log q+
O\!\left(q e^{-0.001\log q/\log\log q}\log P
                      +(1+\log g)R\right).
```

In this bound the term nearly linear in $`q`$ is paid on the logarithm of the largest active prime only. The remaining term depends on the sum of all the base logarithms. The argument still allows a single very large prime to furnish the leading valuation at several different recipients. Jointly controlling those recipients is an open step in this route to #1053.
