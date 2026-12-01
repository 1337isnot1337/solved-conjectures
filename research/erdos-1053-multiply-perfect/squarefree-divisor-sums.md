# Squarefree parts of individual divisor sums

Write $`\mathop{\mathrm{sf}}(b)`$ for the positive squarefree integer $`D`$ such that $`b/D`$ is a square. A prime is shared at $`p`$ if it occurs to odd multiplicity in both $`\sigma(p^{a_p})`$ and $`\sigma(s^{a_s})`$ for some other prime divisor $`s`$ of $`n`$. Let $`U_p`$ be the product of the distinct primes shared at $`p`$. An empty product is one.

**Partial theorem.** Fix $`Q\ge2`$ and $`B\ge1`$. Let $`E`$ consist of the primes $`p\mid n`$ for which $`U_p>p^B`$ or $`U_p`$ has no prime factor at most $`Q`$. Put $`K=\mathop{\mathrm{sf}}(kn)`$. For $`\sigma(n)=kn`$ with $`k`$ integral,

```math
\log k\le C_{Q,B}\left(1+\sum_{p\in E}\frac1p
                            +\log\log(3+\omega(K))\right).
```

The same bound holds with $`E=\{p: U_p>Q\}`$ and a constant depending only on $`Q`$. In particular, on either the odd multiply perfect integers or the square multiply perfect integers, a bounded reciprocal sum over $`\{p:U_p>Q\}`$ gives a bounded multiplier. Along a hypothetical sequence in either family with $`k\ge c\log\log n`$, for every fixed $`Q`$ the primes with $`U_p>Q`$ carry at least a fixed positive fraction (depending on $`Q`$) of $`\log\log\log n`$ for sufficiently large $`n`$.

## An individual geometric sum

Let $`p`$ be any prime, $`m\ge2`$ and $`D=\mathop{\mathrm{sf}}((p^m-1)/(p-1))`$. With an absolute implied constant,

```math
m\log p\ll p^{\alpha/2}\sqrt D\log(4Dp^2),
\qquad
\alpha=\begin{cases}2& m\text{ odd},\\3&m\text{ even}.\end{cases}
```

In particular $`D\gg m^2(\log p)^2/(p^\alpha\log^2(2mp))`$: if $`D\ge m^2`$ this is immediate, and otherwise the preceding logarithm is $`O(\log(2mp))`$. If $`D\le p^B`$ the length satisfies $`m\ll_B p^{(B+\alpha)/2}`$.

Write $`p^m-1=D(p-1)y^2`$. For a positive nonsquare integer $`A`$ let $`\varepsilon=x_1+z_1\sqrt A`$ be the fundamental positive solution to $`x^2-Az^2=1`$ in integers. Every positive solution is a positive power of it. Hua's regulator bound gives $`\log\varepsilon\le\sqrt A(\log(4A)+2)`$, including nonsquarefree $`A`$. Write $`T_j`$ for the Chebyshev polynomial with $`T_j(x_1)=(\varepsilon^j+\varepsilon^{-j})/2`$. [Hua, *On the least solution of Pell’s equation*](https://doi.org/10.1090/S0002-9904-1942-07768-8) · [Lenstra, pp. 6–7](https://pub.math.leidenuniv.nl/~stevenhagenp/ANTproc/01lenstra.pdf)

**Odd length.** Take $`A=Dp(p-1)`$. Its valuation at $`p`$ is one. The Pell solution with coordinates $`2p^m-1`$ and $`2p^{(m-1)/2}y`$ gives $`T_t(x_1)+1=2p^m`$ for some index $`t`$. The identity $`T_{2j}(x)+1=2T_j(x)^2`$ makes $`t`$ odd.

For odd $`h=2j+1`$ use the integer polynomial $`F_h`$ with $`T_h(x)+1=(x+1)F_h(x)^2`$. Explicitly $`F_1=1`$, $`F_3=2x-1`$, and $`F_{h+2}=2xF_h-F_{h-2}`$. The identity follows by writing $`x=(w+w^{-1})/2`$ and factoring $`w^h+1`$. The recurrence gives $`F_h(-1)=(-1)^jh`$. At every integer $`x\ge2`$, it also gives $`F_h(x)>1`$ for $`h\ge3`$ and $`F_h(x)>h`$ for $`h\ge5`$.

As $`x_1+1\ge3`$ divides $`2p^m`$, it is divisible by $`p`$. If an odd prime $`\ell\mid t`$, then $`T_\ell(x_1)+1`$ divides $`T_t(x_1)+1`$ by composition with the odd quotient. Hence $`F_\ell(x_1)>1`$ is a power of $`p`$. Its reduction modulo $`p`$ gives $`\ell=p`$. In particular $`p=2`$ forces $`t=1`$. For $`p\ge5`$, the polynomial identity $`T_p(x)\equiv x^p\pmod p`$ follows from the Laurent expression for $`T_p`$. Consequently $`F_p(x)\equiv\pm(x+1)^{(p-1)/2}\pmod p`$, so $`F'_p(-1)\equiv0\pmod p`$. Taylor expansion gives $`F_p(x_1)\equiv F_p(-1)=\pm p\pmod{p^2}`$. This contradicts $`F_p(x_1)>p`$. If $`p=3`$ and $`9\mid t`$, write $`v=T_3(x_1)`$. Then $`9\mid v+1=(x_1+1)F_3(x_1)^2`$, so $`F_3(v)=2v-1\equiv-3\pmod9`$ and $`F_3(v)>3`$. Its square divides $`T_9(x_1)+1`$ and hence $`2p^m`$, again impossible. This proves $`t=1`$ except possibly $`t=3`$ at $`p=3`$. Now $`m\log p\le t\log\varepsilon`$ gives the stated bound.

**Even length.** Take $`A=D(p-1)`$. It cannot be a square, since two positive squares differing by one are impossible. The Pell solution now has $`T_t(x_1)=p^{m/2}`$. Write $`t=2^s u`$ with $`u`$ odd and put $`v=T_{2^s}(x_1)\ge2`$. Since $`v\mid T_u(v)`$, we have $`p\mid v`$. For an odd prime $`\ell\mid u`$, the integer $`T_\ell(v)/v`$ divides $`T_u(v)/v`$. The odd polynomial $`T_\ell(x)`$ has linear coefficient $`(-1)^{(\ell-1)/2}\ell`$ (differentiate $`T_\ell(\cos z)=\cos(\ell z)`$ at $`z=\pi/2`$). Therefore $`T_\ell(v)/v\equiv\pm\ell\pmod{p^2}`$. It is greater than $`\ell`$, as follows from the Chebyshev recurrence at $`v\ge2`$, yet it is a pure power of $`p`$. Reduction modulo $`p`$ forces $`\ell=p`$, and reduction modulo $`p^2`$ gives a contradiction. Thus $`t=2^s`$. If $`p=2`$, the parity of $`T_{2j}(x)`$ gives $`t=1`$. Otherwise $`p\nmid A`$. Reduce $`\varepsilon`$ modulo $`p`$ after choosing a square root of $`A`$ in the field of $`p^2`$ elements. Its order divides $`p-1`$ in the split case or $`p+1`$ in the inert case by the norm-one identity. Since $`T_t(x_1)\equiv0\pmod p`$, its $`2t`$-th power equals $`-1`$. Its order is exactly $`4t`$ because $`t`$ is a power of two. Thus $`t\le(p+1)/4`$. Apply $`(m/2)\log p\le t\log\varepsilon`$.

## From prime-power rows to the multiplier

Let $`D_p=\mathop{\mathrm{sf}}(\sigma(p^{a_p}))`$. Every prime in $`D_p/U_p`$ occurs to odd multiplicity in precisely one row. It must divide $`K`$. Thus the integers $`D_p/U_p`$ are pairwise coprime divisors of $`K`$, and at most $`\omega(K)`$ rows have $`D_p\ne U_p`$. The individual lower bound also gives, for even $`a_p`$ and square $`n`$,

```math
U_p\gg\frac{(a_p+1)^2(\log p)^2}
                  {k p^2\log^2(2(a_p+1)p)}.
```

Indeed $`D_p\mid KU_p`$ and $`K=\mathop{\mathrm{sf}}(k)\le k`$. For general $`n`$ the same argument uses $`K`$ in place of $`k`$.

Mark the exceptional rows $`E`$ in the theorem and the at most $`\omega(K)`$ rows just identified. Every unmarked row has $`D_p=U_p\le p^B`$, so its exponent is at most $`p^{A_B}`$ for a fixed $`A_B`$. If $`q\le Q`$ divides $`D_p`$, then either $`p\equiv1\pmod q`$ and $`q\mid a_p+1`$, or the order of $`p`$ modulo $`q`$ is an integer in $`[2,Q]`$ dividing $`a_p+1`$. Apply the [finite-order valuation sieve](weighted-exceptions.md#allowing-different-costs-in-different-progressions) with all integer orders from two to $`Q`$ (rounding $`Q`$ down). The additional marked primes have reciprocal sum at most $`\log\log(3+\omega(K))+O(1)`$, by taking the smallest primes and applying Mertens' theorem and the prime number theorem. This proves the first inequality.

For the second assertion mark the rows with $`U_p>Q`$, the rows with $`D_p\ne U_p`$, and those with $`D_p=1`$. There are at most two rows of the last kind. Ljunggren’s Theorem 1 gives precisely $`(p,m)=(3,5),(7,4)`$ for $`m>2`$. At $`m=2`$, the condition that $`p+1`$ be square gives only $`p=3`$. Each base occurs only once. The unmarked rows satisfy the previous conditions with $`B=\max(1,\log Q/\log2)`$. [Ljunggren, original paper, p. 17](https://msleziak.com/temp/Ljunggren.pdf)

For square $`n`$ we have $`\omega(K)\le\omega(k)`$. For odd $`n`$, each odd exponent contributes a factor two to $`\sigma(n)`$, so $`\omega(K)\le\omega(k)+v_2(k)\ll\log(2k)`$. In both cases the iterated logarithm of $`3+\omega(K)`$ is $`o(\log k)`$ as $`k`$ grows. This yields the stated saturation condition. Arbitrary pairs of divisor sums can share large prime factors to odd multiplicity. The argument gives a necessary lower bound on that sharing in these two families. An unrestricted upper bound sufficient for Erdős's conjecture remains open.

## Counting extra prime divisors without a parity assumption on the number

For every multiply perfect $`n>1`$, put $`N=\omega(n)`$ and let

```math
E=\sum_{p^a\parallel n}\big(\omega(\sigma(p^a))-1\big),
\qquad J=\omega(kn).
```

Then $`N\le 2E-2(J-N)+\omega(k)+4`$. Thus all exponent patterns require $`E\ge N/2-O(\log\log(3N))`$, since $`k\ll\log(2+N)`$. In particular a growing multiplier requires a growing number of prime factors of the divisor sums beyond the first factor in each row.

Count one incidence for each distinct prime in each divisor sum. There are $`F=N+E`$ incidences and $`J`$ different receiving primes. The sum over receivers of their number of incidences minus one is $`D=F-J`$. Let $`t`$ count odd bases with odd exponent, and let $`u`$ be the indicator of $`2\mid n`$. Only those $`t`$ rows supply the prime two, so the corresponding excess over all odd receiving primes is $`D_{\rm odd}=D-\max(0,t-1)`$.

There are $`N-u-t`$ odd bases with even exponent. Their divisor sums are odd, and at most one, $`\sigma(3^4)`$, is square by Ljunggren. In each other row select a prime of odd valuation. If its receiving prime has only one incidence, that prime divides the squarefree part of $`kn`$. There are at most $`t+\omega(k)`$ such odd primes. The remaining choices total at most $`2D_{\rm odd}`$, since each receiver occurring at least twice has degree at most twice its excess. Thus

```math
N-u-t-1\le t+\omega(k)+2(D-\max(0,t-1)).
```

Substituting $`D=E-(J-N)`$ gives the result. Counting the prime two separately is what permits the same leading factor for even integers with many odd exponents.

The endpoint $`E=0`$ consists precisely of the even perfect numbers. Each row then supplies a single prime, and all $`N`$ bases must receive at least one incidence. The map from bases to receivers is therefore a permutation of the bases. Each cycle defines a multiply perfect unitary factor, since at each prime in that cycle the incoming exponent is at least the exponent in the number. A cycle on odd primes alone would have only odd divisor sums, hence all its exponents even. For a cycle of length $`l`$, all but at most one of those rows are nonsquare by Ljunggren. Each nonsquare pure prime power has odd exponent at its target, which makes that target divide the block's multiplier. Distinct rows have distinct targets. The multiplier is therefore at least $`3^{l-1}`$, but the block's abundancy is strictly less than $`(3/2)^l`$. This is impossible for $`l\ge2`$, and no prime divides its own geometric sum.

The remaining cycle contains 2. Its row $`2^m-1=q^b`$ must be a Mersenne prime: even $`b`$ is impossible modulo four, and for odd $`b>1`$ the odd integer $`(q^b+1)/(q+1)>1`$ would divide $`2^m`$. The target $`q`$ therefore occurs in $`n`$ to exponent one, and its own row $`q+1=2^m`$ returns to two. This cycle gives the even perfect number $`2^{m-1}(2^m-1)`$. Conversely both of its rows are prime powers.
