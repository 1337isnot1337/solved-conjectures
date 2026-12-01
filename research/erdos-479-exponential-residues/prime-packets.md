# Exact solutions which require simultaneous prime additions

For each integer $`h\ge2`$ there exist a nontrivial seed $`m`$ and a squarefree product $`T`$ of $`h`$ new primes with the following properties for infinitely many positive and negative integer targets $`k`$ with an odd prime divisor.

- Both $`m`$ and $`mT`$ divide their corresponding terms $`2^n-k`$.
- For **every** prime $`p`$, the integer $`mp`$ fails the congruence.
- Of the integers $`mU`$ with $`U\mid T`$, exactly the endpoints $`m`$ and $`mT`$ solve it.

Thus an actual larger multiple may exist even when every one-prime continuation fails. The chosen interval in the divisibility ordering can require any prescribed number of new prime factors. Other extensions by several primes outside this interval are possible. The seed and target in the construction depend on $`h`$.

**An explicit odd seed.** Take $`m=5`$, $`k=1737`$ and $`T=341=11\cdot31`$. At $`n=5`$ and $`n=1705`$, direct exponentiation gives residues $`2`$ and $`32`$ respectively, both equal to $`k`$ modulo $`n`$. A prime $`p`$ with $`mp`$ a solution must divide $`2^m-k=-1705`$ by Fermat, leaving only $`5,11,31`$. At $`n=25,55,155`$, the residues of $`2^n-k`$ are $`20,11,31`$ respectively. This tests every prime continuation.

A three-prime instance uses $`m=19`$, $`T=7\cdot79\cdot457`$, and $`k=2^{19}+19T=5325987`$. All three new primes are seven modulo 18, and seven has order three modulo 18. The orders of $`2^{19}`$ at those primes are respectively 3, 39 and 4, each dividing $`T-1`$. The exact endpoints are 19 and 4801699. The only possible one-prime additions are 7, 19, 79 and 457 since they are the prime divisors of $`2^{19}-k`$. All four fail.

**Realizing a prescribed product condition.** Let $`H\ge2`$, and prescribe any finite list of classes $`a_1,\ldots,a_h`$ in $`(\mathbb Z/H\mathbb Z)^\times`$, with repetitions allowed. For sufficiently large $`Y`$, choose distinct primes $`q_i`$ in $`(Y,2Y)`$ with $`q_i\equiv a_i\pmod H`$. This uses the prime number theorem in fixed arithmetic progressions. Put $`D=2(Y!)`$, taking $`Y`$ integral, and $`T=\prod_iq_i`$. Then $`q_i-1\mid D`$ since $`(q_i-1)/2\le Y`$. Also $`D`$ is coprime to $`T`$. If an odd prime power $`w^e`$ exactly divides $`D`$, then $`w^{e-1}(w-1)\mid D`$: the two factors are coprime and each divides $`D`$. Thus the order of two at each odd prime power of $`D`$ divides $`D`$.

Take a primitive prime divisor $`s`$ of $`2^{DH}-1`$. The Bang–Zsigmondy theorem applies since $`DH>6`$, and $`\mathrm{ord}_s(2)=DH`$ gives $`s>DH>2Y`$. Set $`m=Ds`$. The order of $`2^m`$ modulo $`s`$ is exactly $`H`$, since $`s`$ is coprime to $`H`$. At the odd part of $`D`$ and at each $`q_i`$, the same base is one. At the power of two in $`D`$ its positive powers are zero. [Bang–Zsigmondy theorem, as recalled by Glasby, Lübeck, Niemeyer and Praeger](https://doi.org/10.1017/S1446788715000269).

Take $`k=2^m\pm mT^j`$ with $`j\ge1`$. For all large $`j`$ these give inputs of either sign with an odd prime divisor: their 2-adic valuation is the fixed $`v_2(m)`$ while their absolute values tend to infinity. For every $`U\mid T`$ we have $`k\equiv2^m\pmod{mU}`$. The preceding local calculations show exactly that
```math
mU\mid2^{mU}-k
\quad\Longleftrightarrow\quad U\equiv1\pmod H
\quad\Longleftrightarrow\quad\prod_{q_i\mid U}a_i=1
\text{ in }(\mathbb Z/H\mathbb Z)^\times .
```

**Excluding prime extensions globally.** If $`mp`$ is a solution, reducing at the prime $`p`$ forces $`p\mid2^m-k=\mp mT^j`$. Thus $`p\mid T`$ or $`p\mid m`$. The former case requires $`a_i=1`$ by the product test. In the latter case write $`p^e\parallel m`$. If $`p`$ is odd, Euler's theorem gives $`2^{mp}\equiv2^m\pmod{p^{e+1}}`$ since $`p^e(p-1)\mid m(p-1)`$. But $`2^m-k`$ has valuation exactly $`e`$, as $`\gcd(m,T)=1`$. At $`p=2`$ the valuation $`v_2(k)=v_2(m)`$ excludes $`2m`$. Therefore the only prime extensions anywhere are precisely the $`mq_i`$ with $`a_i=1`$.

For the stated theorem choose a prime $`H\equiv1\pmod h`$ and take all $`a_i`$ equal to one group element of order $`h`$. A subproduct of the $`h`$ entries is one precisely when its size is zero or $`h`$. This completes the construction.

**Relation to the original problem.** At $`k=3`$ the trivial seed one already has no prime continuation. Factoring the four known nontrivial solutions below $`10^{18}`$ in [OEIS A050259](https://github.com/oeis/oeisdata/blob/main/seq/A050/A050259.seq) and checking every divisor gives only one and the whole number in each case. The factor lists are $`(19,47,5263229)`$, $`(5,97,6793,1052742623)`$, $`(23333,205319,1746169)`$ and $`(97,15287,7412138453)`$. The construction above concerns nontrivial seeds and gives unbounded packet sizes as the input varies. Infinitude for a fixed outstanding $`k`$ remains unresolved.
