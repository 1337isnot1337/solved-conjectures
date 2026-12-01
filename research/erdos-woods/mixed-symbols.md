# A dyadic obstruction for the three-term question

**Partial theorem.** A three-term Erdős–Woods match cannot have a difference congruent to 4 modulo 8. If both starts are odd, their difference must be divisible by 8. For a general matching block of length $`k\ge4`$, the exact power of two dividing its difference is strictly larger than $`4k/3`$.

## Reciprocity with a neighboring integer

Let $`n,n+h`$ be positions of the smaller matching block, let $`d`$ be the difference of the starts, and suppose $`h`$ is a positive or negative power of two, meaning $`h=\pm 2^a`$ for $`a\ge0`$. Then

```math
\left(\frac{n+d}{n},\frac{n+h}{h}\right)_2=1 .
```

Indeed, put $`Q=(n+d)/n`$ and $`A=(n+h)/h`$. At an odd prime $`p\nmid d`$ both arguments are units because the termwise support condition puts all primes of $`n,n+d,n+h`$ in $`d`$. If $`p\mid d`$ and $`p\nmid n`$, then $`Q\equiv1\pmod p`$ is a local square. If $`p\mid d`$ and $`p\mid n`$, then $`A\equiv1\pmod p`$ is a local square. Thus every odd local symbol is one. Since $`Q>0`$, the real symbol is one even for negative $`h`$. The formula at two now follows by reciprocity. [Local formulas and product law](https://math.mit.edu/classes/18.782/2013fa/LectureNotes10.pdf)

If $`d\equiv4\pmod8`$ and $`n`$ is odd, then $`Q\equiv5\pmod8`$. For such a 2-adic unit the explicit Hilbert formula gives $`(Q,A)_2=(-1)^{v_2(A)}`$. In particular $`v_2(n+h)-v_2(h)`$ must be even.

An odd-starting triple has odd first and third positions. Take the first as $`n`$ and $`h=2`$. Then $`v_2(n+h)-v_2(h)=-1`$. An even-starting triple has an odd middle position. Exactly one of its two even neighbors has valuation one. Choose that neighbor and $`h=1`$ or $`h=-1`$ accordingly. Now $`v_2(n+h)-v_2(h)=1`$. Both configurations contradict the required parity. Combined with the [odd-start exclusion at difference 2 modulo 4](prime-power-divisibility.md), this proves both claims about triples.

## Scaling inside any longer block

Let $`e=v_2(d)`$. The [first power-of-two bound](prime-power-divisibility.md) ensures $`e\ge2`$ when $`k\ge4`$. Set $`s=2^{e-2}`$. The positions divisible by $`s`$ give a consecutive block upon division by $`s`$, on each side. Prime supports still match: division by $`s`$ preserves every odd-prime comparison, and the divided partners have the same parity since $`d/s`$ is even. The new difference has valuation exactly two. By the triple obstruction there can be at most two positions in this divided block. Any interval of length $`3s`$ contains three multiples of $`s`$, so $`k<3s`$. Equivalently $`2^e>4k/3`$.

For the three-term problem the even-start case with difference 2 modulo 4 and cases with difference divisible by 8 are still possible under these conditions. The two-adic test alone cannot exclude them. For example the pairs of starts $`(6,24)`$ and $`(5,29)`$ pass all six mixed-symbol conditions at spacings one and two while failing the original prime-support test.
