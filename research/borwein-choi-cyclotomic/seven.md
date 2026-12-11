# A residue count for seven primes

**Partial theorem.** If $`M`$ is squarefree and has seven distinct odd prime factors and no factor two, then every cyclotomic Littlewood polynomial of length $`4M`$ has the Borwein–Choi factorization. Length means degree plus one.

This note uses [Kevin Fathi, *Prime Blocks and Additive Divisor Obstructions in Cyclotomic Littlewood Polynomials*, 4 December 2026](https://doi.org/10.5281/zenodo.24850536), abbreviated F. In particular, the three pairs of primes, the signed identity and the basic residue comparison below are his. The additional step is to use **each** of the six primes as an upper bound for the least shared divisor. This rules out shared factors between the two upper divisors in a correction. It also limits a correction requiring only one new residue to just one possible distance.

## The reduction from F

Normalize the constant and linear coefficients to one by changing the overall sign and replacing $`x`$ by $`-x`$ if necessary. These operations preserve the desired conclusion. A constant first block of prime length $`p`$ means a factorization

```math
P(x)=(1+x+\cdots+x^{p-1}) R(x^p)
```

with $`R`$ again a cyclotomic Littlewood polynomial. This suffices. For $`p=2`$ apply F, Theorem 3.1, to the quotient of length twice an odd integer. For odd $`p`$ apply F, Theorem 3.14, to the quotient with six odd primes. A composite block can first be split at a prime divisor.

Suppose there is no such first block. Write $`2n=4M`$ and $`D_0(x)=(1-x)P(x)`$. Use the normalized square root $`D_1`$ of the reflected product,

```math
D_0(x)D_0(-x)=D_1(x^2)^2,\qquad D_1(0)=1.
```

Let $`w(j)`$ be the odd jump bit of F, Section 2. It depends only on $`\gcd(j,M)`$ and on odd interior indices it indicates a nonzero coefficient of $`D_0`$. Put $`U=\{e:e\mid M,\ w(e)=1\}`$. Let $`\beta_k`$ be the cyclic lower change bit, of period $`n`$, depending only on $`\gcd(k,n)`$. In the interior it indicates a nonzero coefficient of $`D_1`$ by F, Lemma 2.2. Take $`B`$ to be the set of positive occupied degrees of $`D_1`$, including $`n`$. Thus every $`k`$ with $`\beta_k=1`$ has a representative in $`B`$.

We use the following conclusions from F.

Every $`e\in U`$ meets every $`k\in B`$ in a common prime (Theorem 3.3). Define

```math
h=\min_{k\in B,\ e\in U}\gcd(k,e)>1.
```

By Theorem 3.9, the proof of Theorem 3.14 and Corollary H.34, the seven primes split as
$`M=q b c l`$, where $`q`$ is a prime and each of $`b,c,l`$ is a product of two primes. Every element of $`B`$ is divisible by $`q`$, and $`qb,qc,2ql`$ belong to $`B`$. Here $`q,l`$ denote F's $`g,k`$. The members of $`U`$ prime to $`q`$ have gcd one by Lemma 6.4 and the observation following it, applied as in Theorem 3.14. The first odd jump $`a=\min U`$ is prime to $`q`$.

We use F, Lemma H.7, in its original sign row. Its even parity follows from Theorem 2.3 and absence of a first block. Disjointness follows from Lemma 2.2. Agreement of upper absolute differences is automatic for the signs of $`P`$. Write $`J`$ for the number of $`k\bmod n`$ with
$`h\mid k`$, $`\beta_k=w(2k+h)=1`$ and $`w(k+h)=\beta_{k+h}=0`$.
This is exactly $`J_h`$ in F after writing $`k=hj`$. By (H.2) **at least $`J`$ pairs** $`(k,\varepsilon)`$, with $`\varepsilon=\pm1`$, must satisfy

```math
\beta_k=w(k+\varepsilon h)=1,\qquad w(2k+\varepsilon h)=0,\qquad
w(2k+\varepsilon d)=1\quad\text{for some odd }h\lt d\lt 2h.
```

Indeed the squared-difference excess on the left of (H.2) is nonnegative. A positive summand on the right needs an odd number of such distances. We count even a single distance as sufficient and discard all negative summands.

## The least shared divisor

Call a prime other than $`q`$ an outside prime. Each $`q`$-free member of $`U`$ meets all three pairs $`b,c,l`$. Conversely each member of $`B`$ contains at least two outside primes, since otherwise a single outside prime would divide every $`q`$-free member of $`U`$.

Fix **any** outside prime $`p`$. Choose a $`q`$-free member of $`U`$ missing its partner in the same pair. Its gcd with the corresponding one of $`qb,qc,2ql`$ is precisely $`p`$. Consequently $`h\le p`$. As $`h`$ is a nonunit squarefree divisor of $`M`$ and only $`q`$ could be smaller than $`h`$, **$`h`$ is prime**. The first odd jump has at least three outside primes. Its smallest prime is at least $`h`$ and the other two are at least five and seven. Hence

```math
a\ge 35h.
```

In particular the minimum is achieved away from $`n`$, and $`w(h)=\beta_h=\beta_{2h}=0`$. Only the vanishing at $`h`$ will be needed in the count.

## Counting witnesses

Group the pairs qualifying in the signed count by

```math
G=\gcd(k,M),\qquad e=\gcd(k+\varepsilon h,M),\qquad \gcd(k,2).
```

For a qualifying pair choose any admissible $`d`$ and set $`f=\gcd(2k+\varepsilon d,M)`$. Both $`e,f`$ belong to $`U`$. By minimality of $`h`$,

```math
\gcd(G,e)=h,\qquad \gcd(G,f)=d,\qquad \gcd(e,f)\mid 2h-d.
```

For the middle equality, the gcd divides $`d`$, and any proper divisor would be below $`h`$. In particular $`h,d`$ divide $`G`$. The distance $`d`$ is prime, since a composite divisor of $`M`$ contains an outside prime at least $`h`$ and another factor at least three. The only possible common prime of $`e,f`$ is $`q`$ since $`2h-d\lt h`$. But $`q\mid G`$, so such a prime would divide both distinct primes $`h,d`$. We conclude that

```math
\gcd(e,f)=1.
```

Let $`S`$ be the set of primes of $`M`$ dividing neither $`G`$ nor $`e`$, and $`m=|S|`$. Membership in $`G`$ and $`e`$ fixes $`k`$ at every other prime for a fixed direction. At $`r\in S`$ at most $`r-2`$ choices remain, excluding $`0,-\varepsilon h`$. If $`r\mid f`$ only one choice can work. Each $`r\in S`$ is at least seven. For $`h=3`$ the distance is five, so three and five both divide $`G`$. For $`h\ge5`$ all primes in $`S`$ are outside primes strictly greater than $`h`$.

For each group construct witnesses counted by $`J`$. Keep the parity and $`G`$ of $`k`$, prescribe $`k'=-h/2`$ modulo the primes of $`e`$ outside $`G`$, and avoid $`0,-h,-h/2`$ modulo each $`r\in S`$. This gives

```math
\gcd(2k'+h,M)=e,\qquad \gcd(k'+h,M)=h.
```

The lower bit at $`k'`$ is unchanged, and both bits at $`k'+h`$ vanish by the prime counts above. By the Chinese remainder theorem there are $`\prod_{r\in S}(r-3)`$ such witnesses for this group, disjoint from those of every other group since $`G,e`$ and the parity can be recovered. The two directions share this witness pool. Also $`J>0`$ independently of the existence of a qualifying pair. Take a minimizing interior lower degree and an upper divisor attaining $`h`$, use their $`G,e`$ and parity in the same construction, and observe that all remaining primes exceed three since they are outside and exceed $`h`$.

Thus for a fixed distance and a specified subset $`T\subseteq S`$ of required prime divisors of $`f`$, the ratio of qualifying pairs **in both directions** to the group's witnesses is at most

```math
2\prod_{r\in T}\frac1{r-3}
 \prod_{r\in S\setminus T}\frac{r-2}{r-3}.
```

This is F's comparison (H.4). We now bound the number of prescriptions it needs.

## The strict bound

Every prime of $`f/d`$ belongs to $`S`$, by squarefreeness and coprimality. There is at least one, since $`f\ge a\ge35h`$. Unless $`d=q`$, the divisor $`f`$ is $`q`$-free, so at least two primes are required. For $`d=q`$ a single prime $`r=f/d`$ would satisfy $`r>35/2`$, hence $`r\ge19`$.

The number $`\omega(G)`$ of prime factors of $`G`$ is at least three. Also $`e/h>1`$ is supported outside $`G`$, so $`1\le m\le3`$ and there are at most $`\omega(G)-1\le5-m`$ possible distances. If $`d=q`$ then $`h\ne q`$ and $`e`$ is $`q`$-free. Its quotient $`e/h`$ uses at least two primes, forcing $`m\le2`$.

- For $`m=3`$ there are at most two distances, each requiring at least two exterior primes. There are three choices of the pair. Its primes are at least seven and eleven, and the remaining free factor costs at most $`5/4`$. The ratio is at most $`2\cdot2\cdot3\cdot(5/4)/(4\cdot8)=15/32`$.
- For $`m=2`$ at most three distances can require the pair, giving $`2\cdot3/(4\cdot8)=3/16`$. The only possible single-prime distance has at most two choices of a prime at least nineteen, contributing at most $`2\cdot2\cdot(5/4)/16=5/16`$. The sum is at most $`1/2`$.
- For $`m=1`$ only the single-prime alternative is possible, with ratio at most $`2/16=1/8`$.

The count allows overlap, which only increases the upper bound. Summing over the disjoint witness pools gives at most $`J/2`$ qualifying pairs. This contradicts the signed count because $`J>0`$, proving the partial theorem.
