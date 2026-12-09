# How often the degree count grows at the plastic number

Let $`\theta=1.324717957\ldots`$ be the real root of $`T^3-T-1`$. Write $`a_d(\gamma)`$ for the dyadic prime mean at first relation degree $`d`$. It counts the degree-$`d`$ monic irreducible nontorsion unit polynomials whose binary support growth rate is strictly below $`\gamma\ln2`$. Let $`\tau(m)`$ denote the number of positive divisors of $`m`$. For $`\log_2\theta\le\gamma<1`$ there is an absolute constant $`c>0`$ such that, for every $`m\ge1`$,

```math
                       a_{2m}(\gamma)\ge c\,\tau(m)-2.                    \tag{1}
```

In particular, on a set of relative natural density one among the even integers $`N`$, the count is at least $`(\ln N)^{\ln2-o(1)}`$. For every fixed positive integer $`k`$ the degrees with $`a_N(\gamma)\ge k`$ have lower natural density and lower Abel density at least $`1/2`$. The ordinary mean of $`a_N(\gamma)`$ over all degrees through $`X`$ is $`\gg\ln X`$. All these conclusions hold at the endpoint $`\gamma=\log_2\theta`$. [The fixed-degree prime mean](counting-low-support-multipliers-of-each-first-relation-degree.md)

## A Salem unit for each of the required degrees

For $`n\ge10`$ the Coxeter polynomial

```math
 E_n(T)=\frac{T^{n-2}(T^3-T-1)+T^3+T^2-1}{T-1}
```

has one Salem factor, with a unique root $`\lambda_n>1`$ outside the closed unit disk. The displayed numerator is positive for all real $`T\ge\theta`$, so $`1<\lambda_n<\theta`$. Gross, Hironaka and McMullen prove that $`E_n`$ itself is irreducible if $`n\equiv2\pmod{30}`$. We also use the degrees of the Salem factors when $`E_n`$ has cyclotomic factors. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollaries 1.2–1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2)

In particular every $`d\ge10`$ divisible by 10 or 18 occurs as a Salem factor degree. Here is the finite check using their theorem. The cyclotomic degree $`b(n)`$ is the sum of the weights in the last row for the congruences $`n\equiv r\pmod q`$ satisfied in each column.

| $`q`$ | 2 | 3 | 5 | 8 | 12 | 18 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $`r`$ | 1 | 0 | 4 | 5 | 6 | 7 | 8 |
| Weight | 1 | 2 | 4 | 4 | 4 | 6 | 8 |

The Salem degree is $`n-b(n)`$ and $`b`$ has period 360. For each residue $`d`$ divisible by 10 or 18, the following check finds $`0\le j\le6`$ with $`b(d+j)=j`$. Thus the polynomial at index $`n=d+j`$ realizes the required degree.

```python
terms = [(2, 1, 1), (3, 0, 2), (5, 4, 4), (8, 5, 4),
         (12, 6, 4), (18, 7, 6), (30, 8, 8)]

def cyclotomic_degree(n):
    return sum(weight for modulus, residue, weight in terms
               if n % modulus == residue)

for step in (10, 18):
    assert all(any(cyclotomic_degree(d + j) == j for j in range(7))
               for d in range(0, 360, step))
```

## Keeping distinct factors at a common degree

Let $`\lambda`$ be any of these Salem numbers of degree $`d`$ and put $`K=\mathbb Q(\lambda)\subset\mathbb R`$. The roots of unity in $`K`$ are $`\{\pm1\}`$. In the free abelian group of units modulo torsion, divide the class of $`\lambda`$ by its largest positive integer divisor. Choose the sign of the resulting unit $`u`$ to be positive, so that $`\lambda=u^e`$ for an integer $`e\ge1`$ and $`u>1`$. Then $`\mathbb Q(u)=K`$, and exactly one conjugate of $`u`$ lies outside the closed unit disk, namely $`u`$ itself. Indeed raising its conjugates to the $`e`$th power gives the distinct conjugates of $`\lambda`$. Thus $`\ln M(u)=\ln\lambda/e<\ln\theta`$.

For every $`h\ge1`$, if $`z^h=u`$ and $`b=[K(z):K]`$, then $`N_{K(z)/K}(z)^h=u^b`$. The norm is a unit, and the primitivity just proved gives a homomorphism from the unit group of $`K`$ to $`\mathbb Z`$ taking $`u`$ to one. Hence $`h\mid b`$, and $`b=h`$. The same argument applies to $`-u`$. If $`P_+`$ and $`P_-`$ are the minimal polynomials of $`u`$ and $`-u`$, both $`P_+(T^h)`$ and $`P_-(T^h)`$ are therefore irreducible of degree $`dh`$. Their Mahler measure is $`M(u)`$ by taking all $`h`$th roots of each conjugate. Their binary support growth rate is at most $`\ln M(u)`$, by the fixed-unit lattice estimate. This gives the strict inequality required by the prime mean even when $`\gamma=\log_2\theta`$. [Binary support bound](counting-low-support-multipliers-of-each-first-relation-degree.md#why-one-degree-at-a-time-suffices-for-lehmer)

Each of $`P_+`$ and $`P_-`$ has just one exterior root, and those roots have opposite signs, so the two polynomials are distinct. The gcd of the occupied exponents of each polynomial is one, since a larger gcd would give a rotation symmetry of the roots and hence more than one exterior root. In $`P_\pm(T^h)`$ this gcd is exactly $`h`$. At a fixed final degree $`N`$, the exponent gcd therefore recovers $`h`$ and then the original degree $`d=N/h`$. Every realized $`d\mid N`$ supplies two different polynomials, with no duplication between the degrees.

## Counting divisors in the eligible degrees

Let $`G=(\mathbb Z/15\mathbb Z)^\times`$, of order eight and exponent four. For every $`M`$ coprime to 15, at least $`7^{-7}\tau(M)`$ of its divisors are one modulo 15. To see this, choose a uniform divisor by choosing, independently for each prime $`p^a\parallel M`$, an exponent uniformly in $`\{0,\ldots,a\}`$. Each residue attained by $`p^j`$ at one step has probability at least $`1/7`$. In fact if $`p`$ has order $`k\le4`$ modulo 15, the positive residue counts are either all one when $`a+1<k`$, or at least $`\lfloor(a+1)/k\rfloor`$ otherwise. Start the product at the identity. At a step that enlarges its support, its smallest positive point probability drops by at most a factor of seven. At a step that keeps the support fixed, each translate by an allowed multiplier equals that support, since the multiplier one is allowed and translation preserves cardinality. Averaging these translates cannot lower the smallest point probability. The support can grow at most seven times and always contains the identity.

Apply this count to $`N=2m`$. If $`5\mid m`$, at least $`\tau(m)/2`$ divisors $`t\mid m`$ are multiples of five. Each $`d=2t`$ is then at least ten and is realized above. If $`9\mid m`$, at least $`\tau(m)/3`$ divisors are multiples of nine, and each $`2t`$ is again realized. In the remaining case remove the possible single factor of three from $`m`$ to get a number $`M`$ coprime to 15 with $`\tau(M)\ge\tau(m)/2`$. Every divisor $`t\equiv1\pmod{15}`$ of $`M`$ gives $`2t\equiv2\pmod{30}`$. Only $`t=1`$ falls below the degree cutoff. Counting both signs proves (1), for example with $`c=7^{-7}`$.

Finally $`\tau(m)\ge2^{\omega(m)}`$, where $`\omega`$ counts distinct prime divisors. The Hardy–Ramanujan normal order $`\omega(m)\sim\ln\ln m`$ on a set of density one gives the stated growth on even degrees. For each fixed $`k`$, write $`B(X)`$ for the number through $`X`$ with $`a_N(\gamma)\ge k`$. Then $`B(X)\ge(1/2-o(1))X`$ and summation by parts gives the lower bound $`1/2`$ for the lower limit of $`(1-r)\sum_{N\ge1}r^{N-1}\mathbf1_{\{a_N(\gamma)\ge k\}}`$ as $`r\uparrow1`$. The ordinary mean bound follows from $`\sum_{m\le Y}\tau(m)=\sum_{j\le Y}\lfloor Y/j\rfloor\gg Y\ln Y`$. [Hardy and Ramanujan, Theorem B′](https://ramanujan.sirinudi.org/Volumes/published/ram35.html)
