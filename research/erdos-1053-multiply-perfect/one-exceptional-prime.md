# One exceptional prime at maximal order

Let $`I(m)=\sigma(m)/m`$. Can small fractional error and integrality at almost all prime divisors replace exact integrality in Erdős's conjecture? Even checking every prime up to a fixed power arbitrarily close to the first power of the argument leaves the unrestricted maximal order possible.

**Proposition (obstruction to a proof route).** Fix $`0<\theta<1`$. There is a constant $`c_\theta>0`$ such that for every sufficiently large integer $`k`$ there is an integer $`n=n_k`$ satisfying all of the following.

1. The reduced denominator of $`I(n)`$ is a single prime $`q>n^\theta`$.
2. The one-sided error satisfies $`0<k-I(n)<n^{-c_\theta}`$.
3. As $`k\to\infty`$, one has $`k/\log\log n_k\to e^\gamma`$, where $`\gamma`$ is Euler's constant.

In particular, all the local divisibility inequalities for every prime other than $`q`$ hold simultaneously. These integers lie outside the hypothesis of Erdős problem 1053.

### Starting below the prescribed integer

Put $`L_j`$ equal to the least common multiple of the integers from 1 to $`j`$. The prime number theorem gives $`\log L_j\sim j`$. The Euler product and Mertens' theorem give

```math
I(L_j)\sim e^\gamma\log j.
```

Indeed the ratio to the Mertens product is the product, over primes $`p\le j`$, of $`1-p^{-(a_p+1)}`$, where $`a_p`$ is the exponent of $`p`$ in $`L_j`$. For each fixed prime that factor tends to one. The total tail in the logarithm is dominated by a constant times the convergent sum of inverse prime squares. This proves the asymptotic.

Let $`y`$ be the first index with $`I(L_y)\ge k`$. It tends to infinity and must be a prime power. For $`m=L_{y-1}`$ and $`y=p^a`$, the local factor gains exactly $`1/y`$ over its previous value, including the case $`a=1`$. The relative gain is at most $`1/y`$. Consequently $`k\sim e^\gamma\log y`$, $`\log m\sim y`$, and the relative shortfall $`r=k/I(m)-1`$ satisfies $`0<r\le 1/y`$.

### Increasing the precision

We use that, for all sufficiently large real $`x`$, there is a prime in $`(x,x+O(x^{3/4})]`$. This follows from Baker, Harman and Pintz, Theorem 1, by applying their left-hand interval bound at $`x+x^{3/4}`$. [Original paper](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

While $`s=\log(1/r)<y`$, take such a prime $`p`$ just above $`1/r`$ and replace $`m`$ by $`mp`$. The first prime exceeds $`y`$ and the subsequent primes are strictly increasing for large $`y`$, as verified below. Hence $`I(mp)=I(m)(1+1/p)`$. The new shortfall is positive and satisfies

```math
r' = \frac{pr-1}{p+1}\ll r^{5/4}.
```

Thus $`s'=\log(1/r')\ge(6/5)s`$ for all sufficiently large $`y`$, uniformly at every step. Also $`p\le 2/r`$ while $`1/r'>2/r`$ for small $`r`$, proving freshness for the next step. The process terminates. Every prime adjoined has logarithm at most $`s+\log 2`$ with $`s<y`$. The geometric growth of the successive $`s`$ bounds the sum of these logarithms by $`O(y)`$, including when the last step overshoots the stopping threshold. At termination,

```math
\log m\asymp y,\qquad 1/m\le k-I(m)\le k e^{-y}.
```

The lower bound uses that $`km-\sigma(m)`$ is a positive integer.

### Clearing all divisibility conditions but one

Choose a fixed integer $`h\ge 3`$ with $`h/(h+1)>\theta`$. By Linnik's theorem there is a prime $`q\equiv-1\pmod{m^h}`$ with $`q\ll (m^h)^L`$ for an absolute constant $`L`$. The trivial lower bound $`q\ge m^h-1`$ gives $`q>\sigma(m)`$ and $`q>km`$ for large $`k`$. [Least-prime bound, Xylouris](https://www.impan.pl/shop/publication/transaction/download/product/83078)

Set $`n=mq`$. Since $`m\mid q+1`$, all factors of $`m`$ cancel in $`I(n)=\sigma(m)(q+1)/(mq)`$. The prime $`q`$ cannot cancel because $`q>\sigma(m)`$ and $`q\nmid q+1`$. Also $`q>n^\theta`$ for large $`m`$ by the strict choice of $`h`$. Multiplication increases abundancy by $`I(m)/q<1/m`$, so $`0<k-I(n)\le k e^{-y}`$. We have $`\log n\asymp_\theta y`$ by both bounds on $`q`$. This gives the stated power saving for some $`c_\theta>0`$ and preserves the limiting constant $`e^\gamma`$.

### The remaining arithmetic step

For a fixed core $`m`$ with $`I(m)<k`$, extending by a fresh prime $`p`$ reaches $`k`$ exactly if and only if

```math
p\big(km-\sigma(m)\big)=\sigma(m).
```

The short-interval argument makes the relative shortfall small while providing no such exact divisor. The final exceptional prime in the construction is deliberately larger than the possible numerator. The obstruction concerns the strength of a possible proof of #1053. It gives neither an integral example nor an upper bound along integral examples.

The fixed-target distribution of integers with $`\sigma(n)`$ close to a multiple of $`n`$ is studied in [Kwan and Miller, *On the Within-Perfect Numbers*](https://doi.org/10.1093/qmath/haae052). Here the integer target grows, its scale is the unrestricted maximal order, and the reduced-denominator requirement is simultaneous.
