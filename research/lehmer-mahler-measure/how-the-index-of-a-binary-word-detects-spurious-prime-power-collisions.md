# How the index of a binary word detects spurious prime-power collisions

Take a nonzero difference of two binary word polynomials. Remove its initial power of $`T`$ and choose its leading sign to give a monic polynomial $`D`$ with constant coefficient $`\pm1`$. These operations preserve all its root tests on units. Write $`D=\prod_P P^{e_P}`$ over $`\mathbb Q`$. Fix a prime $`p>\deg D`$ and a nonzero residue $`x\bmod p`$. Define $`t_x(D)`$ as the largest $`k`$ for which $`p^k\mid D(y)`$ **for every integral lift** $`y`$ of $`x`$. Define $`e_x(D)=\max_{P(x)=0\bmod p}e_P`$, with empty maximum zero. The latter is the precision explained by a single native factor. Take both depths zero for $`D=1`$.

## Computing the full precision on one residue class

At any integer representative $`a`$ of $`x`$, let $`D^{[i]}(a)`$ be the coefficient of $`Z^i`$ in $`D(a+Z)`$ and take $`v_p(0)=+\infty`$. One has
```math
 t_x(D)=\min_{i\ge0}\big(i+v_p(D^{[i]}(a))\big)
        =\sum_P e_P t_x(P)\ \ge\ e_x(D).                                  \tag{1}
```
Indeed, divide $`D(a+pZ)`$ by the largest power of $`p`$ common to its coefficients. Its nonzero reduction has degree below $`p`$, so at some next digit $`Z`$ it takes a nonzero value. The first identity follows, including independence of $`a`$. Products add the coefficient valuations in (1), since the reduced polynomials multiply in an integral domain. In particular every threshold $`k`$ with $`e_x(D)<k\le t_x(D)`$ records a whole residue class of collisions unexplained by a native $`k`$-fold factor.

For a monic squarefree $`S`$ write $`B_S=\mathbb Z[T]/S`$, $`\theta=T\bmod S`$, and let $`\mathcal O_S`$ be the integral closure in $`\mathbb Q[T]/S`$, the product of the maximal orders of its field factors. Its index counts the flat classes at a single prime with a quadratic weight:
```math
       \sum_{x\in\mathbb F_p}\binom{t_x(S)}2
           \ \le\ v_p([\mathcal O_S:B_S]).                                \tag{2}
```
In (2) include $`x=0`$ using the first definition in (1). To prove it, put $`t=t_x(S)`$ and $`c_i=S^{[i]}(a)`$. For $`1\le k<t`$ set $`q_{x,k}(T)=\sum_{i\ge k}c_i(T-a)^{i-k}`$. Then $`q_{x,k}(\theta)/p^{t-k}`$ is integral. Indeed, at a $`p`$-adic conjugate $`\beta`$ with $`v_p(\beta-a)\ge1`$, each term of the tail has valuation at least $`t-k`$. At $`v_p(\beta-a)<1`$ use $`S(\beta)=0`$ to replace the tail by $`-\sum_{i<k}c_i(\beta-a)^{i-k}`$, where the same bound holds term by term. At primes away from $`p`$ the denominator is a unit.

Modulo $`p`$, the polynomials $`q_{x,k}`$ equal $`\overline S(T)/(T-x)^k`$. They are linearly independent over all the indicated $`x,k`$, by division by $`\overline S`$ and uniqueness of partial fractions. Since their degrees are below $`\deg S`$, they extend to a basis of $`B_S\otimes\mathbb Z_p`$. Dividing those basis elements by the indicated powers of $`p`$ therefore supplies the full sum in (2). For $`k=1`$ the test is also necessary: $`q_{x,1}(\theta)/p`$ is integral exactly when $`p\mid S'(a)`$ and $`p^2\mid S(a)`$ at a reduction root. The unscaled numerator has trace $`S'(a)`$, and norm of absolute value $`|S(a)|^{\deg S-1}`$ when $`S(a)\ne0`$. These identities follow by taking the sum and the product of the values at the roots, with the trace identity extending to $`S(a)=0`$. The necessity follows, and the tail proof gives sufficiency. This is the linear-factor case of Dedekind's index criterion. [Dedekind's index theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf)

Apply (2) to the nonconstant squarefree layers $`S_j=\prod_{e_P\ge j}P`$. By (1), $`t_x(D)-e_x(D)=\sum_j(t_x(S_j)-1)_+`$. The discriminant of the maximal order is a nonzero integer, and the index squared divides the discriminant of $`S_j`$. Consequently
```math
 \sum_{p>\deg D}\ \sum_{x\in\mathbb F_p^\times}
              (t_x(D)-e_x(D))\ln p
 \le \sum_j\ln[\mathcal O_{S_j}:B_{S_j}]
 \le \tfrac12\,\deg D\,(\ln(\deg D)+2\ln M(D)).                           \tag{3}
```
For the last inequality sum Mahler's discriminant estimate over the layers, using $`\sum_j\deg S_j=\deg D`$ and $`M(S_j)\le M(D)`$. The case $`D=1`$ has zero charge. At every prime where the squarefree part $`S_1`$ generates the maximal order locally, $`t_x(S_1)\le1`$ for all $`x`$ by (2), hence $`t_x(D)=e_x(D)`$ at all marks and all precisions, including primes ramified in the fields. At precision two the unexplained roots are exactly the linear index obstructions of $`S_1`$ after discarding the roots of native squared factors: at all remaining marks $`D/S_1`$ is a unit on the residue class. [Mahler's discriminant estimate and squarefree layers](how-many-derivatives-distinguish-all-binary-power-words.md#accounting-for-multiplicity-at-every-prime)

The index can be necessary even at the original width. Take $`p=47`$, $`x=5`$ of order $`46`$, and $`n=\lceil\log_2(p^2)\rceil=12`$. The squarefree signed word
```math
 \begin{aligned}
 D(T)&=(T^5+T^2-1)(T^6+T^2+1)
 \\  &=T^{11}+T^8+T^7-T^6+T^5+T^4-1
 \end{aligned}
```
has two factors with zero value and nonzero derivative at $`5\bmod47`$. Their resultant is $`47`$ and their discriminants are $`3017`$ and $`-61504`$, both prime to $`47`$. Thus $`t_5(D)=2`$, $`e_5(D)=1`$ and $`v_{47}([\mathcal O_D:B_D])=1`$. The two factors need only be squarefree and relatively prime for this conclusion. Here $`5^{23}=-1\bmod47`$ and $`5^2\ne1\bmod47`$.

## How many primes can have appreciable nonnative probability?

On $`X<p\le2X`$ fix $`r\ge2`$ and at each prime take $`n=\lceil r\log_2p\rceil`$ independent fair bits in each of two words. For their nonzero trimmed difference $`D`$ let $`L_{p,k}`$ be the expected number of unit marks with $`e_x(D)<k\le t_x(D)`$, assigning zero leakage to the identical-word event. For $`Q=\ln X`$,
```math
         \sum_{X\lt p\le2X}\ \sum_{k\ge2} L_{p,k}
                       \ \ll_r\ \ln(2+Q).                                 \tag{4}
```
Indeed, at each of the $`O_r(1)`$ widths sample the words before specifying the prime. The signed host has $`M(D)\le\sqrt n`$ by Parseval and Jensen. Sum (3) in expectation and divide by $`\ln X`$. For any $`0<\epsilon\le1`$, at most $`O_r(\epsilon^{-1}\ln(2+Q))`$ primes of the dyad have total leakage greater than $`\epsilon`$. Outside them the same additive error holds for all depths together, even when the selected marks and depths depend on the prime. In units of the normalized prime-power collision mean, a whole downstairs class has weight $`1/p`$.

In particular the density-one gain $`p^{-1}\exp[-c_r Q/F(Q)]`$ for the high-order collision mean holds after discarding only $`\exp[O_r(Q/F(Q))]=X^{o(1)}`$ primes on each dyad, where $`F(Q)=(\ln(3+Q)/\ln\ln(5+Q))^3`$. Use $`\epsilon=\exp[-c_r Q/F(Q)]`$ in (4). The native repeated-factor probability has that bound with an absolute constant at word length $`n`$, and the number of roots per nonzero word is at most $`n`$. Absorb this factor by decreasing the exponent constant. For any remaining nonflat residue class at most $`r-1`$ first digits can continue to a root after removing the common coefficient valuation in (1), so all nonflat classes and the zero difference contribute at most $`(n-1)(r-1)/p^2+2^{-n}`$ to the normalized mean. [Native probability and prime-power mean, (2) and (5)](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md#which-random-polynomials-control-the-fixed-precision-estimate)

## A pointwise separation at exceptionally slow marks

Fix $`r\ge2`$, now write $`Q=\ln p`$, and restrict to $`\mathrm{ord}_p(x)>\sqrt p`$. Let $`E_*(x)`$ be the minimum, over lifts $`y\bmod p^r`$, of minus the log of the largest binary word atom at width $`n=\lceil r\log_2p\rceil`$. If
```math
                       E_*(x)\le cQ/(r\ln(2n)),                           \tag{5}
```
with a sufficiently small absolute $`c`$, every full-class collision at $`x`$ is explained by one marked $`P^r`$, the same $`P`$ for every nonzero word difference. In fact the prime-power inverse gives such a marked nontorsion unit polynomial with $`d=\deg P\ll E_*`$ and $`H=\ln M(P)\ll E_*/n`$. Condition (5) yields $`rd\ln n+nH<Q`$ and $`\ln|\mathrm{disc}(P)|\le d\ln d+2dH<Q`$, so the mark is simple. Choose a lift with $`v_p(P(y))=1`$. The native partition modulo $`P^r`$ equals the prime-power partition at that lift by the finite norm estimate for Hasse derivatives. Conversely every difference divisible by $`P^r`$ is zero at all lifts. [Prime-power inverse and exact lift partitions](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md)

More quantitatively, let $`L^{\mathrm{hi}}_{p,r}`$ count only the high-order marks in $`L_{p,r}`$. For absolute $`c_1,c_2>0`$, at every sufficiently large prime for each fixed $`r`$,
```math
 \frac{L^{\mathrm{hi}}_{p,r}}p
       \ll p^{-1}\exp\!\left[-\frac{c_1Q}{r\ln(2n)}\right]
                              +\exp(-c_2 n).                              \tag{6}
```
Indeed the count of downstairs marks with $`E_*\le z`$ is $`\exp[O(1+z^2/n)]`$ for $`z\le bn`$ with $`b`$ a small absolute constant. Below (5) the leakage vanishes. In each subsequent unit-width band its probability per mark is bounded by $`e^{-E_*}`$, since a full-class collision requires a collision at the minimizing lift. Taking $`b`$ small absorbs the quadratic counting exponent into the negative linear exponent. Above $`bn`$, all normalized terms total at most $`e^{-bn}`$. For every sufficiently large fixed $`r`$ the last term in (6) is $`O(p^{-2})`$. On those prime powers the unconditional all-prime error in replacing flat high-order collisions by native multiple factors is $`O_r(p^{-1}\exp[-c_r Q/\ln Q])`$. At $`r=2`$, (5) still gives pointwise exactness, while (4) controls errors from the remaining marks across primes. [Uniform downstairs count, (4)](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md#a-uniform-bound-over-a-prime-power-ring)
