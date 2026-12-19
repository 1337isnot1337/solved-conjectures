# Finite first passage and Galois translates of the discriminant test

Let $`P`$ be a reduced reciprocal unit polynomial of degree $`n`$, irreducible and nontorsion. Write $`h=\log M(P)`$ and $`D=\log|\mathrm{disc}(P)|/(2n)`$. For a root $`z_i`$, set $`\xi_i=z_i/\bar z_i`$ and $`r_i=\exp(-L|\log|z_i||)`$, where $`L=D/(2Kh)`$. For the flat average over $`1\le m\le K`$ or over $`K/2<m\le K`$, collect the weights $`e^{-j/(4n)}/j`$, $`1\le j\le16n`$, at $`\ell=mj`$, dividing by the number of dilations. Denote the resulting nonnegative weights by $`b_\ell`$ and their sum by $`W=\log n+O(1)`$. The angular statistic and its natural mean over positive integer times are

```math
 \begin{gathered}
 F(v)=\frac1{2n}\sum_\ell b_\ell
 \left(\sum_i r_i^{2\ell}-\left|\sum_i r_i^\ell\xi_i^{\ell v}\right|^2\right),
 \\ \mu=-\frac1{2n}\sum_\ell b_\ell
 \sum_{\substack{i\ne j\\(\xi_i/\xi_j)^\ell=1}}(r_i r_j)^\ell .
 \end{gathered}
```

For any $`a>\mu`$ the first positive integer $`v`$ with $`F(v)<a`$ is at most

```math
             1+\left\lfloor\frac{\mu-F(0)}{a-\mu}\right\rfloor .         \tag{1}
```

More generally, this is an upper bound for the size of any finite set of integer times every nonzero difference of which passes $`F\ge a`$. No Diophantine separation of the angles enters (1). The bound uses the actual angular coincidences at the frequencies in the test. [The all-signature angular test and its arithmetic initial run](an-initial-run-on-the-actual-angular-torus-in-every-reciprocal-signature.md).

Indeed, expand the square and cancel the diagonal. The function $`\mu-F(v)`$ is a nonnegative linear combination of the real parts of nonconstant characters of $`\mathbb Z`$. Summing such a character at all differences in a finite set $`Z`$ gives $`|\sum_{x\in Z}\chi(x)|^2\ge0`$. For a set of $`s`$ times satisfying the difference condition, the same sum for $`\mu-F`$ is at most $`s(\mu-F(0))-s(s-1)(a-\mu)`$. For the first-passage assertion apply this inequality to $`Z=\{0,1,\ldots,T\}`$ if the first $`T`$ times pass. This is the finite Fejér argument for an interval. The inequality for general positive definite functions is sharp: for $`F(v)=-\sum_{j=1}^{s-1}\cos(2\pi jv/s)`$ the mean vanishes, $`F(1)=\cdots=F(s-1)=1`$ and (1) gives exactly $`s`$ at $`a=1`$.

## Size of the two terms

Fix a ceiling on $`M(P)`$ and take $`n\to\infty`$. The numerator of (1) satisfies, uniformly in $`K`$ and in the choice of the two averages,

```math
                  \mu-F(0)=(1/2+o(1))\,n\log n.                         \tag{2}
```

In fact $`\sum_i|\log|z_i||=2h`$, so $`\sum_i r_i^{mj}\ge n-Dj`$ for $`m\le K`$. Keep $`1\le j\le n/(2\max(D,1))`$ in the negative of the expression at zero. In this range the squared sum divided by $`2n`$ is at least $`n/2-Dj`$, and the subtracted diagonal is at most $`1/2`$. The Abel weights differ from $`1/j`$ by at most $`1/(4n)`$. On the entire remaining range the terms from distinct pairs at zero are nonnegative. Thus

```math
 \frac n2\log n-O\bigl(n(1+\log(2+D))\bigr)
 \ \le\ -F(0)\ \le\ \frac n2\log n+O(n).
```

Here $`D\le(\log n)/2+h`$ by Hadamard. To bound $`|\mu|`$, let $`R`$ be the number of real roots and $`q`$ the number of off-circle nonreal quadruples. Distinct angular groups are pairwise independent on the rotation closure for all large degrees at bounded measure, by the Galois block theorem; moreover $`R\ll\sqrt{n\log n}`$ at that ceiling. The deterministic real phases and internal coincidences in each quadruple therefore give $`|\mu|\ll(1+R^2/n)\log n\ll(\log n)^2`$. This proves (2). In particular the radial weights cannot give a smaller order of magnitude for the zero-time penalty near measure one. [Angular independence and real-root estimate](an-initial-run-on-the-actual-angular-torus-in-every-reciprocal-signature.md#the-angles-in-the-splitting-field).

For $`a=D/3`$ the denominator satisfies $`a-\mu\gg D+(q+R^2)\log(n)/n`$ for all sufficiently large degrees. To see the gain, keep $`j\le J=\lfloor n^{1/16}\rfloor`$ in the mean. Every quadruple has four ordered coincident pairs among distinct roots. Replacing their radial factors by one costs $`O(DJ/n)=o(1)`$ after harmonic weighting and normalization, since the total loss at $`mj`$ is $`O(Dj)`$. For the real roots their sum of radii to power $`mj`$ is at least $`R-Dj`$. If $`R>2DJ`$ this gives a coincident-pair sum at least $`R^2/4-R`$ at each of these frequencies. If $`R\le2DJ`$ the whole claimed real gain is $`o(1)`$. The lower bound $`D>3/4`$ in large degree absorbs all these errors. In particular (1) gives an unconditional first passage on the scale

```math
       O\!\left(\frac{n\log n}{D+(q+R^2)\log(n)/n}\right).
```

This upper bound retains degree dependence. Positive density of late failures and a finite upper bound of this size do not give the desired bound $`O(D)`$ on the initial run.

## How many angular coordinates can Galois conjugation change?

Let $`c`$ be ordinary complex conjugation on the splitting field. For a conjugate involution $`c'=g c g^{-1}`$ form new unit phases by taking the complex phase of $`z_i/c'z_i`$ at every native root label. This keeps the same radial weights. On each inverse-pair label where both involutions act by inversion the new phase equals the original $`\xi_i`$. The labels where $`c`$ fails to act by inversion consist of the $`R/2`$ real inverse pairs and two labels per nonreal off-circle quadruple. All conjugates $`c'`$ have the same number. Hence at most $`4(R/2+2q)`$ individual root phases change in one comparison. For a Salem number, the sole possible change is that one native compact inverse pair acquires phase one; the positive and negative powers on the real pair already have phase one.

More generally, take the componentwise product of $`s`$ such phase assignments raised to integer exponents with sum $`k`$. At time $`v`$, this product agrees with the native phase assignment at time $`kv`$ outside at most $`2(s+1)(R/2+2q)`$ root labels. If two assignments differ on at most $`b`$ roots then their weighted sums at every frequency differ by at most $`2b`$. When $`F(kv)\ge0`$, the native squared-sum budget at that time is at most $`nW`$. Weighted Cauchy–Schwarz then bounds the change in the statistic by

```math
                       2bW/\sqrt n+2b^2 W/n.                             \tag{3}
```

Consequently the product at time $`v`$ passes at $`D/4`$ whenever $`F(kv)\ge D/3`$ and $`(s+1)(R+q)=o(\sqrt n/\log n)`$. The initial run supplies this hypothesis for $`1\le |kv|\le D/(4Kh)`$, since $`F`$ is even. A zero total exponent compares the product with $`F(0)\le0`$. In particular a single conjugation, or a sparse product with total exponent $`1`$ or $`-1`$, preserves the stated threshold throughout the forced Salem run.

## Galois-equivariant monomial differences in the Salem case

For a degree-$`2d`$ Salem number with $`d\ge2`$ let $`\Gamma`$ be the group generated by all its roots. Choose one orientation from each inverse pair. These $`d`$ generators are multiplicatively independent: to test one exponent in a putative relation, send its generator to the expanding real root. All the other selected generators go to compact conjugates. The same proof excludes a nontorsion product equaling a root of unity, so $`\Gamma`$ is free on the selected roots.

Every Galois-equivariant map from the native signed root labels into $`\Gamma`$ takes the form $`z\mapsto z^k`$ for one integer $`k`$. To prove this, complex conjugation fixes the real pair pointwise and inverts every other label. Its conjugates give the analogous involution for each selected inverse pair. Products of two give simultaneous inversion at any two selected pairs, fixing every other root. If $`d\ge3`$, the stabilizer of a given signed root includes such flips on every pair of other labels; a monomial fixed by that stabilizer has zero exponent on every other label. For $`d=2`$ the conjugate involution which fixes the designated signed root already flips the other label. Transitivity on the signed roots transports the resulting exponent to every label.

Thus equivariant integral monomials in conjugates produce precisely the original power marks. If their nontrivial pairwise quotients all have logarithmic Mahler measure at most $`A`$, there can be at most $`1+\lfloor A/h\rfloor`$ distinct marks, since the quotient at the real label has measure $`|k-l|h`$. The upper bound is attained by consecutive powers. In particular passing to arbitrary equivariant monomials on the same labels cannot enlarge the set of differences available at a fixed arithmetic measure budget. This assertion concerns monomials in the native roots; resultants involving other algebraic numbers require separate estimates.
