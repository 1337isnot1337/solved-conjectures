# How additive doubling limits survival in the affine graph

On the residues modulo a prime $`p`$, draw the arrows $`z\mapsto xz`$ and $`z\mapsto xz+1`$ with equal probability, where $`x\ne0`$. For a nonempty set $`A`$ let $`r`$ be the spectral radius of the transition matrix killed on leaving $`A`$. Write $`k=|A|`$, $`D(B)=|B+B|/|B|`$ for every nonempty $`B\subseteq A`$, and $`t=\lceil\ln(2k)/\ln(3/2)\rceil`$. Suppose $`r\ge3/4`$, $`\varphi(\mathop{\mathrm{ord}}_p x)\ge t`$ and $`k\ln(2k)\le c\ln p`$ for a sufficiently small absolute $`c>0`$. There is a nontorsion algebraic unit of degree $`d`$ whose minimal polynomial vanishes at $`x`$ modulo $`p`$, for which

```math
                         (2r)^d\le D(A)^2.
```

In fact, take the stationary measure $`\mu`$ of the maximal-entropy path process on a strongly connected component attaining $`r`$. For any nonempty $`B_1,\ldots,B_J\subseteq A`$, put $`\theta=\mu(\bigcup_i B_i)`$ and $`s=-\ln r`$. Then

```math
  \theta\left[d\ln2-\ln\!\left(\sum_{i=1}^J D(B_i)^2\right)\right]
       \le ds+h_2(\theta),
  \qquad h_2(u)=-u\ln u-(1-u)\ln(1-u).
```

Along a sequence with $`r\to1`$, the unit can be taken with $`\ln M\le(1+o(1))s`$, so $`d\to\infty`$. In particular every set carrying a fixed positive fraction of this stationary measure has doubling at least $`2^{(1-o(1))d/2}`$. Yet to test the full Lehmer conjecture one may restrict the trapping sets to single proper boxes in the consecutive powers of $`x`$, with freely varying rank. The construction below works with one prescribed box per rank. [Small-set escape and the bound on the marked factor](closed-binary-walks-and-the-spectral-radius-on-small-sets.md#a-quantitative-escape-bound-in-terms-of-the-number-of-vertices)

## Lifting both the arrows and the additive relations

Take a row of the killed matrix to power $`t`$ with sum at least $`r^t`$. It supplies at least $`(2r)^t\ge2k`$ surviving digit words from one starting vertex. Two end together. Subtract their binary polynomials, strip the initial power of the variable and normalize the sign to obtain a monic signed polynomial of degree below $`t`$ with unit constant coefficient. Choose any monic irreducible factor vanishing at $`x`$ modulo $`p`$ and call a complex root $`\alpha`$. Its degree $`d`$ is below $`t`$. A cyclotomic factor of index $`j`$ would give $`\mathop{\mathrm{ord}}_p x\mid j`$, contradicting $`\varphi(\mathop{\mathrm{ord}}_p x)\ge t`$. Its logarithmic Mahler measure $`H`$ satisfies $`0\lt H\le\tfrac12\ln t`$ by the coefficient two-norm bound for the signed polynomial. The escape estimate cited above applies to this factor when $`s\to0`$.

For an integer $`h\ge2`$ one can embed the entire labeled graph on $`A`$ into $`K=\mathbb Q(\alpha)`$ while preserving all equalities and inequalities between two sums of up to $`h`$ vertices of the same length, provided

```math
                 (k+1)\,[d\ln(2h+3)+H]<\ln p .
```

Give the $`k`$ vertices unknown values $`y_i`$ and introduce a scalar $`v`$. Make a homogeneous linear system with polynomial entries in $`T`$. Include a row $`y_j-Ty_i-bv=0`$ for every actual arrow of label $`b`$ and a row for each actual equality between the indicated sums. Collect the missing arrows, unequal sums, and $`v=0`$ as forbidden equalities. At $`T=x`$ the original residues with $`v=1`$ solve the system and violate each forbidden equality.

For the system alone or with any one forbidden row appended, a square minor $`F`$ has degree at most $`k+1`$ and coefficient one-norm at most $`(2h+3)^{k+1}`$. Indeed the sum, across any row, of the coefficient norms is at most $`2h+3`$, and the determinant expansion is bounded by the product of these sums. If $`F(x)=0`$ but $`F(\alpha)\ne0`$, its nonzero integral norm is divisible by $`p`$ and has magnitude at most $`\|F\|_1^d e^{(k+1)H}\lt p`$. Conversely a minor zero at $`\alpha`$ is zero at $`x`$ by divisibility by its monic minimal polynomial. Hence all these matrices have identical ranks at the two scalars. Each forbidden hyperplane cuts out a proper subspace of the solution space over $`K`$. Finitely many proper subspaces cannot cover that space over an infinite field. Choose a solution outside their union and divide its coordinates by $`v`$. This realizes the induced graph and the full additive pattern, including distinct vertices. In particular every $`B\subseteq A`$ has exactly the same doubling in the model. The stated size assumption implies the norm condition at $`h=2`$.

## Where the sumset theorem enters

In coordinates on the rational power basis $`1,\alpha,\ldots,\alpha^{d-1}`$, the endpoints of the unrestricted fair $`d`$-step walk from any vertex are uniform on a translate of the ordinary binary cube. For every finite nonempty set $`B`$ in the model and every such cube $`Q`$, one has

```math
                          |B\cap Q|\le D(B)^2 .
```

Indeed put $`U=B\cap Q`$. For nonempty $`U`$ in a quasicube, the infimum of $`|Y+Z+U|/\sqrt{|Y||Z|}`$ over finite nonempty $`Y,Z`$ equals $`|U|`$. When $`U\subseteq B`$ this infimum is at most $`D(B)^2`$. Both statements apply after a common translation and clearing the finitely many coordinate denominators, since a binary box with equal positive integer steps is a quasicube. The empty intersection also satisfies the inequality. [Matolcsi, Ruzsa, Shakan and Zhelezov](https://arxiv.org/abs/2003.04075) · [Pálvölgyi and Zhelezov, Lemma 1.1 and Theorem 3.2](https://arxiv.org/pdf/2003.04648)

The maximum row sum of the killed matrix to power $`d`$ is at least $`r^d`$. It is at most $`D(A)^2/2^d`$ because the endpoint must belong to $`A`$. This proves the first bound. For the stationary bound take a positive Perron right eigenvector $`w`$ on the chosen component. On each internal labeled edge $`i\to j`$ use probability $`w_j/(2rw_i)`$. The eigenvector equation makes this a stochastic matrix. Start in its stationary law. Relative to independent fair arrows from the same start, the log likelihood ratio of a path of length $`d`$ is $`ds+\ln w_{\mathrm{end}}-\ln w_{\mathrm{start}}`$, of mean $`ds`$. The stationary endpoint hits the union with probability $`\theta`$, while the independent endpoint hits it with probability at most $`2^{-d}\sum_i D(B_i)^2`$, uniformly over the start. Relative entropy on this event gives the claimed inequality, including the conventions at zero mass.

## Only one prescribed box per rank is needed

Choose any integer function $`L(j)\ge1`$ tending to infinity, however slowly, and an integer cutoff $`K(p)\to\infty`$ with $`K(p)\le\lceil\ln\ln p\rceil`$ eventually. For each rank $`j`$ let $`b_j=u!`$, where $`u`$ is the largest integer with $`u!\le\sqrt{L(j)}`$. At a given prime and mark test only the following set for that rank, with $`L=L(j)`$:

```math
 A_j(x)=b_j^{-1}\left\{\sum_{i=0}^{j-1}v_i x^i:\ v_i\in\mathbb Z,\quad |v_i|\le L\right\}.
```

Test it when $`b_j`$ is invertible modulo $`p`$, $`(2L+1)^j\le K(p)`$, and distinct coefficient vectors of the doubled box $`[-2L,2L]^j`$ give distinct residues. Its doubling is exactly $`((4L+1)/(2L+1))^j`$. Lehmer's conjecture is equivalent to the existence of a positive constant gap below one for the killed radii of these prescribed boxes, at all sufficiently large primes and all marks of order greater than $`\sqrt p`$. The only parameter selected after the prime and the mark are given is the integer $`j`$.

In fact the limit superior of the largest eligible radius at a prime, with an empty maximum set to zero, is $`e^{-e_*}`$. Here $`e_*`$ is the infimum, over all nontorsion algebraic units $`\beta`$, of the limiting fair peak-atom exponent $`e(\beta)=\lim_m(-1/m)\ln\max_z\Pr(Y_m(\beta)=z)`$. The upper bound follows from the small-set theorem for arbitrary vertex sets. For the converse fix $`\beta`$ and $`\epsilon>0`$. By concatenation one can choose $`m`$ with $`E_m/m\lt e(\beta)+\epsilon`$, where $`E_m`$ is minus the log of its largest width-$`m`$ endpoint mass. Every word realizing this endpoint closes at one common starting point since $`\beta^m\ne1`$. Concatenating those loops proves that the finite set $`B`$ of their vertices has killed radius at least $`e^{-E_m/m}`$. [Small-set supremum, equivalence with Lehmer and high-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Write $`d=[\mathbb Q(\beta):\mathbb Q]`$. Enclose $`B`$ in $`b^{-1}\sum_{i\lt d}[-M,M]\beta^i`$ with integer coefficients, for fixed positive integers $`b,M`$, by clearing the denominators in the power basis. For arbitrarily large odd primes $`l`$, take $`\alpha`$ with $`\alpha^l=\beta`$ and degree $`j=dl`$. Indeed a nontorsion unit is an $`l`$th power in its field for only finitely many primes $`l`$, by the finitely generated unit group. If $`T^l-\beta`$ had a proper factor there, the product $`c`$ of the roots in that factor would have $`c^l=\beta^a`$ with $`1\le a\lt l`$. Bézout would make $`\beta`$ an $`l`$th power.

In coordinates $`\sum_{h\lt l}\alpha^h z_h`$ with $`z_h\in B`$, one arrow cyclically rotates the coordinates and replaces the last by $`\beta z_{l-1}`$ plus its digit. In $`l`$ steps each coordinate updates once, so the killed $`l`$-step matrix on the product set is the $`l`$-fold tensor product of the original killed matrix on $`B`$. Its one-step radius at $`\alpha`$ therefore equals the radius at $`\beta`$ on $`B`$. The coordinates in the $`j`$-element power basis have the same common denominator $`b`$ and numerators bounded by $`M`$, since their indices are $`h+li`$. For all sufficiently large such $`j`$, one has $`b\mid b_j`$ and $`L(j)/b_j\ge\sqrt{L(j)}\ge M/b`$. The one prescribed box therefore contains the product. [Product formula at radicals](the-exact-size-exponent-of-a-forward-trap-at-radical-roots.md)

Fix this rank before taking reductions. All sufficiently large degree-one reductions preserve distinctness in the doubled box by the nonzero norms of finitely many differences. They also preserve all the internal labeled paths just used. A positive proportion of primes in every sufficiently large dyadic interval admit such a reduction of order greater than $`\sqrt p`$ by the high-order result linked above. The fixed box size eventually falls below $`K(p)`$. Taking $`\beta`$ arbitrarily close in rate to $`e_*`$ proves the stated limit superior. For any fixed threshold strictly below that supremum, eligible boxes exceeding the threshold occur on a positive proportion of the primes in every sufficiently large dyadic interval.

## Bounded side length gives a uniform gap at every prime

There is a purely finite distinction when the side is bounded. Suppose the doubled box on the first $`j`$ powers is injective at radius $`2L`$, where $`L\ge1`$. Then **every** nonempty $`A`$ of at most $`(2L+1)^j`$ vertices, for every prime and every nonzero multiplier, satisfies

```math
                      r_A\le (2/3)^{1/(16L^2)}.
```

To see this take $`n=16L^2 j`$, $`h=8L^2`$ and $`D=4L+1`$. Partition the $`n`$ digits into $`2h`$ consecutive blocks of $`j`$ sites. Each is a nonzero scalar multiple of the original prefix and passes the $`D`$-digit injectivity test. The colored digit estimate bounds the largest fair endpoint atom by $`B^j`$, where $`B=D^{-1}\sum_{a=0}^{D-1}\cos^{2h}(\pi a/D)`$. The cosine bound $`|\cos(\pi v)|\le\exp(-\pi^2\|v\|_{\mathbb R/\mathbb Z}^2/2)`$ gives

```math
  (2L+1) B\le \frac35\left(1+2\sum_{u\ge1}e^{-8\pi^2u^2/25}\right)<\frac23.
```

Here $`D\le5L`$ and the series is at most $`1/(e^{8\pi^2/25}-1)<1/18`$. Every unrestricted row is a translate of that endpoint law. Survival requires ending inside $`A`$, hence $`r_A^n\le|A| B^j\le(2/3)^j`$. Equivalently, if a trap of size $`k\ge2`$ exceeds the claimed radius, then the first $`\lceil\ln k/\ln(2L+1)\rceil`$ powers have a nonzero modular relation with all coefficients of magnitude at most $`4L`$. [Colored digit estimate, equation (1)](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#from-colored-digit-boxes-to-ordinary-bits)

The power $`L^{-2}`$ is attained in order of magnitude across all nonzero multipliers. At $`x=-1`$, take $`j=1`$, $`A=[-L,L]`$ and $`p>4L+2`$. In the order $`0,1,-1,2,-2,\ldots,L,-L`$ the killed chain is the fair nearest-neighbor walk on a path, with a half holding probability at the first vertex and a half killing probability at the last. Its positive eigenvector has entries $`\cos((i+1/2)\pi/(4L+3))`$ for $`0\le i\le2L`$, giving radius $`\cos(\pi/(4L+3))`$.
