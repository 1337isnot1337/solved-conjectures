# Precision two at every high-order multiplier

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$, $`q`$ its multiplicative order, and $`Q=\ln p`$. Write $`T_2(p,x)`$ for the least width of three binary polynomials with the same value at $`x`$ for which no lift of $`x`$ modulo $`p^2`$ preserves both equalities. Put $`F(Q)=(\ln(4+Q)/\ln\ln(4+Q))^3`$. At every sufficiently large prime, simultaneously for all $`x`$ with $`\varphi(q)>Q`$,

```math
             T_2(p,x)\ll QF(Q)\ln(2+F(Q)).                           \tag{1}
```

**Lehmer's conjecture is equivalent to $`T_2(p,x)=O(\ln p)`$ at every sufficiently large prime and every mark of order greater than $`\sqrt p`$.** The same equivalence holds if the bound is required on one set of primes of relative density one. In the forward direction even the weaker order condition $`\varphi(q)>Q`$ suffices. The three words can be required to be distinct.

At a common width $`N`$ satisfying the upper estimate in (1), or $`N=O(Q)`$ under Lehmer, take any endpoint fiber modulo $`p`$ of fair mass at least $`p^{-5/4}`$. Fix any word in this fiber and choose two others independently and uniformly there. The probability that the three are distinct and have no common lift is at least $`1-5p^{-1/2}`$. These fibers have total fair mass at least $`1-p^{-1/4}`$. [Three-word test and converse from fixed sources](three-subsets-with-one-prime-sum-and-no-common-prime-power-lift.md#existence-at-every-multiplier-and-the-converse)

## The two alternatives for the evaluation lattice

Let $`A`$ be a finite commutative local ring with identity, of size $`p^\ell`$ and residue field $`\mathbb F_p`$. Let a unit $`\beta`$ generate $`A`$ as a ring over the integers and reduce to $`x`$. The first $`\ell`$ powers starting with one span $`A`$ additively. Until the span stabilizes each new power increases its order by a factor at least $`p`$, and stabilization makes the span invariant under $`\beta`$.

Take $`w\ge1`$, $`b=\lfloor\ell Q/w\rfloor`$ and suppose $`\varphi(q)>b`$. Let $`g`$ be the infimum of $`\ln2`$ and of the numbers $`I(H(P))`$ for all monic irreducible nontorsion unit polynomials $`P`$ of degree at most $`b`$ with $`P(x)=0\bmod p`$. Here $`H(P)=\ln M(P)`$ and $`I(H)=v\mathop{\mathrm{arctanh}}v-H`$, with $`v=\sqrt{1-e^{-2H}}`$. The term $`\ln2`$ applies even if there is no such polynomial. Every native atom at width $`j`$ modulo $`P`$ is at most $`e^{-jI(H(P))}`$. We have $`I(H)\gg\min(H,1)`$. Dobrowolski's bound gives $`g\gg1/F(2+b)`$, and under Lehmer $`g`$ has a positive lower bound independent of all these parameters. [Native atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

For $`t\ge\ell`$, the lattice $`K_t`$ of integral coefficient vectors evaluating to zero at $`\beta`$ has determinant $`p^\ell`$. Among its primitive sublattices take $`M_t`$ minimizing $`\ln\det M_t-w\,\mathop{\mathrm{rank}}M_t`$, with largest rank in a tie. Write $`V_t`$ for its real span, $`b_t`$ for its codimension and $`\Gamma_t`$ for the orthogonal projection of $`K_t`$ off $`V_t`$. Comparison with primitive kernels shows each rank-$`i`$ orthogonal quotient of $`M_t`$ has determinant at most $`e^{wi}`$. Comparison with saturated inverse images shows every rank-$`i`$ sublattice of $`\Gamma_t`$ for $`i>0`$ has determinant greater than $`e^{wi}`$. Since $`\det M_t\ge1`$ and $`\det M_t\det\Gamma_t=p^\ell`$, we get $`b_t\le b`$. Padding by zero at either end maps $`V_t`$ into $`V_{t+1}`$: projecting a contrary image of $`M_t`$ off the latter contradicts the two determinant inequalities by contraction. These arguments use the evaluation kernel and multiplication by $`\beta`$. [Determinant filtration and padding](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

Put $`a_w=-\ln(1-\exp[-e^{2w}/(4\pi\mathrm e)])`$. Choose an integer $`t_0\ge b+\ell`$ with $`t_0g>\ell Q+ba_w`$. Then at some width $`t\in[t_0,t_0+b+1]`$ we have $`b_t=0`$. To prove this, whenever $`t\ge t_0`$, the sum $`V_t+TV_t`$ has dimension at least $`1+\dim V_t`$ by top degree, so $`b_t`$ is nonincreasing. If it stays positive throughout the interval, two consecutive positive values agree. There $`V_t`$ consists of a primitive polynomial $`D`$ times all real polynomials of degree below $`\dim V_t`$, and $`\deg D\le b_t`$. Indeed $`\dim(V_t+TV_t)=1+\dim V_t`$. For dimension greater than one the space of $`f\in V_t`$ with $`Tf\in V_t`$ has codimension one, and together with its shift spans $`V_t`$. Induct on the dimension using rationality of the subspaces.

At this positive codimension $`\det M_t<p^\ell`$. Thus $`V_t\cap\mathbb Z^t`$ has proper image in $`A`$, since otherwise its evaluation kernel $`M_t`$ would have index $`p^\ell`$ there. It contains $`D,TD,\ldots,T^{\ell-1}D`$. If $`D(\beta)`$ were a unit, their values would span $`A`$ additively. Hence $`D(\beta)`$ belongs to the maximal ideal, so $`D(x)=0\bmod p`$. Some primitive nonmonomial irreducible factor $`P\mid D`$ is marked at $`x`$. A cyclotomic factor of order $`s`$ would give $`q\mid s`$ and $`\deg P=\varphi(s)\ge\varphi(q)>b`$.

Let $`W`$ be the difference of independent fair binary words of width $`t`$ and $`\Pi`$ the projection off $`V_t`$. For $`z\in\Gamma_t`$ the projected atom estimate gives $`\Pr(\Pi W=z)\le e^{-\|z\|^2/2}\Pr(\Pi W=0)`$. Here $`\Pi W=0`$ implies $`P\mid W`$. The Gaussian bound for a lattice all of whose rank-$`i`$ sublattices have determinant at least $`e^{wi}`$ gives

```math
 \Pr(W(\beta)=0)\le\Pr(P\mid W)\sum_{z\in\Gamma_t}e^{-\|z\|^2/2}
                  \le\Pr(P\mid W)e^{a_w b_t}.                        \tag{2}
```

The left side is at least $`p^{-\ell}`$ by Cauchy–Schwarz. A nonunit or nonmonic irreducible factor permits only the identically zero signed word, since trimming a nonzero signed word gives a monic polynomial with unit constant term up to sign. In this case $`\Pr(P\mid W)=2^{-t}`$. Otherwise the native atom bound gives $`\Pr(P\mid W)\le e^{-tg}`$. Thus (2) forces $`tg\le\ell Q+ba_w`$, contradicting the choice of $`t_0`$. [Projected atom inequality](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom) · [Weakly stable Gaussian mass bound, Corollary 4.4 and (4.6)](https://arxiv.org/pdf/2610.29238#page=19)

## Dispersion across consecutive binary blocks

At the resulting width $`t`$ all rank-$`i`$ sublattices of $`K_t^*`$ have determinant at least $`e^{-wi}`$ by duality from the quotient bound. For an additive character $`\chi`$ of $`A`$ choose the centered vector $`v_\chi`$ whose entries are the arguments in turns of $`\chi(\beta^i)`$, $`0\le i<t`$. These are distinct members of $`K_t^*`$ because the powers span $`A`$. The squared binary Fourier moduli satisfy $`F_t(\chi)=\prod_i\cos^2(\pi v_{\chi,i})\le e^{-4\|v_\chi\|^2}`$. If $`u_j`$ is the collision probability at width $`j`$, then for every positive integer $`k`$

```math
 p^\ell u_{kt}
 \le\sum_\chi F_t(\chi)^k
 \le\sum_{v\in K_t^*}e^{-4k\|v\|^2}
 \le(1-e^{-c_w k})^{-t},\qquad c_w=\frac{2e^{-2w}}{\pi\mathrm e}.           \tag{3}
```

The first bound follows by Fourier inversion and Hölder on $`k`$ consecutive blocks, since multiplication by $`\beta^t`$ permutes the characters. The last bound applies the same Gaussian estimate to $`e^w K_t^*`$. For $`0<\epsilon\le1/2`$ take $`k=\lceil c_w^{-1}\ln(2+2t/(\epsilon Q))\rceil`$. Using $`-\ln(1-z)\le2z`$ for $`0\le z\le1/2`$ gives $`p^\ell u_{kt}\le p^\epsilon`$. At width $`2kt`$, concatenating two independent width-$`kt`$ words gives largest atom at most $`u_{kt}`$ by Cauchy–Schwarz. This peak can only decrease upon appending independent digits. In particular for fixed $`\ell,w`$ we may take a common width, independent of $`A,\beta`$ at the given $`p,x`$, such that

```math
 \max_{a\in A}\Pr\left(\sum_{i\lt N}B_i\beta^i=a\right)
       \le p^{-\ell+\epsilon},
 \qquad N\ll_{\ell,w}\frac Qg\ln\!\left(2+\frac{1}{\epsilon g}\right).    \tag{4}
```

Here the $`B_i`$ are independent fair bits. In (3) the allowed log excess is $`\epsilon Q`$, whereas a bounded relative error requires bounded log excess. This gives the $`\ln(2+F(Q))`$ factor in (1). [Scalar block estimate for pointwise mixing](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

## Three words in one prescribed fiber

Apply (4) with $`A=\mathbb Z/p^2`$, $`\ell=w=2`$, $`\epsilon=1/4`$ and $`\beta`$ any lift of $`x`$. In a fiber of fair mass $`\mu_s\ge p^{-5/4}`$, the conditional probability of any one sum at a prescribed lift is at most $`p^{-7/4}/\mu_s\le p^{-1/2}`$. Fix a first word in this fiber. Agreement with the second word at one prescribed lift costs at most $`p^{-1/2}`$. Otherwise their difference selects at most one compatible lift, since its second digit is an affine function of the lift parameter. Agreement of the independent third word there again costs at most $`p^{-1/2}`$. Each of the three possible word repetitions costs at most $`p^{-1/2}`$. This proves the probability assertion and (1), since $`g\gg1/F(Q)`$. Under Lehmer (4) gives $`N\ll Q`$. The order condition $`q>\sqrt p`$ implies $`\varphi(q)>Q`$ for large $`p`$.

For the converse, if the gap fails, fix any $`A_0>0`$ and a nontorsion unit $`\alpha`$ of log measure $`H<1/A_0`$ and minimal polynomial $`P`$ of degree $`d`$. At all sufficiently large reducing primes, every modular binary equality at the first $`m\le A_0Q`$ sites is native, since a nonzero difference at $`\alpha`$ has norm at most $`m^d e^{mH}<p`$. Outside the finitely many primes dividing its discriminant, one root of $`P`$ modulo $`p^2`$ lifts the mark and preserves every one of these equalities. The fixed unit has a reduction of order greater than $`\sqrt p`$ at a positive proportion of primes in every sufficiently large dyadic interval. This contradicts the proposed uniform bound even on a density-one prime set. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
