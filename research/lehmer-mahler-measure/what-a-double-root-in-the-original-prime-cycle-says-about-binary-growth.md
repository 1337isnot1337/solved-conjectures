# What a double root in the original prime cycle says about binary growth

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$ and $`\mathcal H_p=\{x\in\mathbb F_p^\times:\mathrm{ord}_p(x)>\sqrt p\}`$. Write $`D_m=W_m-\widetilde W_m`$ for the difference of two independent fair binary word polynomials on the sites $`0,\ldots,m-1`$. At the original width define

```math
 B_p=\Pr\big(D_n\ne0,\ \exists x\in\mathcal H_p:
                       D_n(x)=D_n'(x)=0\bmod p\big).                  \tag{1}
```

**Lehmer's conjecture is equivalent to $`B_p\le p^{-\eta}`$ for some $`\eta>0`$ on a set of primes of relative density one.** It is also equivalent to the following estimate at each prescribed integer precision $`r\ge2`$, including $`r=2`$. Put $`N=\lceil r\log_2p\rceil`$, and normalize by the number of all residues upstairs:

```math
 A_r(p)=p^{-r}\sum_{\substack{y\bmod p^r\\\bar y\in\mathcal H_p}}
                \Pr(D_N(y)=0\bmod p^r)
       \ \le\ p^{-1-\eta} .                                           \tag{2}
```

The estimate in (2) is again on a set of primes of relative density one. Under Lehmer the same positive exponent can be used for every fixed $`r`$, with the threshold for $`p`$ allowed to depend on $`r`$. The earlier prime-power argument established the equivalence for the existence of one precision and gave a bound at sufficiently large fixed precisions on every prime. [The prime-power mean and its whole-class decomposition](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md)

## Native double factors and accidental double roots

For nonzero $`D_m`$, remove its initial monomial and normalize the leading sign. The resulting monic polynomial has unit constant coefficient. Write $`S`$ for its monic squarefree part over $`\mathbb Q`$. For any $`p>m`$, the number of roots of $`\overline S`$ in $`\mathbb F_p`$ that are also roots of $`\overline S'`$ is at most $`v_p(\mathrm{disc}(S))`$. Indeed, the Sylvester matrix for $`S,S'`$ loses rank modulo $`p`$ by the degree of their greatest common divisor there. Each missing rank contributes a factor of $`p`$ to the integral determinant. Constant $`S`$ gives zero charge.

Since $`M(S)\le M(D_m)\le\sqrt m`$, the Vandermonde bound gives $`\ln|\mathrm{disc}(S)|\ll m\ln(2m)`$. Let $`b_{p,m}`$ be the expected number of these roots, assigning zero to the identical-word event. Across a dyad $`X<p\le2X`$ there are $`O_r(1)`$ relevant widths for (1) and (2). At each width sample the word before choosing the prime. Summing the valuations against $`\ln p`$ and then averaging gives

```math
  \sum_{X\lt p\le2X}\big(b_{p,n}+b_{p,N}\big)
                  \ll_r \ln(2+\ln X).                                \tag{3}
```

Outside these charged roots, a modular double root must come from a marked irreducible factor repeated in characteristic zero. A cyclotomic of degree less than $`m=O_r(\ln p)`$ cannot mark such a high-order root. Indeed the order $`q`$ of a marked residue divides the cyclotomic index and $`\varphi(q)\ge\sqrt{q/2}`$. The discriminant charge also includes ramification in the number fields. For a residue class on which the word vanishes on every lift modulo $`p^r`$, the smaller index of the squarefree order already controls the total excess over the native multiplicity. [Squarefree layers and the dyadic index bound, (3)–(4)](how-the-index-of-a-binary-word-detects-spurious-prime-power-collisions.md)

Under Lehmer there is an $`h_0>0`$ below which no nontorsion unit has positive logarithmic Mahler measure. The native repeated-factor estimate gives probability $`O(m e^{-c m\min(h_0,1)})`$ for a nonzero $`D_m`$ to have any repeated noncyclotomic factor other than $`T`$. This immediately bounds (1) after adding $`b_{p,n}`$. For (2), a nonzero word has at most $`N-1`$ downstairs roots. A whole vanishing class has weight $`1/p`$ and requires a downstairs double root. On a nonflat root class at most $`r-1`$ of the second digits can continue to a zero, by Taylor expansion after removal of the common coefficient valuation. For large $`p`$ this gives

```math
 A_r(p)\ \le\ 2^{-N}+\frac{(N-1)(r-1)}{p^2}
       +\frac{b_{p,N}+O(N^2 e^{-c N\min(h_0,1)})}{p}.                \tag{4}
```

Choose $`\eta>0`$ sufficiently small in terms of $`h_0`$, with $`2\eta<1`$. By (3), both charges are at most $`X^{-2\eta}`$ outside $`O_r(X^{2\eta}\ln(2+\ln X))`$ primes of each dyad. Decreasing $`\eta`$ if necessary absorbs the polynomial factors and proves (1)–(2) with the claimed savings. The remaining primes have relative density one by the prime number theorem. [The native repeated-factor bound, (1)](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md)

For the converse, fix a nontorsion unit with minimal polynomial $`P`$, degree $`d`$ and $`H=\ln M(P)`$. On a positive proportion of primes in every sufficiently large dyad it has an eligible root $`x`$. At such a root all native multiples of $`P^2`$ produce double roots; after removing the identical word their probability is at least $`C_P^{-1}n^{-3d}e^{-2nH}-2^{-n}`$. Thus an estimate $`B_p\le p^{-\eta}`$ on relative density one implies $`H\ge(\ln2)\min(\eta,1)/2`$. At precision $`r`$ every lift of the mark kills $`P^r`$. The number of native remainders at width $`N`$ is at most $`\exp(rNH+O_{P,r}(\ln N))`$ by bounding the first $`r`$ Hasse derivatives in all embeddings. Cauchy–Schwarz at this one full class gives $`A_r(p)\ge p^{-1-r^2H/\ln2-o(1)}`$ and therefore $`H\ge\eta\ln2/r^2`$ under (2). Each positive dyadic proportion intersects the stipulated density-one set at arbitrarily large primes. Either lower bound on units gives Lehmer's conjecture by factorization. [High-order marked reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Native lower bound, (4)](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md)

## A root and its inverse in the same word

For any width $`m\ge1`$ let $`E_m(x)=-\ln\Pr(D_m(x)=0)`$. For a nonempty $`U\subseteq\mathbb F_p^\times\setminus\{1,-1\}`$ put $`L=\min_{x\in U}E_m(x)`$ and $`K=\coth(1/2)`$. Counting the identical-word event, one has on **every** odd prime

```math
 e^{-2KL}\ \le
 \Pr\big(\exists x\in U:\ D_m(x)=D_m(x^{-1})=0\big)
      \ \le\ C(m+1)e^{-cL}.                                          \tag{5}
```

Here $`c,C>0`$ are absolute and the bounds are simultaneous in $`U`$. For a fixed $`x`$, reversal of the sites and multiplication by $`x^{m-1}`$ identify the scalar collision costs at $`x`$ and $`x^{-1}`$. The collision cost of a vector of observations on the same bits is at most $`K`$ times the sum of the scalar costs. Applying that bound at a minimizer proves the lower estimate in (5). [Collision cost for lists on common bits, (1)–(2)](when-one-slow-residue-class-remains-slow-at-all-prime-power-lifts.md)

For the upper estimate, write $`E_J(x)`$ for the collision cost on $`J\subseteq[0,m)`$. The softened product with factors $`\exp[-(1-\cos(2\pi h x^j/p))/2]`$ has mean between $`e^{-E_J(x)}`$ and $`e^{-E_J(x)/K}`$. Its negative log is increasing and submodular in the retained sites. To check the latter property, let $`c_j,s_j`$ be cosine and sine of the phase at site $`j`$, and tilt uniform $`h`$ by $`\exp(\sum_j a_j c_j(h))`$ with $`a_j\ge0`$. In the two-copy formula for the covariance of $`c_i,c_l`$, write the frequencies as $`u+v,u-v`$, with $`u,v`$ uniform and independent since $`p`$ is odd. The cosine differences are $`-2s_i(u)s_i(v)`$ and $`-2s_l(u)s_l(v)`$. Expanding the product weight $`\exp(2\sum_j a_jc_j(u)c_j(v))`$ gives a nonnegative sum of squares after integration. Thus all the mixed covariances are nonnegative, so integrating the mixed derivatives of the log partition function gives decreasing marginal costs. [Ginibre's correlation inequality](https://doi.org/10.1007/BF01646537) · [Softened collision product, (2)](when-one-slow-residue-class-remains-slow-at-all-prime-power-lifts.md)

Intersect the $`2m-1`$ translates of $`J`$ with the window. They cover each site exactly $`|J|`$ times, and translation preserves the untruncated heat by multiplying all powers by one scalar. Summing marginal costs in increasing index order on the truncated translates counts each full-window marginal at least $`|J|`$ times. The resulting cover estimate and softening give

```math
              E_J(x)\ge \frac{|J|}{(2m-1)K}\, E_m(x).                  \tag{6}
```

Reveal sums of opposite coefficients of $`D_m`$ as in the native argument. Put $`N_0=m-1`$. The polynomial $`S=D_m+T^{N_0}D_m(1/T)`$ lists all possible joint roots. For $`p\ge5`$, its integer coefficients have absolute value at most two, so $`S`$ is zero modulo $`p`$ only when it is zero integrally. The same holds for $`p=3`$; there $`U`$ is empty. Except with probability $`O(e^{-c_0m})`$, $`S\ne0`$ and $`|J|\ge c_0m`$ disjoint adjacent starts $`j`$ have both folded sums at $`j,j+1`$ of absolute value one. Conditional on the folded data the remaining choices at these sites are independent fair bits up to translations and signs. For each of the at most $`m-1`$ residue roots of $`S`$ in $`U`$ put $`b_i=x^i-x^{N_0-i}`$.

Let $`E_-,E_+`$ be the scalar costs of the lists $`(b_j)_{j\in J},(b_{j+1})_{j\in J}`$. Their vector observation on common bits determines the sum on $`J`$ at $`x`$, by $`b_{j+1}-x^{-1}b_j=(x-x^{-1})x^j`$ and $`x\ne x^{-1}`$. Its cost is at least $`E_J(x)`$ and at most $`K(E_-+E_+)`$. By (6) one marginal cost is at least $`c_1 E_m(x)`$. The largest atom of that marginal is at most the square root of its collision probability. In the actual folded word, the two lists occupy disjoint pairs; conditioning on all other choices bounds the chance of $`D_m(x)=0`$ by this same largest atom. Sum over the roots of $`S`$. The original exceptional probability is absorbed since $`E_m(x)\le m\ln2`$. This proves (5) without a factor depending on $`|U|`$. [Independent orientations after folding](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md#opposite-coefficients-and-reciprocal-factors)

## Double roots at fast multipliers

Fix $`0<\delta\le\ln2`$. At every prime, (5) bounds the chance of finding even one reciprocal pair among the high-order marks with $`E_n(x)\ge\delta n`$ by $`O(n e^{-c\delta n})`$. The empty class contributes zero. There is also an unconditional density-one version for the derivative and for prime powers. Restrict (1) and (2) to precisely these fast marks. For some absolute $`c_3>0`$, outside $`O_r(X^{2c_3\delta}\ln(2+\ln X))`$ primes of each dyad, their contributions are at most $`p^{-c_3\delta}`$ and $`p^{-1-c_3\delta}`$, respectively.

Indeed every native reciprocal factor marked at $`x`$ has the inverse root as well. Formula (5) applies to its occurrence simultaneously over all the fast marks, both at $`n`$ and at $`N`$, since adding independent sites gives $`E_N(x)\ge E_n(x)`$. The event that a repeated native nonreciprocal factor occurs has probability $`O(e^{-c_4m})`$ by the nonreciprocal part of the native theorem and Smyth's bound. A cyclotomic cannot mark an eligible root at either width. The remaining double roots are paid for by (3), and (4) converts the bounds to the mean upstairs with at most $`N-1`$ marks per nonzero word. Choosing $`c_3`$ sufficiently small absorbs the polynomial factors. Thus an obstruction to a fixed power saving on a positive density of primes must come from the slow scalar laws in the original window.
