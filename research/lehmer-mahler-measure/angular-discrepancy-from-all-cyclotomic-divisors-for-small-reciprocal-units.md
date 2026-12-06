# Angular discrepancy from all cyclotomic divisors for small reciprocal units

Let $`P`$ be the minimal polynomial of a nontorsion reciprocal algebraic unit, with roots $`\alpha_1,\ldots,\alpha_d`$ and logarithmic Mahler measure $`L=\sum_i\log^+|\alpha_i|`$. Write $`\omega_i=\alpha_i/|\alpha_i|`$ and use Lebesgue probability measure on the circle $`\mathbb R/\mathbb Z`$. Put $`e(t)=\exp(2\pi i t)`$ and
```math
        F_a(t)=\sum_i\log|e(t)-\omega_i^a|,\qquad
        \kappa=\log\theta_0,\qquad \theta_0^3-\theta_0-1=0,\quad\theta_0>1 .
```
These functions have mean zero. The following bound applies in every signature. In particular it applies if all exterior roots are nonreal.

Choose positive integer pairs $`(a_j,s_j)`$ with distinct rational numbers $`a_j/s_j`$, and integers $`c_j`$ not all zero. For every quotient $`C/D`$ of monic cyclotomic products, including empty products,
```math
 \boxed{\quad
     L\sum_j a_j|c_j|+
       \frac12\left\|\sum_j c_j F_{a_j}(s_j\,\cdot)
                    +\log|C(e(\cdot))/D(e(\cdot))|\right\|_1
       \ \ge\ \kappa .
       \quad} \tag{1}
```
There is no degree bound on the cyclotomic correction or size bound on the substitution exponents $`s_j`$. The functions are interpreted almost everywhere at their logarithmic singularities.

For example, take any $`r`$ distinct positive integers $`s_j`$ with $`r L\le\kappa/2`$. The $`2^r`$ subset sums of the functions $`F_1(s_j\,\cdot)`$ are pairwise at distance at least $`\kappa`$ in $`L^1`$, even after adding different cyclotomic corrections to each sum. With $`s_j=1`$ and $`a_j=j`$ the same conclusion holds when $`r(r+1)L\le\kappa`$. Thus a hypothetical sequence with $`L\to0`$ must satisfy simultaneous lower bounds on discrepancies of its actual conjugate angles, although their normalized counting measures converge to Haar measure by Bilu's theorem. [Bilu's equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

## The joint logarithmic maximum for integer polynomials

If $`A,B`$ are distinct monic products of reciprocal or anti-reciprocal integer polynomials with constant terms of absolute value one, then
```math
                 \int_0^1\log\max(|A(e(t))|,|B(e(t))|)\,dt\ \ge\ \kappa .
                 \tag{2}
```
Indeed $`X^N A(X)+B(X)`$ has leading coefficient one and constant term of absolute value one for large $`N`$. Its low and high coefficient blocks are disjoint, as are the blocks of its reversal. Reciprocity up to sign would require the low block $`B`$ to be the reversal of $`A`$ up to sign, which would imply $`B=A`$ by monicity. Hence some irreducible factor is nonreciprocal up to sign. Smyth's theorem bounds the measure of that factor from below by $`\theta_0`$. By the Boyd–Lawton limit the logarithmic measures converge to that of $`Y A(X)+B(X)`$. Jensen's formula in $`Y`$ gives the integral in (2). This argument permits common cyclotomic factors. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169). [Boyd–Lawton convergence, Theorem 1.1](https://arxiv.org/abs/2203.12259).

Write $`P^{[a]}(X)=\prod_i(X-\alpha_i^a)`$, with all multiplicities. The roots of $`P^{[a]}(X^s)`$ have absolute logarithmic Weil height $`(a/s)L/d`$. Thus two factors indexed by different slopes have disjoint root sets, and no such root is a root of unity. Build $`A`$ from the factors indexed by positive $`c_j`$ and $`C`$, and $`B`$ from the factors indexed by negative $`c_j`$ and $`D`$, with the indicated multiplicities. They are distinct even if a power has dropped degree or a substitution has split a factor. Their combined logarithmic Mahler measure is $`L\sum_j a_j|c_j|`$.

## The radial correction and its sign

Since the roots of $`P`$ are closed under $`\alpha\mapsto1/\bar\alpha`$, for every nonunit modulus $`R>1`$ and direction $`\omega`$ in the multiset one can pair the roots $`R\omega,R^{-1}\omega`$. For $`|z|=1`$,
```math
  |(z-R\omega)(z-R^{-1}\omega)|
       = |z-\omega|^2+(R+R^{-1}-2)\ \ge\ |z-\omega|^2 .
```
Unit-circle roots contribute equally on both sides. The same calculation applies to $`P^{[a]}`$. The nonnegative difference $`E_a(t)=\log|P^{[a]}(e(t))|-F_a(t)`$ has integral $`aL`$ by Jensen. Substitution $`t\mapsto st`$ preserves its sign and integral.

Let $`U,V`$ be the angular versions of $`\log|A|,\log|B|`$, including the corresponding cyclotomic factors. Both have mean zero and their difference is the function in (1). The difference between $`\max(\log|A|,\log|B|)`$ and $`\max(U,V)`$ is nonnegative and is at most the sum of the two radial corrections. The integral of $`\max(U,V)`$ equals $`\|U-V\|_1/2`$. Substitution in (2) proves (1).

## An equivalent test in terms of angular counting functions

Form the signed multiset of directions by assigning coefficient $`c_j`$ to every $`s_j`$th root of each $`\omega_i^{a_j}`$, then adjoining the zeros of $`C`$ and subtracting the zeros of $`D`$. Let $`\eta`$ be its signed counting measure on $`\mathbb R/\mathbb Z`$, with multiplicities. Let $`H`$ be the mean-zero periodic primitive of $`\eta-\eta(\mathbb R/\mathbb Z)\,dt`$. It is the cumulative signed count minus its linear trend and its mean. Arbitrary jumps at the choice of origin are included by the periodic-primitive convention. Then
```math
 \left(\int_0^1 |H(t)|^2dt\right)^{1/2}
      \ \ge\ \frac2\pi\left(\kappa-L\sum_j a_j|c_j|\right)_+ . \tag{3}
```
Indeed the function in (1) is the convolution of $`\eta`$ with $`\log|1-e(t)|`$, whose nonzero Fourier coefficients are $`-1/(2|k|)`$. Those of $`H`$ are $`\widehat{\eta}(k)/(2\pi i k)`$. Parseval gives the exact factor $`\pi`$ between the two $`L^2`$ norms and the probability-space $`L^2`$ norm dominates $`L^1`$. In particular, finding one signed comparison of bounded cost $`\sum a_j|c_j|`$ and root-mean-square discrepancy strictly below $`2\kappa/\pi`$ by a fixed margin would bound $`L`$ below on the corresponding inputs. The theorem supplies the lower discrepancy forced by integrality. Existence of a comparison with the required upper discrepancy for every input remains open.

The quadratic discrepancy in (3) has a finite expression. For $`B_2(x)=x^2-x+1/6`$ and atoms at turns $`\theta_i`$ with integer weights $`w_i`$, Parseval gives
```math
           \|H\|_2^2=\frac12\sum_{i,j} w_iw_j
                       B_2(\{\theta_i-\theta_j\}).
```
Every cyclotomic correction is an integer combination of the divisors of $`1-X^m`$, by Möbius inversion. The centered counts of these generators are $`h_m(t)=1/2-\{mt\}`$ almost everywhere, with
```math
 \langle h_m,h_n\rangle=\frac{\gcd(m,n)^2}{12mn},
 \qquad
 \langle H,h_m\rangle=\frac1{2m}\sum_i w_i B_2(\{m\theta_i\}).
```
The first formula sums over common multiples of $`m,n`$ in Parseval. For the second, average the preceding Bernoulli formula against the complete grid of order $`m`$. Thus any finite selection of cyclotomic corrections can be tested by integer quadratic minimization with an explicit rational Gram matrix and measured angular inputs.

## A growing discrepancy beyond the integer Newton sums

Suppose along a sequence of actual inputs $`L\to0`$. Write $`T_j=\sum_i\alpha_i^j\in\mathbb Z`$ and $`Z_j=\sum_i\omega_i^j`$. Set
```math
 K=\left\lfloor\frac{\log(1/L)}{2L}\right\rfloor,\qquad
 b_u=\frac1u\sum_{v\mid u}\mu(u/v)T_v,\qquad
 S_j=\sum_{\substack{u\mid j\\u\le K}}u b_u .
```
The integer exponents $`b_u`$ are obtained recursively from the normalized polynomial as a formal product $`\prod_{u\ge1}(1-X^u)^{b_u}`$. All $`S_j`$ are therefore the angular power sums of one virtual cyclotomic divisor, whose multiplicities can have either sign. The first $`K`$ values are exactly $`T_j`$. They determine all the predictions $`S_j`$ without using any later coefficient of $`P`$. Yet
```math
 \sum_{j>K}\frac{|Z_j-S_j|^2}{j^2}
       \ \ge\ 8\kappa^2-o(1).                                      \tag{4}
```
In particular, with an absolute implied constant, some index
```math
 K\lt j\ \ll\ d^2(1+\log K)^8
 \quad\text{satisfies}\quad |Z_j-S_j|\ge\kappa\sqrt K                 \tag{5}
```
for all sufficiently small $`L`$. This bound is on an unnormalized angular trace, computed from the directions of the original conjugates. The number of initial coefficients used grows as $`L`$ decreases.

To see (4), take the negative of that divisor as the correction in (1), with $`a=s=c=1`$. Parseval gives $`\sum_{j\ge1}|Z_j-S_j|^2/j^2\ge8(\kappa-L)^2`$. The reciprocal radial pairs give
```math
 |Z_j-T_j|\le2\sum_{|\alpha|>1}(\cosh(j\log|\alpha|)-1)
                       \le2(\cosh(jL)-1),
```
using superadditivity of $`\cosh x-1`$ for positive $`x`$. Up to $`K/2`$ the squared errors divided by $`j^2`$ sum to $`O(L e^{KL})`$, since $`\cosh x-1\le xe^x`$. Over the rest of the prefix they sum to $`O(e^{2KL}/(L K^2))`$. Both quantities tend to zero.

For the upper limit in (5), $`|T_j|\le d+2(\cosh(jL)-1)\le2d`$ on the prefix for small $`L`$. Indeed $`e^{KL}\le L^{-1/2}=o(d)`$ by [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401). Hence $`|b_u|\le2d\,\tau(u)/u`$. For $`J\ge1`$ summing over multiples of $`\mathop{\mathrm{lcm}}(u,v)`$ gives
```math
 \sum_{j>J}\frac{|S_j|^2}{j^2}
 \le\frac2J\sum_{u,v\le K}|b_u b_v|\gcd(u,v)
 \le\frac{8d^2}J(1+\log K)^8 .
```
For the last estimate expand $`\gcd(u,v)=\sum_{g\mid u,v}\varphi(g)`$, use $`\tau(gm)\le\tau(g)\tau(m)`$ and $`\sum_{m\le K}\tau(m)/m\le(1+\log K)^2`$. Finally $`\tau(g)^2\le d_4(g)`$, the ordered fourfold divisor count, so $`\sum_{g\le K}\tau(g)^2/g\le(1+\log K)^4`$. Since $`|Z_j|\le d`$, a sufficiently large absolute multiple of the upper bound in (5) makes the remaining tail in (4) less than $`\kappa^2`$. The inequality $`\sum_{j>K}1/j^2\le1/K`$ proves (5).

## Which cyclotomic corrections a subthreshold comparison must use

Suppose the centered counting discrepancy of the directions of $`P`$ against a virtual cyclotomic divisor is less than $`2\kappa/\pi`$. Write that divisor uniquely as a finite sum of the grids $`1-X^m`$, with coefficients $`c_m\in\mathbb Z`$. For all sufficiently small $`L`$ one necessarily has
```math
         c_m=b_m\qquad
         \left(1\le m\le \frac{\log(1/L)}L\right),                  \tag{6}
```
where $`b_m`$ is the genuine Witt exponent of $`P`$, without truncation. Indeed, at the first disagreement the predicted integer angular sum at $`m`$ differs from $`T_m`$ by a nonzero multiple of $`m`$. The two Fourier coefficients at $`\pm m`$ alone then contribute an rms discrepancy at least
```math
       \frac1{\pi\sqrt2}\left(1-\frac{2(\cosh(mL)-1)}m\right)_+ .
```
The subtracted term is $`o(1)`$ uniformly in the specified window, since $`(\cosh x-1)/x`$ is increasing and $`L(e^{\log(1/L)}-1)/\log(1/L)\to0`$. Now $`2\sqrt2\,\kappa<1`$. Thus every proposed upper bound at the scale in (3) must already use the indicated arithmetic correction.

There is an exact substitution rule for the same test. Against the directions represented by $`F_1(s\,\cdot)`$, if the rms discrepancy is below $`1/(\pi\sqrt2)`$, every grid with $`c_m\ne0`$ has $`s\mid m`$. Otherwise take the smallest offending $`m`$. The input angular sum at $`m`$ is zero. Each smaller nonzero grid index is a multiple of $`s`$ and cannot divide $`m`$, so none contributes there. The $`m`$th grid then contributes $`mc_m`$, contradicting the one-mode bound. Consequently substitution by itself leaves the infimum of the quadratic discrepancy unchanged whenever either infimum is below this threshold. Lifting a virtual divisor substitutes all its indices and preserves its discrepancy norm; the converse follows by dividing every index of a subthreshold correction by $`s`$.
