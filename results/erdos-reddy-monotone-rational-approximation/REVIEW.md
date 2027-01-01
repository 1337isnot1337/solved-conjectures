# Review of the estimates for reciprocals of monotone entire functions

OpenAI Codex and Cinna Davis · 26 December 2026

The equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>. The overview is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/README.md>.

## What Problem 9 asks

P. Erdős and A. R. Reddy printed the question twice in 1976.

- *Problems and results in rational approximation*, Periodica Mathematica Hungarica 7, pp. 27–35, <https://doi.org/10.1007/BF02019991>. See the convention about zeros on the ray on p. 27, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=1>, and Problem 9 on p. 34, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=8>.
- *Rational Approximation*, Advances in Mathematics 21, pp. 78–109, <https://doi.org/10.1016/0001-8708(76)90117-1>. See Problem 9 on p. 106, <https://static.renyi.hu/~p_erdos/1976-41.pdf#page=29>.

Both page images show $`1/f(x)`$, a general quotient $`P_n(x)/Q_n(x)`$ and the norm on $`[0,\infty)`$. With $`I=[0,\infty)`$ and $`\mathcal R_n`$ the class used in the paper, the proposed conclusion for each eligible $`f`$ is

```math
 \exists (r_n)_{n\ge2},\quad r_n\in\mathcal R_n,\quad
 \forall\varepsilon>0\quad\forall m\ge2\quad\exists n\ge m,\quad
 \|1/f-r_n\|_I\le \exp\left(-\frac n{(\log n)^{1+\varepsilon}}\right).
```

The hypothesis concerns the finiteness of the limit of $`f`$ at positive infinity. A positive finite limit is allowed. The nonnegative coefficient condition in Problem 8 would force an unbounded limit for every nonconstant example and is absent from Problem 9. Neither statement requires $`f`$ to be zero-free off the ray. The estimates for $`f`$ itself are additional conclusions. Problem 2 of the same papers concerns a different target and reciprocal polynomials, discussed at <https://itsdavis.com/solved-conjectures/results/erdos-reddy-reciprocal-approximation/review/>.

For the counterexamples $`1\le f\le2`$ on the ray. A genuine pole on the ray gives infinite essential supremum error, including at the endpoint zero. For continuous errors the supremum and essential supremum agree. Allowing complex polynomials of degree at most $`n`$ separately in numerator and denominator also covers real coefficients or a smaller degree budget. The lower bounds apply to the infimum. No attainment assertion is used.

Theorem 1 with $`\eta_n=1/(n+1)`$ gives a single $`f`$ for which, for each fixed $`\varepsilon>0`$, every sufficiently large $`n`$ violates the proposed estimate. The cutoff in $`n`$ may depend on $`\varepsilon`$. This also rules out choosing a separate sequence of rational functions for each $`\varepsilon`$.

## Earlier examples and short deductions

### Without monotonicity

For $`f(x)=2+\sin(x)/x`$, define $`f(0)=3`$. This is entire, $`1\le f\le3`$ on $`I`$ and $`f(+\infty)=2`$. At $`x_j=(j+1/2)\pi`$,

```math
 \frac1{f(x_j)}-\frac12=\frac{(-1)^{j+1}}{2x_j f(x_j)}.
```

For $`n\le j\le3n+1`$ the absolute values are bounded below by a positive constant times $`1/n`$. A better approximation would make the real part of a degree $`n`$ rational function cross $`1/2`$ at least $`2n+1`$ times. Its real part minus $`1/2`$ has numerator degree at most $`2n`$. This elementary alternation argument already disproves the unrestricted estimate.

Arbitrary slowness in that setting also follows from J. M. Almira, *A lethargy result for real analytic functions*, rational schemes on p. 2 and the construction in Theorem 2.4 on p. 3, <https://arxiv.org/pdf/1006.0413#page=2> and <https://arxiv.org/pdf/1006.0413#page=3>. The useful feature is the specific formula $`e(1/t)\cos(2\pi/t)`$ with an entire envelope $`e`$ tending to zero on the positive ray. Analyticity on the open interval alone would not give the required entire extension.

Here are the constants for the transfer. Given positive $`\eta_n\to0`$, take $`a_n=\sup_{m\ge n}\eta_m`$ and start far enough out that $`a_n\le1/32`$. As in Almira's use of Carleman's approximation theorem, prescribe a positive continuous polygonal function $`p`$ on the real line. Give it value $`24a_n`$ on successive disjoint intervals with integer endpoints in $`[1,\infty)`$ of length $`n+1`$, joining them linearly across unit gaps. Extend it constantly to the left of the first interval. Choose a real entire $`e`$ with $`|e-p|\le p/3`$ on the line. Then $`0\lt e\le1`$, $`e(x)\to0`$ as $`x\to+\infty`$ and $`e\ge16a_n`$ on the $`n`$th interval.

The substitution $`t=1/(1+x)`$ and a constant shift give

```math
 f(x)=2+e(1+x)\cos(2\pi(1+x)).
```

It is entire, tends to 2, and lies between 1 and 3 on the ray. When $`1+x`$ ranges over integer and half-integer points of the $`n`$th interval, $`1/f-1/2`$ alternates with modulus at least $`16a_n/6`$. There are $`2n+3`$ such points. The same zero count gives $`R_n(1/f)\ge\eta_n`$ for every sufficiently large $`n`$. This is a deduction from Almira's method. It imposes neither monotonicity nor a growth bound in the plane.

### Increasing functions and the degree estimate

E. P. Dolženko obtained arbitrarily slow rational approximation for nondecreasing absolutely continuous functions on a compact interval. See P. P. Petrushev and V. A. Popov, *Rational Approximation of Real Functions*, Theorem 11.3, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=323>, and the attribution on <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=340>. A fractional linear change of variable gives a bounded monotone example on the ray. The additional requirements in Theorem 1 are that the function be entire with the stated order and type and have positive derivative throughout the ray.

To make the transfer precise, take a nondecreasing example $`g`$ on $`[0,1]`$ with endpoint values zero and one. Put $`t=x/(1+x)`$ and $`f(x)=1+(g(t)+t)/2`$. This is strictly increasing with $`f(0)=1`$ and limit two. An approximation of error $`e`$ to $`f`$ by a rational function of degree at most $`n`$ gives one to $`g`$ of error at most $`2e`$ and degree at most $`n+1`$ after taking the inverse change of variable and subtracting $`t`$. A bounded rational function has at most a removable singularity at the omitted endpoint. For complex coefficients take the real part first, replacing $`n`$ by $`2n`$. Reciprocals cost only a constant factor for small errors. Choosing the null sequence in the interval theorem with these degree and error losses absorbed proves arbitrary slowness on the ray without the entire-function condition.

Peter Borwein, *Arbitrarily slow rational approximations on the positive real line*, Journal of Approximation Theory 23 (1978), pp. 332–334, <https://doi.org/10.1016/0021-9045(78)90085-0>, discusses Erdős–Reddy Problems 5 and 6 on <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=1>. His theorem and construction on <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=2> use growing prescribed values with smooth transitions between constant stretches. The assignment of degree ranges and the remark on strict increase are on <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=3>. These are precedents for both the step construction and the all-large-degree conclusion. The prescribed values grow without bound. Taking reciprocals of smooth functions does not in general give an entire function.

There is a short route from these localized bounds to a bounded increasing entire example if one gives up control of complex growth. Use Borwein’s smooth function B with heights j and j+1 on opposite sides of transition j. His lower bound on [2j−1,2j+1] is a positive constant up to a degree that may be chosen arbitrarily large. Inverting on that block gives a lower bound of order 1/(j+1)² for the reciprocal, since an approximation better than half its minimum can be inverted at a cost of at most 2(j+1)² in the error. Set h(x)=2−1/B(x)+x/(1+x). This adds at most one to the degree for the transfer back. Carleman approximation of the positive derivative to error below both half that derivative and exp(−x) gives a real entire q on the ray. Use its primitive with constant chosen to have limit 3. This changes h by at most exp(−x), negligible on the indicated blocks. Normalize the endpoints to 1 and 2. The change of scale is bounded above and below by positive absolute constants because q is within a factor of two of the derivative. Choose increasing starting degrees so that the prescribed errors on each tail are small compared with 1/(j+1)², then take Borwein’s degree for block j beyond twice the next starting degree plus two. This absorbs taking real parts, the rational summand and the constant losses for reciprocals. The Carleman step supplies no estimate for the order or type.

D. J. Newman, Rational approximation to $`|x|`$, Michigan Mathematical Journal 11 (1964), pp. 11–14, <https://doi.org/10.1307/MMJ/1028999029>, gives the product used in Section 4 on <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/NEW64.pdf#page=1> and the logarithmic estimate in Lemma 3 on <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/NEW64.pdf#page=3>.

A. A. Gonchar, *Estimates of the growth of rational functions and some of their applications*, Mathematics of the USSR-Sbornik 1 (1967), pp. 445–456, <https://doi.org/10.1070/SM1967v001n03ABEH001993> and <https://www.mathnet.ru/eng/sm4100>, gives Corollary 2 on p. 450 and its direct proof on p. 451. The proof credits Newman and uses the bound $`\pi^2/2`$ per factor of a reflected quotient. Gonchar takes an absolute value outside the integral. Equation (7) puts it inside by first bounding the contribution of each factor. The constant $`\pi^2 n`$ counts at most $`n`$ zeros and $`n`$ poles with multiplicity.

### The finite-interval results behind the upper bound

V. A. Popov and P. P. Petrushev, *The exact order of the best approximation to convex functions by rational functions*, Mathematics of the USSR-Sbornik 32 (1977), pp. 245–251, <https://doi.org/10.1070/SM1977v032n02ABEH002381>, give a uniform $`O(1/n)`$ bound for bounded convex functions on an interval and $`o(1/n)`$ for each fixed continuous convex function. See Theorems 1 and 2 and the corollary on p. 250. The same page quotes Popov's earlier result as Theorem A, citing his 1976 paper in reference 11.

Theorem A gives the following shortcut in the proof of (4). For $`r\ge1`$, a function on $`[0,1]`$ whose $`(r-1)`$st derivative is absolutely continuous and whose $`r`$th derivative has variation at most $`M`$ admits uniform rational approximation of order $`O_r(M m^{-r-1})`$ at degree $`m`$ for large $`m`$. See also P. P. Petrushev, Uniform rational approximations of functions of class $`V_r`$, <https://doi.org/10.1070/SM1980v036n03ABEH001831>, on the rate for each fixed function.

For $`k\ge2`$, let $`G_T(y)=g_T(y/(1-y))`$, filled in by zero at $`y=1`$. Its support is contained in $`[1/3,3/5]`$. The change of variables and its derivatives of fixed order are bounded on this support, as is the inverse Jacobian. The integral bound (17) and the lower derivative bounds imply

```math
 \mathop{\mathrm{Var}}_{[0,1]} G_T^{(k-1)}
 =\int_0^1 |G_T^{(k)}(y)|\,dy\le C T^{-\alpha}.
```

Apply Theorem A with $`r=k-1`$. Substituting $`y=x/(T+x)`$ takes the approximant back to the ray at unchanged degree. With $`T_j=2^jR`$ and the error allocation $`e_j`$ in Section 5, the degree required when $`e_j\lt\|g_{T_j}\|_\infty`$ is bounded by

```math
 C(T_j^{-\alpha}/e_j)^{1/k}
 = C R^\rho 2^{-j\alpha/(2k)}.
```

The size condition absorbs rounding to an integer and any fixed minimum degree. Otherwise use zero. These bounds sum to $`O(R^\rho)`$. The method would require $`r=0`$ for $`k=1`$, outside Theorem A. Sections 4 and 5 supply an argument covering that case as well. For $`k=0`$ the Taylor estimate (13) and the tail bound suffice.

The degree estimate in Lemma 3, including k=1, also follows from A. A. Pekarskii, *Tchebycheff rational approximation in the disk, on the circle, and on a closed interval*, pp. 94 and 98, (17), (21) and Theorem 4.1 (43), <https://doi.org/10.1070/SM1988v061n01ABEH003193> and <https://www.mathnet.ru/eng/sm1915>. Write $`s=1/p`$ with $`k<s<k+1`$. On the circle set $`F(e^{i\theta})=g(\tan(\theta/2))`$ and extend by zero near $`-1`$. Compact support, integration from the boundary and the chain rule bound the $`L^1`$ norms of derivatives of orders $`k,k+1`$ by constant multiples of $`V,WV`$, respectively. Taking differences in $`L^1`$ first and then using $`p<1`$ on a finite measure space gives

```math
 \omega_{k+1,p}(t,F)\ll V\min(t^k,Wt^{k+1}).
```

Splitting the integral in (21) at $`1/W`$ bounds the $`p`$th power of the Besov quasinorm by a constant times $`V^p W^{1-kp}`$. By (43) and the individual dyadic terms in (17) the uniform error at degree $`m`$ is $`O(m^{-1/p}V W^{1/p-k})`$. The fractional linear substitution back to the real line preserves degree. This gives (10), using zero when the requested tolerance exceeds the supremum norm. The paper includes an elementary proof for this specific application.

For other smoothness and shape assumptions see A. A. Pekarskii, *Rational approximations of absolutely continuous functions with derivative in an Orlicz space*, <https://doi.org/10.1070/SM1983v045n01ABEH002590>, and V. N. Konovalov, *Impact of the shape of functions on the orders of piecewise polynomial and rational approximation*, <https://www.mathnet.ru/eng/sm1355>. Lemma 3 is an auxiliary estimate with its proof included to specify the dependence on both derivative norms.

## Checks on Theorem 1

**Location and size of an increase.** The increment of $`G_a`$ on $`[(a-1)^2,(a+1)^2]`$ is bounded below independently of $`a`$ by integrating just from $`u=a`$ to $`a+1`$ after $`x=u^2`$. Upper control of the total increment uses the finite first absolute moment of $`K`$. The two translated terms in the derivative are even as a sum in $`\sqrt z`$. The shifts by $`\pm i`$ in $`K`$ keep it strictly positive at every real argument, including real multiples of $`\pi`$. The locally uniform sum can be differentiated, and every summand has positive derivative on the entire ray.

**One obstruction for each range of degrees.** About the center $`a^2+1`$, both test points stay on the ray for $`2a\le t\le a^2+1`$. Their separation brackets the entire increase. Taking a reciprocal on $`[1,2]`$ keeps at least one quarter of the change. For a target change of at least $`d/4`$, error below $`d/16`$ leaves a difference in moduli of at least $`d/8`$. The upper bound $`3`$ on the moduli gives a logarithmic difference at least $`d/24`$. This argument works for complex approximants. Choosing all $`N_j`$ first allows the position $`a_j`$ to depend on $`N_{j+1}`$. The intervals $`[N_j,N_{j+1})`$ cover all large integers, even for nonmonotone input sequences.

**Exact type.** The estimate (9) gives finite type at order $`1/2`$. The half-disk argument excludes zero type because the constructed function is nonconstant. It also excludes smaller orders for any nonconstant entire function bounded on the ray. Both rescaling the argument by a positive constant and undoing that rescaling preserve the class of rational approximants. Thus prescribing the type leaves the lower bounds in (2) unchanged.

## Checks on Theorem 2

### Localization and degree

The cutoff in (14) is identically one from $`3/4`$ onwards. On the support of the discarded part, $`x/R\le3/4`$, so its norm is at most $`\|f-L\|_I(3/4)^{2N}`$. Smoothness of a cutoff that reaches one only at 1 would not by itself give this exponential bound. The dyadic difference $`\chi(s)-\chi(s/2)`$ vanishes for $`s\le1/2`$ and $`s\ge3/2`$. Its sum through index $`j`$ in (15) telescopes to $`\chi(x/R)-\chi(x/(2^{j+1}R))`$ before multiplication by $`B(x)`$. The factor $`B(x)`$ gives uniform convergence by its decay.

On each rescaled interval the sign condition enters (17) before integration by parts. An absolute value cannot generally be moved outside the integral without that sign. The estimate controls the lower derivatives by the Taylor remainder and finite-dimensional polynomial norms. For (18) the change $`s=a+b_0\cos\theta`$ uses ordinary circle measure for the displayed integral identity. The kernel $`2F_{2l}-F_l`$ uses normalized measure and has multiplier one also at $`|j|=l`$. Keeping $`[1/2,2]`$ strictly inside $`J`$ avoids division by a small sine. The polynomial degree $`O(T^\rho)`$ then costs one factor $`T^\rho`$ to bound the next derivative in integral norm.

The weighted error in (11) controls the sum of many nearby approximants without a factor for the number of nodes. An even number of factors in Newman's product makes the approximation bounded by $`|u|`$ for $`|u|\ge1`$. The final rational cutoff improves the decay outside the fixed support. At level $`\ell`$, the grid spacing in the rescaled coordinate is $`1/k`$. The sum of the inverse-square weights is bounded at each point on the whole line, including points outside the interpolation interval.

The two powers in the cost calculation after (12) are positive exactly for sufficiently small $`\delta>0`$ with

```math
 \delta p\lt\min(1-kp,(k+1)p-1).
```

The choice in Section 5 also gives $`\rho(1-kp)-p\alpha/2\lt0`$. Both requirements fit strictly below $`p=1/k`$ because $`\alpha>0`$. Each retained term costs at least one unit in the bound, so (19) produces a finite sum of rational functions. This also rules out an infinite sum of nonzero constant terms of degree zero. The two remaining factors $`U_N`$ and $`1-U_N`$ have the same denominator, of degree $`2N`$. Replacing $`N`$ by $`\lfloor n/C_2\rfloor`$ gives the estimate at all large degrees.

### Construction and sharpness

For $`\rho>1/2`$ the Mittag-Leffler functions are evaluated on the directions $`\arg z=\pm\gamma\pi/2`$, $`\gamma=1/\rho`$. The relevant expansion appears in E. G. Bazhlekova, *Perturbation and approximation properties for abstract evolution equations of fractional order* (2000), Appendix (A.3), p. 13, <https://pure.tue.nl/ws/portalfiles/portal/1334730/534813.pdf#page=14>. Section 6 verifies it directly from Hankel's reciprocal gamma formula, NIST DLMF 5.9.2, <https://dlmf.nist.gov/5.9#E2>. The strict inequalities $`\pi/2\lt\theta\lt\min(\pi,\pi/\gamma)`$ ensure a single pole at $`s=\pm i x^\rho`$ and a positive angular gap on each remaining ray. The factor $`\gamma/2`$ turns the two residues into $`\cos(x^\rho)`$. At $`\rho=1/2`$ the entire power series of $`\cos\sqrt z`$ gives the identity directly.

The integrand for $`B_0`$ is bounded at the two ends by constant multiples of $`u^{b-1}`$ and $`u^{b-1-m}`$, where $`b=\alpha+k>0`$ and $`m>b`$. These powers make the integral finite. Its value is positive. The moments used in (22) converge even at order $`k-1`$ since the final power is $`-1-\alpha`$. After $`t=xu`$ in that formula the nonoscillatory part contains the integral

```math
 \int_1^\infty (u-1)^{k-1}u^{-\alpha-k}\,du
 =\frac{\Gamma(k)\Gamma(\alpha)}{\Gamma(\alpha+k)}.
```

The oscillatory term tends to zero after $`v=u^\rho`$ by integrability of the transformed amplitude. This proves (23) before dilation. For $`k=0`$ there is no integrating step and only comparability of the positive tail is asserted.

The Jensen argument counts zeros of $`q-A`$, which is nonzero at the origin. For $`\rho>1/2`$ the smaller order of $`A`$ then transfers the growth lower bound to $`q`$. At equality $`\rho=1/2`$ the half-disk argument is used instead. Taking $`f=3-F`$ for $`k\ge1`$ gives the increasing version with $`f(0)=1`$ and $`2-f=F-1`$. Dilation by $`a>0`$ multiplies the constant in the power asymptotic by $`a^{-\alpha}`$.

A uniform error bound on a function gives no comparable derivative bound for an arbitrary rational approximant. Equation (24) uses differences of values at points on the ray. The $`k`$th difference has norm at most $`2^k`$ and acts by averaging the signed derivative of the constructed function after division by $`h^k`$. Its normalization costs $`T^b/h^k=d^{-k}T^{\alpha+k\rho}`$. Every translate of the approximating rational still has no poles on the ray. Taking the real part, forming the difference and subtracting the level one gives degree at most $`2n(k+1)`$. The comparison is strict at successive points. The numerator is therefore nonzero, and the count of forced zeros is larger than its degree when $`T=Cn^{1/\rho}`$ with $`C`$ sufficiently large. The same function works for all $`n`$. Finally (6) in both directions transfers the estimate to the reciprocal, which need not be entire.

## Scope of the review

Theorem 1 concerns a strictly increasing function with no prescribed rate of approach to its limit. Theorem 2 prescribes a power bound and treats each fixed finite $`k`$. It does not assert that one example works for every derivative order or identify a best leading constant in (5).

The source comparison through 26 December 2026 included the two original papers, the related addendum <https://static.renyi.hu/~p_erdos/1977-02.pdf#page=1>, the later comparisons <https://static.renyi.hu/~p_erdos/1978-39.pdf#page=21>, and searches under rational approximation on a ray, monotone and convex approximation, arbitrary slowness, growth of entire functions and decay to a finite limit. Both repository branches, issue records, public mathematical collections and formal libraries were screened. Citation indexes gave incomplete coverage. The full text of Reddy's 1978 survey, <https://doi.org/10.1016/0021-9045(78)90071-0>, was unavailable for this comparison.

Separate OpenAI Codex readings checked the source quantifiers, the degree obstruction, the estimates on the localized functions and the matching examples. These are written arguments, and the [Lean formalization](FORMALIZATION.md) came later. We make no claim of historical priority or external peer review.
