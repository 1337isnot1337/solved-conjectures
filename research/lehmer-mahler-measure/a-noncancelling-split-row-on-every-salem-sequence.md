# A noncancelling split Fourier row on every Salem sequence

Let $`E/F`$ be the bounded-Salem, even-trace-degree model with quaternion algebra split at all finite places and absolutely unramified dyadics split or unramified in $`E`$. Write $`d=[F:\mathbb Q]`$, $`D=|\mathrm{disc}(F)|`$, and use the principal inverse energy and its unit scale $`8S/3`$ from (WF1). Let $`k`$ be the number of principal unit squareclasses retained in (WF1), one or two. Whenever $`D^{1/d}\to\infty`$, the actual principal inverse energy satisfies
```math
  \frac{\mathcal E_{\mathrm{inv}}}{8S/3}
          \ \ge\ k+\exp[-(\log 16+o_B(1))d].
                                                                     \tag{NR1}
```
If the primitive positive Salem periods tend to zero, one can replace $`16`$ by $`\theta^8<10`$, where $`\theta`$ is the plastic number, the real root of $`X^3-X-1`$. The additional measurement is at a primitive good split ideal. The construction works whether or not five is a relative norm. It upgrades the *modeled* unit baseline $`k`$, including its physical diagonal error. The same split directions enter the formal geometric count, so (NR1) does not compare the inverse energy with the whole signed geometric mass. [Unit baseline WF1](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md). [Geometric split weights CU7–CU8](conjugation-and-the-split-ideal-rows-of-the-principal-period.md#the-same-oriented-ideals-in-the-signed-geometric-sum).

## A primitive ideal with equal orientation signs

Write $`\beta`$ for the primitive positive norm-one Salem unit and $`\tau_n=\beta^n+\beta^{-n}`$. For each $`n\in\{2,4,8\}`$ take
```math
 f(X)=(X-1)^2+1,\qquad x_n=f(\beta^n),\qquad
 \eta_n=N_{E/F}(x_n)=(1-\tau_n)^2+(\tau_n-2)^2 .
                                                                     \tag{NR2}
```
Both primary real coordinates of $`x_n`$ are positive. At every odd relatively ramified prime, reduction of the relative involution is the identity and reduction of $`\beta`$ is $`\pm1`$. Hence $`x_n\equiv f(1)=1`$. At the dyadics $`x_n`$ reduces to a power of the unit $`\beta`$. The resultant of $`f`$ with $`X^2f(1/X)`$ is five. Thus the ideal gcd of $`(x_n)`$ and its conjugate divides $`(5)`$ in $`E`$. At a common prime above five, the two polynomials have just the common root $`-1`$ modulo five. The condition $`\beta^n\equiv-1`$ occurs for at most one of the three exponents at each such prime. Inert primes cannot occur: a norm-one residue then has order dividing $`q+1\equiv2\bmod4`$ and no even power equals minus one. Relatively ramified primes have already been excluded. Thus the gcd is $`\mathfrak b_n O_E`$ for a base ideal supported on split primes above five, and
```math
             \prod_{n=2,4,8}N\mathfrak b_n\le 5^d .
```
Here a split prime and its conjugate have the same minimum of the two valuations. The integral resultant bounds that minimum by the valuation of five, including absolute ramification.

For each of these fixed $`n`$, $`N_{F/\mathbb Q}\eta_n=4^{d+o_B(d)}`$. Indeed the absolute height of $`\beta^n`$ is $`n\log\beta/(2d)`$. Its compact conjugates equidistribute on the unit circle by Bilu's theorem, counted with their multiplicities if one passes to a subfield. The mean of $`\log|f|`$ there is $`\log2`$ by Jensen's formula; the two exceptional real values are bounded above and below at fixed Salem ceiling. This reasoning is uniform over the three exponents. [Bilu, *Limit distribution of small points on algebraic tori*, Theorem 1.1](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf#page=1).

Choose $`n`$ with $`N\mathfrak b_n\le5^{d/3}`$ and abbreviate $`\mathfrak b=\mathfrak b_n`$. The primitive ideal $`\mathfrak l=(x_n)(\mathfrak b O_E)^{-1}`$ is coprime to its conjugate. Its relative norm $`\mathfrak q=(\eta_n)\mathfrak b^{-2}`$ is integral, supported on odd good split primes, and has absolute norm
```math
 (4/5^{2/3})^{d+o_B(d)}\le Q=N\mathfrak q\le4^{d+o_B(d)}<5^d .
                                                                     \tag{NR3}
```
In particular $`Q>1`$ eventually. Every prime of residue size three modulo four has even valuation in $`\eta_n`$. Over the residue field minus one is a nonsquare, so the valuation of a nonzero sum of two squares is twice the smaller valuation of the two summands before squaring. Subtracting twice the valuation of $`\mathfrak b`$ preserves this parity. At a split prime with exponent $`m`$ the two extreme orientations differ in sign by $`(-1)^{m(q-1)/2}`$. Thus all the selected orientations have the same sign. The sum-of-squares identity also gives $`(-1,\eta_n)_{F_v}=1`$ at each dyadic place, so this choice is in the same dyadic sign sector as the unit. At least two orientations are selected: $`\mathfrak l`$ and $`\bar{\mathfrak l}`$ are distinct, and on the diagonal of ideal $`\mathfrak b^{-1}`$ the required principal representatives are respectively $`x_n`$ and $`\bar x_n`$. This is the label test of (CU4), and it works when the base content is nonprincipal.

## Transfer beyond the previous small-ideal cutoff

Take the local test (CU3–CU5) on the indicated diagonal for the frequency $`\eta_n`$. At a split exponent $`m=2j+\delta`$ use the normalized difference $`e_j-q^{-2}e_{j-1}`$ for $`j>0`$, and the endpoint for $`j=0`$. These differences require the binary allocations to be primitive at that prime. Keep the calibrated tangent tests at the odd ramified and dyadic places. On the original diagonal and on each preceding diagonal in the differences the mixed Fourier threshold excludes all quaternion terms of nonzero norm: the effective index norm is at most $`Q<5^d`$. More explicitly, all the good differences only reduce the effective index, and the physical bad tests have the integral quaternion support of the pure unit row, possibly with extra vanishing. The binary support needed for this bound at an odd ramified Weyl sheet is integral: in the adjacent model its finite Fourier transform is supported on nonzero scalar residue, zero quaternion residue, with the integral radical indicator. The transported dyadic evaluation has integral binary support and quaternion cutoff $`2M`$ after the usual fixed initial diagonal. Thus the competing binary and reduced quaternion norms lie in the indicated inverse square of the diagonal ideal, just as in (MB1). The binary kernel vanishes on its zero vector at the primary real place. Equivalently the elementary norm inequality for two totally positive effective integral frequencies $`\alpha,\nu`$ gives $`N(\alpha+4\nu)(N\mathfrak t)^2\ge5^d`$ by multiplicative Minkowski. [Arithmetic threshold MB1](the-first-mixed-fourier-band-of-the-salem-genus-mean.md#three-ratios-with-a-sharp-first-off-diagonal-threshold). [Ramified support WF2](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md#the-adjacent-weyl-row-and-its-exact-gram).

Let $`s`$ be the signed number of selected orientations. The exact squared measurement in modeled unit-row units is consequently
```math
       W=\frac{|s|^2}{Q^2\prod_{\mathfrak p\mid\mathfrak q}(1+q_{\mathfrak p}^{-2})}
             \ \ge\ 16^{-d+o_B(d)} .                                  \tag{NR4}
```
This is (CU5) applied to its actual Fourier coefficient; $`|s|\ge2`$ and $`\log\zeta_F(2)=o_B(d)`$. If the new rational squareclass differs from a retained unit squareclass, the modeled cross term is zero by horizontal integration. Otherwise the unique rational rescaling, up to sign, identifies the corresponding models. The unit then has effective exponent zero at every good prime. The new ideal is nontrivial and of even valuation throughout in this case. At some prime it uses $`e_j-q^{-2}e_{j-1}`$ with $`j>0`$, which is orthogonal to the unit endpoint in the **raw** local Gram (CU3). Thus all the retained functionals have identity modeled Gram. No assumption on the squareclass of $`\eta_n`$ is needed. [Primitive test, sign and exact normalization CU3–CU5](conjugation-and-the-split-ideal-rows-of-the-principal-period.md#the-exact-test-at-a-split-prime). [Subexponential zeta bound](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth).

The fractional Petersson calculation below bounds each nonparabolic entry by $`D^{-2}\exp(O_B(d))`$. In particular it applies to the content-extracted diagonal even when the content ideal is nonprincipal.

For the at most three tests, the joint inverse variational bound is at least $`(1-O(D^{-2}\exp(O_B(d))))(k+W)`$. The error is smaller than (NR4) by a factor tending to zero when the root discriminant grows. This proves (NR1).

## A smaller split row if the primitive periods shrink

Let $`p(X)=X^3-X-1`$ and let $`L=\log\beta\to0`$. The resultant of $`p`$ with its reciprocal is minus one, and $`p(\pm1)=-1`$. In characteristic two both reductions are irreducible cubics, with roots of order seven. Choose $`n`$ to be the smallest power of seven strictly greater than $`7d`$. At every split dyadic prime of residue size $`2^f`$ the unit $`\beta^n`$ has order prime to seven. Indeed if $`3\mid f`$ then $`v_7(2^f-1)=1+v_7(f/3)`$ by the binomial lifting identity, and otherwise seven does not divide that order. At a relatively inert prime, divisibility of $`p(\beta^n)`$ would force divisibility of its conjugate, impossible by the unit resultant. At every odd relatively ramified prime the residue $`\beta^n=\pm1`$ is harmless. The same statements hold if $`n`$ is replaced by $`2n`$.

Choose one of $`n,2n`$ for which $`\beta^n`$ stays a fixed positive distance from $`\theta`$, again denoting the chosen value by $`n`$. This is possible because the positive zero $`\theta`$ and its square root are distinct; for example a fixed sufficiently short neighborhood of $`\theta`$ has square disjoint from itself. Now put $`x=p(\beta^n)^2`$. It is positive at both primary places and is coprime to its conjugate, including all bad places. The entire relative norm ideal $`\mathfrak q=(N_{E/F}x)`$ is good split and all its exponents are even.

We have $`n=O(d)`$ and $`nL=o(d)`$. Thus $`\beta^n`$ has height tending to zero even for these moving exponents. Bilu's theorem again applies, with multiplicities, to its compact conjugates. The logarithm of $`|p|`$ is continuous and bounded on the circle. The two exceptional real logarithms are $`O(1+nL)=o(d)`$ in absolute value by the choice avoiding $`\theta`$ and by $`|p(z)|\ge1`$ on $`0\le z\le1`$. Jensen's formula gives the circle mean $`\log\theta`$. Hence
```math
        Q=|N_{E/\mathbb Q}p(\beta^n)|^2
          =\theta^{4d+o(d)},\qquad
          W\ge\theta^{-8d+o(d)} .                                     \tag{NR5}
```
Since $`\theta^4<5`$, the physical purity and Gram estimates just proved apply with the identity content ideal. This yields the claimed improvement. [Moving powers in the Salem height normalization](degree-uniform-average-of-cyclic-resultants.md).

Both families produce actual non-invariant split tangent lines. Formula (CU7) assigns the same orientation count and density to their geometric contribution, multiplied by the relevant compact rank ratio; in a full sector it agrees with (CU5). Detecting the additional row above the unit baseline therefore does not establish excess over all the signed arithmetic terms, even though its contribution dominates the unit Petersson error. [Compact rank and remaining signed comparison OC12](the-full-odd-compact-rank-of-the-principal-period-minimizer.md#consequence-for-all-calibrated-split-ideal-rows).

## The simultaneous estimate on all fractional charts

Let $`\mathscr I`$ consist of the pairs in (CU4) with selected orientations, no ramified radical part, and arbitrary good split norm $`Q`$. Include each pair of effective ideal and rational squareclass once. Let $`W`$ be its weight from (CU5). Then
```math
 \frac{\mathcal E_{\mathrm{inv}}}{8S/3}
 \ge (1-D^{-2}\exp(O_B(d)))\sum_{\substack{\mathscr I\\ Q<5^d}} W
 \ge \sum_{\mathscr I}W-5^{-d+o_B(d)}-D^{-2}\exp(O_B(d)).
 \tag{NR6}
```
The estimate imposes no bound on the norm of a fractional diagonal representing such a row and needs no principality hypothesis. The error tends to zero in the growing-root-discriminant regime. The estimate compares to the modeled sum on this whole part of the geometric count, with the precise individual rank weights given by (CU7).

We prove the field-uniform off-diagonal estimate with two finite diagonals $`m(t),m(t')`$, writing $`\mathfrak t,\mathfrak t'`$ for their fractional ideals, $`T=N(\mathfrak t\mathfrak t')`$ and $`V=\sqrt{N\eta\, N\xi}`$ for the archimedean scaling of (BR7). Start with individual diagonal evaluations before taking the differences. The adjusted frequency ideals $`\mathfrak t^2(\eta)`$ and $`\mathfrak t'^2(\xi)`$ are integral with norms at most $`5^d`$, as are all predecessors used in (CU3). In particular $`1\le TV\le 5^d`$. Moving both diagonals through an open orbit gives
```math
 m(t)^{-1}n(x)w_c n(y)m(t')
       =n(x/t^2)\,w_{ctt'}\, n(y/t'^2).
 \tag{NR7}
```
This identity applies in the different-adjusted coordinates as well, with $`c`$ replaced locally by $`c/d_v`$ for a different generator $`d_v`$. The two open changes of variable cost $`|tt'|_v^2`$; the single unipotent integral on a modeled diagonal costs $`|t|_v^2`$ or $`|t'|_v^2`$. Dividing by their geometric mean thus leaves $`\prod_{v<\infty}|tt'|_v=1/T`$. Equivalently a normalized local point evaluation transforms with the square root of its diagonal Jacobian. The fixed bad-place Weyl factors and compact averages occur to the outside of (NR7) and remain the original bounded-depth tests. Away from the primes of the two adjusted frequency ideals and the original exceptional primes, both characters now have unit frequency, as required in (BR5). On the additional primes apply the absolute ball count (BR6). Its factors $`q^{O(1)}`$ have product $`\exp(O(d))`$. In the split row differences the normalized coordinate evaluations and their coefficients cost at most $`q^{O(1+m+m')}`$ for effective valuations $`m,m'`$. Their product, including the number of summands, remains $`\exp(O(d))`$. One can also see the adjusted point norms directly in (CU3), since $`1\le G_{jj}\le(1-q^{-2})^{-1}`$. This accounting involves no factor depending on the norm of an unadjusted cusp representative.

Write $`(c)\mathfrak D^{-1}\mathfrak t\mathfrak t'=\mathfrak a/\mathfrak b`$ in coprime ideals, $`A_1=N\mathfrak a`$, $`B_1=N\mathfrak b`$, $`X=1/c`$. Then
```math
 X\in\Lambda=\frac{\mathfrak t\mathfrak t'}{\mathfrak D\mathfrak a},
 \quad B_1=\frac{D A_1}{T}|N X|,
 \quad \Lambda^\vee=\frac{\mathfrak a}{\mathfrak t\mathfrak t'},
 \quad \mathrm{covol}(\Lambda)=\frac{T}{\sqrt D A_1}.
 \tag{NR8}
```
The factor $`1/T`$ in (NR7) combines with $`B_1^{-3}`$ and the $`V^2`$ from the real orbital integrals to replace $`V^2`$ in (BR7) by $`(TV)^2`$. For the resulting sum on $`\Lambda`$ scale the coordinates by $`w_\sigma=\sqrt{\eta_\sigma\xi_\sigma}`$. A nonzero point of the scaled dual has product of absolute coordinates at least $`A_1/(TV)`$. The same bandlimited majorant as in (BR7), now at spacing $`\tfrac12\min(1,(A_1/(TV))^{1/d})`$, bounds the lattice sum by
```math
 C^d\sqrt D A_1\,\frac{\max(1,TV/A_1)}{TV}
       \le C^d\sqrt D A_1 .
```
Summing the numerator Euler majorant by (BR8) gives the error $`D^{-2}\exp(O_B(d))`$ per pair. For the parabolic contribution, a rational diagonal must satisfy $`\xi=a^2\eta`$ with $`a\in F^\times`$. When it exists, put both rows at frequency $`\eta`$ by replacing the diagonal for $`\xi`$ with $`at'`$. This keeps its effective ideal unchanged. At a good split prime, a unit multiple of the resulting diagonal gives the same spherical evaluation. The parity $`\delta`$ of the two exponents agrees there, and their coordinates in (CU3) are exactly the vectors $`d_j`$ and $`d_{j'}`$ for their two effective exponents $`2j+\delta,2j'+\delta`$. Distinct effective ideals differ at some good split prime, where these vectors are orthogonal. Real scaling phases and the other finite factors cannot change this zero. If the ideal and rational squareclass both agree, only one row is included; its coefficient (CU5) already sums the signed principal orientations. The rational signs $`\pm a`$ use the same central convention as the unit diagonal in (BR1). Thus the normalized parabolic Gram is the identity. [Raw orbital integrals and the inverse-different Fourier box BR3–BR8](the-physical-increment-of-the-first-mixed-salem-row.md).

Finally there are at most $`2\cdot 2^{\omega(\mathfrak q)}`$ selected tangent lines above a fixed split ideal $`\mathfrak q`$, summed over squareclasses, by the two unit parities in (CU8). Consequently the number of tested rows is at most $`2(5^d)^2\zeta_F(2)^2=\exp(O(d))`$. The Gram operator error is bounded by this number times the largest entry error. All tested measurements are pure by the strict effective norm cutoff, giving the first inequality of (NR6). For the remainder one has $`\sum_\eta W(\eta,\mathfrak q)\le 2\cdot4^{\omega(\mathfrak q)}/(N\mathfrak q)^2`$. The Rankin estimate in the split-ideal paper bounds its sum for $`Q\ge5^d`$ by $`2(5^d)^{-1+t}\zeta_F(1+t)^4`$ for $`t\downarrow0`$ chosen there with $`\log\zeta_F(1+t)=o_B(d)`$. The total sum of all $`W`$ is $`\exp(o_B(d))`$ by the same bound at exponent two. This proves the second inequality. The tail here bounds the omitted unit-at-ramification split weights and hence their normalized geometric contributions in (CU7), whose individual rank ratios are at most one. Ramified radical parts in (CU8), other geometric errors, and mixed Fourier coefficients above the purity threshold retain their own estimates. [Counting selected orientations and bounding the ideal tail](conjugation-and-the-split-ideal-rows-of-the-principal-period.md#a-finite-salem-field-and-the-remaining-discrepancy).

## The mixed increment after the whole pure window

Suppose additionally that five is not a relative norm and that the root discriminant grows. Denote by $`V_{\mathrm{window}}`$ the exact joint variational lower bound for all the tests in (NR6), before comparison with their modeled Gram. Let $`V_{\mathrm{augmented}}`$ also use the mixed test of (MI2). Then the signed physical Schur complement satisfies
```math
 V_{\mathrm{augmented}}-V_{\mathrm{window}}
     =\Delta_5\bigl(1+O(D^{-1/2+o(1)})\bigr),
            \qquad \Delta_5=D^{-3+o(1)} .
 \tag{NR9}
```
Indeed every pure frequency is a relative norm, so no rational square rescales it to five. The mixed frequency has effective norm exactly $`5^d`$, which is admissible in (NR7) and (NR8); purity is needed only for the other rows. The cross block of the mixed test against the entire pure window therefore has Euclidean norm at most $`D^{-2}\exp(O_B(d))`$, using the row count above. The inverse pure Gram has norm $`1+O(D^{-2}\exp(O_B(d)))`$, and the vector of pure measurements has squared norm $`\sum W\le 2\zeta_F(2)^4=\exp(o_B(d))`$. Consequently orthogonal projection against all pure measurements changes the mixed amplitude by at most $`D^{-2+o(1)}`$, while its original modulus is $`\sqrt{\Delta_5}=D^{-3/2+o(1)}`$. Its squared functional norm after projection is $`1+O(D^{-2+o(1)})`$. The exact variational Schur formula gives (NR9). The error comparing the whole pure Gram with its modeled sum can still exceed $`\Delta_5`$; (NR9) measures the increase over the physical pure tests. [Mixed amplitude and its calibrated local norm](a-mixed-squareclass-in-the-physical-inverse-period.md). [Petersson Schur complement BR2](the-physical-increment-of-the-first-mixed-salem-row.md).
