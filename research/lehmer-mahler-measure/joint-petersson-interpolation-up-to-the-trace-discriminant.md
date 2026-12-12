# Joint Petersson interpolation up to the trace discriminant

The low scalar Fourier measurements of the principal Salem period have a joint Gram estimate with no factor for the number of rows. This places the first possible recovery of the even-parity radical deficit at effective ideal norm at least $`D\exp(-C_B d)`$, where $`D`$ is the absolute discriminant of the trace field of degree $`d`$. The bound applies to arbitrary simultaneous choices of finite cusp, angular function, and totally positive rational squareclass. The estimated cutoff leaves the unrestricted period and Lehmer's conjecture open.

Use the principal binary label, the full proper quaternion genus probability, even trace degree, weight three at every real place with the prescribed signs, and a fixed Salem ceiling $`B`$. The quaternion algebra splits at every finite place. At two the trace field is absolutely unramified and the binary extension is unramified or split. Consider sequences with $`D^{1/d}\to\infty`$. Let $`X_U`$ be the window (CW1), with one representative $`\eta`$ of each totally positive rational squareclass, the ordinary finite Whittaker norm, and the original positive compact projection. A diagonal with ideal $`\mathfrak t`$ has effective ideal $`(\eta)\mathfrak t^2\mathfrak c`$ of norm at most $`U`$. The fixed padding $`\mathfrak c`$ is supported at two and the odd relatively ramified primes, with $`N\mathfrak c\le C_B^d`$. Write $`G`$ for the physical Petersson Gram including the raw finite Rallis convolution and $`G_0`$ for the compression of its model Gram, with the same extracted scalars. [Window and measurements CW1–CW5](the-complete-scalar-fourier-window-of-the-principal-period.md).

For every fixed $`0<\epsilon<64/71`$ there is $`C=C_{B,\epsilon}>1`$ such that, for $`1\le U\le D/C^d`$ and sufficiently large degree,
```math
 \left\|G_0^{-1/2}(G-G_0)G_0^{-1/2}\right\|
       \le C^d (U/D)^{64/71-\epsilon}.
 \tag{JI1}
```
The constant in the cutoff may be increased independently of the factor on the right. In particular, below $`D^{1-\kappa}`$ for any fixed $`\kappa>0`$, every linearly independent family of rows in the positive model range remains linearly independent in the physical space. The squared least norm of a cuspidal interpolant for arbitrary prescribed row values, with synthesis by the square root of the Rallis operator, agrees with the model squared least norm to relative error $`O_{B,\kappa}(D^{-c_\kappa})`$. This is an operator estimate on the full window, including model directions with zero principal-period evaluation.

## Joint cutoff on each finite Cartan shell

Take the normalized real lowest-weight wave at each $`\eta`$ of (PC2–PC3). Its squared radial law has independent $`v_\sigma=\eta_\sigma y_\sigma`$ with gamma shape two and rate $`4\pi`$. Denote the ordinary finite-to-physical Petersson Riesz synthesis without convolution by $`L`$. Write $`\mathcal W w`$ for the direct sum of the real waves times their finite data $`w`$. Its model norm is $`\|w\|`$. These normalizations use Petersson probability, the rational unipotent quotient of mass one, and quotient by the rational center with the specified signs. [Unfolding and lowering PC2–PC3](a-signed-petersson-correlation-for-the-unit-and-mixed-salem-rows.md#unfolding-the-signed-gram).

For $`T\ge1`$ use a smooth cutoff $`0\le\chi\le1`$ in
```math
             Z=\frac{D\prod_\sigma y_\sigma}{2T(N\mathfrak t)^2},
```
zero for $`Z\le1`$, one for $`Z\ge2`$, with bounded derivative in $`\log Z`$. The threshold follows the actual finite diagonal in each summand. Under a rational diagonal change both the product of real heights and the squared norm of the finite ideal scale together by the product formula. Write $`u_T(w)`$ for the periodization of $`\chi\mathcal W w`$. Its norm and that of each lowering derivative are computed by the single parabolic orbit. In fact (PC2) excludes a nonparabolic orbit even after a finite translation of cost less than $`2T`$. For two surviving pieces its lower bound on the cost is $`D\sqrt{YY'}/N(\mathfrak t\mathfrak t')>2T`$, where $`Y=\prod y_\sigma`$. In the parabolic orbit the horizontal character integral forces $`\eta=a^2\xi`$. The chosen representatives give $`a=\pm1`$, already accounted for by the center. This handles simultaneous nonprincipal diagonals and arbitrary angular sums. The identity-orbit norm before convolution is the ordinary integral on each level, with $`q^{2j}dk`$ on $`m(\pi^j)K_v`$. In particular, for every individual compact convolution supported at cost less than $`2T`$ the physical pairing of two cutoff waves equals their model pairing with that convolution. Finite angular functions may first be expanded on their compact quotient. Truncation of the real coordinates and the unfolded norm then justify the identity for the stated waves. [Fractional diagonal overlap and rational center PC2](a-signed-petersson-correlation-for-the-unit-and-mixed-salem-rows.md#a-single-denominator-for-two-finite-rows).

In one diagonal write $`H_t=N((\eta)\mathfrak t^2)\le U`$. The transition and omitted regions satisfy $`\prod v_\sigma\le 4T H_t/D`$. For each fixed $`0<s<2`$ their combined probability is bounded by
```math
 e_T=C_s^d(UT/D)^s,\qquad
 \mathbb E[v_\sigma^{-s}]=(4\pi)^s\Gamma(2-s).
 \tag{JI2}
```
Let $`a_T`$ multiply each level by its integral of $`\chi`$ against the radial probability. It preserves the compact range and $`1-e_T\le a_T\le1`$. Denote by $`P_\infty`$ the orthogonal projection onto the physical lowest types and by $`P_W`$ the projection onto the normalized real waves in the respective Whittaker summands. Unfolding against a lowest-weight form gives
```math
 P_\infty u_T(w)=L(a_Tw),\qquad P_W(\chi\mathcal W w)=\mathcal W(a_Tw).
 \tag{JI3}
```
On the model side the squared orthogonal remainder is bounded by $`e_T\|w\|^2`$. On the physical side it is at most $`C d e_T\|w\|^2`$. Indeed the weight-one raising identity bounds the squared norm off the lowering kernel at weight three by an absolute constant times the squared lowering norm. The conjugated identity treats an opposite real sign. The per-place projections commute and the joint lowest space is cuspidal. The lowering operator differentiates only $`\chi`$. Its squared norm at one place is bounded by the unfolded integral on its transition region, uniformly for every $`w`$ by the zero-cost case of the parabolic calculation. Summing in the real places gives the factor $`d`$. No sum over rows enters. Taking $`T=1`$, the isometry on the cutoff support and (JI3) give $`\|Lw\|\le2\|w\|`$ whenever $`e_1\le1/2`$.

## Summing the finite shells

Use the raw finite convolution of (CW4). Group its terms of Cartan cost $`\prod_v q_v^{j_v}\in[T,2T)`$ into $`A_T`$ for dyadic $`T`$ (powers of two). The place $`v`$ has tree displacement at most $`2j_v`$ and the transported compact factor at two has cost one. With $`\kappa_0=25/32`$, the sums of the shell operator norms from (PC4) are bounded by
```math
 C_{B,\delta}^d T^{-\kappa_0+\delta}
 \quad\text{on the full physical real rotation types},\qquad
 C_{B,\delta}^d T^{-1+\delta}
 \quad\text{on the lowest types and the Whittaker model}
 \tag{JI4}
```
for fixed $`0<\delta<\kappa_0`$. These bounds include the raw odd normalization. The relative discriminant has norm $`\exp(o_B(d))`$ and the dyadic depth factors cost at most $`C_B^d`$. They hold for arbitrary additive characters on the model: induction from the unitary character of the amenable unipotent group is tempered. The physical full-space exponent uses the general finite-place bound $`7/64`$. The lowest-weight part uses finite temperedness of the cohomological lift. [Raw shell proof and lifting hypotheses](a-signed-petersson-correlation-for-the-unit-and-mixed-salem-rows.md#finite-spectral-tails-on-the-whole-scalar-space). [Blomer and Brumley, Theorem 1](https://doi.org/10.4007/annals.2011.174.1.18). [Blasius, Theorem 1](https://www.math.ucla.edu/~blasius/papers/hmfrc1005.pdf).

Suppose $`e_T\le1/2`$. For given $`w,w'`$ apply (JI3) to $`a_T^{-1}w,a_T^{-1}w'`$, each of norm at most twice its original norm. Each finite shell operator commutes with both real projections. Subtracting the two pairings of the orthogonal remainders from the equal full cutoff pairings isolates the desired shell discrepancy. Cauchy–Schwarz and (JI2–JI4) bound the absolute difference between the shell pairings of $`Lw,Lw'`$ and $`\mathcal Ww,\mathcal Ww'`$ by
```math
 C_{B,s,\delta}^d T^{-\kappa_0+\delta}(UT/D)^s\|w\|\|w'\|.
 \tag{JI5}
```
For an arbitrary shell, the $`T=1`$ bound on $`L`$ and the second estimate in (JI4) give $`C_{B,\delta}^d T^{-1+\delta}\|w\|\|w'\|`$. Set $`z=U/D`$ and sum (JI5) up to $`T=z^{-2/(3-\kappa_0)}`$, then sum the latter bound above. Up to this switching point $`Tz\le z^{7/71}`$, so increasing the base of the exponential cutoff in (JI1) ensures $`e_T\le1/2`$ on the entire first range. With $`s`$ approaching two from below and $`\delta`$ approaching zero, the two geometric sums have exponents in $`z`$ approaching $`2/(3-\kappa_0)=64/71`$. Taking fixed parameters sufficiently close to these endpoints gives any strictly smaller exponent. The model Gram on its positive compact range has inverse norm at most $`C_B^d`$ by (CW4). This proves (JI1), and the stated interpolation follows by inverting the Gram of the synthesis map on its range.

## Mixed coefficients at the same cutoff

Let $`m`$ be the mixed covector with the original, full proper-genus probability, in the units $`8S/3`$ of (CW4). For $`1\le U\le D`$,
```math
                \|m\|_{G_0^{-1}}\le C_B^d (U/D)^{3/2}.
 \tag{JI6}
```
To see the dependence on degree, for an ideal of norm at most $`D^2`$ the divisor count is $`\le C_B^d`$ by (SM3). For $`1\le Y\le D^2`$ the numbers of ideals of norm at most $`Y`$ in either $`F`$ or its quadratic extension $`E`$ are $`\le C_B^dY`$: take Rankin at $`1+1/\log d`$, use (SM4) and $`\zeta_E(s)\le\zeta_F(s)^2`$ for $`s>1`$, and use $`\log D\le d\log(4B^2d)`$. Constant powers of the fixed padding are bounded by $`C_B^d`$ and eventually $`C_B^d D\le D^2`$. [Divisor and Euler estimates SM3–SM4](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

For any ordinary angular cell clear the fixed local denominators as in (CW4), writing $`\mathfrak s`$ for the resulting fractional content and $`H'=N((\eta)\mathfrak s^2)\le C_B^d H_t`$. A term with positive quaternion norm has $`0<4\nu_\sigma<\eta_\sigma`$ and $`\nu\in\mathfrak s^{-2}`$, with $`H'\ge1`$. The translated ideal box estimate (GI1) bounds their number by
```math
       C^d(1+\sqrt{H'}+H'/\sqrt D)\le C_B^d\sqrt U .
```
The real torus integral and the finite/horizontal normalization leave $`C_B^d/H_t`$. For each $`\nu`$ there are at most twice the divisor count for the binary norm ideal, and the quaternion first representation mean is at most $`H'\tau((\nu)\mathfrak s^2)/M`$, where $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. Thus every mixed coordinate has modulus $`\le C_B^d\sqrt U\,D^{-3/2}`$. The argument majorizes before averaging over proper quaternion classes. [Fractional box count GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Mixed first moment DR8](the-full-pure-window-for-radical-and-dyadically-split-salem-rows.md#beyond-the-first-mixed-norm-by-averaging-the-quaternion-coefficient).

There are at most $`C_B^d U^2`$ ordinary angular coordinates with a mixed term. Indeed the binary ideal $`\mathfrak l`$ in (CW3) has norm at most $`U N\mathfrak c`$. Its class leaves at most four possible classes of the finite diagonal. Independently count the effective ideal up to $`U`$, the at most $`2^d`$ unit squareclasses of generators, and the $`C_B^d`$ angular coordinates. This is a support count before the model whitening. The Euclidean norm bound and $`\|G_0^{-1}\|\le C_B^d`$ now give (JI6). The count involves no factor for unrestricted two-torsion in the ideal class group.

## What a larger scalar test must detect

Keep $`V_U`$ for the physical variational optimum over $`X_U`$ and $`\mathcal P`$ for the complete modeled pure dual energy in (CW5). There is a fixed $`e_B>0`$ such that for every fixed $`K>0`$ there is $`a_{B,K}>0`$ with
```math
 \left|V_U-\mathcal P\right|\le O_{B,K}(e^{-Kd})
 \qquad\left(D^{e_B}\le U\le D e^{-a_{B,K}d}\right).
 \tag{JI7}
```
For the upper bound, the modeled pure norm on the window is at most $`\sqrt{\mathcal P}\le C_B^d`$ by (CW5). Indeed the squared angular counts sum to at most $`2\cdot4^{\omega(\mathfrak q)}`$ per split ideal and radical support, so their norm-square weighted sum is bounded by a fixed power of $`\zeta_F(2)`$ times $`2^{\omega(\mathfrak r)+1}`$ for the radical divisor choices. Equations (JI1) and (JI6) give
```math
 V_U\le
 \frac{(\sqrt{\mathcal P}+C_B^d(U/D)^{3/2})^2}
      {1-C_{B,\epsilon}^d(U/D)^{64/71-\epsilon}}
```
whenever the denominator is positive. Choose $`a_{B,K}`$ sufficiently large. For the reverse estimate (CW8) supplies a lower bound $`\mathcal P-O_B(D^{-c_B})`$ at a fixed sufficiently small positive discriminant power $`D^{e_B}`$, and $`V_U`$ increases with $`U`$. The growing root discriminant makes this error $`o_B(e^{-Kd})`$ for every fixed $`K`$. At any fixed upper endpoint $`U\le D^{1-\kappa}`$ in this interval the agreement has a discriminant-power error.

Under the additional geometric hypotheses of (CW9), let the second invariant tangent have a nonempty odd radical ideal $`\mathfrak e_1`$ all of whose places have even parity, and set $`b_1=N\mathfrak e_1`$. Throughout (JI7) the signed geometric mass satisfies
```math
  \frac{\mathcal M(g_*)}{2S}-V_U
   =b_1^{-2}\big(1-K(\mathfrak e_1)+o_B(1)\big),\qquad
  K(\mathfrak e_1)\le1/85.
 \tag{JI8}
```
Here $`b_1\le\exp(o_B(d))`$. In particular a sequence of finite scalar tests reaching that geometric mass to $`o_B(b_1^{-2})`$ must eventually use effective norm exceeding $`D e^{-a_{B,1}d}`$. Monotonicity covers cutoffs below the bottom of (JI7) in this necessary condition. These conclusions quantify the extent of the residual norm deficit for the specified measurements. At and above the discriminant scale, the omitted nonparabolic correlations and the actual higher mixed coefficients still require control. [Geometric deficit and radical factor DR10](the-full-pure-window-for-radical-and-dyadically-split-salem-rows.md#beyond-the-first-mixed-norm-by-averaging-the-quaternion-coefficient).

## Physical energy in the intervening rows

Let $`f`$ denote the principal genus-mean scalar form with the inverse Rallis square root applied on the positive range, scaled so that $`\|f\|^2=\mathcal E_{\mathrm{inv}}/(8S/3)`$. With $`A`$ the corresponding positive raw convolution, let $`\Pi_U`$ project onto the physical span of $`A^{1/2}L(X_U)`$. The measured covector is the pairing with $`f`$, since moving the finite square root across the inner product cancels the inverse filter. Its Gram is $`G`$. Hence $`V_U=\|\Pi_U f\|^2`$, also when the synthesis has redundant tests. The ranges are nested, which gives the exact identity and the bound
```math
  \|(\Pi_{U_2}-\Pi_{U_1})f\|^2=V_{U_2}-V_{U_1}
       =O_{B,K}(e^{-Kd})
  \qquad(D^{e_B}\le U_1\le U_2\le D e^{-a_{B,K}d}).
 \tag{JI9}
```
Thus the part of the inverse-filtered physical form newly detected in this interval is small after orthogonalizing against the earlier rows. No orthogonality of the raw Fourier coefficients is assumed. [Inverse filter and original measurement WF6](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md#truncation-on-the-actual-adelic-horoballs).

On the hypotheses of (JI8), (SF12) also bounds the entire remaining physical energy by
```math
  0\le\|(1-\Pi_U)f\|^2
   \le b_1^{-2}\big(1-K(\mathfrak e_1)+o_B(1)\big).
 \tag{JI10}
```
Indeed (SF12) bounds $`\|f\|^2`$ by the signed geometric mass in (JI8), up to $`O_{B,K}(e^{-Kd})`$ for any fixed $`K`$. Reaching that geometric mass to $`o_B(b_1^{-2})`$ is equivalent to reaching the upper side of (JI10) to the same precision. The estimates give no positive lower bound on this remaining energy. [Geometric upper comparison SF12](the-full-signed-principal-period-at-growing-discriminant.md).

In full generality under (SF12) and for $`U\ge D^{e_B}`$, (DR6) first bounds the remaining physical energy by
```math
 \|(1-\Pi_U)f\|^2\le
 \sum_* b^{-2}\big(1-K(\mathfrak e)\big)W_*+O_{B,K}(e^{-Kd}).
```
The sum ranges over the groups surviving the odd-parity test of (DR2). This follows by subtracting the inner-window lower $`\mathcal P-O_B(D^{-c_B})`$ from the summed geometric majorant, using (CW5) with the same group indexing and normalization.

There is a complementary case with no residual radical sum. Assume (SF12), and that no positive geometric majorant $`W_*`$ occurs on a nonempty wholly even radical support. For example, this holds when every odd relatively ramified residue size is three modulo four. Then $`\mathcal M(g_*)/(2S)\le\mathcal P`$ because every surviving summand of (DR6) has $`K(O_F)=1`$. The lower estimate at $`U=D^{e_B}`$ in the proof of (JI7) and monotonicity give
```math
       \|(1-\Pi_U)f\|^2=O_{B,K}(e^{-Kd})
       \qquad(U\ge D^{e_B})
 \tag{JI11}
```
for every fixed $`K>0`$. In this case the projection estimate includes all remaining physical directions, even above the discriminant cutoff. The rate in (JI11) uses both the signed comparison (SF12) and the majorization of each physical group after its orientations are combined. [Geometric majorant DR6](the-full-pure-window-for-radical-and-dyadically-split-salem-rows.md#the-geometric-weight-of-a-primitive-isotropic-residue).

For all the fields satisfying (SF12), even with unrestricted odd relative ramification, this gives a numerical upper bound on the proportion missed. In (DR2) write $`Q`$ for the norm of the primitive split ideal. The two-height bound and Rankin sum at the end of (DR10) make the sum of all majorants with $`Q>1`$ equal to $`o_B(1)`$, uniformly at a bounded Salem ceiling. Indeed $`\log Q\gg d/(L\log^{26}(6d))`$ there, where the primitive period $`L\le\log B`$, and the logarithms of the Euler and radical-divisor losses are of smaller order. For $`Q=1`$ the unit and the second invariant tangent are the only possibilities. The former has both weights one. If the latter has no surviving nonempty radical support, every invariant majorant agrees with its modeled pure weight. Thus the missed proportion is $`o_B(1)`$ in that case.

Otherwise let $`b`$ be the norm of its nonempty wholly even radical support and write $`k=K(\mathfrak e_1)`$. The model and geometric weights of the second tangent are respectively $`k/b^2`$ and $`1/b^2`$, by (DR10). Hence $`V_U\ge1+k/b^2-o_B(1)`$ while $`\|f\|^2\le1+1/b^2+o_B(1)`$. For $`U\ge D^{e_B}`$ it follows that
```math
 \frac{\|(1-\Pi_U)f\|^2}{\|f\|^2}
   \le \frac{1-k}{1+b^2}+o_B(1)
   \le \frac{1-\kappa_5}{26}+o_B(1).
 \tag{JI12}
```
Every prime factor of $`b`$ has residue size one modulo four. At $`b=5`$ there is exactly one such prime and $`k=\kappa_5`$. In all other cases $`b\ge9`$ and $`1/(1+b^2)\le1/82`$. Formula (RW2) gives $`\kappa_5=2/(176-6\xi)`$, with $`0<\xi<1`$ and $`\xi+\xi^{-1}=146/5`$. Thus the universal upper limit in (JI12) is approximately $`0.038024`$. This is an upper limit on the complement of the physical projection, with no assertion that any Salem field realizes equality. [The second tangent and invariant normal ideals](the-physical-period-at-the-second-ramified-index.md#the-second-tangent-of-the-geometric-minimizer). [Exact radical fiber constant RW2](the-second-squareclass-and-its-radical-whittaker-fiber.md).

The global unweighted genus-mean norm further bounds this complement by $`D^{-\min(e,1/2)+o(1)}`$ in squared norm above every fixed $`D^e`$, for $`0<e<1`$, under the field hypotheses here and for every odd radical parity. This determines the discrepancy for the whole scalar period in the case of (JI8). [Whole inverse period GN8–GN10](the-whole-inverse-period-from-the-unweighted-genus-mean-norm.md#the-remaining-difference-from-the-signed-mass).
