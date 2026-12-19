# Overlapping geodesic tubes at the square of the trace discriminant

Let $`F`$ be the trace field of a Salem number at most $`B`$, with even degree $`d`$, absolute discriminant $`D`$, and quaternion algebra split at all finite places. Use the principal binary slice in the physical five-dimensional quotient. Suppose $`d,D^{1/d}\to\infty`$. A radius $`R=\tfrac12\mathop{\mathrm{arcosh}}(D^2)`$ gives the **principal genus-mean period** an effective tube factor of at least $`c_B^d D^2`$, even after charging the absolute overlap of every pair of lifts. This cancels the discriminant power in the known squared norm of that period. The optimal degree-root constant for this comparison is $`3/(128\pi^3)`$. The returns with a common marked unit tangent account for it, and their signed scalar contribution has the same degree-root size as their absolute contribution.

## A pair of tubes

For an oriented lift $`A`$, let $`s_A`$ be the signed axial coordinate of the nearest point on $`A`$, and let $`r_A`$ be distance to $`A`$. Write $`F_A=\mathbf1_{r_A\le R}\,ds_A`$. Its pointwise norm is $`\mathbf1_{r_A\le R}/\cosh r_A`$. Put $`A_R=2\pi^2(\tfrac12\sinh^2 R-\log\cosh R)`$ and $`H=\cosh(2R)`$. For $`R\ge1`$, $`A_R\asymp H`$. If $`A,B'`$ have perpendicular of length $`\Delta`$ and $`u=\cosh\Delta\ge2`$, then, with an absolute constant,
```math
 J_R(A,B')=\int_{\mathbb H^5}|F_A|\,|F_{B'}|\,dx
       \le C A_R u^{-2}\mathbf1_{u\le H}.                              \tag{OT1}
```

Indeed put $`k_Q(x,y)=\mathbf1_{d(x,y)\le Q}/\cosh d(x,y)`$. The integral of $`k_{R+1}(x,A(s))`$ in $`s`$ dominates a fixed multiple of $`|F_A(x)|`$: within unit axial distance of the foot, the distance cosine is $`\cosh r_A\cosh(s-s_A)`$ and the distance is at most $`r_A+1`$. For two points $`y,z`$ at distance $`t`$, use axial coordinate $`v`$ about their midpoint and radial distance $`\rho`$ to their common line. The two distance cosines are $`\cosh\rho\, C_\pm`$, where $`C_\pm=\cosh(v\pm t/2)`$. The volume element is $`\sinh^3\rho\cosh\rho\,d\rho\,dv\,d\Omega_3`$. The cutoff bounds $`\cosh\rho`$ by $`\cosh(R+1)/\max(C_+,C_-)`$. Integration of $`\sinh^3\rho/\cosh\rho`$ up to that cutoff yields
```math
 \int k_{R+1}(x,y)k_{R+1}(x,z)\,dx
 \le C e^{2R}\int_{\mathbb R}
             \frac{dv}{C_+ C_-\max(C_+,C_-)^2}
 \le C' e^{2R-2t}.
```
In fact $`C_+C_-\ge e^t/4`$ and $`\max(C_+,C_-)\ge e^{|v|+t/2}/2`$. For the axes, parameterize from the two feet. If $`c`$ is the cosine between the transported oriented tangents, then
```math
 \cosh d(A(s),B'(t'))=u\cosh s\cosh t'-c\sinh s\sinh t'
                   \ge (u/2)\cosh s\cosh t'.
```
Integrating the point estimate over $`s,t'`$ now uses only $`\int_{\mathbb R}\cosh^{-2}s\,ds=2`$. The original tubes have disjoint interiors for $`\Delta\ge2R`$, giving the support assertion. All distinct Salem lifts in this model satisfy $`u\ge2`$. [Distance bound for actual lifts](integral-binary-coefficients-and-coplanar-axis-counts.md).

## A period representer on the physical quotient

Let $`m=m_H`$ be the quaternion mass, $`\pi_i=1/(mw_i)`$ the probability on oriented principal records, $`w_i`$ their pointwise stabilizer orders and $`L`$ the pure primitive translation length. For a target lift $`A_i`$, let $`B'`$ run over the distinct other principal axis lifts in the same component, modulo pure translations on $`A_i`$. This counts incoming translates of the same geodesic as well. Define
```math
 Q_R=\sum_i\pi_i\sum_{B'} J_R(A_i,B')/A_R,\qquad
 E_R=\frac{A_R}{1+Q_R/L}.                                               \tag{OT2}
```
For the actual locally constant coefficient frame of a geometric input $`g`$, write $`r(g)`$ for its evaluation-vector squared norm, $`N(g)`$ for its probability squared norm and $`V_{\rm tgt}`$ for the physical-to-probability volume factor. The principal mean $`P=\sum_i\pi_i P_i(g)`$, including the allowed unitary marking phases in the periods, satisfies
```math
              |P|^2\le
          \frac{2 r(g) V_{\rm tgt}N(g)L}{m E_R}.                       \tag{OT3}
```

For each oriented record, multiply $`F_{A_i}`$ by its parallel evaluation vector and phase and sum its translates over cosets of the oriented axis stabilizer. Add the resulting sections over the records and call the sum $`F`$. The stabilizer fixes this vector and $`ds_{A_i}`$. Pairing a closed one-form with one periodized term unfolds to the cyclic tube integral divided by $`w_i`$. The spherical average of its axial component integrated over one period equals $`2\pi^2P_i(g)`$ at every radius, by closedness. Multiplication by the remaining radial factor and integration give $`A_R P_i(g)/w_i`$. Hence $`F/(m A_R)`$ represents $`P`$ on these closed forms, with the conjugate phase if required by the inner-product convention. [Closed-form identity TU2](closed-one-form-period-tubes.md). [Evaluation vectors and volume in QP11](quaternion-auxiliary-rallis-interface.md).

To bound $`\|F\|^2`$, unfold the first axis in the inner product. Each geometric lift appears at most twice in the second sum, including the coincident axis. This counts both orientations also when a reversal belongs to the setwise stabilizer. The integral of $`|F_{A_i}|^2`$ over its pure cyclic tube is $`L A_R`$. On every distinct axis the pure translation group acts freely on its translates, since a nonzero power of a hyperbolic translation preserves only its own axis. Summing the second-axis orbit therefore unfolds the cyclic integral to $`J_R(A_i,B')`$ in the universal cover. The fiber inner products have modulus at most $`r(g)`$. These bounds give $`\|F\|_{\rm phys}^2\le2r(g)m A_R(L+Q_R)`$. The physical form has squared norm $`V_{\rm tgt}N(g)`$, proving (OT3). In particular no maximal tube multiplicity occurs in this estimate. [Oriented records and stabilizer multiplicities](counting-marked-salem-geodesics.md).

## Summing the perpendiculars at growing height

Let $`\overline N_j(S)`$ be the mean under $`\pi_i`$ of the actual incoming pure-translation orbit count up to distance cosine $`S`$, from the principal slice to itself. The ranks $`j=1,2`$ correspond to parallel and skew transported tangent lines. For $`D\le S\le D^2`$,
```math
 \overline N_1(S)\le C_B^d S^3/D^2,\qquad
 \overline N_2(S)\le C_B^d S^4/D^4.                                   \tag{OT4}
```
For rank one the height parameter $`k`$ has primary size $`O(S)`$ and bounded compact coordinates. The translated box bound GI1 gives at most $`C^d S/\sqrt D`$ heights. The number of timelike normal lines for each height is at most $`C_B^d`$ by the divisor estimate at polynomial discriminant scale. The exact Brandt mean on each line is at most $`C_B^d S^2/D^{3/2}`$. The estimate even permits other source binary classes. [Height and normal-line count WC3](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md). [Translated-box bounds GI1](gaussian-interpolation-for-short-perpendiculars.md).

For rank two the two binary coefficients belong to the fixed lattice $`O_E`$, since both binary endpoints are principal. Choose the first coefficient $`a`$ modulo the even powers of the primitive positive unit. Its two real coordinates are $`O_B(S)`$ and its compact absolute values are at most one. The norm-box estimate (NL2), with $`D_E\ge D^2`$, gives at most $`C_B^d(1+S+S^2/D)\le C_B'^d S^2/D`$ choices. For fixed $`a`$, the difference $`w=N_{E/F}(a)-N_{E/F}(b)`$ has primary size $`O(S)`$ and bounded compact coordinates. Hence there are at most $`C^d S/\sqrt D`$ choices. This fixes the element norm of $`b`$. Its ideal has at most $`C_B^d`$ possibilities by the divisor estimate, and generators of the specified norm differ by a norm-one unit. Independent even powers for $`a,b`$ are available from the two translation actions, leaving bounded sign and parity multiplicities. For each resulting binary map the normalized mean number of quaternion completions is at most $`C_B^d S/D^{5/2}`$ by (NL1). Multiplying proves (OT4). [Fixed binary endpoints, ideal boxes and quaternion completions](skew-returns-for-arbitrary-binary-ideal-labels.md). [Divisors at polynomial discriminant height](second-moment-of-realized-rank-one-returns.md).

For $`1\le S\le D`$ use (WC3) and (NL3), respectively $`C_B^d S^{5/2}/D^{3/2}`$ and $`C_B^d S^{5/2}/D^{5/2}`$. In the latter estimate the dyadic scale of a coefficient is comparable to the height by $`\sqrt{N(a)_0}+\sqrt{N(b)_0}=u`$ and the difference of these roots has modulus at most one. The geometric sum over scales retains the same bound. Divide each dyadic count by the square of its characteristic height in (OT1). For $`D\le H\le D^2`$ this gives
```math
 Q_R\le C_B^d\left(D^{-1}+H/D^2+H^2/D^4\right).                     \tag{OT5}
```
At $`H=D^2`$, $`E_R\ge c_B^d D^2`$, since $`\log L=o_B(d)`$. One can instead choose $`H=D^2/K_B^d`$ for a sufficiently large fixed $`K_B`$; then $`Q_R/L`$ tends to zero exponentially in $`d`$. Thus the absolute off-diagonal charge can be smaller than the diagonal even when the radius differs from $`\log D`$ by only $`O_B(d)`$.

For the unit input $`u_1(a,i)=\sqrt h\,\mathbf1_{a=1}`$ on the joint probability space, $`P_{u_1}=P/\sqrt h`$. Its unweighted squared period synthesis is $`\mu_1=hL\|\mathcal T u_1\|^2`$. The upper norm and the coordinate lower bound on the first-frequency subgroup, which includes the principal class, give $`\mu_1=D^{-2}(64\pi)^{-d}\exp(o_B(d))`$ with the permitted dyadic character. Consequently $`E_R\mu_1\ge c_B'^d`$ at $`H=D^2`$. Applying the exact period minimization used in (ER3) to (OT3) gives $`hL E_R\langle\mathcal R^\dagger\mathcal T u_1,\mathcal T u_1\rangle\le C_{\rm geom}`$, with the same $`C_{\rm geom}=\kappa_6\sigma^2 r_{\max}V_{\rm tgt}/(m V_{\rm src})`$. This is a single physical input comparison. [Sharp unit-coordinate bounds](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows). [Exact minimum and geometric constant](explicit-returns-of-the-principal-salem-axis.md#testing-unequal-radii-on-the-joint-packet).

## The skew contribution at the critical radius

At $`H=D^2`$ the contribution $`Q_R^{\rm skew}`$ from skew returns alone satisfies $`Q_R^{\rm skew}\le D^{-\epsilon_B}`$ for some $`\epsilon_B>0`$. To see the saving, take a dyadic scale $`S`$ for the primary geometric mean of the real coordinates of the first coefficient $`a`$, with $`D\le S\le D^2`$. Use the normalized trace and anti-trace coordinates $`t_b,s_b`$ of (NP5) at scale $`\delta=S^{-1}`$ for the second coefficient. In a fixed bounded chart,
```math
        t_b=f(s_b)+O_B(\delta),\qquad f(x)=\sqrt{1+x^2}.
```
Let $`X`$ and $`Y`$ be the sets of $`s_b,t_b`$ for fixed $`a`$. For each of $`X,X+X,Y+Y`$, the number of occupied $`\delta`$-cells in an interval of length $`\ell\ge\delta`$ in the chart is at most $`C_B^d(\ell S)^{3/4}`$. Indeed the trace or scaled anti-trace and its sums are algebraic integers with bounded compact embeddings, in a primary interval of length $`O_B(\ell S)`$. For $`1\le v\ll_B S\le D^2`$, (NP4) gives $`1+\sqrt v+v/\sqrt D\ll_B v^{3/4}`$. There are at most $`C_B^d`$ possible coefficients in one occupied $`s_b`$-cell, since $`t_b`$ then lies in a bounded number of cells and the two trace coordinates recover $`b`$. [Trace coordinates NP3–NP6](nonlinear-projections-and-the-discriminant-scale-for-skew-returns.md#integral-traces-in-a-thin-norm-interval).

Apply the discretized Elekes–Rónyai theorem with $`\alpha=\kappa=3/4`$ to $`P(x,y)=f(x)+f(y-x)`$. This is the same fixed analytic function verified to be nonspecial in (NP7), after fixed affine rescaling of the chart. If $`M_0`$ separated $`s_b`$-cells are occupied, the pairs $`(x,x+x')`$ yield a union of grid squares of area $`\gg M_0^2\delta^2`$, in the product of cell neighborhoods of $`X`$ and $`X+X`$. The interval bound above gives their required nonconcentration: the length in any interval $`I`$ is at most $`C_B'^d |I|^{3/4}\delta^{1/4}`$ for $`|I|\ge\delta`$, and at most $`|I|`$ for smaller intervals. Here $`C_B'^d=S^{o_B(1)}`$ uniformly. The image lies in an $`O_B(\delta)`$-neighborhood of $`Y+Y`$, of length at most $`C_B'^d\delta^{1/4}`$. If $`M_0\ge S^{3/4-c}`$ for sufficiently small fixed $`c>0`$, the area meets the theorem's hypothesis while the image violates its lower bound $`\delta^{1/4-\varepsilon}`$. Including multiplicity per cell gives at most $`C_B^d S^{3/4-c}`$ second coefficients for each $`a`$. [Raz and Zahl, Theorem 1.18](https://arxiv.org/pdf/2108.07311#page=7). [Nonspecial function and grid construction NP7–NP8](nonlinear-projections-and-the-discriminant-scale-for-skew-returns.md#nonlinear-projection-of-pairs-of-coefficients).

Combine this with the $`C_B^d S^2/D`$ first coefficients, the mean $`C_B^d S/D^{5/2}`$ per map and the factor $`O(S^{-2})`$ of (OT1). The weighted dyadic contribution is at most $`C_B^d D^{-7/2} S^{7/4-c}`$. Its geometric sum through $`D^2`$ is $`O(C_B'^d D^{-2c})`$. Below $`D`$ use (NL3) as in (OT5). This proves the asserted power saving.

For parallel tangents at $`D^{3/2}\le S\le D^2`$, (WC1) controls the mean number of incoming lifts even when all binary labels are allowed. The line intensity (CR6) at the principal target satisfies
```math
          D^2 c_{O_E}\le(2\pi^2/3)^d\exp(o_B(d)).
```
Indeed there are at most $`2\cdot2^{\omega(\mathfrak q)}`$ line orbits over a primitive coefficient ideal $`\mathfrak q`$. The remaining ideal sum is bounded by an absolute constant times $`\zeta_F(2)^{C}`$: after enlarging to all ideals, each prime contributes $`1+O((N\mathfrak p)^{-2})`$ with an absolute constant. Since $`\log\zeta_F(2)=o_B(d)`$, (WC1) bounds the mean count by $`(2\pi^2/3)^d\exp(o_B(d))S^3/D^2`$. Summing with (OT1) through $`H=D^2`$ bounds the charge by $`(2\pi^2/3)^d\exp(o_B(d))`$. Below $`D^{3/2}`$, (OT4) and its small-height counterpart give a power saving. [Exact line intensity CR6](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions). [Uniform mean WC1](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md).

## The absolute charge of the common-unit shell

For every $`H\ge D^{1+\eta}`$ and fixed $`0<\eta<1`$, there is also a uniform lower bound
```math
 Q_R\ \ge\ \left(\frac{2\pi^2}{3}\right)^d
                   \exp(-o_B(d))\,\frac{H}{D^2}.                      \tag{OT6}
```
Consider only the incoming principal lifts sharing the target tangent $`1_E`$ and with $`H/4\le u\le H/2`$. These lifts have their foot on the chosen target at the specified unit marking. Two different such lifts cannot be equivalent under a nonzero pure target translation, since its power moves that foot. A fixed-radius ball at the midpoint of the perpendicular lies in both tubes: $`R-\Delta/2`$ is bounded away from zero in this shell. Both norm factors are at least $`1/\cosh R`$ there. Thus $`J_R/A_R\ge c/H^2`$ on the whole shell.

To count them retain the single residue $`k=0\bmod\mathfrak r`$ and the term $`N\mathfrak n/M`$ in the positive Brandt mean. Here $`\mathfrak r`$ is the parity ideal of $`(\lambda-\lambda^{-1})^2`$, $`u=w_0`$ for $`w=1+2k`$, and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. In the variable $`w`$, the lattice density is $`(2^d\sqrt D\,N\mathfrak r)^{-1}`$. The norm weight is
```math
 N\mathfrak n=\frac{(w_0^2-1)\prod_{\sigma\ne0}(1-w_\sigma^2)}
                         {4^dN\mathfrak r},\qquad |w_\sigma|\le1 .
```
Use a fixed nonnegative smooth primary minorant of $`(x^2-H^{-2})\mathbf1_{[1/4,1/2]}(x)`$, of integral bounded below by an absolute positive constant for large $`H`$, with $`x=w_0/H`$. The integrals of the compact weights $`(1-w_\sigma^2)_+`$ equal $`4/3`$. The nonzero frequencies have product at least $`H/(2^d D N\mathfrak r)`$, and their total Fourier contribution relative to the zero mode is at most $`C^d(H/(2^d D N\mathfrak r))^{-3/2}`$ by the dual-box calculation of (WC1). This tends to zero uniformly here, since $`N\mathfrak r=\exp(o_B(d))`$ and the root discriminant grows. The mean shell count is therefore at least
```math
  c\,\frac{H^3(4\pi^2)^d(4/3)^{d-1}}
      {D^2\,8^d\,\zeta_F(2)(N\mathfrak r)^2}.
```
The finite factors in the denominator are $`\exp(o_B(d))`$, proving (OT6) after multiplication by $`c/H^2`$. This uses a finite-height mean of actual marked perpendiculars. [Exact common-unit parametrization and Brandt mean](saturated-unit-orthogonal-perpendiculars.md). [Uniform dual-box error](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md#the-main-term-and-the-variation-among-quaternion-records).

The single-residue Fourier error decreases as $`H`$ grows, so this lower bound also holds at heights above every fixed power of $`D`$. For $`H\ge D^{1+\eta}`$, $`E_R\le L A_R/Q_R`$, $`A_R\ll H`$, and $`L^{1/d}\to1`$. Smaller heights have $`E_R\mu_1\le D^{-1+\eta}\exp(O_B(d))`$ by $`E_R\le A_R`$. The upper estimates on both ranks at $`H=D^2`$ attain the resulting degree-root bound. In particular
```math
 \lim_{d\to\infty}\left(\sup_{R\ge1} E_R\mu_1\right)^{1/d}
       =\frac{3}{128\pi^3},\qquad
 \lim_{d\to\infty}\bigl(Q_{\frac12\mathop{\mathrm{arcosh}}D^2}\bigr)^{1/d}
       =\frac{2\pi^2}{3}.                                               \tag{OT7}
```
The known sufficient ordinary comparison coefficient on the dyadic subfamily with $`S_{\rm odd}=o(d)`$ is $`3/(64\pi^3)`$, twice the limit in (OT7). Within this principal mean and absolute-overlap estimate, changing the common radius cannot close that difference. The signed fiber pairings in $`\|F\|^2`$ and the sharp geometric cost remain open here. [Source cost and hypotheses](split-quaternion-comparison-with-the-binary-compact-gram.md#2-averaging-the-entire-upper-unipotent).

## The sign on an outer common-unit shell

One part of the overlap also survives taking the pointwise inner product of the real one-forms. Orient the two axes by the same unit spacelike vector $`v=1_E`$, and take $`3H/4\le u\le7H/8`$. Let $`n_A,n_{B'}`$ be the future unit vectors at their feet, and put $`a=-\langle x,n_A\rangle`$, $`b=-\langle x,n_{B'}\rangle`$, $`t=\langle x,v\rangle`$ in the hyperboloid model. The axial coordinate on $`A`$ is $`\mathop{\mathrm{artanh}}(t/a)`$. Differentiating the two axial coordinates gives
```math
 \langle ds_A,ds_{B'}\rangle
       =\frac{ab-u t^2}{(a^2-t^2)(b^2-t^2)}.                          \tag{OT8}
```
The vector $`(x-tv)/\sqrt{1+t^2}`$ lies in the copy of $`\mathbb H^4`$ perpendicular to $`v`$. Its distance cosines to the two feet have product at least $`(u+1)/2`$: the distances sum to at least $`\Delta`$, and the product at that sum is smallest when they are equal. In particular the larger squared cosine is at least $`(u+1)/2`$. Inside both tubes, $`a^2-t^2,b^2-t^2\le(H+1)/2`$, so $`(1+t^2)(u-1)\le H-1`$ and
```math
                 ab-u t^2\ge u-(H-1)/2 .
```
Thus (OT8) is positive everywhere in the intersection and at least $`c/H`$ there. The fixed-radius midpoint ball and the same single congruence class used in (OT6), this time with a smooth minorant inside $`[3/4,7/8]`$, give the (OT6) lower scale even for the integral of the signed scalar kernel on this subfamily. An estimate on the full signed period must account for the transported coefficient vectors and the sum over different returns.

There is an exact integral for the continuous family with this common tangent. Write $`x=\sinh\tau\,v+\cosh\tau\,y`$ with $`y\in\mathbb H^4`$, and let $`B_n`$ be the axis through $`n\in\mathbb H^4`$ tangent to $`v`$. With $`l=d(y,n)`$, one has $`\sinh r_{B_n}=\cosh\tau\sinh l`$ and $`\partial_\tau s_{B_n}=\cosh l/(1+\cosh^2\tau\sinh^2 l)`$. At each $`x`$, integrating $`F_{B_n}`$ against physical volume $`dn`$ kills the components tangent to $`\mathbb H^4`$ by rotational symmetry about $`y`$. Substitution of $`z=\cosh\tau\sinh l`$ in the radial integral on $`\mathbb H^4`$ gives $`A_R\cosh^{-4}\tau\,d\tau`$. For fixed $`o`$, integration of the $`\tau`$-component of $`F_{B_o}`$ in $`y`$ gives the same scalar. The five-dimensional volume form is $`\cosh^4\tau\,d\tau\,dy`$, so
```math
 \int_{\mathbb H^4}\int_{\mathbb H^5}
       \langle F_{B_o},F_{B_n}\rangle\,dx\,dn
       =A_R^2\int_{\mathbb R}\cosh^{-4}\tau\,d\tau
       =\frac43 A_R^2 .                                                 \tag{OT9}
```
For fixed $`R`$ the integral is absolutely convergent. At large $`|\tau|`$, $`y`$ must lie within $`O_R(1/\cosh\tau)`$ of $`o`$, and $`n`$ within the same distance of $`y`$. The two four-ball volumes dominate the growth of the five-dimensional volume density. Equation (OT9) computes the real scalar contribution of a uniformly distributed common tangent family. Passing to the discrete packet with its finite coefficient system requires its own period calculation.

## The signed common-unit contribution on the discrete quotient

Fix one marked-unit component $`O_C=\Gamma_C\backslash\mathbb H^4`$. Its centers have stabilizer sizes $`w_i`$; put $`m_C=\sum_{i\in C}1/w_i`$. The exact physical volume is $`m_C/c_F`$, where $`c_F`$ is the common-unit intensity (UT1). The center orbits are distinct and enumerate the physical marked axes. In a unitary local system attach a vector $`v_i`$ fixed by the stabilizer of center $`i`$, using parallel transport to sum its translates. Let $`\bar v_C`$ be the $`1/w_i`$-weighted average, normalized by $`m_C`$, of their orthogonal projections onto the $`\Gamma_C`$-invariant fiber. These projections are independent of the transports. [Marked centers, isotropy and exact volume UST2](spectral-tail-of-the-unit-marked-perpendicular-count.md#the-ordinary-count-and-the-volume-of-each-component).

Define $`S_R^{\rm unit}`$ by unfolding the squared norm of this sum of $`F_{B_n}v_n`$, retaining only the ordered distinct axes, adding over all components, and dividing by $`m A_R`$. This is the signed off-diagonal sum for this marked tangent and these vectors. To unfold, first truncate $`|\tau|\le T=R+2`$. Every off-diagonal term is already supported there. In fact centers at separation $`\Delta`$ can meet in the slice only if $`\cosh\tau\le\sinh R/\sinh(\Delta/2)`$ by the triangle inequality on $`\mathbb H^4`$; the marked centers have $`\cosh\Delta\ge2`$. At fixed $`\tau`$, project the $`\tau`$-coefficient onto the invariant fiber and average it over $`O_C`$. Unfolding the integral gives $`m_C A_R\cosh^{-4}\tau\,\bar v_C`$ by the radial calculation of (OT9). Cauchy–Schwarz and the component volume bound the squared norm below by its squared integral divided by $`m_C/c_F`$. Meanwhile the integral of $`|F_{B_o}|^2`$ over all $`y`$ at fixed $`\tau`$ is at most $`A_R\cosh^{-4}\tau`$, since its integrand is $`\mathbf1_{r\le R}/(1+\cosh^2\tau\sinh^2 l)`$ and insertion of $`\cosh l\ge1`$ gives the previous radial integral. Multiplying by the volume density, integrating in $`\tau`$, and subtracting the truncated diagonal prove
```math
 S_R^{\rm unit}\ge
 c_F A_R\left(\int_{-T}^{T}\cosh^{-4}\tau\,d\tau\right)
       \sum_C\frac{m_C}{m}\|\bar v_C\|^2
       -2T\sum_i\pi_i\|v_i\|^2.                                       \tag{OT10}
```
In particular the coherent real scalar choice $`v_i=1`$ satisfies $`(S_R^{\rm unit})^{1/d}\to2\pi^2/3`$ at $`H=D^2`$. The positive term has that degree-root limit by (UT1) and $`A_R\asymp D^2`$; the diagonal subtraction is $`O(\log D)=O_B(d\log(2d))`$ by the trace-discriminant estimate. The absolute upper bound follows from (OT7) since these are among its incoming lifts. For the actual finite period frame, (OT10) isolates the component averages of its transported vectors. Their size and cancellation with the other marked directions remain to be determined. [Discriminant growth and mass estimates](second-moment-of-realized-rank-one-returns.md).
