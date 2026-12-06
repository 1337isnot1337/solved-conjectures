# Global mass of the physical genus mean by unfolding its Eisenstein factor

Let $`F`$ run through the even-degree Salem trace fields at fixed measure ceiling $`B`$, with degree $`d\to\infty`$, discriminant $`D`$ and root discriminant $`D^{1/d}\to\infty`$. Take the totally definite quaternion algebra split at every finite place, the original binary probability space $`X=\ell^2(C_E,1/h)`$ and the scalar genus-mean synthesis $`T\xi=(\mathcal B\xi)\Theta_{\rm gen}`$. Put $`A=hL T^*T`$, where $`L`$ is the primitive relative-unit period. Let $`\Lambda_0`$ and $`\mathcal S`$ be the first-frequency mass and the group of positive norm squareclasses in FSH1–FSH3. There exists $`C_B>1`$ such that, eventually,
```math
 \Lambda_0\le\|A\|\le C_B^d\Lambda_0,\qquad
 |\mathcal S|\Lambda_0\le\mathop{\mathrm{tr}}A\le C_B^d|\mathcal S|\Lambda_0.
                                                                    \tag{EGM1}
```
In particular the global trace is too small to meet the $`D^{1/2-o(1)}|\mathcal S|\Lambda_0`$ lower bound required in LGM7. The proof uses the actual scalar Eisenstein vector and retains the phases in the unweighted binary input space.

## Completing the specified genus factor

Write $`H`$ for the determinant-ratio Iwasawa height on $`\mathrm{PGL}_2`$. Let $`E_2(s,g)`$ be the standard Eisenstein series with finite spherical section $`H_f(g)^s`$ and signed real weight two at all real places, whose local section at $`n(x)a(y)k_\theta`$ is $`y^s e^{2i\varepsilon_j\theta}`$. Here $`y>0`$ and the signs $`\varepsilon_j`$ are those of the actual holomorphic frames. Let $`b_v=\mathop{\mathrm{diag}}(d_v^{-1},1)`$ for a local generator $`d_v`$ of the absolute different. Let $`u`$ have finite part $`m(1/2)=\mathop{\mathrm{diag}}(1/2,2)`$ and trivial real part, and also take $`b_\infty=1`$. On the specified determinant-one quotient consider
```math
             E_{\rm a}(s,g)=4^{-d}D^{-s}E_2(s,g b u),\qquad
             E_{\rm a}(1,g)=\Theta_{\rm gen}(g).                     \tag{EGM2}
```
Indeed DG1–DG3 transport the actual local section to the relative additive character, contributing $`D^{-1}`$ at one. For the full relative quaternion lattice its finite section is spherical, with value one on the maximal compact. The diagonal action on its indicator gives $`|1/2|_f^2 1_{2\widehat O_B}=4^d1_{2\widehat O_B}`$. This proves the remaining translate and scalar in EGM2 by the probability Siegel–Weil identity. The equality uses the actual finite point, without averaging determinant classes. [Different transport DG1–DG3](genus-different-and-compact-fiber.md#2-global-eisenstein-summation-and-continuation). [Finite-split spherical section EF1](full-level-genus-fourier-coefficients.md#1-the-full-lattice-and-its-spherical-section). [Actual probability theta section GS6](compatible-theta-rankin-realization.md#3-the-actual-quaternion-genus-eisenstein-section).

Use $`\Lambda_F(2s)=D^s\pi^{-ds}\Gamma(s)^d\zeta_F(2s)`$. The function $`s^d\Lambda_F(2s)E_2(s,g)`$ is entire and unchanged under $`s\mapsto1-s`$. To see this, start with the completed spherical Eisenstein series of HC2. Its only poles are at zero and one, with constant residues, and its values agree at $`s`$ and $`1-s`$. Apply one real weight-changing right differential operator at every real place, choosing the raising or lowering sign to obtain type $`2\varepsilon_j`$. In the upper half-plane weight-zero frame these act as $`y(\partial_y\mathbin{\pm} i\partial_x)`$, sending $`y^s`$ to $`s y^s`$. Equivariance extends this identity from the inducing sections at the identity compact to the entire series. The derivatives kill the constant residues. They commute with the finite right translate in EGM2. The spherical completion and its reflection hold at that translate: they are identities of the spherical adelic Eisenstein series before restriction. Alternatively $`b u`$ has the same determinant as $`b`$ and differs from $`b`$ by a finite determinant-one translate, so the identity on the full adapted component suffices. [Adapted completion HC2](second-moment-for-coverage-by-the-adapted-cusps.md#unfolding-the-second-moment). [Transfer to the adapted component and fixed-field bounds GS3–GS4](global-critical-mean-square-of-the-period-energy.md#subtracting-the-maximal-line). [Estala Arias, Proposition 10 and the functional equation on p. 11](https://arxiv.org/pdf/1112.1146#page=11).

## The pairing and its right-hand line

Use either a single unit input $`\xi_1`$ or an orthonormal basis $`(\xi_j)`$ of $`X`$. Put $`b_j=\mathcal B\xi_j`$, $`f_j=T\xi_j`$ and
```math
 M=hL\sum_j\|f_j\|_2^2,\qquad
 I(s)=hL\sum_j\int b_j(g)E_{\rm a}(s,g)\overline{f_j(g)}\,d\mu(g),
 \qquad I(1)=M.                                                       \tag{EGM3}
```
The invariant weight-one and weight-three forms have matching difference of real types. Both are cuspidal. Initially $`\mathop{\mathrm{Re}}s>1`$; absolute unfolding is justified by cusp decay against the positive spherical majorant at this real part. The rational parabolic sum on the determinant-one group still runs once over the rational lines, since any such line has a determinant-one rational frame.

For a maximal adapted cusp take the same finite charts $`m(t)k`$ as in LGM3, with $`A_t=N\mathfrak t`$ and $`k=b k_0 b^{-1}`$. The positive height of $`m(t)k b u=m(t)b k_0u`$ at finite places is $`D A_t^{-2}H_k`$, where $`H_k=H_f(k_0u)`$. Off the dyadic places $`H_k=1`$ locally, and altogether $`4^{-d}\le H_k\le4^d`$. Indeed the bottom row of a local integral unimodular matrix is primitive and the two diagonal entries of $`u`$ have reciprocal absolute values. Write $`c_k=4^{-d} A_t^{-2}H_k`$ for the first-cell scalar at one. It is precisely the quaternion constant in this branch: the second-cell term at one vanishes because the real weight-two intertwining integral vanishes at each of the $`d\ge2`$ places and the global finite part has at most a simple pole. The same conclusion follows by evaluating the finite theta seed at zero. The continued inducing term is $`4^{-d} A_t^{-2s} H_k^s`$.

Unfold EGM3 over translations in every cusp and finite sheet. Horizontal integration matches a binary coefficient $`b_{j,\eta}`$ with $`\overline{f_{j,\eta}}`$ at the same actual signed frequency. Refine to a common translation period and a common finite stabilizer for the inducing section, binary seed and tested form if necessary. The refinement only inserts zero Fourier coefficients and splits each branch into cosets with the same total Haar measure. The branch average then descends to the base torus even when base translations or units permute those sheets. The product of the two invariant weight factors supplies $`Y^{1/2+3/2}=Y^2`$, where $`Y=\prod y_i`$. It cancels the factor $`Y^{-2}`$ of hyperbolic measure, leaving $`Y^s`$ from the real inducing section. Thus the vertical integral for a unit-square orbit contributes
```math
 |N\eta|^{-s-1}\left(\frac{\Gamma(s+1)}{(4\pi)^{s+1}}\right)^d .
```
At $`s=1`$ the real inducing factor $`Y`$ supplies the weight difference between the binary and weight-three forms; $`c_k`$ contains the remaining finite scalar. These are exactly the unrestricted gamma weights of HB3 for the cross product of $`c_k b_{j,\eta}`$ and $`\overline{f_{j,\eta}}`$. This identifies the termwise normalization, without claiming absolute convergence of its sum at one. For general $`s`$ each such cross weight is multiplied by
```math
 \left(\frac{\Gamma(s+1)}{(4\pi)^{s-1}\Gamma(2)}\right)^d
             H_k^{s-1}(Dx_\rho)^{1-s},
 \qquad x_\rho=A_t^2|N\eta|/D.                                       \tag{EGM4}
```
In particular the ideal norm of the cusp representative cancels. The quotient's horizontal and finite averaging factors are exactly those in HB3 and LGM4, as both sides unfold the same weighted rational-line sum with the same scalar probability measure. [Actual binary and weight-three Rankin unfolding GR7–GR8](global-rankin-probability-normalization.md#4-the-exact-real-integral). [All-branch Fourier weights HB3](horizontal-concentration-on-the-critical-height-bands.md#the-upper-band-selects-finitely-many-actual-fourier-rows). [Finite-branch pure weights LGM3–LGM4](critical-low-frequency-mass-of-the-genus-mean.md#pure-binary-rows-and-their-multiplicities-across-cusps).

Set $`\eta_d=1/\log d`$ and $`\sigma=1+\eta_d`$. Use the common ideal $`\mathfrak b=4\mathfrak d_{E/F}`$ of LGM3 and $`B_0=N\mathfrak b\le C_B^d`$. Index dyadic blocks by $`Y\le n<2Y`$ with $`Y=1,2,4,\ldots`$, where $`n=B_0^2 D x_\rho`$ is a positive integer on every contributing row. Denote the total pure squared HB3 weights of $`c_k b_{j,\eta}`$ in a block, summed with $`hL`$, by $`P_Y`$. Put $`S_0=\Lambda_0`$ in the one-vector case and $`S_0=|\mathcal S|\Lambda_0`$ in the trace case. The LGM3–LGM4 proof bounds
```math
 P_Y\le C_B^d S_0\sum_{Y\le N\mathfrak n<2Y}
                    \frac{\tau_F(\mathfrak n)^2}{(N\mathfrak n)^2}
       \le C_B^d S_0\,Y^{-1+\eta_d}.                                 \tag{EGM5}
```
For the last inequality the squared divisor Euler series at $`1+\eta_d`$ is at most $`\zeta_F(1+\eta_d)^4\le C_B^d`$ by SM4. LGM3 uses its uniform column multiplicity at each fixed ideal for the one-vector bound, and its row count for the trace bound. Both estimates for the pure rows hold at every frequency. By HB3 the corresponding total squared weights of the tested $`f_j`$ in this block are at most $`C^d(1+2Y/D)M`$.

The gamma quotient in EGM4 at $`\mathop{\mathrm{Re}}s=\sigma`$ has modulus at most a fixed constant to the degree, by the gamma integral. The remaining two factors have modulus at most $`C_B^dY^{-\eta_d}`$. Cauchy–Schwarz with the actual positive branch measures gives, uniformly in $`t\in\mathbb R`$,
```math
 |I(\sigma+it)|\le
 C_B^d\sqrt{S_0M}\sum_{Y=2^j,\ j\ge0}
           Y^{-(1+\eta_d)/2}(1+2Y/D)^{1/2}
 \le C_B^d\sqrt{S_0 M}.                                               \tag{EGM6}
```
Indeed the first part of the sum is bounded geometrically, and the remaining part is bounded by $`C/(D^{1/2}\eta_d)`$. The absolute estimates apply after summing over the original binary inputs. [Moving-parameter Euler bound SM4](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

## Returning to the actual probability norm

The entire pairing
```math
                 F(s)=D^s s^d\Lambda_F(2s)\, I(s)
```
satisfies $`F(s)=F(1-s)`$ by EGM2 and the raised spherical completion. For fixed field and fixed forms it has at most exponential growth in the vertical variable on the closed strip $`-\eta_d\le\mathop{\mathrm{Re}}s\le1+\eta_d`$. One can see this directly in the completed spherical Fourier expansion at its finitely many cusps. On a fixed strip $`|K_{\alpha+it}(v)|\le K_\alpha(v)`$ by the integral of $`e^{-v\cosh u}\cosh((\alpha+it)u)`$. Differentiating in the real coordinates a fixed number of times only adds polynomial frequency and height factors and Bessel functions with parameter shifted by fixed integers, by the derivative recurrence. In a fixed-field cusp Siegel set all simple heights $`y_i`$ are comparable after unit reduction, up to fixed-field constants, so the nonzero terms with their ideal divisor coefficients sum uniformly once the product height is large. The constant terms are completed zeta factors and powers of the height, of at most polynomial height growth on the strip away from their removable poles in the sum. The remaining compact part has uniformly convergent differentiated Fourier expansions on cusp-coordinate compact sets. These estimates can be integrated against the two rapidly decreasing cusp forms, also after any fixed finite right translation. The pole cancellation follows before pairing from the weight derivatives. No fixed-field growth constant enters the boundary estimate. [Completed Fourier expansion at every cusp, Estala Arias, Proposition 10](https://arxiv.org/pdf/1112.1146#page=11).

On the right boundary the completion costs at most $`C_B^d D^{2+2\eta_d}`$, since $`s\Gamma(s)=\Gamma(s+1)`$ and $`\zeta_F(2\sigma)\le\zeta(2)^d`$. The left boundary has the same bound by reflection. The three-lines theorem, or first multiplying by $`\exp(\epsilon s^2)`$ and letting $`\epsilon\downarrow0`$, gives from EGM6
```math
 |F(1)|\le C_B^dD^{2+2\eta_d}\sqrt{S_0M}.
```
Dividing by $`D\Lambda_F(2)=D^2\pi^{-d}\zeta_F(2)`$ shows that $`M\le C_B^d\sqrt{S_0M}`$: the trace-field discriminant estimate $`\log D=O_B(d\log d)`$ absorbs $`D^{2\eta_d}`$ into the exponential constant. This proves both upper bounds of EGM1. Its lower bounds are the actual embedded first-frequency Gram $`k\Lambda_0P_H`$ from FSH1. [Trace-field discriminant LF2](relative-lvalue-damping.md). [First-frequency scalar projection FSH1](two-torsion-in-the-first-cusp-frequency.md).

The effective rank $`\mathop{\mathrm{tr}}A/\|A\|`$ consequently lies between $`C_B^{-d}|\mathcal S|`$ and $`C_B^d|\mathcal S|`$. For the entire unweighted joint synthesis $`\mathcal T`$, the quaternion mean and its centered complement are orthogonal subspaces of the domain. Their output Grams add. The centered scaled squared norm is at most $`C_B^d D^{-5/2+1/4}`$ by EC5 and its absolute estimate; this is $`o(\Lambda_0)`$ since $`\Lambda_0\ge c_B^d/(LD^2)`$ and $`L\le\log B`$. Thus the full top joint covariance satisfies $`\Lambda_0\le hL\|\mathcal T\|^2\le C_B^d\Lambda_0`$. This last conclusion concerns the top eigenvalue. [Centered covariance and the absolute comparison EC3–EC5](covariance-outside-the-unit-return-sector.md#relative-error-for-removing-an-entire-class-of-coefficients).

## Consequence for the spherical projection

For the trace intensity of the physical genus-mean inputs, or the intensity of any unit input supported on the detected subgroup $`H\subset C_E[2]`$, EGM1 and FSH1 give $`q(1/D)\ge C_B^{-d}`$. In contrast the LM11 covering-height condition forces $`q(1/D)\le D^{-1/2+o_B(1)}`$. More quantitatively, if $`P`$ denotes the spherical projection, $`\bar e`$ the intensity mean and $`K`$ the line-count residue of HC1, then
```math
           C_B^{-d}D
            \le K\,\frac{\|P e\|_2^2}{\bar e^2}
            \le C_B^dD .                                                \tag{EGM7}
```
At $`v=1/D`$ the height $`u_v`$ of LM10 satisfies $`u_v=D\exp(O(d))>1`$, while $`K\le D^{-1/2+o_B(1)}`$. In LM10 the term $`2K/u_v`$ is therefore at most half the lower bound for $`q(1/D)`$ eventually. Squaring the remaining term gives the lower bound in EGM7. GS2 supplies the upper bound. The conclusion rules out this proposed spherical-moment bound for the specified intensities along the stated field sequences. The Salem and general Mahler gap questions remain open. [Cumulative covering-height test LM10–LM11](low-fourier-mass-in-the-full-spherical-spectrum.md#lower-bounds-down-to-the-covering-height-scale). [Global spectral upper bound GS2](global-critical-mean-square-of-the-period-energy.md).

## Inputs of appreciable mass outside the first-frequency subgroup

For **any** normalized binary input $`\xi`$ with $`M_\xi=hL\|T\xi\|^2>0`$, define
```math
 R_\xi=\sup_{1/Q\le v\le D^{-1/2}}\frac{q_\xi(v)}{\sqrt v},\qquad
           \frac{M_\xi}{\Lambda_0}\le C_B^d D^{-1/2}(1+R_\xi),        \tag{EGM8}
```
where $`Q`$ and $`q_\xi`$ have their actual physical meaning in LGM7. To prove the inequality, repeat the one-vector calculation on the right boundary. For $`2Y\le\sqrt D`$ all the tested rows in a block satisfy $`x_\rho\le2Y/D`$, and $`2Y/D\ge 1/Q`$. Thus their squared weight is at most $`R_\xi M_\xi(2Y/D)^{1/2}`$. With EGM5 and the continued seed damping, the low blocks in EGM6 now cost at most
```math
  C_B^d D^{-1/4}\sqrt{\Lambda_0M_\xi R_\xi}
              \sum_{Y=2^j,\ j\ge0} Y^{-1/4-\eta_d/2}.
```
For $`2Y>\sqrt D`$ keep the old estimate in EGM6. Its geometric sum is at most $`C(D^{-1/4}+D^{-1/2}/\eta_d)`$, since $`\sqrt{1+2Y/D}\le 1+\sqrt{2Y/D}`$. The same completed reflection and division at one prove EGM8. In particular a vector satisfying $`R_\xi\le D^{o_B(1)}`$ can have only $`M_\xi\le D^{-1/2+o_B(1)}\Lambda_0`$.

More generally, let a unit vector carry at least a fixed fraction $`\rho>0`$ of the squared top singular value. Then $`M_\xi\ge\rho\Lambda_0`$ by FSH1, so $`R_\xi\ge c_{B,\rho}^d\sqrt D`$. LM10, uniformly over this interval, gives $`R_\xi\le C^d(K D^{-1/4}+\sqrt K\,\|Pe_\xi\|_2/\bar e_\xi)`$, since $`u_vv=g_0^d e^{-\sigma\sqrt d}`$. Consequently EGM7 also holds for all these vectors, with the constants allowed to depend on $`\rho`$. This covers the top singular subspace regardless of its support on $`H`$.
