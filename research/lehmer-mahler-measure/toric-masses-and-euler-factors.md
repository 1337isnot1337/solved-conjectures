# The common toric masses and the finite Euler prefactors

This note evaluates the quotient masses in the toric packet formula
and bounds its elementary finite Euler prefactors together with the
actual test-vector cost. The application is the exact Salem marked
ternary quotient. The mass identities themselves hold for a quadratic
extension of number fields and its quaternionic embedding. No bound
for the central-value sum, physical marked volume or theta-source
restriction is asserted.

## 1. One common final measure

Use the [exact toric setup](toric-packet-central-value-gram.md#1-exact-group-packet-and-probability-conventions):
$`E/F`$ is the Salem quadratic extension, $`[F:\mathbb Q]=d`$,
$`B/F`$ is the actual quaternion algebra, $`H=PB^\times`$ and
$`T=E^\times/F^\times`$. Put $`\eta=\eta_{E/F}`$.
Here $`L_{\rm cmp}`$ denotes the product of the finite and
archimedean local factors; it includes no discriminant power
such as $`D^{s/2}`$. Write $`L_{\rm fin}`$ for the finite product.

[File--Martin--Pitale, arXiv:1310.1765v2](https://arxiv.org/pdf/1310.1765v2),
Theorem 1.1, printed page 3, uses the product of local Tamagawa
measures for the denominator norm. Its Section 7 introduction,
printed page 43, temporarily multiplies that product by
$`L^S(2,1_F)`$ and announces a later renormalization. Section 7.3,
printed page 46, resets the measure to the product alone.
Section 8, printed page 47, repeats the final convention.
Thus, with the corresponding central quotient understood,
```math
 dg_{\rm FMP}=\prod_vdg_v,\qquad
 dg_{\rm temporary}=L^S(2,1_F)\,dg_{\rm FMP}.
 \tag{MF1}
```

The measure in TW6 and its mass $`\tau_G`$ are consequently
independent of $`\pi`$ and $`S(\pi)`$. The factor
$`L^{S(\pi)}(2,1_F)`$ in that formula belongs to its right-hand
side, not to the final Hilbert norm. The measures on
$`\mathbb A_E^\times`$ and $`\mathbb A_F^\times`$, hence their
quotient measure on $`T`$, do not undergo this reset.

Under the temporary convention, the group mass and denominator norm
both have the additional factor $`L^S(2,1_F)`$, and the period-to-norm
formula must be divided by it. We use the common final convention
throughout.

## 2. Matching the local measures and evaluating both masses

The local reference named by FMP is
[Jacquet--Chen, *Positivity of quadratic base change L-functions*](https://www.numdam.org/article/BSMF_2001__129_1_33_0.pdf),
BSMF 129 (2001), Section 2, printed pages 42--43.
For the standard trace additive character, let $`dx`$ be self-dual.
On a local field $`k`$ use
$`d^\times x=\zeta_k(1)\,dx/|x|`$.

Write a quaternion algebra as $`B=E+Ej`$, $`j^2=\epsilon`$.
Its norm is $`N(a)-\epsilon N(b)`$. The self-dual additive
measure for the polarized norm is $`|\epsilon|\,da\,db`$,
where $`da`$ and $`db`$ are the trace-self-dual measures on $`E`$.
Jacquet--Chen's quaternion multiplicative measure is exactly
```math
 \zeta_k(1)|\mathop{\rm Nrd}(x)|^{-2}\,dx.
```
The central $`k^\times`$ has the multiplicative measure already
specified, and $`PB^\times`$ gets the quotient. For
$`E^\times/k^\times`$ use the quadratic multiplicative quotient.
These are the conventions of the following mass reference,
including at dyadic and real places. The coordinate factor
$`|\epsilon|`$ is already part of the self-dual additive measure.

[Yuan--Zhang--Zhang, *The Gross--Zagier Formula on Shimura Curves*, November 6, 2011 preprint](https://www.researchgate.net/profile/Xinyi-Yuan-11/publication/267551160_Gross-Zagier_Formula_On_Shimura_Curves/links/548e842c0cf225bf66a5ff13/Gross-Zagier-Formula-On-Shimura-Curves.pdf?origin=publication_detail),
Sections 1.6.1--1.6.3, printed pages 30--33, specifies these local
measures, their Hilbert 90 compatibility, and their global masses.
Section 1.6.5, printed page 35, specifies the complete local-factor
convention for its $`L`$-functions. The CM hypothesis is expressly
absent from Chapters 1--2, so the mixed Salem signature is allowed.
It follows that
```math
 \begin{aligned}
 \tau_G&=\mathop{\rm vol}\bigl(H(F)\backslash H(\mathbb A_F)\bigr)=2,
 \\ \tau_T&=\mathop{\rm vol}\bigl(T(F)\backslash T(\mathbb A_F)\bigr)
              =2L_{\rm cmp}(1,\eta).
 \end{aligned}
 \tag{MF2}
```
Therefore the common conversion factor in TW7 and TW12 is
```math
                  \frac{\tau_G}{\tau_T^2}
                    =\frac1{2L_{\rm cmp}(1,\eta)^2}.
 \tag{MF3}
```
These are full adelic masses. Passing to the actual $`K_H`$ and
real compact factors still entails their actual Haar volumes and
the usual quotient stabilizers. MF2 does not compute physical
marked area.

There is an independent check of the torus factor two.
[Martin--Whitehouse](https://kimballmartin.github.io/papers/mw-imrn.pdf),
IMRN 2009, Appendix, printed page 184, gives the norm-one
idele-class volume
$`h_K=\mathop{\rm Res}_{s=1}\zeta_{K,{\rm cmp}}(s)`$,
using $`d\log|\cdot|`$ on the real quotient. The inclusion of the
$`F`$ idele class group in the $`E`$ idele class group doubles
that norm logarithm. Integrating a compactly supported test
function in the two orders gives
```math
 h_E\int\chi(s)\,ds
 =\tau_T h_F\int\chi(2t)\,dt
 =\frac{\tau_T h_F}{2}\int\chi(s)\,ds.
```
Hence $`\tau_T=2h_E/h_F=2L_{\rm cmp}(1,\eta)`$, with no class
or regulator factor omitted.

## 3. The exact Salem prefactor

At the split real place $`\eta`$ is trivial and
$`\Gamma_{\mathbb R}(1)=1`$. At each of the other $`d-1`$
real places it is the sign character and
$`\Gamma_{\mathbb R}(2)=\pi^{-1}`$. Thus
```math
 L_{\rm cmp}(1,\eta)=\pi^{-(d-1)}L_{\rm fin}(1,\eta),
 \qquad
 \frac{\tau_G}{\tau_T^2}
   =\frac{\pi^{2d-2}}{2L_{\rm fin}(1,\eta)^2}.
 \tag{MF4}
```

FMP's $`L^{S(\pi)}(2,1_F)`$ contains the real factor
$`\pi^{-d}`$, since $`S(\pi)`$ has only finite places.
For the [actual scalar observable](toric-packet-central-value-gram.md#3-the-imported-central-value-formula),
primary parity is even and the compact-real transfer has weight two.
Consequently $`\prod_{v\mid\infty}C_v=\pi^{-(d-1)}`$.
The real vector comparison is one, as in
[NS7](finite-toric-vector-bound.md#11-combining-all-finite-places).

Put
```math
 \begin{aligned}
 b_v&=
 \begin{cases}
 1+q_v^{-1},&E_v=F_v\oplus F_v,
 \\ 1-q_v^{-1},&E_v/F_v\text{ unramified quadratic},
 \\ 2(1-q_v^{-2}),&E_v/F_v\text{ ramified quadratic},
 \end{cases}
 \\ \mathfrak F_{\pi,\chi}
   &:=\zeta_{F,{\rm fin}}(2)
           \left(\prod_{v\in S(\pi)}b_v\right)
                       \mathbf t_{\pi,\chi}^{\,f}.
 \end{aligned}
 \tag{MF5}
```
Substitution into TW6--TW8 gives
```math
 C_{\pi,\chi}
  =\frac{\sqrt{D_F/D_E}}{4\pi L_{\rm fin}(1,\eta)^2}\,
       \mathfrak F_{\pi,\chi}\,
       \frac{L_{\rm cmp}^{S_0}(1/2,\pi_E\otimes\Omega_\chi)}
            {L_{\rm cmp}^{S_0}(1,\pi,{\rm Ad})}.
 \tag{MF6}
```
Here $`S_0`$ is exactly the omitted finite set in FMP and TW:
$`S_2(\pi)\cup\{v\in S_1(\pi):E_v/F_v\text{ ramified}\}`$.
Vanishing toric functionals contribute zero, as in TW8.
There is no additional representation-dependent Hilbert mass.

The central/adjoint quotient in MF6 still includes its archimedean
factors. MF6 does not bound those factors, the adjoint denominator
or the remaining finite $`L`$ factors. In particular, the
$`1/(4\pi)`$ coefficient is not a bound for the full
archimedean growth.

## 4. An explicit subexponential bound for the finite zeta factor

Fix $`M(P)\le M_0`$ and $`d\ge2`$, and put
```math
                X_d=d\log(4d)+(2d-2)\log M_0.
```
The saved [LF6 estimate](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification)
gives, for the number $`N_q`$ of prime ideals of norm $`q=p^f`$,
```math
          N_q\le q+\sqrt{\frac{qX_d}{\log2}},
          \qquad N_q\le d.
```
Set $`N_q=0`$ for other positive integers. Use
$`-\log(1-q^{-2})\le(4/3)q^{-2}`$ and split the Euler
logarithm at the integer $`d`$. The elementary bounds
```math
 \sum_{q=2}^d\frac1q\le\log d,\qquad
 \sum_{q=2}^\infty q^{-3/2}\le2,\qquad
 \sum_{q>d}q^{-2}\le\frac1d
```
give
```math
 \begin{aligned}
 \log\zeta_{F,{\rm fin}}(2)
 &\le\frac43\left(\log d+2\sqrt{\frac{X_d}{\log2}}+1\right)
 \\ &\le C_{M_0}\left(1+\sqrt{d\log(d+1)}\right).
 \end{aligned}
 \tag{MF7}
```
The sums over all integers enlarge the prime-power sums.
There is no bounded-root-discriminant hypothesis.

## 5. Absorbing the elementary bad-place factors

Let $`\mathfrak n_{\rm tot}`$ be the actual
[NS5 depth ideal](finite-toric-vector-bound.md#11-combining-all-finite-places).
Its split exponent is $`N_v=v(2a\mathfrak d_F)`$, with
$`a=2-(\alpha+\alpha^{-1})`$; its exponent at each relatively
ramified field place is one. The supports are disjoint.
NS6 gives
```math
          \mathop{\rm N}\mathfrak n_{\rm tot}
                \le32^dD_FM(P)^3.
 \tag{MF8}
```

At a split place in $`S(\pi)`$, the conductor exponent is
positive. The [actual fixer inclusion and oldspace calculation](finite-toric-vector-bound.md#5-an-arbitrary-fixer-containing-maximal-torus-units)
force $`c(\pi_v)\le2N_v`$, so $`N_v\ge1`$.
Its factor $`b_v\le2`$ is therefore supported on
$`\mathfrak n_{\rm tot}`$. At an unramified field place
$`b_v\le1`$ and can be discarded for an upper bound.
At a ramified field place $`b_v\le2`$, and its prime
belongs to the same ideal.

The proof of NS7 bounds a positive-depth split comparison by
$`C_*(2N_v+1)`$ and a ramified-field comparison by
$`C_{\rm ns}\le C_*`$. Multiplication by these $`b_v`$
replaces $`C_*`$ by at most $`2C_*`$.
The [ST15 small/large-prime argument](finite-toric-vector-bound.md#8-the-product-cost-is-an-arbitrarily-small-discriminant-power)
applies with that enlarged absolute constant, so there is
no second discriminant-power loss. Combining MF7 and MF8,
for every $`\varepsilon>0`$,
```math
 \boxed{\displaystyle
 \mathfrak F_{\pi,\chi}
 \le D_F^\varepsilon32^{\varepsilon d}M_0^{3\varepsilon}
     \exp\!\left[
        C_{M_0,\varepsilon}
             \left(1+\sqrt{d\log(d+1)}\right)\right].}
 \tag{MF9}
```
This is uniform in the contributing cuspidal representations
and packet characters. The coupled-fixer inclusion and local
multiplicity-one cancellation remain those of NS7.
Vanishing periods use its zero-contribution convention.

## 6. What remains in the period estimate

MF9 absorbs the elementary finite zeta and ramification factors
together with the finite test-vector cost into one arbitrarily
small discriminant power. MF2--MF6 evaluate the common quotient
factor. They do not estimate the completed central-value/adjoint
quotient, the inverse relative $`L`$-value, the allowed spectral
range or the special theta-source coefficient norm.

The [coherent packet bound](coherent-packet-gram-scale.md#2-every-nonzero-gram-eigenvalue)
still retains the physical ratio $`V_{\rm all}/(h_TL_*)`$,
whose finite compact-volume conversion is separate.
MF6 and MF9 can be inserted term by term into the weighted
trace in TW12, retaining the completed central quotient and
the common factor $`L_{\rm fin}(1,\eta)^{-2}`$.
Packet-character orthogonality does not diagonalize distinct
automorphic representations. No Mahler gap or source-specific
period bound follows from these normalizations alone.

## Written-proof review

The author and both independent reviewers read the complete
MF1--MF9 scratch and passed the mathematics. Their actual source
checks included FMP's temporary and final measure conventions,
Jacquet--Chen's local quaternion measure, the cited YZZ local
and global conventions and its non-CM scope, and the MW residue
normalization. The TW, ST/NS and LF dependencies were reopened.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on the saved files.
No numerical tests or Lean verification are claimed.
