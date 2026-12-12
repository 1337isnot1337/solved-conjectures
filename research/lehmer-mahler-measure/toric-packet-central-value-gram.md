# Toric central values and the entire packet Gram operator

**Research status.** This records a source-backed interface for the
Salem marked ternary quotient and its probability torus packet. The imported
Waldspurger formula is classical. The deductions below retain the
entire coherent packet operator, all one-dimensional automorphic
characters, the actual finite fixing subgroup, and the measures.
No uniform cuspidal trace estimate or Mahler gap is asserted.

## 1. Exact group, packet, and probability conventions

Use the saved [packet-axis setup](torus-packet-curve-axes.md#1-the-finite-data-and-the-union-of-marked-curves)
and [full-quotient normalization](anisotropic-ternary-doubling.md#1-probability-quotients-and-the-determinant-factor):
$`H=SO(q_a)/F\simeq PB^\times`$, where
$`q_a=N_{E/F}+a u^2`$, $`E/F`$ is the Salem quadratic
extension, $`[F:\mathbb Q]=d`$, and $`B`$ is the actual
even Clifford algebra. It is split at the primary real place
and ramified at the other $`d-1`$ real places.
Keep the actual source-fixing $`K_H\subset H(\mathbb A_{F,f})`$.
In particular, AP proves
$`K_H\cap T(\mathbb A_f)=K_{T,f}`$.

The algebraic isomorphism
```math
 E^\times/F^\times\longrightarrow R^1_{E/F}\mathbb G_m,
 \qquad [z]\longmapsto z/\iota(z)
 \tag{TW1}
```
is surjective on $`F`$-points and on every completion by
Hilbert 90. Thus it identifies the full adelic torus quotient,
rather than introducing an additional finite isogeny index.

Let $`[H]=H(F)\backslash H(\mathbb A_F)`$ and $`[T]`$
carry probability. Put
```math
 \ell_\chi(G)=\int_{[T]}G(t)\overline{\chi(t)}\,dt
       =\frac1{h_T}\sum_{c\in C_T}
                    \overline{\chi(c)}\,\mu_cG.
 \tag{TW2}
```
Here $`\chi`$ is extended from the full wide packet $`C_T`$;
it is trivial on the entire real torus and on $`K_{T,f}`$.
Under TW1 its character $`\Omega_\chi`$ on
$`\mathbb A_E^\times/E^\times\mathbb A_F^\times`$
has finite conductor one. At a nonsplit finite place it is
trivial on the entire compact quotient
$`E_v^\times/F_v^\times`$, not only on its unit subgroup.

Finite Parseval gives
```math
 \|\mathcal P G\|_{\ell^2(\widehat C_T)}^2
 :=\sum_\chi|\ell_\chi(G)|^2
 =\frac1{h_T}\sum_c|\mu_cG|^2.
 \tag{TW3}
```

## 2. The one-dimensional block has norm at most two

Retain all one-dimensional automorphic representations of
$`PB^\times`$ at the marked level. They have the form
$`\psi_\xi=\xi\circ\mathop{\mathrm{Nrd}}`$ for quadratic
idele class characters $`\xi`$ of $`F`$; count distinct induced
characters on $`[H]`$. They are probability-orthonormal.

Their restrictions to the connected real torus are trivial.
The other compact real factors are connected. The split real
sign also disappears: the rational norm-one element $`-1`$
and its finite component in $`K_{T,f}`$ identify the two signs.
Consequently each surviving $`\psi_\xi|_{[T]}`$ is a character
of the exact wide $`C_T`$ in TW2.

If two such characters restrict identically, their ratio
$`\xi/\xi'`$ is trivial on
$`N_{E/F}(\mathbb A_E^\times)`$. Global reciprocity identifies
```math
 \mathbb A_F^\times/
       \bigl(F^\times N_{E/F}(\mathbb A_E^\times)\bigr)
          \simeq\mathop{\mathrm{Gal}}(E/F).
 \tag{TW4}
```
Hence $`\xi/\xi'`$ is either $`1`$ or $`\eta_{E/F}`$.
Distinct induced characters of $`H`$ can only reduce this count.

For
$`G_{\mathrm{char}}=\sum_\xi b_\xi\psi_\xi`$,
TW2 selects the sum of the coefficients in each restriction
fiber. Every fiber has cardinality at most two, so
```math
 \|\mathcal P G_{\mathrm{char}}\|^2
 \le2\sum_\xi|b_\xi|^2
 =2\|G_{\mathrm{char}}\|_{L^2([H],\mathrm{prob})}^2.
 \tag{TW5}
```
This includes the constant and any nonconstant norm characters.
It does not assert that the particular theta observable kills
them.

The norm-index theorem in TW4 is
[Milne, *Class Field Theory*, v4.03, August 6, 2020](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
Chapter V, Theorem 5.3(b), printed page 179. The actual theorem
was read. The standard character description is the
one-dimensional part of the quaternionic automorphic spectrum;
all remaining representations transfer to cuspidal $`GL_2/F`$.

## 3. The imported central-value formula

Use [File--Martin--Pitale, *Test vectors and central L-values for GL(2)*,
arXiv:1310.1765v2](https://arxiv.org/pdf/1310.1765v2),
Theorem 1.1, printed page 3, and Sections 7.1--7.3,
printed pages 43--46. The actual pages were read.

For a cuspidal transfer $`\pi`$, write
$`S=S(\pi)`$ and
$`S_0=S_2(\pi)\cup\{v\in S_1(\pi):E_v/F_v
\text{ ramified}\}`$.
Subscripts on $`L`$ mean a product over the indicated places;
superscripts omit those places. Their specified test vector
$`v_{\pi,\chi}^{\mathrm{GP}}`$ satisfies
```math
 \begin{aligned}
 R_{\pi,\chi}
 &:=
 \frac{|P_{\Omega_\chi}(v_{\pi,\chi}^{\mathrm{GP}})|^2}
      {\|v_{\pi,\chi}^{\mathrm{GP}}\|_{\mathrm{FMP}}^2}

 \\ &=\frac12\sqrt{\frac{D_F}{D_E}}\,
 L^S(2,1_F)
 \prod_{v\in S}e(E_v/F_v)L_v(1,\eta)\,
 \prod_{v\mid\infty}C_v\,
 \frac{L^{S_0}(1/2,\pi_E\otimes\Omega_\chi)}
      {L^{S_0}(1,\pi,\mathrm{Ad})}.
 \end{aligned}
 \tag{TW6}
```
Their joint-ramification hypothesis is vacuous here because
$`\Omega_\chi`$ is unramified. A wrong quaternionic local sign
gives zero period instead.

At compact real places the scalar curve vector has
Jacquet--Langlands weight two and $`C_v=1/\pi`$. At the split
real place the principal-series factor is
$`(8\pi^2/\lambda_\pi)^{\epsilon_\pi}`$; an arbitrary
$`SO(2)`$-fixed extension can have $`\epsilon_\pi=1`$.

For the actual scalar Gaussian lift,
$`r=m_{-1}|_E\oplus1|_F`$ preserves both the ternary quadratic
form and its physical majorant. It is in the other component
of the real maximal compact. The real Schwartz vector, and
therefore its theta lift, is right-$`r`$-invariant.
This selects $`\epsilon_\pi=0`$ on every contributing
primary spherical cuspidal block. This argument uses more
than $`SO(2)`$-invariance.

## 4. Probability conversion and the actual vector

Let $`\tau_G`$ and $`\tau_T`$ be the total quotient masses
for exactly the two measures used in TW6. They are not
silently replaced by physical hyperbolic area or by one.
Disintegration and rescaling give
```math
 \frac{|\ell_\chi(v^{\mathrm{GP}})|^2}
      {\|v^{\mathrm{GP}}\|_{\mathrm{prob}}^2}
       =\frac{\tau_G}{\tau_T^2}R_{\pi,\chi}.
 \tag{TW7}
```
The [mass calculation](toric-masses-and-euler-factors.md#2-matching-the-local-measures-and-evaluating-both-masses)
now checks the source conventions and gives
$`\tau_G=2`$ and $`\tau_T=2L_{\rm cmp}(1,\eta)`$,
where the complete $`L`$-function contains archimedean local
factors but no discriminant power. FMP's final measure is
common to all representations; its temporary
$`L^S(2,1_F)`$ multiplier is absent from TW6's norm.

Let $`V_\pi`$ be the finite-dimensional space fixed by the
actual $`K_H`$ and the full real maximal compact.
For a probability-orthonormal basis $`\phi_{\pi,a}`$, put
```math
 C_{\pi,\chi}:=\sum_a|\ell_\chi(\phi_{\pi,a})|^2.
```
Normalize $`v^{\mathrm{GP}}`$ to probability norm one and,
when its period is nonzero, define
```math
 t_{\pi,\chi}(K_H)
   :=\frac{C_{\pi,\chi}}{|\ell_\chi(v^{\mathrm{GP}})|^2}.
 \qquad
 C_{\pi,\chi}
   =\frac{\tau_G}{\tau_T^2}R_{\pi,\chi}t_{\pi,\chi}(K_H).
 \tag{TW8}
```
Thus the ratio itself has no extra measure-conversion factor.
If the global toric functional is zero, set the whole
contribution $`C_{\pi,\chi}=0`$ and do not form a $`0/0`$
ratio. Local multiplicity one and the local test-vector
property justify this convention even when the central
value vanishes.

TW8 does not identify a vector fixed by $`K_H`$ with the
source's chosen Gross--Prasad vector. The
[finite-vector continuation](finite-toric-vector-bound.md#11-combining-all-finite-places)
bounds their comparison at the exact Salem source level by an
arbitrarily small discriminant power, with explicit degree cost.
The actual level still determines the spectral range in TW12.
The [coherent continuation](coherent-toric-vector-reduction.md#4-the-coherent-operator-inequality)
also bounds the entire actual packet operator by the operator
on probability-unit Gross--Prasad lines, with the same type of
cost. Split innovations become unitary torus modulations of the
output, so this reduction retains cross terms between different
representations. Its comparison operator uses full toric Fourier
integrals on the same allowed spectrum; it does not replace that
spectrum by a smaller level.

## 5. A bound which does hold at every nonsplit finite place

This separate observation uses the local distribution in
FMP Section 7, (7.1) and the definition preceding Theorem 7.1;
see also Section 6, (6.2).

If $`E_v/F_v`$ is a field, the torus modulo center is compact.
For its unit $`\Omega_v`$-isotypic vector $`e_v`$ and any
actual compact open fixing subgroup $`K_v`$, the normalized
idempotent $`1_{K_v}/\mathop{\mathrm{vol}}K_v`$ gives
```math
 \widetilde J_{\pi_v}
       (1_{K_v}/\mathop{\mathrm{vol}}K_v)
       =\langle P_{K_v}e_v,e_v\rangle
       =\|P_{K_v}e_v\|^2\le1.
 \tag{TW9}
```
The projection identity retains the source measure.
It is valid for any $`K_v`$, without identifying a
Gross--Prasad vector and without a subgroup-index loss.
It bounds the local distribution, not the ratio in TW8;
an inverse small Gross--Prasad overlap cannot be dropped
from that ratio. Split tori are noncompact, so this proof
does not apply there.

One can also expose the elementary finite factors in TW6:
after extracting the finite $`\zeta_F(2)`$, the factor at
$`v\in S`$ is
```math
 b_v=
 \begin{cases}
 1+q_v^{-1},&E_v=F_v\oplus F_v,
 \\ 1-q_v^{-1},&E_v/F_v\text{ unramified quadratic},
 \\ 2(1-q_v^{-2}),&E_v/F_v\text{ ramified quadratic}.
 \end{cases}
 \tag{TW10}
```
All archimedean factors and the removed $`S_0`$ factors
are still retained. TW10 is not a bound for
$`t_{\pi,\chi}`$. The
[Euler-factor continuation](toric-masses-and-euler-factors.md#5-absorbing-the-elementary-bad-place-factors)
combines the finite $`\zeta_F(2)`$, TW10 and the actual
finite test-vector comparison in the same arbitrarily small
discriminant-power bound. Its MF6 gives the exact
probability-normalized formula, retaining the completed
central/adjoint quotient and $`L_{\rm fin}(1,\eta)^{-2}`$.

## 6. The coherent Gram condition

For a finite cuspidal spectral sum, write
$`G_{\mathrm{cusp}}=\sum_{\pi,a}z_{\pi,a}\phi_{\pi,a}`$.
Its packet Gram matrix is
```math
 \mathcal K_{\pi a,\pi' b}
 =\sum_\chi\overline{\ell_\chi(\phi_{\pi,a})}
                  \ell_\chi(\phi_{\pi',b})
 =\frac1{h_T}\sum_c
       \overline{\mu_c(\phi_{\pi,a})}
                  \mu_c(\phi_{\pi',b}).
 \tag{TW11}
```
The second identity is Parseval. It retains the off-diagonal
$`\pi,\pi'`$ terms.

For arbitrary positive weights $`w_\pi`$, positivity gives
```math
 \begin{aligned}
 \|\mathcal P G_{\mathrm{cusp}}\|^2
 &\le \mathscr S_w
                 \sum_\pi w_\pi\|G_\pi\|_{\mathrm{prob}}^2,

 \\ \mathscr S_w
 &:=\sum_{\pi,\chi}\frac{C_{\pi,\chi}}{w_\pi}
 =\frac{\tau_G}{\tau_T^2}
       \sum_{\pi,\chi}
          \frac{R_{\pi,\chi}t_{\pi,\chi}(K_H)}{w_\pi}.
 \end{aligned}
 \tag{TW12}
```
Thus the quadratic form is $`z^*\mathcal Kz`$.
This is the positive trace bound for
$`W^{-1/2}\mathcal K W^{-1/2}`$.
A bound on that operator may be sharper than its trace.

Combining the character and cuspidal blocks, including their
cross terms, gives
```math
 \|\mathcal P G\|^2
 \le(2+\mathscr S_w)
   \left(\|G_{\mathrm{char}}\|_{\mathrm{prob}}^2
          +\sum_\pi w_\pi\|G_\pi\|_{\mathrm{prob}}^2\right).
 \tag{TW13}
```
Indeed the norm of the concatenation of two operators is at
most the square root of the sum of their squared norms.
For $`w_\pi=1+\lambda_\pi`$, the second factor is the actual
curve $`H^1`$ norm. At each fixed marked compact quotient,
the period functional is continuous in $`H^1`$; thus
spectral exhaustion proves the same statements whenever
the nonnegative trace is finite. The
[coherent packet calculation](coherent-packet-gram-scale.md#2-every-nonzero-gram-eigenvalue)
now proves that, for $`L_*\le1/10`$, the trace is finite and
the cuspidal operator has rank
$`q=|C_T/(c\sim c^{-1})|`$. Every nonzero eigenvalue lies
between $`2V_{\rm all}/(h_TL_*C_\phi)`$ and
$`2V_{\rm all}/(h_TL_*)`$, for one absolute constant
$`C_\phi`$. The positive trace has an additional factor
comparable to $`q`$. These bounds retain the actual marked
area.

## 7. What quantitative input would suffice

For the exact observable $`G=\mathcal B_C(\mathcal J_A f)`$,
a bound of its actual weighted curve norm by
$`B_w(d,E,K_H)\|\mathcal B_E f\|_{\mathrm{prob}}^2`$
together with TW13 gives the
[TC11 constant](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence)
```math
 A_{d,E}\le(2+\mathscr S_w)\,B_w(d,E,K_H).
 \tag{TW14}
```
In the short-length range, the preceding geometric bounds
control the trace and coherent operator in terms of the actual
marked area and packet size. Their arithmetic size and the
source norm factor $`B_w`$ are not yet controlled within
the required budget.
[FD9](anisotropic-ternary-doubling.md#4-the-scalar-source-quadratic-form-and-its-derivatives)
expresses the probability $`H^1`$ numerator by its
specified Hilbert genus-two central kernel. The marked finite
volume enters its separate conversion to physical area, while
the actual finite level remains in the spectrum and source.
Neither the ratio $`B_{1+\lambda}`$ nor a factorization through
the range of $`\mathcal B_E`$ is automatic. In particular it is
not supplied by the
[high-rank ambient bound](centered-noncuspidal-theta-lift.md#4-explicit-constant-and-component-scope).

A sufficient Sarnak-style input is arithmetic control of the
coherent operator in TW11, or of its compression to the
actual theta-source image, together with the source-specific
coefficient norm in TW14. The full positive spectral average
in TW12 loses the packet-cardinality factor quantified above.
Merely bounding the central value for one Hecke eigenfunction
does not give the required source estimate.
The [normalized matrix continuation](coherent-toric-vector-reduction.md#6-the-normalized-central-value-matrix-with-its-actual-phases)
now gives the exact remaining operator target: its entries
have the completed central-value/adjoint ratios as squared
moduli, with phases fixed by the actual toric periods.
The actual operator reduces to this matrix with the common
mass factor and one arbitrarily small discriminant-power
cost. The matrix norm and the original $`E`$-side source
comparison remain unproved.

The accepted arithmetic budget remains
$`A_{d,E}\le C d^b D_F^\delta B^d L_*^{-\eta}`$,
with $`\delta<1/2`$, $`\eta<1`$, and
$`B<58.6^{1/2-\delta}/e`$; the saved [area interpolation](ternary-area-and-period-trace.md#4-a-conditional-discriminant-and-length-budget)
can relax this using the maximal-order area constraint.
The faster channels remain a separate obligation.

For comparison, a hypothetical uniform bound for the
finite central-value/adjoint ratio with a saving
$`(D_E^2)^{-\sigma}`$ relative to convexity would change
the discriminant factor
$`\sqrt{D_F/D_E}D_E^{1/2}`$ to
$`D_F^{1/2}D_E^{-2\sigma}\le D_F^{1/2-4\sigma}`$.
This only computes the available discriminant margin.
The degree exponential, actual conductor moments, adjoint
denominator, inverse relative $`L`$-value, coherent spectral
estimate and source norm must still fit TW14. The elementary
finite prefactors and common quotient masses have been
handled above; physical marked volume remains separate.
Fixed-field subconvexity does not provide the remaining
uniform dependencies.

## Written-proof review

The coordinating and five-flow researchers independently read the
complete actual TW1--TW14 scratch and passed the mathematics.
Both also read the cited FMP formula, local-distribution and parity
passages and Milne's norm-index theorem. The Hermitian Gram convention
and the distinction between probability norm and physical volume
were explicitly checked.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on the saved files.
No numerical tests or Lean verification are claimed.
