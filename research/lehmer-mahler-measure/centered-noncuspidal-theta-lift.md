# A centered geometric norm bound for noncuspidal theta sources

**Partial research (2026-11-30).** Subtracting the actual geometric
Haar mean gives an explicit theta-lift norm bound for rapidly
decaying modular sources, including their noncuspidal continuous
component. The result holds for every indefinite even integral
lattice of rank at least ten, with no rank-parity restriction.
Applied to the [exact auxiliary adjoint source](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable),
it bounds the centered ambient observable in every reciprocal
signature with trace-field degree at least four.

For the exact auxiliary source in positive compact weight and
trace-field degree at least five, the
[scalar-mean continuation](exact-auxiliary-ambient-mean.md)
also bounds the complete ambient norm. Restriction to the
smaller marked arithmetic quotient remains a separate
obligation. No period bound or Mahler gap follows.

## 1. Lattice, source and mean

Let $`L`$ be an even integral lattice of rank $`N\ge10`$, with
nondegenerate rational form $`Q=B/2`$, indefinite signature
$`(p,q)`$, $`p,q\ge1`$, and $`\Delta=|\det B|`$.
Put $`k=(p-q)/2`$ and $`H=O(Q)`$.
All orthogonal quotients use conditional Haar probability.
The real Gaussian is $`\varphi_\infty(x)=e^{-2\pi Q_{Z_0}(x)}`$,
with additive measure self-dual for $`B`$.
Retain every finite coset indicator of $`L^\vee/L`$.
Odd rank uses the metaplectic group and half-integral weight.

Use the [classical adjoint convention](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain),
with Hermitian products linear in the first slot:

```math
 \mathcal B_Lu(Z)=\int_{\mathcal F}
       \langle\Theta_L(\tau,Z),u(\tau)\rangle
                       v^k\,\frac{du\,dv}{v^2}.
```

The source $`u`$ is smooth of type $`\rho_L`$ and has exponential
decay at the modular cusps, with its fixed derivatives. It need
not be holomorphic or automorphically cuspidal. Define

```math
 \begin{aligned}
 \mathcal E_L(\tau)&=\int_Y\Theta_L(\tau,Z)\,dm_Y(Z),
 \\ b_L(u)&=\langle\mathcal E_L,u\rangle_{\rm Pet},
 \\ \mathcal B_L^0u&=\mathcal B_Lu-b_L(u).
 \end{aligned}
 \tag{CK1}
```

Work on the discriminant-kernel congruence cover or an intermediate
finite source level on which the scalar lift descends. No quotient
volume factor is suppressed.

If $`r_{\mathbb Q}`$ is the rational Witt index, then
$`N-r_{\mathbb Q}\ge N/2>3`$. Thus the genus-two theta integral
converges. Its Siegel--Weil point $`s_2=N/2-3/2>3/2`$ is also
in the absolute convergence range of the Eisenstein series.
The same assertions hold in genus one.
For fixed modular arguments theta and its geometric derivatives
are in $`L^2(Y)`$; their modular-cusp growth is polynomial by
the convergent theta integral and its Eisenstein series.
Minkowski and source decay therefore justify the lift, its
$`L^2`$ norm, its mean and Fubini in the doubled integral.

## 2. The closed orbit is the product of the means

Use $`W_1\perp(-W_2)`$, with both $`W_i`$ rational symplectic
planes. There are exactly two
$`SL_2(\mathbb Q)\times SL_2(\mathbb Q)`$ orbits of rational
Lagrangian planes:

- A line in $`W_1`$ plus a line in $`W_2`$, with stabilizer the
  product of the two Borels.
- A graph of a symplectic isomorphism $`W_1\to W_2`$, with
  diagonal stabilizer.

If a Lagrangian meets $`W_1`$ in a line, isotropy forces its
projection to $`W_1`$ to be that line, and it splits. Otherwise
both projections are isomorphisms and it is a graph. Transitivity
on lines and graph isomorphisms proves the classification.

The closed representative of the Weil section evaluates to

```math
 \Phi_{\rm closed}(\iota(g_1,g_2))
 =(\omega(g_1)\varphi_1)(0)\,
                   \overline{(\omega(g_2)\varphi_2)(0)}.
```

Its exponent on each Borel is $`N/2`$, hence its genus-one
parameter is $`s_1=N/2-1`$. Summing over the two rational
Borel quotients gives the product of genus-one Eisenstein series,
with coefficient one. Probability-normalized Siegel--Weil has
constant one in both genera here. Thus the closed orbit in
classical vector normalization is

```math
                    \mathcal E_L(\tau_1)\mathcal E_L(\tau_2)^*.
 \tag{CK2}
```

CK1 removes this contribution exactly. Subtracting only the
zero theta vector would not do so. No constant term of $`u`$
is assumed to vanish, and $`b_L(u)`$ is not bounded here.

The probability convention and constant are stated in
[Bruinier--Funke, arXiv v1, Theorem 2.1 and (2.2)--(2.6), pp. 8--9](https://arxiv.org/pdf/math/0606178v1).
The odd-rank cover is addressed in Section 7 below.

## 3. The open orbit and the operator bound

Partial Fourier transform in the doubling polarization gives

```math
 \Phi_{\rm open}(\iota(g_1,g_2))
       =\langle\omega(g_1)\varphi_1,\omega(g_2)\varphi_2\rangle.
```

Self-dual measures fix the normalization. The graph sum is the
rational periodization of

```math
 \begin{aligned}
 M(g)&=M_\infty(g_\infty)\otimes M_f(g_f),
 \\ M_\infty(g)&=\langle\omega_\infty(g)\varphi_\infty,
                                           \varphi_\infty\rangle,
 \\ M_f(g)_{\nu,\mu}
   &=\langle\omega_f(g)1_{\mu+\widehat L},1_{\nu+\widehat L}\rangle.
 \end{aligned}
```

The finite matrix is the
[whole-coset compression](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression).
Its periodization paired against $`u\otimes\overline u`$ is
the convolution quadratic form, up to the harmless inverse or
transpose dictated by first-slot linearity. As in GN6,

```math
 \|u_{\rm ad}\|_2^2=\tfrac12\|u\|_{\rm Pet}^2,\qquad
 \mathcal B_{\rm ad}u_{\rm ad}=\tfrac12\mathcal B_Lu.
```

This conversion uses compact and central measures, not
cuspidality. Section 7 proves it in odd rank as well.

Absolute convergence separates the rational orbits. For the
open term, the integrable matrix norm and vector-valued Schur
inequality justify rational unfolding against every $`L^2`$
source. Therefore

```math
 \boxed{\ \|\mathcal B_L^0u\|_{L^2(Y)}^2
       \le2\mathcal J_\infty\mathcal J_f\,
                                         \|u\|_{\rm Pet}^2.\ }
 \tag{CK3}
```

This right-regular representation includes the continuous
spectrum. The centered map extends continuously to the full
$`L^2`$ source space. For inputs without the decay hypothesis,
that extension is not identified with an unregularized theta
integral.

The section and polarization are in
[Walls, arXiv v1, (3.1.3)--(3.1.12) and (3.2.1)--(3.2.3), pp. 14--16](https://arxiv.org/pdf/1501.01565v1).
His later cuspidal Rallis theorem is not applied to $`u`$:
CK2 retains the orbit that cuspidal unfolding discards.

## 4. Explicit constant and component scope

The Gaussian calculation is signature-independent: its compact
weight is $`k`$ and its radial coefficient has absolute value
$`(2\cosh t)^{-N/2}`$. With compact mass one,

```math
 \mathcal J_\infty=\frac{2^{3-N/2}\pi}{N/2-2}.
```

The finite compression estimate, with its odd-rank verification
in CK10 below, is

```math
 \mathcal J_f\le C_0\Delta^{-1/2+a_N},\qquad
 a_N=\frac2N+\frac{\log5}{(N-7)\log2},\qquad
 C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
```

Consequently

```math
 \boxed{\ \|\mathcal B_Lu-b_L(u)\|_2^2
 \le\frac{2^{4-N/2}\pi C_0}{N/2-2}
             \Delta^{-1/2+a_N}\|u\|_{\rm Pet}^2.\ }
 \tag{CK4}
```

This holds on every real genus component and at the finite
source level. The [component-character argument](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component)
does not depend on the modular source. For an ordered rational
pair, the stabilizer has an orthogonal Levi of dimension at
least $`N-4\ge6`$, including a totally null rank-two pair.
At every finite prime it is isotropic and has full
determinant/spinor image, killing nontrivial component characters.
The unipotent quotient has finite volume. Absolute genus-two
convergence permits unfolding and finite Fourier inversion.
Genus-one means are equal as well.

Thus component probabilities give the same doubled kernel
and CK4. No extra finite-level index multiplies this ambient
probability norm. No volume or restriction comparison on a
smaller ternary subgroup is inferred.

## 5. The exact auxiliary source in every reciprocal signature

Let $`d\ge4`$, $`N=3d`$, and $`L_C=L_E\perp L_A`$ be the
[marked auxiliary trace lattice](all-signature-axis-theta-transfer.md#1-the-auxiliary-lattice-and-exact-tensor-factorization).
Its determinant is

```math
 \Delta_C=D_E\,2^dD_F|N_{F/\mathbb Q}(a)|=D_E\,2^dc_A^2.
```

The quadratic tower gives $`D_F^2\le D_E`$. Also
$`|N_{F/\mathbb Q}(a)|=|P(1)|\le2^{2d}M(P)`$,
and the [saved discriminant estimate](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness)
gives $`D_E\le(2d)^{2d}M(P)^{4d-2}`$. Hence

```math
                    \Delta_C\le(4d)^{3d}M(P)^{6d-2}.
 \tag{CK5}
```

Since $`N\ge12`$ and $`Na_N\le2+(12/5)\log5/\log2\lt8`$,

```math
 \mathcal J_f\le C_0\Delta_C^{-1/2}(4d)^8M(P)^{16}.
 \tag{CK6}
```

Take $`u=\mathcal J_Af`$ for a holomorphic cusp source $`f`$
of weight $`k_E`$ and type $`\rho_E`$, invariant under
$`O(A_E)`$, retaining the marked finite tensor data.
The [adjoint norm](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
is $`\|u\|_2^2\le c_A^{-1}\|f\|_2^2`$. CK3 gives

```math
 \boxed{
 \begin{aligned}
 &\|\mathcal B_C(\mathcal J_Af)-b_C(\mathcal J_Af)\|_{L^2(Y_C)}^2
 \\ &\quad\le
 \frac{2^{4-2d}\pi C_0(4d)^8M(P)^{16}}{3d/2-2}\,
 \frac{D_E^{-1/2}}{D_F|N_{F/\mathbb Q}(a)|}\,
                                            \|f\|_{\rm Pet}^2 .
 \end{aligned}}
 \tag{CK7}
```

AC12 still identifies the restricted observable exactly.
Its centered version along the Cartan family is
$`\mathcal B_Ef-b_C(\mathcal J_Af)`$. CK7 itself does not bound
the scalar mean. For $`d\ge5`$ and $`k_E\ge1`$,
[AM8--AM9](exact-auxiliary-ambient-mean.md#4-the-mean-and-the-complete-ambient-norm)
control that mean and the entire ambient norm, retaining this
exact source. The smaller marked quotient's restriction and
period functional remain unbounded.

## 6. What centering resolves

The proof treats the actual noncuspidal source by subtracting
its geometric Haar mean; it does not assert that
$`\mathcal J_Af`$ is cuspidal. CK7 has explicit degree and
discriminant factors and no additional ambient source-level
index. The scalar-mean continuation applies to the specified
exact auxiliary source. General sources' means and the
geometric restriction are not controlled by CK.

## 7. The metaplectic measure and odd-rank case

For odd $`N`$ use the global cover and rational splitting

```math
 1\longrightarrow\{\pm1\}\longrightarrow Mp_2(\mathbb A)
       \mathop{\longrightarrow}^{p}SL_2(\mathbb A)
       \longrightarrow1,\qquad
 i:SL_2(\mathbb Q)\longrightarrow Mp_2(\mathbb A).
```

Choose Haar by $`p_*d\widetilde g=dg`$ for the fixed base
measure. The compact central fiber and local compact preimages
have mass one. The global cover is not an unrestricted product
of local central fibers.

This is the explicit convention in
[Gan--Qiu--Takeda, arXiv v3, Section 2.5, p. 11](https://arxiv.org/pdf/1207.4709v3).
For $`F\in C_c(SL_2(\mathbb A))`$, properness of $`p`$
and quotient integration give

```math
 \begin{aligned}
 &\int_{[Mp_2]}\sum_{\gamma\in SL_2(\mathbb Q)}
          F(p(i(\gamma)\widetilde g))\,d[\widetilde g]
 \\ &=\int_{Mp_2(\mathbb A)}F(p(\widetilde g))\,d\widetilde g
   =\int_{SL_2(\mathbb A)}F(g)\,dg
 \\ &=\int_{[SL_2]}\sum_{\gamma\in SL_2(\mathbb Q)}
                                      F(\gamma g)\,d[g].
 \end{aligned}
```

The rational splitting projects bijectively onto
$`SL_2(\mathbb Q)`$. Periodized compactly supported tests
determine the quotient measure, so

```math
                          p_*d[\widetilde g]=d[g].
 \tag{CK8}
```

Positive approximation and polarization extend this equality
to integrable central-invariant functions.

The source and theta kernel have the same central character;
both are genuine for odd $`N`$. Their Hermitian contraction
and the squared source norm are central-invariant. Finite
compact transport is unitary on the abstract discriminant
space, so averaging these scalar integrands over compact
mass one introduces no factor. Its Schwartz embedding retains Gram scalar
$`\Delta^{-1/2}`$, already in $`M_f`$.

After CK8, real disintegration is the ordinary $`SL_2`$
calculation with compact mass one and rational center
$`\{\pm I\}`$. Hence

```math
 \|u_{\rm ad}\|_2^2=\tfrac12\|u\|_{\rm Pet}^2,\qquad
 \mathcal B_{\rm ad}u_{\rm ad}=\tfrac12\mathcal B_Lu,\qquad
 b_{\rm ad}(u_{\rm ad})=\tfrac12b_L(u).
 \tag{CK9}
```

The half-integral-weight source has the compatible real and
finite central actions prescribed by $`\rho_L`$. Counting
only the order-four center of the real cover would omit
the finite/global identification.

For doubling use compatible rational splittings on $`Mp_2`$
and $`Mp_4`$, with the twisted block embedding for
$`W_1\perp(-W_2)`$. The restricted Weil representation is
$`\omega\otimes\omega^\vee`$, its diagonal central kernel
acts trivially, and rational splittings agree.
[Gan--Qiu--Takeda, Section 11.3, p. 52](https://arxiv.org/pdf/1207.4709v3)
gives the polarization with
$`\delta(\varphi_1\otimes\varphi_2)(0)
=\langle\varphi_1,\varphi_2\rangle`$.
Its determinant twist is trivial for this symplectic source.

The rational orbit sets remain those of Section 2.
Probability Siegel--Weil on $`Mp_2`$ and $`Mp_4`$ has
constant one here: $`N-r_{\mathbb Q}>3`$ and $`N>6`$
put the theta integrals and Eisenstein series in their
convergent ranges. The cover table and probability convention
are in Gan--Qiu--Takeda, Sections 2.3 and 3.1.
[Chao Li, Theorem 2.2.9 and Remark 2.2.12, pp. 337--338](https://doi.org/10.1090/bull/1786)
also state the constant and odd-rank interpretation.

Thus CK2 and the open convolution hold unchanged.
On the central kernel $`M(\epsilon g)=\epsilon M(g)`$;
the genuine source has the same sign. The convolution
integrand and $`\|M(g)\|`$ are central-even, so the local
integrals use the same pushforward measures.

The local bound does not require integral $`N/2`$.
For a prime $`\ell`$, put $`e_\ell=v_\ell(\Delta)`$ and
$`\mathrm{vol}_\ell=\ell^{-e_\ell/2}`$. Dilation gives

```math
 \|M_\ell(a_j)\|_{\rm op}
   =\mathrm{vol}_\ell\,\ell^{-Nj/2}|A_\ell[\ell^j]|^{1/2}.
```

The compact preimage preserves the coset span, including
$`\ell=2`$, and Cartan volumes are unchanged. When
$`\mathop{\mathrm{rank}}(B\bmod\ell)\ge8`$, MC6 applies.
Otherwise use
$`|A_\ell[\ell^j]|^{1/2}
\le\min(\ell^{Nj/2},\ell^{e_\ell/2})`$ and split at
$`\lfloor e_\ell/N\rfloor`$. The normalized local integral
is at most $`5\ell^{2e_\ell/N}`$.
Every bad prime has $`e_\ell\ge N-7`$, giving

```math
 \mathcal J_f\le C_0
              \Delta^{-1/2+2/N+\log5/((N-7)\log2)}.
 \tag{CK10}
```

The real coefficient remains $`(2\cosh t)^{-N/2}`$,
and compact pushforward preserves its radial integral.
Thus CK3--CK4 hold for every rank $`N\ge10`$ and
CK5--CK7 for every integer $`d\ge4`$, with

```math
 \text{no extra metaplectic parity, vector-dimension,
 or ambient source-level index factor.}
 \tag{CK11}
```

## Written-proof review

On 2026-11-30 the coordinating and three-flow researchers
independently read the complete CK1--CK11 scratch and passed
its mathematical and source review. The reads included
the actual Bruinier--Funke and Walls passages,
Gan--Qiu--Takeda's cover, measure and doubling conventions,
and Chao Li's constant and odd-rank interpretation.
They checked both rational orbits, exact mean subtraction,
the full-source Schur bound, all-rank conversion and
arithmetic factors. Both then read the complete saved proof,
the navigation changes and their local targets; both final
saved-file reviews passed. No numerical tests or Lean
verification are claimed.
