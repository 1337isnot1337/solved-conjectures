# A compatible determinant realization of the actual theta product

**Reviewed research, 2026-12-01.** This uses the $`\nu=1`$
binary character, literal CT vector and quaternion auxiliary
$`P=2O_B`$. It constructs an actual $`\mathrm{GL}_2`$ cusp form
whose determinant-one restriction is the saved binary-times-genus
product, and proves its good-place full compact invariance.
It does not equate its full norm with the determinant-one norm
or lower-bound the latter.

## 1. The direct character and the probability SO integral

Retain the Salem fields and [JP/HF conventions](joint-binary-quaternion-packet.md).
Put $`T=\ker N_{E/F}`$, $`h=h_E`$, $`L=L_*`$ and
$`\lambda=\psi_c`$, where $`c=\alpha-\alpha^{-1}`$.
Use the direct character from DC, not its Hilbert–90 pullback:

```math
\lambda|_T=\chi,\quad \lambda^2=1,\quad
\eta_{E/F}\lambda|_{\mathbb A_F^\times}=\delta=\chi_{-1,F},
\quad \lambda^\iota/\lambda=\delta\circ N_{E/F}\ne1.
\tag{GS1}
```

Use exactly the [RN/HF binary vector and measure](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound)
$`\phi=\phi_\infty\Phi`$, with $`\mathop{\mathrm{vol}}[T]=hL`$.
For $`g\in\mathrm{GL}_2(\mathbb A_F)`$ set
$`g_1=\mathop{\mathrm{diag}}(1,\det(g)^{-1})g`$.
When $`N(u)=\det g`$, define

```math
\begin{aligned}
\Xi_\lambda(g)&=\frac1{hL}\int_{[T]}
 \theta(tu,g;\phi)\lambda(tu)^{-1}\,dt,
\\ \theta(h,g;\phi)&=\sum_{x\in E}[L(h)\omega(g_1)\phi](x),
\\ L(h)\phi(x)&=|Nh|_{\mathbb A}^{-1/2}\phi(h^{-1}x).
\end{aligned}
\tag{GS2}
```

The similitude and determinant match. Weil generators give the
representation on these pairs; rational invariance follows by
change of variables and Poisson summation.
Popa's [Section 4.1, equation (4.1.1) and Proposition 4.1.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf)
write this SO construction and unfolding over $`\mathbb Q`$.
The following argument supplies the stated extension to $`F`$.

Changing $`u`$ by $`t_0u`$, with $`t_0\in T(\mathbb A_F)`$,
changes only the integration variable. If
$`\gamma\in\mathrm{GL}_2(F)`$ has determinant in the adelic norm
group, the cyclic Hasse norm theorem supplies $`u_\gamma\in E^\times`$
with that norm. Rational invariance and $`\lambda(u_\gamma)=1`$
prove invariance under $`\gamma`$.
Thus GS2 extends by rational left invariance to
$`\mathrm{GL}_2(F)G(\mathbb A_F)^+`$, where the determinant of
$`G(\mathbb A_F)^+`$ is $`N(\mathbb A_E^\times)`$, and by zero
outside. Two decompositions differ by the proved invariance.
Class field theory makes this determinant domain index two.
That index does not count finite ideal-class components in a slice.

For a central $`zI`$, take $`u=z`$.
The diagonal Weil formula gives
$`L(z)\omega(\mathop{\mathrm{diag}}(z,z^{-1}))=\eta_{E/F}(z)`$.
Hence

```math
\Xi_\lambda(zg)=\delta(z)\Xi_\lambda(g),\qquad
\Xi_\lambda|_{\mathrm{SL}_2(\mathbb A_F)}=F_\chi.
\tag{GS3}
```

The normalization is RN3/JP7; the principal classical coefficient
is $`2/(hL)`$, without Hecke rescaling.

The form is cuspidal. Integrating its constant term over
$`F\backslash\mathbb A_F`$ forces $`N(x)=0`$.
Since $`E`$ is a field, only zero remains, whose torus integral
vanishes by nontrivial $`\chi`$.
On the extended domain use a rational representative
$`\mathop{\mathrm{diag}}(a,1)`$; it only changes the rational
unipotent variable. Outside that domain the form vanishes.

## 2. Parameter identification without a newvector claim

Whittaker unfolding with self-dual additive quotient mass one gives

```math
W_\Xi(g)=\frac1{hL}\int_{T(\mathbb A_F)}
[L(u)\omega(g_1)\phi](t^{-1})\lambda(tu)^{-1}\,dt.
\tag{GS4}
```

Rational norm-one indices unfold $`[T]`$ to the adelic torus.
This is a product of literal local integrals with the displayed
global scalar. Rational coefficients outside $`N(E^\times)`$
vanish; the global norm condition remains.

At almost all finite places the trace character and $`\lambda`$
are unramified, $`E`$ is unramified or split and $`\Phi=1_{O_E}`$.
At a split place $`\lambda=(\lambda_1,\lambda_2)`$, the unit-mass
torus integral has diagonal values

```math
\begin{aligned}
W(i(\pi^n))
 &=q^{-n/2}\sum_{j=0}^n
 \lambda_1(\pi)^{-j}\lambda_2(\pi)^{-(n-j)},
\\ W(i(\pi^{2n}))
 &=q^{-n}\lambda(\pi_E)^{-n}
 \quad\text{in the unramified field case},
\qquad n\ge0.
\end{aligned}
\tag{GS5}
```

The field case has only even norm valuations; all displayed
negative exponents give zero. Write the split torus as
$`(x,x^{-1})`$ to obtain the sum, and use compact norm-one units
in the field case. These are the unramified data of
$`\rho=\mathop{\mathrm{AI}}_{E/F}(\lambda^{-1})
=\mathop{\mathrm{AI}}_{E/F}(\psi_c)`$.

The inert Hecke assertion needs both determinant cosets.
The degree-one unnormalized spherical operator has representatives
$`\left(\begin{smallmatrix}\pi&u\\0&1\end{smallmatrix}\right)`$,
$`u\bmod\pi`$, and $`\mathop{\mathrm{diag}}(1,\pi)`$.
On the norm domain its translates vanish outside that domain.
On the other coset, multiply the representatives on the left by
$`\mathop{\mathrm{diag}}(\pi^{-1},1)`$.
The binary indicator then receives the sum of
$`\omega(n(u/\pi))`$ and $`\omega(m(\pi^{-1}))`$.
The former is $`q1_{\pi O_E}`$, since the residue norm is
anisotropic, and the latter is $`-q1_{\pi O_E}`$.
They cancel as Schwartz functions, hence after every translate
and torus integral. The operator is therefore zero globally,
as the inert induced Satake pair requires.
In the split case the norm domain is the whole local group;
GS5 and Iwasawa give the usual recurrence. Central operators
act by GS3.

Induction is cuspidal because $`\lambda^\iota\ne\lambda`$.
Strong multiplicity one identifies the nonzero representation
generated by $`\Xi_\lambda`$ with $`\rho`$.
The primary inputs are [Arthur–Clozel](https://www.math.toronto.edu/arthur/pdf/30.pdf),
Chapter 3 Section 2 equation (2.4), Theorem 6.2 and Corollary 6.5,
and Popa Theorem 2.3.3 with the direct SO formulation.
The scalar $`1/(hL)`$, local functions and leading coefficient
remain. Popa Remark 4.1.1 expressly distinguishes this integral
from normalized Whittaker newforms.

## 3. The actual quaternion-genus Eisenstein section

Let $`B=(-3,-1)_{\mathbb Q}\otimes F`$, $`P=2O_B`$, and use

```math
\phi_B(x)=\exp\!\left(-2\pi\sum_\sigma
\mathop{\mathrm{Nrd}}(x_\sigma)\right)1_{\widehat P}(x_f).
```

The proper genus mean has weights $`1/w_i`$ divided by
$`m_H=\sum_i1/w_i`$.
The full SO and O probability theta integrals agree.
For nonzero rational $`x\in B`$, its orthogonal stabilizer is
$`O(x^\perp)`$; at zero it is $`O(B)`$.
The complement is nondegenerate of dimension three because
$`B`$ is anisotropic. A rational reflection there supplies
an adelic determinant section by choosing it or identity at
each place. Nontrivial determinant characters therefore
integrate to zero on the stabilizer.
Absolute unfolding on the compact quotient proves the claimed
equality, the single-index version of
[FD3–6](anisotropic-ternary-doubling.md#2-nontrivial-determinant-characters-vanish), without a factor two.

Finite disintegration is exactly the proper QP/QM genus weights.
Popa Theorem 2.4.1 has $`n=2`$, $`s_0=n-1=1`$ and factor one:

```math
\Theta_{\rm gen}(g)=E(1,g;\phi_B),\qquad
f_B(s,g)=[\omega(g_1)\phi_B](0)
 |a(g)|^{s-1}|\det g|_{\mathbb A}^{-1},
\tag{GS6}
```

where $`|a(\mathop{\mathrm{diag}}(a,b)k)|=|a/b|_{\mathbb A}^{1/2}`$.
The signed discriminant is square, so its character is trivial.
This is the actual section at every ramified place.
The anisotropic formula keeps its holomorphic real type and
the classical genus constant term one.

Consequently

```math
Z(g)=\Xi_\lambda(g)E(1,g;\phi_B)
\tag{GS7}
```

is a cusp form with center $`\delta`$ and parallel weight three
on the positive real component.
The binary form decays exponentially in cusps and the Eisenstein
series has moderate growth. Its determinant-one restriction is
the literal $`F_\chi\Theta_{\rm gen}`$.
Dividing by $`\sigma`$ and applying the unitary conjugation gives
the saved scalar $`z_\chi`$, with no auxiliary replacement.

## 4. Full good-place compact invariance

Take a finite place outside two, relative $`E`$ ramification,
quaternion ramification and the conductor of $`\lambda`$.
Choose $`d_v`$ with valuation $`t=v(\mathfrak D_F)`$ and
$`\psi(x)=\psi_0(d_vx)`$, with $`\psi_0`$ unramified.
Both seeds are unit-lattice indicators. Put

```math
b_v=\mathop{\mathrm{diag}}(d_v^{-1},1),\qquad
K'_v=b_v\mathop{\mathrm{GL}}_2(O)b_v^{-1},\qquad
K'_{v,1}=K'_v\cap\mathop{\mathrm{SL}}_2(k).
\tag{GS8}
```

Upper-unipotent parameters in $`d_v^{-1}O`$ and unit diagonals
fix the binary indicator. The other generator may be taken as

```math
w'=\mathop{\mathrm{diag}}(d_v^{-1},d_v)
\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
```

The polar Fourier transform sends $`1_{O_E}`$ to
$`q^{-t}1_{d_v^{-1}O_E}`$.
Its Weil constant is $`\eta_E(d_v)`$ times the unramified constant
one. The diagonal contributes $`q^t\eta_E(d_v)^{-1}`$,
so the generator fixes the vector.
The quaternion factors are $`q^{-2t},q^{2t}`$ with trivial
character. Both seeds are fixed by $`K'_{v,1}`$, including odd $`t`$.

Full determinant-unit invariance is also required.
The norm map $`O_E^\times\to O^\times`$ is onto in the split
and unramified cases. For a unit $`u`$ choose an integral unit
norm lift; its $`\lambda`$ value is one and it preserves the
binary lattice. The similitude formula gives invariance under
$`\mathop{\mathrm{diag}}(1,u)`$.
A unit reduced-norm similitude similarly preserves the
quaternion lattice, or one can check GS6 directly.
These diagonals commute with $`b_v`$ and generate $`K'_v`$
together with its determinant-one subgroup. Thus

```math
Z(gk')=Z(g),\qquad k'\in K'_v.
\tag{GS9}
```

The zero extension respects the action because unit norms
preserve its determinant domain. No square root of the unit
determinant was assumed.
Every nonzero spectral projection has this compact-fixed vector,
hence is unramified after conjugation in the same representation.
This proves the actual good-place SC hypothesis, not a statement
about arbitrary prescribed-center extensions of an SL2 packet.

At the remaining places, any principal determinant-one group
fixing both literal Schwartz modules fixes the product.
In particular the precise
$`K_{\mathrm{SL}_2}(\pi^{2A+2v(2)+1})`$ of SC3 does so,
by the PC1–2 generator argument on the tensor lattice.
An arbitrary deeper fixer is not substituted.

## 5. What has and has not been transferred

The construction fixes the direct character, probability scalar,
literal genus section, center and good compact.
[SC](compatible-rankin-conductor.md) therefore gives the polynomial
absolute-conductor budget and positive edge-value lower bound
for its contributing constituents.

The [determinant Fourier identity](determinant-slice-rankin-fourier.md)
retains the actual slice; the index-two norm domain does not
remove its other determinant components.
The [paired spherical factor](common-different-rankin-factor.md)
and [quadratic normalization](coupled-quadratic-source-normalization.md)
address specific local factors. No positive global operator or
lower genus-product norm follows from the construction alone.

## Written-proof review

The author derived and read the complete GS1–9 proof at SHA-256
`cc3936eda0d999a3dda2d396e3e4975743dced784949273df4b48fb3e5548b84`.
The coordinating and five-flow researchers independently read and
passed the full proof and dependencies. Actual primary reads
included Popa Sections 2.1–2.4, equation (4.1.1), Remark 4.1.1
and the entire Proposition 4.1.2 unfolding, together with the
named Arthur–Clozel statements. The full base-change construction
and later restricted Popa norm/test-vector results are external
inputs, not reaudited here.
DC, RN, JP, FD, QP/QM and PC were reopened at their used interfaces.
The probability, determinant-stabilizer and exact principal-fixer
normalizations were independently checked.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
