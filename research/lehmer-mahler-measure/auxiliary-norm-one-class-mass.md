# The actual auxiliary norm-one class count and rotation quotient

**Reviewed research, 2026-12-01.** This supplies the exact arithmetic
count for the auxiliary-axis packet. Distinctness and disjoint tubes
are the separate geometric argument in
[MP](auxiliary-packet-disjoint-tubes.md). No degree-uniform lower
bound for the remaining quadratic value at one is imported here.

## 1. The exact finite quotient

Let $`F`$ be totally real of degree $`d`$ and
$`A=F(\sqrt{-3})`$, a CM field. Write
$`T=\mathop{\rm Res}^{1}_{A/F}\mathbb G_m`$ and

```math
 \begin{gathered}
 K_A=\prod_{v<\infty}
  \{u\in O_{A,v}^{\times}:N_{A_v/F_v}(u)=1\},
 \\ h_T=|T(F)\backslash T(\mathbb A_{F,f})/K_A|.
 \end{gathered}
 \tag{HT1}
```

This is the maximal compact of the finite norm-one torus. At a
nonsplit place all norm-one elements are units; at a split place
$`T(F_v)\simeq F_v^\times`$ and the compact is $`O_v^\times`$.
There is no nonmaximal order or marked ray subgroup in HT1.
At infinity $`T(F_\infty)`$ is compact and connected. Thus HT1
is Hung–Yu's ordinary torus class number $`h(T)`$, and its narrow
version is the same. This follows directly from their Section 2,
equations (2.1)–(2.4), taking $`S`$ to be all infinite places.

Put $`w_A=|\mu(A)|`$,
$`Q_A=[O_A^\times:\mu(A)O_F^\times]`$, and let $`t`$ count
finite places of $`F`$ ramified in $`A`$. Hung–Yu equation (1.2),
equivalently their Corollary 1.2 specialized to this quadratic CM
extension, gives

```math
                    h_T=\frac{h(A)}{h(F)Q_A2^{t-1}}.
 \tag{HT2}
```

For completeness, all unit and local factors can be checked from
their general formula, Theorem 2.6 and Corollary 1.2. The quadratic
Hasse norm theorem makes its Tate–Shafarevich factor one, and its
maximal abelian extension has degree two. Each real place
contributes norm index two; each finite ramified place contributes
two on local units; split and unramified finite places contribute
one. Hence the local index is $`2^{d+t}`$.

The norm induces an isomorphism

```math
 O_A^\times/(\mu(A)O_F^\times)
           \longrightarrow N(O_A^\times)/(O_F^\times)^2.
```

Indeed, if $`N(u)=a^2`$ for $`a\in O_F^\times`$, then $`u/a`$
is an algebraic integer unit whose every complex absolute value
is one; Kronecker makes it a root of unity. Surjectivity is
tautological. Since $`[O_F^\times:(O_F^\times)^2]=2^d`$, the
global unit index in Corollary 1.2 is $`2^d/Q_A`$. The resulting
factor is

```math
           \frac{2(2^d/Q_A)}{2^{d+t}}=\frac1{Q_A2^{t-1}},
```

exactly HT2. The finite $`t`$ is not $`d+t`$: the $`d`$ real
factors have already canceled.

## 2. Exact residue and regulator conversion

Let $`D_F,D_A`$ be absolute field discriminants and
$`R_A=N_{F/\mathbb Q}(\mathfrak d_{A/F})`$. Thus
$`D_A=D_F^2R_A`$. The analytic class number formulas, with the
usual doubled complex logarithms in the regulator, are

```math
 \begin{aligned}
 \mathop{\rm Res}_{s=1}\zeta_F(s)
       &=\frac{2^{d-1}h(F)\mathop{\rm Reg}_F}{\sqrt{D_F}},
 \\ \mathop{\rm Res}_{s=1}\zeta_A(s)
       &=\frac{(2\pi)^dh(A)\mathop{\rm Reg}_A}{w_A\sqrt{D_A}}.
 \end{aligned}
```

The logarithm lattice of $`O_F^\times`$ inside that of
$`O_A^\times`$ is doubled in each of $`d-1`$ free dimensions
and has index $`Q_A`$ after torsion is removed. Therefore

```math
                  \mathop{\rm Reg}_A
                       =2^{d-1}\mathop{\rm Reg}_F/Q_A.
```

Dividing the residue formulas and using
$`\zeta_A(s)=\zeta_F(s)L_F(s,\eta_A)`$ gives the standard CM
relative class formula, also displayed as Louboutin's 2006 equation
(21), printed 209:

```math
 \frac{h(A)}{h(F)}
       =\frac{Q_Aw_A\sqrt{D_FR_A}}{(2\pi)^d}L_F(1,\eta_A).
```

Substitution into HT2 cancels the entire Hasse unit index:

```math
 h_T=\frac{2^{1-t}w_A\sqrt{D_FR_A}}{(2\pi)^d}L_F(1,\eta_A).
 \tag{HT3}
```

For $`A=F(\sqrt{-3})`$, write
$`I_3=\prod_{v\mid3}\mathfrak p_v^{-\lfloor v(3)/2\rfloor}`$
and $`R_3=N(3I_3^2)`$, as in
[NT](diagonal-auxiliary-plane-optimization.md#8-a-canonical-fractional-ideal-at-three)
and [AS](maximal-order-auxiliary-source.md#1-exact-lattice-covolume-and-a-positive-poisson-identity).
Then $`R_A=R_3`$ exactly. At $`v\nmid3`$, the base extension
$`\mathbb Q(\sqrt{-3})/\mathbb Q`$ is unramified, so its base
change is unramified or split. At an odd $`v\mid3`$, divide the
radicand by a square uniformizer power. Odd $`v(3)`$ gives tame
quadratic ramification and different exponent one. Even $`v(3)`$
gives a unit radicand and an unramified or split quadratic algebra,
with exponent zero. These are exactly the parity exponents defining
$`R_3`$, as also proved in
[MO1](marked-spin-density.md#6-the-global-maximal-auxiliary-order).
In particular, $`t`$ is at most the number of places above three,
which is $`o_B(d)`$ in the
[saved Salem prime-place sparsity regime](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification).

If MP's geometric full normalizer is $`\nu_M=2w_A`$, its exact
weighted class factor is therefore

```math
 \frac{h_T}{\nu_M}
       =\frac{2^{-t}\sqrt{D_FR_3}}{(2\pi)^d}L_F(1,\eta_A).
 \tag{HT4}
```

HT4 is conditional only on that geometric normalizer identification;
HT1–HT3 do not require MP. It is a class count divided by a
rotation/reversal multiplicity, not a Tamagawa-mass convention.
All local compact factors were fixed before taking the quotient.

## 3. Quantitative scope and actual sources read

HT3–HT4 retain $`L_F(1,\eta_A)`$. A lower estimate
$`\exp(-o(d))`$ for that value, or another precise degree-uniform
lower envelope, has not been established here. Small-prime sparsity
proves the saved upper bounds at $`1+\epsilon`$; it does not
reverse their direction or remove possible near-one zeros. A lower
bound stated only in a fixed degree, or for normal CM fields, cannot
be silently applied to these varying, possibly nonnormal trace
fields. The CM class formula alone is not a quantitative packet-size
estimate.

The author read [Hung–Yu, arXiv:2307.11440v1](https://arxiv.org/pdf/2307.11440v1),
header 21 July 2023 and body 24 July 2023: equation (1.2),
Corollary 1.2, the exact Section 2 class definitions, Proposition 2.3
and its diagram proof, Theorem 2.6 and its complete proof (printed
8–9), and the Section 4.1 local norm index. The author also read
[Louboutin, *Acta Arith.* 121.3 (2006)](https://www.impan.pl/shop/publication/transaction/download/product/82761),
equation (21), printed 209. The statements of its Theorems 18, 28
and 31 were screened: they carry abelian/normal hypotheses or a
normal-closure cost, and none is imported as the missing
uniform lower bound.

The coordinating and tensor reviewers independently read the
complete HT1–HT4 draft and those actual class-formula primary
passages and passed at SHA-256
`f7c520f912cffc119e3f3852b7e1122f406c27fb97ac66355bbcce3e04def8cb`.
All displayed arithmetic identities are derived above. The author,
coordinating reviewer and tensor reviewer each read the complete
saved proof; its five local proof targets and scoped Markdown,
control-byte, EOF and whitespace checks passed. No numerical test,
degree-uniform lower value theorem or Lean formalization is claimed.
