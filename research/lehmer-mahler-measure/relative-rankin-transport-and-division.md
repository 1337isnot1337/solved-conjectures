# Character transport and the actual unramified-binary division factors

**Reviewed research, 2026-12-01.** This continues
[GS](compatible-theta-rankin-realization.md),
[KS](split-quaternion-rankin-section.md) and
[UF](common-different-rankin-factor.md) for the literal rank-six
product. First it removes the absolute different from a local
paired integral at every finite place. Then it evaluates the
relative integral when $`B=(-3,-1)_F`$ is division and the actual
binary parameter is unramified. Other ramified factors and a
global lower product norm remain separate.

## 1. The same character transport for both actual Schwartz functions

Let $`k=F_v`$, with $`O,\pi,q`$ as usual.
Write $`\psi(x)=\psi_0(d_0x)`$, where $`\psi_0`$ has conductor
$`O`$ and $`v(d_0)=t\ge0`$. Put
$`b=\mathop{\mathrm{diag}}(d_0^{-1},1)`$ and $`T(g)=b^{-1}gb`$.
For either actual even-dimensional norm space $`V=E_v`$ or
$`V=B_v`$, use its signed discriminant character $`\chi_V`$
and self-dual polar measure. On the same Schwartz functions,

```math
\omega_\psi(g)=\omega_{\psi_0}(Tg),\qquad
g\in\mathop{\mathrm{SL}}_2(k).
\tag{RT1}
```

The Fourier measure changes by $`|d_0|^{\dim V/2}`$ and its
Weil constant by $`\chi_V(d_0)`$.
Upper unipotents become $`n(d_0x)`$; diagonals commute with $`b`$.
For $`w=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$,
$`T(w)=m(d_0)w`$, whose action is

```math
\chi_V(d_0)|d_0|^{\dim V/2}\gamma_{\psi_0}
\int_V\phi(y)\psi_0(d_0B(x,y))\,dy_{\psi_0}.
```

This is precisely the $`\psi`$ Fourier action. The generators
prove RT1. These are Popa Section 2.1 conventions, with the
displayed dimension-dependent measure. For quaternion norms
$`\chi_V=1`$ and the Fourier constant is one when split,
minus one when division.

For general $`g`$, $`(Tg)_1=T(g_1)`$ and determinants agree.
The binary similitude operator $`L(u)`$ is independent of
the additive character. With the same character, cutoff
and torus Haar, RT1 therefore gives

```math
W_{\rho,\psi}(g)=W_{\rho,\psi_0}(Tg),\qquad
f_{B,\psi}(1,g)=f_{B,\psi_0}(1,Tg).
\tag{RT2}
```

The first identity holds on the norm-determinant domain and
its zero extension. The second uses the actual point-one
section $`[\omega(g_1)\phi_B](0)|\det g|^{-1}`$.
Relative ramification and residue characteristic two are allowed;
no newvector substitution occurs.

For the other representation define

```math
W_{\Pi,\psi_0}(g)=W_{\Pi,\psi}(bgb^{-1}).
\tag{RT3}
```

Its character is $`\psi_0`$. If
$`W_{\Pi,\psi}(g)=\ell_\psi(\Pi(g)v)`$, take
$`\ell_0=\ell_\psi\circ\Pi(b)`$ and $`v_0=\Pi(b^{-1})v`$.
Then RT3 is $`\ell_0(\Pi(g)v_0)`$ in the same representation.
The vector change is isometric in a unitary model and preserves
the actual unit-index value, without normalizing it.

## 2. The exact quotient-Haar factor at all finite places

Use $`\mu_0`$ on $`ZN\backslash\mathrm{GL}_2(k)`$ from compact
group mass one, central-unit mass one and $`N(O)`$ mass one.
Its Iwasawa formula is $`|y|^{-1}d^\times y\,dk`$ with unit
and compact masses one. Conjugation preserves group and center
Haar and sends $`n(x)`$ to $`n(d_0x)`$. UF4 gives

```math
\int_{ZN\backslash G}F(Tg)\,d\mu_0(g)
 =q^{-t}\int_{ZN\backslash G}F(g)\,d\mu_0(g).
```

Applying this to both transported inputs and the section yields

```math
\begin{aligned}
I_\psi(\mu_0)&=q^{-t}I_{\psi_0}(\mu_0),
\\ I_\psi(\mu)&=\int_{ZN\backslash G}
\overline{W_{\Pi,\psi}(g)}W_{\rho,\psi}(g)
f_{B,\psi}(1,g)\,d\mu(g).
\end{aligned}
\tag{RT4}
```

The right side uses exactly the transported vectors with their
original unit-index scalars, not an auxiliary compact mean.

Self-dual $`N`$ measure for $`\psi`$ gives $`O`$ mass
$`q^{-t/2}`$. Keeping the group and center measures fixed gives

```math
I_\psi(\mu_\psi)=q^{-t/2}I_{\psi_0}(\mu_0).
\tag{RT5}
```

For actual quotient Haar $`c_v\mu_0`$, the factor is instead
$`c_vq^{-t}`$. These conventions must not be multiplied together.
The finitely tempered inputs below converge absolutely at the
unitary Rankin point one. More generally transport is valid
in a convergence half-plane and then by continuation.

These identities are local. The adele $`b`$ need not be rational.
They do not compare the global determinant-one and full norms
or change the DP twist sum.

## 3. The literal division-quaternion compact section

For the chosen $`B_0`$, division requires $`v\mid3`$ and
$`[k:\mathbb Q_3]`$ odd, by multiplication of the local invariant.
Thus the residue characteristic is odd, $`q\equiv3\pmod4`$
and $`2O_B=O_B`$. Work after transport with unramified $`\psi_0`$.

Let $`U/k`$ be unramified quadratic. A maximal order has

```math
O_B=O_U\oplus O_Uj,\qquad j^2=\pi,\qquad jx=\bar xj,\qquad
Q(x+yj)=N_U(x)-\pi N_U(y).
```

A unit multiple of $`\pi`$ changes none of the integrals below.
The two norm planes have polar exponents $`(0,0)`$ and $`(1,1)`$,
so $`\mathop{\mathrm{vol}}O_B=q^{-1}`$.
Popa Lemma 2.1.3 gives $`\gamma_B=-1`$.
For $`K=\mathrm{GL}_2(O)`$ and its standard Iwahori $`I`$,

```math
f_D(k):=[\omega_{\psi_0}(k_1)1_{O_B}](0)
 =-q^{-1}1_K(k)+(1+q^{-1})1_I(k).
\tag{DV1}
```

Here is the direct computation. With probability measure on $`O_U`$,
for a unit $`u`$ and $`r\ge1`$,

```math
\int_{O_U}\psi_0(\pi^{-r}uN_Ux)\,dx=(-1)^rq^{-r}.
```

At depth one the finite-field norm Gauss sum is $`-q`$.
At greater depth summing the last residue digit forces divisibility
by $`\pi`$, giving $`q^{-2}`$ times the depth-$`r-2`$ integral.
At nonpositive depth the value is one.
If $`v(c(k))=0`$, the Weil integral at zero is
$`\gamma_B\mathop{\mathrm{vol}}O_B=-q^{-1}`$.
If $`v(c(k))=\ell\ge1`$, the lower-right entry is a unit,
and the two depths are $`\ell,\ell-1`$. Their product
$`-q^{-2\ell+1}`$ times $`-q^{2\ell-1}`$ gives one.
Upper-triangular elements give one directly.
Passage to $`k_1`$ only changes bottom-row units.

Since $`\mathop{\mathrm{vol}}I=1/(q+1)`$, every unitary compact
representation has

```math
\int_K f_D(k)\Pi(k)\,dk=q^{-1}(P_I-P_K).
\tag{DV2}
```

This operator is positive semidefinite, killing constants.
It does not alone make a cross-Whittaker functional positive.

## 4. Why the actual binary parameter has trace zero here

Assume $`\rho=\mathop{\mathrm{AI}}_E\psi_c`$ is unramified and
the literal binary seed is its good unit-lattice vector.
This holds outside the relative discriminant, ambient-character
conductor and finite cutoffs.
Its D4 determinant is $`\delta=\chi_{-1,k}`$.
Because $`q\equiv3\pmod4`$, $`\delta`$ is unramified with
$`\delta(\pi)=-1`$. Every determinant-minus-one D4 element is
a reflection, so the actual spherical binary parameters are

```math
c=1,\qquad e=-1,\qquad c+e=0,\qquad ce=-1.
\tag{DV3}
```

The literal unit-torus integral gives $`W_\rho(1)=1`$;
$`1/(h_EL)`$ stays global. Trace zero is source-specific,
not implied by determinant alone for arbitrary representations.

The compact section is a point mass minus its mean on $`K/I`$.
Its span is the finite Steinberg representation of
$`\mathrm{GL}_2(\mathbb F_q)`$.
The binary vector is spherical, so the actual product has this
finite type or its zero image. Its nonzero projections supply

```math
P_Iv=v,\qquad P_Kv=0.
\tag{DV4}
```

An irreducible generic $`\mathrm{GL}_2(k)`$ representation with
Iwahori invariants is an unramified principal series or an
unramified twist of Steinberg. Indeed
[Casselman Proposition 2.6](https://www.numdam.org/item/CM_1980__40_3_387_0.pdf)
embeds it in an unramified principal series, and rank-one
reducibility leaves these two generic cases. A character is
not generic. The actual source is finite tempered by QB/GS.

## 5. The unramified Pi calculation on its actual Steinberg line

Let $`\Pi`$ first be unramified tempered, with parameters
$`\alpha,\beta`$ of modulus one and $`\alpha\beta=-1`$.
Choose a unit spherical vector and scale the Whittaker functional
so $`W_0(1)=1`$. Put

```math
v'=\Pi(\mathop{\mathrm{diag}}(\pi^{-1},1))v_0,\qquad
m=\frac{\sqrt q}{q+1}(\alpha^{-1}+\beta^{-1}),\qquad
v_1=v'-mv_0.
\tag{DV5}
```

The $`q+1`$ double-coset representatives and Hecke eigenvalue
$`\sqrt q(\alpha+\beta)`$, followed by inversion, give the
matrix coefficient $`m`$. Thus $`P_Kv'=mv_0`$.
The vector $`v'`$ is Iwahori-fixed. Its Whittaker value at one
is zero, whereas that of $`v_0`$ is one, so they are independent.
Consequently $`v_1`$ spans DV4 and $`W_{v_1}(1)=-m`$.

Write $`A=\bar\alpha`$, $`B=\bar\beta`$,
$`h_n(x,y)=\sum_{j=0}^nx^jy^{n-j}`$ and $`h_{-1}=0`$.
The spherical formula is
$`W_0(i(\pi^n))=q^{-n/2}h_n(\alpha,\beta)`$ for $`n\ge0`$,
and zero otherwise. Put $`L_v=L_k(1,\Pi^\vee\times\rho)`$.
The two absolutely convergent sums are

```math
\begin{aligned}
S_0&=\int_{k^\times}\overline{W_0(i(y))}W_\rho(i(y))\,d^\times y
 =(1-q^{-2})L_v,
\\ S'&=\int_{k^\times}\overline{W_{v'}(i(y))}W_\rho(i(y))\,d^\times y
 \\ &=q^{-1/2}\bigl[(c+e)-ce(A+B)q^{-1}\bigr]L_v.
\end{aligned}
\tag{DV6}
```

For the second use the recurrence identity

```math
\sum_{n\ge0}h_n(A,B)h_{n+1}(c,e)X^n
 =\frac{(c+e)-ce(A+B)X}
 {(1-AcX)(1-AeX)(1-BcX)(1-BeX)}.
```

It follows from the two degree-two recurrences or geometric
series, with coincident parameters by continuity.
The shift supplies $`q^{-1/2}`$, and $`ABce=1`$ gives the first
identity as in UF6.

Let $`I_D(v)`$ use the actual compact section and quotient $`\mu_0`$.
The factor $`f_D(i(y)k)=|y|f_D(k)`$ cancels the quotient modulus.
DV2–4 give

```math
I_D(v_1)=q^{-1}(S'-\bar mS_0)
 =q^{-3/2}\bigl[(c+e)-ce(A+B)\bigr]L_v,
```

using $`\bar m=\sqrt q\,ce(A+B)/(q+1)`$.
The actual trace-zero identity now gives

```math
I_D(v)=\frac{q+1}{q^2}L_k(1,\Pi^\vee\times\rho)
                  \overline{W_v(1)},\qquad
v\in\Pi^I,\quad P_Kv=0.
\tag{DV7}
```

Indeed $`\overline{W_{v_1}(1)}=\sqrt q(A+B)/(q+1)`$.
If $`A+B=0`$, both sides vanish; no division by that quantity
was used. Conjugate linearity handles every vector on the line.
For general $`\rho`$, the extra $`c+e`$ term would remain.

## 6. The special series and exact remaining scope

If $`\Pi=\xi\mathrm{St}`$ with $`\xi`$ unramified unitary,
its Iwahori line is one-dimensional and has no spherical vector.
Normalize its newform by value one. Its diagonal formula
$`W_{\rm new}(i(\pi^n))=\xi(\pi)^nq^{-n}`$ for $`n\ge0`$
and the spherical binary formula give

```math
\int_{k^\times}\overline{W_{\rm new}(i(y))}
 W_\rho(i(y))\,d^\times y=L_k(1,\Pi^\vee\times\rho).
```

This is also Popa Lemma 4.2.1 with one principal-series input.
DV2 proves

```math
I_D(v)=q^{-1}L_k(1,\Pi^\vee\times\rho)\overline{W_v(1)}.
\tag{DV8}
```

For DP, use the actual conjugate Iwahori fixer at these places:
it fixes the product and its projections and has determinant
image $`O^\times`$. Permitted quadratic twists are then
unramified, preserve the center and unit-index value, so the
same calculation applies. The exact Fourier identity has no
new factor. If one uses the earlier smaller principal fixer,
its additional ramified twists are not covered by DV7–8.

The multiplier of $`L_v\overline{W_v(1)}`$ is positive between
$`q^{-1}`$ and $`q^{-1}(1+q^{-1})`$. It is not replaced by one
or by a subexponential error. RT4 or RT5 then returns to the
actual trace character with its stated Haar.
All division $`q^{-1}`$ factors and Fourier scalars remain.

The [coupled quadratic normalization](coupled-quadratic-source-normalization.md)
extends the covered places without changing the literal source.
Relative ramification, dyadic cutoffs, archimedean and global
probability normalization still require their paired calculation.
No overlap lower bound is asserted.

## Written-proof review

The author derived and read the complete RT1–5/DV1–8 draft at SHA-256
`ca5eb447bbe6e08b39d80dbe7716d83af70d06fce659d1d6967e361051ebce1b`.
The coordinating and five-flow researchers independently read
and passed the full proof. Both reopened Popa Section 2.1,
its Weil constants/scaling and Section 4.2.1 with Lemma 4.2.1.
The author and five-flow reviewer also read Casselman
Propositions 2.1–2.6 with their displayed proofs, printed
pp. 394–396. The coordinating review used that as a dependency,
without claiming a fresh Casselman source audit.
All source normalizations and the zero-unit-coefficient case
were checked. No later restricted test-vector theorem is imported.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
