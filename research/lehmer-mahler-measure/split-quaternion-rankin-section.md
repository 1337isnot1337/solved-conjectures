# The literal split-quaternion section and its positive compact operator

**Reviewed research, 2026-12-01.** This concerns the actual auxiliary
indicator $`1_{2O_B}`$ in the
[rank-six source](quaternion-auxiliary-rallis-interface.md).
It computes its local Eisenstein section at a split quaternion place,
including the absolute different, and gives an operator inequality
on an arbitrary coupled compact representation. It does not replace
a cross-Whittaker functional by a positive quadratic functional.

## 1. Additive and compact measures

Let $`k`$ be a nonarchimedean characteristic-zero local field,
$`O`$ its ring of integers, $`\pi`$ a uniformizer and $`q`$ its residue
cardinality. Normalize $`v(\pi)=1`$ and put $`e=v(2)`$.
The additive character $`\psi`$ has conductor
$`\pi^{-\delta}O`$, with $`\delta\ge0`$: it is trivial there and
nontrivial on $`\pi^{-\delta-1}O`$. Use the measure self-dual for
$`\psi`$ and the polar form of $`Q`$.

Identify $`B=M_2(k)`$, $`Q(X)=\det X`$, and put
$`\phi=1_{2M_2(O)}`$. The polar determinant is a unit, so

```math
\mathop{\mathrm{vol}}M_2(O)=q^{-2\delta},\qquad
\mathop{\mathrm{vol}}2M_2(O)=q^{-2\delta-4e},\qquad
a=\delta+2e.
\tag{KS1}
```

Take either $`K=\mathop{\mathrm{SL}}_2(O)`$ or
$`K=\mathop{\mathrm{GL}}_2(O)`$, with Haar probability.
In the latter case write $`g_1=\mathop{\mathrm{diag}}(1,\det(g)^{-1})g`$.
The literal rank-four Siegel–Weil section at point one restricts to

```math
f_a(k)=
\begin{cases}
(\omega_\psi(k)\phi)(0),&K=\mathop{\mathrm{SL}}_2(O),
\\ (\omega_\psi(k_1)\phi)(0),&K=\mathop{\mathrm{GL}}_2(O).
\end{cases}
\tag{KS2}
```

The determinant absolute value and discriminant character are one
on this compact. The honest even-dimensional Weil representation
has split-quaternion Fourier constant one for every $`\psi`$.

For conventions, Popa,
[*Central values of Rankin L-series over real quadratic fields*,
Compositio 142 (2006), Sections 2.1 and 2.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf),
gives the generators and section at $`s_0=n-1`$.
Here $`n=2`$. His integral (2.1.1) is written in the binary case;
the dimension-four dilation factor below is $`|c|^{-2}`$,
from the four-dimensional self-dual Fourier transform.
This proof treats the trace character and residue characteristic
two directly; it imports no dyadic extension of his later
Rankin test-vector formulas.

## 2. Exact evaluation of the section

For $`k=\left(\begin{smallmatrix}A&B\\c&d\end{smallmatrix}\right)`$
in $`\mathop{\mathrm{SL}}_2(O)`$, with $`c\ne0`$, the Weil formula gives

```math
f_a(k)=|c|^{-2}\int_{2M_2(O)}\psi\bigl(d\det(X)/c\bigr)\,dX.
```

With probability measure on each $`O`$ coordinate,

```math
\int_{O^2}\psi(txy)\,dx\,dy=q^{-\max(0,-v(t)-\delta)}.
```

Indeed the inner integral is the indicator of
$`tx\in\pi^{-\delta}O`$, whose $`x`$-measure is the displayed value.
Writing $`\det X=x_1x_4-x_2x_3`$ and $`X=2Y`$ therefore gives

```math
f_a(k)=q^{2v(c)-2a}\,
       q^{-2\max(0,v(c)-v(d)-a)}.
```

If $`v(c)>0`$, primitivity of the bottom row forces $`v(d)=0`$.
If $`v(c)=0`$, then $`v(d)\ge0`$ and the maximum is zero.
For $`c=0`$, the triangular generator gives one. Thus, with
$`v(0)=\infty`$,

```math
f_a(k)=q^{-2\max(a-v(c),0)}.
\tag{KS3}
```

For $`\mathop{\mathrm{GL}}_2(O)`$, passage to $`k_1`$ multiplies its
bottom row by a unit, so KS3 is unchanged. The actual section is
real and nonnegative.

## 3. Compact mass and subgroup projectors

For $`r\ge1`$ let $`I_r=\{k\in K:c(k)\in\pi^rO\}`$ and set
$`I_0=K`$. Reduction on primitive lines gives

```math
[K:I_r]=(q+1)q^{r-1},\qquad
\mathop{\mathrm{vol}}I_r=\frac{q^{1-r}}{q+1}.
\tag{KS4}
```

The projective line consists of $`q^r`$ lines normalized to
$`(x,1)`$ and $`q^{r-1}`$ remaining lines normalized to
$`(1,\pi y)`$. Both compact groups act transitively, and
$`I_r`$ stabilizes $`(1,0)`$.

The telescoping identity

```math
f_a=q^{-2a}1_K+
 (1-q^{-2})\sum_{r=1}^a q^{-2(a-r)}1_{I_r}
```

gives the exact mean

```math
\int_K f_a(k)\,dk=q^{-a}.
\tag{KS5}
```

This includes $`a=0`$, when $`f_0=1`$.
Let $`\Pi`$ be any unitary representation of $`K`$, and let
$`P_r`$ project orthogonally onto its $`I_r`$-fixed vectors.
Then

```math
T_a:=\int_K f_a(k)\Pi(k)\,dk
 =q^{-2a}P_0+
 (1-q^{-2})\sum_{r=1}^a
 q^{-2(a-r)}\mathop{\mathrm{vol}}(I_r)P_r.
```

The coefficients are positive, the ranges are nested, and their
sum is $`q^{-a}`$. For $`a\ge1`$, the coefficient of $`P_a`$
alone is $`(1-q^{-1})q^{-a}`$. Therefore

```math
(1-q^{-1})q^{-a}P_a\le T_a\le q^{-a}P_a.
\tag{KS6}
```

For $`a=0`$, $`T_0=P_0`$. No dimension factor or irreducibility
assumption occurs. On $`P_r\mathcal H\ominus P_{r-1}\mathcal H`$,
$`1\le r\le a`$, the eigenvalue is
$`q^{-a}-q^{-2a+r-1}`$; on $`P_0\mathcal H`$ it is $`q^{-a}`$.
Thus $`q^aT_a`$ has condition number at most
$`(1-q^{-1})^{-1}`$ on $`P_a\mathcal H`$, and vanishes on its
orthogonal complement.

## 4. The coupled Rankin input and the remaining direction

Apply KS6 to $`\Pi=\Pi_3\otimes\overline{\Pi_1}`$.
For smooth vectors put $`V=u_3\otimes\overline{u_1}`$.
At a fixed torus element $`y`$, the two Whittaker functionals
give a linear functional $`\ell_y`$ on the finite-dimensional
$`K`$-orbit of $`V`$. The compact integral is exactly

```math
\int_K f_a(k)W_3(yk)\overline{W_1(yk)}\,dk
 =\ell_y(T_aV).
\tag{KS7}
```

Both compact actions are retained. The remaining torus integral,
its Haar and its Rankin power must still enter any global unfolding.
The functional $`\ell_y`$ is not a positive quadratic functional.
KS6 therefore does not lower-bound the absolute value of KS7
or justify substituting the compact mean. Nor does it identify an
arbitrary vector with the actual cyclic theta source.

At odd split-quaternion places in the absolute different,
$`a=\delta`$. Tensoring KS6 gives on the joint fixed subspace

```math
D_S^{-1}\prod_{v\in S}(1-q_v^{-1})I
 \le\bigotimes_{v\in S}T_{\delta_v}
 \le D_S^{-1}I,\qquad
D_S=\prod_{v\in S}q_v^{\delta_v}.
\tag{KS8}
```

For the bounded-Mahler Salem families,
[NF7](mixed-genus-theta-kernel.md#4-the-exact-diagonal-compact-factors)
gives $`\sum_{v\in S}q_v^{-1}=o(d)`$, so the correction is
$`\exp(-o(d))`$. For odd $`q`$,
$`-\log(1-q^{-1})\le2/q`$. The factor $`D_S^{-1}`$ remains.
At dyadic places KS1–7 still hold with $`a=\delta+2v(2)`$;
the additional powers of two have not been discarded.

The [paired spherical calculation](common-different-rankin-factor.md)
and [relative division calculation](relative-rankin-transport-and-division.md)
keep these source interactions explicitly.
An actual positive global Rankin operator, a lower genus-product
norm and the target overlap remain unproved.

## Written-proof review

The author derived and read the complete KS1–8 draft at SHA-256
`33a6bc06f3680ce9cec479841858415553958e86bbd0eddc179eb5099a72ed51`.
The coordinating and five-flow researchers independently read and
passed the complete mathematical/dependency proof. Both reopened
NF7. The five-flow reviewer also read Popa Sections 2.1 and 2.4
at the actual generator, measure and section definitions; the
coordinating review used the direct derivation and saved Weil
conventions. The author read Popa Sections 2.1–2.4 and the
Section 4.1 SO unfolding. No later test-vector theorem or
paper-wide source audit is claimed.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
