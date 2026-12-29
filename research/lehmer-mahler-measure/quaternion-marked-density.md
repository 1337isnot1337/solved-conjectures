# Literal marked density for the rank-six quaternion source

**Reviewed partial research, December 1, 2026.** For the fixed quaternion
algebra $`B_0=(-3,-1)_{\mathbb Q}`$, the actual marked compact of the
rank-six source admits an explicit volume bound. Combining it with the
proper auxiliary genus mass and the source baseline cancels every
quaternion discriminant factor. The
[separate actual orbit proof](quaternion-auxiliary-orbit-rank.md)
supplies its rank bound; the lower cyclic overlap remains unproved.

Choose $`B=B_0\otimes_{\mathbb Q}F`$ and retain the [actual rank-six source](quaternion-auxiliary-rallis-interface.md#1-exact-lattice-scales-and-the-full-holomorphic-adjoint)
$`W=N_E\perp\mathop{\rm Nrd}_B`$, its maximal quaternion order
$`\mathcal O_B`$, and

```math
\begin{gathered}
M=\mathcal O_E\perp\mathcal O_B,\qquad
G=SO(W),\qquad K_M=\mathop{\rm Stab}_G(\widehat M),
\\ V_G=\frac{2}{c_G\,\mathop{\rm vol}_G(K_M)},\qquad
R_E=N_{F/\mathbb Q}(\mathfrak d_{E/F}),\qquad
R_B=N_{F/\mathbb Q}(\mathop{\rm disc}_{\rm red}(B)).
\end{gathered}
```

The assertion concerns this actual compact, not the source fixer.
The quaternion algebra $`B_0`$ is ramified at $`3`$ and infinity.
Indeed, its odd-prime Hilbert symbol is trivial away from $`3`$,
and the symbol at $`3`$ is $`(-1/3)=-1`$. The dyadic odd-unit
formula has exponent

```math
\frac{-3-1}{2}\frac{-1-1}{2}=2,
```

so its dyadic symbol is $`+1`$. Both parameters are negative at
infinity. In particular $`B`$ splits at every dyadic place after
base change.

## 1. Actual local maximality and the exceptional enlargement

If $`B_v`$ splits, the norm on
$`\mathcal O_{B,v}=M_2(\mathcal O_v)`$ is two integral hyperbolic
planes. Hence $`M_v=H_{\mathcal O}^2\perp\mathcal O_{E,v}`$ is a
maximal norm lattice. This follows from GHY (6.5), including dyadic
ramified $`E_v`$. If $`E_v`$ splits and $`B_v`$ is division,
$`M_v=H_{\mathcal O}\perp\mathcal O_{B,v}`$ is likewise the
maximal lattice in GHY (6.5).

Suppose both $`B_v`$ is division and $`E_v`$ is an unramified field.
Such a place lies over $`3`$ and has odd residue characteristic.
The unique unramified quadratic order $`S=\mathcal O_{E,v}`$ gives

```math
\mathcal O_{B,v}=S+Sj,\qquad j^2=\varpi,\qquad
\mathop{\rm Nrd}=N_S\perp(-\varpi N_S).
```

The unit norm map $`S^*\to\mathcal O_v^*`$ is onto, so
$`N_S\perp N_S`$ is integrally isometric to $`N_S\perp(-N_S)`$.
Since two is a unit, the latter is two integral hyperbolic planes,
by the sum/difference coordinates and the unimodular trace pairing
on $`S`$. Thus $`M_v=H_{\mathcal O}^2\perp(-\varpi N_S)`$, again
the maximal lattice of GHY (6.5), with its scaled anisotropic
binary form.

The only remaining places have $`B_v`$ division and $`E_v`$ ramified;
they lie above $`3`$. The polar determinant valuation of $`M_v`$
is three: one from the tame quadratic field and two from the
quaternion order. A maximal integral norm lattice $`L_v`$ containing
$`M_v`$ exists. In this rank-six quadratic space GHY (6.3), (6.5)
gives a maximal lattice with determinant valuation one: the binary
scalar may be chosen a unit when $`E_v`$ is ramified. All maximal
lattices in the space are isometric. Therefore $`[L_v:M_v]=q_v`$, so

```math
\varpi L_v\subseteq M_v\subseteq L_v.\tag{QD1}
```

The kernel of reduction from $`\mathop{\rm Stab}(L_v)`$ to
$`GL(L_v/\varpi L_v)`$ preserves $`M_v`$: for $`x\in M_v`$,
$`(g-1)x\in\varpi L_v\subseteq M_v`$; apply the same argument
to $`g^{-1}`$. Its index is at most $`q_v^{36}`$. This inclusion,
rather than an unproved nesting of the two full stabilizers, gives

```math
\mathop{\rm vol}_G(\mathop{\rm Stab}(M_v))
\ge q_v^{-36}\mathop{\rm vol}_G(\mathop{\rm Stab}(L_v)).\tag{QD2}
```

Only simultaneous $`E/B`$ ramification enters this loss. Its product
is at most $`R_E^{36}`$. The chosen maximal lattices patch adelically.

The primary source is Gan–Hanke–Yu,
[*On an exact mass formula of Shimura*](https://web.math.princeton.edu/~jonhanke/Web-02/Mass-Formula-of-Shimura/shimura-mass.pdf),
Duke Mathematical Journal 107 (2001), Section 6, equations (6.2)–(6.5),
Table 3 and the accompanying maximal-parahoric statement, printed
114–115. The actual source was read in the draft review; the local
classification is invoked, not independently reproved.

## 2. The finite spinor image cancels the real cover factor

Let $`p:\widetilde G=\mathop{\mathrm{Spin}}(W)\to G`$. Give their
Tamagawa measures rational top forms related by pullback, as in the
[complete JV measure comparison](marked-spin-density.md#1-global-measures-and-the-principal-component).
The group $`\widetilde G`$ is absolutely almost simple of type
$`D_3`$ and has a noncompact real factor, so strong approximation
away from infinity applies. Put $`\widetilde K_M=p^{-1}(K_M)`$.

The same [finite-spinor measure calculation JV1–JV7](marked-spin-density.md#3-the-finite-spinor-factor)
in dimension fifteen gives

```math
\frac{V_G}{V_{\widetilde G}(\widetilde K_M)}
=\frac{2^d}{\prod_{v<\infty}(t_v/2)},\tag{QD3}
```

where $`t_v`$ is the size of the actual spinor image of $`K_{M,v}`$.
Here $`V_{\widetilde G}`$ denotes the physical volume of the image
of the corresponding rational Spin lattice in $`SO^+(5,1)`$.
Both Tamagawa values remain $`\tau(\widetilde G)=1`$ and
$`\tau(G)=2`$; the rational Spin kernel has size two, and the real
covering has two sheets at each of the $`d`$ real places.

Reduced norms of $`\mathcal O_{B,v}^*`$ surject onto
$`\mathcal O_v^*`$. In the split case use diagonal matrices; in
the division case use its unramified quadratic suborder. For each
unit norm $`a`$, choose $`x\in\mathcal O_{B,v}`$ with
$`\mathop{\rm Nrd}(x)=a`$ and use $`1\in\mathcal O_{B,v}`$
with norm one. Reflections in these two integral unit vectors
preserve $`M_v`$, even at two, because their reflection denominators
are units and the polar pairing is integral. Their product has
determinant one and spinor norm $`a`$. Thus

```math
\begin{gathered}
t_v\ge u_v=|\mathcal O_v^*/\mathcal O_v^{*2}|,\qquad
\prod_{v<\infty}(u_v/2)=2^d,
\\ V_G\le V_{\widetilde G}(\widetilde K_M).
\end{gathered}\tag{QD4}
```

No class number, finite component count or absolute different
factor has been dropped.

## 3. Maximal-lattice local factors and the global volume

For the maximal lattices in Section 1, the inverse images of their
$`SO`$ stabilizers in Spin are maximal parahoric subgroups: the
central isogeny identifies the buildings, and a simply connected
group's vertex stabilizer is its parahoric. At a disconnected
$`SO`$ stabilizer, its connected reductive quotient has index at
most two in the full reductive quotient listed by GHY. The central
cover does not change the orders of the connected reductive groups
over the finite field. Consequently the normalized Spin local
$`\lambda`$ is at most twice the GHY $`\lambda`$, with equality
one at every unramified hyperspecial place.

The normalizations agree as follows. GHY (2.12) is

```math
q^{N(\mathcal M)-N(\mathcal M_0)}
\frac{|\mathcal M_0(\mathbb F_q)|}{|\mathcal M(\mathbb F_q)|}.
```

The reference $`\mathcal M_0`$ and $`\mathcal M`$ in every row
here have equal absolute rank: three in the unramified rows,
two in the ramified row. Therefore
$`N(\mathcal M)-N(\mathcal M_0)`$ equals
$`(\dim\mathcal M-\dim\mathcal M_0)/2`$, exactly the normalized
factor in BE Section 2.7. Passing to the connected special fiber
doubles the factor only when the component group has order two.
Passing to its connected central isogenous Spin quotient preserves
dimension, root number and finite-field group order. This compares
the two explicit local formulas, rather than identifying the two
Haar measures without their normalizations.

For rank six, Table 3 gives the following $`SO`$ factors, with the
sign conventions of that table:

```math
\begin{array}{c|c}
\text{local case}&\lambda_v\\\hline
E_v\text{ split},\ w=-1&
\dfrac{(q^2-1)(q^3-1)}{2(q+1)}
\\ E_v\text{ unramified},\ w=-1&
\dfrac{(q^2+1)(q^3+1)}{2(q+1)}
\\ E_v\text{ unramified},\ w=+1&1
\\ E_v\text{ ramified}&1/2
\end{array}\tag{QD5}
```

The first two expressions are at most $`q^4`$ for $`q\ge2`$.
If $`B_v`$ splits and $`E_v`$ is unramified, the actual lattice
is hyperspecial, so its Spin factor is one. Thus the product of all
Spin factors is bounded by $`R_B^4\exp(o(d))`$: the extra bounded
factors occur only above three or at $`E`$-ramified places, whose
number is $`o(d)`$. The exceptional compact enlargement QD2
contributes at most $`R_E^{36}`$; the same index bound holds on
the inverse images in Spin.

Belolipetsky–Emery, [arXiv:1001.4670v2](https://arxiv.org/abs/1001.4670v2),
Section 2.1 equation (1), Section 2.6 equation (2) and Section 2.7
equation (4), give, for $`r=3`$,

```math
\begin{aligned}
V_{\widetilde G}(P)
={}&2\pi^3 D_F^{15/2}R_E^{5/2}
\left(\frac{3}{128\pi^9}\right)^d
\\ &\qquad\cdot
\zeta_F(2)\zeta_F(4)L_F(3,\eta_E)
\prod_v\lambda_v.
\end{aligned}\tag{QD6}
```

Here the splitting field of the quasi-split inner form is $`E`$ by
[H6.2](quaternion-auxiliary-rallis-interface.md#2-the-exact-character-and-rallis-range). The factor $`2\pi^3`$ converts their compact-dual Haar to
curvature-minus-one hyperbolic volume. The cover's central kernel
is already included by their Section 2.1 convention. A full
normalizer quotient is not taken. The named source passages were
actually read for the draft review.

Combining QD2 and QD4–QD6 with the saved
[relative-discriminant estimate](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss)
and [uniform Euler estimate](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth),
namely $`R_E=\exp(o(d))`$ and $`\zeta_F(s)=\exp(o(d))`$ for fixed
$`s>1`$, proves

```math
V_G\le2\pi^3D_F^{15/2}R_B^4
\left(\frac{3}{128\pi^9}\right)^d\exp(o(d)).\tag{QD7}
```

## 4. Mass and source cancellation, without the missing overlap

Use the [exact proper genus mass QM2–QM3](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus)
and [source baseline QP5](quaternion-auxiliary-rallis-interface.md#4-physical-norm-scalar-evaluation-and-the-source-scale),
keeping their actual source conventions. Since $`D_E=D_F^2R_E`$,
direct multiplication gives

```math
\frac{V_G}{m_H}N_*
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
\left(\frac{3C_H}{2048\pi^4}\right)^d\exp(o(d)).\tag{QD8}
```

In particular all $`R_B`$ powers cancel. This bounds the actual marked
density times the source baseline, divided by the actual mass-weighted
genus. It is not an estimate of the norm of the cyclic period-two form:
its minimum norm is $`N_*\mathcal E_{{\rm gen},\min}`$, and [QP15](quaternion-auxiliary-rallis-interface.md#13-the-actual-genus-period-source-and-its-inverse-energy)
only bounds $`\mathcal E_{{\rm gen},\min}`$ by
$`\exp(o(d))/\eta_{\rm gen}`$. Including the
[proved actual rank](quaternion-auxiliary-orbit-rank.md#7-the-exact-remaining-overlap-budget)
and [wider band](wide-elliptic-hilbert-band.md#4-the-same-coefficient-source-and-the-remaining-overlap-target)
leaves the sufficient condition
$`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$ along hypothetical
Salem sequences tending to one. No such lower bound or Salem gap
is asserted here.

## Written-proof review

The coordinating researcher wrote and read the full QD1–QD8 draft
at SHA-256
`411213898f266cb770cc5cf3ab5c545909a3ac92d42aa3139d6b31022fc8bca1`.
The independent five-flow reviewer read and passed that complete proof
and its named primary-source dependencies, including the connected-
parahoric comparison and the Haar conversion in QD6. The independent
tensor reviewer also read and passed the entire
QD proof, actual GHY Sections 2.6–2.12 and 6.1–6.5 with Table 3,
BE Sections 2.1, 2.6–2.7, and the JV/QP/QM dependencies.
The integrating three-flow researcher read the entire frozen draft and
checked the
faithful saved conversion; this is not a fresh independent audit of
all external volume theorems. The coordinating, five-flow and tensor
reviewers each read the complete saved proof and passed it; the tensor
reviewer also checked all nine local dependency targets. The integrator
read the full saved proof and checked scoped Markdown, idempotence,
controls, EOF, whitespace and those nine targets. No numerical test or
formal verification is claimed.
