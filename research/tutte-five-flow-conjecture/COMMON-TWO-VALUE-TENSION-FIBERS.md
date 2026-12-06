# A common two-value tension fiber forced by the critical cover

**Reviewed partial research, December 1, 2026.** This uses the actual
original critical flow cover. For every common sign choice, the five
prescribed-gradient fibers have equal signed counts. At least one choice
has a nonzero common count. This retains more coefficient information
than the saved separate three-value potential conclusion. Section 4 proves
that universal equality is equivalent to absence of a
nowhere-zero flow, even for one fixed root and magnitude assignment.
It does not establish an original-source exclusion or bound its order.

## 1. Actual source and the common box

Retain the original connected bridgeless graph and its private flows
from [the critical-cover proof](CRITICAL-COVERS.md#the-critical-central-and-affine-covers).
Thus the cycle space $`C=\ker B`$ over $`\mathbb F_5`$ has coordinate
forms $`\ell_g`$, every circulation has a zero, and for each edge $`e`$
there is $`f_e\in C`$ zero exactly at $`e`$. Here $`B`$ has head
entry $`+1`$ and tail entry $`-1`$. All statements concern this original
source; no list rescaling or original allocation minimum is transferred.

Fix arbitrary $`x_g\in\mathbb F_5^*`$, a root edge $`e`$, and a
vertex $`v_*`$. A sign choice $`\varepsilon_g\in\{1,-1\}`$ for
$`g\ne e`$ determines, for each $`t\in\mathbb F_5`$, the finite set

```math
\begin{split}
\mathcal T_t(\varepsilon,x)=\{\varphi:V(G)\to\mathbb F_5:
\ &\varphi(v_*)=0,\quad (B^{\mathsf T}\varphi)_e=t x_e,
 \\ &(B^{\mathsf T}\varphi)_g\in\{0,\varepsilon_gx_g\}
       \text{ for every }g\ne e\}.
\end{split}                                                        \tag{TF1}
```

For such a potential let $`s(\varphi)`$ count its nonzero gradients
on $`E(G)\setminus\{e\}`$. The theorem is the simultaneous assertion

```math
\begin{gathered}
\text{For every }\varepsilon\text{ there is }c_\varepsilon\in\mathbb Z
\text{ such that}\quad
\sum_{\varphi\in\mathcal T_t(\varepsilon,x)}(-1)^{s(\varphi)}
 =c_\varepsilon\quad(t\in\mathbb F_5),
\\ \text{and }c_\varepsilon\ne0\text{ for at least one }\varepsilon.
\end{gathered}                                                       \tag{TF2}
```

For a choice with nonzero count, every one of the five fibers is
nonempty. The signs are fixed across all five prescribed gradients.
For other common sign choices the five counts may all vanish.

## 2. Proof retaining the full coefficient orbit

Work in $`\mathbb Z[C^*]`$, embedded in $`\mathbb C[C^*]`$, with
$`X^aX^b=X^{a+b}`$. Put $`a_g=x_g\ell_g`$ and

```math
A=\prod_{g\ne e}(1-X^{a_g})=\sum_{z\in C^*}A_zX^z.                \tag{TF3}
```

Evaluation at the actual private flow $`f_e`$ sends every factor to
$`1-\zeta^{a_g(f_e)}\ne0`$, where $`\zeta`$ is a primitive fifth
root of unity. Thus $`A\ne0`$. The full product evaluates to zero at
every circulation, because every circulation has a zero coordinate.
Finite Fourier inversion gives

```math
(1-X^{a_e})A=0,\qquad A_z=A_{z-a_e}\quad(z\in C^*).                \tag{TF4}
```

First fix an arbitrary sign choice $`\varepsilon`$. Put
$`s^0_g=(1-\varepsilon_g)/2\in\{0,1\}`$ and
$`z_0=\sum_{g\ne e}s^0_ga_g`$. For every binary vector $`b`$ there
is a unique binary $`s`$ with

```math
s_g-s^0_g=\varepsilon_g b_g.
```

Its exponent is $`z_0-t a_e`$ precisely when the vector

```math
w_e=t x_e,\qquad w_g=\varepsilon_g x_g b_g\quad(g\ne e)
```

satisfies $`\sum_gw_g\ell_g=0`$. This is precisely
$`w\in C^\perp=\mathop{\mathrm{im}}B^{\mathsf T}`$. Connectivity of
$`G`$ makes its potential unique after imposing $`\varphi(v_*)=0`$.
We have therefore obtained a bijection between these subset terms and
$`\mathcal T_t(\varepsilon,x)`$, retaining all coefficients rather
than merely selecting one term from each fiber.

The parity identity $`|s|\equiv|s^0|+|b|\pmod2`$ now gives

```math
\sum_{\varphi\in\mathcal T_t(\varepsilon,x)}(-1)^{s(\varphi)}
 =(-1)^{|s^0|}A_{z_0-t a_e}
 =(-1)^{|s^0|}A_{z_0}=c_\varepsilon.                               \tag{TF5}
```

This proves equality of the five counts for every sign choice. To
obtain a nonzero common count, choose an exponent $`z_0`$ with
$`A_{z_0}\ne0`$ and one subset term $`s^0`$ contributing to it.
Then choose $`\varepsilon_g=1-2s^0_g`$ in the same calculation.
This proves all of TF2. The argument retains every physical edge, the
same magnitude assignment, and the actual private witness used to prove
nonvanishing. It uses no independently selectable copies or edgewise
rescaling of a flow.

## 3. What an exclusion must still prove

For a fixed magnitude assignment and root edge, it would suffice to
exhibit one common sign choice whose five signed counts differ. It would
also suffice to prove that every sign choice has a zero count in at
least one fiber. The first test contradicts universal equality; the
second excludes a nonzero common count. Existence of a magnitude
assignment passing either exclusion test is not proved.
The earlier [automatic versatility construction](CRITICAL-COVERS.md#versatility-is-automatic-in-the-high-girth-critical-class)
only supplies separate potentials with gradients in
$`\{0,x_g,-x_g\}`$. It does not supply TF1 with common signs or TF2.

Even simultaneous nonemptiness alone can be automatic. Suppose all
$`x_g=x\ne0`$ and $`e=uv`$, and the distance from $`u`$ to $`v`$ in
$`G-e`$ is at least four. Orient each edge of $`G-e`$ from smaller
to larger distance from $`u`$, choosing either orientation at a tie.
The five integer distance truncations

```math
\varphi_t(w)=x\min\{\mathop{\mathrm{dist}}_{G-e}(u,w),t\},
\qquad t=0,1,2,3,4,
```

reduced modulo five have gradients zero or $`x`$ in that common
orientation and give gradient $`tx`$ on $`u\to v`$. Subtracting the
value at $`v_*`$ supplies the normalization in TF1. Every edge changes
distance by at most one, which proves each asserted gradient bound.
Thus constant magnitudes cannot exclude the source merely by empty
fibers; its girth already supplies the required distance.

Signed cancellation remains genuine additional information. On a
cycle of length at least five, the preceding construction gives five
nonempty fibers, but no sign choice has a nonzero common signed count.
Its cycle space has
dimension one and $`a_e\ne0`$, so the orbit of any exponent under
$`a_e`$ is the whole dual space. The subset-to-potential first equality
in TF5 holds without any cover assumption: for an arbitrary sign choice
use $`s^0_g=(1-\varepsilon_g)/2`$ as above. A nonzero common fiber
count would therefore force all five coefficients of the partial
product to be one nonzero integer. Their sum is zero, obtained by
evaluation at the zero circulation, which
is impossible. This is only a separation of the two criteria; the
cycle is not an asserted original cubic critical source.

The original core-order problem remains open. No claim of a new
minimum-cover rank bound, a positive measure on these signed fibers,
or a favorable original-source move is made.

## 4. The reverse implication and exact logical scope

The subset-to-potential identity also identifies precisely how much
information TF2 contains. Temporarily assume only that $`G`$ is
connected, and fix ONE root $`e`$ and ONE assignment
$`x_g\in\mathbb F_5^*`$. Define $`A`$ by TF3 and the potential
fibers by TF1, without assuming absence or private witnesses. Then

```math
\boxed{G\text{ has no nowhere-zero }\mathbb F_5\text{-flow}
\quad\Longleftrightarrow\quad
\text{the five signed counts are equal for every }\varepsilon.}
\tag{TF6}
```

The forward implication is the proof of TF4--TF5; it does not use
$`A\ne0`$. For the reverse implication, the unconditional first
equality in TF5 gives, for EVERY binary $`s^0`$,

```math
 A_{z_0-t a_e}=A_{z_0}\quad(t\in\mathbb F_5),\qquad
 z_0=\sum_{g\ne e}s^0_ga_g.
```

Every exponent $`z`$ with $`A_z\ne0`$ is represented by at least
one subset term $`s^0`$ in the expansion of $`A`$. Its entire
$`a_e`$-orbit therefore has the same nonzero coefficient. An orbit
not meeting this support has every coefficient zero. Consequently
$`A_z=A_{z-a_e}`$ for ALL $`z\in C^*`$, not just the subset
exponents, and $`(1-X^{a_e})A=0`$. Evaluation at a circulation
$`f\in C`$ now gives

```math
 0=\prod_g(1-\zeta^{x_g\ell_g(f)}).
```

Since every $`x_g`$ is nonzero, at least one coordinate of $`f`$
is zero. This proves TF6. In particular neither varying the root nor
varying the magnitudes is needed for this equivalence.

Under the equivalent conditions in TF6, there is a nonzero common
signed count for at least one sign choice if and only if $`A\ne0`$.
One direction follows immediately from the unconditional TF5 identity;
the other follows by choosing a subset term at a nonzero coefficient,
as in Section 2. Finite Fourier inversion also gives

```math
\begin{split}
 A\ne0
 &\quad\Longleftrightarrow\quad
 \exists f\in C:\ \ell_g(f)\ne0\text{ for every }g\ne e
 \\ &\quad\Longleftrightarrow\quad
 \exists f\in C\text{ zero exactly at }e,
 \qquad\text{under TF6}.                                      \tag{TF7}
\end{split}
```

The final implication uses absence to force $`\ell_e(f)=0`$.
Thus universal equality together with the existential nonzero common
count is exactly absence plus a private witness at the chosen root.
The common-box formula is an exact reformulation of those source
conditions; it is not by itself an additional core exclusion. A useful
next step must exploit the original graph structure to violate one of
these equivalent conditions or obtain a quantitative consequence not
already implied by them. No such further consequence is proved here.

## Review status

The author and the independent three-flow reviewer read the entire
underlying proof at SHA-256 f21325673527653c46b27a2ec5b8cfaf0efaab7bc87d94f1576da42574be017c
and reopened the actual critical-cover source, its group-algebra
calculation and the full automatic-versatility construction. The
reviewer also checked the universal sign-choice strengthening and the
unconditional subset identity used in the cycle example. The author and
that reviewer then read the complete saved proof and navigation at
SHA-256 f9e79244d9b7a2b792a663d252858f880416f1e7329dbe96ab9db3ae57a81114.
Scoped Markdown, repair idempotence, both dependency targets, incoming
navigation and local Pandoc/MathML conversion passed. The coordinating reader checked the full saved proof, including the signs in TF5 and the cycle example.
The proof extends the coefficient orbit used in the cited cover method;
that underlying method is not claimed as new. No numerical, formal or
hosted-render verification is claimed.

The author and the independent three-flow reviewer read the complete added
Section 4, its lead and scope changes at SHA-256
fd0608f79205c7bcdf6fa32b2d2806b687da455d4c3ab8d71d56737c9080f69e.
Both rechecked the unconditional TF5 identity, the supported-orbit argument
and the exact private-witness equivalence. The preceding review receipts
refer to Sections 1--3. No further quantitative exclusion is claimed.
