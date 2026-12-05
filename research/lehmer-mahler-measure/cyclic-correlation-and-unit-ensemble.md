# The actual cyclic correlation and positive-unit auxiliary ensemble

**Reviewed research, 2026-12-01.** At an odd common-different
place, this note identifies the cyclic projection with an exact
simultaneous compact correlation of the binary and auxiliary
theta sections. It then classifies positive-unit rescalings of
the actual auxiliary genus theta. Only a subexponential number
of distinct rescalings remain, and each retains the stated
source and geometric upper costs.

The simultaneous correlation is not bounded below here. The
subsequent scalar evaluation Gram and the actual Rallis
operators remain present. The cycle statements use the Salem
signature.

## 1. The exact common-different compact model

Let $`O`$ be an odd-residue-characteristic local ring of integers,
with uniformizer $`\pi`$, residue cardinality $`q`$ and
$`\delta\ge1`$. For $`X=E,A`$, take a split or unramified
quadratic norm plane $`Q_X`$ over $`O`$. The finite quadratic
module is

```math
 D_X=(O/\pi^\delta)^2,\qquad
 q_X=\pi^{-\delta}Q_X\pmod O.
 \tag{CD1}
```

Use a primitive character at this denominator and the honest
odd-place finite Weil representations $`\rho_X`$. This is the
actual common-trace-different model when both relative norm
lattices are unimodular. A unit in the different generator
is absorbed into $`Q_X`$. Let $`e_X=e_0`$ be the unit zero
seed, and give $`K=SL_2(O)`$ probability Haar measure. Put

```math
 I=K_0(\pi^\delta),\qquad
 N=[K:I]=q^\delta+q^{\delta-1}.
 \tag{CD2}
```

Both seeds have trivial $`I`$ character. Upper unipotents
fix $`e_0`$, diagonal-unit characters are trivial because
the binary Gauss ratio under a unit rescaling is one, and
lower unipotents of depth $`\delta`$ act trivially. These
elements generate $`I`$.

Write $`\epsilon_X=1`$ for the split plane and $`-1`$ for
the unramified field plane. The zero coefficient, including
its phase, is

```math
 \langle\rho_X(g)e_X,e_X\rangle
  =\epsilon_X^{\delta-t}q^{-(\delta-t)},\qquad
 t=\min\{v(g_{21}),\delta\}.
 \tag{CD3}
```

Indeed the two projective charts are $`n(s)w`$ and
$`\bar n(z)`$, with $`z\in\pi O`$. On the first chart the
coefficient is $`\epsilon_X^\delta q^{-\delta}`$. On the
second it is the normalized binary Gauss sum for
$`-zQ_X`$. The residue norm count and two-level recursion
in [NF9](mixed-genus-theta-kernel.md#7-unit-norm-circles-over-every-odd-finite-local-ring)
give $`\epsilon_X^{\delta-v(z)}q^{-(\delta-v(z))}`$ until
$`v(z)\ge\delta`$, when the value is one. The trivial
$`I`$ character gives CD3 for every representative and
every $`g`$. Reversing the Fourier convention gives the
same real phase.

## 2. The tensor Gram and simultaneous correlation

Choose representatives $`k_j`$ of $`K/I`$, and set

```math
 v_j=\rho_E(k_j)e_E\otimes\rho_A(k_j)e_A,\qquad
 C=\mathop{\mathrm{span}}_jv_j.
 \tag{CD4}
```

Their Gram matrix $`M`$ is real symmetric with diagonal
one. A relative element with
$`h=\delta-\min\{v(c),\delta\}`$ has coefficient
$`(\epsilon_E\epsilon_A)^h q^{-2h}`$.

For a fixed projective point, the number of points at
distance $`h`$ is $`(q-1)q^{h-1}`$ for
$`1\le h<\delta`$, and $`q^\delta`$ for $`h=\delta`$.
The large chart has $`q^\delta`$ lower-left-unit
representatives; valuation $`t\ge1`$ in the small chart
has $`(q-1)q^{\delta-t-1}`$ representatives. Transitivity
gives these counts in every row. Consequently

```math
 \sum_{j\ne i}|M_{ij}|
 =\sum_{h=1}^{\delta-1}(q-1)q^{h-1}q^{-2h}+q^{-\delta}
 =q^{-1},
 \qquad
 (1-q^{-1})I\le M\le(1+q^{-1})I.
 \tag{CD5}
```

Thus the $`N`$ orbit columns are independent. This proves
the dimension of their span without asserting injectivity
on the whole tensor product.

Let $`H,\Theta`$ be complex-linear functionals on the two
finite Hilbert spaces, and put
$`d_j=H(\rho_E(k_j)e_E)\Theta(\rho_A(k_j)e_A)`$.
The squared dual norm of their tensor functional restricted
to $`C`$ is exactly $`d^*M^{-1}d`$. For an inner product
linear in the first slot, the Riesz coordinates are
conjugated; the real symmetric matrix $`M`$ gives this
same expression. Therefore

```math
 \frac{\sum_j|d_j|^2}{1+q^{-1}}
 \le\|(H\otimes\Theta)|_C\|^2
 \le\frac{\sum_j|d_j|^2}{1-q^{-1}}.
 \tag{CD6}
```

There is no division by $`N`$ in this unnormalized
synthesis Gram. Since the seeds are $`I`$-fixed,

```math
 \begin{aligned}
 \sum_j|d_j|^2
 &=N\int_K
       |H(\rho_E(k)e_E)|^2
       |\Theta(\rho_A(k)e_A)|^2\,dk,
 \\ \mathcal C_K(H,\Theta)
 &:=\int_K
       |H(\rho_E(k)e_E)|^2
       |\Theta(\rho_A(k)e_A)|^2\,dk.
 \end{aligned}
 \tag{CD7}
```

Using $`N/(1+q^{-1})=q^\delta`$ gives the exact comparison

```math
 q^\delta\mathcal C_K(H,\Theta)
 \le\|(H\otimes\Theta)|_C\|^2
 \le q^\delta\frac{q+1}{q-1}\mathcal C_K(H,\Theta).
 \tag{CD8}
```

The integral is a simultaneous correlation. It has not
been replaced by the product of two separate averages.

For a finite set $`S`$ of such places, the tensor orbit
Gram is the tensor product of the local matrices. Write
$`D_S=\prod_{v\in S}q_v^{\delta_v}`$. Multiplication gives

```math
 D_S\mathcal C_{K_S}(H,\Theta)
 \le\|(H\otimes\Theta)|_{C_S}\|^2
 \le D_S\prod_{v\in S}\frac{q_v+1}{q_v-1}
              \mathcal C_{K_S}(H,\Theta).
 \tag{CD9}
```

For the actual common-different set, the upper correction
is $`\exp(o_B(d))`$ by the
[NF7 different-support calculation](mixed-genus-theta-kernel.md#4-the-exact-diagonal-compact-factors).
The factor $`D_S`$ is retained.

CD9 also holds when the values have further finite
coefficient coordinates: apply it to every pair of
coordinates and sum. The integrand becomes the product
of the two partial-evaluation squared norms. Hence it
applies pointwise to the actual binary theta and auxiliary
genus section in their common evaluation-dual realization,
and can then be integrated in the original physical
Petersson measure.

This finite-dimensional identity introduces no new modular
average or physical measure. It leaves the
[actual scalar evaluation map and Gram](cyclic-riesz-energy-frame.md#1-the-actual-cyclic-invariant-source)
in place. Even at depth one, arbitrary vectors can have
disjoint analysis-amplitude supports, so CD5 alone cannot
supply a positive lower correlation. The remaining input
must concern the actual arithmetic sections.

## 3. Positive-unit rescaling preserves the source normalization

Return to the global Salem construction. Let
$`A=F(\sqrt{-3})`$, $`P=2O_A`$, and retain the literal
binary odd vector $`\Phi`$. Put $`U=O_F^{\times,+}`$.
For $`u\in U`$ define

```math
 Q_u(x,z)=N_{E/F}(x)+uN_{A/F}(z),\qquad
 \Psi_u=\phi_f\otimes1_{\widehat P},\qquad
 T_uf=f\otimes\Theta_{P,u}.
 \tag{UE1}
```

Here $`\Theta_{P,u}`$ is the full coset vector for
$`q_u(z)=uN_{A/F}(z)`$. Its zero component has constant
coefficient one. Every other point of $`P`$ has auxiliary
norm $`4uN(z/2)`$, a totally positive algebraic integer
with trace at least $`4d`$. Thus the
[AS7 index-one argument](maximal-order-auxiliary-source.md#3-literal-pullback-and-a-cyclic-period-two-source)
gives, for arbitrary cusp forms in the original binary type,

```math
 a_{T_uf}(\Phi\otimes e_0,1)=a_f(\Phi,1),\qquad
 T_u^*q_{\Psi_u}=q,\qquad
 q_{\Psi_u}\in\text{the actual cyclic source}.
 \tag{UE2}
```

Only total positivity of the binary index is used: a
contribution $`\xi+uN(z)=1`$ with $`z\ne0`$ would have
$`\mathop{\mathrm{Tr}}\xi>0`$ and auxiliary trace at least
$`4d`$. No integrality assumption on every cusp form's
binary indices is added. The original actual binary leading
coefficient remains $`2/L`$.

At infinity the coordinate change
$`z_j\mapsto\sqrt{u_j}\,z_j`$ has real determinant
$`\prod_j u_j=N_{F/\mathbb Q}(u)=1`$. The trace-polar
dual is $`u^{-1}P^\#=P^\#`$ as a lattice, since $`u`$
is an $`O_F`$-unit. The finite quadratic form is multiplied
by $`u`$ and is not silently identified with the old one.
The [AS3 positive Poisson identity](maximal-order-auxiliary-source.md#1-exact-lattice-covolume-and-a-positive-poisson-identity)
therefore gives the same full-vector lower constant, and
the finite self-dual mass is unchanged:

```math
 \begin{gathered}
 c_u=c_+=2^dD_F\sqrt{R_3},\qquad
 a_u=a_+=\frac1{4^dD_F\sqrt{R_3}\sqrt{D_E}M_{\mathfrak m}},
 \\ T_u^*T_u\ge c_+I.
 \end{gathered}
 \tag{UE3}
```

The real coordinate isometry preserves the normalized KM
integral. The physical Rallis prefactor stays
$`2\pi^{d-1}a_+`$, using the same physical Hilbert measure.
The actual finite type and Rallis operator may change;
their spectra are not asserted equal.

## 4. The exact genus sections and their equivalence

Let $`T_A=N_{A/F}^{-1}(1)`$,
$`K_A=\prod_{v<\infty}T_A(O_v)`$, and
$`C_A=T_A(F)\backslash T_A(\mathbb A_f)/K_A`$.
Write $`h_A=|C_A|`$ and $`w_A=|\mu(A)|`$.
These groups do not change on multiplying the norm by
$`u`$. For representatives $`t_i`$ define the probability
genus zero component

```math
 \theta_u(\tau)=\frac1{h_A}\sum_i
  \sum_{z\in A\cap t_i\widehat P}
         e^{2\pi i\mathop{\mathrm{Tr}}(uN_{A/F}(z)\tau)}.
```

It is exactly $`\theta_1(u\tau)`$. The
[literal GC1 unfolding](auxiliary-genus-theta-correlation.md#1-exact-coefficients-of-the-probability-genus-theta)
with the same local Haar masses gives

```math
 \theta_u(\tau)=1+\frac{w_A}{h_A}
 \sum_{\substack{\xi\in O_F,\ \xi\gg0
                 \\ \xi/u\in N_{A/F}(A^\times)}}
      a_A((\xi))e^{2\pi i\mathop{\mathrm{Tr}}(4\xi\tau)}.
 \tag{UE4}
```

The ideal count is unchanged because $`(\xi/u)=(\xi)`$.
Its split, inert and ramified factors are those in GC1.
The global norm condition is retained.

Define

```math
 G=U/\bigl(U\cap N_{A/F}(A^\times)\bigr),\qquad g=|G|.
 \tag{UE5}
```

Suppose $`u/v=N(a)`$ for $`a\in A^\times`$. At every
finite place choose $`b_v\in O_{A,v}^\times`$ with norm
$`u/v`$. At a field place $`a`$ itself has valuation zero.
At a split place the two unit coordinates $`(u/v,1)`$
give such an element. The finite unit idele $`b=(b_v)`$
therefore satisfies $`t=a/b\in T_A(\mathbb A_f)`$.

Multiplication by $`b`$ is an isometry of the finite
lattice with norm $`uN`$ to the one with norm $`vN`$,
preserves $`P`$, and gives a unitary discriminant-module
map. In the common finite-coordinate notation of MK1,

```math
       \Theta^{(u)}_{t_i,\gamma}
             =\Theta^{(v)}_{tt_i,b\gamma}.
 \tag{UE6}
```

To check it, substitute $`y=ax`$. The exponential becomes
$`vN(y)=uN(x)`$, and
$`(tt_i)^{-1}y=b\,t_i^{-1}x`$ gives the finite coset
$`b\gamma+P`$. At infinity multiplication by $`a`$
contains the required positive scaling and a norm-one
rotation. The $`K_A`$ average commutes with $`b`$,
and $`[t_i]\mapsto[tt_i]`$ permutes the classes.
Thus the full genus sections identify by this actual
unitary finite isometry; their zero components are
literally equal.

The element $`a`$ need not be an integral unit. Quotienting
only by norms of integral units would therefore overcount
the family. Conversely, if $`u/v`$ is not a global norm,
the coefficient at index $`4u`$ is $`w_A/h_A`$ in
$`\theta_u`$ and zero in $`\theta_v`$. Hence UE5
classifies the distinct scalar genus sections exactly.

## 5. Subexponential size and exact Fourier separation

Let $`S_A`$ be the finite ramified places of $`A/F`$,
and put $`t=|S_A|`$. Every unit is a norm at a split
or unramified finite place, and every positive real
number is a norm from $`\mathbb C`$. The cyclic Hasse
norm theorem gives an injection

```math
 G\hookrightarrow
 \prod_{v\in S_A}O_v^\times/N(O_{A,v}^\times),
 \qquad g\le2^t=\exp(o_B(d)).
 \tag{UE7}
```

Each nontrivial local quotient has order two. The last
equality uses $`S_A\subset\{v:v\mid3\}`$ and
[LF6](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification).
If $`t=0`$, the group is trivial. Reciprocity also restricts
the image to product-one sign vectors, giving
$`g\le2^{t-1}`$ when $`t\ge1`$; the weaker UE7 bound
already suffices for this accounting.

Choose one $`u_\gamma`$ for each $`\gamma\in G`$.
For a positive integral $`\xi`$, at most one class has
$`\xi/u_\gamma\in N(A^\times)`$. It exists precisely
when $`\xi\in U N(A^\times)`$. Thus the nonconstant
Fourier supports are pairwise disjoint, and

```math
 \theta_{\rm ens}
 =1+\frac{w_A}{g h_A}
  \sum_{\substack{\xi\in O_F,\ \xi\gg0
                  \\ \xi\in U N(A^\times)}}
    a_A((\xi))e^{2\pi i\mathop{\mathrm{Tr}}(4\xi\tau)}.
 \tag{UE8}
```

The subgroup $`U N(A^\times)`$ remains in the formula.
It has not been replaced by all positive ideal norms.

At fixed positive heights, horizontal probability integration
over $`F_{\mathbb R}/O_F`$ gives

```math
       \int_x\theta_{u_\gamma}\overline{\theta_{u_\lambda}}\,dx=1
       \qquad(\gamma\ne\lambda).
 \tag{UE9}
```

Absolute convergence justifies Fourier orthogonality.
For $`\chi\in\widehat G`$ put
$`\theta_\chi=g^{-1}\sum_\gamma
\overline{\chi(\gamma)}\theta_{u_\gamma}`$.
Character orthogonality gives, pointwise and after
integration against any nonnegative measurable weight $`W`$,

```math
 \begin{aligned}
 \sum_\chi|\theta_\chi(\tau)|^2
   &=\frac1g\sum_\gamma|\theta_{u_\gamma}(\tau)|^2,
 \\ \sum_\chi\int W|\theta_\chi|^2
   &=\frac1g\sum_\gamma\int W|\theta_{u_\gamma}|^2.
 \end{aligned}
 \tag{UE10}
```

Only the trivial character has constant term one. Scalar
sums can be formed on the intersection of the actual
finite levels; UE10 does not itself identify their
different Weil types or change a physical measure.

For $`W=|H(\Phi)|^2`$ with its Petersson height, UE10
is an exact actual weighted identity. UE9 is no longer
orthogonality for that weight: binary coefficients impose
the additive condition
$`\xi+4\eta=\xi'+4\eta'`$, which can couple different
multiplicative norm cosets. The cyclic spaces and actual
Rallis operators do not become character-diagonal from
UE10.

## 6. The geometric upper costs for each unit twist

Use the lattice $`M_u=O_E\perp O_A`$ with form
$`N_E+uN_A`$, its own stabilizer $`K_{M_u}`$, and
its actual marked mass.

At every dyadic place $`A/F`$ is unramified or split.
A unit norm lift of $`u`$ identifies the lattice and
literal Schwartz function with the original local model.
The entire [MR dyadic proof](maximal-auxiliary-orbit-rank.md#2-the-unramified-kernel-fixes-the-literal-line)
therefore applies. At odd places outside relative
$`E`$-ramification, the function is the whole lattice
indicator. At an odd relatively ramified place, the same
level-$`\pi`$ congruence fixes the CT cutoff and auxiliary
whole lattice. The global MR argument yields, uniformly
in $`u`$,

```math
      r_u\le16^d R_E^{112}8^{b_2}
                  =16^d\exp(o_B(d)).
 \tag{UE11}
```

For the marked density, if one norm plane is unramified
or split, unit norm surjectivity still gives a primitive
isotropic vector with a polar-unit partner. The
[MO2--MO4 splitting](marked-spin-density.md#7-maximal-spin-compacts-when-one-norm-plane-is-unramified)
and maximal complementary norm-order argument are
unchanged by a unit coefficient.

If both planes ramify, the place is odd and above three,
and both discriminant exponents are one. The lattice is
$`\langle1,u,-\pi a,-\pi ub\rangle`$, with $`a,b`$
units. Its two unimodular binary layers have the four
split/inert possibilities treated in
[MO5--MO6](marked-spin-density.md#8-every-exceptional-odd-prime-case).
Those determinant, Hermitian and division-order models
allow arbitrary unit scalars, so $`j_v\le q^6`$ still
holds. The spinor unit-index loss is at most two.
JV's full-$`SO`$ probability disintegration therefore gives

```math
                            J_{M_u}\le R_E^7.
 \tag{UE12}
```

The Clifford center stays $`F(\sqrt{-3\Delta})`$, since
the determinant changes by $`u^2`$. Its quaternion algebra
may change: in the diagonal model it is
$`(\Delta,-u)`$ over that center. The hyperbolic splitting
shows it is split at a finite place where one norm plane
is unramified. Its finite ramification product is still
at most $`R_E^2`$. The comparison must use the
maximal-order volume of this actual algebra.

The auxiliary oriented lattice kernel remains $`\mu(A)`$.
The same conjugation reversal gives normalizer degree
$`2w_A`$, and positive translation remains
$`\beta^{\mathbb Z}`$. The
[actual auxiliary packet](auxiliary-packet-disjoint-tubes.md#6-summing-the-physical-tube-inequalities)
retains its $`h_A`$ axes, class factors and period-two
normalization.

Thus UE5 gives a subexponential ensemble of legitimate
constructions with these uniform geometric upper costs.
Each member retains its own actual energy. Outside
$`S_A`$, its common-different local model is integrally
isometric to the old one; the ensemble does not remove
the generic local product-kernel obstruction. No member
is yet proved to satisfy the required lower weighted
correlation.

## 7. Written-proof and source review

The CD1--CD9 draft was read in full by the author,
coordinating reviewer and three-flow reviewer at SHA-256
`df24d60d9c02e3c9027612c9449a6f8f0355572610117f973065d26c5a8295c7`.
The reviewers checked the actual two-chart phases, Gram
row sum, probability normalization, remaining-coordinate
tensorization and common-different ledger.

The UE1--UE12 draft, including the corrected total-positivity
wording for arbitrary binary cusp forms, was read in full
by the same three reviewers at SHA-256
`c57f8787f11de8ca573106ff84a7b4d3e6e07aff293097ef68af6cd0bf786eae`.
They reopened the complete relevant MR/MO local arguments.
The author and both reviewers actually read
[Milne, *Class Field Theory*, v4.03](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
Chapter VIII, Theorem 3.1 and its full short proof, printed
p. 234, from the cached primary PDF/text. Its cyclic
local-global norm injection is the input to UE7; no
whole-book audit is claimed. The local norm and
reciprocity conventions are those already reviewed in CT/HT.

The author, coordinating reviewer and three-flow reviewer each
read the complete saved proof and both navigation diffs. All
three saved-file reviews passed. The eleven local proof targets,
scoped Markdown, control-byte, EOF and whitespace checks passed.
No numerical experiment, Lean verification, lower correlation
theorem or Mahler gap is claimed.
