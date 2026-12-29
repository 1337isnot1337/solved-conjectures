# The exact dyadic tangent weight in the principal inverse period

Use the principal genus-mean form $`z=\mathcal T u_1`$ in the even-trace-degree, finite-split quaternion model of (OE1). Let $`L`$ be the primitive period, $`d=[F:\mathbb Q]`$, $`D=|\mathrm{disc}(F)|`$, $`\mathfrak r=\mathfrak d_{E/F}`$, and $`R=N\mathfrak r`$. Assume every dyadic place of $`F`$ is absolutely unramified and is split or unramified in $`E`$. For a relatively unramified finite place use $`\epsilon_v=1`$ in the split case and $`-1`$ in the field case. Write
```math
 A_2=\prod_{v\mid2}(1+\epsilon_v/q_v+q_v^{-2}),\qquad
             \mathcal E_{\rm inv}
    =\frac{2hL^2}{C_{\rm vol}}\langle\mathcal R^\dagger z,z\rangle
```
in the physical normalization (RC1). This $`A_2`$ is the actual compact tangent weight in (LP8), including when it tends to zero or infinity. For all sufficiently large $`d`$,
```math
 \mathcal E_{\rm inv}\ge c\,16^d c(1)R^2 A_2
                          \exp[-C\log\zeta_F(2)].                        \tag{DI1}
```
The implied constants are absolute. Every dyadic Euler factor in $`A_2`$ occurs **exactly** in the retained automorphic lower bound. At bounded Salem ceiling and sufficiently large degree the full signed arithmetic mass satisfies $`\mathcal M(g_*)\ll \zeta_F(2)^C\mathcal E_{\rm inv}`$. This applies on every field of the balanced family $`p\equiv311\bmod420`$ of (OR4) with an absolute constant, since $`\zeta_F(2)`$ is bounded on that entire progression. [Original inverse energy and odd-ramified comparison](removing-the-odd-ramified-euler-loss-from-the-principal-inverse-energy.md). [The actual tangent weight and arithmetic tail](local-factors-and-angles-of-the-two-salem-projections.md). [Balanced family and its good-prime bound](odd-ramified-ranks-of-the-minimizing-salem-period.md#the-weighted-first-tangent).

## An entire compact in a translated scalar frame

At a dyadic place set $`O=O_{F_v}`$, $`k=O/2O`$, $`q=|k|`$, $`S=O_{E_v}`$ and $`V=S/2S`$. Use self-dual binary measure for the relative polar trace pairing and conductor-$`O`$ character, so $`\mathrm{vol}(S)=1`$. Denote $`\rho_v=\mathrm{vol}(S^\times)=(1-1/q)(1-\epsilon_v/q)`$. In the original finite integral translate on the right by $`m(2)=\mathrm{diag}(2,1/2)`$. Up to an overall phase this changes the literal product seed into
```math
    q^{-3} b_0(x)\,1_{M_2(O)}(y),\qquad
    b_0(x)=\lambda(2x)\mathbf1_{S^\times}(2x),\qquad
                      \|b_0\|^2=q^2\rho_v,                              \tag{DI2}
```
where $`\lambda`$ is the permitted binary unit character. Use the idèle having this diagonal at all dyadics and identity elsewhere. Right translation on the adelic quotient preserves probability norm; conjugate the scalar inverse and its source level with this same unitary. The scalar factor in (DI2) is retained for literal theta coefficients. Compact Grams and Rallis multipliers use unit-normalized seeds. [Unitary dyadic dilation QB10](dyadic-dilation-scalar-bound.md#1-exact-unitary-conjugation-of-a-scalar-convolution). [Literal normalization of the original lift](quaternion-auxiliary-rallis-interface.md#8-the-literal-bad-place-vector-and-dyadic-scalar-dilation).

Let $`W`$ be the compact orbit span of $`b_0`$ under $`K=\mathrm{SL}_2(O)`$. Recall the orthogonal packet lines of (OG1). A line $`E_{r,s}`$ has support $`2x\equiv r\bmod2S`$ and one translation character on that coset, specified by $`s\in V`$. A unit vector on the line has constant modulus one there, since the coset has measure one. All lines in $`W`$ occur in packets of pairs $`(r,s)`$ with the same prescribed nonzero alternating area in the residue plane. In particular every position $`r`$ is nonzero, even when $`V=k\times k`$ and one coordinate of $`r`$ vanishes. Thus every vector in $`W`$ is supported in the single shell $`\tfrac12 S\setminus S`$. For $`j>0`$ the dilation $`m(2^j)`$ sends this shell to a disjoint shell. Cartan decomposition gives
```math
    \langle\omega_E(g)b_0,b_0\rangle=0\quad(g\notin K),\qquad
           \mathcal R_v=\frac{1}{q(q+\epsilon_v)}P_v.                   \tag{DI3}
```
Indeed the quaternion spherical coefficient is one on $`K`$, and the unit binary compact Gram is the stated scalar times the support projection $`P_v`$ by (OG1). This is an exact identity on every transported scalar block, including its kernel. It settles the noncompact shells for this dyadic type. [Residue packets and exact compact Gram OG1](odd-absolute-ramification-in-the-binary-compact-gram.md#the-single-residue-layer-when-e1).

For every unit $`a\in S^\times`$ one further has
```math
 \int_K |(\omega_E(k)b_0)(a/2)|^2\,dk
                    =\frac{q^2\rho_v}{q^2-1}.                         \tag{DI4}
```
To count, use the $`q(q+\epsilon_v)`$ orthogonal character lines on the orbits of the norm-one residue torus in the fixed-area set. One unit vector on each orbit of $`q-\epsilon_v`$ packet lines has coefficient of modulus $`(q-\epsilon_v)^{-1/2}`$ on every packet, by the transitive unitary torus action. With $`r=\bar a`$ fixed, exactly $`q`$ possible $`s`$ give the prescribed area. These lie in distinct torus orbits since an element of the norm-one torus fixing the unit $`r`$ is the identity. Each of those $`q`$ orbit vectors therefore contributes squared value $`1/(q-\epsilon_v)`$ to the evaluation at $`a/2`$, and all others contribute zero. Hence the squared norm of evaluation on $`W`$ is $`q/(q-\epsilon_v)`$. Multiplying by the compact frame scalar $`\|b_0\|^2/[q(q+\epsilon_v)]`$ gives (DI4). The argument uses the entire matrix coefficient and the actual value on a unit, without an estimate of the mass on zero divisors in the split residue algebra.

## The fractional cusp after the dilation

On the transported form use $`t'_v=1/2`$ at every dyadic place and use **all** sheets $`k_v\in K`$ there. Elsewhere keep the fractional Weyl-cusp choices of (RC3), with the finite scalar filters of (OE4) or (OE6) at the odd ramified places. Each selected subset in the two-cell option of (OE7) is permitted. The common lower gamma cutoff in all these charts is now $`1/(4^d D)`$: all cusp ideal norms are at most $`2^{-d}`$ in the index-one coordinate. Right translation of the whole original form allows one to work on its conjugate scalar level and then lift the horoball at the same relative maximal compact. Equivalently, work adelically at finite points $`m(t')k\,m(2_f)`$ of the original form. The normalized height test and horizontal volume are those at $`m(t')k`$ on the translated form. Refinement to a common horizontal and unit period followed by averaging the sheets cancels the refinement index as in (RC3). The full dyadic compact is stable under these parabolic identifications. This is an isometry of the original quotient construction, and does not require that right translation preserve its old pointwise level subgroup.

At index one the normalized finite vector has just the principal compact torus coset. Indeed the support after applying $`m(t')`$ at a dyadic place lies in $`S`$, by (DI3). At a split place a norm-one point integral in both factors is a unit. In the field case the norm-one torus is compact. Since the action commutes with the norm-one torus the orbital character cancels on this coset. After the same $`m(t')`$, the spherical quaternion space has support $`2M_2(O)`$ at the dyadics. It is integral at the other places on every summand in the retained odd filters by (OE5)–(OE7). A nonzero quaternion frequency belongs to $`4O_F`$ and is totally positive, while any contributing binary frequency is totally positive. They cannot sum to one. This proves purity for every finite sheet of this calculation.

After horizontal integration and diagonal row normalization the new dyadic ideal contributes $`|t'_v|_v^4=q^4`$. The squared literal prefactor in (DI2) gives $`q^{-6}`$. The inverse on the physical positive range contributes $`q(q+\epsilon_v)`$ by (DI3). The volume quotient contains the literal unit density $`\rho_v`$ and the relative-character factor $`L_v(3,\eta_E)=(1-\epsilon_v/q^3)^{-1}`$. In units of the base $`16^d c(1)R^2`$, the resulting product at this place is exactly
```math
 \frac{q^4 q^{-6}\,q^2\rho_v}{q^2-1}
     \ \frac{q(q+\epsilon_v)}{\rho_v L_v(3,\eta_E)}
       = 1+\frac{\epsilon_v}{q}+\frac1{q^2}.                           \tag{DI5}
```
Here the first fraction includes all finite-sheet averages (DI4). In particular the root-discriminant hypothesis from the geometric tube approximation is unnecessary for (DI5). [Fractional horizontal measure and index-one cutoff RC3](the-fractional-cusp-of-the-ramified-salem-period.md#a-fourier-row-on-the-open-weyl-cells). [Physical Haar and volume factors PN2 and PN7](direct-probability-norm-budget.md). [Relative-character Euler factor QD6](quaternion-marked-density.md#3-maximal-lattice-local-factors-and-the-global-volume).

## Leading coefficient and the good spherical factors

For precision, suppose every odd relatively ramified residue size is three modulo four. Put
```math
 G_F=\prod_{\substack{v\nmid 2\\ v\ {\rm relatively\ unramified}}}
                     \frac{(1-q_v^{-2})^2}{1+\epsilon_v q_v^{-2}} .
```
The product includes split places. If the unit row alone is used, let $`k_0=1`$. If $`1+\beta`$ is a global unit and $`\alpha=2+\beta+\beta^{-1}`$ is not a square in $`F`$, one can take $`k_0=2`$. In the latter case take the distinct unit-square frequency orbits with representatives $`1,\alpha`$. Both belong to the principal torus class since the representative for the second is the unit $`1+\beta`$. Both indices are totally positive of absolute norm one, so both gamma integrals obey the same cutoff after unit-orbit unfolding. The local calculation (DI4) applies at any binary unit. At odd ramified places the two-cell computation (OE6)–(OE7) acts by the same scalar on every binary unit: the adjacent compact average acts as the identity on the entire odd binary space after its frame normalization, and the quaternion value is constant on each of its integral cosets. The open-cell unit modulus and integral-cell Haar average remain those in (RC3) and (AG7). A nonzero quaternion frequency in $`4O_F`$ cannot occur in a mixed row of totally positive unit index, by taking norms of the componentwise strict inequality. The second row is disjoint from the first even after changing ordinary cusp representatives: their rational squareclasses differ. Distinct two-cell choices within either row are disjoint by their effective ideals as in (OE7). [Unit-row orbits and torus labels FSH3–FSH5](two-torsion-in-the-first-cusp-frequency.md). [Exact two-cell response at every odd ramified place OE7](removing-the-odd-ramified-euler-loss-from-the-principal-inverse-energy.md#exact-cancellation-at-residue-size-three-modulo-four).

One obtains the explicit inequality
```math
  \mathcal E_{\rm inv}\ge
 \frac{8k_0}{3}
   \left(1-\frac{\pi^d}{D}\right)
             16^d c(1)R^2 A_2 G_F .                                    \tag{DI6}
```
To check the coefficient, QD3–QD6 and PN2, PN7 give
```math
 C_{\rm vol}\le4\pi^2\rho_{\mathfrak m}
       \left(\frac{3}{512\pi^3}\right)^d
       R^2\,2^{-\#\{v\mid\mathfrak r\}}
        \frac{\zeta_F(4)L_F(3,\eta_E)}{\zeta_F(2)^2}.
```
The unit spinor classes occur everywhere in the proper lattice stabilizer, and the extra odd-valuation class at each odd ramified prime gives the factor $`1/2`$ there. The split quaternion maximal lattice is hyperspecial at relatively unramified places and the ramified Spin factor is at most one. In (RC3) the full gamma integral is $`(4\pi)^{-2d}`$; the inverse first moment bounds the omitted fraction by $`(4\pi)^d/(4^dD)`$. There is a factor two in $`L\mu_1`$ from the real orbital and sign normalization, and a second two in the inverse-energy numerator. After division by $`C_{\rm vol}`$ the archimedean and zeta factors give
```math
 \frac{1}{\pi^2}
        D^{-2}\left(\frac{32\pi^2}{3}\right)^d
             \frac{\zeta_F(2)}{\zeta_F(4)}
                    =\frac83\,16^d c(1).
```
The two-cell allocation cancels all odd ramified residuals exactly by (OE7); (DI5) treats all dyadics. For every good spherical place the exact factor from (H6.5) satisfies
```math
 L_v(3,\eta_E) Z_v=
   \frac{1+\epsilon_v q_v^{-2}}
        {|1-\epsilon_v q_v^{-2}\alpha_v^2|^2}
 \le \frac{1+\epsilon_v q_v^{-2}}{(1-q_v^{-2})^2}
```
since $`|\alpha_v|=1`$ on the tempered scalar block. Multiplying the good lower inverse factors therefore yields exactly the stated lower product $`G_F`$, proving (DI6). If odd places of even residue-character parity occur, use (OE4) at those places. The residual cost from them and from the good spherical product is at most $`\exp(C\log\zeta_F(2))`$. This proves (DI1). For the mass comparison use the upper bound $`\mathcal M(g_*)\le(4+o_B(1))16^d c(1)R^2 A_2`$ from (LP2), (LP7) and the relative tail in (LP11). [Good spherical scalar multiplier H6.5](quaternion-auxiliary-rallis-interface.md#3-real-gaussian-and-good-finite-factors). [Finite local volume comparison](quaternion-marked-density.md). [One-line coplanar density CR6](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions).

On the balanced prime family both hypotheses for $`k_0=2`$ hold by (HS5)–(HS6), and $`\mathcal M(g_*)=(4+o(1))16^d c(1)p^2 A_2`$. Thus
```math
       \frac{\mathcal M(g_*)}{\mathcal E_{\rm inv}}
                   \le \frac{3+o(1)}{4 G_F}.                           \tag{DI7}
```
Together with (SF12), whenever its growing-root-discriminant hypotheses hold, the ratio then lies between $`3/4-o(1)`$ and the right side of (DI7). In particular it tends to $`3/4`$ on any such sequence with $`G_F\to1`$. In the balanced family itself there is a persistent good spherical factor. The element $`-2\bmod29`$ has order $`28`$, and the exponent in (HS5) satisfies $`m\equiv6\bmod28`$. Thus $`(-2)^m(-4)\equiv5\equiv1-2(-2)\bmod29`$, and the removed factors are nonzero there. For the residue multiplicity put $`f=X-2`$, $`f^*=1-2X`$. The identity $`X fG_m'-(mf+X f')G_m=mff^*-3X`$ shows that a repeated root at $`-2`$ requires $`6-20m=0\bmod29`$, namely $`m=9\bmod29`$. In that case the derivative of the right side there is $`13m-3\ne0\bmod29`$, so the multiplicity is at most two. Hensel factorization separating this residue root from the rest gives a factor over $`\mathbb Z_{29}`$ of degree at most two. A root gives a completion of the Salem field of degree at most two and hence a trace-field prime of norm $`q=29`$ or $`29^2`$. The residual reciprocal roots $`-2`$ and $`(-2)^{-1}`$ are distinct in $`\mathbb F_{29}`$, so this prime splits in the relative quadratic algebra. All good factors in $`G_F`$ are at most one, and consequently
```math
              G_F\le \frac{(1-29^{-4})^2}{1+29^{-4}}<1
```
throughout this family. This identifies a limitation of the supremum over tempered parameters used in (DI7). The actual inverse energy can be larger than the tested lower bound. The field-independent upper bound on the mass ratio requires only bounded $`\zeta_F(2)`$ and holds for the entire variation of the two tangent weights. In particular (DI6) bounds $`\mathcal E_{\rm inv}/(16^d c(1)p^2)`$ below by an absolute positive constant times $`A_2`$ throughout this progression. The limiting law of (DW1) has full support on the positive real line, even after any further compatible fixed arithmetic progression is imposed. Therefore for each fixed $`T>0`$ the normalized **actual inverse energy** exceeds $`T`$ on a set of positive lower prime proportion in every such progression. This conclusion uses no growth of the root discriminant and does not assert a limiting distribution for the inverse energy. [Limiting distribution and its conditional full support DW1–DW2](the-limiting-distribution-of-the-two-salem-tangent-weights.md). [Half-period symmetry and unit squareclass HS5–HS6](a-half-period-symmetry-of-the-minimizing-salem-form.md#an-infinite-salem-family-with-two-opposite-local-signs). [Other direction of the energy comparison SF12](the-full-signed-principal-period-at-growing-discriminant.md#which-marked-directions-carry-the-minimizing-period).
