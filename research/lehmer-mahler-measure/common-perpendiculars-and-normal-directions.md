# Counting the common perpendiculars that obstruct a collar

Work in a component $`\Gamma\backslash\mathbb H^5`$ of the marked
Salem quotient, with curvature $`-1`$. An ordered pair of distinct
ultraparallel axis lifts $`(A,B)`$ has one common perpendicular, oriented
from $`A`$ to $`B`$. For cutoff $`T`$ count these pairs modulo the simultaneous
action of the component group, with weight $`1/|\Gamma_A\cap\Gamma_B|`$.
Here $`\Gamma_A`$ is the full setwise stabilizer. A translate of $`A`$
distinct from $`A`$ counts, even if both axes project to one marked
geodesic. Write $`N_{\rm self}(T)`$ for this part, $`N_{\rm cross}(T)`$
for the part joining different geometric records, and $`N(T)`$ for
their sum across all components. We use one setwise axis per geometric
record and count ordered perpendiculars, so swapping the endpoints is
accounted for by the ordered-pair orbit convention. When using the count to
certify collars, assume distinct lifts are ultraparallel. For the Salem
family this holds under $`4^d>N_F\mathfrak d_{E/F}`$, eventually on bounded-
measure sequences with trace degree tending to infinity.
[Arithmetic separation AX1](integral-norm-plane-projections-and-explicit-collars.md).

## The boundary packing lemma and the axial inequality

Kojima and Miyamoto consider a shortest perpendicular return of length
$`r`$ in a hyperbolic three-manifold with totally geodesic boundary.
Their endpoint separation on a common boundary plane is
$`\cosh d_{11}\ge\cosh r/(\cosh r-1)`$. This uses the inward normal
to a boundary plane. A line in $`\mathbb H^5`$ has a three-sphere of
normal directions at every point. The radius-$`s`$ tube boundary has
metric $`\cosh^2s\,dt^2+\sinh^2s\,d\omega^2`$ and has nonzero principal
curvatures $`\tanh s`$ and $`\coth s`$. [Kojima–Miyamoto, Lemma 3.2,
printed p. 182](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-34/issue-1/The-smallest-hyperbolic-3-manifolds-with-totally-geodesic-boundary/10.4310/jdg/1214446997.pdf#page=8).
[Miyamoto's volume theorem for geodesic boundary](https://doi.org/10.1016/0040-9383(94)90001-9).

Use parallel normal coordinates along a source line
$`a(t)=\cosh t\,e_0+\sinh t\,e_1`$ in the hyperboloid model.
For a target lift $`B_i`$ at distance $`\ell_i>0`$, the endpoint on
$`B_i`$ of its common perpendicular is
$`y_i=\cosh\ell_i\,a(t_i)+\sinh\ell_i\,u_i`$, where
$`u_i\in S^3`$ is the initial unit normal in the spacelike four-plane.
Let $`\theta`$ be the angle between $`u_i,u_j`$. The Lorentz product gives
```math
 \begin{aligned}
 \cosh d(y_i,y_j)={}&\cosh(\ell_i-\ell_j)
 \\ &+2\cosh\ell_i\cosh\ell_j\,\sinh^2((t_i-t_j)/2)
 \\ &+2\sinh\ell_i\sinh\ell_j\,\sin^2(\theta/2).
 \end{aligned}                                                         \tag{CP1}
```
If the two target lines are separated by at least $`r`$, this expression
is at least $`\cosh r`$. In particular, when both perpendiculars
have length $`r`$,
```math
 \cosh^2r\,\sinh^2((t_i-t_j)/2)+\sinh^2r\,\sin^2(\theta/2)
 \ \ge\ \sinh^2(r/2).                                                  \tag{CP2}
```
At a common starting point this forces
$`\sin(\theta/2)\ge1/(2\cosh(r/2))`$.

Coincident starting points actually occur in a separated configuration.
Fix $`A`$ as above, and take target lines in the planes spanned by
$`y_\pm=\cosh r\,e_0\pm\sinh r\,e_2`$ and $`e_3`$. Their separate
perpendiculars from $`A`$ both start at $`e_0`$ and have length $`r`$,
as follows by taking the Lorentz product with $`a(t)`$. The two target
lines are at distance $`2r`$. For points with parameters $`v,w`$ on
these lines the hyperbolic cosine of their distance equals
$`\cosh(v-w)+(\cosh(2r)-1)\cosh v\cosh w`$, minimized at zero.
This example concerns configurations in the universal space.
There is also an explicit sequence of actual arithmetic self-returns
in [the principal records of five marked examples](counting-marked-salem-geodesics.md#a-sequence-of-actual-perpendicular-lengths).

In those icosian examples, **120 actual lifted self-returns of the same
length leave a single point**. Indeed take any of the ER1 lengths
$`\ell=2m\log\lambda`$ and write $`e`$ for the timelike foot and $`v=1_E`$
for the spacelike axis tangent there. For each of the 120 quaternion
units $`b`$ of reduced norm one, left multiplication by $`b`$ on the
quaternion block is a proper integral rotation fixing the source pointwise.
It sends the ER1 target to the line spanned by
$`\cosh\ell\,e+\sinh\ell\,b`$ and $`v`$. These targets are distinct,
with normal directions the 120 vertices of the regular 600-cell.
For two such directions $`b,c`$ the target lines achieve their distance
at the displayed feet. Indeed their Lorentz-distance formula for
parameters $`s,t`$ is $`\cosh(s-t)+(H-1)\cosh s\cosh t`$, with
$`H=1+\sinh^2\ell(1-\langle b,c\rangle)`$. The 120 arcs form one
ordered orbit in the quotient.

This explicit orbit contributes weight **$`1/120`$**. The proper
quaternion stabilizer has order 7200. It preserves the unit roots of
type $`H_4`$, whose full symmetry group has order 14400, with half
orientation preserving. Conversely left and right multiplication by
the 120 units give all 7200 proper symmetries after dividing by the
common scalar signs. The axis stabilizer fixing the foot has order
14400, since binary reversal $`-\iota_E`$ paired with quaternion
conjugation fixes the foot. It permutes these 120 directions transitively.
Its stabilizer of one target is exactly its stabilizer of the
corresponding direction, because it sends $`v`$ to $`\pm v`$.
The stabilizer of the ordered pair must fix the unique foot, giving
$`14400/120=120`$ as claimed. This computes a contribution at each
displayed length. Other orbits at or below that length may contribute
as well. [The icosian unit roots and their symmetries](https://arxiv.org/pdf/math/0702448#page=4).

## A finite-cutoff packing estimate

Assume all distinct lifts in the selected family are at distance at
least $`r>0`$. Fix a band of perpendicular lengths in $`(0,T]`$ of width
$`b<r`$, and set
```math
 a=\min\left(1,\frac{\sqrt{\cosh r-\cosh b}}{4\cosh T}\right).
```
A primitive pure translation of length $`L`$ generates a subgroup of
$`\Gamma_A`$. Choose initial foot coordinates $`0\le t<L`$ modulo that
subgroup. Cover this interval by $`\max(1,\lceil L/a\rceil)`$ intervals
of length at most $`a`$ and $`S^3`$ by at most $`C a^{-3}`$ sets of
angular diameter at most $`a`$. For the latter use a maximal
$`a/2`$-separated net. Disjoint caps of radius $`a/4`$ each have volume
at least an absolute constant times $`a^3`$.

Two distinct targets in the same pair of cells would violate CP1.
Indeed the last two terms together are at most
$`2\cosh^2T(\sinh^2(a/2)+\sin^2(a/2))<2\cosh^2T\,a^2`$, since
$`a\le1`$. Adding $`\cosh b`$ gives strictly less than $`\cosh r`$.
This bounds the number of target lifts modulo the pure translation
subgroup for each starting lift. A nontrivial power of that translation
preserves only its own geodesic, so it acts freely on these targets.
It generates a normal subgroup of $`\Gamma_A`$ by JP3–JP4 and trivial
rotational holonomy. The finite quotient has order $`\rho_Aw_A`$.
Orbit–stabilizer converts the count into a weighted sum by division by
that order. Thus in the band we obtain the uniform bound
```math
 N(\text{band})\le C(1+L/a)a^{-3}\sum_A\frac{1}{\rho_Aw_A},            \tag{CP3}
```
where the sum runs over geometric records. For a count up to $`T`$,
sum over bands, for example at most $`1+\lfloor T/b\rfloor`$ of them
when $`b>0`$. CP3 uses the known lower separation $`r`$. It bounds how
many returns can follow that separation.

## The fixed-quotient counting law

Let $`V_g`$ be the physical hyperbolic volume of a component and
$`S_g=\sum_{A\ {\rm in}\ g}s_A`$, with
$`s_A=L/(\rho_Aw_A)`$ as in [MG2](counting-marked-salem-geodesics.md#exact-count-and-total-length).
Parkkonen and Paulin's result for finite-volume hyperbolic orbifolds
gives, for a fixed nonempty finite family as $`T\to\infty`$,
```math
 N(T)\sim \frac{3\pi^2}{128}e^{4T}\sum_g\frac{S_g^2}{V_g}.            \tag{CP4}
```
Apply their Corollary 21 to each ordered pair, diagonal included.
Its constant in dimension five for two lines is
$`\mathop{\mathrm{vol}}(S^3)^2/(2^4\cdot4\mathop{\mathrm{vol}}(S^4))=
3\pi^2/128`$. The one-dimensional quotient length is $`L/\rho_A`$,
and the pointwise isotropy divisor is $`w_A`$. For self-returns alone
the numerator in each component is $`\sum_A s_A^2`$. For cross-returns
it is $`S_g^2-\sum_A s_A^2`$. The arithmetic fixed-quotient error
is exponentially smaller as $`T\to\infty`$, with constants for that
quotient and marked family. Applying it at a field-dependent cutoff
requires a uniform error estimate.
[Parkkonen–Paulin, Proposition 20 and Corollary 21](https://arxiv.org/pdf/1305.1332#page=35).

There is already a restriction on using the leading term for a sparse
return estimate. Write $`M(T)`$ for the right side of CP4 on the full
principal binary slice of the finite-split model. Let $`V=\sum_g V_g`$
include every component. Weighted Cauchy–Schwarz and MG2 give
```math
 \frac{M(T)}{m_H}\ge\frac{3\pi^2}{512}e^{4T}
                  \frac{m_H L^2}{V}
       \ge e^{4T}D^{-9/2}\exp(-O_B(d)) .                              \tag{CP7}
```
For the last inequality, on a family of Salem measures bounded by $`B`$,
QP8 identifies $`V`$ with the total physical volume, QD7 bounds it by
$`D^{15/2}\exp(O_B(d))`$, and MG3's mass formula gives
$`m_H\ge D^3\exp(-O(d))`$. The field norm of
$`(\beta-\beta^{-1})^2`$ gives $`\sinh L\ge2^{-d}`$ as in HM1–HM3,
so $`L^2\ge\exp(-O_B(d))`$. Thus for
$`T\ge(9/8+\varepsilon)\log D`$ and growing root discriminant the
leading term per unit of quaternion mass grows faster than any fixed
exponential in $`d`$. A uniform relative-error version of CP4 at those
cutoffs would itself rule out the sufficient sparsity $`N(T)=O(m_H)`$.
This lower bound is on the explicit leading term. A finite-cutoff
shortfall in the actual count, clustering on a few axes, or a larger
geodesic-period coefficient are different possibilities.
[Marked volume QD7](quaternion-marked-density.md#3-maximal-lattice-local-factors-and-the-global-volume).
[Volume normalization QP8](quaternion-auxiliary-rallis-interface.md#10-the-full-definite-genus-and-the-marked-probability-density).
[Length bound and covariance scale](how-much-covariance-a-quaternion-minimum-can-certify.md#the-required-radius-and-the-radius-supplied-by-one-vector).

## From a perpendicular count to a retained mass

On the principal binary slice let $`\nu_A=2/(\rho_A w_A m_H)`$. This is
the original quaternion probability pushed forward by reversal and
sums to one by MG2. Discard any record with at least one self-return
of length at most $`T`$, and let $`q_0`$ be the remaining probability.
The common stabilizer of two ordered distinct axis lifts fixes the
unique initial foot and its unit normal. The source stabilizer fixing
the foot has order at most $`\rho_A w_A`$, since nontrivial translations
have no fixed point. The proper integral isometry acting by minus
identity on the quaternion block fixes the source and exchanges the
unit normal with its antipode. The common stabilizer thus has index
at least two in the stabilizer of the foot. Each discarded record
contributes at least $`2/(\rho_A w_A)`$ to the weighted count. Consequently
```math
 q_0\ge 1-N_{\rm self}(T)/m_H.                                        \tag{CP5}
```

On the surviving geometric records draw an edge for each distinct
adjacent pair having a cross-return of length at most $`T`$, retaining
only one edge per pair. For a vertex of degree $`d_A`$, each of its
neighbors accounts for at least one ordered common perpendicular with
weight at least $`2/(\rho_Aw_A)`$. Thus
$`\sum_A\nu_A d_A\le N_{\rm cross}(T)/m_H`$.
Choose a uniform random ordering of the vertices and retain each
vertex earlier than all its neighbors. This is an independent set,
and its expected mass is $`\sum_A\nu_A/(1+d_A)`$. Weighted Cauchy–Schwarz
therefore yields an actual set of mass
```math
 q\ge\frac{q_0^2}{q_0+N_{\rm cross}(T)/m_H}\qquad(q_0>0).             \tag{CP6}
```

Every retained lift has an open collar of radius $`T/2`$ disjoint
from the collars of all other retained lifts, including translates of
itself. Pulling the set back under reversal keeps all associated
oriented labels. The protected unit coefficient on this precise set
gives $`hL\|\mathcal T P_{\rm kept}\|^2\ge q B_{\rm ad}`$, by PF8.
The resulting lower certificate with the physical tube factor is
$`A_5(T/2)qB_{\rm ad}`$. If many arcs share the same endpoints, the
bound $`\sum_A\nu_A/(1+d_A)`$ can be substantially stronger than its
estimate by total arc counts. To improve the known collar at the
covariance scale one still needs sufficiently small self and cross
counts at a cutoff of order $`\log D`$, uniformly as the field varies.
Neither the fixed-quotient asymptotic nor the separation assumption
in CP3 supplies that estimate. [Protected coefficient PF6–PF8](protected-fourier-modes-on-the-principal-packet.md#3-the-exact-rank-one-restriction-and-its-mass).
[Current principal-slice radius and certificate](geometric-collars-on-the-principal-binary-packet.md).

## Simultaneous collars from self-returns alone

For each geometric record $`A`$, let $`\sigma_A`$ be the infimum of
distances between distinct lifts of that one record. Assume the
ultraparallel separation hypothesis above. These numbers are positive
under a positive AX1 separation, and the integral return construction
ER5 makes them finite. The following pointwise inequality holds for
any two distinct lifts of any of the records, even when they have
the same label. If their distance is $`\Delta`$, then
```math
 \max(\sigma_A,\sigma_B)\le U_L(\Delta),\qquad
 U_L(x)=\min\{2x,\ 2\mathop{\mathrm{arsinh}}(\cosh x\,\sinh(L/2))\}.
                                                                         \tag{CP8}
```

To prove this, fix the lift of $`A`$ and let $`y`$ be the foot on $`B`$.
The arithmetic group contains the isometry acting by minus identity on
the quaternion complement of $`A`$ and fixing $`A`$ pointwise. It sends
$`y`$ to the point directly opposite across $`A`$, at distance $`2\Delta`$.
It must send $`B`$ to a distinct lift: if it preserved both lines it
would fix their unique common perpendicular's endpoint on $`B`$.
The new lift still projects to the same geodesic as $`B`$.
This proves $`\sigma_B\le2\Delta`$.

The primitive pure translation $`\beta_A`$ on $`A`$ also sends $`B`$
to a distinct lift, since a nontrivial translation preserves only its
own axis. Relative to $`A`$ it changes the foot coordinate by $`L`$
and parallel-transports its normal without rotation. CP1 gives
```math
 \sinh\big(d(y,\beta_A y)/2\big)=\cosh\Delta\,\sinh(L/2).
```
The distance between the target lifts is at most this point-to-point
distance, hence the second upper bound on $`\sigma_B`$. Interchanging
the two lifts gives the same bound on $`\sigma_A`$ and proves CP8.

Put $`\mathop{\rm arcosh}_+(v)=\mathop{\rm arcosh}(\max(1,v))`$.
Every record can simultaneously receive an open tube of radius
```math
 R_A=\frac12\max\left\{\frac{\sigma_A}{2},
     \mathop{\rm arcosh}_+\!\left(\frac{\sinh(\sigma_A/2)}
                                        {\sinh(L/2)}\right)\right\}.     \tag{CP9}
```
Indeed CP8 gives $`2R_A,2R_B\le\Delta`$, so $`R_A+R_B\le\Delta`$.
In particular **one quarter of each record's own shortest return
distance always works**, regardless of the distribution of other
marked geodesics. The second term in CP9 uses the primitive length
and can increase this radius.

For any cutoff $`T>0`$, keep precisely the principal-slice axes with
$`\sigma_A>U_L(T)`$. They all admit radius $`T/2`$ by CP8. For a
fixed component and finite cutoff there are only finitely many
relevant lift pairs modulo the group, by proper discontinuity and
compactness of a primitive axis period. Thus a finite infimum here is
attained. Applying the antipodal weight estimate from CP5 to the
discarded axes proves
```math
 q\ge\max\{0,1-N_{\rm self}(U_L(T))/m_H\},\qquad
 hL\|\mathcal T P_{\rm kept}\|^2\ge q B_{\rm ad}.                      \tag{CP10}
```
This is a sufficient mass test depending only on returns of a geodesic
to itself, at the explicit changed cutoff. Concentration among the
discarded axes can be taken into account directly by their probability.
The required field-uniform self-return bound at that cutoff remains open.

The diagonal leading term in CP4 has a different scale from CP7.
Let $`V_{\min}`$ be the smallest volume of a component carrying a
principal-slice axis. Since $`s_A=L/(\rho_Aw_A)\le L/2`$ and
$`\sum_A s_A=Lm_H/2`$, the explicit self-return leading term obeys
```math
 \frac{M_{\rm self}(t)}{m_H}\le
       \frac{3\pi^2}{512}\frac{e^{4t}L^2}{V_{\min}} .                  \tag{CP11}
```
This gives a separate target for a uniform error at $`t=U_L(T)`$.
The lower bound CP7 involves the sum over all pairs and does not give
a lower bound of the same size for this diagonal sum.

For a single specified marked lattice, the first self-return can also
be sought by finite enumeration. Fix an algebraic basepoint $`o`$ on
the axis and take $`t`$ to be any upper cutoff supplied by ER5. For
a return associated to $`\gamma`$, multiply on the left and right by
powers of the primitive translation to put each perpendicular foot
within $`L/2`$ of its respective basepoint. The new representative
then satisfies $`d(o,\gamma o)\le t+L`$. This bounds its primary
matrix entries by the real Cartan decomposition. All other real
embeddings lie in compact orthogonal groups, and integral lattice
preservation puts the matrix entries in fixed fractional ideals.
The Minkowski embeddings of those ideals are lattices, so these
simultaneous bounds leave finitely many matrices. Testing preservation
of the marked lattice and the positive sheet, dropping axis stabilizers,
and minimizing the common-perpendicular distance over the surviving
matrices recovers $`\sigma_A`$. The five computations in MG certify
specific return orbits and class counts; their first self-return shells
have not been enumerated here.
