# Primary dynamics sources and the remaining source-energy comparison

Source ledger, 2026-12-01. Each entry distinguishes a theorem actually
read from a proposed transfer to the Salem theta source. No entry
establishes the required bound for the actual geometric/spectral cost.

## 1. Arithmetic Margulis and thin volume: the directly uniform input

Frączyk--Hurtado--Raimbault,
[*Topological complexity of arithmetic locally symmetric spaces*,
arXiv:2202.13619v2](https://arxiv.org/pdf/2202.13619v2),
Theorem C / Theorem 3.1, Proposition 5.1, Theorem D.
The real symmetric space is fixed. The displacement threshold is
linear in adjoint trace-field degree. For uniform lattices, the number
of small-displacement elements is polynomial in that degree. Relative thin
volume at a linear radius decays exponentially. All arithmetic finite levels
and orbifolds are included. Theorem D is also stated in
[arXiv:2602.01784v1](https://arxiv.org/pdf/2602.01784v1).
For our actual quaternary quotient the adjoint trace field is exactly
the totally real fixed field.

The [arithmetic collar derivation](arithmetic-collars-and-theta-energy.md) gives the exact embedded radius,
the retained rotation factor, and a normalized averaged off-identity
kernel estimate. Closed-one-form energy gains only a degree factor;
thin volume does not control concentration of the actual theta energy.

Actual reads: tensor researcher read these statements and the
Theorem 3.1 and Proposition 5.1--Theorem 5.7 derivations; root also
read the cited statements. Caches:
`mahler-fhr-topological-v2-20261201.{pdf,txt}` and
`mahler-fhr-bs-v1-20261201.{pdf,txt}` in `/private/tmp`.

## 2. Semisimple adelic periods: explicit field dependence, different orbit

Einsiedler--Lindenstrauss--Mohammadi--Wieser,
[arXiv:2503.21068v1, 27 March 2025](https://arxiv.org/abs/2503.21068v1),
actual [author PDF](https://math.berkeley.edu/~amirmo/Adelic-Effective.pdf),
Theorems 1.1--1.2, printed pp. 4--5; full Section 10.2, pp. 69--72.
The subgroup is semisimple and simply connected, the ambient adelic
quotient anisotropic. The error has ambient-complexity and inverse
intermediate-complexity powers, a linear test-level factor, and
constants polynomial in the field discriminant. Their exponents
depend on the embedding dimension and field degree. Section 10.2
uses restriction of scalars with dimension multiplied by the degree.
No exponential-in-degree budget is stated. A rank-one torus is not
an allowed semisimple subgroup; an intermediate ternary group would
require a new source/period comparison.

Actual reads: tensor researcher, both theorem statements and all of
Section 10.2. Cache:
`/private/tmp/mahler-elmw-adelic-effective-20261201.{pdf,txt}`.
The cached author PDF has 80 pages; the arXiv listing says 81,
so the author PDF is the literal version used for these page anchors.

## 3. Effective unipotent trajectories in the fixed real group

Lindenstrauss--Mohammadi--Wang,
[*Effective equidistribution for some one parameter unipotent flows*](https://annals.math.princeton.edu/2026/204-2/p04),
Annals 204 (2026), 603--740; actual
[author PDF](https://math.berkeley.edu/~amirmo/PolyEffEqui.pdf).
The literal theorem version read is the 127-page author PDF, whose
title agrees with the journal page; journal numbering was not compared.
Its Theorems 1.1--1.3 concern long unipotent trajectories in arithmetic
quotients of SL2(C) or SL2(R) squared, with periodic semisimple-orbit
or thin-part alternatives. The constants paragraph in Section 3,
arithmetic closing in Proposition 4.8, and mixing in Section 5
retain dependence on the quotient. A congruence spectral exponent
can be uniform, but the paper does not replace all Sobolev, closing,
and geometric constants by an explicit degree/discriminant bound.
The orbit is also not our short torus orbit.

Actual reads: tensor researcher, the three statements, constants
paragraph, Proposition 4.8 and Section 5 mixing interface.
Cache: `/private/tmp/mahler-lmw-polyeffequi-20261201.{pdf,txt}`.

## 4. Binary representations and rank-one toral packet density

Kim--Wieser--Yang, full paper
[arXiv:2604.19437v1, 21 April 2026](https://arxiv.org/pdf/2604.19437v1),
Theorems 1.2--1.3. The announcement is
[arXiv:2511.22877v1](https://arxiv.org/pdf/2511.22877v1),
Theorems 1.3--1.4 and toral-packet Theorem 2.2.
The ambient positive-definite integral quaternary form over the
rationals and two auxiliary split primes are fixed. Primitive binary
forms with minimum tending to infinity are eventually represented,
and representation counts have a positive-proportion lower bound.
The packet theorem is a lower domination statement for weak limits,
not an effective equidistribution rate. The full paper explicitly
distinguishes this density assertion from equidistribution.
Our varying-field, primary-indefinite norm plane containing a norm-one
unit does not satisfy those asymptotic hypotheses.

Actual reads: tensor researcher, full-paper introduction/statements
and announcement Section 2.1--2.3.
Caches: `/private/tmp/mahler-kwy-full-v1-20261201.{pdf,txt}`
(59 pages) and `mahler-kwy-binary-quaternary-v1-20261201.{pdf,txt}`
(10 pages).

## 5. Coupled planes and geodesics on a fixed Bianchi quotient

Aka--Andritsch--Wieser,
[arXiv:2606.03472v2, 17 August 2026](https://arxiv.org/pdf/2606.03472v2),
Theorems 1.1--1.2, pp. 3--5.
The ambient form is the fixed rational signature-(1,3) form and
the three-dimensional quotient is the fixed Bianchi orbifold
SL2(Z[i]). Theorem 1.1 averages all associated closed geodesics of a
growing discriminant. Theorem 1.2 couples those objects with modular
and Bianchi shapes under a squarefree odd discriminant and a
Linnik splitting condition. The conclusions are weak convergence,
without a degree-varying quantitative remainder. The general
Clifford construction is useful for identifying the objects, but
the distribution theorem is proved for the specified rational form.

Actual reads: tensor researcher, both theorems and their setup.
Cache: `/private/tmp/mahler-aaw-planes-v2-20261201.{pdf,txt}`.

## 6. November 2026 Oh preprints: mixing input and geometry costs remain

Edwards--Lee--Oh,
[*Haar local mixing for transverse subgroups*](https://campuspress.yale.edu/heeoh/files/2026/11/Haar_localmixing.pdf?v=4),
Theorems 1.1, 1.3, 1.4 and 7.5.
The first transfers BMS local mixing to Haar local mixing.
The polynomial-error theorem assumes quantitative BMS mixing
and linear regularity; its constants retain compact support,
direction and smooth-function norms. The Anosov application supplies
mixing for its stated groups. No field/level-uniform bound for our
theta source's Sobolev or concentration cost is supplied.

Their
[*Local limit theorems and counting for transverse subgroups*](https://campuspress.yale.edu/heeoh/files/2026/11/Counting.pdf?v=6),
Theorems 1.1, 1.5 and 1.7, similarly transfer local mixing to
long-range counting. A count of long Cartan elements is not a
single short-cycle weighted-energy estimate.

Actual reads: tensor researcher read both introductions and these
theorem statements; five-flow reviewer also read the first paper's
Theorem 7.5 proof, pp. 34--35, and the second paper's Section 7.
Caches: `/private/tmp/mahler-oh-haar-localmixing-20261201.{pdf,txt}`
and `mahler-oh-counting-20261201.{pdf,txt}`. These are exact author
URL versions, not an asserted arXiv or publication version.

## 7. Isolation of planes retains an injectivity-radius cost

Mohammadi--Oh,
[*Isolations of geodesic planes in the frame bundle of a hyperbolic
3-manifold*](https://math.berkeley.edu/~amirmo/MF.pdf),
Compositio 159 (2023), 488--529, Theorems 1.1/1.5 and
equations (11.9)--(11.10). Closed PSL2(R) orbits satisfy quantitative
separation and neighborhood-mass estimates. The compact case's
constants can be expressed using the ambient injectivity radius.
This concerns planes, not the geodesic torus. Substituting a fixed
positive global injectivity radius would be circular in the
short-geodesic problem. Any use must retain that radius or an actual
thick-part localization and identify a plane-to-torus source transfer.

Actual reads: tensor researcher, stated passages and the displayed
injectivity dependence. Cache:
`/private/tmp/mahler-mohammadi-oh-isolation-20261201.{pdf,txt}`.

## 8. Mohammadi--Rafi: qualitative convergence of semisimple orbits

Mohammadi--Rafi,
[*Benjamini--Schramm convergence of periodic orbits*, author PDF](https://math.berkeley.edu/~amirmo/BS-Convergence.pdf),
Theorems 2.1--2.2, printed p. 3.
The first fixes an ambient homogeneous quotient and a connected
semisimple subgroup with finite normal core. Periodic subgroup orbits
meeting a fixed compact set and avoiding persistent containment in
proper intermediate closed orbits Benjamini--Schramm converge to the
subgroup. The second applies this to infinitely many immersed totally
geodesic hypersurfaces of a fixed hyperbolic manifold. The criterion
and its proof are qualitative. They supply neither a numerical
growing-field rate nor a weighted single-geodesic energy bound.
Our rank-one torus is not the semisimple subgroup in the theorem.

Actual reads: coordinating researcher, both statements; tensor
researcher additionally read Proposition 1.1 and the homogeneous
proof through p. 5 in the primary 12-page PDF. No application to the
actual theta source is asserted.

## 9. Sarnak's arithmetic variance: coherence after an additional average

The coordinating researcher also checked Sarnak's [February 6, 2026 bibliography](https://www.ias.edu/sites/default/files/SarnakBIB_Feb_2026.pdf), including its recent entries. The older variance paper below is the directly relevant source selected for this period comparison.

Luo--Rudnick--Sarnak,
[*The variance of arithmetic measures associated to closed geodesics
on the modular surface*, 17 October 2008 author version](https://web.math.princeton.edu/sarnak/LRSoct16.pdf),
Theorems 1.1--1.2, pp. 6--7, and their setup.
An average over discriminant packets on the fixed modular surface
has an arithmetic variance diagonal in automorphic constituents.
Its comparison with dynamical variance involves central L-values,
obtained through theta lifting and Rankin--Selberg mean squares.
The extra discriminant average is essential to the stated
diagonalization. It does not remove coherent cross terms in our
individual packet or supply growing-field norm constants.

Actual review record: coordinating researcher read the named
theorems and setup; tensor researcher reopened the primary PDF and
the saved source comparison. No independent read of the proof in
Sections 6 and 7 is recorded here. No new transfer is claimed.

## 10. ABN density and the more relevant local Whittaker statement

Assing--Blomer--Nelson,
[*Local analysis of the Kuznetsov formula and the density conjecture*,
arXiv:2404.05561v1](https://arxiv.org/html/2404.05561v1),
Theorems 1.1 and 1.6. Publication metadata is independently confirmed
by the [publisher](https://doi.org/10.1016/j.matpur.2026.103954):
Journal de Mathématiques Pures et Appliquées 214 (October 2026),
article 103954. The theorem numbers here refer to the read v1.
The global density theorem counts spherical representations on
principal congruence quotients over the rationals; it does not
bound the angle of our auxiliary theta image with an expensive
spectral subspace. The local theorem is over any characteristic-zero
nonarchimedean field. It gives nonvanishing of Whittaker evaluation
on principal-congruence fixed vectors, with a small-residue adjustment.
Its character is normalized by the congruence ideal; transferring it
to our trace character and cyclic Gram requires a quantitative
comparison, not merely nonvanishing.

Actual reads: tensor and coordinating researchers, exact v1
statements and local character setup. No full ABN proof audit is
asserted.

## 11. Sarnak's growing-degree families: a directly relevant uniformity issue

Sarnak's [September 15, 2026 IHP talk](https://www.carmin.tv/en/collections/serre-100/video/distribution-of-zeros-of-non-tame-families-of-l-functions)
concerns number-field families with degree comparable to logarithmic
discriminant. The recording was published September 25. The actual
written source read here is his separate [October 2025 Penn State
lecture-one notes](https://publications.ias.edu/sites/default/files/penn%20state%20lecture%20oct%2015.pdf),
not a claimed transcript of the 2026 talk.

PDF pages 4--8 distinguish tame from non-tame families, retain a GRH
assumption for the number-field discussion, and use positivity in the
explicit formula to constrain limiting zero distributions. Page 7
identifies a dimension-free analytic conductor as a further objective.
Page 12's quantitative weight-two Hecke average is over prime levels
on modular curves over the rationals. Neither statement bounds an
individual growing-field theta-source energy. The useful direction is
to retain the degree in an explicit-formula estimate rather than import
a fixed-degree constant. This is a proposed direction, not a transfer
theorem.

Actual read: the coordinating researcher viewed all 20 scanned PDF pages,
including the distinct function-field and capacity discussions. Cache:
`/private/tmp/mahler-sarnak-nontame-20261201.pdf` and its rendered pages.
Only the talk metadata and abstract were inspected for the 2026 recording.

## 12. Edge-of-strip upper bounds retain their degree dependence

Xiannan Li, [*Upper bounds on L-functions at the edge of the critical
strip*, arXiv:0904.0850v5](https://arxiv.org/pdf/0904.0850v5),
Theorems 2 and 3, PDF pp. 7 and 14. The first explicitly includes
the L-function degree in its exponential bound. The stronger
Rankin--Selberg bound in Theorem 3 has a constant depending on that
degree. Restricting a rank-three function over our varying field to the
rational Euler-product convention does not keep this degree fixed.
Consequently that theorem alone does not establish the required
exponential base for the actual coupled operator.

Actual read: the coordinating researcher read these statements and the
comparison and Rankin--Selberg argument on PDF pp. 12--16 in the
primary PDF. No full-paper proof audit or application to the actual
source representations is asserted.

## 13. A source-matched scalar bound with explicit degree constants

The [TS proof](quaternary-tempered-scalar-bound.md) uses
[Labesse–Schwermer v2, Theorem 5.2.2 and Section 5.5](https://arxiv.org/pdf/1812.03033v2)
and [Blasius, Theorem 1 and Sections 2.1–2.2](https://arxiv.org/pdf/math/0511007v1)
to prove finite temperedness of the actual holomorphic weight-two
source. It supplies a finite-order central extension, using
[Voight's idele-class structure](https://math.dartmouth.edu/~jvoight/quat-book.pdf),
Section 27.5.13–14 and Exercise 27.5, rather than choosing an
uncontrolled infinity type. Its rank-four scalar local estimate
removes the common additive-character different by conjugation.

The [PC proof](relative-projective-conductor.md) uses
[Miyauchi–Yamauchi v2, Theorems 1.1–1.2](https://arxiv.org/pdf/2107.08130v2)
to bound the conductor of the adjoint parameter. The determinant
twists are local; no global compatibility or small central conductor
is assumed. The [AL proof](adjoint-value-discriminant-damping.md)
uses [Gelbart–Jacquet, 1978](https://www.numdam.org/article/ASENS_1978_4_11_4_471_0.pdf),
Theorem 2.2, Sections 3.7–3.8, Theorem 9.3 and Remark 9.9, to
justify the actual completed function and its growth. An explicit
three-lines estimate retains all degree factors and the exact
discriminant damping. The resulting scalar operator bound fits
the arithmetic margin for a sufficiently small fixed strip width.

The subsequent [DS local dilation](dyadic-dilation-scalar-bound.md)
unitarily conjugates the literal dyadic scalar kernel into an
integral coset space whose two smallest polar exponents vanish.
This removes the entire fixed dyadic exponential factor. Its
proof uses the already reviewed local matrix estimate, with no
new global source or external theorem. In particular the actual
scalar bound is
```math
 \|A\|\le D_F^{3\epsilon/2}K(\epsilon)^d\exp(o_{B,\epsilon}(d)),
 \qquad K(\epsilon)\longrightarrow1\quad(\epsilon\downarrow0).
```
The limits are taken in that order: fixed epsilon, then growing
degree, then epsilon tending to zero.

Actual reads: the five-flow, coordinating and three-flow researchers
read the full new TS/PC/AL proofs and the named primary passages,
including the complete Miyauchi–Yamauchi proofs in Sections 2–3.
The entire external papers are not claimed independently re-proved.
The missing step is now a lower estimate for the specific scalar
period-product vector in [OP11](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity),
or a direct estimate for its inverse energy. A scalar bound does
not give the same bound on the original coefficient-space operator.

## 14. Nelson's theta-product decomposition isolates the correlation

Nelson, [*The spectral decomposition of the squared magnitude of theta*,
arXiv:1601.02529v3](https://arxiv.org/pdf/1601.02529v3),
Theorem 2 decomposes a product of unary theta functions with conjugation
into a constant and an Eisenstein integral. Theorem 3 gives a quantitative
translation estimate over a fixed global field: the Sobolev order
depends on the degree, and its constant may depend on the field and
additive characters. Section 5.12 supplies an anisotropic binary
torus-character expansion. These are useful identities for an
arithmetic correlation argument, but are not a lower bound for
our product with the rank-two auxiliary theta function.

Actual read: the coordinating researcher read PDF pp. 4–7, 18–21,
including Theorems 2–3 and their proofs. Cache:
`/private/tmp/mahler-nelson-theta-v3.{pdf,txt}`. The
[January 2022 correction](https://doi.org/10.1007/s00209-021-02936-y)
was also opened: it corrects bibliographic names, with no changed
mathematical statement. No field-uniform transfer is asserted.

## 15. An exact auxiliary packet gain and its class-number normalization

The [MP construction](auxiliary-packet-disjoint-tubes.md) averages
periods of the original theta form over the actual norm-one
auxiliary torus packet. Its disjoint cyclic tubes have total
overlap at most $`2|\mu(A)|`$, independently of the packet size
$`h_A`$. The compact orbit rank, scalar operator and probability
density are unchanged. This supplies an exact factor $`h_A`$
in the geometric lower bound. It is a direct construction, not
an application of a quantitative equidistribution theorem.

The [HT calculation](auxiliary-norm-one-class-mass.md) identifies
this precise class set using [Hung–Yu v1](https://arxiv.org/pdf/2307.11440v1),
equation (1.2), Corollary 1.2, Proposition 2.3, Theorem 2.6 and
Section 4.1. [Louboutin's relative class-number identity](https://www.impan.pl/shop/publication/transaction/download/product/82761),
printed page 209, equation (21), converts the result to
```math
 \frac{h_A}{2|\mu(A)|}
 =\frac{2^{-t}\sqrt{D_F R_3}}{(2\pi)^d}L_F(1,\eta_A).
```
All finite ramification and regulator factors are retained.
No fixed-degree or normal-extension lower estimate for the
last L-value is imported. The period now contains the
probability genus theta with constant term one; its norm and
this class-number factor must be bounded together.

Actual reads: the five-flow, coordinating and tensor researchers
read the complete HT proof and the named primary passages,
including Hung–Yu's proofs of Proposition 2.3 and Theorem 2.6.
The coordinating and three-flow researchers independently read
the complete saved MP and DS proofs and their source and
geometric interfaces. The quantitative lower overlap for the
actual averaged period remains unproved.

The [GC continuation](auxiliary-genus-theta-correlation.md) now computes
the exact probability genus-theta coefficients, retaining the global
norm condition and Nelson's factor one half. An elementary weighted
lattice-packing argument bounds its difference from one uniformly on
a fixed geometric-mean height region. Using HT before bounding the
relative discriminant gives the sharper sufficient coupled target
$`\eta_{\rm av}L_F(1,\eta_A)\ge8^{-d}\exp(-o(d))`$.
The required mass comparison for the actual binary period remains open.

## 16. Recent product and doubling formulas: screened scope

Chen–Gan–Qin–Zhou,
[*Hecke Eigenform Product Identities for Full-Level Hilbert Modular Forms*,
arXiv:2610.12979v1](https://arxiv.org/html/2610.12979v1),
9 October 2026, treats full-level eigenform product identities. Its
introduction and Table 1 explicitly leave the general weight-one
Eisenstein times cusp-form case open. Section 8.1 begins with an
Eisenstein factor of weight two, matching the weight pattern of the
later quaternion auxiliary. The tensor and coordinating researchers
subsequently read Lemma 8.1, Theorem 8.2 and both complete proofs,
printed pp. 31–33. At binary weight one, their Rankin point is
unitary one and the archimedean Mellin factor is
$`(4\pi)^{-2d}`$. The theorem still uses full level and all narrow
components, with normalization constants depending on the actual
field, section and measures. It neither identifies our ramified
section nor supplies a degree-uniform lower product norm.

Du, [*Arithmetic theta products and doubling at arbitrary level*,
arXiv:2611.08243v1](https://arxiv.org/html/2611.08243v1),
5 November 2026, works on $`X_0(N)`$. Its Section 3.6 gives a
partial isometry after inserting the inverse square root of the
actual trace Gram; it explicitly changes the test-lift normalization.
This does not remove the inverse Gram of our unchanged source.
The full arithmetic doubling theorem and its local recursions are
not imported here.

The earlier introductory screen of the first paper is supplemented
by the precise Section 8.1 read above. For the second paper, the
coordinating researcher read the abstract, opening setup and complete Proposition
3.16 and proof with its following normalization qualification. No full-paper proof audit,
application of its double Rankin–Selberg criterion, or growing-field
correlation estimate is claimed.

## 17. An explicit unit-orbit input for a Hilbert Petersson formula

Hamieh–Tanabe,
[*Determining Hilbert Modular Forms by Central Values of
Rankin–Selberg Convolutions: The Level Aspect*](https://tildesites.bowdoin.edu/~ntanabe/level-aspect.pdf),
author version dated March 3, 2016, gives the all-component
Petersson formula in Proposition 1.3. Its space has trivial
central character and $`K_0`$ level; parallel weight two is
included. Section 6.2 estimates its Bessel and positive-unit
sum using field-dependent balancing from Lemma 1.1.

The [supporting unit estimate](uniform-positive-unit-bessel-sum.md)
uses the classical positive-unit height gap and a translated
norm-ball packing argument. Its explicit bounds UP5–UP6
avoid that balancing constant. With $`\delta=49/100`$, the
combined positive-unit and finite square-class sum has a
degree-exponential base strictly below eight. This does not
bound the other ideal or finite-type terms, and it does not
remove the actual adapted-cusp diagonal or coefficient Gram.
No lower genus-theta correlation follows from it.

Actual reads: the coordinating and tensor researchers read
the setup and Proposition 1.3 on printed pp. 3–6, and Section
6.2 on pp. 13–14 through equations (6.2)–(6.5) and the following
ideal estimate. Both checked the complete supporting argument;
no full-paper proof audit or uniform bound for the whole
Petersson formula is claimed.

The [direct hyperplane-convolution refinement](hyperplane-unit-bessel-bound.md)
now integrates the actual product majorant before estimating
its logarithmic translates. An exact hyperplane ball volume,
tilted convolution and Bessel Parseval give HC7–HC8: at
$`\delta=49/100`$, the combined unit and square-class factor
has exponential base strictly below three. It applies for
every positive tuple of archimedean arguments and introduces
no extra square-class count. The coordinating, tensor and
three-flow researchers read both complete strengthening
drafts. This improves that factor only; it does not supply
the actual projected spectral moment.

The [actual cusp and Whittaker calculation](cusp-and-whittaker-source-cost.md)
now retains the scalar compact mass and unit-square coefficient
dependence. At an odd relative-unimodular place, its literal
Whittaker diagonal is
$`q^{\delta/2}(1-\chi_4(\varpi)q^{-2})`$ in self-dual measure.
The compact cyclic module is the full induced module at that
place; these facts do not yield a global projected spectral
moment. UC9 states only a conditional whole-space budget and
retains a positive power of the field discriminant.
The coordinating and three-flow researchers read both complete
UC/WD drafts and their exact normalization dependencies.

## 18. A conditional matrix-method screen

[*The Alpöge–Claude proof of the Riemann hypothesis explained
for the Riemann zeta function*](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf),
version 2, working draft dated November 22, 2026, explicitly
leaves its main inequality conditional on thirteen hypotheses.
Its elementary matrix lemma in Section 6.9, equations
(II.65)–(II.66), needs first- and second-moment estimates for
the actual maps; the automorphic estimates are quoted.
The theta eigenvalue statement (III.62) assumes (E1)–(E7),
including actual-test Rallis identities, finite indices,
mass estimates and Hecke spanning.

Actual screen: the tensor researcher read pp. 1–3, 55–56,
79–80, 132, 185 and 205. The coordinating researcher also
read the frontmatter and the normalization passages on
pp. 132, 185 and 205. No full proof audit, RH or GRH premise,
or new estimate for the present period-product vector is
imported.

## 19. The exact mixed kernel and finite norm-torus averaging

The [mixed genus-theta calculation](mixed-genus-theta-kernel.md)
retains the actual compact average and affine midpoint phases.
Its diagonal odd-place factor is
$`D_S^{-1}\exp(o_B(d))`$; this does not remove the absolute
different. The supporting finite-field calculation uses classical
Gauss and Jacobi identities and proves its exact radial spectrum.
The finite-ring unit-circle bound uses elementary stationary phase
above depth one and the classical Weil bound at depth one.

The latter external statement is
[Conrad, introduction equation (1)](https://kconrad.math.uconn.edu/articles/kloosterman.pdf),
which covers every finite field. The tensor, coordinating and
three-flow researchers visually read that actual first page;
they do not claim a full audit of the external proof.
The coordinating researcher also read the proofs of Gauss and
Jacobi identities in
[Kowalski's September 14, 2021 notes](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf),
printed pp. 17–18 and 23–24, Propositions 2.4 and 2.13.

An elementary six-step Haar comparison gives a uniform
$`7/9`$ contraction at odd residue cardinality, modulo the
**full commutant**. It remains valid at every ring depth.
This retains old blocks, multiplicities and seed weights.
The actual tensor product dephases total norm, so the finite
channel does not by itself lower-bound its coherent correlation.

Gurevich–Hadani,
[*Bounds on certain higher-dimensional exponential sums via the
self-reducibility of the Weil representation*,
arXiv:math/0612765v2, February 8, 2010](https://web.ma.utexas.edu/users/hadani/selfReducibility.pdf),
supplies a separate finite-field method for irreducible maximal
symplectic tori. The coordinating researcher read its introduction,
pp. 1–5. Our norm-one torus acts reducibly on the relevant doubled
space, and the common-different quotients are finite rings.
No bound is imported from that theorem for this source.

All four supporting written arguments received complete independent
mathematical review. They identify local operations and costs; they
do not supply the missing source-specific lower norm or inverse energy.

## 20. The actual correlation and a subexponential unit ensemble

The [cyclic correlation calculation](cyclic-correlation-and-unit-ensemble.md)
uses the literal two-chart Weil coefficients to obtain a tensor Gram
whose absolute off-diagonal row sum is $`1/q`$. With probability
compact Haar, its lower factor is exactly $`q^\delta`$ multiplying
the simultaneous binary–auxiliary correlation. Tensorization retains
the common different and the subsequent scalar evaluation Gram.

The same note classifies positive-unit auxiliary rescalings after
the actual norm-one genus average. Global norm ratios give a finite
unitary discriminant-module isometry and a permutation of the packet.
The distinct sections are indexed by
$`O_F^{\times,+}/(O_F^{\times,+}\cap N_{A/F}(A^\times))`$.
The cyclic Hasse norm theorem bounds their number by $`2^t`$,
where $`t=o_B(d)`$ counts the ramified auxiliary places above three.
Their nonconstant Fourier supports are disjoint, but the actual binary
weight can still couple them additively.

Actual source read: the tensor, coordinating and three-flow researchers
read [Milne, *Class Field Theory*, v4.03](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
Chapter VIII, Theorem 3.1 and its complete short proof, printed p. 234,
from the cached primary version. They also read both complete
supporting drafts and reopened the relevant MR/MO local proofs.
The unit twists retain the stated source scales, orbit-rank and marked
density bounds, with each actual quaternion algebra and energy operator
kept separately. No quantitative lower correlation is imported from the
norm theorem or inferred from character orthogonality.

## 21. A quaternion auxiliary and an absolutely convergent scalar value

The [rank-six quaternion construction](quaternion-auxiliary-rallis-interface.md)
has holomorphic parallel weight three and signed character
$`\eta_{E/F}`$. Its standard value is at two, with good denominator
$`\zeta_F(4)L_F(3,\eta_{E/F})`$. Every maximal quaternion order has
two polar-unit directions, including at division and dyadic places.
After the exact local scalar conjugation, the actual bad factors have
only polynomial depth cost. Together with finite temperedness and the
fixed-argument Euler estimate, this proves
$`\|\mathcal A_6\|\le\exp(o(d))`$ for the evaluated scalar operator.
It does not bound the full coefficient operator.

Actual source reads for this application include
[Gan–Qiu–Takeda v3](https://arxiv.org/pdf/1207.4709v3), Section 2.5,
Theorem 7.1 and Sections 11.1–11.7 including Theorem 11.4's proof;
[Voight v1.0.7u](https://jvoight.github.io/quat-book.pdf), Theorem 13.3.11
and its proof, printed pp. 200–201, and the trace/discriminant formulas
and proofs on pp. 238–241; [Labesse–Schwermer v2](https://arxiv.org/pdf/1812.03033v2),
the chosen-center construction and Theorem 5.2.2 with proof; and
[Blasius](https://arxiv.org/pdf/math/0511007v1), Theorem 1 and Section 2.2.
The source is the actual weight-three constituent; no unrelated
automorphic extension is substituted.

The full definite auxiliary packet uses proper-isometry weights
$`1/w_i`$. [Kirschmer–Nebe](https://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/quaternary.pdf),
Section 2, Proposition 3.2 and Theorem 6.4 with their stated proofs,
were actually read and matched to this packet. Their mass formula gives
$`m_H=2D_F^3R_B^2(16\pi^4)^{-d}\exp(o(d))`$, retaining the quaternion
ramification. The fixed-group arithmetic Margulis theorem gives
disjoint dimension-five collars and a mass-weighted tube inequality.
For $`B_0=(-3,-1)_{\mathbb Q}`$, the
[literal marked-density comparison](quaternion-marked-density.md)
also matches the actual norm-lattice stabilizer to the relevant
connected Spin parahoric, retaining the exceptional enlargement and
spinor image. The actual source reads are Gan–Hanke–Yu,
[*On an exact mass formula of Shimura*](https://web.math.princeton.edu/~jonhanke/Web-02/Mass-Formula-of-Shimura/shimura-mass.pdf),
equations (2.6)–(2.12), Section 6 and Table 3, and
[Belolipetsky–Emery v2](https://arxiv.org/pdf/1001.4670v2),
Sections 2.1, 2.6 and 2.7. The local factors and physical Haar
conversion yield an upper bound for $`(\mathcal V_G/m_H)N_*`$ with
factor $`D_F^{-1}`$ and complete cancellation of $`R_B`$.
The [actual compact-orbit proof](quaternion-auxiliary-orbit-rank.md)
then bounds the unchanged seed's realized rank by
$`256^d\exp(o(d))`$. It uses the literal dyadic line fixer, the
rank-six residue orthogonal count, an actual-solution Jacobian count
and the equal-determinant quaternion matrix-pair image. The
[wider physical band](wide-elliptic-hilbert-band.md) improves the
coefficient constant to $`C_w<220`$ through an exact lower-row
packing argument and a rational Taylor certificate. These are
supporting written calculations with independent complete reviews,
not new external theorem imports.

After the rank is included, the actual period-two energy cost is at
most $`4\pi^2\rho_{\mathfrak m}D_F^{-1}
[3C_w/(8\pi^4)]^d\exp(o(d))/\eta_{\rm gen}`$, where the bracket is
less than $`7/8`$. Keeping the period factor in the tube inequality
shows that $`\eta_{\rm gen}\ge L D_F^{-1}\exp(-o(d))`$ would suffice
along hypothetical Salem sequences tending to one. This lower bound
for the actual projected genus product remains unproved. Neither the
scalar norm estimate nor the finite orbit count supplies it.

## 22. A single binary character and a uniform edge estimate

The [joint binary–quaternion packet](joint-binary-quaternion-packet.md)
uses the original line-covariant character on the maximal binary
compact. The positive vector-fixer classes collapse exactly from
$`2h_E`$ to $`h_E`$. Summing the joint disjoint tubes gives
$`h_Em_H`$, while the normalized character lift has leading
coefficient $`2/(h_EL)`$. The note retains the resulting
$`h_E^2`$ source rescaling and leaves the sufficient
$`h_E\eta_\tau\ge L D_F^{-1}\exp(-o(d))`$ lower bound open.
It does not declare the literal binary vector a normalized
$`\mathrm{GL}_2`$ newform.

The [uniform tempered edge estimate](uniform-tempered-edge-lower-bound.md)
adapts the positive auxiliary product of
[Hoffstein–Ramakrishnan, *Siegel zeros and cusp forms*](https://www.its.caltech.edu/~dinakar/papers/siegelZeros%26CuspForms-HR.pdf).
The coordinating researcher read printed pp. 284–288, including
the full ramified positivity proof, and pp. 299–303, including
Theorem C's lower-value argument. Both independent reviewers
read the former passages. The original lower-bound theorem
is over $`\mathbb Q`$. The new supporting argument uses its own
strip-Poisson estimate and the proved sparse-prime Euler bound
to retain all field and conductor dependence.

The symmetric transfers and their possible cusp decompositions
are external inputs from
[Kim–Shahidi, *Cuspidality of symmetric powers with applications*](https://www.math.purdue.edu/~fshahidi/articles/Kim%20%26%20Shahidi%20%5B2002%2C%2021pp%5D---Cuspidality%20of%20symmetric%20powers%20with%20applications.pdf),
Sections 2.2, 3.2 and 3.3. The coordinating researcher read these
setups and Theorem 3.3.7's statement; the tensor and five-flow
reviewers also read its displayed proof. Their original transfer
proofs were not rederived. The complete supporting UL argument
was independently read and passed, including the four adjoint
factors, ramified Euler terms and explicit derivative comparison.
It proves $`|L(1,\pi)|\ge Q^{-\varepsilon}\exp(-o_\varepsilon(d))`$
under its exact analytic hypotheses. Actual finite-section matching,
local test factors and the overlap conversion remain separate.

## 23. Product-norm sources and their limits

[Nordentoft, *Wide moments of L-functions I: Twists by class group
characters of imaginary quadratic fields*, arXiv:2105.09130v2](https://arxiv.org/pdf/2105.09130v2),
October 14, 2021, Proposition 5.3, bounds the product norm of
normalized holomorphic Hecke eigenforms over $`\mathbb Q`$ from
below using a dominant cusp Fourier term. Its constant depends
on the fixed level. The coordinating researcher read the
introduction, that proposition's complete proof and Remark 5.4,
printed p. 21, which connects the question to non-localization.
The binary packet here is coherent, its partner is genus
Eisenstein and the field varies; no such uniform transfer is
asserted.

[Finski, *On the metric structure of section ring*,
arXiv:2209.03853v2](https://arxiv.org/pdf/2209.03853v2),
September 29, 2022, studies high powers of a fixed ample line bundle
on a fixed compact manifold. The coordinating researcher read the
setup, quotient norm (1.9), Theorem 1.1 and Theorem 3.2's
$`L^2`$ statement. The approximate isometry concerns the quotient
by the multiplication kernel; it does not lower-bound the angle
of a prescribed decomposable tensor to that kernel. Neither a
full proof audit nor a transfer to this noncompact, fixed-weight,
varying-field source is claimed.

[Constantinescu–Nordentoft, *Non-vanishing of Geodesic Periods of
Automorphic Forms*](https://doi.org/10.1007/s00039-025-00715-z),
GAFA 35 (2025), was read by the coordinating researcher at the
publisher introduction, Theorems 1.3 and 5.1 and the graph-transfer
discussion. Its quantitative small-period result counts long
geodesics for a fixed Maaß form on the modular quotient. The
holomorphic statements also use a fixed Fuchsian quotient.
No growing-field estimate for this shrinking cycle or chosen
theta product is inferred; the full graph-transfer proof was
not read.

## 24. Recent zero-free statements retain degree dependence

[Thorner, *Power sums and Siegel-type zero-free regions for
L-functions*, arXiv:2608.12257v1](https://arxiv.org/pdf/2608.12257v1),
August 12, 2026, retains the field in the constants of its
standard lower bound, and also a fixed second representation
for its Rankin bound. The coordinating researcher read the
introduction, Theorems 1.1–1.2 and dependency remarks. No
varying-field uniformity is inferred from those statements.

[Harcos–Thorner, *Tatuzawa's theorem for Rankin–Selberg
L-functions*, arXiv:2508.10844v3](https://arxiv.org/pdf/2508.10844v3),
January 18, 2026, has constants depending on the two ranks,
$`[F:\mathbb Q]`$ and $`\varepsilon`$, and at most one exceptional
twisted $`L`$-function. The coordinating researcher read the
introduction, Theorem 1.1, Remarks 1.2–1.3, Corollary 1.4 and
Remark 1.5. The statement does not provide the required asymptotic
control of its degree-dependent constant.

[Wattanawanichkul, *A metric approach to zero-free regions for
L-functions*, arXiv:2504.05606v3](https://arxiv.org/pdf/2504.05606v3),
June 4, 2026, Theorem 1.1 uses the explicit denominator
$`33(2m+3)\log(C(\pi)(3+|t|)^{m[F:\mathbb Q]})`$ and allows
a possible single simple real zero for self-dual $`\pi`$.
The coordinating researcher read the introduction and
Theorems 1.1–1.3 from that version. The constant differs from
the earlier version quoted in the January 2026 paper.
None of these three complete external proofs was audited here,
and no exception exclusion or lower theta norm is imported.

## 25. Literal local Rankin factors and the determinant-one source

The [compatible determinant realization](compatible-theta-rankin-realization.md)
constructs the actual binary theta lift times proper-genus theta,
with the original coefficient and finite vectors. The source is
[Popa, *Central values of Rankin L-series over real quadratic fields*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf),
Sections 2.1, 2.3--2.4 and 4.1--4.2. The author and coordinating
reviewer read the actual general-field constructions and complete
SO unfolding in Proposition 4.1.2. The displayed extension from
the rational-field Section 4.1 to this $`F`$ is proved in the note;
later restricted newvector norm formulas are not imported.

The [conductor estimate](compatible-rankin-conductor.md) uses
[Miyauchi--Yamauchi, arXiv:2107.08130v2](https://arxiv.org/pdf/2107.08130v2),
Theorems 1.1--1.2 and their principal-congruence calculations,
with the actual source's special-linear fixer and central character.
The statement and Sections 2--3 proofs were read by the author,
coordinating and independent five-flow reviewers. The saved
base-change and finite-tempered inputs supply a positive standard
value $`D_F^{-\varepsilon}\exp(-o_\varepsilon(d))`$. This is a
standard-value bound, not a lower theta-product norm.

The [split compact section](split-quaternion-rankin-section.md) and
[common-different factor](common-different-rankin-factor.md) are
direct same-vector calculations. The
[all-place transport and division calculation](relative-rankin-transport-and-division.md)
gives the exact division-prime factors $`q^{-1}`$ or
$`(q+1)/q^2`$, retaining the actual unit-index scalar. Its source
classification uses [Casselman, *The unramified principal series
of p-adic groups. I. The spherical function*](https://www.numdam.org/item/CM_1980__40_3_387_0.pdf),
Propositions 2.1--2.6 and their proofs, printed pp. 394--396,
actually read by the author and five-flow reviewer. The coordinating
review checked the displayed direct calculation and Popa's actual
Weil and power-series passages; it does not claim a fresh Casselman
proof audit.

[Simultaneous quadratic normalization](coupled-quadratic-source-normalization.md)
removes the ambient character's extrinsic ramification from the
paired integral without changing the global parameters. Common
right line covariance is enough for the exact
[determinant-one Fourier sum](determinant-slice-rankin-fourier.md).
Consequently every odd relatively unramified place has the displayed
positive scalar formula, including all permitted determinant twists.
Relative-ramified and dyadic local factors and the final lower norm
remain quantitative gates. Section 27 records the now-explicit
archimedean and global normalization.

## 26. The direct probability-norm budget

The [direct norm reduction](direct-probability-norm-budget.md)
computes the source volume as
$`D_F^{3/2}\zeta_F(2)/\pi^d`$ with full finite compact mass one.
It uses [Voight, *Quaternion Algebras*, v1.0.7u](https://jvoight.github.io/quat-book.pdf),
Section 29.8 and Theorem 29.11.3. The coordinating and five-flow
reviewers read the actual self-dual measure definitions and complete
split-case Tamagawa calculation; the tensor researcher also read
the complete latter proof. The differential and real/final-source
measure conversions are written explicitly in PN1--5, without a
class-number assumption.

Multiplication of the saved source, marked-density, genus-mass and
orbit constants gives the sufficient target
$`h_EL S\ge c^d\exp(-o(d))`$ for any fixed $`c>9/(2\pi^3)`$,
where $`S`$ is the actual determinant-one probability norm.
The target is unproved. A $`D_F^{-\varepsilon}`$ standard-value
bound alone is insufficient when $`\log D_F/d`$ is unbounded;
the local and global normalizations cannot be omitted from that
comparison. No claimed uniform period theorem from the literature
has been substituted for this remaining inequality.

## 27. The exact global pairing and the full class covariance

The [global probability unfolding](global-rankin-probability-normalization.md)
uses the actual projective differential, signed real Iwasawa measure
and trace-self-dual finite measures. The author, coordinating and
five-flow reviewers read
[Ono, *On Tamagawa Numbers*](https://www-fourier.univ-grenoble-alpes.fr/~panchish/ETE%20LAMA%202018-AP/Borel_Algebraic%20Groups%20and%20Discontinuous%20Subgroups.pdf),
printed p. 128, Section 4, Examples (1)--(2), including the projective
Tamagawa value. They also read the setup and full displayed proof of
[Popa's Proposition 4.3.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf),
printed pp. 843--844. The note derives the general-field unfolding
with its literal section; it does not import restricted test-vector
formulas or claim to audit the full Tamagawa theorem.

The resulting prefactor is exactly
$`(16\pi)^{-d}/(h_ELD_F^2\zeta_F(2)^2)`$. The determinant-one
formula retains the finite quadratic-character sum and every residual
local contraction. Positivity of the standard values does not make
those contractions have a common phase or bound the product norm.

The [quaternion-class covariance](quaternion-class-covariance.md)
keeps the original seed, scalar evaluation and mass-weighted tubes
while varying the period functional over the full proper genus.
Its centered auxiliary theta image is cuspidal at all cusps, by
the written zero-vector and modular-commutation argument.
The sufficient target is now
$`h_EL\lambda_{\max}(T^*T)\ge(1/4)^d\exp(-o(d))`$.
This is an unproved lower bound for an actual multiplication operator.
The covariance trace and its effective rank remain distinct from
the geometric Schwartz-orbit rank. No quantitative Shimizu image
or suitable-vector theorem is imported.

## 28. Choosing auxiliary ramification inside the relative discriminant

The [quaternion source-choice proof](quaternion-ramification-source-choice.md)
uses [Voight, *Quaternion Algebras*, v1.0.7u](https://jvoight.github.io/quat-book.pdf),
Main Theorem 14.6.1, printed p. 223. The author, coordinating
and five-flow reviewers read the actual classification statement
and proof pointer; they do not claim a fresh audit of its complete
class-field-theoretic proof. Even degree permits a totally definite
quaternion algebra split at all finite places. In odd degree,
one finite place ramified in $`E/F`$ supplies the parity correction.

The written local proof counts the actual division-order isometry
image and compares the marked lattice to a maximal lattice at a cost
bounded by a fixed power of the relative discriminant, including
dyadic places. The saved source, orbit, proper-mass and marked-volume
proofs then retain their exponential constants, with
$`R_B=\exp(o(d))`$. This makes the sufficient target
$`h_EL\lambda_{\max}(K_B)\ge(1/16)^d\exp(-o(d))`$ for the new
actual covariance. No such lower bound, comparison with the old
covariance, or result for the odd-degree everywhere-finitely-unramified
case is inferred.

## 29. Actual binary multiplication and the centered theta scale

The [binary multiplier and centered covariance proof](binary-multiplier-and-centered-covariance.md)
derives its cusp estimate directly from integral traces, a real
group neighborhood retaining its compact-angle arc, and positive
Fourier-frequency packing. Its actual finite line fixer has inverse
mass at most $`16^d\exp(o(d))`$ after different transport.
No fixed-field Bergman or supnorm theorem is substituted for these
written, degree-explicit estimates.

The auxiliary operator uses the already-reviewed GQT rank-four
Rallis and CW probability conventions, with an explicit distinction
between the unit seed and $`1_{2O_B}`$. The actual adjoint conductor
and the saved UL upper-bound argument then give
$`h_EL\lambda_{\rm c}\le(3/80)^d\exp(o(d))`$.
The author, coordinating and five-flow reviewers read both complete
proofs and reopened their used source-normalization dependencies.
External theorem audits retain the scopes recorded in those notes;
no new full external proof audit is claimed here.

For the even-degree finite-split quaternion source, the exact
mean/centered operator split makes the $`16^{-d}`$ sufficient
covariance target equivalent to the still-unproved genus-mean
product target at that exponential precision. The centered estimate
also applies to the original $`B_0`$. It does not transfer to the
new odd-degree source or to arbitrary binary-class superpositions.

## 30. The full binary class space and its principal cusp window

The [all-binary covariance proof](all-binary-genus-covariance.md) uses
the saved Hecke separation of binary characters modulo inversion.
Its synthesis operator has squared norm at most twice the largest
character-lift norm. Applying the written SU evaluation estimate to
the whole image bounds the sum of squared character values without
summing individual suprema. This retains
$`h_EL\lambda_{\rm c}\le(3/80)^d\exp(o(d))`$ for the entire
binary-by-centered-auxiliary tensor domain, with the same probability
weights, actual seed and mass-weighted tube inequality.

The author, coordinating and five-flow reviewers read both complete
arguments and reopened the used HO, RN, JP, QV, CQ/SU, UC, PN, CT,
QP and LF passages. No new external theorem is imported. The
weight-three cusp measure retains its finite line mass and the
group-to-base factor two. Assigning each relative norm ideal to its
unique norm-one packet class bounds the complete unchanged
$`N\eta<5^d`$ window on that disjoint cusp, uniformly over binary
coefficients. The resulting upper bound concerns only that
specified contribution.

For the even-degree source the remaining sufficient target is the
same $`16^{-d}`$ lower bound for multiplication of the entire binary
theta image by the genus mean. Neither that lower bound nor a bound
for the other cusp and Fourier contributions is inferred. The
centered extension retains the original and even-degree source scope.

## 31. The different scalar and the specified compact fiber

The [literal genus-section calculation](genus-different-and-compact-fiber.md)
is an exact right translation with scalar $`D_F^{-1}`$; the actual
specified-fiber squared product norm retains $`D_F^{-2}`$.
Hecke's theorem that the different class is a square in the ordinary
ideal class group permits a rational/central/determinant-one/compact
factorization. The coordinator and five-flow reviewer read Simon's
Theorem 5, printed page 824, in the [primary paper](https://www.numdam.org/article/JTNB_2008__20_3_811_0.pdf).
This is an exact statement-level use of the classical theorem, not a
new audit of Hecke's proof or a narrow-class assertion.

The actual direct-character binary section transforms by a unit phase
under finite norm units, while the auxiliary indicator is fixed.
Thus at most $`2^{d+r_E}=2^d\exp(o(d))`$ unit/sign representatives remain.
The norm is on one actual representative, not their average or maximum.
All three researchers read the complete DG/DH arguments and saved proof.
Neither a lower norm nor an extension to arbitrary binary coefficients
is inferred from this direct-character calculation.

## 32. Non-split moments and the short-period localization question

The [new primary-source screen](non-split-moments-source-screen.md)
records Yang's [arXiv:2610.22728v2](https://arxiv.org/abs/2610.22728v2)
and Khayutin's [arXiv:1901.06710v2](https://arxiv.org/abs/1901.06710v2),
with exact passages read and PDF hashes. Yang supplies toric spectral
reciprocity for arbitrary quadratic extensions, but its quantitative
application has base-field-dependent constants and its nonvanishing
proportion concerns CM extensions. Khayutin's principal-class cusp
escape uses the absolute regulator and degree-dependent constants.
These are possible methods for a new estimate, not an estimate for
our genus multiplication operator.

The old binary line has primitive real period $`L`$. A test with
nontrivial definite-place angular characters has additional monodromy
under the same unit: its real frequencies form a shifted progression.
Short period controls their spacing, but does not identify a zero mode.
The exact finite vector, angular type, torus measure, determinant fiber
and spectral remainder must still be matched. No positive contribution
or field-uniform bound is extracted from these sources here.

## 33. Compatible characters for the full binary compact fiber

The [all-binary compact-fiber argument](all-binary-compact-fiber.md)
works on the full compact norm-one adelic quotient. Its two-torsion
classes are represented by local scalar signs, which every packet
character kills. Extending a character from the subgroup of squares
produces a finite-order square root; the existing odd quadratic
character removes the remaining primary real sign. Its Hilbert–90
pullback is a Hecke extension trivial on the base ideles and infinity.
No square root in the original finite class group is assumed.

The classical compact-character extension input is
[Dikranjan, version 26 February 2018](https://users.dimi.uniud.it/~dikran.dikranjan/ITG.pdf),
Corollary 11.3.4 and Lemma 12.4.11(a). The author, coordinator and
three-flow reviewer read those statements and their displayed short
proofs, not the entire Pontryagin-duality development.
They also read the complete new argument and its actual GS/AC/DG/DH
normalization interfaces.

The resulting theta extensions share the actual central character.
Their norm-unit phases give a diagonal unitary on the probability
binary coefficient space, so the all-binary mean operator has the
same exact $`D_F^{-2}`$ reduction to one specified compact unit/sign
fiber. No class-number loss is introduced. Neither equality between
the remaining fibers, a controlled conductor for the freely chosen
extensions, nor a lower genus-product norm is inferred.

## 34. A literal positive holomorphic toric coefficient

The [finite-split genus calculation](holomorphic-toric-genus-coefficient.md)
matches the actual relative-character quaternion section to a
weight-two Godement test. Its real transforms require definite angular
exponent two; compact character extension constructs globally existing
Hecke characters with these angles and no finite ramification.
The literal finite order integrals have positive correction factors.
Their indices cancel the chosen generator and relative discriminant,
leaving the exact factor
$`\pi^{d-1}/(4^d\sqrt{D_F}\zeta_F(2))`$ times the primary transform
and a positive finite Hecke value at one.

The author, coordinator and three-flow reviewer directly read
[Yang, arXiv:2610.22728v2](https://arxiv.org/html/2610.22728v2),
Sections 1.7.1, 2.1, 2.5 including the single-series unfolding,
and 3.1.1. The source supplies measure and section conventions
and the single Eisenstein Hecke identity. The holomorphic test and
the stated local calculations are written in the new proof;
no full Motohashi theorem or remainder estimate is imported.

The author, coordinator and five-flow reviewer read the complete
frequency argument and the theorem statement in
[Voutier, arXiv:1211.3110v1](https://arxiv.org/pdf/1211.3110v1),
PDF page 3, with its height convention on page 1. The classical
degree-dependent bound makes the cost of an adjacent shifted
frequency subexponential at the one distinguished real place.
This is not a full audit of Voutier's proof.

The complete HZ and VF arguments received the independent reviews
recorded in that note. Their scope is the even-degree quaternion
source split at every finite place and an explicitly translated
toric coefficient. The actual product still retains its
$`D_F^{-2}`$ specified-fiber scalar. No bounded comparison with
the all-binary genus multiplication norm, or lower bound for that
norm, follows from this coefficient alone.

## 35. Quantitative norm-one projection and modular dual criteria

The [norm-one toric continuation](norm-one-toric-lower-bound.md)
proves $`L_E(1,\lambda)\ge D_E^{-\varepsilon}\exp(-o_\varepsilon(d))`$
for the actual finite-unramified angular characters. Exactly two
gamma factors have growing imaginary shifts. The uniform strip and
derivative calculation, followed by the positive $`3`$–$`4`$–$`1`$
product, supplies the bound without importing a fixed-field
zero-free constant. The classical Hecke analytic inputs and the
earlier HZ/UL/LF/VF read scopes are retained; both complete new
arguments received author and independent written-proof review.

The literal local order integrals are nonnegative for every
quadratic norm twist, including ramified twists. Averaging the actual
integrand over the norm-one image gives a function on a finite quotient
of the possibly infinite exponent-two determinant quotient.
Probability Fourier projection therefore proves
a positive coefficient on the specified norm-one unit/sign fiber,
with lower bound
$`D_F^{-1/2-\varepsilon}(\pi/4)^d\exp(-o_\varepsilon(d))`$.
No favorable fiber or division by a binary theta value is used.

The [modular dual certificate](source-specific-modular-dual-certificate.md)
records the precise coefficient-Riesz Gram majorant needed for the
actual genus multiplication operator. Its source ledger distinguishes
the CKMRV periodic Poisson proof and interpolation statement, the
Radchenko–Viazovska and Radchenko–Stoller theorem statements, and the
complete six-page Romik modular-inequality proof. Those classical
inputs are not a proved Hilbert Petersson Gram estimate. The new
toric dual likewise retains its full global Gram and a binary-weighted
correlation term. Neither quantitative obligation, nor a genus-product
lower norm, follows from the positive unweighted coefficient.

## Status

This ledger identifies usable inputs and exact missing comparisons.
The [arithmetic collar estimate](arithmetic-collars-and-theta-energy.md) supplies a proved uniform geometric consequence; the
[spectral and cyclic-source construction](spectral-trimming-and-cyclic-source.md) supplies a separate exact source interface.
The required overlap, compressed inverse, or actual coupled
energy bound remains unproved. The source-specific constructions
remain Salem-only; the original full reciprocal-signature objective
is retained.

The [maximal-order auxiliary source](maximal-order-auxiliary-source.md)
now separates a proved density and orbit-rank estimate from the
remaining requirement along a hypothetical Salem sequence tending to one:
a cyclic period-two source with $`E_+(h)\le4^d\exp(o(d))`$.
The literature statements above have
not supplied that quantitative energy bound.
The TS/PC/AL/DS application controls the evaluated scalar operator.
OP retains the exact source-specific lower-norm obligation; MP
and HT give a further exact packet gain. In the resulting
normalized notation, a sufficient remaining target is
$`h_A\eta_{\rm av}\ge4^{-d}\exp(-o(d))`$. This target,
and the more precise coupled GC12 target above, remain unproved.
No Salem gap is established here.
