# Lean proofs submitted through GitHub

Among the 344 ranked results, 247 have complete Lean proofs, 65 have partial proofs and 32 have none. The review moved 8 results from none to complete, 3 from partial to complete and 5 from none to partial.

The ranks refer to the [catalogue before this review](https://github.com/1337isnot1337/solved-conjectures/blob/5255a654c321d168a8061262a6f13abf58984371/README.md). We compared the published statements with the checked declarations and their definitions. A complete proof covers the ranked claim. A proof of a case or a step in the argument earns partial credit. A related result alone leaves the status unchanged. The unranked entries below retain their original mathematical scope.

The [proof register](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/README.md#reproduce-the-checks) records the checks against the original goal types, the axiom audits and kernel replay on Lean 4.33.1. A mission definition can have a proof submitted directly through GitHub. The Prove2Me links below identify final accepted submissions. The result pages credit the original arguments, earlier work and other formalizations.

## Rank 21

[Regular-simplex sphere covering conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplex-sphere-cover/README.md) · **Partial**

For every dimension at least five, a cover of the unit ball by one more set than the dimension improves strictly on the regular simplex. Restriction gives a sphere cover. Optimality in dimension four and the stability and asymptotic estimates remain open in Lean.

- [`Prove2MeSimplexCover.improve_ball_cover`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/improve_ball_cover.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/simplex-sphere-cover/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)

## Rank 52

[Erdős’s triangle degree-sum problem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1033-triangle-degree-sums/README.md) · **Related**

The cut inequality assumes an independent set and extra bounds on degrees. The proof of the triangle degree-sum theorem does not use this lemma. Stephen White’s separate formalization concerns the full graph theorem.

- [`Prove2MeButterflyCut.sharp_cut_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/sharp_cut_bound.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Prove2Me · @1-13rm0d](https://prove2.me/submissions/9c721c24-f344-4bea-ba50-d0da40179e09)

## Rank 65

[Erdős–Hajnal–Szemerédi independence-ratio problem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-szemeredi-independence/README.md) · **Related**

A bound on the vector chromatic numbers of all finite subgraphs implies countable colorability. The separation example shows why a Hall-ratio bound alone cannot supply that hypothesis. Neither consistency direction follows.

- [`Prove2MeErdosHajnalVectorColoring.hall_separation`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/hall_separation.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/hall-separation.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2860)
- [Prove2Me · @N3thunt3r69](https://prove2.me/submissions/b656fa4f-549e-4fa3-b6d9-53e6a88ccd6f)

## Rank 89

[Tyomkyn–Uzzell’s twin threshold in strong Turán stability](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tyomkyn-uzzell-twins/README.md) · **Complete**

For every fixed forbidden clique size at least three, matching deficit bounds determine the sharp coefficient of n log₂ n up to a linear error. The separate endpoint question is outside this claim.

- [`Prove2MeTwinDeficit.sharp_deficit`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/sharp_deficit.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/tyomkyn-uzzell-twins/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)

## Rank 95

[Hegyvári’s conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hegyvari-floor-doubling/README.md) · **Complete**

The rational-ratio proof gives strong completeness after every finite deletion when the ratio is not a power of two and at least one parameter is nondyadic. The shared proof gives both obstructions. Yingzhe Yu and Kani Chen proved the irrational case earlier.

[@Nickrobbins95](https://prove2.me/submissions/808f4326-89eb-43a4-a3ba-c586fcf360a5) subsequently gave a [single Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/hegyvari-floor-doubling.lean) of the [positive direction for all admissible ratios](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/hegyvari-floor-doubling/goal.lean). We checked the definitions of the two rays, distinct values and arbitrary finite deletion against the statement accepted by Prove2Me. The two obstructions in the shared package complete the classification.

- [`Prove2MeFloorDoubling.rational_ratio`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/rational_ratio.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/hegyvari-floor-doubling/rational-ratio.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hegyvari-floor-doubling/README.md)

## Rank 105

[Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/README.md) · **Complete**

For every finite field and every matrix size at least two, an isomorphism of commuting graphs on noncentral elements gives an isomorphism of rings. The proof does not assume that the other center is a field.

- [`Prove2MeMatrixRingRecognition.recognition`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/recognition.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/akbari-ghandehari-hadian-mohammadian-commuting-graphs/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)

## Rank 108

[Chen–Khare–Sahi's conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chen-khare-sahi-macdonald/README.md) · **Complete**

At q = 1/10 and t = 9/10, the standard monic Macdonald difference for (4,2,0) and (4,1,1) lies outside the Muirhead semiring. The Hall proof includes all rectangular translates. This refutes Conjecture 5 under the stated convention. Evaluation positivity is separate.

- [`Prove2MeCKSMacdonald.all_rectangular_translates`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/all_rectangular_translates.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/chen-khare-sahi-macdonald/all-rectangular-translates.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chen-khare-sahi-macdonald/README.md)

## Rank 119

[Roos–Seiringer's conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/roos-seiringer-kernel/README.md) · **Partial**

The normalized radial kernel is strictly positive at every positive argument and has right limit zero. The scaling step for other chemical potentials remains separate.

- [`Prove2MeRadialDirichlet.positive_kernel`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/positive_kernel.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/roos-seiringer-kernel/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2799)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/f56b7847-196d-4990-81eb-7072eb231607)

## Rank 133

[Alon–Pham’s all-density question for random sumsets](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-sumset-progressions/README.md) · **Partial**

For each fixed progression length at least four in a prime cyclic group, the threshold law holds uniformly in the inclusion probability. The typical longest length in the growing regime remains outside this proof.

- [`Prove2MeRandomSumsetAP.fixed_lengths`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/fixed_lengths.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/random-sumset-progressions/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)

## Rank 141

[Lángi–Wang’s disk-average question for convex tilings](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/langi-wang-convex-tiling/README.md) · **Partial**

The lower mean number of geometric sides is at most six and the upper mean can be infinite. The additional junction-counting and isoperimetric assertions remain outside these proofs.

- [`Prove2MeConvexTilingSideAverages.unbounded_upper_mean`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/unbounded_upper_mean.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/langi-wang-convex-tiling/unbounded-upper-mean.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [`Prove2MeConvexTilingSideAverages.lower_mean`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/lower_mean.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/langi-wang-convex-tiling/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2860)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/91e3ff0a-c00d-40aa-a783-1a3234042ec0)

## Rank 165

[Barrett–Evans–Hall–Kempton’s dandelion conjecture and connected-complement minimum](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/barrett-evans-hall-kempton-dandelion/README.md) · **Complete**

For every order at least four, Lean proves the minimum sum of algebraic connectivities for connected complementary pairs and all equality cases. This includes diameter three. The additional bound on the larger connectivity is separate.

- [`Prove2MeDandelionConnectivity.sharp_connectivity_sum`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/sharp_connectivity_sum.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/barrett-evans-hall-kempton-dandelion/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2884)

## Rank 166

[de Joannis de Verclos’s projective rigidity conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/de-verclos-projective-rigidity/README.md) · **Complete**

Equal finite orientation laws determine a line-null planar probability measure up to projectivity when the first support has Hausdorff dimension greater than one. The proof includes the null exceptional line.

- [`Prove2MeProjectiveRigidity.projective_equivalence`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/projective_equivalence.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/de-verclos-projective-rigidity/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2799)

## Rank 168

[Billey–Konvalinka–Swanson’s tableau local limit conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bks-tableau-local-limit/README.md) · **Complete**

One absolute constant bounds the error in the local Gaussian approximation for every straight shape with nonconstant major index and every integer. The conjectured order of error in Conjecture 8.5 follows.

- [`Prove2MeTableauLocal.uniform_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/uniform_bound.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/bks-tableau-local-limit/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2884)

## Rank 169

[Steinerberger’s closed-geodesic compactness problem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/steinerberger-closed-geodesic-compactness/README.md) · **Complete**

A smooth mean-zero function on each closed orientable hyperbolic surface has an unattained supremum, even for simple closed geodesics. This answers Question 1.3 negatively. Lean also proves attainment on standard flat tori. The separate positive theorems for other manifolds remain outside these proofs.

- [`Prove2MeSteinerbergerFlatTorusLength.unstable_length`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/unstable_length.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [`Prove2MeSteinerbergerFlatTorusLength.exact_attainment`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/exact_attainment.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/steinerberger-flat-torus-length/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2860)
- [`Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/nonattaining_base_function.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/steinerberger-hyperbolic-geodesic-nonattainment/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Prove2Me · @Nickrobbins95](https://prove2.me/submissions/a1e460b3-74aa-4d71-8a80-90f2c04be1fe)
- [Prove2Me · @Nickrobbins95](https://prove2.me/submissions/97d76092-245b-4b6b-b44b-0b53e1347fbc)

## Rank 179

[Steinerberger’s small-average eigenfunction norm question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/steinerberger-small-average-eigenfunction-norms/README.md) · **Partial**

On the two- and three-spheres Lean proves the sharp cumulative bounds for real spherical harmonic bases. These refute the proposed near-linear lower bound. The optimal bounds for individual modes remain outside these proofs.

- [`Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/two_sphere_bound.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/steinerberger-small-average-eigenfunction-norms/two-sphere-bound.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [`Prove2MeSteinerbergerSmallAverageNorm.optimal_cumulative_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/optimal_cumulative_bound.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/steinerberger-small-average-eigenfunction-norms/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)

## Rank 180

[Han’s simultaneous spherical-harmonic saturation question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/han-spherical-harmonic-saturation/README.md) · **Complete**

One real orthonormal basis per degree realizes both sharp growth regimes simultaneously for every basis member and every exponent above two, including infinity, in each sphere dimension at least two.

- [`Prove2MeHanSphericalHarmonics.simultaneous_bases`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/simultaneous_bases.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/han-spherical-harmonic-saturation/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2860)

## Rank 182

[Billey–Konvalinka–Swanson’s tableau log-concavity conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bks-tableau-log-concavity/README.md) · **Complete**

For a uniform random partition, matching exponential bounds in the square root of the size give the failure probability in Conjecture 8.4. Strict interior log-concavity is a stronger statement.

- [`Prove2MeTableauLogConcave.two_sided`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/two_sided.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/bks-tableau-log-concavity/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2884)

## Rank 191

[Bogo–Li’s partial Hasse self-reciprocity conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bogo-li-pi17-partial-hasse/README.md) · **Partial**

For primes other than 2 and 17, Lean proves coefficient reciprocity in the quintic family. The identification with partial Hasse polynomials and the degree drop at 31327 remain outside this proof.

- [`Prove2MeHasseCoefficients.cartier_reciprocity`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/cartier_reciprocity.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/bogo-li-pi17-partial-hasse/goal.lean) · [Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/ef577b8f-620d-4504-b5ed-cc2b1554b349)

## Rank 193

[Parashar’s regular constituent conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parashar-gln-regular-principal-series/README.md) · **Partial**

Lean verifies both triangularity lemmas over a commutative ring. The representation-theoretic reduction and the principal-series conclusion remain outside this proof.

- [`Prove2MeParasharRigidity.triangular`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/triangular.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/parashar-gln-regular-principal-series/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/cf931fb6-b48d-4cd8-827b-93c8109738f5)

## Rank 195

[Djellout–Yang’s Hayashi–Yoshida large-deviation conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/djellout-yang-hayashi-yoshida-ldp/README.md) · **Partial**

Lean verifies the unit-vector Rayleigh bound for the two-gap form. The identification with the covariance problem and the large-deviation counterexample remain outside this proof.

- [`Prove2MeTwoGapVariance.rayleigh`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/rayleigh.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/djellout-yang-hayashi-yoshida-ldp/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/ab20a1da-8ae9-46b0-ae52-c566e06fa094)

## Rank 216

[Pula–Song–Wanless conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pula-song-wanless/README.md) · **Partial**

Lean gives the minimum and uniqueness at and above the threshold, including equality. Below the threshold it proves cohesion. Non-barycentricity below the threshold remains outside the checked statements.

- [`Prove2MePermanentFace.cohesive_below_threshold`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/cohesive_below_threshold.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/pula-song-wanless-permanent-threshold/cohesive-below-threshold.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [`Prove2MePermanentFace.threshold_unique_minimizer`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/threshold_unique_minimizer.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/pula-song-wanless-permanent-threshold/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2860)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/5a69dc54-3ed2-4b0b-a9c9-19aa7620789d)

## Rank 217

[Malek's conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/malek-subpermanent/README.md) · **Partial**

The negative-transform inequality holds in every degree. For degrees from two up to but excluding the order, equality characterizes the uniform matrix. The remaining equality cases, including the permanent endpoint, are outside these declarations.

- [`Prove2MeMalek.proper_degree_equality`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/proper_degree_equality.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/malek-subpermanent/proper-degree-equality.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2866)
- [`Prove2MeMalek.negative_transform`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/negative_transform.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/malek-subpermanent/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/malek-subpermanent/README.md)

## Rank 226

[Merlini–Sala–Sala conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/merlini-sala-sala/README.md) · **Complete**

The absolute tiny Li term divided by the fourth root of the index is unbounded arbitrarily far along the sequence. This refutes the logarithmic and all-epsilon bounds. The separate linear stability question remains open.

- [`Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/unbounded_quarter_power_ratio.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/merlini-sala-sala/goal.lean) · [Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5](https://github.com/1337isnot1337/solved-conjectures/pull/2884)

## Rank 230

[Mobile general position complexity](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mobile-general-position-complexity/README.md) · **Partial**

The threshold, prescribed-start and labelled coverage problems are PSPACE-complete on diameter-two graphs with a strict majority of universal vertices. Membership for unrestricted graphs and the combined labelled prescribed-start theorem remain outside those statements.

- [`Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/mobile_cover_complexity.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/mobile-general-position-complexity/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2884)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mobile-general-position-complexity/README.md)

## Rank 231

[Builder–Blocker general position complexity conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/builder-blocker-general-position-complexity/README.md) · **Partial**

Both starting orders are PSPACE-complete on graphs of diameter two. The Lean languages impose the diameter condition, so membership for arbitrary graphs is still a written argument.

- [`Prove2MeBuilderBlockerGeneralPosition.both_starters`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/both_starters.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/builder-blocker-general-position-complexity/goal.lean) · [Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5](https://github.com/1337isnot1337/solved-conjectures/pull/2871)

## Rank 254

[López Pouso–Segura's conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lopez-pouso-segura-bessel/README.md) · **Partial**

At this checkpoint the direct proofs established the sign, strict monotonicity and limits for E and K. The proof of K derived the estimates for C internally. [The proof accepted on 28 December](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#bessel-weights) now gives C as a separate theorem, completing the three claims.

- [`Prove2MeBesselWeightLimits.e_negative_decreasing`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/e_negative_decreasing.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/lopez-pouso-segura-bessel/e-negative-decreasing.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [`Prove2MeBesselWeightLimits.k_positive_increasing`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/k_positive_increasing.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/lopez-pouso-segura-bessel/k-positive-increasing.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lopez-pouso-segura-bessel/README.md)

## Rank 284

[Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-derangements-limit/README.md) · **Partial**

The proportion multiplied by any fixed positive power of the size tends to infinity. This lower bound does not prove that the proportion tends to zero. The shared package verifies several steps in the proof of the limit.

- [`Prove2MeSeparableDerangements.slower_than_every_power`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/slower_than_every_power.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2916)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-derangements-limit/README.md)

## Rank 285

[Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-derangements-asymptotic/README.md) · **Partial**

Multiplying the derangement proportion by any positive power of the length gives a sequence tending to infinity. Converting this to a statement about the counts also uses the growth of the total number of separable permutations.

- [`Prove2MeSeparableDerangements.slower_than_every_power`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/slower_than_every_power.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2916)

## Rank 296

[Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fmp-cylindric/README.md) · **Partial**

The acyclic 13-cell counterexample has linear coefficient −1/17160 under the relaxed seam convention. The standard periodic-boundary theorem is separate.

- [`Prove2MeFMPCylindricOrderPolynomials.relaxed_seam_counterexample`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/relaxed_seam_counterexample.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/b7f784bc-f13c-4f84-b5a9-9b835f63b86e)

## Rank 297

[Meylender–Thalmaier’s truncated-square conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meylender-thalmaier-truncated-square/README.md) · **Partial**

The strict four-shape covering inequality holds for every admissible truncation and convex body. Lean also checks the competing shapes. Identifying the covering scale with symplectic capacity remains a written step.

- [`Prove2MeMeylenderThalmaierTruncatedSquare.strict_universal_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/strict_universal_bound.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/meylender-thalmaier-truncated-square/strict-universal-bound.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2915)
- [Prove2Me · @Nickrobbins95](https://prove2.me/submissions/dc569776-d903-400e-9ad0-abc4ff78720c)
- [Shared package and earlier checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meylender-thalmaier-truncated-square/README.md)

## Permutation packing cutoff

[Blitvić–Kammoun–Steingrímsson packing cutoff question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blitvic-kammoun-steingrimsson-packing-cutoff/README.md) · **Complete**

For every L at least two, two patterns of length 3L + 1 agree in the first L packing counts and differ at L + 1. This rules out an absolute cutoff. Whether a length-dependent cutoff suffices remains open.

- [`Prove2MeBKSPackingCutoff.delayed_divergence`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/delayed_divergence.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/blitvic-kammoun-steingrimsson-packing-cutoff/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/ddbdae77-64e4-4347-9b5f-ecbad0a268b0)

## Triangle-free bipartization

[Erdős's triangle-free bipartization conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-23-vega/README.md) · **Partial**

For a finite graph with an ordered crown labelling and any nonnegative vertex weights of total mass W, a cut leaves at most W²/25 in monochromatic edges. The [definitions](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeErdos23VegaTemplate.lean) allow missing template edges and count each undirected edge once. Normalization is internal to the proof. The second proof improves the bound to 399/10000 when W = 1 and the edge mass is at most 4/25. The unrestricted triangle-free problem remains open.

- [`Prove2MeErdos23VegaTemplate.weighted_bound`](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/erdos-23-vega.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/erdos-23-vega/goal.lean) · [@Nickrobbins95 on Prove2Me](https://prove2.me/submissions/d715108a-1ed7-4287-a3c8-4cfa0c0a5f7c) · [Accepted dependencies](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#ordered-crowns). Prove2Me verified these files in Lean 4.33.1. The earlier GitHub audit applies to the separate sparse estimate below.

- [`Prove2MeErdos23VegaTemplate.sparse_improvement`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/sparse_improvement.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-23-vega/sparse-improvement.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)

## Four-cycle threshold

[Erdős’s four-cycle threshold conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-85-four-cycle-threshold/README.md) · **Partial**

For powers of two at least 1024 the proof gives the deletion lower bound in the standard affine-polarity model. The broader rigidity and change-of-order statements remain separate.

- [`Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/affine_deletion_barrier.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2818)
- [Prove2Me · @vincentmele](https://prove2.me/submissions/98f7f8d8-d4e2-4b3f-b241-737c21438739)

## Density of the dominant family

[Erdős–Granville–Pomerance–Spiro conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-granville-pomerance-spiro/README.md) · **Partial**

The specified family with two dominant prime factors has natural density (log 2)². The density-zero preimage question remains open.

- [`Prove2MeDivisorSumPreimages.dominant_family_density`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/dominant_family_density.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-granville-pomerance-spiro/dominant-family-density.lean) · [Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5](https://github.com/1337isnot1337/solved-conjectures/pull/2866)

## Unit-distance moments

[Counting planar unit distances by polynomial moments](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-unit-distance-moments/README.md) · **Partial**

The dyadic upper limit gives the two-sided bound for each size at least two and the asymptotic ratio one. The exact finite formula and the continuous exponent require additional arguments.

- [`Prove2MeUnitPlane.dyadic_estimate`](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/mission-proofs/dyadic_estimate.lean) · [Statement](https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/integrations/prove2me/missions/erdos-unit-dyadic/goal.lean) · [Jaaaayden, using Claude Opus 5.6](https://github.com/1337isnot1337/solved-conjectures/pull/2880)
