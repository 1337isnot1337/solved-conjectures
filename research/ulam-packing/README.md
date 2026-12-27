# Ulam's packing problem in three dimensions

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3036,
rank 456 at https://www.proofatlas.ai/open-problems/#problem-ulam-packing-conjecture-for-the-ball.
The global question remains open. Does every convex solid in three
dimensions have supremal packing density at least $\pi/\sqrt{18}$ under
all Euclidean isometries? The inequality permits equality.

## Asymmetric bodies near the ball

The estimate at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RADIAL.md
applies to every convex body sufficiently close to the ball after an affine
change. The lower bound for density relative to the ball is

```math
1+c\,d(K)-(1/2-\kappa)G(K),
```

for absolute positive constants $c$ and $\kappa<1/2$. Here $d(K)$ is the
relative symmetric difference from a nearest equal-volume ellipsoid, with
an infimum used in the definition. The quantity $G(K)$ is the relative
volume increase on replacing the body by its half difference body.
Section 6 proves the comparison with the ball if the odd part of the
support function satisfies a small curvature bound. The even part may
be nonsmooth. The sign in the remaining cases is open.

## What a counterexample would require

The argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ROUGHNESS.md>
bounds the angular scale of the remaining obstruction. Normalize the
centroid, volume and second moments as in the radial estimate. Write $L$
for the mean absolute radial error from the unit ball and $F$ for its
odd part. Assume $L>0$.

If no double-lattice packing beats the sphere density by a fixed small
multiple of $L$, then $F$ must have integral norm at least $cL$ in the
band of spherical harmonics of degrees between $b/\sqrt L$ and
$A/\sqrt L$, for absolute positive constants $b,c,A$. At every fixed
separation between $\sqrt L$ and $\pi$, a positive fraction of direction
pairs must see differences of order at least $L$ in $F$. This gives the
desired density gain, for example, when a sequence of odd parts can be
approximated in integral norm to error $o(L)$ by polynomials of degree
$o(1/\sqrt L)$. This argument does not exclude the required oscillations.

## A uniform result for rounded bodies

The proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/UNIFORM.md
gives an absolute threshold $T$. If $C$ is a nonempty compact
convex set, $B$ is the unit ball and $t>0$ is at least $T$ times the
diameter of $C$, the proposed bound for $C+tB$ is the sphere density.
The construction uses two translated lattices of centers. It reverses
the body through a point on passing from one lattice to the other.
It gives a strict improvement unless the rounded body is an ellipsoid.
The argument makes no smoothness or symmetry assumption on $C$.

The threshold does not treat every body close to a ball. The missing case
includes bodies with fine angular variation and no large ball summand.
The central difficulty is to make the decrease in the mean volume per
copy exceed the loss in volume of the body itself.

## Scope and sources checked on 27 December 2026

* In https://doi.org/10.1016/j.aim.2014.07.015, Theorem 5 and Remark 1
  establish the symmetric local case. See https://arxiv.org/pdf/1212.2551#page=17.
* In https://doi.org/10.2140/gt.2015.19.343, Section 3, Kallus proves
  a directional assertion for Minkowski addition. His interval can depend
  on the perturbing body. Section 4 asks about the unrestricted local
  comparison in three dimensions. See https://arxiv.org/pdf/1305.0289#page=14.
* The explicit radius in https://github.com/LeeMarshall1113/ai-math-results/tree/5f6ca518c9f6c6747fef93ed766ecdb41a6db4a8/results/ulam-explicit-radius
  assumes central symmetry. The estimate in https://doi.org/10.5281/zenodo.25124862
  is a lower bound below the sphere density for centrally symmetric bodies.
* The statement formalization at https://github.com/google-deepmind/formal-conjectures/pull/11203
  and the symmetry split at https://github.com/lefttosolve2/open-math-agents/pull/272060
  leave the asymmetric comparison to be proved.
* The density inequality in Proposition 2.2 of
  https://zenodo.org/records/19863521/files/Ulam_Packing_Revised.pdf#page=2
  fails for the unit ball. Its minimum pair distance is two, giving a
  proposed lower bound of one. This exceeds the optimal sphere density.
  The full text of https://zenodo.org/records/16452746 was restricted.

Searches for Ulam packing, local pessimum, pessimal packing, asymmetric
double lattices, parallel bodies and uniform Minkowski perturbations located
no earlier proof of the uniform statement. Sources included the author's
publication list, arXiv, DataCite, Semantic Scholar and OpenCitations,
the repository's prior-art venues, Omega problem records, Principia,
Mathlib and formalization trackers. OpenAlex rate-limited the forward
queries. Conjectures.io timed out. These are bounded searches.


## Review

On 27 December 2026 a separate OpenAI Codex session checked the rounding draft
with SHA-256 `532864a679b498a032ae556f1373f21c6c7c2e923eda586d3fcbddb337069bc1`.
It verified the contact multiplicities and the use of Kallus's multiplier,
the compactness argument, the layer separation and determinant, the annular
estimate, the affine normalization and the strictness condition. It found no
mathematical blocker. The proof now states explicitly that reflections
are allowed. Subsequent changes to this version are editorial and
mathematical typesetting only. There is no Lean proof or numerical
evaluation of the threshold.

The same reviewer separately checked the radial-contact draft with SHA-256
`4194a363d3e76d81b4de33b299a54d0e45600845686bc99746fcf0cfb4f08cc0`.
The review covered the convex hull bound, harmonic projections, displacements,
orientation average and mixed-volume criterion. It found no mathematical
blocker. Section 6 now explicitly repeats the near-ball hypothesis.

A different OpenAI Codex session checked the frequency argument at SHA-256
`2159f09a4c453f0cc3abcf18b0b72c6c8bacb628958e5c579260ac26a32dd4e6`.
It used the two earlier estimates, checked the negative tail, truncated
convex hull, supporting-plane estimates, propagation through all angles
and both spectral bounds, and reported no gap. This was an internal
mathematical review, without a formal check or assessment of priority.
