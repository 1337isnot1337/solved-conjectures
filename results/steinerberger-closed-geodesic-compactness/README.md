# Steinerberger’s closed-geodesic compactness problem

**Lean status:** complete. A smooth mean-zero function on each closed orientable hyperbolic surface has an unattained supremum, even for simple closed geodesics. This answers Question 1.3 negatively. Lean also proves attainment on standard flat tori. The separate positive theorems for other manifolds remain outside these proofs. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-169).

[Steinerberger (2019), Question 1.3](https://doi.org/10.1017/S0004972718001636) asks whether maximal absolute closed-geodesic averages are attained, with a length principle like that on the flat two-torus, in more general settings.

- [Hyperbolic surfaces](HYPERBOLIC.md): no. Every closed orientable hyperbolic surface admits a mean-zero smooth base function whose supremum is not attained, even when only simple closed geodesics are allowed.
- [Compact flat manifolds and compact connected Lie groups](ATTAINMENT.md): exact attainment for continuous functions, with a bi-invariant metric in the Lie-group case.
- [Compact symmetric and Besse products](PRODUCTS.md): the qualitative positive theorem extends to these products and their finite Riemannian quotients.
- [Approximation in negative curvature](NEGATIVE-APPROXIMATION.md): on any closed negatively curved manifold, a Hölder function has an ε-near-maximizing geodesic of length bounded linearly in the Hölder seminorm divided by ε.
- [Length on flat tori](LENGTH.md): exact optimizing length is not locally bounded in the smooth topology in dimensions at least three. For band-limited data the optimal length scale is sharp, as is an approximate length bound for Hölder data.
- [Prior-art audit](AUDIT.md): literature checks and limits of the claims.
- [Independent review](REVIEW.md)

This settles the hyperbolic extension in the negative for smooth functions and gives a positive qualitative group result, not a classification of all Riemannian manifolds. The real-analytic hyperbolic case is open. The independent internal review passed.

## External Lean proof of a mission statement

[Explicit higher-dimensional analytic family with exact growing optimal length](../../integrations/prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) · [Lean proof](../../integrations/mission-proofs/unstable_length.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The smoothness bound that makes this family an obstruction is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Attainment for every continuous periodic function](../../integrations/prove2me/missions/steinerberger-flat-torus-length/goal.lean) · [Lean proof](../../integrations/mission-proofs/exact_attainment.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is attainment on the standard flat tori of every dimension. The hyperbolic counterexample, the length bound and the other manifolds are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Positive unattained supremum, approximated by simple closed geodesics](../../integrations/prove2me/missions/steinerberger-hyperbolic-geodesic-nonattainment/goal.lean) · [Lean proof](../../integrations/mission-proofs/nonattaining_base_function.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers every torsion-free cocompact Fuchsian group: a smooth invariant mean-zero function whose absolute closed-geodesic averages have a positive supremum that no closed geodesic attains, with simple closed geodesics approaching it and a uniform gap at bounded length. The real-analytic case is not part of the statement and remains open. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Attainment for every continuous periodic function](../../integrations/prove2me/missions/steinerberger-flat-torus-length/goal.lean) · [@Nickrobbins95](https://prove2.me/submissions/a1e460b3-74aa-4d71-8a80-90f2c04be1fe) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/steinerberger-flat-torus-length.lean)

  For every continuous real function on a standard flat torus of dimension at least one, a primitive integer direction and a starting point maximize the absolute closed-geodesic average. Stefan Steinerberger proved the two-dimensional result. @Nickrobbins95 formalized the flat-torus case of OpenAI Codex and Cinna Davis’s attainment argument using an ultrafilter and Fourier characters. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/d26f1486c7760a06fccc923707e30549accc8b57/results/steinerberger-closed-geodesic-compactness/ATTAINMENT.md) · [Separate mission proof](https://github.com/1337isnot1337/solved-conjectures/blob/444220c5cb046163abfc14c0af471a73c600c1fa/integrations/mission-proofs/exact_attainment.lean)

**Supporting statements**

- [Explicit higher-dimensional analytic family with exact growing optimal length](../../integrations/prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) · [@Nickrobbins95](https://prove2.me/submissions/97d76092-245b-4b6b-b44b-0b53e1347fbc) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/side/steinerberger-flat-torus-length/unstable-length.lean)

  For positive integers m and N, the specified cosine family on the flat torus of dimension m+2 has maximum absolute geodesic average m+exp(−N²) and shortest primitive maximizing length √(1+N²), without a formal smooth-convergence bound. @Nickrobbins95 formalized the explicit family from Cinna Davis’s written length argument. Jaaaayden contributed a separate Lean proof using Claude Opus 5.6. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/d26f1486c7760a06fccc923707e30549accc8b57/results/steinerberger-closed-geodesic-compactness/LENGTH.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/unstable_length.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
