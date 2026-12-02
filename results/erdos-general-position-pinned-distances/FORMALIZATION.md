# Lean coverage of the one-third pinned-distance theorem

The target is `MeanGap`. Its constants are independent of the finite subset of the Euclidean plane. The geometric assumption is a disjunction, and the inequality is strict. The positive gap is open in Lean. [Target and counting proof](../../lean/Conjectures/ErdosPinnedDistances.lean) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1247).

| Written step | Lean theorem | What the theorem proves |
| --- | --- | --- |
| General-position proof, opening count | `isosceles_double_count`, `bisector_card_le_two`, `squared_defect_le` | Counting ordered isosceles triangles by pin and by base gives the quadratic bound on deviations from class size three. |
| Arbitrary-collinearity proof, opening count | `noFour_slack_identity` | Three times the total number of radii minus the number of ordered distinct pairs equals twice the singleton-class count plus the doubleton-class count. |
| Reduction to size-three classes | `meanGap_iff_exceptionalDensityGap` | The headline is equivalent to a uniform positive density of pin–base pairs in classes of sizes other than three. The proof tracks the diagonal correction and both directions of the equivalence. |
| Ordered good quadruples | `quadrupleCount_eq`, `pin_base_multiplicity`, `base_base_multiplicity` | Each good pin–base pair has exactly two ordered completions. Two ordered bases have at most two completions under no three collinear. The third base is uniquely determined by the first two and the pin. |
| Passage from the mean to a single pin | `large_pin_of_mean` | Any strict lower bound on the normalized mean yields a pin with the same strict lower bound on its normalized count. |

The quadruple count uses three explicit indices and counts the possible fourth index by filtering the original point set. The permutation lemmas show that the same counts apply to every ordering of the three bases. [Quadruples](../../lean/Conjectures/ErdosPinnedDistanceQuadruples.lean) · [Strict build, axiom audit and kernel replay](verification/finite/receipt.json).

The general-position argument still needs the limiting pair laws, the covariance argument for the paraboloid lift, and the support obstruction. The arbitrary-collinearity argument still needs the incidence bounds, farthest-site sampling, localization at atoms, and the marked-carrier contradiction. [General-position proof](PROOF.md) · [Arbitrary-collinearity proof](https://github.com/1337isnot1337/solved-conjectures/blob/925378b6fe561c3fa5232d9ccdff13067be0819f/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md).
