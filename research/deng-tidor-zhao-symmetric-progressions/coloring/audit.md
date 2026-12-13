# Audit of the coloring and density arguments

**13 December 2026.** The [coloring theorem](proof.md) and [quantitative transfer](density.md) are verified in Lean. There has been no independent mathematical review or external refereeing. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to independent review. See the [source comparison](sources.md) for the original statements and earlier work.

## Lean verification

The [root module](../../../lean/Conjectures/RuzsaUniform.lean) proves all three statements below without an assumed coloring or transfer theorem.

| Theorem in `Conjectures.Ruzsa` | What Lean checks |
| --- | --- |
| `coloring` | [At most one repeated pair](../../../lean/Conjectures/RuzsaUniformColoringStatement.lean) among positions in the interval, for every nonzero signed step and fixed span at least three, with the stated exponential upper bound for all large intervals. |
| `uniformProgressions` | [One sequence](../../../lean/Conjectures/RuzsaUniformDensityTransfer.lean) of sets of the exact ceiling size for every positive cyclic order. The centered cube average tends to zero. Every member of the fixed nonempty finite family satisfies the bound eventually, and so does the limit superior of the maximum. |
| `ruzsa` | [Problem 3.2](../../../lean/Conjectures/RuzsaUniformDensityFourTerm.lean) for every real exponent and every sufficiently small positive density. The sum of fourth powers over all nonzero frequencies, normalized by the fourth power of the order, tends to zero. The four-term count eventually satisfies the strict power bound, including zero steps. |

The [receipt](../../../docs/verification/ruzsa-uniform-20261213/receipt.json) records the pinned Lean 4.35.0 inputs and commands. The local check rebuilt all 29 project modules reachable from the root with warnings treated as errors, ran the [declaration audit](../../../docs/verification/ruzsa-uniform-20261213/TargetAudit.lean) and [replayed the kernel](../../../docs/verification/ruzsa-uniform-20261213/replay.log). The [audit log](../../../docs/verification/ruzsa-uniform-20261213/audit.log) covers 488 declarations, including 415 theorems and 58 private declarations, with 12 required names. The permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. This receipt covers the Ruzsa proof. The full collection has a separate build and audit.

With the pinned Mathlib dependencies installed, run the following from the repository root with a fresh output directory.

```sh
python3 scripts/verify_lean_target.py --root Conjectures.RuzsaUniform \
  --require Conjectures.Ruzsa.coloring \
  --require Conjectures.Ruzsa.uniformProgressions \
  --require Conjectures.Ruzsa.ruzsa \
  --require Conjectures.Ruzsa.fourth_moment \
  --require Conjectures.Ruzsa.transfer \
  --require Conjectures.Ruzsa.sampleUniform \
  --require Conjectures.Ruzsa.smallStep \
  --require Conjectures.Ruzsa.centeredMoments \
  --require Conjectures.Ruzsa.selector \
  --require RuzsaUniform.Coloring.selection \
  --require RuzsaUniform.Blocks.finiteColoring \
  --require RuzsaUniform.Blocks.cost_interpolate \
  --out /tmp/ruzsa-uniform-audit
```

## Correspondence with the written proof

1. **Selection.** For one input, condition on the opposite family of lists. Each trial uses a fresh list and a fresh row or column of orientation bits. The failure estimate sums the two bad events, then takes a union bound over inputs. The grid has $`k^5`$ rules. The selector uses at most $`10k^{25}`$ entries, padded to $`10k^{26}`$ slots per threshold in the coloring.
2. **Digits and blocks.** Both distance labels use the first strict power comparison modulo $`2H^2+1`$. Coprimality lets the affine relation descend through every digit. On a block with a nonzero slope, equal energies force the same midpoint and strictly larger outer energy. Each threshold difference has fewer than $`2k^{25}`$ elements. Their union fits inside the Hamming radius $`k^{29}`$.
3. **Torus labels.** Two cuts at each scale supply four charts. One chart avoids the cut simultaneously for all nodes. Repeated labels exclude a nonzero affine digit step. Grouping interpolation weights by label before choosing heights makes a singleton impossible in any sampled pattern. The step count works for composite orders as well as primes.
4. **Uniformity.** Two independent cubes share one random polynomial coefficient. Successive differences isolate a nonzero integer at one vertex, so each nontrivial character average tends to zero. Taking mean squares gives one coefficient per order for both density and uniformity. Changing a vanishing fraction of points to get the exact size preserves the bounds. The four-term argument uses Parseval for the autocorrelation.

## Reproducible finite checks

These are the original examples from 12 December. The digit example uses the earlier logarithm modulus and the two-scale example uses prefix separation. The Lean argument above is independent of those choices.

Run `python3 -I -B check.py` with Python 3.12 and assertions enabled. The [script](check.py) uses integer arithmetic. On the homelab it printed

```text
Local choices: 841
Digit checks: 3 379 (9475, 1691, 5832, 54)
Digit checks: 4 1009 (13117, 16143, 30606, 220)
Two-scale lift: (142173, 7155, 2016)
```

* **Local choices.** The 29 subsets of a seven-point set of sizes zero through two give 841 ordered inputs. Singleton lists selected by the quadratic-residue tournament illustrate the two opposing edge requirements. For disjoint inputs the check also requires a point outside their union.
* **Digit checks.** We enumerate residues of start and step, skipping a step only if no within-pair gap can satisfy the bin-width and residue conditions. Each row counts retained progressions, disjoint pair tests and overlapping pair tests passing the full color, then nonaffine tests passing the basic color and rejected by the boundary labels. Tests count choices of two pairs with multiplicity. Logarithm bins are evaluated by comparing integer powers.
* **Two-scale lift.** The grids use nodes $`(0,1,2,3)`$, $`(0,1,3,4)`$, $`(0,2,3,5)`$ and $`(0,1,2,3,4,5)`$. The counts give retained start and step pairs after a necessary circular-gap test, cases with zero weight in every joint bin, and cases among these with nonconstant affine digits. Refining by a test coloring whose only repeated pair is 0 and 1 excludes all the nonconstant cases. All surviving steps satisfy the claimed strict bound.

The examples test mechanisms and boundary cases. The probabilistic existence proof, asymptotic color budget and limiting uniformity argument use no finite extrapolation.
