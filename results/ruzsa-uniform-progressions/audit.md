# Audit of the coloring and density arguments

**12 December 2026.** This is an author audit of the [coloring theorem](coloring.md) and [quantitative transfer](density.md). The arguments are written proofs. There is no Lean verification, external refereeing or independent mathematical review. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication on this basis. See the [source and scope record](sources.md) for the comparison with earlier results.

## Checks on the argument

1. **Dependence in the selection lemma.** List indices remain distinct even if lists coincide. The families are fixed before any orientation is drawn. For a fixed left input, each eligible index uses its own row of edges, independent of the other rows. For a fixed right input the same holds for columns. Between different inputs we only use a union bound. The number of trials is at least $`\exp(m^{7/12}/6)/2`$ and the reciprocal success probability at most $`2^{O(m^{5/12})}`$. Thus the failure probability beats the number of inputs. An empty set of required neighbors gives success automatically.
2. **One-sided information.** The two operands in (1) need not know each other’s sizes. Each includes every applicable choice on the size grid, on both sides. Rounding up consumes at most a quarter of the available density gap. The selected positions and their ordering can be reconstructed from the norms before inspecting the stored blocks.
3. **Carries.** A pair spacing is at most $`H`$, so it divides $`H!`$ and is a unit modulo $`q`$. The former gives an integer slope and the latter permits descent to the next digit. The disjoint pairs may be interleaved. After reflecting a negative slope, a wrap would force $`w>s`$ and two positive distances of sum $`(w-s)h+1`$. Even when one distance equals one, the larger is at most $`(w-s)h`$. The two-sided bounds on the logarithmic ratio follow. Reflection needs only the distance inequalities and the exchange of boundary tests.
4. **Two pairs.** The intersection case gives three equal norms on one nonconstant line. In the disjoint case equal norms force a common midpoint. For every block in which the step is nonzero both pairs change, and the squared norms increase strictly from inner to outer. At least $`m^{49/50}`$ blocks change. Division by the number of thresholds loses at most $`m^{1/25}`$, leaving exponent $`47/50>11/12`$. The full blocks stored per word number at most $`O(m^{3/4+1/25})`$. Even the Hamming coloring costs only $`O(m)+O(m^{49/50}(\log m)^2)`$ in the logarithm.
5. **Two scales.** Vanishing per fine label implies vanishing per bin at each scale, and per half of the circle after multiplication by $`L`$. The lift spans less than one quarter. A cut at an integer, including an endpoint equal to an integer, would split the nodes into two nonempty consecutive groups in opposite halves. This contradicts the proper prefix condition. If the original nodes have a nontrivial common divisor of their differences, dividing the differences by it preserves the span bound and makes the digit step integral.
6. **Density.** In the height test, repeated labels are grouped before conditioning on one height. The number of tests is finite at each fixed density. The interval error after clearing the modulus is strictly less than one and the height sum has absolute value less than half the modulus. Hence the required congruence becomes an exact zero. The step count allows a bounded kernel even for composite orders. The polynomial cube argument takes the group order to infinity with the number of translates fixed. Its character coefficients are fixed integers. Changing a vanishing proportion of the set affects every fixed pattern and cube average by a vanishing amount.

## Reproducible finite checks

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
