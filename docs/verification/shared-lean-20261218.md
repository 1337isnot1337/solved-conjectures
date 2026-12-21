# Shared Lean verification of existing results

These checks cover existing entries in the catalogue. A complete check applies to the
stated result. Parts of the published work that remain written are named in each section.

## Reproducing the checks

Use the pinned Lean 4.35.0 and Mathlib [manifest](../../lean/lake-manifest.json).
The checks below ran on the project server. They are automated checks and
a source comparison by the authoring agent. No independent review of this
integration is claimed. See the [temporary review instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/156).

From the repository root prepare the dependencies and a fresh directory for
the reports, then run any command below in that shell.

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
```

The [target verifier](../../scripts/verify_lean_target.py) compiles the root and its
local imports with warnings treated as errors, checks every owned declaration
and replays the compiled proofs with the pinned kernel checker. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed. Each source
digest below is SHA-256 of the report’s `source_sha256` object encoded
as compact JSON with sorted keys. For example, to reproduce a digest
after checking that target, run the following command.

```bash
python3 - "$out/PostageMain/receipt.json" <<'PY'
import hashlib
import json
import sys

with open(sys.argv[1]) as report:
    sources = json.load(report)["source_sha256"]
data = json.dumps(sources, sort_keys=True, separators=(",", ":")).encode()
print(hashlib.sha256(data).hexdigest())
PY
```

For the combined package use `scripts/verify_lean.sh`. The [hosted workflow](https://github.com/1337isnot1337/solved-conjectures/actions/workflows/lean.yml)
checks the full build separately. Target reports do not establish that result.

## Authors and sources

Each result below links its mathematical argument, original sources and project
record. The [earlier source audit](prior-art-audit-20261214/lean-credit.md)
explains overlapping work and publication dates.

If you use this material, please credit the authors of the result and the
formal proof, and cite [Cinna Davis’s project](https://itsdavis.com/) and
the [specific source](https://github.com/1337isnot1337/solved-conjectures) you used.

## Erdos176Simultaneous

**[Erdős–Graham’s proportional discrepancy question (Erdős 176)](../../results/erdos-176-proportional/) · Complete** · [Source](../../lean/Conjectures/Erdos176Simultaneous.lean) · [Record #1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498)

For every positive discrepancy proportion, one signing of all integers works for every sufficiently large length, all starting points and all positive steps up to the stated exponential bound. At each fixed interior proportion the forcing length eventually exceeds every fixed exponential.

Original formalization of the [paired scales proof](../../results/erdos-176-proportional/PAIRED-SCALES.md) by OpenAI Codex for Cinna Davis. The proof counts threshold patterns by shattering and uses the unnormalized coordinate difference to detect a repeated label. The [source audit](../../results/erdos-176-proportional/AUDIT.md) records the earlier van der Waerden construction and the distinction between thresholds.

The [one-coloring argument](../../results/erdos-176-proportional/ONE-COLORING.md) uses rounded grids. Lean takes integral block lengths `M j 4^j` and dimensions `16 · 2^j`. Nine Gram coefficients per observation account for the quotient carries. Counting assignments after deleting a word’s support gives the required local lemma, and an ultrafilter on finite word families yields one signing. The block estimate charges each crossing to an increase of the grid quotient.

Checked 32 project modules with source digest `9589bd02c8eee340a13bd29a42d683ba4cedfea41fd138c0666d7c68a04e7fbe`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos176Simultaneous --out "$out/Erdos176Simultaneous" --require E176.fixed_length --require E176.superexponential --require E176.simultaneous
```

## FastJLMain

**[Unrestricted fast Johnson–Lindenstrauss embeddings](../../results/fast-johnson-lindenstrauss/) · Complete** · [Source](../../lean/Conjectures/FastJLMain.lean) · [Record #1726](https://github.com/1337isnot1337/solved-conjectures/issues/1726)

A finite distribution chosen before the data preserves every pair of distances and squared distances with probability at least 5/6. Lean checks the dimension and arithmetic cost, the submatrix bound and restricted isometry at every sparsity.

[FastJLEmbeddings](../../lean/Conjectures/FastJLEmbeddings.lean) proves the [pairwise statement](../../lean/Conjectures/FastJLTransfer.lean) and the [uniform sparse-vector statement](../../lean/Conjectures/FastJLRIP.lean). Each [draw](../../lean/Conjectures/FastJLDraw.lean) is uniform on a nonempty finite space. The [circuit rules](../../lean/Conjectures/FastJLCircuit.lean) charge for additions and scalar multiplications, with wiring free. The bound holds for every outcome. It excludes finding the rotations or sampling the map.

The proof adapts the [written construction](../../results/fast-johnson-lindenstrauss/power.md). It removes the exceptional sparse part at the [midpoint](../../lean/Conjectures/FastJLMidpoint.lean) of two chains of Walsh layers. The [induction](../../lean/Conjectures/FastJLInduct.lean) supplies one rotation that works for every support size. Taking copies handles every power of two, with the submatrix estimate raised to the 128th power. The same arithmetic bound holds for the transpose. Six improvements of the exponent suffice on this grid. Fresh block signs give the [probability bound](../../lean/Conjectures/FastJLSubgaussian.lean). This establishes the existence claims without having to reproduce the success probability of the particular mixer distribution in the written proof.

Checked 67 project modules with source digest `b7dbf6a97d51e0af1d1142887692fbb51851cd0bb0eb0404221fa81a31570a8a`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.FastJLMain --out "$out/FastJLMain" --require FastJL.fast_johnson_lindenstrauss --require FastJL.restricted_isometry --require FastJL.small_submatrices
```

## CostelloMain

**[Costello–Elvin’s interval limit question](../../results/costello-elvin-interval-limit/) · Complete** · [Source](../../lean/Conjectures/CostelloMain.lean) · [Record #1850](https://github.com/1337isnot1337/solved-conjectures/issues/1850)

For every homogeneous integer equation, the minimum monochromatic proportion for two colors converges. The template formula and the result on joint distributions for systems remain written proofs.

The [minimum](../../lean/Conjectures/CostelloInterval.lean) runs over all red-blue colorings of the first n positive integers. Solutions are ordered and may have equal coordinates. An empty solution set contributes zero.

The proof uses a finite cyclic group large enough to [preserve the integer equation](../../lean/Conjectures/CostelloEmbedding.lean). With at least three nonzero coefficients, a [Fourier estimate](../../lean/Conjectures/CostelloChange.lean) controls the error of smoothing the coloring. A [transfer argument](../../lean/Conjectures/CostelloTransfer.lean) copies the weights and the interval to all large lengths in an arithmetic progression by preserving a finite set of frequency relations. The [rounding step](../../lean/Conjectures/CostelloRounding.lean) fixes one color at a time and charges the loss to tuples with repeated coordinates.

Both the minimum count and the total count can only increase with the length. This [fills the gaps](../../lean/Conjectures/CostelloInterpolation.lean) between terms of the progression. If a positive solution exists, [perturbing a multiple of it](../../lean/Conjectures/CostelloScatter.lean) gives a positive limiting denominator after normalization. With fewer than three nonzero coefficients, the [remaining cases](../../lean/Conjectures/CostelloSparse.lean) use alternating colors on chains or a balanced split of the interval.

Checked 54 project modules with source digest `cd1f75dfc45edb530132570eb6efac36cc847af015da1051f3ab550db54315d4`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CostelloMain --out "$out/CostelloMain" --require Costello.interval_limit --require Costello.rich_limit --require Costello.transfer --require Costello.total_limit --require Costello.least_limit --require Costello.flat_limit --require Costello.Two.limit
```

## OddEquationMain

**[Dong–Mani–Pham–Tidor’s odd-length conjecture](../../results/odd-linear-equations/) · Complete** · [Source](../../lean/Conjectures/OddEquationMain.lean) · [Record #1862](https://github.com/1337isnot1337/solved-conjectures/issues/1862)

One balanced coloring beats the random benchmark for every equation on a finite list. The proof covers every odd length from three upward, every fixed number of colors from two upward and the exact two-color perturbation formula.

The [equations](../../lean/Conjectures/OddEquationLaw.lean) have nonzero integer coefficients of both signs. The [count](../../lean/Conjectures/OddEquationCore.lean) includes ordered solutions with repeated coordinates. The [step function](../../lean/Conjectures/OddEquationSteps.lean) is a finite sum of rational jumps. Its integral is the sum of their heights times the lengths of their right tails.

The proof uses [finite differences](../../lean/Conjectures/OddEquationTransform.lean) to count solutions on the integer grid. The [two-color identity](../../lean/Conjectures/OddEquationPolynomial.lean) has a positive rational coefficient and an error at most a constant divided by the interval length, uniformly for perturbations of magnitude at most one. For a [finite family](../../lean/Conjectures/OddEquationFamily.lean), the proof first makes a saving with probabilities arbitrarily close to uniform. It then [chooses colors one integer at a time](../../lean/Conjectures/OddEquationObjective.lean) and [balances the classes](../../lean/Conjectures/OddEquationRepair.lean). For two colors and one equation the upper bound loses at most a constant divided by the square root of the interval length.

Checked 65 project modules with source digest `ac1598888d94eeb31bc679e60018b8a2552868b0c26febf3b3be597bfae9d533`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.OddEquationMain --out "$out/OddEquationMain" --require OddEquation.perturbation_formula --require OddEquation.weighted --require OddEquation.simultaneous --require OddEquation.uncommon --require OddEquation.balanced_formula
```

## SaxtonMain

**[Saxton–Yu’s permanent conjecture](../../results/saxton-yu/) · Complete** · [Source](../../lean/Conjectures/SaxtonMain.lean) · [Record #1935](https://github.com/1337isnot1337/solved-conjectures/issues/1935)

The weighted squarefree coefficient, nonzero permanent and exact essential-cover bound hold over every field of characteristic zero. Lean also proves the block and doubling results and the sharp term-rank bound.

[Saxton.matrix](../../lean/Conjectures/SaxtonMain.lean) selects distinct columns and computes the permanent of the submatrix with all rows retained. The [row-power theorem](../../lean/Conjectures/SaxtonSquarefree.lean) identifies the squarefree coefficient with a column coefficient multiplied by a product of factorials. [Saxton.quotient](../../lean/Conjectures/SaxtonQuotient.lean) states nonvanishing modulo the squares of the variables.

The proof works directly in the given field. After the [tight-set reduction](../../lean/Conjectures/SaxtonInduction.lean), the [support inequalities](../../lean/Conjectures/SaxtonMatrixOrder.lean) control the order of a polynomial differential form at each span of column and coordinate vectors. A [deletion and restriction argument](../../lean/Conjectures/SaxtonHorizontal.lean) and [contraction](../../lean/Conjectures/SaxtonCartan.lean) give a [decomposition](../../lean/Conjectures/SaxtonLogarithmic.lean) into selected products and an exact form. One [coefficient](../../lean/Conjectures/SaxtonPeriod.lean) equals one on the starting form and zero on the exact term. If all the proposed column coefficients vanished, [every selected product](../../lean/Conjectures/SaxtonSelected.lean) would contribute zero. This contradiction proves [weighted selection](../../lean/Conjectures/SaxtonExistence.lean). The analytic and geometric lemmas used in the written proof are outside the formal argument.

The [block and doubling theorems](../../lean/Conjectures/SaxtonBlocks.lean) use matchings of nonzero entries. [Shader’s bound](../../lean/Conjectures/SaxtonRank.lean) applies to each matching, including a maximum one. [Two-by-two sign blocks](../../lean/Conjectures/SaxtonOptimal.lean) attain equality. The [cover bound](../../lean/Conjectures/SaxtonCover.lean) uses the permanent theorem on the remaining coordinates after fixing a subfamily. The [Linial–Radhakrishnan construction](../../lean/Conjectures/SaxtonConstruction.lean) gives equality in every positive dimension.

Checked 103 project modules with source digest `223f736b15a27a93e34824ff693a3a524de313b5c46ac77103cb2ba759c868c8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SaxtonMain --out "$out/SaxtonMain" --require Saxton.Log.logarithmic --require Saxton.Log.selection --require Saxton.squarefree_eq --require Saxton.squarefree --require Saxton.quotient --require Saxton.permanent --require Saxton.matrix --require Saxton.two_blocks --require Saxton.doubled --require Saxton.half --require Saxton.Sharp.optimal --require Saxton.essential_lower --require Saxton.Sharp.upper
```

## PostageMain

**[Faust–Tait’s fixed-order postage stamp limit](../../results/faust-tait-postage-limit/) · Complete** · [Source](../../lean/Conjectures/PostageMain.lean) · [Record #1642](https://github.com/1337isnot1337/solved-conjectures/issues/1642)

Lean proves Conjecture 1.5 for every fixed order at least two with integer or nonnegative denominations. The formulas for the constants, the iterated limit and the restricted problem remain in the written proof.

The [definitions](../../lean/Conjectures/PostageCore.lean) require every integer from one through the range endpoint. Padding a sum with zeros allows up to the prescribed number of terms and retains repeated summands. [Postage.fixed_order](../../lean/Conjectures/PostageMain.lean) gives a finite real limit and `Postage.liminf_eq_limsup` gives the equality asked in [Conjecture 1.5, p. 5](https://arxiv.org/pdf/2507.23627v1#page=5). The proof uses no estimates from the withdrawn preprint.

The starting point is an optimal basis for a large finite interval. Choose a representation for each target below the endpoint and [discard those with repeated labels](../../lean/Conjectures/PostageSeed.lean). Copy the labels, attach [low](../../lean/Conjectures/PostageTiles.lean) and [high digits](../../lean/Conjectures/PostageJoint.lean) and average over translations. [One deletion](../../lean/Conjectures/PostageFirstDeletion.lean) separates the labels within each bucket of nearby sums. [A second](../../lean/Conjectures/PostageSecondDeletion.lean) rules out an edge whose vertices all appear in a different bucket. The [collision bound](../../lean/Conjectures/PostageCollision.lean) and the [count of surviving edges](../../lean/Conjectures/PostageMass.lean) give a [choice of translations](../../lean/Conjectures/PostageChoose.lean) with few deficient sums.

The [placement](../../lean/Conjectures/PostagePlaces.lean) now supplies the slots needed for an [exact lift](../../lean/Conjectures/PostageLifting.lean). After [repairing the gaps](../../lean/Conjectures/PostageRepair.lean), the [comparison of scales](../../lean/Conjectures/PostageConvergence.lean) rules out two distinct limiting values. This direct argument avoids the optimization over measures in the written proof.

Checked 128 project modules with source digest `5a2f8edcbaa8d7e4b132f68715a9c945fbcdfef40b625c7a5edb35225be394c7`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PostageMain --out "$out/PostageMain" --require Postage.fixed_order --require Postage.signed --require Postage.nonnegative --require Postage.liminf_eq_limsup --require Postage.Lift.lifting --require Postage.Joint.joint --require Postage.Place.places --require Postage.primes_in_progressions
```

## PerturbedSquaresSharp

**[Erdős’s additive irreducibility conjecture for perturbed squares](../../results/erdos-perturbed-squares/) · Complete** · [Source](../../lean/Conjectures/PerturbedSquaresSharp.lean) · [Record #428](https://github.com/1337isnot1337/solved-conjectures/issues/428)

Lean proves the sharp lower limit 1, the attaining example, the sparse subsequence estimate for two infinite summands, and total primitivity with either convention for zero.

The [sharp distance proof](../../results/erdos-perturbed-squares/PROOF.md) is due to OpenAI Codex and Cinna Davis. For the natural-number table the Lean argument [counts crossed pairs](../../lean/Conjectures/PerturbedSquaresEnergy.lean), [discards low-weight vertices](../../lean/Conjectures/PerturbedSquaresPrune.lean) and proves the [tenth-power inequality](../../lean/Conjectures/PerturbedSquaresFinite.lean). A [single coordinate partition](../../lean/Conjectures/PerturbedSquaresGroups.lean) controls all cross sums. The [limit theorems](../../lean/Conjectures/PerturbedSquaresLimits.lean) allow real cutoffs and an infinite lower limit. The nonnegative summands cover the positive convention of [Yip’s Conjecture 1.1](https://arxiv.org/html/2501.16620v3#S1). The extra abstract-group version of the finite estimate is outside this check.

Checked 13 project modules with source digest `e5edfffc07d5b5e2326a19498d7bdb01720a7a1b8d64b2d38c364f08b392ebd8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PerturbedSquaresSharp --out "$out/PerturbedSquaresSharp" --require PerturbedSquares.table_bound --require PerturbedSquares.sparse_subsequences --require PerturbedSquares.sharp_lower --require PerturbedSquares.sharpness --require PerturbedSquares.total_primitivity --require PerturbedSquares.yip_conjecture_1_1
```

## CoverProductMain

**[Chung–Erdős–Graham’s covering product problem](../../results/ceg-covering-extrema/) · Complete** · [Theorem](../../lean/Conjectures/CoverProductMain.lean) · [Record #1255](https://github.com/1337isnot1337/solved-conjectures/issues/1255)

Lean proves both extrema and the tests for equality at all orders n ≥ r ≥ 3, including ties. The additional large-order classification and count remain written.

For a finite vertex set and a family of r-sets without isolates, the [formula](../../lean/Conjectures/CoverProductFormula.lean) lists candidate pairs of cover numbers. [Every listed pair occurs](../../lean/Conjectures/CoverProductAttainment.lean). At n = 15 and r = 8 only a vertex cover number of 7 gives the maximum 21. At n = 16 and r = 9 both 4 and 5 give 20. The [test for equality](../../lean/Conjectures/CoverProductTest.lean) uses the family itself and the retained entries in the list.

The [nine-point exclusion](../../lean/Conjectures/CoverProductNine.lean) reduces the existence of the design to a Boolean formula. Lean [checks the encoding](../../lean/Conjectures/CoverProductNineCheck.lean) and [replays the LRAT proof](../../lean/Conjectures/CoverProductNineReplay.lean). A [separate argument](../../lean/Conjectures/CoverProductEleven.lean) excludes the eleven-point case. The [block checker](../../lean/Conjectures/CoverProductBitsSound.lean) verifies the constructions at orders 7, 11, 13 and 15.

Checked 96 project modules with source digest `7f3da0239e3da9fd9c26fdcacb22150045ab8325b4799778d9b43b3ac72254d8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CoverProductMain --out "$out/CoverProductMain" --require CoverProduct.minimum_product --require CoverProduct.attain_minimum --require CoverProduct.bounds --require CoverProduct.interior_exact --require CoverProduct.Bad.critical --require CoverProduct.Blocks.nine --require CoverProduct.Bad.eleven --require CoverProduct.attain_divisible --require CoverProduct.Design.attain --require CoverProduct.attain_special --require CoverProduct.listed --require CoverProduct.attain_maximum --require CoverProduct.maximum_product --require CoverProduct.forbidden_iff --require CoverProduct.extremal_test --require CoverProduct.covering_product --require CoverProduct.examples
```

## RohrbachBrackets

**[Rohrbach’s two-stamp problem (Erdős 791)](../../results/rohrbach-finite-bases/) · Complete** · [Theorem](../../lean/Conjectures/RohrbachMain.lean) · [Brackets](../../lean/Conjectures/RohrbachBrackets.lean) · [Record #1625](https://github.com/1337isnot1337/solved-conjectures/issues/1625)

Lean proves both limits, the maximum over probability measures, the bound above 0.40316 and the contradiction to the proposed value π/8. It also proves the finite brackets and the rounding error for every positive denominator.

The [basis size](../../lean/Conjectures/RohrbachBasis.lean) counts zero. Its square divided by the target has limit `2/β`. The [inverse relation](../../lean/Conjectures/RohrbachInverse.lean) gives the limit `β/2` for the range divided by the square of the size. The [optimization](../../lean/Conjectures/RohrbachMeasure.lean) allows atoms. A [weak limit of counting measures](../../lean/Conjectures/RohrbachMeasureAttain.lean) attains the bound. For the converse, [smooth the bin weights](../../lean/Conjectures/RohrbachMeasureBand.lean) and give every occupied mark [enough copies](../../lean/Conjectures/RohrbachCounts.lean) to pay for discarding diagonal pairs. This reduces the covering step to the [fixed-order construction](../../lean/Conjectures/PostageLifting.lean).

[The table](../../lean/Conjectures/RohrbachTable.lean) contains the 648 integer heights. The [digit estimate](../../lean/Conjectures/RohrbachDigits.lean) bounds the coefficient read from the square of a single integer because the total mass squared is smaller than the base. Checking [both ends of each affine piece](../../lean/Conjectures/RohrbachCertify.lean) yields a range ratio of at least `35999939169432/89293673918089`. [The comparison](../../lean/Conjectures/RohrbachNumeric.lean) with π/8 uses Mathlib’s upper bound on π.

Checked 177 project modules with source digest `5304ac8c3c16e4841346b7e09fe69249ba42ab78fa7d46c3f7ad7457a9b1fd2e`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RohrbachBrackets --out "$out/RohrbachBrackets" --require Rohrbach.zero_counted --require Rohrbach.inverse --require Rohrbach.Limit.counted --require Rohrbach.Limit.range_limit --require Rohrbach.Weights.enough --require Rohrbach.Limit.recovery --require Rohrbach.Recovery.upper --require Rohrbach.Limit.attain --require Rohrbach.Majorizes.bands --require Rohrbach.Bands.bound --require Rohrbach.Limit.greatest --require Rohrbach.Witness.all_cells --require Rohrbach.Witness.digit_lower --require Rohrbach.Witness.certified --require Rohrbach.numeric --require Rohrbach.rohrbach --require Rohrbach.ford --require Rohrbach.peak_max --require Rohrbach.discrete_max --require Rohrbach.probability_vectors --require Rohrbach.brackets
```

## SumCurveMain

**[Erdős–Freud sumsets and quasi-Sidon sets](../../results/erdos-819-quasi-sidon/) · Complete** · [Theorems](../../lean/Conjectures/SumCurveMain.lean) · [Record #1366](https://github.com/1337isnot1337/solved-conjectures/issues/1366)

Lean verifies the leading coefficient in Erdős 819, the sharp quasi-Sidon coefficient in 840 and the entire sumset curve in Pikhurko’s Problem 11. The numerical value of the autoconvolution constant is open.

[The proof of 819](#erdos819final) counts only sums up to N. The other two questions count all distinct sums of two elements, including doubles.

For 840 the [quasi-Sidon condition](../../lean/Conjectures/SumCurveSequence.lean) requires the set size to grow and the number of distinct sums divided by the square of that size to tend to one half. Lean proves the upper bound for every such family and constructs one attaining the bound as N runs through all positive integers. The [constant](../../lean/Conjectures/SumCurveMeasureConstant.lean) is the infimum of the essential suprema of the convolution squares of probability densities supported on the unit interval.

For Problem 11 the [maximum](../../lean/Conjectures/SumCurveMaximum.lean) uses exactly k elements of the integer interval from 1 to N. The limit holds whenever k divided by √N tends to any positive c. The [formula](../../lean/Conjectures/SumCurveMeasureIntegral.lean) takes the supremum of integrals after scaling the convolution square by c²/2 and capping it at one.

The lower bound uses a [finite construction](../../lean/Conjectures/SumCurveRealize.lean) and [refinement](../../lean/Conjectures/SumCurveImprove.lean). The [measure argument](../../lean/Conjectures/SumCurveMeasureCurve.lean) identifies the discrete optimum with the supremum over densities. The [convolution identity](../../lean/Conjectures/SumCurveMeasureConvolution.lean) connects the two formulations.

Checked 210 project modules with source digest `0e402ab7921686cb6bf11d7ace91c095a059cc0639863580cfaf1dec9d23c484`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SumCurveMain --out "$out/SumCurveMain" --require SumCurve.Profile.construction --require SumCurve.Profile.score_fine --require SumCurve.Density.without_slack --require SumCurve.Inside.score --require SumCurve.pikhurko_discrete --require SumCurve.saturation --require SumCurve.construct --require SumCurve.QuasiSidon.upper --require SumCurve.sharp_discrete --require SumCurve.ContinuousLaw.height_le --require SumCurve.Law.bound --require SumCurve.Portion.le_curve --require SumCurve.curve_measures --require SumCurve.PDF.convolution --require SumCurve.best_eq --require SumCurve.PDF.value_finite --require SumCurve.integral_formula --require SumCurve.continuity --require SumCurve.erdos840 --require SumCurve.pikhurko
```

## Erdos819Final

**[Erdős–Freud sumsets and quasi-Sidon sets](../../results/erdos-819-quasi-sidon/) · Erdős 819** · [Source](../../lean/Conjectures/Erdos819Final.lean) · [Record #1366](https://github.com/1337isnot1337/solved-conjectures/issues/1366)

The maximal number of sums up to N divided by N tends to one half for exactly floor(√N) positive summands in the set, with repetition allowed in each pair. [SumCurveMain](#sumcurvemain) covers the other two questions.

[Discovery Lab with Codex](https://github.com/yukari-C-byte/erdos-problem-819/tree/df4fa1527bdb4d3989f414476bf090aad1dd6de7), including [GPT Astra’s earlier restricted-basis library](https://github.com/yukari-C-byte/restricted-additive-2-bases/tree/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca). The later proof uses a different argument. See [Davis’s earlier solution](https://github.com/1337isnot1337/solved-conjectures/issues/1366#issuecomment-7639013117) and the [source history](https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/CREDITS.md).

Checked 43 project modules with source digest `312f36f1f7b1a236e679acc90a6ebacce5570fb790a90dac2eb58718c10f40c4`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos819Final --out "$out/Erdos819Final" --require E819.limit_f
```

## LogBasisOneSided

**[Erdős’s logarithmic representation problem](../../results/erdos-66-logarithmic-bases/) · Complete** · [Source](../../lean/Conjectures/LogBasisOneSided.lean) · [Record #1382](https://github.com/1337isnot1337/solved-conjectures/issues/1382)

For every prescribed positive constant, a single positive-integer set realizes that logarithmic limit along all integers, with the ordered and unordered conventions checked. The ordered ratio can approach from either prescribed side, using a separate infinite set for each direction.

[Chengyi Fang’s MathLab proof](https://github.com/F1Justin/MathLab/tree/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean) uses the same Lean and Mathlib pins. All 198 source digests match the [reproduction archive](https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/SHA256SUMS) before import-path and attribution edits. See the [chronology and alternative statements](prior-art-audit-20261214/lean-credit.md). The additional proof uses [finite probability comparisons](../../lean/Conjectures/LogBasisMass.lean) to [choose nested samples](../../lean/Conjectures/LogBasisChain.lean) at constants approaching the target from one side. A common [finite experiment](../../lean/Conjectures/LogBasisFinite.lean), [ultrafilter](../../lean/Conjectures/LogBasisNested.lean) and [diagonal cutoff](../../lean/Conjectures/LogBasisDiagonal.lean) give the two tail inequalities.

Checked 204 project modules with source digest `5b4c83d71d18a522cca4ad100c0c427d6334230c388c2c5620b3e2c3b490a380`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.LogBasisOneSided --out "$out/LogBasisOneSided" --require Erdos66.prescribed_ordered --require Erdos66.prescribed_ncard --require Erdos66.prescribed_unordered --require Erdos66.prescribed_strict --require Erdos66.erdos_66_positive --require Erdos66.erdos_66_expanded --require LogBasis.nested --require LogBasis.one_sided
```

## Erdos611AllCliques

**[Bollobás–Erdős–Tuza conjecture (Erdős 611)](../../results/erdos-611-clique-transversals/) · Complete** · [Source](../../lean/Conjectures/Erdos611AllCliques.lean) · [Record #830](https://github.com/1337isnot1337/solved-conjectures/issues/830)

For every fixed c strictly between zero and one some graphs require a linear number of vertices to meet their maximal cliques even when each such clique has size at least c times the graph order. The construction works for every sufficiently large order. The threshold has linear order, with its leading constant open. The earlier bounds for special graph classes remain separate.

Port of [dumbjack’s proof](https://github.com/dumbjack/erdos-611-lean/tree/353c9246c6dadfcf88c4e6b4f741c89c5c19cef6) of the [two published questions](../../results/erdos-611-clique-transversals/LINEAR-REVIEW.md). The [targets](../../lean/Conjectures/Erdos611Targets.lean) use the [Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/ErdosProblems/611.lean). The port includes the original supporting code from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). See [Apache-2.0](../../lean/LICENSE-erdos-611) and the upstream credits to Davis, 21ybv and Fischer et al.

Checked 36 project modules with source digest `9e8924a4fa13424942346e0763b3a6aa439dd75d180b425b0443ae4a2d9bea52`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos611AllCliques --out "$out/Erdos611AllCliques" --require JSP496.R01_strong --require JSP496.R01_neg --require JSP496.R02_theta --require JSP496.erdos_611_all_targets --require JSP496.O04_linear_all_c --require JSP496.linear_transversals --require JSP496.all_threshold_order
```

## Erdos917Critical

**[Erdős’s nine-color critical graph conjecture](../../results/erdos-917-critical-graphs/) · Complete** · [Source](../../lean/Conjectures/Erdos917Critical.lean) · [Record #1372](https://github.com/1337isnot1337/solved-conjectures/issues/1372)

For every k at least seven, all sufficiently large orders admit edge-critical graphs with the stated quadratic lower coefficient and an explicit error of order three halves. At nine colors this gives 2/5 and disproves the predicted limit 1/3. A separate sequence realizes the coefficient with every proper subgraph colorable in fewer colors. The optimum and the six-color problem remain open.

The [written proof](../../results/erdos-917-critical-graphs/PROOF.md) uses odd cycles. The [formal construction](../../lean/Conjectures/Erdos917Grids.lean) uses two paths with incompatible endpoint colors, so either parity works. Every cross edge survives [critical extraction](../../lean/Conjectures/Erdos917Edges.lean). For grid count t equal to the number of colors minus four, the [explicit error constant](../../lean/Conjectures/Erdos917Bounds.lean) is 10t + 5.

Checked 6 project modules with source digest `f8d04a8dff6cc18c5a18e3f8c8ffea80d4175dc076cb4cf7aa3ce8e43f986644`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos917Critical --out "$out/Erdos917Critical" --require Erdos917.exists_dense --require Erdos917.lower_bound --require Erdos917.nine_colors --require Erdos917.nine_disproof --require Erdos917.critical_sequence
```
