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
