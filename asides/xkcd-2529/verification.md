# Checking the marble-walk proofs

[Back to the question](README.md) · [Exact counts](counting.md) · [Limits](limits.md) · [Perfect lines](perfect.md) · [Approximation](approximation.md)

This aside studies the uniform distribution on completed self-avoiding walks on the infinite square grid. The origin is unmarked. The [Lean entry point](../../lean/Conjectures/Asides/Xkcd2529.lean) imports the proof, with declarations in the `MarbleWalk` namespace. The files use the repository’s pinned Lean package. This material is outside the collection’s ranked results.

## What the kernel checked

| Statement | Defining source and selected declarations |
| --- | --- |
| Completed walks, no repeats and marks | [Walks](../../lean/Conjectures/Asides/Xkcd2529Walk.lean) · `mem_walks`, `walks_nodup`, `marks_index`, `beads_card` |
| Maximum over all real lines | [Lines](../../lean/Conjectures/Asides/Xkcd2529Lines.lean) · `score_spec` |
| Exact count, mean and distribution for arbitrary positive spacing | [Matrix formula](../../lean/Conjectures/Asides/Xkcd2529Matrix.lean) · `Polynomial.matrix_count`, `Polynomial.matrix_formula`, `Polynomial.matrix_law` |
| The drawing, histogram and mean | [Examples](../../lean/Conjectures/Asides/Xkcd2529Illustration.lean) · `drawing_check`, `illustrated`, `three_steps` and [triple counts](../../lean/Conjectures/Asides/Xkcd2529Totals.lean) · `Example.triple_counts` |
| Set multiplicities and savings | [Grouping](../../lean/Conjectures/Asides/Xkcd2529Grouped.lean) · `Grouping.histogram`, `Grouping.displacement_bound` and [set count](../../lean/Conjectures/Asides/Xkcd2529Grouping.lean) · `Grouping.distinct_bound` |
| Lower tails and growth at fixed spacing | [Finite tails](../../lean/Conjectures/Asides/Xkcd2529Tail.lean) · `finite_tail` and [limits](../../lean/Conjectures/Asides/Xkcd2529Log.lean) · `stretched`, `logarithmic_lower`, `diverges` |
| Three lattice estimates | [Pattern frequency](../../lean/Conjectures/Asides/Xkcd2529Frequency.lean) · `pattern_frequency`, [displacement](../../lean/Conjectures/Asides/Xkcd2529Subballistic.lean) · `sub_ballistic` and [count excess](../../lean/Conjectures/Asides/Xkcd2529Wide.lean) · `walk_excess` |
| Upper tails and limits | [Uniform upper tails](../../lean/Conjectures/Asides/Xkcd2529Uniform.lean) · `uniform_exponential`, `triple_vanishes` and [means](../../lean/Conjectures/Asides/Xkcd2529Means.lean) · `fixed_marks`, `fixed_spacing`, `uniform_product` |
| Incidence, polynomial approximation and bounds on the required counts | [Incidence](../../lean/Conjectures/Asides/Xkcd2529Incidence.lean) · `Approx.rich_bound`, `Approx.certified` and [uniform estimates](../../lean/Conjectures/Asides/Xkcd2529Queries.lean) · `Approx.uniform_error`, `Approx.uniform_grouping` |
| Perfect-line counts for spacings 1 through 4 | [First two](../../lean/Conjectures/Asides/Xkcd2529Formulas.lean) · `Perfect.one`, `Perfect.two` and [series](../../lean/Conjectures/Asides/Xkcd2529Series.lean) · `Perfect.series_three`, `Perfect.series_four` |
| Rates for perfect and nearly perfect walks | [Small spacings](../../lean/Conjectures/Asides/Xkcd2529RateFour.lean) · `Perfect.rate_four`, [sublinear misses](../../lean/Conjectures/Asides/Xkcd2529Near.lean) · `Perfect.near_root`, `Perfect.near_probability` and [cost per step](../../lean/Conjectures/Asides/Xkcd2529Perfect.lean) · `Perfect.uniform_cost`, `Perfect.rate_limit` |

The maximum over all real lines is justified by a geometric equivalence. The exact example is proved from the walk definition through a split at the midpoint and integer packing. The rational functions for small spacings are checked by identities on a finite set of states and induction on coefficients. These checks include the reductions from walks. No numerical output from Python is a premise.

**Conditional result.** Only the final section of [the limits page](limits.md) uses the two extra estimates from [Lu’s preprint, version 2](https://arxiv.org/abs/2612.12470v2). The [implications](../../lean/Conjectures/Asides/Xkcd2529Conditional.lean) `Quantitative.conditional` and `Quantitative.few_marks` explicitly require [the count and diameter hypotheses](../../lean/Conjectures/Asides/Xkcd2529Gaps.lean). Those hypotheses have not been independently verified here.

**Scope.** The [calculator](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/split.py) and the bit-operation analysis in [the approximation argument](approximation.md) are outside the Lean proof. The sharp growth order for fixed spacing remains undetermined here. A [second Codex session](REVIEW.md) checked the walk model, the finite calculation and selected proof arguments. This is a scoped review by another session of the same system. A kernel check establishes the formal statements under their stated conventions.

## Reproduce the verification

On `main`, start at the repository root with the pinned toolchain and Mathlib dependencies installed. This Bash command reads the [project audit](../../lean/ProofAudit.lean). It accepts a name before a comma and the last name before the closing bracket. The count check stops the run if a name goes missing.

```bash
set -euo pipefail
mapfile -t names < <(sed -n 's/^[[:space:]]*`\(MarbleWalk\.[A-Za-z0-9_.]*\)[],][[:space:]]*$/\1/p' lean/ProofAudit.lean)
test "${#names[@]}" -eq 157
args=()
for name in "${names[@]}"; do
    args+=(--require "$name")
done
python3 scripts/verify_lean_target.py --root Conjectures.Asides.Xkcd2529 \
    "${args[@]}" --out "$(mktemp -d)"
```

On `research`, the [pinned checker](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/verify.py) reads the [same names](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/endpoints.txt) from a separate file. Follow the [rebuild instructions](README.md#check-the-proof-files) for that branch.

The [target verifier](../../scripts/verify_lean_target.py) rebuilds every local dependency with warnings treated as errors, audits every owned declaration including private ones, and invokes [stock-kernel replay](../../scripts/replay_lean.py). For the entire package the command is `bash scripts/verify_lean.sh`. [Hosted Lean runs](https://github.com/1337isnot1337/solved-conjectures/actions/workflows/lean.yml) are separate from the target check.

### Local verification record

The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/05576aa6fbf4bdafd77b30b4e00cf385d2bd467c) passed on 16 December 2026 with Lean 4.35.0. The check covered **178 modules, 3,799 declarations, 2,759 theorems and 157 required names**. All proof and verifier input hashes matched the publication copy. The only allowed transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Record | SHA-256 |
| --- | --- |
| Target receipt | `242e9112d4bcb194f2b74d90e7cbcead91fdf1c9429d3a599dd2cec47827d029` |
| Pinned Lake manifest | `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953` |
| Python calculator | `09ab7f5854a9171a5bc711ce153e62353c20513cb842013ac36698f68765bef3` |

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2573) records the checks and publication history. Receipt files contain timestamps and local paths, so a fresh run will produce a different receipt hash.

## Sources and credit

Randall Munroe posed the question in the middle panel of [xkcd 2529](https://xkcd.com/2529/). The [2021 discussion on Mathematics Stack Exchange](https://math.stackexchange.com/questions/4278273/expected-number-of-collinear-points-in-non-repeating-random-walk-from-xkcd) also discusses conditioning. Its time indexing differs from the positive marking times here. Earlier experiments include [altayhunter](https://github.com/altayhunter/xkcd-2529), [badly-drawn-wizards](https://github.com/badly-drawn-wizards/weirdly_concrete), [AMindToThink](https://github.com/AMindToThink/WeirdlyConcreteXKCD) and [AndrewMirror](https://github.com/AndrewMirror/XKCD_solution_2529_2). The bounded source search supports no priority claim.

The [lattice proof guide](lattice.md) credits the authors of the three underlying estimates. The use of two interchangeable paths is related to Section 3 of [Duminil-Copin, Glazman, Hammond and Manolescu](https://arxiv.org/abs/1305.1257). The [approximation page](approximation.md) cites the crossing, inclusion–exclusion and counting arguments.

If you use this work, please credit OpenAI Codex and Cinna Davis for the notes and formalization, credit the original question and any earlier results you use, and cite both [itsdavis.com](https://itsdavis.com/) and the [specific proof or verification record](https://github.com/1337isnot1337/solved-conjectures/tree/main/asides/xkcd-2529). For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
