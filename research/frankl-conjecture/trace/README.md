# Weighted traces after three-point erasure

Let $`Q`$ be a finite union-closed family with nonempty ground set and inclusion-monotone nonnegative integer weights. Suppose every point has weighted frequency below one half. This includes the [three-point projection](../THREE-POINT-EXTENSIONS.md#consequence-for-the-unrestricted-problem) with weights from 1 to 8.

There is a nonempty set $`W`$ of ground points such that every member meets $`W`$ in zero or at least three points. In the original family, a strict implication runs from each nonempty proper subset of $`W`$ to its complement in $`W`$. The strict implication graph of the traces on $`W`$ is strongly connected. An arc $`z \to x`$ means that for some trace $`R`$ containing $`z`$, among traces contained in $`R`$, membership of $`z`$ implies membership of $`x`$ but not conversely.

For each positive integer $`i`$ up to the maximum weight, take the upper layer of sets of weight at least $`i`$. Each set occurs in exactly as many layers as its weight. The total mass and each point count are therefore preserved. Apply [`Frankl.Layered.obstruction`](WeightedTrace.lean#L647).

[Lean proof of `Frankl.weighted_trace`](WeightedTrace.lean#L670).

From `lean/` run `lake env lean ../research/frankl-conjecture/trace/WeightedTrace.lean`.

Adapted from [Adam Betka’s Lean proof](https://github.com/adambetka2/solved-conjectures/tree/783cd72cc208310b3805967398b98d6f74fbf322/conjectures/partial/frankl-union-closed/lean/Frankl) ([MIT](LICENSE)).
