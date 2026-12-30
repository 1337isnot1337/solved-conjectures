# Lean formalization of the theorem on paths of finite length

The [Lean module](../../lean/Conjectures/FinelyOpenFinitePaths.lean) proves both statements of the theorem in the [written proof](PROOF.md) for every dimension $`n\ge2`$. It is a partial formalization: four published theorems of classical potential theory are explicit hypotheses. Everything else is proved, with the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Main theorems

All names are in the namespace `FinelyOpenFinitePaths`.

* `exists_random_path`: there is a constant $`C\gt0`$ that depends only on $`n`$ with the following property. Let $`V`$ be a finely open set in an open ball of radius $`R`$, let $`x\in V`$, and let $`W`$ be a Brownian motion that starts at $`x`$. Then there is a probability measure on the space of continuous paths $`\gamma:[0,1]\to\mathbb R^n`$ such that almost every path starts at $`x`$, stays in $`V`$ before its end, ends outside $`V`$ and has finite length. The law of the end is the Keldysh measure, and the mean length is at most $`CR`$.
* `ae_accessible`: let $`V`$ be any finely open set and $`x\in V`$. The set of all points that are not accessible from $`x`$ has outer measure $`0`$ for the Keldysh measure.
* `aemeasurable_hittingPoint_compl`: the position of the Brownian motion at the time at which it reaches the complement of $`V`$ is almost everywhere measurable. So the Keldysh measure in the other two theorems is the law of this position and not the default value of an undefined image measure.

**Lean excerpt**

```lean
theorem ae_accessible.{u} (hn : 2 ≤ n) (hFC : FundamentalConvergence n) (hB : BaseTheorem n)
    (hS : HuntSweeping.{u} n) (hP : HuntHittingPoint.{u} n) (hVo : FinelyOpen V) (hx : x ∈ V)
    {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {W : ℝ≥0 → S → Eu n} (hW : IsBrownianFrom x W P) :
    keldysh W P V {y | ¬ Accessible V x y} = 0
```

The written theorem assumes that the complement of $`V`$ is not polar. The Lean theorems do not need this assumption. If the complement is polar, the Keldysh measure is $`0`$ (`keldysh_eq_zero_of_isPolar`, which uses `HuntSweeping`). `finelyOpen_of_isOpen` shows that open sets are finely open, so the classical case is included. `exists_random_path_closedBall` is the first theorem for a set in a closed ball.

## Definitions

The [file of definitions](../../lean/Conjectures/FinelyOpenFinitePaths/Defs.lean) contains the following objects.

* `SuperharmonicOn`: lower semicontinuous functions with values in $`(-\infty,\infty]`$ that are not identically $`\infty`$ on a component and satisfy the mean value inequality over closed balls. `fineTopology` is the coarsest topology that makes all superharmonic functions on $`\mathbb R^n`$ continuous, and `FinelyOpen` refers to it.
* `IsPolar`: some superharmonic function on $`\mathbb R^n`$ is $`\infty`$ on the set. `base A` is the set of fine limit points of $`A`$, that is, of points at which $`A`$ is not thin.
* `reduced` and `swept`: the infimum of the positive superharmonic functions that majorise a given function on $`A`$, and its lower semicontinuous regularization.
* `IsGreenFunction`: the Green function up to a positive constant factor that depends only on $`n`$.
* `IsBrownianFrom x W P`: all paths are continuous and start at $`x`$, and the coordinates of $`W-x`$ are independent real Brownian motions in the sense of Mathlib. The theorems hold for every such process; its existence is not part of the statements.
* `hittingTime`, `hittingPoint` and `keldysh`: the time $`T=\inf\{s\gt0:W_s\notin V\}`$, the position $`W_T`$, and the law of $`W_T`$ on $`\{T\lt\infty\}`$.
* `IsPathToBoundary` and `Accessible`: the paths of the theorem, with the length given by `eVariationOn`.

## Hypotheses

Each hypothesis is a proposition about the dimension $`n`$ and is stated in general form. None of them mentions paths of finite length.

* `FundamentalConvergence n` (Brelot, Cartan): the infimum of a family of superharmonic functions on an open set that is locally uniformly bounded below differs from its lower semicontinuous regularization only on a polar set.
* `BaseTheorem n`: the base of every set $`A`$ is a Borel set, and the points of $`A`$ outside the base form a polar set.
* `HuntSweeping n` (Hunt): let $`G`$ be the Green function of an open set $`\Omega`$, and let $`A\subset\Omega`$ be a Borel set. For a Brownian motion that starts at $`x\in\Omega`$, the law of the position at the hitting time of $`A`$, on the event that $`A`$ is hit before $`\Omega`$ is left, has the swept function of $`G(x,\cdot)`$ on $`A`$ as its Green potential.
* `HuntHittingPoint n`: at the hitting time of a Borel set $`A`$, if it is finite, the Brownian motion is almost surely in $`A`$ or in the base of $`A`$.

The written proof cites the base theorem and Hunt's theorem on sweeping from Armitage and Gardiner, Doob, and Blumenthal and Getoor. It states the latter as a formula for the swept function at the starting point. The form used here follows from it by the symmetry of swept Green functions. It derives the last fact from the strong Markov property. It does not name the fundamental convergence theorem, and uses instead that the swept function equals the original function on the base.

## The proof in Lean

The Lean proof has the same structure as the written proof, but it does not use Green lines of smooth domains. Lemmas 1 to 4 of the written proof are therefore not stated in their original form.

Let $`B`$ be the ball with the same centre and the radius $`2R`$, and let $`U`$ be the Green function of $`B`$ with pole $`x`$ minus its swept function on the part of the base of the complement of $`V`$ in $`B`$. Then, in the sense of distributions and with the right normalisation,

```math
\Delta U=\mu_x-\delta_x .
```

The paths are gradient lines of mollifications of $`U`$.

* In place of Lemma 1, the module studies the gradient flow of a smooth function with compact support and its transport of measures, and it proves a density bound for the time that the flow spends in a set.
* In place of Lemma 2, `IsAdm.low` bounds the integral of $`|\nabla U|^2`$ over the set where $`U\lt t`$, and `exists_total` bounds the integral of $`|\nabla U|`$ over the whole space, both for smooth functions $`U`$ of this kind. With the density bound these give the bounds for the mean lengths.
* In place of Lemmas 3 and 4, `exists_path_measure` gives a limit law of the paths. Its paths avoid a given polar set that does not contain $`x`$, and before their ends they avoid the points near which $`U`$ is small. This theorem has none of the four hypotheses.
* `isGreenFunction_green` proves that the explicit formula for the ball gives a Green function, and `isSource_dif` proves the equation above for $`U`$.
* `aemeasurable_hittingTime` proves that hitting times of Borel sets are almost everywhere measurable. It uses that analytic sets are measurable up to null sets, which is also proved here.
* The reduction from general sets to bounded sets is the one in the written proof.

The remark at the end of the written proof, on sets that are not Borel sets, needs no separate statement, because `FinelyOpen` does not include measurability. The sets obtained by removing another polar set are also finely open, because polar sets are finely closed.
