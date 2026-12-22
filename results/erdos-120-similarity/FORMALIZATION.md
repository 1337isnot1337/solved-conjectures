# Lean formalization of the two-summand theorem

The Theorem of the [written proof](SUMSETS.md) is fully formalized, with no theorem assumed. Both examples in the [overview](README.md) are formalized too. The source is [`Erdos120Sumsets.lean`](../../lean/Conjectures/Erdos120Sumsets.lean). Every declaration is in the namespace `Erdos120Sumsets`.

This is a partial result on the Erdős similarity problem. That problem, for an arbitrary infinite set or for a sum of two arbitrary infinite sets, remains open. Nothing here applies to a summand by itself.

## Definitions

* `spread P` is $`R(P)`$: Mathlib's `Metric.diam` of the finite set $`P\subset\mathbb R`$ divided by Mathlib's `Set.infsep`, the smallest distance between distinct points. It is used only for sets with at least two points.
* `HasSpreadBlocks X` is the hypothesis on the first summand. There is a sequence of finite subsets $`P_n\subseteq X`$ with at least two points, with $`\lvert P_n\rvert\to\infty`$, along which $`\log R(P_n)`$ is little-o of $`\lvert P_n\rvert^2/\log\lvert P_n\rvert`$ in Mathlib's sense.

**Lean excerpt**

```lean
def HasSpreadBlocks (X : Set ℝ) : Prop :=
  ∃ P : ℕ → Finset ℝ, (∀ n, (P n : Set ℝ) ⊆ X) ∧ (∀ n, 2 ≤ (P n).card) ∧
    Tendsto (fun n => (P n).card) atTop atTop ∧
    (fun n => Real.log (spread (P n))) =o[atTop]
      fun n => ((P n).card : ℝ) ^ 2 / Real.log (P n).card
```

`hasSpreadBlocks_iff` proves that this is equivalent to the form without sequences: for every $`\varepsilon\gt0`$ and every $`M`$ there is a finite $`P\subseteq X`$ with $`\lvert P\rvert\ge\max(M,2)`$ and $`\log R(P)\le\varepsilon\lvert P\rvert^2/\log\lvert P\rvert`$. In one direction take a late term of the sequence. In the other take $`\varepsilon=1/(n+1)`$ and $`M=n`$ for each $`n`$, and use $`\log R(P)\ge0`$.

## Theorems

`exists_compact_avoiding_sumsets`: if $`X`$ satisfies the hypothesis and $`Y`$ is any infinite set of reals, then for every $`\eta\gt0`$ there is one compact $`E\subseteq[0,1]`$ of Lebesgue measure greater than $`1-\eta`$ that contains no set $`x+t(X+Y)`$ and no set $`x+t(X-Y)`$, for all real $`t\ne0`$ and all real $`x`$.

**Lean excerpt**

```lean
theorem exists_compact_avoiding_sumsets {X Y : Set ℝ} (hX : HasSpreadBlocks X)
    (hY : Y.Infinite) {η : ℝ} (hη : 0 < η) :
    ∃ E : Set ℝ, E ⊆ Icc 0 1 ∧ IsCompact E ∧ 1 - η < (volume E).toReal ∧
      ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
        ¬ (x +ᵥ t • (X + Y)) ⊆ E ∧ ¬ (x +ᵥ t • (X - Y)) ⊆ E
```

The sums, differences, dilates and translates are Mathlib's pointwise set operations, and `volume` is Lebesgue measure.

`hasSpreadBlocks_factorial` and `hasSpreadBlocks_two_rpow` prove the hypothesis for $`\{1/n!:n\ge1\}`$ and for $`\{2^{-n^\alpha}:n\ge1\}`$ with $`1\le\alpha\lt2`$. The conclusions for these first summands are `exists_compact_avoiding_factorial_sumsets` and `exists_compact_avoiding_two_rpow_sumsets`. The set $`Y`$ is an arbitrary infinite set in both, so its scales may decrease as fast as desired.

## The proof in Lean

The argument follows the written one. The probability over independent uniform integers is a count of functions.

* `card_not_dense` is the random frequency lemma. With $`B=4L`$ digits, offsets $`b_1,\ldots,b_k`$ that decrease fast enough and a fixed $`s\in[1,2]`$, at most $`L(B-1)^k`$ of the $`B^k`$ digit vectors give phases that are not $`2/L`$-dense modulo one. `card_no_partial_hit` is the successive conditioning.
* `dense_of_phaseCell_eq` is the comparison of dilations through the matrix of $`k^2`$ circle coordinates, valid for every digit vector at once.
* `exists_assignment` is the union bound over independent draws, and `exists_budget` is the asymptotic estimate that makes it succeed.
* `exists_frequencies` provides one frequency for each interval, `volume_iUnion_arcs_le` bounds the length of the deleted arcs by $`200/L`$, and `exists_open_of_block` combines them for one finite block.

The Lean proof differs from the page in a few places.

* A copy inside $`E`$ lies in $`[0,1]`$, so the deleted set only has to meet the copies that lie in $`[0,1]`$, and finitely many intervals covering $`[0,1]`$ suffice for each factor-two range of dilations. The frequencies are repeated periodically over the intervals, but the deleted set is not periodic and there is no averaging over translates.
* The ratio of successive offsets is chosen after $`k`$, and the numerical constants differ. The written values $`B=16L`$, $`\rho=1/(32L)`$, $`L\exp(-k/B)`$ and $`80/L`$ are not reproduced as separate statements.
* Dilations are reduced to $`[1,2]`$ by replacing $`X`$ and $`Y`$ by $`aX`$ and $`aY`$ with $`a=\pm2^n`$. The hypothesis is invariant under this change (`HasSpreadBlocks.smul`).

## What is not covered

The comparison with earlier theorems in the [overview](README.md) and the [audit](AUDIT.md), including the counting and packing criteria, is not formalized. The remarks there about the limits of the method and the open cases are not formal statements. The script `check_sumsets.py` is separate and is not used.

The theorems above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
