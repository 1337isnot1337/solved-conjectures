# Lean formalization of the finite proof

[Lean source](../../lean/Conjectures/ErdosAggregatePowerSums.lean), namespace `ErdosAggregatePowerSums`.

## Status

The theorem of [PROOF.md](PROOF.md) is verified in Lean, including the finite estimate (F), the
limit superior form and the upper bound for the rotation by $`\sqrt2`$. No published result is
assumed. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

A separate [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md#external-lean-proof-of-the-mission-goal) gives the sharp weighted minimum and the asymptotic coefficient for limit superiors in [the companion paper](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/SHARP.md).

## Conventions

The points are `z : ℕ → ℂ` with every value of modulus one, indexed from zero, so `z 0` is the
written $`z_1`$. `S z k m` is $`\sum_{j \lt m} z_j^k`$, the written $`S_m(k)`$. All logarithms
are natural. `prefixSup` and `prefixLimsup` take values in the extended nonnegative reals, so
they may be infinite. `R z n k b` is the written $`R_k`$ with centre `b`, and $`q=n+1`$.

## The inequality

`aggregate_prefix_bound` proves (2) of Erdős with $`c=1/(2\pi)`$ for every $`n\ge1`$, with each supremum over all positive prefix lengths.

**Lean excerpt**

```lean
theorem aggregate_prefix_bound (z : ℕ → ℂ) (hz : IsUnitSequence z) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) <
      ∑ k ∈ Finset.Icc 1 n, prefixSup z k
```

`aggregate_max_bound` is the stronger form with maxima over the lengths $`1\le m\le n`$. The
length attaining the maximum may depend on $`k`$.

**Lean excerpt**

```lean
theorem aggregate_max_bound (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log n / (2 * π) <
      ∑ k ∈ Icc 1 n, (Icc 1 n).sup' (nonempty_Icc.mpr hn) fun m => ‖S z k m‖
```

`sum_max_le_sum_prefixSup` states that the sum of these maxima is at most the sum of the
suprema. `aggregate_limsup_bound` is the same strict lower bound for the sum of the limit
superiors `prefixLimsup z k`.

## The finite estimate

`finite_estimate` is (F), both inequalities, for arbitrary complex centres.

**Lean excerpt**

```lean
theorem finite_estimate {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))
      ≤ 2 * π * ∑ k ∈ Icc 1 n, R z n k (b k) ∧
    ((n : ℝ) + 1) * Real.log n <
      Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))
```

Only the first `n` points enter the sum of the `R z n k (b k)`.

## Order of growth

`rot j` is $`\exp(2\pi i (j+1)\sqrt2)`$. The single sequence serves every $`n`$.

**Lean excerpt**

```lean
theorem rotation_upper_bound (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, prefixSup rot k
      ≤ ENNReal.ofReal (4 * n * ∑ k ∈ range n, 1 / ((k : ℝ) + 1))
```

## One difference from the written proof

The written proof defines $`P=(DD^*)^{-1/2}`$ and obtains nonnegative entries from a binomial
series. The Lean file defines the entries of $`P`$ by the sine eigenbasis. It proves that they
are nonnegative through a telescoping identity: with $`q=n+1`$ and
$`F(d)=\sum_{l=1}^{n}\cos(dl\pi/q)/\sin(l\pi/(2q))`$,

```math
F(d)-F(d+2)=\cot\frac{(d+\frac12)\pi}{2q}+\cot\frac{(d+\frac32)\pi}{2q}\ge0
\qquad(0\le d,\ d+2\le q),
```

together with the symmetry $`F(2q-d)=F(d)`$. The Lean proof uses only the inequality. The norm
identity $`\lVert PD\rVert=1`$ is replaced by the bilinear bound that the argument needs, from
Parseval for the sine system and Bessel for the half-integer cosine system.

## Mission statement

`aggregate_prefix_bound` has the same statement as the goal of the
[maximal prefix power sums mission](../../integrations/prove2me/missions/erdos-maximal-prefix-power-sums),
with identical copies of its definitions in the namespace of this module. The [proof of the limit superior mission](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md#external-lean-proof-of-the-mission-goal) uses the mission definitions directly.

## Check

From `lean/`:

```sh
lake build Conjectures.ErdosAggregatePowerSums
```
