# Lean proof of the clique-partition ratio

The [final module](../../lean/Conjectures/ErdosFaudreeOrdmanFinal.lean) proves the [ratio theorem](PROOF.md). The maximum normalized ratio tends to 1/56. For a real constant c, infinitely many orders admit a graph with an edge and with cp(G)/cc(G) strictly greater than c times the square of its order if and only if c ≤ 1/56. The [construction](../../lean/Conjectures/ErdosFaudreeOrdmanCliqueRatio.lean) supplies the endpoint and the finite lower bound below. The optimum at each finite order is a separate question.

**Lean excerpt**

```lean
theorem ratio_limit : Tendsto R atTop (nhds (1/56))
theorem strict_threshold (c : ℝ) :
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      c * (n : ℝ)^2 < (cp H : ℝ) / cc H}.Infinite ↔ c ≤ 1/56
```

## Definitions

For a finite vertex type, `IsEdgeCliqueCover G F` says that every member of the finset family `F` is a clique of `G` and every edge of `G` lies in some member. `IsEdgeCliquePartition G F` says that every member is a clique and every edge lies in exactly one member. `cc G` and `cp G` are the least cardinalities of such families, defined by `sInf`; existence is proved from the partition into single edges. `R n` is the supremum (a maximum for n ≥ 2) of $`\mathrm{cp}(H)/(n^2\,\mathrm{cc}(H))`$ over all `H : SimpleGraph (Fin n)` with nonempty edge set. All graphs are Mathlib's `SimpleGraph`.

The construction `G t r` lives on `Fin (7 * t + r)`. A labeling transported from the model type of $3t$ central vertices, four peripheries of $t$ vertices and $r$ isolated vertices defines adjacency: distinct labeled vertices are adjacent unless they lie in two different peripheries.

## Lower bound

**Lean excerpt**

```lean
theorem lower_half :
    (∀ t : ℕ, 1 ≤ t → 1 / 56 + 11 / (392 * (t : ℝ)) ≤ R (7 * t)) ∧
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      (n : ℝ) ^ 2 / 56 < (cp H : ℝ) / cc H}.Infinite ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, 1 / 56 - ε ≤ R n)
```

In words: $`R_{7t}\ge 1/56+11/(392t)`$ for every $t\ge1$; the strict inequality $`\mathrm{cp}(H)/\mathrm{cc}(H)\gt n^2/56`$ holds for infinitely many orders $n$; and for every $\varepsilon\gt0$ eventually $`R_n\ge 1/56-\varepsilon`$, using padding by up to six isolated vertices.

The supporting construction theorems are `cc_G_eq_four` ($`\mathrm{cc}=4`$ for $t\ge1$, including the lower bound that a clique meets at most one periphery) and `cp_G_ge` ($`2\,\mathrm{cp}\ge 7t^2+11t`$).

**Lean excerpt**

```lean
theorem cc_G_eq_four (t r : ℕ) (ht : 1 ≤ t) : cc (G t r) = 4
theorem cp_G_ge (t r : ℕ) : 7 * t ^ 2 + 11 * t ≤ 2 * cp (G t r)
```

The proof of `cp_G_ge` follows the written weight argument. Cross edges have weight $1$, central edges $-1$ and peripheral edges $-2$. `S_clique_le` proves that every clique has ordered weight at most $2$, which is the integer inequality

```math
ab-\binom a2-2\binom b2\le 1 .
```

`sum_S_partition` proves by double counting that the clique weights over any edge partition add up to the total weight $`7t^2+11t`$ over ordered pairs. All counting is symbolic in $t$ and $r$; the finite label tables ($6\times 6$ labels) are checked by kernel `decide`. No `native_decide` is used.

## First reductions for the upper bound

**Lean excerpt**

```lean
theorem cp_div_le_inv_two_cc {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.edgeSet.Nonempty) :
    (cp G : ℝ) / ((n : ℝ) ^ 2 * cc G) ≤ 1 / (2 * cc G)
theorem cp_eq_one_of_cc_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : cc G = 1) : cp G = 1
```

These are the steps in PROOF.md showing that an unbounded cover number, or cover number one, gives a vanishing normalized ratio.

## Upper bound

The [fixed-cover reduction](../../lean/Conjectures/ErdosFaudreeOrdmanLimit.lean) leaves cover numbers two through eight. The [overlap inequality](../../lean/Conjectures/ErdosFaudreeOrdmanNine.lean) treats nine or more. The formal argument uses [rounding at a large prime](../../lean/Conjectures/ErdosFaudreeOrdmanRound.lean) to build a partition from the fractional data.

The finite checks in the written proof and the formal proof differ. The counts below refer to Lean.

* With [three covering cliques](../../lean/Conjectures/ErdosFaudreeOrdmanThreeLimit.lean), the proof uses a [direct inequality](../../lean/Conjectures/ErdosFaudreeOrdmanThreeGain.lean) in place of a large subdivision.
* For [four](../../lean/Conjectures/ErdosFaudreeOrdmanFourLimit.lean), the square case checks integer identities on 38 internal and 330 outside simplices across 14 systems. The two adjacent orientations are checked separately. The [star certificates](../../lean/Conjectures/ErdosFaudreeOrdmanStarCheck.lean) group the pair tests by their coefficients.
* For [five](../../lean/Conjectures/ErdosFaudreeOrdmanFiveEnd.lean), the two interval checks have 3,856 and 8,388 leaves. They cover real scores and allow zero masses.
* The [six-cover proof](../../lean/Conjectures/ErdosFaudreeOrdmanSixEnd.lean) uses a quadratic bound. The [packing inequalities](../../lean/Conjectures/ErdosFaudreeOrdmanPackEnd.lean) handle seven and eight.

## Verification

The [targeted check](https://github.com/1337isnot1337/solved-conjectures/issues/990#issuecomment-7879970286) rebuilt 225 project modules with warnings treated as errors, audited their declarations and replayed the proof with Lean’s kernel. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. For the full package run `bash scripts/verify_lean.sh` from the repository root. The [Python checks](../../docs/verification.md#clique-partition-ratio) reproduce the separate written certificates.
