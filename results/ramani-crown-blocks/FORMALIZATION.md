# Lean formalization of the crown-block theorem

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3810) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The development proves the theorem of the [written proof](PROOF.md), including the classification of the optimal pairs, the exception of order eight, the lower bound for the linear Turán number and the divisibility condition of Section 6. No published theorem is assumed. Ramani's transfer from blocks to crown-free hypergraphs is proved in the development.

The main module is [RamaniCrownBlocks.lean](../../lean/Conjectures/RamaniCrownBlocks.lean). Its parts are in [the folder of the same name](../../lean/Conjectures/RamaniCrownBlocks).

## Definitions

* `IsBlock r G`: `G` is a nonempty finite family of `r`-element sets, and two distinct members share exactly one point.
* `IsTransversal h G B`: `B` is a set of points of `G` that meets every edge in at least $`h`$ points. `IsMinTransversal` adds that no such set is smaller, and `tau h G` is the minimum size. Dropping the condition that `B` consists of points of `G` gives the same minimum transversals, by `isMinTransversal_iff_forall`.
* `rho r k`: the supremum of $`|E(G)|/\tau_{r-k+2}(G)`$ over the `r`-uniform blocks on the natural numbers. `ratio_le_rho` shows that a block on any type of points is counted, so nothing is lost.
* `PlaneExists q`: some finite projective plane in Mathlib's sense, `Configuration.ProjectivePlane`, has order $`q`$. The definition uses planes in the lowest universe, and `PlaneExists.of_plane` shows that this loses nothing.
* `IsPencilPair q h G B`: up to an injective relabelling, `G` consists of the lines of a plane of order $`q`$ that avoid a point $`o`$ together with $`h`$ lines through $`o`$, and `B` consists of the points other than $`o`$ on those $`h`$ lines.
* `IsArcPair G B`: a plane of order eight has ten lines with no three concurrent. `G` consists of the lines left after nine of them are deleted, and `B` of the points that do not lie on two deleted lines.
* `exLin r k n`: the largest number of edges in a linear `r`-uniform hypergraph on `Fin n` without a `k`-crown. The base of a crown meets each petal in exactly one vertex. `crownFree_iff` shows that asking for a nonempty intersection is the same when $`k\ge2`$.

The number of petals is $`k=q-h+3`$, written `q - h + 3` in Lean. The subtraction is exact because every such theorem assumes $`h\lt q`$. The range $`h^2\ge q(q-h)`$ is written `q * (q - h) ≤ h ^ 2`, and `range_iff` shows that it is $`h\ge\frac{\sqrt5-1}{2}q`$.

## Theorems

All names are in the namespace `RamaniCrownBlocks`.

**Lean excerpt**

```lean
theorem le_rho (hP : PlaneExists q) (h2 : 2 ≤ h) (hq : h < q) :
    (q / h + 1 / q : ℝ) ≤ rho (q + 1) (q - h + 3)

theorem ratio_le (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
    (hr : q * (q - h) ≤ h ^ 2) (hne : ¬(q = 8 ∧ h = 5)) : (#G / #B : ℝ) ≤ q / h + 1 / q

theorem ratio_eq_iff (h2 : 2 ≤ h) (hq : h < q) (hr : q * (q - h) ≤ h ^ 2)
    (hne : ¬(q = 8 ∧ h = 5)) :
    (IsBlock (q + 1) G ∧ IsMinTransversal h G B ∧ (#G / #B : ℝ) = q / h + 1 / q) ↔
      IsPencilPair q h G B

theorem ratio_eq_eight_iff :
    (IsBlock 9 G ∧ IsMinTransversal 5 G B ∧ (#G / #B : ℝ) = 64 / 37) ↔ IsArcPair G B

theorem rho_eight : rho 9 6 = 64 / 37 ∧ (69 / 40 : ℝ) < 64 / 37

theorem exLin_lower (hP : PlaneExists q) (h2 : 2 ≤ h) (hq : h < q) :
    ∃ C : ℝ, ∀ n : ℕ, (q / h + 1 / q : ℝ) * n - C * √n ≤ exLin (q + 1) (q - h + 3) n
```

| Written statement | Lean |
| --- | --- |
| The truncated plane, asked about in Problem 10.1, is not optimal for any prime power | `truncated_not_optimal`, with `truncated_plane` for the ratio of the truncated plane |
| Lower bound (1) | `le_rho` |
| Upper bound in the range, whether or not a plane exists | `ratio_le` |
| Exact value when a plane exists, and for all odd prime powers | `rho_eq`, `rho_eq_of_odd` |
| Optimal pairs in the range | `ratio_eq_iff` |
| The exception of order eight | `ratio_le_eight`, `rho_eight`, `ratio_eq_eight_iff`, `exists_isArcPair` |
| Four petals, and the value 11/6 at order three | `rho_four`, `rho_four_four` |
| A fixed number of petals at least four, for orders at least $`3(k-3)`$ | `rho_fixed_petals` |
| Lower bound for the linear Turán number | `exLin_lower`, from the general transfer `exists_exLin_lower` |
| Section 2, transversals with at least $`hq`$ points | `eq_of_le_card` |
| Equations (2), (3), (4), (5), (7) and (9) | `lower_bound`, `IsBlock.sum_deg_edge`, `tight_bound`, `edges_bound`, `missing_bound`, `full_count` |
| Section 5, recovery of the plane | `isPencilPair_of_eq` |
| Section 6, the ceiling and the condition $`h\mid q`$ | `ratio_le_ceiling`, `dvd_of_ceiling`, `rho_lt_ceiling` |

The constant `C` in `exLin_lower` depends on $`q`$, $`h`$ and the chosen plane. The bound holds for every $`n`$, not just for large $`n`$.

Prime power orders exist by `planeExists_of_isPrimePow`, which uses Mathlib's plane over a finite field. The ten lines of order eight are the ones in the written proof, over the field with eight elements, and the argument that no three are concurrent is algebraic. The development contains no computer search.

## Scope

The formalization covers every theorem of the written proof. The questions that it leaves open are not addressed: the unrestricted Turán number, the value of the parameter below the range, and whether a block attains the ceiling for odd $`q`$ with $`h\mid q`$.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
