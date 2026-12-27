# Lean formalization: a sharp line bound for finite linear spaces

Source: [`ErdosFowlerSosWilsonLines.lean`](../../lean/Conjectures/ErdosFowlerSosWilsonLines.lean) and [`Core.lean`](../../lean/Conjectures/ErdosFowlerSosWilsonLines/Core.lean), namespace `ErdosFowlerSosWilsonLines`. Written proof: [`PROOF.md`](PROOF.md).

Theorem 1, Theorem 2 with constructions A, B and C as written, and the statements about two disjoint lines are verified.

## Definitions

Points are `Fin (n ^ 2 + n + 1)` and a line family (`LineFamily n`) is a finite set of finite sets of points.

* `IsTwoDesignOn S lines`: every line is a subset of $`S`$ with at least two points, and each pair of distinct points of $`S`$ lies on exactly one line. A linear space is `IsTwoDesignOn univ lines`.
* `IsNearPencil`: a linear space with a line containing all points but one.
* `IsProjectivePlane n`: $`n\ge 2`$ and a linear space on $`n^2+n+1`$ points with all lines of size $`n+1`$.
* `IsOneLineBreak n`: a plane of order $`n`$ with one line replaced by a linear space, with at least two lines, on its points.
* `IsTwoLineBreak n` (construction A): a plane of order $`n`$ with two different lines replaced by linear spaces with exactly $`n+1`$ lines each.
* `IsPlaneDeletion n`: there are a plane of order $`n+1`$, an injection of the $`n^2+n+1`$ points into its points, and two different plane lines that each contain at most one image point, such that the lines are the preimages of plane lines with at least two points.

The first four agree with the definitions of the Prove2Me mission [`erdos-two-designs-line-bound`](../../integrations/prove2me/missions/erdos-two-designs-line-bound).

## Theorems

**Lean excerpt**

```lean
theorem line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) (hb : 2 ≤ lines.card) (hnear : ¬ IsNearPencil lines)
    (hplane : ¬ IsProjectivePlane n lines) (hbreak : ¬ IsOneLineBreak n lines) :
    n ^ 2 + 3 * n + 1 ≤ lines.card

theorem equality_iff (n : ℕ) (hn : 5 ≤ n) (lines : LineFamily n) :
    (IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil lines ∧
        ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      IsTwoLineBreak n lines ∨ IsPlaneDeletion n lines

theorem equality_possible_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧
        ¬ IsNearPencil lines ∧ ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      (∃ plane : LineFamily n, IsProjectivePlane n plane) ∨
        ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane

theorem disjoint_line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines) (hB : B ∈ lines)
    (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 1 ≤ lines.card

theorem disjoint_equality_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧
      lines.card = n ^ 2 + 3 * n + 1 ∧
      ∃ A ∈ lines, ∃ B ∈ lines,
        A ≠ B ∧ A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B) ↔
    (∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane)

theorem disjoint_line_bound_of_no_plane (n : ℕ) (hn : 5 ≤ n)
    (hno : ¬ ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane)
    (lines : LineFamily n) (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines)
    (hB : B ∈ lines) (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 2 ≤ lines.card
```

The statements of `line_bound` and `disjoint_equality_iff` are the two goals of the Prove2Me mission.

## Constructions B and C

`AffinePlane q` is an affine plane of order $`q`$, given by its $`q+1`$ parallel classes. Constructions B and C are stated from it as in the written proof, up to a relabelling of the points.

| Lean theorem | Statement |
|---|---|
| `planeDeletion_iff` | for $`n\ge3`$, `IsPlaneDeletion` is equivalent to construction B or C |
| `equality_iff_written` | for $`n\ge5`$, the equality cases are exactly constructions A, B and C |
| `disjoint_classification` | for $`n\ge5`$, equality with two disjoint lines of size $`n+1`$ occurs exactly in construction C |
| `deBruijn_erdos_eq`, `replacement_nearPencil_or_plane` | each replacement in construction A is a near pencil or a projective plane |
| `exists_plane_of_prime` | there is a projective plane of every prime order |

## Not covered

* The existence of projective planes of composite order. The equality statements are equivalences with the existence of a plane.
* The exact minimum for disjoint lines when there is no plane of order $`n+1`$, which the written result also leaves open.
* The remarks in the written pages on the theorems of Totten and Batten and on earlier examples.

## Differences from the written proof

* The de Bruijn–Erdős inequality comes from Mathlib (`Configuration.HasLines.card_le`). Its equality case is proved in the module.
* The missing pairs in the case $`D=2`$ are reconstructed by the counting argument noted in the review, without a Gram representation.
* The completion of Section 8 adds two coordinates to the rows. The plane obtained from all $`n+2`$ coordinates is written down directly in dual form (`dual_plane`), without first forming the affine plane.

## Check

From `lean/`:

```sh
lake build Conjectures.ErdosFowlerSosWilsonLines
```

The theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The files use no `sorry` and no `native_decide`.
