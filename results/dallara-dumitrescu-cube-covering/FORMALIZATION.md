# Lean formalization of the higher-dimensional cube covering bound

The module formalizes the main theorem of [the written proof](PROOF.md) in full: for every integer $`d\ge3`$,

```math
F(Q^d)\le 2^{-d}-\frac{1}{1088}\left(\frac{2}{7}\right)^{d-2}.
```

The final statement is `DallaraDumitrescuCubeCovering.F_le`. The corollary `DallaraDumitrescuCubeCovering.F_lt` gives the strict inequality $`F(Q^d)\lt 2^{-d}`$ for every $`d\ge3`$. Both theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The module contains no `sorry`, no custom axiom and no `native_decide`.

**Lean excerpt**

```lean
def cube {d : ℕ} (a : Fin d → ℝ) (s : ℝ) : Set (Fin d → ℝ) := Set.Icc a (fun i => a i + s)

noncomputable def disjointRatio {d : ℕ} (𝓕 : Finset ((Fin d → ℝ) × ℝ)) : ℝ≥0∞ :=
  (⨆ (T : Finset ((Fin d → ℝ) × ℝ)) (_ : T ⊆ 𝓕)
      (_ : (T : Set ((Fin d → ℝ) × ℝ)).PairwiseDisjoint (fun c => cube c.1 c.2)),
      volume (⋃ c ∈ T, cube c.1 c.2)) / volume (⋃ c ∈ 𝓕, cube c.1 c.2)

noncomputable def F (d : ℕ) : ℝ≥0∞ :=
  ⨅ (𝓕 : Finset ((Fin d → ℝ) × ℝ)) (_ : 𝓕.Nonempty) (_ : ∀ c ∈ 𝓕, 0 < c.2), disjointRatio 𝓕

theorem F_le (d : ℕ) (hd : 3 ≤ d) :
    F d ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d - 1 / 1088 * (2 / 7 : ℝ) ^ (d - 2))

theorem F_lt (d : ℕ) (hd : 3 ≤ d) : F d < ENNReal.ofReal ((1 / 2 : ℝ) ^ d)
```

## What the definitions model

- `cube a s` is the closed axis-parallel cube $`\prod_i[a_i,a_i+s]`$ in $`\mathbb R^d`$, written as an order interval in the product order on `Fin d → ℝ`.
- A family is a finite nonempty set of pairs (corner, side) with positive sides. `volume` is Lebesgue measure on `Fin d → ℝ`.
- A subfamily is disjoint when its cubes are pairwise disjoint sets, so disjoint cubes have no common point. This is the convention of the main theorem in `PROOF.md`.
- `disjointRatio` divides the largest volume of the union of a disjoint subfamily by the volume of the union of the family. `F d` is the infimum of this ratio over all admissible families, as in the source. Values lie in `ℝ≥0∞`, and the ratio is a finite positive real number for every admissible family.

## How the proof follows the written argument

1. **Planar input.** `gadget` lists the 52 squares from the table in `PROOF.md`. `small` holds the four attached copies, under the maps $`(u,v)\mapsto(a+u,\sigma(14+v))`$, and `largeF` holds the four quadrant squares of side 14. The kernel (`decide +kernel`) checks that the 212 open squares are pairwise disjoint and have total area $`1088=4(14^2+76)`$.
2. **Planar bounds (`planar_full`, `planar_excl`).** A pairwise disjoint set of small squares has area at most $`76`$. If every square in it misses the large square of quadrant $`q`$, its area is at most $`75`$; this covers the case where the bottom row of gadget $`q`$ is forbidden. Each bound uses a lattice-point certificate. Every non-excluded square of area $`s^2`$ contains at least $`s^2`$ certificate points, and the certificate has $`76`$ points (respectively $`71+4`$ or $`75`$). Each point lies in at most one square of a disjoint family, which proves the bound. The kernel checks the certificates. For the second bound, the proof splits on whether the side-two tile with gadget corner $`(5,1)`$ is selected, because the fractional point bound without the bottom row is $`19`$, not $`18`$. This replaces the branching search of `verify-planar-gadget.py` by a proved-correct checker. It establishes the upper bounds $`76=4\cdot19`$ and $`75=3\cdot19+18`$ for the four-gadget arrangement; it does not show that the per-gadget values $`19`$ and $`18`$ are attained, which the lifting argument does not need. Certificates are lists checked as multisets: a point may be repeated, the count of points in a square includes repetitions, and the certificate size is the list length, so the counting argument is unchanged.
3. **Lifting (`fam`, `core`).** For height $`H=28n`$, `fam k n` is the family of cubes $`S\times\prod_i[j_is,(j_i+1)s]`$ in $`\mathbb R^{k+2}`$ over all 212 planar squares. `core` proves the counting estimate $`\sum s^{k+2}\le 76(14n+1)^k+n^k(14^{k+2}-8^k)`$ for every disjoint subfamily. Its parts follow the proof: `card_large` bounds the number of large cubes by $`(H/2L)^k`$, `card_cov` counts the even atoms in each box, `per_atom` gives the fiber bound $`U`$ (or $`U-1`$ plus the large cube's penalty), and the final step is double counting.
4. **Measure theory.** `volume_disjoint_le` bounds the volume of a disjoint subfamily by the sum of the cube volumes. `volume_union_ge` bounds the union from below by pairwise disjoint open boxes of total volume $`1088H^k`$. `disjointRatio_fam_le` combines the two into the explicit finite bound

```math
\frac{76\left(\tfrac12+\tfrac1{28n}\right)^k+196\cdot2^{-k}-(2/7)^k}{1088}.
```

5. **Limit.** `tendsto_R` lets $`n\to\infty`$, and `F_le` takes the infimum.

## Scope

The module covers the complete main theorem for every $`d\ge3`$, including the planar gadget estimates and the lifting argument. It assumes nothing as a hypothesis. The hypothesis $`d\ge3`$ of `F_le` and `F_lt` matches the written statement; the Lean proofs do not use it, but the module states only the source's range. It does not formalize the closing remark of `PROOF.md` on the interior-disjoint (boundary-contact) convention, and it does not state the explicit witness heights for finite $`H`$, apart from the general bound `disjointRatio_fam_le` for every $`n\ge1`$. The exact value of $`F(Q^d)`$ remains open and is not addressed.

Check it with `lake build Conjectures.DallaraDumitrescuCubeCovering` (about 40 seconds on one core).

[Lean source](../../lean/Conjectures/DallaraDumitrescuCubeCovering.lean)
