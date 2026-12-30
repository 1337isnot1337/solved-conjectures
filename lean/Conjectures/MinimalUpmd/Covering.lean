import Conjectures.TreeTreewidthGrids.FixedPoint
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.PartitionOfUnity

/-!
# Lebesgue's covering theorem for cubes

`exists_mem_many`: if no set of a finite open cover of the cube `[0,1]^J` meets two opposite faces,
then some point lies in at least `|J| + 1` sets of the cover.

The proof uses Brouwer's theorem for bounded maps from `Conjectures.TreeTreewidthGrids.FixedPoint`.
If every point lies in at most `|J|` sets, a partition of unity gives a map of the cube into a finite
union of proper affine subspaces that preserves the faces, but such a map is onto the open cube.
-/

namespace MinimalUpmd

open Set MeasureTheory
open scoped unitInterval

variable {J : Type*} [Fintype J]

/-- A continuous map of the cube that preserves all faces takes every value in the open cube. -/
lemma exists_eq_of_faces {g : (J → I) → J → ℝ} (hg : Continuous g)
    (h0 : ∀ x j, x j = 0 → g x j = 0) (h1 : ∀ x j, x j = 1 → g x j = 1) {c : J → ℝ}
    (hc : ∀ j, c j ∈ Ioo (0 : ℝ) 1) : ∃ x, g x = c := by
  let r : (J → ℝ) → J → I := fun x j => projIcc 0 1 zero_le_one (x j)
  have hr : Continuous r := continuous_pi fun j => continuous_projIcc.comp (continuous_apply j)
  let f : (J → ℝ) → J → ℝ := fun x j => projIcc (0 : ℝ) 1 zero_le_one (r x j + c j - g (r x) j)
  have hf : Continuous f := by
    refine continuous_pi fun j => continuous_subtype_val.comp (continuous_projIcc.comp ?_)
    exact ((continuous_subtype_val.comp ((continuous_apply j).comp hr)).add continuous_const).sub
      ((continuous_apply j).comp (hg.comp hr))
  obtain ⟨x, hx⟩ := TreeTreewidthGrids.exists_fixedPoint_of_continuous hf (R := 1) fun x => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have := (projIcc (0 : ℝ) 1 zero_le_one (r x j + c j - g (r x) j)).2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [this.1], this.2⟩
  refine ⟨r x, funext fun j => ?_⟩
  have hj : ((projIcc (0 : ℝ) 1 zero_le_one (r x j + c j - g (r x) j) : I) : ℝ) = x j := congrFun hx j
  have hrx : ((r x j : I) : ℝ) = x j := by
    have h2 : x j ∈ Icc (0 : ℝ) 1 := hj ▸ Subtype.prop _
    simp only [r, projIcc_of_mem zero_le_one h2]
  have hr01 := (r x j).2
  have hcj := hc j
  rw [coe_projIcc, ← hrx] at hj
  rcases lt_trichotomy (g (r x) j) (c j) with h | h | h
  · have h2 : ((r x j : I) : ℝ) = 1 := by
      rcases le_total 1 ((r x j : ℝ) + c j - g (r x) j) with h3 | h3
      · rw [min_eq_left h3, max_eq_right zero_le_one] at hj; exact hj.symm
      · rw [min_eq_right h3, max_eq_right (by linarith [hr01.1])] at hj; linarith
    have := h1 (r x) j (Subtype.ext h2)
    linarith [hcj.2]
  · exact h
  · have h2 : ((r x j : I) : ℝ) = 0 := by
      rcases le_total 0 ((r x j : ℝ) + c j - g (r x) j) with h3 | h3
      · rw [min_eq_right (by linarith [hr01.2]), max_eq_right h3] at hj; linarith
      · rw [min_eq_right (by linarith), max_eq_left h3] at hj; exact hj.symm
    have := h0 (r x) j (Subtype.ext h2)
    linarith [hcj.1]

/-- Finitely many sets of at most `|J|` points do not span all points of the open cube. -/
lemma exists_notMem_spans {ι : Type*} [Finite ι] (p : ι → J → ℝ) :
    ∃ c : J → ℝ, (∀ j, c j ∈ Ioo (0 : ℝ) 1) ∧ ∀ s : Finset ι, s.Nonempty → s.card ≤ Fintype.card J →
      c ∉ affineSpan ℝ (p '' s) := by
  classical
  have := Fintype.ofFinite ι
  let A : Set (J → ℝ) := ⋃ s : {s : Finset ι // s.Nonempty ∧ s.card ≤ Fintype.card J},
    (affineSpan ℝ (p '' (s : Finset ι)) : Set (J → ℝ))
  have hA : volume A = 0 := by
    refine measure_iUnion_null fun ⟨s, hs, hsc⟩ => Measure.addHaar_affineSubspace _ _ fun htop => ?_
    have h1 : vectorSpan ℝ (p '' (s : Set ι)) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have h2 := finrank_vectorSpan_image_finset_le ℝ p s (n := s.card - 1)
      (by have := hs.card_pos; omega)
    rw [Finset.coe_image, h1, finrank_top, Module.finrank_fintype_fun_eq_card] at h2
    have := hs.card_pos
    omega
  have hB : volume (univ.pi fun _ : J => Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Real.volume_pi_Ioo]; simp
  obtain ⟨c, hc, hcA⟩ : ((univ.pi fun _ : J => Ioo (0 : ℝ) 1) \ A).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rwa [measure_sdiff_null hA]
  exact ⟨c, fun j => hc j (mem_univ j), fun s hs hsc h => hcA (mem_iUnion.2 ⟨⟨s, hs, hsc⟩, h⟩)⟩

open scoped Classical in
/-- **Lebesgue's covering theorem.** If the finitely many open sets `U i` cover the cube `[0,1]^J` and
none of them meets two opposite faces, some point lies in at least `|J| + 1` of them. -/
theorem exists_mem_many {ι : Type*} [Fintype ι] {U : ι → Set (J → I)} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (hface : ∀ i j, ¬ ((∃ x ∈ U i, x j = 0) ∧ ∃ x ∈ U i, x j = 1)) :
    ∃ x, Fintype.card J + 1 ≤ (Finset.univ.filter fun i => x ∈ U i).card := by
  by_contra! hcon
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (isClosed_univ) U hU
    (locallyFinite_of_finite U) fun x _ => mem_iUnion.2 (hcov x)
  have hsum : ∀ x, ∑ i, f i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)
  have hzero : ∀ i x, x ∉ U i → f i x = 0 := fun i x hx => by
    by_contra h
    exact hx (hf i (subset_tsupport _ h))
  let p : ι → J → ℝ := fun i j => if ∃ x ∈ U i, x j = 0 then 0 else 1
  let g : (J → I) → J → ℝ := fun x => ∑ i, f i x • p i
  have hgj : ∀ x j, g x j = ∑ i, f i x * p i j := fun x j => by simp [g]
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (f i).continuous.smul continuous_const
  obtain ⟨c, hc, hcs⟩ := exists_notMem_spans p
  obtain ⟨x, hx⟩ := exists_eq_of_faces hg
    (fun x j hj => by
      rw [hgj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : x ∈ U i
      · have h' : ∃ x ∈ U i, x j = 0 := ⟨x, h, hj⟩
        simp only [p, h', ite_true, mul_zero]
      · rw [hzero i x h, zero_mul])
    (fun x j hj => by
      rw [hgj, ← hsum x]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x ∈ U i
      · have h' : ¬ ∃ x ∈ U i, x j = 0 := fun h' => hface i j ⟨h', x, h, hj⟩
        simp only [p, h', ite_false, mul_one]
      · rw [hzero i x h, zero_mul]) hc
  obtain ⟨i₀, hi₀⟩ := hcov x
  refine hcs (Finset.univ.filter fun i => x ∈ U i) ⟨i₀, by simp [hi₀]⟩ (Nat.lt_succ_iff.1 (hcon x)) ?_
  rw [← hx]
  have h2 : g x = ∑ i ∈ Finset.univ.filter (fun i => x ∈ U i), f i x • p i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    rw [hzero i x (by simpa using hi), zero_smul]
  have h3 : ∑ i ∈ Finset.univ.filter (fun i => x ∈ U i), f i x = 1 := by
    rw [← hsum x]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i x (by simpa using hi)
  refine convexHull_subset_affineSpan _ ?_
  rw [h2]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => f.nonneg i x) h3 fun i hi =>
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩

end MinimalUpmd
