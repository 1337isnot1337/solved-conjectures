import Conjectures.MauldinMatrixSubrings.Classification
import Conjectures.MauldinMatrixSubrings.ErdosVolkmann

/-!
# Borel matrix rings of every allowed dimension

For a Borel additive subgroup `G` of the line, the upper triangular matrices with integer diagonal
and corner in `G` form a ring with identity of the same dimension as `G`. The diagonal, upper
triangular and full matrix algebras have dimensions two, three and four.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

/-- Upper triangular matrices with integer diagonal and corner in `G`. -/
def cornerRing (G : AddSubgroup ℝ) : Subring Mat where
  carrier := {a | a 1 0 = 0 ∧ (∃ m : ℤ, a 0 0 = m) ∧ (∃ n : ℤ, a 1 1 = n) ∧ a 0 1 ∈ G}
  zero_mem' := ⟨rfl, ⟨0, by simp⟩, ⟨0, by simp⟩, G.zero_mem⟩
  one_mem' := ⟨by simp, ⟨1, by simp⟩, ⟨1, by simp⟩, by simp [G.zero_mem]⟩
  add_mem' := by
    rintro a b ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, hG⟩ ⟨hb, ⟨m', hm'⟩, ⟨n', hn'⟩, hG'⟩
    exact ⟨by simp [ha, hb], ⟨m + m', by simp [hm, hm']⟩, ⟨n + n', by simp [hn, hn']⟩,
      G.add_mem hG hG'⟩
  neg_mem' := by
    rintro a ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, hG⟩
    exact ⟨by simp [ha], ⟨-m, by simp [hm]⟩, ⟨-n, by simp [hn]⟩, G.neg_mem hG⟩
  mul_mem' := by
    rintro a b ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, hG⟩ ⟨hb, ⟨m', hm'⟩, ⟨n', hn'⟩, hG'⟩
    refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb],
      ⟨m * m', by simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hm, hm']⟩,
      ⟨n * n', by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hn, hn']⟩, ?_⟩
    have := G.add_mem (G.zsmul_mem hG' m) (G.zsmul_mem hG n')
    convert this using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hn', mul_comm]

/-- The matrix with a single corner entry. -/
def cornerL : ℝ →ₗ[ℝ] Mat where
  toFun t := !![0, t; 0, 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r x := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matDim_cornerRing (G : AddSubgroup ℝ) :
    matDim (cornerRing G : Set Mat) = dimH (G : Set ℝ) := by
  have h : (cornerRing G : Set Mat) =
      ⋃ p : ℤ × ℤ, (fun a => a + !![(p.1 : ℝ), 0; 0, (p.2 : ℝ)]) '' (cornerL '' G) := by
    ext a
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, hG⟩
      refine ⟨(m, n), a 0 1, hG, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [cornerL, ha, hm, hn]
    · rintro ⟨⟨m, n⟩, t, ht, rfl⟩
      exact ⟨by simp [cornerL], ⟨m, by simp [cornerL]⟩, ⟨n, by simp [cornerL]⟩,
        by simpa [cornerL] using ht⟩
  have hinj : Function.Injective cornerL := fun x y h => by
    simpa [cornerL] using congrFun (congrFun h 0) 1
  rw [h, matDim_iUnion, iSup_congr fun p : ℤ × ℤ => matDim_translate _ _, ciSup_const,
    matDim_image _ hinj]

theorem measurableSet_cornerRing {G : AddSubgroup ℝ} (hG : MeasurableSet (G : Set ℝ)) :
    MeasurableSet (cornerRing G : Set Mat) := by
  have hent : ∀ i j, Measurable fun a : Mat => a i j := fun i j =>
    (show Continuous fun a : Mat => a i j by fun_prop).measurable
  have hZ : MeasurableSet (range ((↑) : ℤ → ℝ)) := (countable_range _).measurableSet
  have : (cornerRing G : Set Mat) = (fun a : Mat => a 1 0) ⁻¹' {0} ∩
      ((fun a : Mat => a 0 0) ⁻¹' range ((↑) : ℤ → ℝ) ∩
        ((fun a : Mat => a 1 1) ⁻¹' range ((↑) : ℤ → ℝ) ∩ (fun a : Mat => a 0 1) ⁻¹' G)) := by
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_range]
    constructor
    · rintro ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, h⟩; exact ⟨ha, ⟨m, hm.symm⟩, ⟨n, hn.symm⟩, h⟩
    · rintro ⟨ha, ⟨m, hm⟩, ⟨n, hn⟩, h⟩; exact ⟨ha, ⟨m, hm.symm⟩, ⟨n, hn.symm⟩, h⟩
  rw [this]
  exact ((hent 1 0) (measurableSet_singleton _)).inter (((hent 0 0) hZ).inter
    (((hent 1 1) hZ).inter ((hent 0 1) hG)))

/-- The algebra of upper triangular matrices. -/
def upperRing : Subring Mat where
  carrier := {a | a 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' := by intro a b (ha : a 1 0 = 0) (hb : b 1 0 = 0); simp [ha, hb]
  neg_mem' := by intro a (ha : a 1 0 = 0); simp [ha]
  mul_mem' := by
    intro a b (ha : a 1 0 = 0) (hb : b 1 0 = 0)
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

/-- The algebra of diagonal matrices. -/
def diagonalRing : Subring Mat where
  carrier := {a | a 0 1 = 0 ∧ a 1 0 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  one_mem' := by simp
  add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; simp [ha, hb, ha', hb']
  neg_mem' := by rintro a ⟨ha, ha'⟩; simp [ha, ha']
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, ha', hb']

theorem matDim_upperRing : matDim (upperRing : Set Mat) = 3 := by
  have : (upperRing : Set Mat) = triL '' univ := by
    ext a; constructor
    · intro (ha : a 1 0 = 0)
      refine ⟨![a 0 1, a 0 0, a 1 1], trivial, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [triL, ha]
    · rintro ⟨x, -, rfl⟩; exact show triL x 1 0 = 0 by simp [triL]
  rw [this, matDim_image _ triL_injective, Real.dimH_univ_pi_fin]; rfl

theorem matDim_diagonalRing : matDim (diagonalRing : Set Mat) = 2 := by
  have : (diagonalRing : Set Mat) = Matrix.diagonalLinearMap (Fin 2) ℝ ℝ '' univ := by
    ext a; constructor
    · rintro ⟨ha, ha'⟩
      refine ⟨fun i => a i i, trivial, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, ha']
    · rintro ⟨x, -, rfl⟩; exact ⟨by simp, by simp⟩
  rw [this, matDim_image _ Matrix.diagonal_injective, Real.dimH_univ_pi_fin]; rfl

theorem measurableSet_upperRing : MeasurableSet (upperRing : Set Mat) :=
  (show Continuous fun a : Mat => a 1 0 by fun_prop).measurable (measurableSet_singleton 0)

theorem measurableSet_diagonalRing : MeasurableSet (diagonalRing : Set Mat) :=
  ((show Continuous fun a : Mat => a 0 1 by fun_prop).measurable (measurableSet_singleton 0)).inter
    ((show Continuous fun a : Mat => a 1 0 by fun_prop).measurable (measurableSet_singleton 0))

/-- Every number in `[0,1] ∪ {2,3,4}` is the dimension of a Borel matrix ring with identity. -/
theorem exists_subring_of_mem_spec {t : ℝ≥0∞} (ht : t ∈ spec) :
    ∃ A : Subring Mat, MeasurableSet (A : Set Mat) ∧ matDim (A : Set Mat) = t := by
  rcases ht with ⟨s, ⟨h0, h1⟩, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨G, hG, hd⟩ := erdos_volkmann h0 h1
    exact ⟨cornerRing G, measurableSet_cornerRing hG, by rw [matDim_cornerRing, hd]⟩
  · exact ⟨diagonalRing, measurableSet_diagonalRing, matDim_diagonalRing⟩
  · exact ⟨upperRing, measurableSet_upperRing, matDim_upperRing⟩
  · exact ⟨⊤, by simp, by rw [Subring.coe_top]; exact matDim_univ⟩

end

end MauldinMatrixSubrings
