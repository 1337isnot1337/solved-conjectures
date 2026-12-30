import Conjectures.ErdosRogersStarNumber.ThreeFace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Nearest lattice sites at a two-dimensional face

The lattice vectors that are tight at one point of a Voronoi cell are distinct modulo twice the
lattice. In dimension five, the vectors tight along a two-dimensional face lie in a lattice of rank
at most three, so there are at most eight classes. Three of them that are orthogonal to each other
make the face centrally symmetric.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Eight classes, first use: the pairing vector of a facet. -/
theorem class_cases₁ : ∀ A C U B : Fin 3 → ZMod 2, A ≠ 0 ∧ C ≠ 0 ∧ C ≠ A ∧ U ≠ 0 ∧ U ≠ A ∧
    U ≠ C ∧ A + U ≠ C ∧ B ≠ 0 ∧ B ≠ A →
    B = C ∨ A + B = C ∨ B = U ∨ B = A + U ∨ B = C + U ∨ A + B = C + U := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Eight classes, second use: two orthogonal pairs. -/
theorem class_cases₂ : ∀ A B C D : Fin 3 → ZMod 2, A ≠ 0 ∧ B ≠ 0 ∧ B ≠ A ∧ C ≠ 0 ∧ C ≠ A ∧
    C ≠ B ∧ C ≠ A + B ∧ D ≠ 0 ∧ D ≠ A ∧ D ≠ B ∧ D ≠ A + B →
    D = C ∨ D = A + C ∨ B + D = C ∨ B + D = A + C := by
  decide +kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ : Submodule ℤ E}

/-- Two tight vectors that are congruent modulo twice the lattice are equal. -/
theorem Tight.eq_of_congr {z s t w : E} (hz : z ∈ voronoiCell Λ) (hs : Tight Λ z s)
    (ht : Tight Λ z t) (hw : w ∈ Λ) (h : s = t + (2 : ℝ) • w) : s = t := by
  have h1 := hs.2
  have h2 := ht.2
  have h3 := hz _ (Λ.add_mem ht.1 hw)
  have h4 := real_inner_comm t w
  rw [h] at h1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1 h3
  have h5 : inner ℝ w w ≤ 0 := by linarith
  have h6 : w = 0 := inner_self_eq_zero.1 (le_antisymm h5 real_inner_self_nonneg)
  rw [h, h6, smul_zero, add_zero]

variable [FiniteDimensional ℝ E]

/-- The classes of the tight vectors modulo twice the lattice. -/
theorem exists_class [DiscreteTopology Λ] {P : Submodule ℝ E} (hP : Module.finrank ℝ P ≤ 3) {z : E}
    (hz : z ∈ voronoiCell Λ) (hzP : ∀ t, Tight Λ z t → t ∈ P) :
    ∃ κ : E → Fin 3 → ZMod 2,
      (∀ s t, Tight Λ z s → Tight Λ z t → κ (s + t) = κ s + κ t) ∧
      ∀ s t, Tight Λ z s → Tight Λ z t → κ s = κ t → s = t := by
  classical
  set M : Submodule ℤ E := Λ ⊓ P.restrictScalars ℤ with hM
  have hd : DiscreteTopology M := DiscreteTopology.of_subset (s := (Λ : Set E)) ‹_› inter_subset_left
  have hrank : Module.finrank ℤ M ≤ 3 := by
    have h1 := Real.finrank_eq_int_finrank_of_discrete (s := (M : Set E))
      (by rw [Submodule.span_eq]; exact hd)
    rw [Set.finrank, Set.finrank, Submodule.span_eq] at h1
    rw [← h1]
    refine (Submodule.finrank_mono (Submodule.span_le.2 fun x hx => ?_)).trans hP
    exact hx.2
  have hmem : ∀ t, Tight Λ z t → t ∈ M := fun t ht => ⟨ht.1, hzP t ht⟩
  let b := Module.finBasis ℤ M
  let κ₀ : M → Fin 3 → ZMod 2 := fun x i =>
    if hi : i.1 < Module.finrank ℤ M then ((b.repr x ⟨i, hi⟩ : ℤ) : ZMod 2) else 0
  have hadd : ∀ x y, κ₀ (x + y) = κ₀ x + κ₀ y := by
    intro x y
    funext i
    by_cases hi : i.1 < Module.finrank ℤ M
    · simp [κ₀, hi]
    · simp [κ₀, hi]
  have hinj : ∀ x y, κ₀ x = κ₀ y → ∃ w : M, (x : E) = y + (2 : ℝ) • (w : E) := by
    intro x y h
    have h1 : ∀ j, ∃ d : ℤ, b.repr x j - b.repr y j = 2 * d := by
      intro j
      have h2 := congrFun h ⟨j, j.2.trans_le hrank⟩
      simp only [κ₀, j.2, dite_true] at h2
      have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2.symm
      obtain ⟨d, hd⟩ := h3
      exact ⟨d, by exact_mod_cast hd⟩
    choose d hd using h1
    refine ⟨b.equivFun.symm d, ?_⟩
    have h2 : x = y + (2 : ℤ) • b.equivFun.symm d := by
      apply b.equivFun.injective
      rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
      funext j
      have := hd j
      simp only [Module.Basis.equivFun_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    have h3 := congrArg Subtype.val h2
    rw [Submodule.coe_add, Submodule.coe_smul] at h3
    rw [h3, ← Int.cast_smul_eq_zsmul ℝ]
    norm_num
  refine ⟨fun x => if h : x ∈ M then κ₀ ⟨x, h⟩ else 0, fun s t hs ht => ?_, fun s t hs ht h => ?_⟩
  · have h1 := hmem s hs
    have h2 := hmem t ht
    simp only [h1, h2, M.add_mem h1 h2, dite_true]
    exact hadd ⟨s, h1⟩ ⟨t, h2⟩
  · simp only [hmem s hs, hmem t ht, dite_true] at h
    obtain ⟨w, hw⟩ := hinj _ _ h
    exact hs.eq_of_congr hz ht w.2.1 hw

theorem finrank_perp {n : E} (hn : n ≠ 0) :
    Module.finrank ℝ (ℝ ∙ n)ᗮ + 1 = Module.finrank ℝ E := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  rw [finrank_span_singleton hn] at h1
  omega

/-- **Three orthogonal tight vectors** make a two-dimensional face centrally symmetric. -/
theorem symmetric_of_cube (hE : Module.finrank ℝ E = 5) {ψ z a b d : E} {W : Submodule ℝ E}
    (hLW : InFlat (face (voronoiCell Λ) ψ) W) (hW : Module.finrank ℝ W = 2)
    (hz : InnerPt W (face (voronoiCell Λ) ψ) z) (ha : Tight Λ z a)
    (hb : Tight Λ z b) (hd : Tight Λ z d) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hab : inner ℝ a b = 0) (had : inner ℝ a d = 0) (hbd : inner ℝ b d = 0) :
    ∃ c : E, ∀ x ∈ face (voronoiCell Λ) ψ, (2 : ℝ) • c - x ∈ face (voronoiCell Λ) ψ := by
  have hzK := hz.mem.1
  have hperp : ∀ t, Tight Λ z t → ∀ w ∈ W, inner ℝ t w = 0 := fun t ht w hw =>
    hz.inner_eq_zero (fun g hg => (ht.mem_face hzK).2 g hg.1) hw
  have hWU : W = ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ d)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ⟨⟨mem_perp.2 (hperp a ha w hw),
      mem_perp.2 (hperp b hb w hw)⟩, mem_perp.2 (hperp d hd w hw)⟩) ?_
    have h1 := finrank_perp ha0
    have h2 := finrank_inf_eq (mem_perp.2 hab) hb0
    have h3 := finrank_inf_eq (V := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ) ⟨mem_perp.2 had, mem_perp.2 hbd⟩ hd0
    omega
  refine ⟨(1 / 2 : ℝ) • (a + b + d), fun x hx => ?_⟩
  rw [smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
  have hxz : ∀ t, Tight Λ z t → Tight Λ x t := fun t ht => ht.of_eq (by
    have := hperp t ht _ (hLW x hx z hz.mem)
    rwa [inner_sub_right, sub_eq_zero] at this)
  have h1 := ((hxz a ha).add_iff (hxz b hb)).2 hab
  have h2 := (h1.add_iff (hxz d hd)).2 (by rw [inner_add_left, had, hbd, add_zero])
  have h3 := voronoi_neg (h2.sub_mem hx.1)
  rw [neg_sub] at h3
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have hda : inner ℝ d a = 0 := by rw [real_inner_comm, had]
  have hdb : inner ℝ d b = 0 := by rw [real_inner_comm, hbd]
  have h4 : a + b + d - x - z ∈ W := by
    rw [hWU]
    have e1 := (hxz a ha).2
    have e2 := (hxz b hb).2
    have e3 := (hxz d hd).2
    refine ⟨⟨mem_perp.2 ?_, mem_perp.2 ?_⟩, mem_perp.2 ?_⟩ <;>
      simp only [inner_sub_right, inner_add_right, hab, had, hbd, hba, hda, hdb]
    · linarith [ha.2]
    · linarith [hb.2]
    · linarith [hd.2]
  refine mem_face_of_eq hz.mem h3 ?_
  have h5 := hz.inner_eq_zero (fun g hg => hz.mem.2 g hg.1) h4
  rwa [inner_sub_right, sub_eq_zero] at h5

end ErdosRogersStarNumber
