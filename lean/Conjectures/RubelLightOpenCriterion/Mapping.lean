import Conjectures.RubelLightOpenCriterion.Flat
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The light open mapping
-/

open Set Topology
open scoped ContDiff

namespace RubelLightOpenCriterion

/-- A mapping is light if all its fibres are totally disconnected. -/
def IsLight {X Y : Type*} [TopologicalSpace X] (f : X → Y) : Prop :=
  ∀ y, IsTotallyDisconnected (f ⁻¹' {y})

variable {n : ℕ} (hn : 3 ≤ n)

/-- The mapping `U x = (x₁ ^ 2 - x₂ ^ 2 + φ x₃, 2 * x₁ * x₂, x₃, …, x_n)`. The coordinates are
numbered from `0` in Lean. -/
noncomputable def rubelMap (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if (i : ℕ) = 0 then
      x ⟨0, by omega⟩ ^ 2 - x ⟨1, by omega⟩ ^ 2 + phi (x ⟨2, by omega⟩)
    else if (i : ℕ) = 1 then 2 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩
    else x i

/-- The first component `u x = x₁ ^ 2 - x₂ ^ 2 + φ x₃` of the mapping. -/
noncomputable def rubelFun (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨0, by omega⟩ ^ 2 - x ⟨1, by omega⟩ ^ 2 + phi (x ⟨2, by omega⟩)

lemma rubelMap_zero (x : EuclideanSpace ℝ (Fin n)) :
    rubelMap hn x ⟨0, by omega⟩ = rubelFun hn x := rfl

lemma continuous_coord (i : Fin n) : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous

lemma contDiff_coord (i : Fin n) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff

lemma contDiff_rubelFun : ContDiff ℝ ∞ (rubelFun hn) :=
  (((contDiff_coord _).pow 2).sub ((contDiff_coord _).pow 2)).add
    (contDiff_phi.comp (contDiff_coord _))

theorem contDiff_rubelMap : ContDiff ℝ ∞ (rubelMap hn) := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  by_cases h0 : (i : ℕ) = 0
  · simp only [rubelMap, h0, ite_true]
    exact contDiff_rubelFun hn
  by_cases h1 : (i : ℕ) = 1
  · simpa only [rubelMap, h1, one_ne_zero, ite_false, ite_true] using
      (contDiff_const.mul (contDiff_coord _)).mul (contDiff_coord _)
  · simpa only [rubelMap, h0, h1, ite_false] using contDiff_coord i

/-- The indices of the coordinates `x₃, …, x_n`. -/
abbrev Rest (n : ℕ) : Type := {i : Fin n // 2 ≤ (i : ℕ)}

/-- The first two coordinates as a complex number, and the remaining coordinates. -/
noncomputable def splitHomeo : EuclideanSpace ℝ (Fin n) ≃ₜ ℂ × (Rest n → ℝ) where
  toFun x := (⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩, fun i ↦ x i)
  invFun p := WithLp.toLp 2 fun i ↦
    if (i : ℕ) = 0 then p.1.re else if h1 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 then p.1.im
    else p.2 ⟨i, by omega⟩
  left_inv x := by
    ext i
    by_cases h0 : (i : ℕ) = 0
    · obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := h0
      simp
    by_cases h1 : (i : ℕ) = 1
    · obtain ⟨i, hi⟩ := i
      obtain rfl : i = 1 := h1
      simp
    · simp [h0, h1]
  right_inv p := by
    refine Prod.ext (Complex.ext ?_ ?_) (funext fun i ↦ ?_)
    · simp
    · simp
    · have h0 : (i.1 : ℕ) ≠ 0 := by have := i.2; omega
      have h1 : (i.1 : ℕ) ≠ 1 := by have := i.2; omega
      simp [h0, h1]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (continuous_pi fun i ↦ continuous_coord _)
    have : (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩⟩ : ℂ)) =
        fun x ↦ Complex.equivRealProdCLM.symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩) := by
      funext x; exact Complex.ext (by simp) (by simp)
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_coord _).prodMk (continuous_coord _))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ite_true]
      exact Complex.continuous_re.comp continuous_fst
    by_cases h1 : (i : ℕ) = 1
    · simp only [h1, one_ne_zero, ite_false, or_true, dite_true]
      exact Complex.continuous_im.comp continuous_fst
    · simp only [h0, h1, ite_false, or_false, dite_false]
      exact (continuous_apply _).comp continuous_snd

/-- The homeomorphism that adds `φ x₃` to the first coordinate. -/
noncomputable def shearHomeo : ℂ × (Rest n → ℝ) ≃ₜ ℂ × (Rest n → ℝ) where
  toFun p := (p.1 + (phi (p.2 ⟨⟨2, by omega⟩, le_rfl⟩) : ℂ), p.2)
  invFun p := (p.1 - (phi (p.2 ⟨⟨2, by omega⟩, le_rfl⟩) : ℂ), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    refine Continuous.prodMk (continuous_fst.add (Complex.continuous_ofReal.comp
      (contDiff_phi.continuous.comp ((continuous_apply _).comp continuous_snd)))) continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (continuous_fst.sub (Complex.continuous_ofReal.comp
      (contDiff_phi.continuous.comp ((continuous_apply _).comp continuous_snd)))) continuous_snd

lemma split_rubelMap (x : EuclideanSpace ℝ (Fin n)) :
    splitHomeo hn (rubelMap hn x) =
      shearHomeo hn (Prod.map (fun w : ℂ ↦ w ^ 2) id (splitHomeo hn x)) := by
  refine Prod.ext (Complex.ext ?_ ?_) (funext fun i ↦ ?_)
  · simp [splitHomeo, shearHomeo, rubelMap, pow_two]
  · simp [splitHomeo, shearHomeo, rubelMap, pow_two]; ring
  · have h0 : (i.1 : ℕ) ≠ 0 := by have := i.2; omega
    have h1 : (i.1 : ℕ) ≠ 1 := by have := i.2; omega
    simp [splitHomeo, shearHomeo, rubelMap, h0, h1]

lemma rubelMap_eq : rubelMap hn = (splitHomeo hn).symm ∘ shearHomeo hn ∘
    Prod.map (fun w : ℂ ↦ w ^ 2) id ∘ splitHomeo hn := by
  ext1 x
  exact ((splitHomeo hn).symm_apply_eq.2 (split_rubelMap hn x).symm).symm

theorem isOpenMap_rubelMap : IsOpenMap (rubelMap hn) := by
  rw [rubelMap_eq]
  exact (splitHomeo hn).symm.isOpenMap.comp ((shearHomeo hn).isOpenMap.comp
    (((Complex.isOpenQuotientMap_pow 2).isOpenMap.prodMap IsOpenMap.id).comp
      (splitHomeo hn).isOpenMap))

theorem surjective_rubelMap : Function.Surjective (rubelMap hn) := by
  rw [rubelMap_eq]
  exact (splitHomeo hn).symm.surjective.comp ((shearHomeo hn).surjective.comp
    (((Complex.isOpenQuotientMap_pow 2).surjective.prodMap Function.surjective_id).comp
      (splitHomeo hn).surjective))

theorem encard_fibre_rubelMap (y : EuclideanSpace ℝ (Fin n)) :
    (rubelMap hn ⁻¹' {y}).encard ≤ 2 := by
  obtain ⟨x, rfl⟩ := surjective_rubelMap hn y
  let p := splitHomeo hn x
  have h1 : rubelMap hn ⁻¹' {rubelMap hn x} ⊆
      {(splitHomeo hn).symm p, (splitHomeo hn).symm (-p.1, p.2)} := by
    intro z hz
    have h2 : splitHomeo hn (rubelMap hn z) = splitHomeo hn (rubelMap hn x) :=
      congrArg _ (mem_singleton_iff.1 hz)
    rw [split_rubelMap, split_rubelMap] at h2
    have h3 := (shearHomeo hn).injective h2
    have h4 : (splitHomeo hn z).1 ^ 2 = p.1 ^ 2 :=
      congrArg (fun q : ℂ × (Rest n → ℝ) ↦ q.1) h3
    have h5 : (splitHomeo hn z).2 = p.2 := by simpa using congrArg Prod.snd h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact Or.inl ((splitHomeo hn).eq_symm_apply.2 (Prod.ext h h5))
    · exact Or.inr ((splitHomeo hn).eq_symm_apply.2 (Prod.ext h h5))
  exact (encard_le_encard h1).trans (encard_insert_le _ _ |>.trans (by
    rw [encard_singleton]; exact le_of_eq one_add_one_eq_two))

theorem isLight_rubelMap : IsLight (rubelMap hn) := fun y ↦ by
  have h : (rubelMap hn ⁻¹' {y}).Finite :=
    finite_of_encard_le_coe (k := 2) (encard_fibre_rubelMap hn y)
  exact h.countable.isTotallyDisconnected

end RubelLightOpenCriterion
