import Conjectures.FerayWordSharpLeading

/-! Remove the exceptional representatives in total variation before
applying the character bound. The normalization keeps the original group
order, so no lower bound for the number of typical classes is needed. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def exceptional (n : ℕ) : Finset (S n) :=
  Finset.univ.filter fun c => 4 * Real.logb 2 n < (cycleCount c : ℝ)

def typical (n : ℕ) : Finset (S n) := Finset.univ \ exceptional n

def centeredProduct (c z : S n) : ℝ :=
  classProductAtom (ConjClasses.mk (c^2)) (ConjClasses.mk c) z - parityAtom c z

def partialAverage (s : Finset (S n)) (z : S n) : ℝ :=
  (∑ c ∈ s, centeredProduct c z) / (Fintype.card (S n) : ℝ)

def typicalResidual (z : S n) : ℝ := partialAverage (typical n) z - standardAtom z

theorem residual_split (z : S n) :
    residualAtom z = typicalResidual z + partialAverage (exceptional n) z := by
  have h : partialAverage (typical n) z + partialAverage (exceptional n) z =
      wordMass n z - 1 / (Fintype.card (S n) : ℝ) := by
    have hp := parity_representative_mixture z
    rw [Nat.card_eq_fintype_card] at hp
    unfold partialAverage typical
    rw [← add_div, Finset.sum_sdiff (Finset.subset_univ _), mass_eq_average]
    unfold centeredProduct averageAtom
    rw [Finset.sum_sub_distrib, sub_div, hp]
  rw [residualAtom, typicalResidual, ← h]
  ring

theorem typicalResidual_conj (t z : S n) :
    typicalResidual (t * z * t⁻¹) = typicalResidual z := by
  have hsg : (t * z * t⁻¹).sign = z.sign := by
    rw [map_mul, map_mul, map_inv, mul_comm t.sign, mul_inv_cancel_right]
  simp only [typicalResidual, partialAverage, centeredProduct, classProduct_conj, parityAtom,
    hsg, standardAtom, fixedExcess_conj]

theorem partialAverage_norm (s : Finset (S n)) :
    (∑ z, |partialAverage s z|) ≤ 2 * s.card / (Fintype.card (S n) : ℝ) := by
  simp only [partialAverage, abs_div, Nat.abs_cast, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  have he (c : S n) : (∑ z, |centeredProduct c z|) ≤ 2 := by
    have h := atomTV_le_one
      (p := classProductAtom (ConjClasses.mk (c^2)) (ConjClasses.mk c))
      (q := parityAtom c) ⟨classProductAtom_nonneg _ _, sum_classProductAtom _ _⟩
      ⟨parityAtom_nonneg c, sum_parityAtom c⟩
    unfold atomTV at h
    unfold centeredProduct
    linarith
  exact (Finset.sum_le_sum (fun c _ => he c)).trans_eq (by simp [mul_comm])

theorem exceptional_norm (hn : 1 ≤ n) :
    (∑ z, |partialAverage (exceptional n) z|) ≤ 4 / (n : ℝ)^3 := by
  have hs : exceptional n = Finset.univ.filter
      (fun c : S n => n^4 < 2 ^ cycleCount c) :=
    Finset.filter_congr fun c _ => logCutoff_iff hn (cycleCount c)
  have hcount : (n : ℝ)^4 * (exceptional n).card ≤ ((n : ℝ)+1) * (n.factorial : ℝ) := by
    rw [hs]
    exact_mod_cast exceptional_count_le n
  apply (partialAverage_norm _).trans
  rw [Fintype.card_perm, Fintype.card_fin]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
  nlinarith [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n.factorial)]

theorem residualNorm_split (hn : 1 ≤ n) :
    residualNorm n ≤ (∑ z : S n, |typicalResidual z|) + 4 / (n : ℝ)^3 := by
  unfold residualNorm
  simp_rw [residual_split]
  exact (Finset.sum_le_sum (fun _ _ => abs_add_le _ _)).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl (exceptional_norm hn))

end
end FerayConjugatePowerWord.Mixture
