import Conjectures.FerayWordTruncatedLaw
import Conjectures.FerayWordQuadraticModes

/-! The truncated discrepancy is controlled by its character moments.
Only the first pair of characters needs a correction for truncation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def characterMoment (f : S n → ℝ) (i : IrredChar (S n)) : ℂ :=
  ∑ z, (f z : ℂ) * i.val z

theorem typicalResidual_norm_le (n : ℕ) :
    (∑ z : S n, |typicalResidual z|) ≤
      ∑ i : IrredChar (S n), ‖characterMoment typicalResidual i‖ := by
  let f : S n → ℝ := typicalResidual
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S n))
    (fun _ => (1 : ℝ)) (fun z => |f z|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have he := central_energy_le f typicalResidual_conj (same_inverse f typicalResidual_conj)
  exact le_of_sq_le_sq (h.trans (he.trans
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem characterMoment_partialAverage (s : Finset (S n)) (i : IrredChar (S n)) :
    characterMoment (partialAverage s) i =
      (∑ c ∈ s, characterMoment (centeredProduct c) i) / (Fintype.card (S n) : ℂ) := by
  simp only [characterMoment, partialAverage, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem centeredProduct_moment_zero (c : S n) (i : IrredChar (S n))
    (hi : ¬ 1 < Module.finrank ℂ i.rep) : characterMoment (centeredProduct c) i = 0 := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm (not_lt.mp hi) Module.finrank_pos
  simp only [characterMoment, centeredProduct, Complex.ofReal_sub, ← i.character]
  exact linearCharacter_centered i.rep hd c

theorem centeredProduct_moment_norm (c : S n) (i : IrredChar (S n))
    (hi : 1 < Module.finrank ℂ i.rep) :
    ‖characterMoment (centeredProduct c) i‖ =
      ‖i.val (c^2)‖ * ‖i.val c‖ / Module.finrank ℂ i.rep := by
  have h := centeredClassProduct_character i.rep.ρ c hi
  have hc : Representation.character i.rep.ρ = i.val := i.character
  simp only [hc] at h
  simp only [characterMoment, centeredProduct, Complex.ofReal_sub, h, norm_div,
    norm_mul, Complex.norm_natCast]

def firstMatch (i : IrredChar (S n)) : Prop :=
  ∃ b : Bool, ∀ π : S n, i.val π = (((if b then signReal π else 1) * fixedExcess π : ℝ) : ℂ)

theorem firstMatch_count (n : ℕ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => firstMatch i)).card ≤ 2 := by
  simpa [firstMatch] using character_formula_count (fun (b : Bool) (π : S n) =>
    (((if b then signReal π else 1) * fixedExcess π : ℝ) : ℂ))

theorem moment_standardAtom_zero (hn : 2 ≤ n) (i : IrredChar (S n)) (hi : ¬ firstMatch i) :
    characterMoment standardAtom i = 0 := by
  obtain ⟨j, hj⟩ := repr_fixedExcess hn
  have hij : i ≠ j := by
    rintro rfl
    exact hi ⟨false, by simpa using (fun π => (hj π).symm)⟩
  have hz := char_pairing i j
  rw [ite_eq_right hij] at hz
  have hp : (Nat.card (S n) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hs := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp)
  simp_rw [← hj, fixedExcess_inv] at hs
  simp only [characterMoment, standardAtom, Complex.ofReal_div, div_mul_eq_mul_div,
    ← Finset.sum_div, mul_comm (i.val _) _] at hs ⊢
  rw [hs, zero_div, zero_div]

theorem typicalResidual_moment (hn : 2 ≤ n) (i : IrredChar (S n)) (hi : ¬ firstMatch i) :
    characterMoment typicalResidual i =
      (∑ c ∈ typical n, characterMoment (centeredProduct c) i) / (Fintype.card (S n) : ℂ) := by
  rw [← characterMoment_partialAverage]
  have h := moment_standardAtom_zero hn i hi
  unfold characterMoment at *
  simp only [typicalResidual, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h, sub_zero]

end
end FerayConjugatePowerWord.Mixture
