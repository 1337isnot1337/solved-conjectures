import Conjectures.FerayWordShortMoments
import Conjectures.FerayWordSignedMoments

/-! Four explicit quadratic character polynomials (two shapes, with or
without sign). The estimates only require equality with a displayed
polynomial. The reciprocal dimension input concerns the complement. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def quadraticValue (b : Bool × Bool) (π : S n) : ℝ :=
  let F := (cycleProfile π 1 : ℝ)
  let P := (cycleProfile (π ^ 2) 1 : ℝ)
  (if b.2 then signReal π else 1) *
    (if b.1 then (F ^ 2 - 2 * F + 2 - P) / 2 else (F ^ 2 - 4 * F + P) / 2)

def quadraticMatch (i : IrredChar (S n)) : Prop :=
  ∃ b, ∀ π : S n, i.val π = (quadraticValue b π : ℂ)

/-- Distinct characters cannot outnumber the formulas they match. -/
theorem character_formula_count {α : Type} [Fintype α] (g : α → S n → ℂ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => ∃ b, ∀ π, i.val π = g b π)).card ≤
      Fintype.card α := by
  let s := Finset.univ.filter (fun i : IrredChar (S n) => ∃ b, ∀ π, i.val π = g b π)
  have hsub : s.image Subtype.val ⊆ Finset.univ.image g := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, (funext hb).symm⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at h

theorem quadraticMatch_count (n : ℕ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => quadraticMatch i)).card ≤ 4 := by
  simpa [quadraticMatch] using character_formula_count (fun b (π : S n) => (quadraticValue b π : ℂ))

theorem abs_signReal (g : S n) : |signReal g| = 1 := by
  have h : signReal g ^ 2 = 1 := by
    have e := congrArg (fun z : ℤˣ => (z : ℤ)) (Int.units_sq g.sign)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at e
    unfold signReal
    exact_mod_cast e
  rcases sq_eq_one_iff.mp h with e | e <;> simp [e]

theorem quadraticValue_degree (hn : 6 ≤ n) (b : Bool × Bool) :
    (n : ℝ)^2 / 4 ≤ quadraticValue b (1 : S n) := by
  have he : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rcases b with ⟨u, v⟩
  cases u <;> cases v <;> simp [quadraticValue, signReal, cycleProfile, cycleLength_one_iff] <;>
    nlinarith

theorem quadraticMatch_dim (hn : 6 ≤ n) {i : IrredChar (S n)} (hi : quadraticMatch i) :
    (n : ℝ)^2 / 4 ≤ (Module.finrank ℂ i.rep : ℝ) := by
  obtain ⟨b, hb⟩ := hi
  have e := hb 1
  rw [← i.character, FDRep.char_one] at e
  exact (quadraticValue_degree hn b).trans_eq (by exact_mod_cast e.symm)

private theorem quadraticValue_bound (b : Bool × Bool) (π : S n) (a : ℝ)
    (hx : (cycleProfile π 1 : ℝ) ≤ a) (hy : (cycleProfile (π^2) 1 : ℝ) ≤ a) :
    |quadraticValue b π| ≤ (4+a)^2 := by
  have h₁ := Nat.cast_nonneg (α := ℝ) (cycleProfile π 1)
  have h₂ := Nat.cast_nonneg (α := ℝ) (cycleProfile (π ^ 2) 1)
  have hs := pow_le_pow_left₀ h₁ hx 2
  unfold quadraticValue
  dsimp only
  rw [abs_mul, show |if b.2 then signReal π else (1 : ℝ)| = 1 by split <;> simp [abs_signReal],
    one_mul, abs_le]
  split <;> constructor <;> nlinarith

/-- Both factors are bounded by a quadratic in the same short-cycle count. -/
theorem quadraticMatch_product_bound {i : IrredChar (S n)} (hi : quadraticMatch i)
    (π : S n) : ‖i.val (π^2)‖ * ‖i.val π‖ ≤ (4 + shortLetters (cycleProfile π)) ^ 4 := by
  obtain ⟨b, hb⟩ := hi
  have h₁ := fixed_power_le_short (d := 1) (by decide) (by decide) π
  rw [pow_one] at h₁
  have h₂ := fixed_power_le_short (d := 2) (by decide) (by decide) π
  have h₄ := fixed_power_le_short (d := 4) (by decide) (by decide) π
  rw [show 4 = 2*2 from rfl, pow_mul] at h₄
  simp only [hb, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (quadraticValue_bound b _ _ h₂ h₄) (quadraticValue_bound b _ _ h₁ h₂)
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem quadraticMatch_mean {i : IrredChar (S n)} (hi : quadraticMatch i) :
    (∑ π : S n, ‖i.val (π^2)‖ * ‖i.val π‖) / (Fintype.card (S n) : ℝ) ≤ (20 : ℝ)^4 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun π _ => quadraticMatch_product_bound hi π)) (by positivity)).trans ?_
  have h := shortLetters_moment 4 n 4 (by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans_eq (by norm_num)

end
end FerayConjugatePowerWord.Mixture
