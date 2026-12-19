import Conjectures.FerayWordCharacterReality

/-! Bound a full character column by the number of choices of one
image per cycle. Féray's typical factors have logarithmically many cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


private def conjugationCount (g h : S n) : ℂ :=
  ∑ t : S n, if t * g * t⁻¹ = h then (1 : ℂ) else 0

private theorem conjugationCount_conj (g u h : S n) :
    conjugationCount g (u * h * u⁻¹) = conjugationCount g h := by
  unfold conjugationCount
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro t
  change _ = if u * t * g * (u * t)⁻¹ = u * h * u⁻¹ then _ else _
  rw [mul_inv_rev, ← mul_assoc _ _ u⁻¹, mul_assoc u t g, mul_assoc u (t*g)]
  simp

private theorem conjugationCount_trace (g : S n) (i : IrredChar (S n)) :
    (∑ h, conjugationCount g h * i.val h) = (Nat.card (S n) : ℂ) * i.val g := by
  simp only [conjugationCount, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Nat.card_eq_fintype_card]
  simp [← i.character, FDRep.char_conj]

theorem column_energy (g : S n) :
    (∑ i : IrredChar (S n), ‖i.val g‖ ^ 2) =
      (Nat.card {t : S n // Commute t g} : ℝ) := by
  have h := central_character_inversion (conjugationCount g) (conjugationCount_conj g) g
  simp_rw [conjugationCount_trace, mul_assoc, ← Finset.mul_sum] at h
  have he := mul_left_cancel₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card (S n) : ℂ) ≠ 0) h
  have hi (i : IrredChar (S n)) : i.val g * i.val g⁻¹ = ((‖i.val g‖ ^ 2 : ℝ) : ℂ) := by
    have hi' : i.val g⁻¹ = i.val g := by
      rw [← i.character]
      exact same_inverse i.rep.character (fun t x => i.rep.char_conj x t) g
    rw [hi', ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, irredChar_real]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hi] at he
  rw [← he, conjugationCount]
  simp only [mul_inv_eq_iff_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact congrArg (fun s : Finset (S n) => (s.card : ℂ))
    (Finset.filter_congr (fun _ _ => Iff.rfl))

private def cycleImages (g : S n) (t : {t : S n // Commute t g}) :
    Quotient (SameCycle.setoid g) → Fin n := fun q => t.val q.out

private theorem cycleImages_injective (g : S n) : Function.Injective (cycleImages g) := by
  intro a b h
  apply Subtype.ext
  ext x
  let q : Quotient (SameCycle.setoid g) := Quotient.mk _ x
  have he : g.SameCycle q.out x := Quotient.exact q.out_eq
  obtain ⟨m, hm⟩ := he
  have e (t : {t : S n // Commute t g}) :
      t.val x = (g^m) (cycleImages g t q) := by
    rw [← hm]
    exact congrArg (fun z : S n => z q.out) (t.property.zpow_right m).eq
  rw [e a, e b, h]

theorem column_energy_le (g : S n) :
    (∑ i : IrredChar (S n), ‖i.val g‖ ^ 2) ≤ (n : ℝ) ^ cycleCount g := by
  rw [column_energy]
  have h := Nat.card_le_card_of_injective _ (cycleImages_injective g)
  rw [Nat.card_fun, Nat.card_fin] at h
  exact_mod_cast h


end
end FerayConjugatePowerWord.Mixture
