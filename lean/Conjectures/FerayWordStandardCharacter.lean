import Conjectures.FerayWordProfileMoments
import Conjectures.FerayWordParityEnergy

/-! Identify the leading character in Féray's word without assuming a
classification of symmetric-group representations. Averages over a point
stabilizer give integer coefficients. Norm one forces a single character. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private def fixZero (n : ℕ) : S n →* S (n+1) where
  toFun π := decomposeFin.symm (0, π)
  map_one' := by simp; rfl
  map_mul' π σ := by
    ext i
    cases i using Fin.cases <;> simp [Perm.mul_apply]

theorem integral_trace {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    ∃ k : ℤ, (∑ g, V.character g) = (Fintype.card G : ℂ) * k := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  refine ⟨(Module.finrank ℂ (Representation.invariants V.ρ) : ℤ), ?_⟩
  rw [← Nat.card_eq_fintype_card, Int.cast_natCast]
  exact (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card G : ℂ) ≠ 0)).mp V.average_char_eq_finrank_invariants

private theorem sum_at_point (V : FDRep ℂ (S (n+1))) (i : Fin (n+1)) :
    (∑ π : S (n+1), if π i = i then V.character π else 0) =
      ∑ π : S n, V.character (fixZero n π) := by
  have h : (∑ π : S (n+1), if π i = i then V.character π else 0) =
      ∑ π : S (n+1), if π 0 = 0 then V.character π else 0 := by
    let g := swap i 0
    apply Fintype.sum_equiv (MulAut.conj g).toEquiv
    intro π
    change _ = if (g * π * g⁻¹) 0 = 0 then V.character (g * π * g⁻¹) else 0
    have he : g i = 0 := swap_apply_left _ _
    rw [V.char_conj, ← he]
    simp [Perm.mul_apply]
  rw [h, ← decomposeFin.symm.sum_comp
    (fun π : S (n+1) => if π 0 = 0 then V.character π else 0), Fintype.sum_prod_type_right]
  simp [fixZero]

/-- Pairing the centered fixed-point count with a character gives the
difference of the dimensions fixed by a point stabilizer and by the group. -/
theorem fixedExcess_integral (hn : 1 ≤ n) (V : FDRep ℂ (S n)) :
    ∃ k : ℤ, (∑ π : S n, (fixedExcess π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k := by
  cases n with
  | zero => omega
  | succ n =>
    let W := FDRep.of (MonoidHom.comp V.ρ (fixZero n))
    obtain ⟨a, ha⟩ := integral_trace W
    obtain ⟨b, hb⟩ := integral_trace V
    change (∑ π : S n, V.character (fixZero n π)) = _ at ha
    refine ⟨a-b, ?_⟩
    have he (π : S (n+1)) : (fixedExcess π : ℂ) * V.character π =
        (∑ i, if π i = i then V.character π else 0) - V.character π := by
      unfold fixedExcess cycleProfile
      push_cast
      simp only [cycleLength_one_iff, sub_mul, Finset.sum_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : π i = i <;> simp [hi]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, hb, Finset.sum_comm]
    simp only [sum_at_point, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_perm, Nat.factorial_succ, Nat.cast_mul, nsmul_eq_mul, Int.cast_sub]
    ring

private theorem unique_unit_coefficient {ι : Type} [Fintype ι] (a : ι → ℤ)
    (h : ∑ i, a i ^ 2 = 1) :
    ∃ i, (a i = 1 ∨ a i = -1) ∧ ∀ j, j ≠ i → a j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    simp [he] at h
  have hu : a i ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hp : 0 < a i ^ 2 := sq_pos_of_ne_zero hi
  have he : a i ^ 2 = 1 := by omega
  refine ⟨i, sq_eq_one_iff.mp he, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he, add_eq_left] at h
  intro j hj
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).mp h j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  exact eq_zero_of_pow_eq_zero hz

/-- A real class function with integral character pairings, unit norm
and positive value at the identity is an irreducible character. -/
theorem repr_of_unit_moments (F : S n → ℝ)
    (hc : ∀ t π, F (t * π * t⁻¹) = F π) (hinv : ∀ π, F π⁻¹ = F π)
    (hnorm : (∑ π, F π ^ 2) = (n.factorial : ℝ)) (hdegree : 0 < F 1)
    (hint : ∀ V : FDRep ℂ (S n), ∃ k : ℤ, (∑ π, (F π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k) :
    ∃ i : IrredChar (S n), ∀ π, (F π : ℂ) = i.val π := by
  classical
  let M := (Fintype.card (S n) : ℂ)
  have hm : M ≠ 0 := by unfold M; exact_mod_cast Fintype.card_ne_zero
  let f := fun (π : S n) => (F π : ℂ)
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp [f, hc]
  have hcoeff (i : IrredChar (S n)) :
      ∃ k : ℤ, (∑ π, f π * i.val π) = M * k := by
    rw [← i.character]
    exact hint i.rep
  choose a ha using hcoeff
  have expand (g : S n) : f g = ∑ i, (a i : ℂ) * i.val g⁻¹ := by
    apply mul_left_cancel₀ hm
    have e := central_character_inversion f hf g
    rw [Nat.card_eq_fintype_card] at e
    simp_rw [ha, mul_assoc, ← Finset.mul_sum] at e
    exact e
  have hp : (∑ g : S n, f g * f g) = M := by
    have h := congrArg Complex.ofReal hnorm
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sq] at h
    simpa only [M, f, Fintype.card_perm, Fintype.card_fin] using h
  have hx : M = M * ((∑ i, a i ^ 2 : ℤ) : ℂ) := by
    calc
      _ = ∑ g : S n, f g * f g := hp.symm
      _ = ∑ g : S n, ∑ i, (a i : ℂ) * (f g * i.val g) := by
        apply Finset.sum_congr rfl
        intro g _
        have h := expand g⁻¹
        rw [inv_inv, show f g⁻¹ = f g from by simp [f, hinv]] at h
        conv_lhs => rhs; rw [h]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, ha]
        ring
  have hsq : (∑ i, a i ^ 2 : ℤ) = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_one]
    exact mul_left_cancel₀ hm (hx.symm.trans (mul_one _).symm)
  obtain ⟨i, hi, hi'⟩ := unique_unit_coefficient a hsq
  have hpoint (g : S n) : f g = (a i : ℂ) * i.val g := by
    have h := expand g⁻¹
    rw [inv_inv, show f g⁻¹ = f g from by simp [f, hinv],
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
        intro j _ hj
        simp [hi' j hj])] at h
    exact h
  have hpos : a i = 1 := by
    rcases hi with h | h
    · exact h
    · have hz := hpoint 1
      rw [h, ← i.character, FDRep.char_one] at hz
      simp only [f, Int.cast_neg, Int.cast_one, neg_one_mul] at hz
      have e : F 1 = -(Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast hz
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ i.rep)]
  exact ⟨i, fun g => by simpa only [hpos, Int.cast_one, one_mul] using hpoint g⟩

theorem repr_fixedExcess (hn : 2 ≤ n) :
    ∃ i : IrredChar (S n), ∀ π : S n, (fixedExcess π : ℂ) = i.val π := by
  refine repr_of_unit_moments fixedExcess (fun _ _ => fixedExcess_conj _ _)
    (fun _ => fixedExcess_inv _) (sum_fixedExcess_sq hn) ?_ (fixedExcess_integral (by omega))
  rw [fixedExcess_one]
  have he : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- On the original ordered-input law, the standard-character coefficient
is exactly the reciprocal of its dimension. -/
theorem wordMass_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, wordMass n π * fixedExcess π) = 1 / ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := repr_fixedExcess (n := n) (by omega)
  have hc (g : S n) : Representation.character i.rep.ρ g = (fixedExcess g : ℂ) :=
    (congrFun i.character g).trans (hi g).symm
  have hd := hc 1
  rw [Representation.char_one, fixedExcess_one, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one] at hd
  have h := wordMass_character i.rep.ρ
  simp_rw [hc, hd] at h
  have hf := congrArg Complex.ofReal (sum_fixedExcess_power hn)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hf
  rw [← Finset.sum_div, hf, Fintype.card_perm, Fintype.card_fin] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, h]
  have ht : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_right_comm, div_self ht]

end
end FerayConjugatePowerWord.Mixture
