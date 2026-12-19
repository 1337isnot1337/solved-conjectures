import Conjectures.FerayWordPairMoments

/-! Count fixed ordered and unordered pairs in the character estimates
for Féray's word. The two actions use pointwise and setwise stabilizers. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- The subgroup fixing both points, or preserving the pair as a set. -/
def pairStab (b : Bool) (x y : Fin n) : Subgroup (S n) where
  carrier := {π | (π x = x ∧ π y = y) ∨ (b = true ∧ π x = y ∧ π y = x)}
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh
    rcases hg with ⟨hx, hy⟩ | ⟨hb, hx, hy⟩ <;>
      rcases hh with ⟨hx', hy'⟩ | ⟨hb', hx', hy'⟩ <;>
      simp_all only [Set.mem_ofPred_eq, Perm.mul_apply, and_self, or_true, true_or]
  inv_mem' := by
    intro g hg
    rcases hg with ⟨hx, hy⟩ | ⟨hb, hx, hy⟩
    · exact Or.inl ⟨Perm.inv_eq_iff_eq.mpr hx.symm, Perm.inv_eq_iff_eq.mpr hy.symm⟩
    · exact Or.inr ⟨hb, Perm.inv_eq_iff_eq.mpr hy.symm, Perm.inv_eq_iff_eq.mpr hx.symm⟩

theorem mem_pairStab (b : Bool) (x y : Fin n) (π : S n) :
    π ∈ pairStab b x y ↔ (π x = x ∧ π y = y) ∨ (b = true ∧ π x = y ∧ π y = x) := Iff.rfl

private theorem pair_map {x y u v : Fin n} (h : x ≠ y) (h' : u ≠ v) :
    ∃ g : S n, g x = u ∧ g y = v := by
  let t := swap x u
  have ht : t x = u := swap_apply_left _ _
  have he : u ≠ t y := by rw [← ht]; exact t.injective.ne h
  exact ⟨swap (t y) v * t, by rw [Perm.mul_apply, ht, swap_apply_of_ne_of_ne he h'],
    swap_apply_left _ _⟩

private theorem sum_at_pair (b : Bool) (f : S n → ℂ)
    (hc : ∀ t π, f (t * π * t⁻¹) = f π)
    {x y u v : Fin n} (h : x ≠ y) (h' : u ≠ v) :
    (∑ π : S n, if π ∈ pairStab b x y then f π else 0) =
      ∑ π : S n, if π ∈ pairStab b u v then f π else 0 := by
  obtain ⟨g, hg, hg'⟩ := pair_map h h'
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  change _ = if (g * π * g⁻¹) ∈ pairStab b u v then f (g * π * g⁻¹) else 0
  rw [hc, ← hg, ← hg']
  simp [mem_pairStab, Perm.mul_apply]


private theorem fixed_ind (π : S n) (a : ℂ) :
    (cycleProfile π 1 : ℂ) * a = ∑ x, if π x = x then a else 0 := by
  unfold cycleProfile
  push_cast
  simp only [cycleLength_one_iff, Finset.sum_mul, ite_mul, one_mul, zero_mul]

private theorem fixed_pairs (π : S n) (a : ℂ) :
    ((cycleProfile π 1 : ℂ)^2 - cycleProfile π 1) * a =
      ∑ x, ∑ y, if x ≠ y ∧ π x = x ∧ π y = y then a else 0 := by
  rw [sq, sub_mul, mul_assoc, fixed_ind, fixed_ind, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : π x = x
  · rw [ite_eq_left hx, ite_eq_left hx]
    conv_lhs =>
      rhs
      rw [show a = ∑ y, if x = y then a else 0 by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : x = y
    · subst y; simp [hx]
    · simp [he, hx]
  · simp [hx]

private theorem exchanged_pairs (π : S n) (a : ℂ) :
    (cycleProfile π 2 : ℂ) * a = ∑ x, ∑ y, if x ≠ y ∧ π x = y ∧ π y = x then a else 0 := by
  unfold cycleProfile
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (π x) (Finset.mem_univ _) (by
    intro y _ hy
    simp [Ne.symm hy])]
  simp [cycleLength_two_iff, sq, Perm.mul_apply, ne_comm]

theorem pairWeight_sum (b : Bool) (π : S n) (a : ℂ) :
    (pairWeight b π : ℂ) * a =
      ∑ x, ∑ y, if x ≠ y then (if π ∈ pairStab b x y then a else 0) else 0 := by
  unfold pairWeight
  push_cast
  rw [add_mul, fixed_pairs]
  cases b
  · simp [mem_pairStab, ite_and]
  · rw [ite_eq_left rfl, Complex.ofReal_natCast, exchanged_pairs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : x = y
    · simp [he]
    by_cases hx : π x = x
    · simp [he, hx, mem_pairStab]
    · simp [he, hx, mem_pairStab]


/-- Restrict to the pair stabilizer in the indicated action. -/
def pairRestriction (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) :
    FDRep ℂ (pairStab b x y) := FDRep.of (MonoidHom.comp V.ρ (pairStab b x y).subtype)

def pairMultiplicity (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) : ℕ :=
  Module.finrank ℂ (Representation.invariants (pairRestriction V b x y).ρ)

private theorem pair_average (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) :
    (∑ π : S n, if π ∈ pairStab b x y then V.character π - (pairMultiplicity V b x y : ℂ)
      else 0) = 0 := by
  let H := pairStab b x y
  let W := pairRestriction V b x y
  let := invertibleOfNonzero (show (Nat.card H : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  have he := (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card H : ℂ) ≠ 0)).mp W.average_char_eq_finrank_invariants
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun g => g ∈ H) (by intro g; simp [H])]
  change (∑ g : H, (W.character g - (pairMultiplicity V b x y : ℂ))) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he,
    Nat.card_eq_fintype_card]
  exact sub_self _


/-- Each pair action recovers the exact dimension of its invariant
subspace, with a factor two for the two orders of an unordered pair. -/
theorem pairWeight_trace (V : FDRep ℂ (S n)) (b : Bool) {x y : Fin n} (h : x ≠ y) :
    (∑ π : S n, (pairWeight b π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * (if b then 2 else 1) * pairMultiplicity V b x y := by
  let k := (pairMultiplicity V b x y : ℂ)
  let f := fun π => V.character π - k
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp [f, V.char_conj]
  have hzero : (∑ π : S n, (pairWeight b π : ℂ) * f π) = 0 := by
    simp_rw [pairWeight_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hu : u = v
    · simp [hu]
    simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (sum_at_pair b f hf hu h).trans (pair_average V b x y)
  have hn : 2 ≤ n := by
    by_contra! hh
    exact h (Fin.ext (by omega))
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, k, sub_eq_zero] at hzero
  rw [hzero, ← Complex.ofReal_sum, sum_pairWeight hn, Fintype.card_perm, Fintype.card_fin]
  cases b <;> simp


end
end FerayConjugatePowerWord.Mixture
