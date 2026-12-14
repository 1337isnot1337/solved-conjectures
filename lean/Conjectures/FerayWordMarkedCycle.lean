import Conjectures.FerayWordMixingLimit
import Mathlib.GroupTheory.Perm.Fin

/-! The finite comparison law for the cycle containing the marked point of
Féray's word. The mark is zero in the indexing of the posted statement. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

/-- Number of letters in the cycle of a specified point, including a fixed point. -/
def cycleLength {n : ℕ} (π : S n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => π.SameCycle i j).card

private theorem sameCycle_map {α β : Type} [Finite α] (p : Perm α) (q : Perm β) (u : α → β)
    (h : ∀ a, q.SameCycle (u a) (u (p a))) {a b : α} (hab : p.SameCycle a b) :
    q.SameCycle (u a) (u b) := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => simp [SameCycle.refl]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

variable {n : ℕ}

/-- Inserting zero before letter `j` adds it to exactly the cycle of `j`.
Collapsing zero to its successor proves the reverse inclusion. -/
private theorem inserted_sameCycle (π : S n) (j i : Fin n) :
    (decomposeFin.symm (j.succ, π)).SameCycle 0 i.succ ↔ π.SameCycle j i := by
  let q := decomposeFin.symm (j.succ, π)
  have h0 : q 0 = j.succ := decomposeFin_symm_apply_zero _ _
  have h0j : q.SameCycle 0 j.succ := by
    conv_rhs => rw [← h0]
    exact sameCycle_apply_right.mpr .rfl
  constructor
  · let u : Fin (n + 1) → Fin n := Fin.cases j id
    have h (a : Fin (n + 1)) : π.SameCycle (u a) (u (q a)) := by
      refine Fin.cases ?_ (fun x => ?_) a
      · rw [h0]
        exact SameCycle.rfl
      · have hstep : u (q x.succ) = π x := by
          change u (decomposeFin.symm (j.succ, π) x.succ) = π x
          rw [decomposeFin_symm_apply_succ]
          by_cases hx : π x = j <;> simp [swap_apply_def, hx, u]
        rw [hstep]
        exact sameCycle_apply_right.mpr .rfl
    exact fun hh => sameCycle_map q π u h hh
  · have h (a : Fin n) : q.SameCycle a.succ (π a).succ := by
      have hstep : q a.succ = swap 0 j.succ (π a).succ :=
        decomposeFin_symm_apply_succ _ _ _
      rw [← sameCycle_apply_left, hstep]
      by_cases he : π a = j
      · rw [he, swap_apply_right]
        exact h0j
      · simp [swap_apply_def, he, SameCycle.refl]
    exact fun hh => h0j.trans (sameCycle_map π q Fin.succ h hh)

private theorem inserted_length (π : S n) (j : Fin n) :
    cycleLength (decomposeFin.symm (j.succ, π)) 0 = cycleLength π j + 1 := by
  simp only [cycleLength, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [inserted_sameCycle, SameCycle.refl, add_comm]

private theorem fixed_length (π : S n) :
    cycleLength (decomposeFin.symm (0, π)) 0 = 1 := by
  let q := decomposeFin.symm (0, π)
  have hh : q 0 = 0 := decomposeFin_symm_apply_zero _ _
  have he : Finset.univ.filter (fun j => q.SameCycle 0 j) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left hh).symm, fun h => h ▸ SameCycle.rfl⟩
  exact (congrArg Finset.card he).trans (Finset.card_singleton _)

private theorem sum_cycleLength_mark (f : ℕ → ℝ) (i : Fin (n + 1)) :
    (∑ π : S (n+1), f (cycleLength π i)) =
      ∑ π : S (n+1), f (cycleLength π 0) := by
  let g := swap i 0
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  have h : g i = 0 := swap_apply_left _ _
  apply congrArg f
  simp only [cycleLength, Finset.card_filter]
  apply Fintype.sum_equiv g
  intro j
  change _ = if (g * π * g⁻¹).SameCycle 0 (g j) then 1 else 0
  simp [sameCycle_conj, ← h]

/-- For a uniform permutation of `n + 1` points each possible length has
exactly `n!` preimages. The test function form also handles thresholds. -/
theorem sum_marked_cycleLength (n : ℕ) (f : ℕ → ℝ) :
    (∑ π : S (n+1), f (cycleLength π 0)) =
      (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), f (k.val + 1) := by
  induction n generalizing f with
  | zero =>
    rw [← decomposeFin.symm.sum_comp (fun π : S 1 => f (cycleLength π 0)),
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp [fixed_length]
  | succ n ih =>
    rw [← decomposeFin.symm.sum_comp (fun π : S (n+2) => f (cycleLength π 0)),
      Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ (fun k : Fin (n+2) => f (k.val + 1))]
    have hs (j : Fin (n+1)) :
        (∑ π : S (n+1), f (cycleLength (decomposeFin.symm (j.succ, π)) 0)) =
          (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), f (k.val + 1 + 1) := by
      simp only [inserted_length]
      exact (sum_cycleLength_mark (fun a => f (a + 1)) j).trans (ih (fun a => f (a + 1)))
    simp only [fixed_length, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Fin.val_zero, Nat.zero_add, Fin.val_succ]
    ring

end
end FerayConjugatePowerWord.Mixture
