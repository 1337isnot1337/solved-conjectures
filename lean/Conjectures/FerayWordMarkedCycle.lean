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

/-- Adding a new letter never changes whether two old letters share a cycle. -/
theorem inserted_succ_sameCycle (π : S n) (p : Fin (n+1)) (a b : Fin n) :
    (decomposeFin.symm (p, π)).SameCycle a.succ b.succ ↔ π.SameCycle a b := by
  let q := decomposeFin.symm (p, π)
  have h0 : q 0 = p := decomposeFin_symm_apply_zero _ _
  constructor
  · refine Fin.cases ?_ (fun j => ?_) p
    · let r := decomposeFin.symm (0, π)
      intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have he (m : ℕ) : (r ^ m) a.succ = ((π ^ m) a).succ := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
          simp [r]
      have hh : (π ^ k) a = b := Fin.succ_injective _ ((he k).symm.trans hk)
      rw [← hh]
      exact sameCycle_pow_right.mpr .rfl
    · let r := decomposeFin.symm (j.succ, π)
      let u : Fin (n+1) → Fin n := Fin.cases j id
      have hs (c : Fin (n+1)) : π.SameCycle (u c) (u (r c)) := by
        refine Fin.cases ?_ (fun x => ?_) c
        · have hz : r 0 = j.succ := decomposeFin_symm_apply_zero _ _
          rw [hz]
          exact SameCycle.rfl
        · have he : u (r x.succ) = π x := by
            by_cases hx : π x = j <;> simp [r, swap_apply_def, hx, u]
          rw [he]
          exact sameCycle_apply_right.mpr .rfl
      exact fun h => sameCycle_map r π u hs h
  · have h (x : Fin n) : q.SameCycle x.succ (π x).succ := by
      have he : q x.succ = swap 0 p (π x).succ := decomposeFin_symm_apply_succ _ _ _
      rw [← sameCycle_apply_left, he]
      by_cases hx : (π x).succ = p
      · rw [hx, swap_apply_right, ← h0]
        exact sameCycle_apply_right.mpr .rfl
      · simp [swap_apply_def, hx, SameCycle.refl]
    exact fun h' => sameCycle_map π q Fin.succ h h'

/-- Inserting zero before letter `j` adds it to exactly the cycle of `j`.
Collapsing zero to its successor proves the reverse inclusion. -/
theorem inserted_sameCycle (π : S n) (j i : Fin n) :
    (decomposeFin.symm (j.succ, π)).SameCycle 0 i.succ ↔ π.SameCycle j i := by
  let q := decomposeFin.symm (j.succ, π)
  have h0 : q 0 = j.succ := decomposeFin_symm_apply_zero _ _
  have h : q.SameCycle (q 0) i.succ ↔ q.SameCycle 0 i.succ := sameCycle_apply_left
  rw [h0] at h
  exact h.symm.trans (inserted_succ_sameCycle π j.succ j i)

theorem inserted_length (π : S n) (j : Fin n) :
    cycleLength (decomposeFin.symm (j.succ, π)) 0 = cycleLength π j + 1 := by
  simp only [cycleLength, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [inserted_sameCycle, SameCycle.refl, add_comm]

theorem fixed_length (π : S n) :
    cycleLength (decomposeFin.symm (0, π)) 0 = 1 := by
  let q := decomposeFin.symm (0, π)
  have hh : q 0 = 0 := decomposeFin_symm_apply_zero _ _
  have he : Finset.univ.filter (fun j => q.SameCycle 0 j) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left hh).symm, fun h => h ▸ SameCycle.rfl⟩
  exact (congrArg Finset.card he).trans (Finset.card_singleton _)

theorem cycleLength_conjugate (π g : S n) (i : Fin n) :
    cycleLength (g * π * g⁻¹) (g i) = cycleLength π i := by
  simp only [cycleLength, Finset.card_filter]
  symm
  apply Fintype.sum_equiv g
  intro j
  simp [sameCycle_conj]

private theorem sum_cycleLength_mark (f : ℕ → ℝ) (i : Fin (n + 1)) :
    (∑ π : S (n+1), f (cycleLength π i)) =
      ∑ π : S (n+1), f (cycleLength π 0) := by
  let g := swap i 0
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  have h : g i = 0 := swap_apply_left _ _
  change _ = f (cycleLength (g * π * g⁻¹) 0)
  rw [← h, cycleLength_conjugate]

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
