import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Counting permutations sending a set into a set

`(b - |J| + 1)^|X| · #{π | π(X) ⊆ J} ≤ |J|^|X| · b!`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

theorem perm_count (b : ℕ) (J : Finset (Fin b)) (X : Finset (Fin b)) :
    (b - J.card + 1) ^ X.card *
        (Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ X, π x ∈ J)).card ≤
      J.card ^ X.card * b.factorial := by
  induction X using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Finset.filter_true]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  | @insert x X hx ih =>
    set S := Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x' ∈ X, π x' ∈ J) with hS
    -- fibre over y
    let A : Fin b → Finset (Equiv.Perm (Fin b)) := fun y =>
      Finset.univ.filter (fun π => π x = y ∧ ∀ x' ∈ X, π x' ∈ J)
    have hsplit : (Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x' ∈ insert x X, π x' ∈ J)).card
        = ∑ y ∈ J, (A y).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_biUnion, A]
        constructor
        · intro h; exact ⟨π x, h x (Or.inl rfl), rfl, fun x' hx' => h x' (Or.inr hx')⟩
        · rintro ⟨y, hy, rfl, h⟩ x' (rfl | hx')
          · exact hy
          · exact h x' hx'
      · intro y _ y' _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and, A]
        intro π h1 h2
        exact hne (h1.1.symm.trans h2.1)
    -- each fibre is small
    have hfib : ∀ y ∈ J, (b - J.card + 1) * (A y).card ≤ S.card := by
      intro y hy
      set T := (Finset.univ \ J) ∪ {y} with hT
      have hTcard : T.card = b - J.card + 1 := by
        rw [hT, Finset.card_union_of_disjoint]
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_singleton]
        · rw [Finset.disjoint_singleton_right]
          simp [hy]
      let F : Fin b → Finset (Equiv.Perm (Fin b)) := fun y' =>
        Finset.univ.filter (fun π => π x = y' ∧ ∀ x' ∈ X, π x' ∈ J \ {y})
      have hAF : A y = F y := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, F, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun x' hx' => ⟨h2 x' hx', ?_⟩⟩
          intro h
          have : x' = x := π.injective (h.trans h1.symm)
          exact hx (this ▸ hx')
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun x' hx' => (h2 x' hx').1⟩
      have hcardF : ∀ y' ∈ T, (F y').card = (F y).card := by
        intro y' hy'
        apply Finset.card_bij (fun π _ => Equiv.swap y y' * π)
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_sdiff,
            Finset.mem_singleton, Equiv.Perm.mul_apply] at hπ ⊢
          refine ⟨by rw [hπ.1, Equiv.swap_apply_right], fun x' hx' => ?_⟩
          have h2 := hπ.2 x' hx'
          have hne1 : π x' ≠ y' := by
            intro h
            rcases Finset.mem_union.mp hy' with h' | h'
            · exact (Finset.mem_sdiff.mp h').2 (h ▸ h2.1)
            · rw [Finset.mem_singleton] at h'
              exact h2.2 (h.trans h')
          rw [Equiv.swap_apply_of_ne_of_ne h2.2 hne1]
          exact h2
        · intro a _ b' _ h
          exact mul_left_cancel h
        · intro π hπ
          refine ⟨Equiv.swap y y' * π, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_sdiff,
              Finset.mem_singleton, Equiv.Perm.mul_apply] at hπ ⊢
            refine ⟨by rw [hπ.1, Equiv.swap_apply_left], fun x' hx' => ?_⟩
            have h2 := hπ.2 x' hx'
            have hne1 : π x' ≠ y' := by
              intro h
              rcases Finset.mem_union.mp hy' with h' | h'
              · exact (Finset.mem_sdiff.mp h').2 (h ▸ h2.1)
              · rw [Finset.mem_singleton] at h'
                exact h2.2 (h.trans h')
            rw [Equiv.swap_apply_of_ne_of_ne h2.2 hne1]
            exact h2
          · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hdisjF : ((T : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint F := by
        intro a _ c _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and, F]
        intro π h1 h2
        exact hne (h1.1.symm.trans h2.1)
      have hsubF : T.biUnion F ⊆ S := by
        intro π hπ
        obtain ⟨y', _, hπ⟩ := Finset.mem_biUnion.mp hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_sdiff] at hπ
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun x' hx' => (hπ.2 x' hx').1
      have := Finset.card_le_card hsubF
      rw [Finset.card_biUnion hdisjF, Finset.sum_congr rfl hcardF, Finset.sum_const,
        smul_eq_mul, hTcard, ← hAF] at this
      exact this
    rw [hsplit, Finset.card_insert_of_notMem hx]
    have h1 : (b - J.card + 1) * ∑ y ∈ J, (A y).card ≤ J.card * S.card := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _y ∈ J, S.card := Finset.sum_le_sum hfib
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    calc (b - J.card + 1) ^ (X.card + 1) * ∑ y ∈ J, (A y).card
        = (b - J.card + 1) ^ X.card * ((b - J.card + 1) * ∑ y ∈ J, (A y).card) := by ring
      _ ≤ (b - J.card + 1) ^ X.card * (J.card * S.card) := Nat.mul_le_mul_left _ h1
      _ = J.card * ((b - J.card + 1) ^ X.card * S.card) := by ring
      _ ≤ J.card * (J.card ^ X.card * b.factorial) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

end LinearChordFraction
