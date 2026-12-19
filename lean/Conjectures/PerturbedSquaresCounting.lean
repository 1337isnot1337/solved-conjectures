import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite collision counts for the sharp perturbation theorem. -/

namespace PerturbedSquares
open Finset
noncomputable section

def same {α : Type} (S : Finset α) (k : α → ℕ) : Finset (α × α) :=
  (S ×ˢ S).filter fun p => k p.1 = k p.2

theorem same_bound {α : Type} (S : Finset α) (T : Finset ℕ) (k : α → ℕ)
    (hk : ∀ a ∈ S, k a ∈ T) (w : α → ℝ) :
    (∑ a ∈ S, w a)^2 ≤ (T.card : ℝ) * ∑ p ∈ same S k, w p.1 * w p.2 := by
  let L (i : ℕ) := ∑ a ∈ S with k a = i, w a
  have ht : ∑ i ∈ T, L i = ∑ a ∈ S, w a := sum_fiberwise_of_maps_to hk w
  have hf : ∀ p ∈ same S k, k p.1 ∈ T :=
    fun p hp => hk _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [← ht, ← sum_fiberwise_of_maps_to (g := fun p : α × α => k p.1) hf]
  refine (sq_sum_le_card_mul_sum_sq (s := T) (f := L)).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hh : ((same S k).filter fun p => k p.1 = i) =
      (S.filter fun a => k a = i) ×ˢ (S.filter fun a => k a = i) := by
    ext p
    simp only [same, mem_product, mem_filter]
    grind
  rw [hh, sum_product]
  exact (sq (L i)).trans (sum_mul_sum _ _ w w)

def dif (S : Finset ℕ) (i j : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 + j = p.2 + i

def Sparse (S : Finset ℕ) (D : ℕ) : Prop :=
  ∀ i j : ℕ, i ≠ j → (dif S i j).card ≤ D

lemma sparse_total {S C : Finset ℕ} {D : ℕ} (hD : Sparse S D) (h : S ⊆ C)
    (hd : 1 ≤ D) :
    (∑ p ∈ C ×ˢ C, (dif S p.1 p.2).card) ≤ 2*D*C.card^2 := by
  have hs : S.card ≤ D*C.card := (card_le_card h).trans (Nat.le_mul_of_pos_left _ hd)
  calc
    _ ≤ ∑ p ∈ C ×ˢ C, (D + if p.1 = p.2 then S.card else 0) := by
      refine sum_le_sum fun ⟨i,j⟩ _ => ?_
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl]
        refine le_add_left (card_le_card_of_injOn Prod.fst
          (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1) ?_)
        intro x hx y hy he
        have ex := (mem_filter.mp hx).2
        have ey := (mem_filter.mp hy).2
        exact Prod.ext he (by omega)
      · simpa [hij] using hD i j hij
    _ = C.card^2 * D + C.card*S.card := by
      rw [sum_add_distrib, sum_const, card_product, smul_eq_mul, sq, sum_product]
      simp
    _ ≤ C.card^2 * D + C.card*(D*C.card) := by gcongr
    _ = _ := by ring

lemma same_count {S E V : Finset ℕ} {D : ℕ} {a b : ℕ → ℕ}
    (hD : Sparse S D) (h : E ⊆ S)
    (hv : ∀ s ∈ E, b s ∈ V) (he : ∀ s ∈ E, a s + b s = s) :
    (same E a).card ≤ E.card + D*V.card^2 := by
  let T := same E a
  let f (p : ℕ × ℕ) := (b p.1, b p.2)
  have hf : Set.MapsTo f (↑T) (↑(V ×ˢ V)) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hv _ h₁,hv _ h₂⟩
  have ho : (T.filter fun p => p.1 = p.2).card ≤ E.card := by
    refine card_le_card_of_injOn Prod.fst
      (fun _ hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1) ?_
    intro x hx y hy heq
    exact Prod.ext heq ((mem_filter.mp hx).2.symm.trans (heq.trans (mem_filter.mp hy).2))
  let L := T.filter fun p => ¬p.1 = p.2
  have hL : L.card ≤ D*V.card^2 := by
    rw [card_eq_sum_card_fiberwise (hf.mono_left (show (↑L : Set (ℕ × ℕ)) ⊆ (↑T : Set (ℕ × ℕ)) from
      fun _ hp => (mem_filter.mp hp).1))]
    calc
      _ ≤ ∑ _p ∈ V ×ˢ V, D := by
        refine sum_le_sum fun ⟨i,j⟩ _ => ?_
        have aux : ∀ p ∈ L, f p = (i,j) → p ∈ dif S i j ∧ i ≠ j := by
          intro p hp hpij
          obtain ⟨hpT,hne⟩ := mem_filter.mp hp
          obtain ⟨hEE,ha⟩ := mem_filter.mp hpT
          obtain ⟨h₁,h₂⟩ := mem_product.mp hEE
          obtain ⟨hi,hj⟩ := Prod.mk.inj hpij
          have e₁ := he _ h₁
          have e₂ := he _ h₂
          exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h h₁,h h₂⟩, by omega⟩, by omega⟩
        by_cases hij : i = j
        · apply le_trans (b := 0) _ (Nat.zero_le _)
          exact (card_eq_zero.mpr (eq_empty_of_forall_notMem fun p hp =>
            (aux p (mem_filter.mp hp).1 (mem_filter.mp hp).2).2 hij)).le
        · exact (card_le_card (fun p hp =>
            (aux p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1)).trans (hD i j hij)
      _ = D*V.card^2 := by rw [sum_const, card_product, smul_eq_mul]; ring
  unfold L at hL
  have ht := card_filter_add_card_filter_not (s := T) (fun p => p.1 = p.2)
  change T.card ≤ _
  omega

end
end PerturbedSquares
