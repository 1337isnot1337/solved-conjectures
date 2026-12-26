import Mathlib.Tactic

/-!
# Even assignment of options to labels

positions.md assigns the `k` selected options as evenly as possible over the `n` principal labels of
a stage: label `l` gets option `l % k`. `card_assigned_le`: the labels with a given option number at
most `n / k + 1`, so for `n ≥ k²` the proportion of labels sharing an option is at most `2 / k`,
which tends to zero with `k` (`card_assigned_le_two`).
-/

open Finset

namespace CillerueloQuasiSidon

lemma card_subtype_lt (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    Nat.card {j : ℕ // j < n ∧ Q j} = ((range n).filter Q).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun j => by simp)

theorem card_assigned_le (n k r : ℕ) :
    ((range n).filter fun l => l % k = r).card ≤ n / k + 1 := by
  have h : ((range n).filter fun l => l % k = r).card ≤ (range (n / k + 1)).card := by
    refine card_le_card_of_injOn (fun l => l / k) (fun l hl => ?_) (fun l hl l' hl' he => ?_)
    · simp only [mem_filter, mem_range, mem_coe] at hl ⊢
      have := Nat.div_le_div_right (c := k) (show l ≤ n by omega)
      omega
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hl hl'
      simp only at he
      calc l = k * (l / k) + l % k := (Nat.div_add_mod l k).symm
        _ = k * (l' / k) + l' % k := by rw [he, hl.2, hl'.2]
        _ = l' := Nat.div_add_mod l' k
  simpa using h

theorem card_assigned_le_two (n k r : ℕ) (hn : k ≤ n / k) :
    ((range n).filter fun l => l % k = r).card * k ≤ 2 * n := by
  have h := card_assigned_le n k r
  have h1 : n / k * k ≤ n := Nat.div_mul_le_self _ _
  have h2 : k * k ≤ n := le_trans (Nat.mul_le_mul_right _ hn) h1
  calc _ ≤ (n / k + 1) * k := Nat.mul_le_mul_right _ h
    _ = n / k * k + k := by ring
    _ ≤ n + n := by nlinarith
    _ = 2 * n := by ring

end CillerueloQuasiSidon
