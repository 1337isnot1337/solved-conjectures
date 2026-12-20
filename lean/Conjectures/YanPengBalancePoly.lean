import Conjectures.YanPengBalanceCount

namespace YanPengSparsePerfection.Turan
open Finset
noncomputable section

variable {V : Type} {q : ℕ}

/-- Edge count expressed as a polynomial in the cardinalities of the classes. -/
def profileCount (r : ℕ) (x : Fin q → ℕ) : ℝ := esym r univ (fun i => x i)

theorem completeParts_poly (r : ℕ) (c : V → Fin q) (U : Finset V) :
    ((completeParts r c U).card : ℝ) = profileCount r (fun i => (part c U i).card) := by
  classical
  rw [completeParts_card]
  simp only [profileCount,esym,Nat.cast_sum,Nat.cast_prod]

theorem profileCount_pos {r : ℕ} {x : Fin q → ℕ} (hr : r ≤ q)
    (hx : ∀ i, 0 < x i) : 0 < profileCount r x := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin q)).card by simpa)
  exact lt_of_lt_of_le (prod_pos (s := S) (f := fun i => (x i : ℝ)) (fun i _ => by
    exact_mod_cast hx i)) (single_le_sum (f := fun T => ∏ i ∈ T, (x i : ℝ))
      (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (mem_powersetCard.mpr ⟨hs,hc⟩))

/-- If some edge exists, the coefficient of a two-class balancing move
is positive, even when one of the classes is empty. -/
theorem profileCount_coeff {m : ℕ} {x : Fin q → ℕ} (h : 0 < profileCount (m+2) x)
    (i j : Fin q) :
    0 < esym m ((univ.erase i).erase j) (fun k => x k) := by
  have hp : ∃ S ∈ powersetCard (m+2) univ, 0 < ∏ k ∈ S, (x k : ℝ) := by
    by_contra! hn
    exact h.not_ge (sum_nonpos hn)
  obtain ⟨S,hS,hs⟩ := hp
  have hcard : m ≤ ((S.erase i).erase j).card := by
    have h₀ := (mem_powersetCard.mp hS).2
    have h₁ := pred_card_le_card_erase (s := S) (a := i)
    have h₂ := pred_card_le_card_erase (s := S.erase i) (a := j)
    omega
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hcard
  have hsub : T ⊆ (univ.erase i).erase j :=
    ht.trans (erase_subset_erase _ (erase_subset_erase _ (subset_univ S)))
  refine lt_of_lt_of_le (prod_pos (s := T) (f := fun k => (x k : ℝ)) ?_)
    (single_le_sum (f := fun R => ∏ k ∈ R, (x k : ℝ))
      (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (mem_powersetCard.mpr ⟨hsub,hc⟩))
  intro k hk
  have hm := mem_of_mem_erase (mem_of_mem_erase (ht hk))
  exact lt_of_le_of_ne (Nat.cast_nonneg _) fun he => hs.ne'
    (prod_eq_zero hm he.symm)

end
end YanPengSparsePerfection.Turan
