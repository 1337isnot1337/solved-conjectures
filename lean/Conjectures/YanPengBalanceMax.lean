import Conjectures.YanPengBalanceMove

/-! Balancing one vertex at a time. The distance counts the vertices
in excess of the chosen target profile. Moves between classes whose
sizes differ by just one cost nothing in the edge count. -/

namespace YanPengSparsePerfection.Turan
open Finset

variable {q : ℕ} {x y : Fin q → ℕ}

private theorem surplus (hs : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) :
    ∃ i, y i < x i := by
  by_contra! h
  have hlt : ∃ i, x i < y i := by
    by_contra! hp
    exact hne (funext fun i => le_antisymm (h i) (hp i))
  obtain ⟨i,hi⟩ := hlt
  exact hs.not_lt (sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi⟩)

theorem profileCount_le (r : ℕ) (hs : ∑ i, x i = ∑ i, y i) (hy : ∀ i j, y i ≤ y j+1) :
    profileCount r x ≤ profileCount r y := by
  match r with
  | 0 => simp [profileCount,esym]
  | 1 =>
    simp only [profileCount,esym,powersetCard_one,sum_map]
    simpa using (show (∑ i, (x i : ℝ)) ≤ ∑ i, (y i : ℝ) by exact_mod_cast hs.le)
  | m+2 =>
    generalize hd : ∑ i, (x i - y i) = n
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases he : x = y
      · exact le_of_eq (congrArg (profileCount (m+2)) he)
      obtain ⟨i,hi⟩ := surplus hs he
      obtain ⟨j,hj⟩ := surplus hs.symm (Ne.symm he)
      have h : x j < x i := by have := hy j i; omega
      have hn : ∑ l, (moveOne x i j l - y l) < n := hd ▸ moveOne_distance hi hj
      refine le_trans ?_ (ih _ hn (moveOne_sum h |>.trans hs) rfl)
      apply sub_nonneg.mp
      rw [moveOne_difference m h]
      refine mul_nonneg ?_ (esym_nonneg _ _ fun _ _ => Nat.cast_nonneg _)
      have : (x j : ℝ) + 1 ≤ x i := by exact_mod_cast h
      linarith

theorem profileCount_strict {r : ℕ} (hr : 2 ≤ r) (hs : ∑ i, x i = ∑ i, y i)
    (hy : ∀ i j, y i ≤ y j+1) (hp : 0 < profileCount r x)
    (i j : Fin q) (h : x j + 1 < x i) :
    profileCount r x < profileCount r y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h' : x j < x i := by omega
  refine lt_of_lt_of_le ?_ (profileCount_le _ ((moveOne_sum h').trans hs) hy)
  apply sub_pos.mp
  rw [moveOne_difference m h']
  refine mul_pos ?_ (profileCount_coeff hp i j)
  have : (x j : ℝ) + 1 < x i := by exact_mod_cast h
  linarith

end YanPengSparsePerfection.Turan
