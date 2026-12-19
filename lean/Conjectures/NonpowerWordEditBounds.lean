import Conjectures.NonpowerWordDiscreteRanks

/-! The coordinatewise error after insertion never exceeds the larger
of the original error and the error in the new part. This also handles
a perturbation across a rank tie. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x y : ℕ → ℝ} {a b δ : ℝ} {i j : ℕ}

theorem insert_close (h : ∀ k, |x k - y k| ≤ δ) (hab : |a-b| ≤ δ) :
    ∀ k, |rankInsert a x k - rankInsert b y k| ≤ δ
  | 0 => (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h 0) hab)
  | k+1 => (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (h (k+1)) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le hab (h k))))

theorem insert_restore (h : Antitone x) (i : ℕ) :
    rankInsert (x i) (rankDelete i x) = x := by
  funext k
  cases k with
  | zero =>
    by_cases hi : 0 < i
    · rw [rankInsert,rankDelete,ite_eq_left hi,max_eq_left (h hi.le)]
    have he : i = 0 := by omega
    subst i
    rw [rankInsert,rankDelete,ite_eq_right hi,max_eq_right (h (by omega))]
  | succ k =>
    rw [rankInsert,rankDelete,rankDelete]
    rcases lt_trichotomy (k+1) i with hl|rfl|hl
    · rw [ite_eq_left hl,ite_eq_left (by omega),min_eq_left (h (by omega)),
        max_eq_left (h hl.le)]
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),min_eq_left (h (by omega)),
        max_eq_right (h (by omega))]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),min_eq_right (h hl.le),
      max_eq_right (h (by omega))]

theorem insert_empty (h : subPartition x) : rankInsert 0 x = x := by
  funext k
  cases k with
  | zero => rw [rankInsert,max_eq_left (h.1 _)]
  | succ k => rw [rankInsert,min_eq_left (h.1 _),max_eq_left (h.1 _)]

theorem merge_small (h : subPartition x) (i j : ℕ) :
    ∀ k, |rankMerge i j x k - x k| ≤ x (max i j) := by
  let u := min i j
  let v := max i j
  have ha : |x i + x j - x u| ≤ x v := by
    rcases le_total i j with hl|hl
    · simp [u,v,max_eq_right hl,min_eq_left hl,abs_of_nonneg (h.1 j)]
    simp [u,v,max_eq_left hl,min_eq_right hl,abs_of_nonneg (h.1 i)]
  have hd (k) : |rankDelete v x k - x k| ≤ x v := by
    rw [rankDelete]
    split
    · simpa using h.1 v
    · rename_i hk
      rw [abs_of_nonpos (sub_nonpos.mpr (h.2.1 (show k ≤ k+1 by omega)))]
      linarith [h.1 (k+1),h.2.1 (le_of_not_gt hk)]
  have he := insert_close (x := rankDelete u (rankDelete v x)) (y := rankDelete u x)
    (fun _ => hd _) ha
  rw [insert_restore h.2.1] at he
  exact he

theorem split_small (h : subPartition x) (i : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k, |rankSplit i x u k - x k| ≤ x i := by
  have hp := h.1 i
  have h1 : 0 ≤ u * x i := mul_nonneg hu.1 hp
  have h2 : u * x i ≤ x i := mul_le_of_le_one_left hp hu.2
  have he := insert_close (x := rankDelete i x) (y := rankDelete i x)
    (fun _ => by simpa using hp) (show |x i - u * x i - x i| ≤ x i by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg h1]
      exact h2)
  rw [insert_restore h.2.1] at he
  have ht := insert_close he (show |u * x i - 0| ≤ x i by rwa [sub_zero,abs_of_nonneg h1])
  rw [insert_empty h] at ht
  exact ht

end
end FerayNonpower
