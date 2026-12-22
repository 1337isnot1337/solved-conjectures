import Conjectures.CompoundTraceExtend

namespace CompoundTrace
open Finset
noncomputable section

variable {n p q m : ℕ} {f : Fin (n+1) → ℝ} {a : ℕ → ℝ} {s B : ℝ}

theorem rises (h : Concave a) (hs : 0 < s) (hp : 0 < a (p+1))
    (he : s * a (p+1) = a p) (i : ℕ) (hi : i ≤ p) :
    s ^ i * a i ≤ s ^ (i+1) * a (i+1) := by
  rw [pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hs _).le
  apply le_of_mul_le_mul_left _ hp
  refine (h _ _ hi).trans_eq ?_
  rw [← he]
  ring

theorem declines (h : Concave a) (hs : 0 < s) (hp : 0 < a (p+1))
    (he : s * a (p+1) = a p) (i : ℕ) (hi : p ≤ i) :
    s ^ (i+1) * a (i+1) ≤ s ^ i * a i := by
  rw [pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hs _).le
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm (a i),mul_right_comm,he,mul_comm (a p)]
  exact h _ _ hi

theorem supports (h : Concave a) (hs : 0 < s) (hp : 0 < a (p+1))
    (he : s * a (p+1) = a p) (j : ℕ) :
    s ^ j * a j ≤ s ^ (p+1) * a (p+1) := by
  rcases le_total j (p+1) with hj|hj
  · have aux (k : ℕ) (hl : j ≤ k) (hu : k ≤ p+1) : s ^ j * a j ≤ s ^ k * a k := by
      induction k,hl using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        exact (ih (by omega)).trans (rises h hs hp he k (by omega))
    exact aux _ hj le_rfl
  have hg : AntitoneOn (fun i => s ^ i * a i) (Set.Ici p) :=
    antitoneOn_nat_Ici_of_succ_le (declines h hs hp he)
  exact hg (show p+1 ∈ Set.Ici p from Nat.le_succ _) (show p ≤ j by omega) hj

end
end CompoundTrace
