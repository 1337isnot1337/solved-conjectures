import Conjectures.Asides.Xkcd2529Windows

/-! # Simultaneous defects in disjoint blocks -/

namespace MarbleWalk
open Finset
open scoped Classical
noncomputable section

def Selected (N : ℕ) (S : Finset ℕ) (P : Path → Prop) (w : Path) :=
  ∀ j ∈ S, P (piece w (N*j) (N+1))

theorem LocalEvent.selected {P : Path → Prop} (h : LocalEvent P)
    (N : ℕ) (S : Finset ℕ) : LocalEvent (Selected N S P) := by
  intro w x hw j hj
  have e := hw j hj
  rw [piece_shift] at e
  exact h _ x e

variable {P : Path → Prop} {N k : ℕ} {S : Finset ℕ} {u z : ℝ}

private theorem split_selected (hl : LocalEvent P) (hs : S ⊆ range (k+1)) :
    weight (N*(k+1)) (Selected N S P) ≤
      weight N (fun w => k ∈ S → P w) * weight (N*k) (Selected N (S.erase k) P) := by
  rw [Nat.mul_succ,add_comm]
  apply split_weight
  intro a b ha hb H
  constructor
  · intro hk
    have e := H k hk
    rw [show N*k = N*k+0 from rfl,piece_right hb,piece,List.drop_zero,
      List.take_of_length_le ha.1.le] at e
    exact e
  · intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hj' := mem_range.mp (hs hj)
    have he : N*j + (N+1) ≤ N*k + 1 := by
      have := Nat.mul_le_mul_left N (show j+1 ≤ k by omega)
      rw [Nat.mul_succ] at this
      omega
    have e := H j hj
    rw [piece_of_left ha hb he] at e
    exact hl _ _ e

theorem selected_weight_raw (hl : LocalEvent P) (ex : Excess N u)
    (hp : weight N P ≤ Real.exp u * Real.exp z) (hs : S ⊆ range k) :
    weight (N*k) (Selected N S P) ≤ Real.exp (k*u + S.card*z) := by
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := subset_empty.mp (by simpa using hs)
    subst S
    apply (weight_mono (Q := fun _ => True) fun _ _ _ => trivial).trans
    rw [weight_all]
    have hc : logCount 0 = 0 := by
      rw [logCount,space_card,show (walks 0).length = 1 from rfl]
      simp
    simp [hc]
  | succ k ih =>
    have hs' : S.erase k ⊆ range k := by
      intro j hj
      obtain ⟨hj,h⟩ := mem_erase.mp hj
      have := mem_range.mp (hs h)
      exact mem_range.mpr (by omega)
    apply (split_selected hl hs).trans
    have b := ih hs'
    by_cases h : k ∈ S
    · have e : weight N (fun w => k ∈ S → P w) ≤ Real.exp u * Real.exp z := by
        simp only [h,true_implies]
        exact hp
      apply (mul_le_mul e b (weight_nonneg _ _) (by positivity)).trans
      have hc : ((S.erase k).card : ℝ) + 1 = S.card := by
        exact_mod_cast card_erase_add_one h
      rw [← Real.exp_add, ← Real.exp_add,Real.exp_le_exp,Nat.cast_succ,← hc]
      exact le_of_eq (by ring)
    · have e : weight N (fun w => k ∈ S → P w) ≤ Real.exp u := by
        simp only [h,false_implies]
        exact ex.bound le_rfl
      apply (mul_le_mul e b (weight_nonneg _ _) (Real.exp_pos _).le).trans
      rw [erase_eq_of_notMem h,← Real.exp_add,Real.exp_le_exp,Nat.cast_succ]
      exact le_of_eq (by ring)

theorem selected_weight (hl : LocalEvent P) (ex : Excess N u)
    (hp : chance N P ≤ Real.exp z) (hs : S ⊆ range k) :
    weight (N*k) (Selected N S P) ≤ Real.exp (k*u + S.card*z) := by
  apply selected_weight_raw hl ex _ hs
  rw [weight_eq N P]
  exact mul_le_mul (ex.bound le_rfl) hp (chance_nonneg _ _) (Real.exp_pos _).le

theorem selected_chance {s t : ℕ} (hi : 0 < k) (size : N*k = s + N*(k-1) + t)
    (hs : s ≤ N) (ht : t ≤ N) (hl : LocalEvent P) (ex : Excess N u)
    (hp : chance N P ≤ Real.exp z) (hS : S ⊆ range (k-1))
    {Q : Path → Prop} (h : ∀ w, Q w → Selected N S P (piece w s (N*(k-1)+1))) :
    chance (N*k) Q ≤ Real.exp (((k:ℝ)+1)*u + S.card*z) := by
  apply (chance_le_weight _ _).trans
  apply (window_weight size (hl.selected N S) h).trans
  have b := selected_weight hl ex hp hS
  apply (mul_le_mul (mul_le_mul (ex.bound ht) b (weight_nonneg _ _) (Real.exp_pos _).le)
    (ex.bound hs) (weight_nonneg _ _) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub hi,Nat.cast_one]
  exact le_of_eq (by ring)

end
end MarbleWalk
