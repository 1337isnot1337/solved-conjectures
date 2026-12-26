import GrekosDensityCenter

/-! Attach the grid offsets to an active array using padded shifts. -/

namespace GrekosDensity
open GrekosGroupOrders (Wseq gF gval gval_mem gval_update)
open Pointwise

private def full (m j : ℕ) : Quota := (keep m ^ j * G m, P m ^ j)

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
    {pool : Finset H} {A : Set H} {S : Fin n → Finset H}

/-- Subtract one term per label per step. A nonempty batch can also
reverse the sign at its last step. -/
private theorem batch (hm : 2 ≤ m) (moves : Moves pool A m S)
    (I : Finset (Fin n)) (f : Entry H n m) (hi : I.card = P m)
    (hp : Positive I f) (F : Finset H) (hF : ∀ x ∈ F, x ∈ A)
    (r : ℕ) (act : Active pool A m S (warm m + r) (full m r) f)
    (j : ℕ) (hj : r+j ≤ L m) (u : Grid m → H) (hu : ∀ w, u w ∈ Wseq F j) :
    Active pool A m S (warm m + (r+j)) (full m (r+j)) (fun t w => f t w + u w) ∧
    (0 < j → Active pool A m S (warm m + (r+j)) (full m (r+j)) (fun t w => -(f t w + u w))) := by
  induction j generalizing u with
  | zero =>
    have hz : ∀ w, u w = 0 := by simpa [Wseq] using hu
    exact ⟨by simpa only [hz, add_zero, Nat.add_zero] using act, by omega⟩
  | succ j ih =>
    have last : ∀ w, ∃ x ∈ Wseq F j, ∃ y ∈ F, x - y = u w :=
      fun w => Finset.mem_sub.mp (hu w)
    choose x hx y hy hxy using last
    have hpos : Positive I (fun t w => f t w + x w) := by
      intro t w i h c
      rw [add_right_comm, hp t w i h c, add_right_comm]
    have hj' : warm m + (r+j) < J m := by unfold J; omega
    have hcost : LossStep m I.card (full m (r+j)) (full m (r+j.succ)) := by
      refine Or.inr ⟨hi, ?_⟩
      simp only [full, decay, Nat.add_succ, pow_succ', mul_assoc]
    have h := moves.step I (fun _ w => y w) hj' (hi ▸ (sizes hm).1) hi.le hpos
      (fun _ _ w => hF _ (hy w)) hcost (relax (ih (by omega) x hx).1)
    simpa only [add_sub_assoc, hxy, Nat.succ_eq_add_one, Nat.add_assoc, Nat.zero_lt_succ,
      true_implies] using h

/-- Bound the loss when replacing repeated copies of a single label by
one label. The factor of two is charged through Z. -/
private theorem merge_labels (hm : 2 ≤ m) (hb : 2 ≤ b m)
    (f : Row H n → H) (u : Grid m → H) (π : Grid m → Grid m)
    (hπ : ∀ M : Finset (Grid m), M.card ≤ 2 * (M.image π).card)
    (z₀ : H) (act : Active pool A m S (warm m + L m) (full m (L m))
      (fun t w => f t + (u (π w) + z₀))) :
    Active pool A m S (warm m + L m) (seed m (L m)) (fun t w => f t + u w) := by
  obtain ⟨z,U,M,hU,hu,hM,hf⟩ := act
  refine ⟨z + z₀,U,fun t => (M t).image π,hU,hu,?_,?_⟩
  · intro t ht
    refine ⟨(hM t ht).1.image _, ?_⟩
    simp only [seed, pow_add]
    have hn : keep m ^ L m * G m ≤ P m ^ L m * (M t).card := (hM t ht).2
    calc
      _ = keep m ^ Z m * (keep m ^ L m * G m) := mul_assoc _ _ _
      _ ≤ keep m ^ Z m * (P m ^ L m * (2 * ((M t).image π).card)) :=
        Nat.mul_le_mul_left _ (hn.trans (Nat.mul_le_mul_left _ (hπ _)))
      _ = 2 * keep m ^ Z m * P m ^ L m * ((M t).image π).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (seed_half hm hb))
  · intro t ht w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    dsimp only
    rw [show z + z₀ + (f t + u (π x)) = z + (f t + (u (π x) + z₀)) by abel]
    exact hf t ht x hx

/-- For b = 1 use the entire grid and one batch. Otherwise make two
equal batches of opposite signs on the middle of the grid. -/
theorem attach_grid (hm : 2 ≤ m) (moves : Moves pool A m S)
    (I K : Finset (Fin n)) (f : Row H n → H) (hi : I.card = P m) (hk : K.card = P m)
    (hp : Positive I (fun t (_ : Grid m) => f t))
    (hn : Positive K (fun t (_ : Grid m) => -f t))
    (act : Active pool A m S (warm m) (G m,1) (fun t _ => f t))
    (a : Fin (d m) → H) (ha : ∀ i, a i ∈ A) (e : H) (he : e ∈ A) :
    Active pool A m S (warm m + L m) (seed m (L m)) (fun t w => f t + gval m a e w) := by
  let F := insert e (Finset.univ.image a)
  have hF : ∀ x ∈ F, x ∈ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha i
  have hai (i : Fin (d m)) : a i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hei : e ∈ F := Finset.mem_insert_self e _
  have start : Active pool A m S (warm m + 0) (full m 0) (fun t _ => f t) := by
    simpa only [full, pow_zero, one_mul, Nat.add_zero] using act
  by_cases hb : 2 ≤ b m
  · let T := halfLen m
    have ht : (m+19)*d m ≤ 8*T := by unfold T halfLen; omega
    have ht' : 0 < T := by
      have hd : 0 < d m := (show 0 < m^2 by positivity).trans_le (d_ge_sq hm)
      have hh : 0 < (m+19)*d m := by positivity
      omega
    have hL : L m = 2*T := L_eq hb
    obtain ⟨W,hW,hfit⟩ := middle_labels hm (d_ge_sq hm) T ht
    obtain ⟨π,hmem,hπ⟩ := fold_grid hW
    choose x hx y hy heq using fun w =>
      centered_shift a e F hai hei T (π w) (hfit _ (hmem w)).1 (hfit _ (hmem w)).2
    have h₁ : Active pool A m S (warm m + T) (full m T) (fun t w => -(f t + x w)) := by
      simpa only [Nat.zero_add] using
        (batch hm moves I _ hi hp F hF 0 start T (by omega) x hx).2 ht'
    have hp' : Positive K (fun t w => -(f t + x w)) := by
      intro t w i h c
      simp only [neg_add_rev, add_assoc, hn t w i h c]
    have h₂ := (batch hm moves K _ hk hp' F hF T h₁ T (by omega) y hy).2 ht'
    rw [show T+T = L m by omega] at h₂
    apply merge_labels hm hb f (gval m a e) π hπ (∑ i, gF m a e i (m/2))
    convert h₂ using 1
    funext t w
    rw [← heq w]
    abel
  · have hg (w : Grid m) : gval m a e w ∈ Wseq F (L m) := by
      rw [L_old hb]
      exact gval_mem m a e F hai hei w
    have h := (batch hm moves I _ hi hp F hF 0 start (L m) (by omega) _ hg).1
    simpa only [Nat.zero_add, full, seed, Z, hb, ↓reduceIte] using h

/-- Each closed neighbor inherits the offset of a surviving label after one
subtraction and one addition. A stationary label uses the same term twice. -/
theorem offset_move {H : Type*} [AddCommGroup H] {m : ℕ} {A : Set H}
    (a : Fin (d m) → H) (ha : ∀ i, a i ∈ A) (e : H) (he : e ∈ A)
    (W : Finset (Grid m)) (w : Grid m) (hw : w ∈ neighbors W) :
    ∃ x ∈ W, ∃ v ∈ A, ∃ v' ∈ A, gval m a e w = gval m a e x - v + v' := by
  classical
  obtain ⟨x, hx, step⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨x, hx, ?_⟩
  rcases step with rfl | ⟨i, r, rfl, hlo, hhi⟩
  · exact ⟨e, he, e, he, (sub_add_cancel _ _).symm⟩
  have inc (s t : Fin (m+1)) (hst : t.val = s.val + 1) :
      gF m a e i t = gF m a e i s + a i - e := by
    unfold gF
    rw [show m - s.val = m - t.val + 1 by omega, succ_nsmul, hst, succ_nsmul]
    abel
  rw [gval_update]
  rcases (show r.val = (x i).val + 1 ∨ (x i).val = r.val + 1 ∨
      r = x i by omega) with h | h | h
  · refine ⟨a i, ha i, e, he, ?_⟩
    rw [inc _ _ h]
    abel
  · refine ⟨e, he, a i, ha i, ?_⟩
    rw [inc _ _ h]
    abel
  · refine ⟨e, he, e, he, ?_⟩
    rw [h, add_sub_cancel_right, sub_add_cancel]

end GrekosDensity
