import GrekosDensityDefs

/-! The basis condition realizes an arbitrary finite table of offsets
up to one common translation in only m+1 insertions. -/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise

/-- Choose one translate working for every label, then subtract the terms
of its representations in parallel. No restriction to the marked elements
is needed for the inserted terms. -/
theorem attach_offsets {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
    {pool : Finset H} {T A : Set H} {S : Fin n → Finset H}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) (inf : T.Infinite)
    (moves : Moves pool A m S) (I : Finset (Fin n))
    (f : Row H n → H) (hi : I.card = P m) (hp : Positive I (fun t (_ : Grid m) => f t))
    (act : Active pool A m S (warm m) (seed m 0) (fun t _ => f t))
    (u : Grid m → H) :
    Active pool A m S (warm m + L m) (seed m (L m)) (fun t w => f t + u w) := by
  obtain ⟨X, hX, base⟩ := hyp.base_avoid Finset.univ u
  obtain ⟨z, hz, out⟩ := (inf.sdiff hX).nonempty
  have shifts : ∀ j ≤ L m, ∀ v : Grid m → H, (∀ w, v w ∈ j • A) →
      Active pool A m S (warm m + j) (seed m j) (fun t w => f t - v w) := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      have hz : ∀ w, v w = 0 := by simpa using hv
      simpa only [hz, sub_zero, Nat.add_zero] using act
    | succ j ih =>
      intro hj v hv
      have hlast : ∀ w, ∃ x ∈ j • A, ∃ y ∈ A, x + y = v w := by
        intro w
        rw [succ_nsmul] at hv
        exact Set.mem_add.mp (hv w)
      choose x hx y hy hxy using hlast
      have hpos : Positive I (fun t w => f t - x w) := by
        intro t w i h c
        rw [sub_add_eq_add_sub, hp t w i h c, sub_add_eq_add_sub]
      have hj' : warm m + j < J m := by unfold J; omega
      have hcost : LossStep m I.card (seed m j) (seed m j.succ) := by
        refine Or.inr ⟨hi, ?_⟩
        simp only [seed, decay, pow_succ', mul_assoc]
      have h := (moves.step I (fun _ w => y w) hj' (hi ▸ (sizes hm).1) hi.le hpos
        (fun _ _ w => hy w) hcost (relax (ih (by omega) x hx))).1
      simpa only [sub_sub, hxy, Nat.succ_eq_add_one, Nat.add_assoc] using h
  have hv (w : Grid m) : z - u w ∈ L m • A := by
    rw [L, nsmul_eq_sums]
    exact base z hz out w (Finset.mem_univ _)
  obtain ⟨z', U, M, sub, large, labels, valid⟩ := shifts _ le_rfl _ hv
  refine ⟨z' - z, U, M, sub, large, labels, ?_⟩
  intro t ht w hw
  dsimp only
  rw [show z' - z + (f t + u w) = z' + (f t - (z - u w)) by abel]
  exact valid t ht w hw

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
