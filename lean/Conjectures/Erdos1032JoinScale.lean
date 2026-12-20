import Conjectures.Erdos1032JoinOrder

/-! Choose the last dyadic scale that fits. Its successor gives a uniform upper bound on the target order relative to this scale. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {B k l : ℕ}

theorem scale_le (pos : 1 ≤ B) (h : ℕ) : h ≤ B*(2^h*h) :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^h)).trans (Nat.le_mul_of_pos_left _ pos)

theorem choose_scale (p : 1 ≤ B) (pl : 2 ≤ l) (room : B*(2^l*l) ≤ k) :
    ∃ h : ℕ, l ≤ h ∧ B*(2^h*h) ≤ k ∧ k < 4*B*(2^h*h) := by
  let P : ℕ → Prop := fun h => B*(2^h*h) ≤ k
  let h := Nat.findGreatest P k
  have le := (scale_le p l).trans room
  have low : l ≤ h := Nat.le_findGreatest le (show P l from room)
  have top : P h := Nat.findGreatest_spec le (show P l from room)
  have more : k < B*(2^(h+1)*(h+1)) := by
    by_contra! a
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self h)
      ((scale_le p (h+1)).trans a) a
  refine ⟨h,low,top,more.trans_le ?_⟩
  rw [pow_succ]
  calc
    _ ≤ B*(2^h*2*(2*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem all_orders (iv : Interval) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, 2^h ≤ n ∧
      n ≤ A*(2^h*h) ∧ Available (2^h) n := by
  obtain ⟨C,pos,freq⟩ := iv
  obtain ⟨H,valid⟩ := eventually_atTop.1 freq
  let B := 2*C*C
  have pc : 0 < C := pos
  have pb : 0 < B := by unfold B; positivity
  let l := max H 2
  have pl : 2 ≤ l := le_max_right _ _
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (B*(2^l*l))] with n hn
  obtain ⟨h,ge,low,upper⟩ := choose_scale pb pl (show B*(2^l*l) ≤ n-1 by omega)
  have ph := pl.trans ge
  have bound : 2^h ≤ n-1 := calc
    _ ≤ 2^h*h := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := (Nat.le_mul_of_pos_left _ pb).trans low
  refine ⟨h,by omega,by omega,?_⟩
  have graph := at_scale pos ph low (valid h ((le_max_left _ _).trans ge))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at graph

end
end Erdos1032.Join
