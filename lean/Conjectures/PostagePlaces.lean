import Conjectures.PostageFromStage
import Conjectures.PostageAssembly

namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


open Filter

theorem fewer_slots (hh : 0 < h) (hle : s ≤ t) (he : (Q+1)*s = Q*t) :
    (Q+1)*s^h ≤ Q*t^h := by
  calc
    _ = (Q+1)*s*s^(h-1) := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ Q*t*t^(h-1) := by
      rw [he]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hh]

theorem seed_placement (hd : Dirichlet) (hh : 0 < h) (hn : 0 < n)
    (hq : 0 < Q) (hk : threshold h Q ≤ k) (C : Seed pos h n A) (hc : A.card ≤ k) :
    Placed pos h n k Q := by
  let w := n*(n*h^2)+1
  let s := Q*w
  let t := (Q+1)*w
  have hw : 0 < w := Nat.succ_pos _
  have hs : 0 < s := mul_pos hq hw
  have ht : n*(n*h^2) ≤ t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
  have ht' : 0 < t := mul_pos (Nat.succ_pos _) hw
  have he : (Q+1)*s = Q*t := by unfold s t;ring
  have hm : s ≤ t := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine Stage.from_plan hd hh hn hq hk (plan C hh ht ht') ?_
    (fewer_slots hh hm he) hs he.ge ?_
  · exact C.bad_card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
  simpa [Labels] using Nat.mul_le_mul_right t hc

theorem places (hd : Dirichlet) (hh : 0 < h) (pos : Bool) : Places pos h := by
  intro Q hq
  filter_upwards [eventually_gt_atTop ((threshold h Q)^h)] with n hn
  have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hk : threshold h Q ≤ F pos h n + 1 :=
    (Nat.pow_le_pow_iff_left hh.ne').mp ((hn.le.trans (Nat.le_succ _)).trans (F_lower pos hh n))
  obtain ⟨A,hA,hc⟩ := attained pos hh n
  obtain ⟨C⟩ := seed_of_basis hA
  exact seed_placement hd hh hn' hq hk C ((card_insert_le _ _).trans_eq (by rw [hc]))

end
end Postage.Place
