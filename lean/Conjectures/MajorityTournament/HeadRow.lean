module

public import Conjectures.MajorityTournament.Stack
public import Conjectures.MajorityTournament.WalkDP
public import Conjectures.MajorityTournament.WalkRows
public import Conjectures.MajorityTournament.RowChecks

/-!
# Applying a successful packed comparison to one tournament row

The two indices add without overlap since 27 triples contribute at most
135 units to the second statistic. Both prizes include a marker in the
comparison, and the offset includes a fixed one-unit allowance.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Lane Finset

private theorem pairs_ok {n m a b h u i j v w : ℕ}
    (hc : pairs n m a b h u = true) (hu : u < 10000000) (hn : n+m = 11153)
    (ha : bound n a 50000000) (hb : bound m b 50000000) (hh : bound 11152 h 4000000)
    (hi : i < n) (hj : j < m)
    (hv : mark + v ≤ digit a i) (hw : mark + w ≤ digit b j) :
    digit h (i+j) + (v+w) ≤ 1000000 + u := by
  have chk := all_ok hc i hi
  dsimp only at chk
  rw [ite_eq_right (by omega : ¬ digit a i < mark)] at chk
  have hs := sub_bound hh (by omega : i+m ≤ 11152)
  have hs' := add_bound hs hb (by decide)
  have hv' := rep_bound m (ha.2 i hi) (by decide)
  have hl := add_bound hs' hv' (by decide)
  have hr := rep_bound m (show 2*mark+1000000+u < 80000000 by unfold mark; omega) (by decide)
  have hcmp := ((leAll_iff hl hr (by decide) (by decide)).mp chk) j hj
  rw [add_digit hs' hv' (by decide) hj, add_digit hs hb (by decide) hj,
    sub_digit _ _ hj, rep_digit (digit_lt a i) hj,
    rep_digit (by unfold mark base; omega : 2*mark+1000000+u < base) hj] at hcmp
  omega

private theorem verify_ok {x c gl ql vl gr qr vr u : ℕ} {tie : Bool}
    {W : ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ} (hw : WeightsOK W T)
    (hx : x < 84) (hc : c ≤ 2) (h : verify W T x c tie u = true)
    (l : Walk W x c tie true (steps x true) gl ql vl)
    (r : Walk W x c tie false (steps x false) gr qr vr) :
    digit (stack T x c tie 82) (ix (gl+gr) (ql+qr)) + (vl+vr) ≤ 1000000 + u := by
  obtain ⟨ha,hi,hv⟩ := side_ok hw hx l
  obtain ⟨hb,hj,hw'⟩ := side_ok hw hx r
  have hh := stack_bound hw hx hc tie 82
  have hs := steps_sum hx
  have hn : span (steps x true) + span (steps x false) = 11153 := by unfold span; omega
  have he : ix (gl+gr) (ql+qr) = ix gl ql + ix gr qr := by unfold ix; omega
  rw [he]
  unfold verify at h
  dsimp only at h
  obtain ⟨hu,h⟩ := Bool.and_eq_true_iff.mp h
  have hu' : u < 10000000 := of_decide_eq_true hu
  split at h
  · exact pairs_ok h hu' hn ha hb hh hi hj hv hw'
  rw [Nat.add_comm (ix gl ql),Nat.add_comm vl]
  exact pairs_ok h hu' (by omega) hb ha hh hj hi hw' hv

theorem head_row {m x : ℕ} {G : ℕ → ℕ → Prop} (ho : Ordered (3*m) G) (hm : 160 ≤ m)
    (hw : WeightsOK weights transfers) (hx : x < 84) (hc : internal G x ≤ 2)
    (checkRow : runRow x (internal G x) (isTie G x) = true) :
    earlyCost m G x + (prize weights G x +
      offsetCharge transfers x (deg (range (3*m)) G x) (isTie G x)) ≤
      1000000 + ceiling x (internal G x) := by
  obtain ⟨gl,ql,vl,gr,qr,vr,l,r,hg,hq,hv⟩ := exists_walks ho hm hw hx
  have h := verify_ok (u := ceiling x (internal G x)) hw hx hc checkRow l r
  obtain ⟨hgl,hql⟩ := walk_size l
  obtain ⟨hgr,hqr⟩ := walk_size r
  have hs := steps_sum hx
  have b := stack_cost hw hx (by omega : x < 3*m) hc (by omega : gl+gr ≤ 81)
    (by omega : ql+qr ≤ 135) hg hq (isTie G x)
  rw [← hv, Nat.add_comm (vl+vr), ← Nat.add_assoc]
  exact le_trans (Nat.add_le_add_right b _) h

end MajorityTournament.Charge
