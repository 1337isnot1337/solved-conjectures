import Conjectures.PostageRate

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

theorem Prepared.fills [Fintype V] (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hs : 0 < s) (ha : Suitable G pos s) (Q : ℕ) :
    ∀ᶠ t in atTop, Filled G pos s Q ((s*(D*t))^Fintype.card (Row h E)) := by
  let R := Fintype.card (Row h E)
  let b := width h E D H
  let C := (1 + span h E D) + (s + 2*b + 2)
  let B := ∑ v, barrier (L v) D b
  have hu : Tendsto (fun t : ℕ => s*(D*t)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with t ht
    exact ht.trans ((Nat.le_mul_of_pos_left _ hl.pos).trans (Nat.le_mul_of_pos_left _ hs))
  have hv : ∀ᶠ m : ℕ in atTop, (m+C)^(h*R) ≤ 2*m^(h*R) := by
    simpa using slack C (h*R) 0
  filter_upwards [eventually_gt_atTop 0,hu.eventually (slack C R Q),hu.eventually hv,
    hu.eventually (eventually_ge_atTop (C+B+charge h E D))] with t ht hr hv hb
  have he : C+B+charge h E D ≤ s*(D*t) := hb
  have hc : 1 + span h E D ≤ C := Nat.le_add_right _ _
  obtain ⟨M,hm,hp,hv⟩ := spread hh hs (mul_pos hl.pos ht) (by omega : 1 + span h E D ≤ s*(D*t))
    (dvd_mul_right D t) hl.fact hc hv
  have hm' : C+B+charge h E D ≤ (s*(D*t))^h+1 :=
    he.trans ((Nat.le_self_pow (by omega : h ≠ 0) _).trans (Nat.le_succ _))
  have hs' (v : V) : barrier (L v) D b ≤ (s*(D*t))^h+1 := by
    have h : barrier (L v) D b ≤ B :=
      single_le_sum (f:=fun v => barrier (L v) D b) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  exact ⟨_,_,stamps_allowed hl.toLayout hm ha hs',
    rate G o L M b (Nat.le_add_left _ _) hr,hp,hv,
    fun _ hg => hl.rep hh hm ha (by omega) hg⟩

/-- A single finite placement gives arbitrarily large lifts at consecutive polynomial scales. -/
theorem lifting (hh : 2 ≤ h) : Lifts h := by
  classical
  intro V E _ _ pos s G hs ha Q
  let o : Fin h := ⟨0,by omega⟩
  obtain ⟨L,D,H,hl⟩ := prepared G o
  let R := Fintype.card (Row h E)
  have hr : 0 < R := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨(s*D)^R,R,pow_pos (mul_pos hs hl.pos) _,hr,?_⟩
  filter_upwards [hl.fills hh hs ha Q] with t ht
  rw [scale,← mul_pow,mul_assoc]
  exact ht

end
end Postage.Lift
