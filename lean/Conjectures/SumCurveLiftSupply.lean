import Conjectures.SumCurveLiftBound

namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

open Filter

def FilledOn (G : Board h V E) (s Q n : ℕ) (A : (Fin h → V) → Prop) (u : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (P : ℕ) (F : V → Y → ℤ),
    (Q+1)*s*Fintype.card Y ≤ (Q+2)*u ∧ u^h ≤ P ∧ P ≤ 2*u^h ∧
    (n+5)*P ≤ (n+6)*u^h ∧ (∀ v y, 0 ≤ F v y ∧ F v y ≤ P*(G.mark v+3)) ∧
    ∀ j : ℕ, GoodOn G s A (j/P) →
      ∃ (e : Fin h → V) (d : Fin h → Y), A e ∧ (∑ i, F (e i) (d i)) = j

theorem fills [Fintype V] (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hs : 0 < s) (ha : Suitable G true s) (Q n : ℕ) (A : (Fin h → V) → Prop) :
    ∀ᶠ t in atTop, FilledOn G s Q n A ((s*(D*t))^Fintype.card (Row h E)) := by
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
  filter_upwards [eventually_gt_atTop 0,hu.eventually (slack C (h*R) (n+4)),hu.eventually (slack C R Q),hu.eventually hv,
    hu.eventually (eventually_ge_atTop (C+B+charge h E D))] with t ht hsize hr hv hb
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
  refine ⟨_,inferInstance,M.volume,stamp G o L M (D*t+1) ((s*(D*t))^h+1) b,
    cost_bound (by omega) (Nat.le_add_left _ _) hr,hp,hv,
    volume_bound (by omega) hm hc hsize,bounds hl.toLayout hm ha hs',?_⟩
  exact fun _ hg => realize hh hl hm ha (by omega) hg

omit [DecidableEq E] in
theorem supply [Fintype V] (hh : 2 ≤ h) (hs : 0 < s) (ha : Suitable G true s)
    (Q n : ℕ) (A : (Fin h → V) → Prop) :
    ∃ D d : ℕ, 0 < D ∧ 0 < d ∧
      ∀ᶠ t in atTop, FilledOn G s Q n A (scale D d t) := by
  classical
  let o : Fin h := ⟨0,by omega⟩
  obtain ⟨L,D,H,hl⟩ := prepared G o
  let R := Fintype.card (Row h E)
  have hr : 0 < R := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨(s*D)^R,R,pow_pos (mul_pos hs hl.pos) _,hr,?_⟩
  filter_upwards [fills hh hl hs ha Q n A] with t ht
  rw [scale,← mul_pow,mul_assoc]
  exact ht

end
end SumCurve.Lifting
