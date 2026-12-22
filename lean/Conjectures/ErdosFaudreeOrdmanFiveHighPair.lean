import Conjectures.ErdosFaudreeOrdmanFiveSubstitute
import Conjectures.ErdosFaudreeOrdmanFiveEndpoint

/-! Use the larger high-demand row except when both faces are triples.
The size-two row dominates the cross and wide rows. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Finset Lift
noncomputable section

def model (a b : ℕ) : Kind := if a = 3 ∧ b = 3 then .triple else .two

private theorem major (a b : ℕ) {p : ℝ} (hq : 501/1000 < p) :
    (kind a b).demand p ≤ (model a b).demand p := by
  have step (k : Kind) (hk : k ≠ .triple) : k.demand p ≤ Kind.two.demand p := by
    simp only [Kind.demand,ite_eq_right hq.not_ge,Kind.high]
    split
    · simp [Kind.init,Kind.mid,hk]
    rename_i h
    cases k <;> first | exact le_rfl | exact (hk rfl).elim |
      (norm_num [Kind.top,Kind.mid]; linarith only [h])
  unfold model kind
  split
  · exact le_rfl
  split
  · exact le_rfl
  split <;> apply step <;> decide

theorem at_score (k : Kind) {p : ℝ} (hp : 501/1000 < p) :
    reply k (2*p-1) = k.demand p := by
  rw [reply,show (1+(2*p-1))/2=p by ring,Kind.demand,ite_eq_right hp.not_ge]

variable {Y : Face → Face → ℝ} {i j : Face}

theorem directed (h : Dual (masks 5) Y) (e : requested Y i j) (hp : 501/1000 < Y i j) :
    Directed (2*Y i j-1) (reply (model i.card j.card) (2*Y i j-1))
      (penalty Y i) (bill Y i j) (penalty Y j) := by
  let p := Y i j
  let k := model i.card j.card
  have hr := h.entry i j
  have dom := major i.card j.card hp
  have pos : 0 < k.demand p := e.2.2.trans_le dom
  have gs : Good (2*p-1) (k.demand p) :=
    ⟨by unfold p; linarith only [hp],by unfold p; linarith only [hr],pos,by
      rw [show 1+(2*p-1) = 2*p by ring]
      exact k.square hp hr⟩
  have u := profile_penalty h e.2.1
  have v := profile_penalty h (requested_sym h e).2.1
  rw [h.sym j i] at v
  have lower_eq : lower (2*p-1) = p-1/3 := by unfold lower; ring
  obtain ⟨nn,le⟩ := (kind i.card j.card).on_pair h e.2.1
  rw [at_score _ hp]
  have a := penalty_pos h e.2.1
  have q := penalty_pos h (requested_sym h e).2.1
  have pp : 0 < p := e.2.1
  have side : bill Y i j ≤ k.demand p * Real.sqrt (min (penalty Y j) (2*p) /
      min (penalty Y i) (2*p)) := by
    rw [bill,Kind.cost,ite_eq_right hp.not_ge]
    exact mul_le_mul_of_nonneg_right dom (Real.sqrt_nonneg _)
  refine ⟨gs,max_le u.1 (by rw [lower_eq]; exact u.2.1),by rw [lower_eq]; exact v.2.1,
    nn,le,?_,?_⟩
  · rw [big,show 1+(2*Y i j-1)=2*p by unfold p; ring]
    exact side.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) pos.le)
  apply le_trans (pow_le_pow_left₀ nn side 2)
  rw [mul_pow,Real.sq_sqrt (by positivity),small,show 1+(2*Y i j-1)=2*p by unfold p; ring]
  change k.demand p ^ 2 * _ ≤ k.demand p ^ 2 / _ * _
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left _ _)
    (by positivity)) (sq_nonneg _)

end
end ErdosFaudreeOrdmanRectangle.Five.High
