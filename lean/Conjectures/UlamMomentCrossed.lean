import Conjectures.UlamMomentTwoMatch
import Conjectures.UlamMomentRestrict

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {p : Pattern r} {u v γ : ℝ} {M L : Link n}

def combine (w : Fin r → ↥M) (i j : Fin r) := ((w i).val.1,(w j).val.2)

theorem combine_prob (m : Limits M u v) {i j : Fin r} (ne : i ≠ j) (L : Link n) :
    prob (fun w : Fin r → ↥M => combine w i j ∈ L) ≤ (L.card:ℝ)*v^2 := by
  have _ := m.live.to_subtype
  let E (e : Fin n × Fin n) (w : Fin r → ↥M) := (w i).val.1 = e.1 ∧ (w j).val.2 = e.2
  have one (e) : prob (E e) ≤ v^2 := by
    rw [show prob (E e) = _ from Embed.prob_two i j ne
      (fun w : ↥M => w.val.1 = e.1) (fun w => w.val.2 = e.2),sq]
    exact mul_le_mul (m.prob_left _) (m.prob_right _) (prob_nonneg _) m.vpos
  refine (prob_mono (F:=fun w => ∃ e ∈ L, E e w)
    (fun w t => ⟨combine w i j,t,rfl,rfl⟩)).trans ((prob_exists L E).trans ?_)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=L) (fun e _ => one e)

theorem crossed_probability (m : Limits M u v) (h : Proper p)
    (cheap : (L.card:ℝ)*v^2 ≤ γ^3) (lo : 0 ≤ γ) (hi : γ ≤ 1) :
    prob (fun w : Fin r → ↥M => ∀ j, crossed p j →
      combine w (firstTag p j) (lastTag p j) ∈ L) ≤ γ^crosses p := by
  have _ := m.live.to_subtype
  obtain ⟨J,sub,d,c⟩ := crossed_subset h (univ.filter (crossed p))
    (fun _ e => (mem_filter.mp e).2)
  let E (j : Fin r) (w : Fin r → ↥M) := combine w (firstTag p j) (lastTag p j) ∈ L
  have rd (j) (_ : j ∈ J) : Reads (used p j) (E j) := by
    intro a b e
    unfold E combine
    rw [e (firstTag p j) (by simp [used]),e (lastTag p j) (by simp [used])]
  refine (prob_mono (F:=fun w => ∀ j ∈ J, E j w)
    (fun _ g _ z => g _ (mem_filter.mp (sub z)).2)).trans ?_
  rw [prob_all_indep J (used p) E rd d]
  have bound (j) (z : j ∈ J) : prob (E j) ≤ γ^3 :=
    (combine_prob m (tags (mem_filter.mp (sub z)).2).1 L).trans cheap
  refine (prod_le_prod₀ (fun _ _ => prob_nonneg _) bound).trans ?_
  rw [prod_const,← pow_mul]
  exact pow_le_pow_of_le_one lo hi c

theorem corr_cross (m : Limits M u v) (a : Limits L u v) (h : Proper p)
    (cheap : (L.card:ℝ)*v^2 ≤ γ^3) (lo : 0 ≤ γ) (hi : γ ≤ 1) :
    corr M L p ≤ weight u v u p * γ^crosses p := by
  refine (corr_event a p (fun w : Fin r → ↥M => ∀ j, crossed p j →
    combine w (firstTag p j) (lastTag p j) ∈ L) ?_).trans
    (mul_le_mul_of_nonneg_left (crossed_probability m h cheap lo hi) (limits_weight_nn m _))
  exact fun w z e j b => required_edge e (tags b).2

end
end Ulam.Moment
