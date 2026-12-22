import Conjectures.EightCycleBoundaryTrial

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {C t D : ℕ}

theorem degree_probability (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hp : 1 ≤ C) (hc : C ≤ t) (hd : 8*C ≤ D) :
    prob (fun w : A × B → Fin ((t^64)^2) => ¬Degrees (draw C t w) t D) ≤ 1/32 := by
  let _ : NeZero t := ⟨by omega⟩
  have ht' : 0 < t := by omega
  let E (v : B → Fin ((t^64)^2)) := D*t^64 < (univ.filter fun b => (v b).val < C).card
  have one : prob E ≤ (1/2:ℝ)^(D*t^64) := by
    refine upper (A:=B) (m:=D*t^64) (b:=2) (by norm_num) univ (fun i : Fin ((t^64)^2) => i.val < C) ?_
    rw [card_univ,hb,atom (room ht' hc),← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact_mod_cast (show 3*t^192*C*2 ≤ D*t^64*(t^64)^2 from by
      rw [show 3*t^192*C*2 = (6*C)*t^64*(t^64)^2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  rw [row_prob C t (fun R => ¬Degrees R t D)]
  have count : (univ : Finset A).card ≤ t^192 := by rw [card_univ,ha]
  refine (prob_mono ?_).trans ((union_le count (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(D*t^64))
    (E := fun a (u : Block A B t) => E (u a)) (fun a _ => (prob_coord a E).le.trans one)).trans ?_)
  · intro u bad
    unfold Degrees at bad
    push Not at bad
    obtain ⟨a,ha⟩ := bad
    refine ⟨a,mem_univ _,?_⟩
    have eq : links (rows C t u) a = univ.filter fun b => (u a b).val < C :=
      filter_congr fun _ _ => Iff.rfl
    rw [eq] at ha
    exact ha
  · have h : (1:ℝ) ≤ (↑(t^192 : ℕ):ℝ) := by exact_mod_cast Nat.pow_pos ht'
    refine le_trans ?_ (endpoint_cost (m:=D*t^64) ht (Nat.le_mul_of_pos_left _ (by omega)))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h) (by positivity)

end
end EightCycle.Boundary.Random
