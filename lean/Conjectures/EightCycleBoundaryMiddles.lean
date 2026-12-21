import Conjectures.EightCycleBoundaryMiddleProb

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {C t D K : ℕ}

theorem middle_probability (ha : Fintype.card A = t^192) (ht : 400 ≤ t)
    (hc : C ≤ t) (hk : 8*D^2*C^2 ≤ K) (hp : 1 ≤ K) :
    prob (fun w : A × B → Fin ((t^64)^2) =>
      Degrees (draw C t w) t D ∧ ¬Middles (draw C t w) t K) ≤ 1/32 := by
  let event (x y : A) (u : Block A B t) :=
    Degrees (rows C t u) t D ∧ K*t^64 < (univ.filter (middle (rows C t u) x y)).card
  have count : (univ : Finset A).card ≤ t^192 := by rw [card_univ,ha]
  rw [row_prob C t (fun R => Degrees R t D ∧ ¬Middles R t K)]
  have all (x : A) (_ : x ∈ univ) :
      prob (fun u => ∃ y ∈ univ, event x y u) ≤ (↑(t^192:ℕ):ℝ) * (1/2:ℝ)^(K*t^64) :=
    union_le count (by positivity) fun y _ => one_middle ha ht hc hk x y
  refine (prob_mono ?_).trans ((union_le count (by positivity)
    (E:=fun x u => ∃ y ∈ univ, event x y u) all).trans
    (endpoint_cost ht (Nat.le_mul_of_pos_left _ hp)))
  intro u h
  obtain ⟨deg,bad⟩ := h
  unfold Middles at bad
  push Not at bad
  obtain ⟨x,y,_,he⟩ := bad
  exact ⟨x,mem_univ _,y,mem_univ _,deg,he⟩

end
end EightCycle.Boundary.Random
