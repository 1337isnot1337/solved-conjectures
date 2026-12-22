import Conjectures.EightCycleBoundaryChoices

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {C t : ℕ}

theorem small_mean (ht : 400 ≤ t) (hc : C ≤ t) (x y : ℕ) (hy : y ≤ t^68) :
    3*(x*y)*C*t^16 ≤ 64*(x+y)*(t^64)^2 := by
  have h₁ : y*C*t^16 ≤ (t^64)^2 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hy hc)).trans ?_
    rw [← pow_succ,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ = 3*x*(y*C*t^16) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) h₁

theorem sparse_probability (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hc : C ≤ t) :
    prob (fun w : A × B → Fin ((t^64)^2) => ¬ Sparse (draw C t w) t) ≤ 1/32 := by
  have hp : 0 < t := by omega
  let _ : NeZero t := ⟨hp.ne'⟩
  let E (U : Finset A) (V : Finset B) (w : A × B → Fin ((t^64)^2)) :=
    V.card ≤ t^68 ∧ 64*(U.card+V.card) <
      ((U ×ˢ V).filter fun p => draw C t w p.1 p.2).card
  refine (prob_mono ?_).trans (choices ha hb ht E ?_)
  · intro w hw
    unfold Sparse at hw
    push Not at hw
    exact hw
  intro x y
  by_cases cond : y ≤ t^68 ∧ 0 < x+y
  · refine ⟨(1/(t:ℝ)^16)^(64*(x+y)),by positivity,set_cost ht (by omega),?_⟩
    intro U V ux vy
    have mean : 3*((U ×ˢ V).card:ℝ) * prob (fun i : Fin ((t^64)^2) => i.val < C) *
        (t:ℝ)^16 ≤ (↑(64*(x+y):ℕ):ℝ) := by
      rw [card_product,ux,vy,atom (room hp hc),← mul_div_assoc,div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      exact_mod_cast small_mean ht hc x y cond.1
    refine (prob_mono ?_).trans (upper (by positivity) (U ×ˢ V) _ mean)
    intro w hw
    have eq : ((U ×ˢ V).filter fun p => draw C t w p.1 p.2) =
        ((U ×ˢ V).filter fun p => (w p).val < C) := by
      exact filter_congr fun _ _ => Iff.rfl
    rw [← eq,← ux,← vy]
    exact hw.2
  refine ⟨0,le_rfl,by simp,?_⟩
  intro U V ux vy
  have bad (w : A × B → Fin ((t^64)^2)) : ¬ E U V w := by
    rintro ⟨hy,h⟩
    have bound := card_le_card (filter_subset (fun p => draw C t w p.1 p.2) (U ×ˢ V))
    rw [card_product] at bound
    have h₀ : U.card = 0 := by omega
    rw [h₀,zero_mul] at bound
    omega
  simp [prob,bad,avg_const]

end
end EightCycle.Boundary.Random
