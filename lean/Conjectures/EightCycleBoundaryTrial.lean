import Conjectures.EightCycleBoundaryChoices

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type}

abbrev Block (A B : Type) (t : ℕ) := A → B → Fin ((t^64)^2)

def rows (C t : ℕ) (u : Block A B t) (a : A) (b : B) := (u a b).val < C

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {C t : ℕ}

theorem row_prob (C t : ℕ) (E : (A → B → Prop) → Prop) :
    prob (fun w : A × B → Fin ((t^64)^2) => E (draw C t w)) =
      prob (fun u : Block A B t => E (rows C t u)) :=
  prob_equiv (Equiv.curry A B _) (fun u => E (rows C t u))

def twice (C t : ℕ) (U V : Finset B) (v : B → Fin ((t^64)^2)) :=
  ∃ i ∈ U, ∃ j ∈ V, i ≠ j ∧ (v i).val < C ∧ (v j).val < C

theorem prob_twice [NeZero t] (hc : C ≤ (t^64)^2) (U V : Finset B) :
    prob (twice C t U V) ≤ U.card * (V.card * ((C:ℝ)/((t:ℝ)^64)^2)^2) := by
  unfold twice
  refine union_le (le_refl U.card) (by positivity) ?_
  intro i _
  refine union_le (le_refl V.card) (by positivity) ?_
  intro j _
  by_cases h : i = j
  · simp only [h,ne_eq,not_true_eq_false,false_and,prob,ite_false,avg_const]
    positivity
  let E (x : Fin ((t^64)^2)) := x.val < C
  have e := prob_all ({i,j} : Finset B) (fun _ => E)
  rw [prod_insert (by simpa using h),prod_singleton,← sq,show prob E = _ from atom hc] at e
  refine (prob_mono ?_).trans e.le
  intro w hw
  simpa [E] using hw.2

theorem hits_fixed [NeZero t] (ha : Fintype.card A = t^192) (hc : C ≤ (t^64)^2)
    (U V : Finset B) {m b : ℕ} (hb : 0 < b)
    (budget : 3*t^192*U.card*V.card*C^2*b ≤ m*t^256) :
    prob (fun u : Block A B t => m <
      (univ.filter fun i => twice C t U V (u i)).card) ≤ (1/(b:ℝ))^m := by
  refine upper (by positivity) univ (twice C t U V) ?_
  rw [card_univ,ha]
  have h₀ : (0:ℝ) < t := by exact_mod_cast NeZero.pos t
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prob_twice hc U V) (by positivity))
    (by positivity)) ?_
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),← pow_mul,← pow_mul]
  have e : 3*(t:ℝ)^192*U.card*V.card*C^2*b ≤ m*(t:ℝ)^256 := by exact_mod_cast budget
  rw [Nat.cast_pow,show 64*(2*2) = 256 by rfl]
  linarith only [e]

end
end EightCycle.Boundary.Random
