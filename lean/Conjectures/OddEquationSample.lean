import Conjectures.OddEquationBounds
import Conjectures.OddEquationCounts
import Conjectures.OddEquationUniform
import Conjectures.OddEquationExpansion

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

variable (θ : B → ℝ) (hq : RationalVec θ) (hb : (∑ u, |P.perturb θ u|) ≤ 1)

def steps (P : Design E) (θ : B → ℝ) (hq : RationalVec θ)
    (hb : (∑ u, |P.perturb θ u|) ≤ 1) : Steps where
  J := P.Site
  finite := inferInstance
  z := P.location
  h := P.perturb θ
  unit := P.location_in
  endpoints := P.location_Q
  heights u := (P.jump_Q hq u).sub (P.jump_Q (θ:=0) (fun _ => Q.zero) u)
  mean := by simp only [mul_sub,mul_one,sum_sub_distrib,P.perturb_sum,P.perturb_first,sub_zero]
  norm := hb

theorem plus_eq (t : ℝ) (n : ℕ) :
    (P.steps θ hq hb).plus t n = eval P.location (P.jump (fun b => t*θ b)) n := by
  funext j
  rw [Steps.plus,Steps.sample_eq,P.eval_scale]
  rfl

def scaled (θ : B → ℝ) (t : ℝ) (b : B) := t*θ b

theorem rates (b : B) (hθ : ∀ b, |θ b| ≤ 1) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ ∀ n, 1 ≤ n →
      Err n C ((E b).density n) (L*P.total 0 b) ∧
      ∀ t : ℝ, |t| ≤ 1 → Err n C (count (E b).a ((P.steps θ hq hb).plus t n) / (n:ℝ)^(E b).d)
        (L*P.total (scaled θ t) b) := by
  obtain ⟨M,hM,⟨p⟩⟩ := common_step (E b).nz
  obtain ⟨C,hC,h⟩ := uniform_lead p hM (E b).size (by have := (E b).lower;omega) P.location_in
  refine ⟨factor p (E b).d * P.norm b,C,mul_pos (factor_pos p hM _) (P.norm_pos b),
    hC,fun n hn => ⟨?_,fun t ht => ?_⟩⟩
  · have hu := h _ (P.jump_sum 0) (P.jump_le fun _ => by simp) n hn
    rw [P.expansion,← mul_assoc,show eval P.location (P.jump 0) n = fun _ => 1 from
      funext P.eval_zero] at hu
    exact hu
  · have ht' (c : B) : |scaled θ t c| ≤ 1 := by
      rw [scaled,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hθ c)
    have hu := h _ (P.jump_sum (scaled θ t)) (P.jump_le ht') n hn
    rw [P.expansion,← mul_assoc] at hu
    rw [P.plus_eq]
    exact hu

theorem pair_rate (b : B) (hθ : ∀ b, |θ b| ≤ 1) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ (∀ n, 1 ≤ n → Err n C ((E b).density n) (L*P.total 0 b)) ∧
      ∀ n, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        Err n (C+C) ((E b).pair (P.steps θ hq hb) t n)
          (2*L*(P.total 0 b - P.gain (scaled θ t) b)) := by
  obtain ⟨L,C,hL,hC,h⟩ := P.rates θ hq hb b hθ
  refine ⟨L,C,hL,hC,fun n hn => (h n hn).1,fun n hn t ht => ?_⟩
  have hu := ((h n hn).2 t ht).add ((h n hn).2 (-t) (by rwa [abs_neg]))
  rw [show scaled θ (-t) = -scaled θ t from funext fun i => neg_mul t (θ i),
    ← mul_add,P.total_pair,mul_left_comm,← mul_assoc] at hu
  exact hu

end
end OddEquation.Design
