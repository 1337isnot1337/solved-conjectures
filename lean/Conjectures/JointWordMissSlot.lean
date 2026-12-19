import Conjectures.JointWordWeightLinear

/-! Compute the probability of missing a specified slot.
The first draw can designate the slot for subsequent probes. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

theorem miss_once (hx : GoodMass x) (i : ℕ) :
    (weightMean x fun j => ticket (j ≠ i)) = 1 - x i := by
  apply HasSum.tsum_eq
  refine (hx.2.sub (hasSum_ite_eq i (x i))).congr_fun fun j => ?_
  by_cases hj : j = i <;> simp [ticket,hj]

theorem miss_prob (hx : GoodMass x) (i : ℕ) (n : ℕ) :
    (sampleMean x fun r : Fin n → ℕ => ticket (∀ j, r j ≠ i)) = (1 - x i) ^ n := by
  induction n with
  | zero =>
    simp only [sampleMean,IsEmpty.forall_iff,show ticket True = 1 by simp [ticket],
      weight_const (sample_weight hx _),pow_zero]
  | succ n ih =>
    rw [take_first hx (M := 1) (fun _ => ticket_abs _)]
    trans weightMean x (fun j => ticket (j ≠ i) * (1 - x i)^n)
    · refine congrArg (weightMean x) (funext fun j => ?_)
      by_cases hj : j = i
      · simp only [Fin.forall_fin_succ,Fin.cons_zero,hj,ne_eq,not_true_eq_false,false_and,
          show ticket False = 0 by simp [ticket],zero_mul,sampleMean,
          weight_const (sample_weight hx _)]
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,ne_eq,hj,not_false_eq_true,true_and,
        show ticket True = 1 by simp [ticket],one_mul]
      exact ih
    rw [pow_succ',← miss_once hx i]
    simp only [weightMean,← mul_assoc,tsum_mul_right]

def missTest (L : ℕ) (w : Reading (Fin (L+1)) m) := ticket (∀ j : Fin L, ¬ w.1 j.succ 0)

def rare (L : ℕ) (x : ℕ → ℝ) := weightMean x (fun i => (1 - x i) ^ L)

theorem draw_miss (L : ℕ) (hx : GoodMass x) (v : ℕ → ZMod m) :
    draw (missTest L) (x,v) = rare L x := by
  change sampleMean x (fun r => missTest L (recordDraw (x,v) r)) = _
  rw [take_first hx (H := fun r => missTest L (recordDraw (x,v) r)) (M := 1)
    (fun _ => ticket_abs _)]
  refine congrArg (weightMean x) (funext fun i => ?_)
  simp only [missTest,recordDraw,Fin.cons_zero,Fin.cons_succ]
  exact miss_prob hx i L

end
end FerayNonpower.Joint
