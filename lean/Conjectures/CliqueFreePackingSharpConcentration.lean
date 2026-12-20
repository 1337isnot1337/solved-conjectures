import Conjectures.CliqueFreePackingConcentration

/-! Joint finite law of independent group multipliers and proposal
flags. A group outcome records both its multiplier and its update bit. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {A I S : Type} {π : S → ℝ} {q : I → ℝ}

def groupLaw [Fintype A] (π : S → ℝ) (ω : A → S) := ∏ a, π (ω a)

def trialLaw [Fintype A] [Fintype I] (π : S → ℝ) (q : I → ℝ)
    (ω : (A → S) × (I → Bool)) := groupLaw π ω.1 * law q ω.2

theorem groupLaw_nonneg [Fintype A] (h0 : ∀ s, 0 ≤ π s) (ω : A → S) :
    0 ≤ groupLaw π ω := prod_nonneg fun _ _ => h0 _

theorem trialLaw_nonneg [Fintype A] [Fintype I] (h0 : ∀ s, 0 ≤ π s)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (ω : (A → S) × (I → Bool)) :
    0 ≤ trialLaw π q ω := mul_nonneg (groupLaw_nonneg h0 _) (law_nonneg hq hq' _)

variable [Fintype A] [DecidableEq A] [Fintype S]

theorem groupLaw_sum (h1 : ∑ s, π s = 1) :
    ∑ ω : A → S, groupLaw π ω = 1 := by
  unfold groupLaw
  rw [← Fintype.prod_sum (fun _ : A => π)]
  simp [h1]

theorem groupLaw_product (π : S → ℝ) (f : A → S → ℝ) :
    mean (groupLaw π) (fun ω => ∏ a, f a (ω a)) = ∏ a, mean π (f a) := by
  simp only [mean,groupLaw,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun a s => π s * f a s)).symm

theorem groupLaw_at (h1 : ∑ s, π s = 1) (a : A) (f : S → ℝ) :
    mean (groupLaw π) (fun ω => f (ω a)) = mean π f := by
  let g (i : A) (s : S) := if i = a then f s else 1
  have e (ω : A → S) : (∏ i, g i (ω i)) = f (ω a) := by simp [g]
  have e' (i : A) : mean π (g i) = if i = a then mean π f else 1 := by
    by_cases hi : i = a <;> simp [g,hi,mean,h1]
  simpa only [e,e',prod_ite_eq',mem_univ,ite_true] using groupLaw_product π g

variable [Fintype I] [DecidableEq I]

theorem trialLaw_sum (h1 : ∑ s, π s = 1) (q : I → ℝ) :
    ∑ ω : (A → S) × (I → Bool), trialLaw π q ω = 1 := by
  simp only [Fintype.sum_prod_type,trialLaw,← mul_sum,law_sum,mul_one,groupLaw_sum h1]

theorem trialLaw_mean (π : S → ℝ) (q : I → ℝ) (f : (A → S) × (I → Bool) → ℝ) :
    mean (trialLaw π q) f =
      mean (groupLaw π) (fun σ => mean (law q) (fun ω => f (σ,ω))) := by
  simp only [mean,Fintype.sum_prod_type,trialLaw,mul_sum,mul_assoc]

theorem trialLaw_mul (π : S → ℝ) (q : I → ℝ) (f : (A → S) → ℝ)
    (g : (I → Bool) → ℝ) :
    mean (trialLaw π q) (fun ω => f ω.1 * g ω.2) = mean (groupLaw π) f * mean (law q) g := by
  rw [trialLaw_mean]
  unfold mean
  simp_rw [mul_left_comm (law q _) (f _),← mul_sum,← mul_assoc,← sum_mul]

end
end CliqueFreePacking.Sharp
