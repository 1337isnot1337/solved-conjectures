import Conjectures.CliqueFreePackingSharpLaw

/-! The update coordinate is either unchanged, marked and erased,
or marked with a positive dyadic multiplier. Keep the mark even when
the multiplier is zero. -/

namespace CliqueFreePacking.Sharp
open Finset Drift
noncomputable section

structure Multiplier (S : Type) [Fintype S] (R p α β ε U : ℝ) where
  prob : S → ℝ
  value : S → ℝ
  mark : S → ℝ
  psi : ℝ → ℝ
  cap : ℝ → S → ℝ
  nn : ∀ s, 0 ≤ prob s
  total : ∑ s, prob s = 1
  bounds : ∀ s, 0 ≤ value s ∧ value s ≤ U
  marks : ∀ s, mark s = 0 ∨ mark s = 1
  steady : ∀ s, mark s = 0 → value s = 1
  first : mean prob value = 1
  update : mean prob (fun s => value s * mark s) = β
  second : mean prob (fun s => (value s)^2) ≤ 2
  losses : ∀ h, 0 ≤ psi h ∧ psi h ≤ 1
  heavy : ∀ h, p ≤ h → psi h = 1
  pass : ∀ h, 0 ≤ h → h ≤ R →
    mean prob (fun s => value s * gate R h (value s)) = 1-β*psi h
  fail : ∀ h, 0 ≤ h → h ≤ R →
    mean prob (fun s => 1-gate R h (value s)) ≤ β*h/R*(α*psi h+ε)
  dominates : ∀ h, 0 ≤ h → h ≤ R → ∀ s, h*value s ≤ R → value s ≤ cap h s
  cap_mean : ∀ h, 0 ≤ h → h ≤ R → mean prob (cap h) ≤ 1
  spread : ∀ h, 0 ≤ h → h ≤ R →
    h^2 * mean prob (fun s => (cap h s-1)^2) ≤ 10*β*R*h*(α*psi h+ε)

namespace Dyadic

abbrev State (m : ℕ) := Option (Draw m)

def mix (α β L : ℝ) (m : ℕ) : State m → ℝ
  | none => 1-β
  | some i => β*prob α L m i

def mult (L : ℝ) (m : ℕ) : State m → ℝ
  | none => 1
  | some i => value L m i

def mark {m : ℕ} : State m → ℝ
  | none => 0
  | some _ => 1

variable {α β L U ε R : ℝ} {m : ℕ}

theorem mix_eq (α β L : ℝ) (m : ℕ) (f : State m → ℝ) :
    mean (mix α β L m) f = (1-β)*f none + β*mean (prob α L m) (fun i => f (some i)) := by
  rw [mean,Fintype.sum_option]
  simp only [mix,mean,mul_sum,mul_assoc]

theorem mix_sum (α β L : ℝ) (m : ℕ) : ∑ s, mix α β L m s = 1 := by
  rw [Fintype.sum_option]
  simp only [mix,← mul_sum,prob_sum]
  ring

theorem mix_nn (a : Cutoff α L U ε m) (hb : 0 ≤ β) (hs : β ≤ 1) (s : State m) :
    0 ≤ mix α β L m s := by
  cases s with
  | none => exact sub_nonneg.mpr hs
  | some i => exact mul_nonneg hb (prob_nn a i)

theorem high_one (a : Cutoff α L U ε m) : 1 ≤ U :=
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) a.low).trans a.high

theorem mult_bounds (a : Cutoff α L U ε m) (s : State m) :
    0 ≤ mult L m s ∧ mult L m s ≤ U := by
  cases s with
  | none => exact ⟨zero_le_one,high_one a⟩
  | some i => exact value_bounds a i

theorem first (a : Cutoff α L U ε m) (β : ℝ) :
    mean (mix α β L m) (mult L m) = 1 := by
  rw [mix_eq]
  simp only [mult,mean_eq a]
  ring

theorem update (a : Cutoff α L U ε m) (β : ℝ) :
    mean (mix α β L m) (fun s => mult L m s * mark s) = β := by
  rw [mix_eq]
  simp only [mult,mark,mul_zero,mul_one,zero_add,mean_eq a]

theorem second (a : Cutoff α L U ε m) (hb : 0 ≤ β) (hu : β*U ≤ 1) :
    mean (mix α β L m) (fun s => (mult L m s)^2) ≤ 2 := by
  have h : mean (prob α L m) (fun i => (value L m i)^2) ≤ U := by
    apply le_trans _ (le_of_eq (show U*mean (prob α L m) (value L m) = U by rw [mean_eq a,mul_one]))
    rw [mean,mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm U]
    exact mul_le_mul_of_nonneg_left (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (value_bounds a i).2 (value_bounds a i).1) (prob_nn a i)
  rw [mix_eq]
  simp only [mult,one_pow]
  linarith only [mul_le_mul_of_nonneg_left h hb,hu,hb]

theorem pass (a : Cutoff α L U ε m) (β h : ℝ) (hh : h ≤ R) :
    mean (mix α β L m) (fun s => mult L m s * gate R h (mult L m s)) =
      1-β*psi α L R m h := by
  have he : mean (mix α β L m) (fun s => mult L m s * (1-gate R h (mult L m s))) =
      β*psi α L R m h := by
    rw [mix_eq]
    have hz : gate R h 1 = 1 := by simp [gate,hh]
    simp only [mult,hz,sub_self,mul_zero,zero_add,cost_eq a]
  simp only [mean,mul_sub,mul_one,sum_sub_distrib] at he
  change (∑ s, mix α β L m s * (mult L m s * gate R h (mult L m s))) = _
  have hx := first a β
  unfold mean at hx
  linarith only [he,hx]

theorem fail (a : Cutoff α L U ε m) (hb : 0 ≤ β) (hr : 0 < R)
    {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ R) :
    mean (mix α β L m) (fun s => 1-gate R h (mult L m s)) ≤
      β*h/R*(α*psi α L R m h+ε) := by
  rw [mix_eq]
  have hz : gate R h 1 = 1 := by simp [gate,hh]
  simp only [mult,hz,sub_self,mul_zero,zero_add,lost_eq _ _ _ hr]
  have ht := (estimates a.alpha a.small (zero_lt_one.trans_le a.low) h0 hr m).1
  have hu := ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right a.atom _) h0)
  rw [mul_div_assoc,mul_assoc β,show h/R*(α*psi α L R m h+ε) = h*(α*psi α L R m h+ε)/R by ring]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hu)) hb

end Dyadic
end
end CliqueFreePacking.Sharp
