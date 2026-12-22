import Conjectures.Asides.Xkcd2529Subsample
import Conjectures.Asides.Xkcd2529Log

/-! # Conditional inputs and a lower bound from the diameter -/

namespace MarbleWalk.Quantitative
open Finset Filter
open scoped Classical
noncomputable section

def scale (n : ℕ) := Real.sqrt (Real.log n)
def stretch (a : ℝ) (n : ℕ) := Real.exp (a*scale n)

def CountInput (C : ℝ) : Prop := ∀ᶠ n : ℕ in atTop,
  logCount n - n*Real.log μ ≤ stretch C n

def SpreadInput (c : ℝ) : Prop := ∀ᶠ n : ℕ in atTop,
  chance n (fun w => (n:ℝ) / stretch c n < diameter w) ≤ Real.exp (-Real.sqrt n)

theorem scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp log_nat_top

theorem stretch_top {a : ℝ} (ha : 0 < a) : Tendsto (stretch a) atTop atTop :=
  Real.tendsto_exp_atTop.comp (scale_top.const_mul_atTop ha)

theorem stretch_pos (a : ℝ) (n : ℕ) : 0 < stretch a n := Real.exp_pos _

theorem excess_input {C : ℝ} (hc : 0 < C) (h : CountInput C) :
    ∀ᶠ n : ℕ in atTop, Excess n (stretch C n) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨i,_,hi⟩ := (range (m+1)).exists_max_image
    (fun j => logCount j - j * Real.log μ) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  filter_upwards [(stretch_top hc).eventually
    (eventually_ge_atTop (logCount i - i * Real.log μ)),eventually_gt_atTop (0:ℕ)] with n hn hp
  intro j hj
  by_cases hm' : m ≤ j
  · apply (hm j hm').trans
    unfold stretch scale
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hc.le
    by_cases hj' : j=0
    · simp [hj']
    exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (Nat.cast_le.mpr hj))
  exact (hi j (mem_range.mpr (by omega))).trans hn

theorem lower_bound {N k : ℕ} {x : ℝ} (hN : 0 < N) (hk : 0 < k)
    (hx : 0 < x) (hu : x ≤ (N*k:ℕ))
    (hd : chance (N*k) (fun w => ((N*k:ℕ):ℝ)/x < diameter w) ≤ 1/2) :
    x / (4*N) ≤ mean N k := by
  let n := N*k
  let P := fun w => (n:ℝ)/x < diameter w
  have hpos : 0 < (N:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have small (w : Path) (hw : SAW n w) (h : ¬P w) : x / (2*N) ≤ maximum N k w := by
    have he := not_lt.mp h
    rw [le_div_iff₀ hx] at he
    have hb : (k:ℝ) ≤ maximum N k w * ((diameter w:ℝ)+1) :=
      by exact_mod_cast (diameter_bounds hN hw).1
    change x ≤ (n:ℝ) at hu
    have hd' : ((diameter w:ℝ)+1)*x ≤ 2*n := by linarith
    apply le_of_mul_le_mul_right _ hk'
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right hb hx.le
    have h' := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) (maximum N k w))
    unfold n at h'
    push_cast at h'
    linarith
  have h : x/(2*N)*(1-chance n P) ≤ mean N k := by
    rw [mean,Nat.cast_sum,chance,mul_sub,mul_one,← mul_div_assoc,le_div_iff₀ (count_pos _),
      sub_mul,div_mul_cancel₀ _ (count_pos _).ne',volume,mul_sum]
    have ht : x/(2*N) * ((space n).card:ℝ) = ∑ _ ∈ space n, x/(2*N) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [ht,← sum_sub_distrib]
    refine sum_le_sum fun w hw => ?_
    by_cases hp : P w
    · rw [bit_true hp,mul_one,sub_self];exact Nat.cast_nonneg _
    rw [bit_false hp,mul_zero,sub_zero]
    exact small w (mem_space.mp hw) hp
  change chance n P ≤ _ at hd
  apply le_trans _ h
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-chance n P by linarith)
    (show 0 ≤ x*N by positivity)]

end
end MarbleWalk.Quantitative
