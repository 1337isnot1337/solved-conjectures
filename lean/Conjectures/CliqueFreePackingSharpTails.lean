import Conjectures.CliqueFreePackingSharpCutoff

/-! Exact tail estimates for the finite size-biased law. The terminal
atom is included among the surviving multipliers when the test is tight.
An extra αL in the induction pays for the next lower level. -/

namespace CliqueFreePacking.Sharp.Dyadic
open Finset
noncomputable section

def weight (α : ℝ) : (m : ℕ) → Fin (m+1) → ℝ
  | 0 => fun _ => 1
  | m+1 => Fin.cases (α/4) (fun j => (1-α/4)*weight α m j)

def amount (L : ℝ) : (m : ℕ) → Fin (m+1) → ℝ
  | 0 => fun _ => 2*L
  | m+1 => Fin.cases (2*L) (amount (2*L) m)

def avg (α L : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  ∑ j, weight α m j * f (amount L m j)

theorem base (α L : ℝ) (f : ℝ → ℝ) : avg α L 0 f = f (2*L) := by
  simp [avg,weight,amount]

theorem step (α L : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    avg α L (m+1) f = (α/4)*f (2*L)+(1-α/4)*avg α (2*L) m f := by
  rw [avg,Fin.sum_univ_succ]
  simp only [avg,weight,amount,Fin.cases_zero,Fin.cases_succ,mul_sum,mul_assoc]

variable {α L R h : ℝ} {m : ℕ}

theorem weight_nn (ha : 0 < α) (hs : α < 1/10) (m : ℕ) (i : Fin (m+1)) :
    0 ≤ weight α m i := by
  induction m with
  | zero => exact zero_le_one
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [weight]; positivity
    simp only [weight,Fin.cases_succ]
    exact mul_nonneg (by linarith) (ih j)

theorem amount_bounds (hL : 0 < L) (m : ℕ) (i : Fin (m+1)) :
    2*L ≤ amount L m i ∧ amount L m i ≤ 2^(m+1)*L := by
  induction m generalizing L with
  | zero => simp [amount]
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [amount,Fin.cases_zero]
      exact ⟨le_rfl,mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega)) hL.le⟩
    obtain ⟨hl,hu⟩ := ih (show 0 < 2*L by positivity) j
    simp only [amount,Fin.cases_succ]
    exact ⟨by linarith,hu.trans_eq (by rw [pow_succ _ (m+1)]; ring)⟩

theorem weight_sum (α : ℝ) (m : ℕ) : ∑ i, weight α m i = 1 := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [weight,Fin.cases_zero,Fin.cases_succ,← mul_sum,ih]
    ring

def psi (α L R : ℝ) (m : ℕ) (h : ℝ) :=
  avg α L m fun x => if R < h*x then 1 else 0

def tail (α L R : ℝ) (m : ℕ) (h : ℝ) :=
  avg α L m fun x => if R < h*x then x⁻¹ else 0

def survive (α L R : ℝ) (m : ℕ) (h : ℝ) :=
  avg α L m fun x => if h*x ≤ R then x else 0

theorem psi_bounds (ha : 0 < α) (hs : α < 1/10) (L R : ℝ) (m : ℕ) (h : ℝ) :
    0 ≤ psi α L R m h ∧ psi α L R m h ≤ 1 := by
  dsimp only [psi,avg]
  constructor
  · refine sum_nonneg fun j _ => mul_nonneg (weight_nn ha hs m j) ?_
    split <;> norm_num
  apply le_trans _ (weight_sum α m).le
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (weight_nn ha hs m j) ?_
  split <;> norm_num

theorem full (ha : 0 < α) (hs : α < 1/10) (hL : 0 < L) (hh : 0 ≤ h)
    (hc : R < h*(2*L)) (m : ℕ) :
    psi α L R m h = 1 ∧ survive α L R m h = 0 ∧
      2*L*tail α L R m h ≤ α+(1-α/4)^m := by
  induction m generalizing L with
  | zero =>
    simp only [psi,survive,tail,base,hc,not_le.mpr hc,ite_true,ite_false,pow_zero,
      mul_inv_cancel₀ (by positivity : 2*L ≠ 0)]
    exact ⟨trivial,trivial,by linarith⟩
  | succ m ih =>
    have hf : R < h*(2*(2*L)) := hc.trans_le (mul_le_mul_of_nonneg_left (by linarith) hh)
    obtain ⟨hp,hz,ht⟩ := ih (by positivity : 0 < 2*L) hf
    unfold psi survive tail at *
    rw [step,step,step]
    simp only [hc,not_le.mpr hc,ite_true,ite_false,hp,hz,mul_zero,mul_one,add_zero]
    refine ⟨by ring,trivial,?_⟩
    have hq : 0 < 1-α/4 := by linarith
    have he : 2*L*(α/4*(2*L)⁻¹) = α/4 := by field_simp
    rw [mul_add,he,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ht hq.le,
      mul_nonneg hq.le (pow_nonneg hq.le m),sq_nonneg α,ha]

theorem estimates (ha : 0 < α) (hs : α < 1/10) (hL : 0 < L) (hh : 0 ≤ h)
    (hr : 0 < R) (m : ℕ) :
    R*tail α L R m h ≤ h*(α*psi α L R m h + (1-α/4)^m) ∧
    (h*L ≤ R → h*L ≤ R*(psi α L R m h+(1-α/4)^m) ∧
      h*(survive α L R m h+α*L) ≤ R*(2*α*psi α L R m h+4*(1-α/4)^m)) := by
  have hq : 0 < 1-α/4 := by linarith
  have high (m : ℕ) (L : ℝ) (hL : 0 < L) (hc : R < h*(2*L)) :
      R*tail α L R m h ≤ h*(α*psi α L R m h + (1-α/4)^m) ∧
      (h*L ≤ R → h*L ≤ R*(psi α L R m h+(1-α/4)^m) ∧
        h*(survive α L R m h+α*L) ≤ R*(2*α*psi α L R m h+4*(1-α/4)^m)) := by
    obtain ⟨hp,hz,ht⟩ := full ha hs hL hh hc m
    rw [hp,hz,mul_one,mul_one,zero_add]
    have he := mul_nonneg hr.le (pow_nonneg hq.le m)
    constructor
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
      linarith only [mul_le_mul_of_nonneg_left ht hr.le,
        mul_le_mul_of_nonneg_right hc.le (show 0 ≤ α+(1-α/4)^m by positivity)]
    intro hu
    constructor
    · linarith only [hu,he]
    linarith only [mul_le_mul_of_nonneg_right hu ha.le,he,mul_pos hr ha]
  induction m generalizing L with
  | zero =>
    by_cases hc : R < h*(2*L)
    · exact high _ L hL hc
    have hv := le_of_not_gt hc
    simp only [tail,psi,survive,base,hc,hv,ite_false,ite_true,pow_zero]
    constructor
    · linarith only [hh]
    intro h'
    have hb := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ h*L by positivity)
    exact ⟨by linarith,by linarith only [hv,hr,hb]⟩
  | succ m ih =>
    by_cases hc : R < h*(2*L)
    · exact high _ L hL hc
    have hv := le_of_not_gt hc
    obtain ⟨hp,hd⟩ := ih (show 0 < 2*L by positivity)
    obtain ⟨hl,ht⟩ := hd hv
    unfold tail psi survive at *
    simp only [step,hc,hv,ite_false,ite_true,mul_zero,zero_add,pow_succ]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hp hq.le]
    intro _
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl hq.le,
        mul_nonneg (show 0 ≤ h*L by positivity) (show 0 ≤ 1-α/2 by linarith)]
    linarith only [mul_le_mul_of_nonneg_left ht hq.le,
      mul_nonneg (show 0 ≤ h*L*α by positivity) (show 0 ≤ 1-α by linarith)]

end
end CliqueFreePacking.Sharp.Dyadic
