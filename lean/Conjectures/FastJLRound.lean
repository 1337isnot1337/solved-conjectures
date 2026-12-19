import Conjectures.FastJLWeight

/-! Rounding towards zero on the grid of mesh 1/(4√k). -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {I : Type} [Fintype I] {x : V I}

def readDigit {k : ℕ} : Digit k → ℝ
  | none => 0
  | some (a,n) => sgn a * (n.val/(4*√(k:ℝ)))

theorem round_digit (hk : 0 < k) (t L : ℝ) (ht : |t| ≤ 1) :
    ∃ z : Digit k, |readDigit z| ≤ |t| ∧ |t - readDigit z| ≤ 1/(4*√(k:ℝ)) ∧
      charge L z ≤ (if t = 0 then 0 else L) + 4*√(k:ℝ)*|t| := by
  by_cases hz : t = 0
  · subst t
    refine ⟨none,?_⟩
    simp [readDigit,charge]
  let q : ℝ := 4*√(k:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₂ : √(k:ℝ) ≤ k := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hb : q * |t| ≤ ↑(4*k : ℕ) := by
    push_cast
    exact (mul_le_of_le_one_right hq.le ht).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  let n : Fin (4*k+1) := ⟨⌊q*|t|⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
  have hl : (n.val:ℝ) ≤ q * |t| := Nat.floor_le (by positivity)
  have hu : q * |t| < (n.val:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (n.val:ℝ)/q ≤ |t| := (div_le_iff₀' hq).mpr hl
  have h₄ : |t| - (n.val:ℝ)/q ≤ 1/q := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀' hq]; linarith
  let a : Bool := decide (0 ≤ t)
  refine ⟨some (a,n),?_,?_,?_⟩
  · rw [readDigit,abs_mul,abs_sgn,one_mul,abs_of_nonneg (by positivity)]
    exact h₃
  · rw [readDigit]
    change |t - sgn a * (n.val/q)| ≤ 1/q
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at h₃ h₄
      simp only [sgn,a,decide_eq_true_eq,h,ite_true,one_mul,abs_of_nonneg (sub_nonneg.mpr h₃)]
      exact h₄
    rw [abs_of_neg (lt_of_not_ge h)] at h₃ h₄
    have ha : sgn a = -1 := by simp [a,h,sgn]
    rw [ha,abs_of_nonpos (by linarith)]
    linarith
  · rw [charge,ite_eq_right hz]
    exact add_le_add le_rfl hl

theorem mesh_en {s : Finset I} (hs : s.card ≤ k) (hx : On s x)
    (hk : 0 < k) (h : ∀ i, |x i| ≤ 1/(4*√(k:ℝ))) : len x ≤ 1/4 := by
  rw [len_le (by norm_num),← hx.part,part_en]
  calc
    _ ≤ ∑ _i ∈ s, (1/(4*√(k:ℝ)))^2 :=
      sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = s.card * (1/(4*√(k:ℝ)))^2 := by simp
    _ ≤ k * (1/(4*√(k:ℝ)))^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
    _ = _ := by rw [div_pow,mul_pow,sq_sqrt (by positivity)]; field_simp

theorem sum_fee {L : ℝ} (hL : 0 ≤ L) (hx : Ball k x) :
    (∑ i, ((if x i = 0 then 0 else L) + 4*√(k:ℝ)*|x i|)) ≤ k*(4+L) := by
  obtain ⟨s,hs,ho⟩ := hx.1
  rw [sum_add_distrib,← mul_sum]
  have h₁ : (∑ i, if x i = 0 then 0 else L) ≤ k*L := by
    have h₂ : (∑ i, if x i = 0 then 0 else L) ≤ ∑ i, if i ∈ s then L else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ s
      · rw [ite_eq_left h]; split <;> first | exact hL | exact le_rfl
      simp [h,ho i h]
    refine h₂.trans ?_
    simpa using mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ k by exact_mod_cast hs) hL
  have h₂ : l1 x ≤ √(k:ℝ) :=
    (l1_sparse hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2)
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq
    (by rw [mul_assoc,mul_self_sqrt (by positivity)]; ring)

end
end FastJL
