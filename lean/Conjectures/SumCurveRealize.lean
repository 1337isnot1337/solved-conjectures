import Conjectures.SumCurveSize

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

def overhead (Q : ℕ) := 1+2/(Q:ℝ)

def kept (n Q : ℕ) (w : ℕ → ℝ) :=
  2*(n:ℝ) - (2*n - score n w)*(overhead Q)^2 - (errors Q:ℝ)

def Built (n Q : ℕ) (w : ℕ → ℝ) (a : ℝ) (x : ℕ) :=
  ∃ A, Inside ((n+6)*x^2) A ∧ (A.card:ℝ) ≤ overhead Q*a*x ∧
    kept n Q w * (x:ℝ)^2 ≤ (sums A).card

theorem overhead_limit : Tendsto overhead atTop (𝓝 1) := small 2

theorem per_tag (hq : 0 < Q) (h : Q*t*m ≤ (Q+2)*x) :
    (t:ℝ)*m ≤ overhead Q*x := by
  have hl : (Q:ℝ)*t*m ≤ (Q+2:ℝ)*x := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Q:ℝ))
  rw [overhead,← mul_assoc,← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  exact hl

variable {R H : ℕ}

theorem Realization.bound (hl : Realization n t Q x R H) (hq : 0 < Q)
    (ha : 0 ≤ a) (hr : (R:ℝ) ≤ a*t) (hh : (H:ℝ) ≤ (2*n-score n w)*(t:ℝ)^2) :
    Built n Q w a x := by
  obtain ⟨A,l,hi,hc,hA,hu⟩ := hl
  have hv := per_tag hq hc
  refine ⟨A,hi,?_,?_⟩
  · calc
      (A.card:ℝ) ≤ R*(l:ℝ) := by exact_mod_cast hA
      _ ≤ a*t*l := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = a*(t*l) := mul_assoc _ _ _
      _ ≤ a*(overhead Q*x) := mul_le_mul_of_nonneg_left hv ha
      _ = _ := by ring
  have hs : (H:ℝ)*l^2 ≤ (2*n-score n w)*(overhead Q)^2*x^2 := by
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg (l:ℝ))).trans
    rw [mul_assoc,← mul_pow,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
      (sub_nonneg.mpr (score_upper _ _))
  have h' : (2:ℝ)*n*x^2 ≤ (sums A).card+(H:ℝ)*l^2+errors Q*(x:ℝ)^2 := by
    exact_mod_cast hu
  unfold kept
  linarith

theorem Profile.construction (h : Profile n w) (hd : Dirichlet) (hn : 0 < n)
    (hq : 0 < Q) (ha : total n w < a) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop, Built n Q w a (scale D d v) := by
  obtain ⟨z,hz,hr,hc⟩ := h.resources ha Q
  have ht : 0 < (Q+1)*z := mul_pos (Nat.succ_pos Q) hz
  have hp : 0 ≤ a := le_trans (sum_nonneg fun _ _ => h.pos _) ha.le
  obtain ⟨D,d,hD,hδ,hu⟩ := realize_seq (mark (n:=n) w ((Q+1)*z)) hd hn hq
    (fun a => a.1.isLt) ht (mul_pos hq hz) (by ring) hc
  exact ⟨D,d,hD,hδ,hu.mono fun _ hv => hv.bound hq hp hr (h.shortage_bound _)⟩

end
end SumCurve
