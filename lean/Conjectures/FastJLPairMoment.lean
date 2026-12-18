import Conjectures.FastJLCosh

/-! Uniform exponential-square integrability for all fixed pairs of unit vectors. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {B p : ℕ} {M q : ℝ} {x y : V I}

def radius (B : ℕ) (M q : ℝ) := (limit B M q)^2 * B

theorem radius_ge (hB : 1 < B) (hM : 0 < M) (q : ℝ) : 1 ≤ radius B M q := by
  have h₁ : 1 ≤ limit B M q := by
    have hv := var_pos (show 0 < 2*slack B M from mul_pos (by norm_num) (slack_pos hB hM)) (2*q)
    rw [limit,threshold]
    nlinarith [sq_nonneg (2*slack B M)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) (by exact_mod_cast hB.le)

theorem ip_unit (hx : len x ≤ 1) (hy : len y ≤ 1) : |ip x y| ≤ 1 :=
  (cs _ _).trans ((mul_le_of_le_one_right (len_nn x) hy).trans hx)

theorem scalar_square (hB : 1 < B) (hM : 0 < M) (hq : 0 < q)
    (hr : ratio B (2*q) ≤ 1/2) (hI : Fintype.card I = B^p) {Q : Rotation I}
    (h : Profile B p M q Q) (hx : len x ≤ 1) (hy : len y ≤ 1) :
    avg (fun w => exp (ip y ((triple Q w).act x)^2 /
      (radius B M q / ↑(B^p:ℕ)))) ≤ 84 := by
  have hn : 0 < B^p := pow_pos (by omega) _
  have h₁ := radius_ge hB hM q
  have hs : 0 < radius B M q / ↑(B^p:ℕ) :=
    div_pos (by linarith) (by positivity)
  refine exp_moment (n:=B^p) ?_ ?_
  · intro w
    have hm := ip_unit hy (show len ((triple Q w).act x) ≤ 1 by simpa using hx)
    rw [div_le_iff₀ hs]
    rw [← sq_abs]
    calc
      _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ ≤ radius B M q := by simpa using h₁
      _ = ↑(B^p:ℕ) * (radius B M q / ↑(B^p:ℕ)) := (mul_div_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs.le
  intro j hj hle
  have ht := triple_tail hB hM hq hr hI h hx hy hj hle
  refine le_trans (avg_mono ?_) ht
  intro w
  refine hit_mono fun he hh => (not_lt_of_ge ?_) he
  rw [div_le_iff₀ hs,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq ?_
  rw [mul_pow,sq_sqrt (by positivity),radius]
  ring

end
end FastJL
