import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Davies–Kang occupancy: the scalar estimate

Real-variable inequalities used in the comparison of squares (`SCALAR.md`).
-/

namespace DaviesKangOccupancy

open Real

/-- `log v ≤ (v - v⁻¹)/2` for `v ≥ 1` (from `s ≤ sinh s`). -/
theorem log_le_half_sub_inv {v : ℝ} (hv : 1 ≤ v) : log v ≤ (v - v⁻¹) / 2 := by
  have hv0 : 0 < v := by linarith
  have hs : 0 ≤ log v := log_nonneg hv
  have := (self_le_sinh_iff (x := log v)).2 hs
  rw [sinh_eq, exp_log hv0, exp_neg, exp_log hv0] at this
  exact this

/-- `2u/(2+u) ≤ log (1+u)` for `u > 0`. -/
theorem two_mul_div_le_log {u : ℝ} (hu : 0 < u) : 2 * u / (2 + u) ≤ log (1 + u) := by
  have hs := hasSum_log_one_add_inv (inv_pos.2 hu)
  rw [inv_inv] at hs
  have h0 := le_hasSum hs 0 (fun k _ => by positivity)
  have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * u⁻¹ + 1)) ^ (2 * 0 + 1)
      = 2 * u / (2 + u) := by
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one]
    field_simp
  linarith

/-- anchored lower bound: for `0 < x₀ ≤ x`, `log x ≥ log x₀ + 2(x-x₀)/(x+x₀)`. -/
theorem log_anchor {x₀ x : ℝ} (h0 : 0 < x₀) (hx : x₀ ≤ x) :
    log x₀ + 2 * (x - x₀) / (x + x₀) ≤ log x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; simp
  have hu : 0 < x / x₀ - 1 := by rw [sub_pos, one_lt_div h0]; exact h
  have := two_mul_div_le_log hu
  have e1 : 1 + (x / x₀ - 1) = x / x₀ := by ring
  rw [e1, log_div (by linarith) h0.ne'] at this
  have e2 : 2 * (x / x₀ - 1) / (2 + (x / x₀ - 1)) = 2 * (x - x₀) / (x + x₀) := by
    have hx0 : x₀ ≠ 0 := h0.ne'
    have e3 : 2 + (x / x₀ - 1) = (x + x₀) / x₀ := by field_simp; ring
    rw [e3, div_div_eq_mul_div]
    field_simp
  linarith

theorem log_two_gt : (0.6931 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9

/-- `log 3 < 1.1`. -/
theorem log_three_lt : log 3 < 1.1 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_gt_d9
  have h2 := quadratic_le_exp_of_nonneg (x := (0.1 : ℝ)) (by norm_num)
  have : exp (1.1 : ℝ) = exp 1 * exp 0.1 := by rw [← exp_add]; norm_num
  rw [this]
  nlinarith

/-- `ψ ≥ 1`, i.e. `y ≤ (1+y) log(1+y)`. -/
theorem psi_ge_one {y : ℝ} (hy : 0 < y) : 1 ≤ (1 + y) * log (1 + y) / y := by
  rw [le_div_iff₀ hy]
  have := one_sub_inv_le_log_of_pos (x := 1 + y) (by linarith)
  have e : (1 + y) * (1 - (1 + y)⁻¹) = y := by field_simp; ring
  nlinarith

/-- `(25/8) y ≤ (4+y) log(1+y)` for `y > 0`. -/
theorem log_mul_four_add {y : ℝ} (hy : 0 < y) : 25 / 8 * y ≤ (4 + y) * log (1 + y) := by
  rcases le_or_gt y 1 with h1 | h1
  · have := two_mul_div_le_log hy
    have e : 25 / 8 * y ≤ (4 + y) * (2 * y / (2 + y)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  rcases le_or_gt y 3 with h3 | h3
  · have := log_anchor (x₀ := 2) (x := 1 + y) (by norm_num) (by linarith)
    have hl := log_two_gt
    have e : 25 / 8 * y ≤ (4 + y) * (0.6931 + 2 * (1 + y - 2) / (1 + y + 2)) := by
      rw [show (0.6931 : ℝ) + 2 * (1 + y - 2) / (1 + y + 2)
        = (0.6931 * (y + 3) + 2 * (y - 1)) / (y + 3) by field_simp; ring]
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have : 0.6931 + 2 * (1 + y - 2) / (1 + y + 2) ≤ log (1 + y) := by linarith
    nlinarith
  · have := log_anchor (x₀ := 4) (x := 1 + y) (by norm_num) (by linarith)
    have hl := log_two_gt
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have e : 25 / 8 * y ≤ (4 + y) * (1.3862 + 2 * (1 + y - 4) / (1 + y + 4)) := by
      rw [show (1.3862 : ℝ) + 2 * (1 + y - 4) / (1 + y + 4)
        = (1.3862 * (y + 5) + 2 * (y - 3)) / (y + 5) by field_simp; ring]
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have : 1.3862 + 2 * (1 + y - 4) / (1 + y + 4) ≤ log (1 + y) := by linarith
    nlinarith

/-- `4ψ ≥ 3(1+ℓ) + 1/8`. -/
theorem four_psi {y : ℝ} (hy : 0 < y) :
    3 * (1 + log (1 + y)) + 1 / 8 ≤ 4 * ((1 + y) * log (1 + y) / y) := by
  have := log_mul_four_add hy
  rw [mul_div_assoc', le_div_iff₀ hy]
  nlinarith

/-- `log(1+y) ≤ y/√(1+y)`, in squared form. -/
theorem log_sq_le {y : ℝ} (hy : 0 < y) : (1 + y) * log (1 + y) ^ 2 ≤ y ^ 2 := by
  set w := Real.sqrt (1 + y) with hw
  have hw1 : 1 ≤ w := by rw [hw]; exact Real.one_le_sqrt.2 (by linarith)
  have hww : w ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hw0 : 0 < w := by linarith
  have hl : log (1 + y) = 2 * log w := by rw [← hww, log_pow]; norm_num
  have h := log_le_half_sub_inv hw1
  have hlw : 0 ≤ log w := log_nonneg hw1
  -- 2 log w ≤ w - 1/w, so w * 2 log w ≤ w^2 - 1 = y
  have h2 : w * (2 * log w) ≤ y := by
    have : w * (2 * log w) ≤ w * (w - w⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hw0.le; linarith
    have e : w * (w - w⁻¹) = y := by field_simp; linarith
    linarith
  rw [hl, ← hww]
  have : 0 ≤ w * (2 * log w) := by positivity
  nlinarith

/-- the auxiliary function `u(y) = ℓ/y + ℓ + log ℓ - log y`. -/
noncomputable def uFun (y : ℝ) : ℝ :=
  log (1 + y) / y + log (1 + y) + log (log (1 + y)) - log y

theorem uFun_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt uFun (1 / (log (1 + y) * (1 + y)) - log (1 + y) / y ^ 2) y := by
  have h1 : 0 < 1 + y := by linarith
  have hl : 0 < log (1 + y) := log_pos (by linarith)
  have d1 : HasDerivAt (fun y => log (1 + y)) (1 / (1 + y)) y := by
    have := ((hasDerivAt_id y).const_add 1).log h1.ne'
    simpa using this
  have d2 := d1.div (hasDerivAt_id y) hy.ne'
  have d3 := d1.log hl.ne'
  have d4 := (hasDerivAt_id y).log hy.ne'
  have := ((d2.add d1).add d3).sub d4
  have hf : uFun = (((fun y => log (1 + y)) / id + fun y => log (1 + y)) +
      fun y => log (log (1 + y))) - fun y => log (id y) := by
    funext y; simp [uFun, id]
  rw [hf]
  convert this using 1
  · simp only [id]
    field_simp
    ring

theorem uFun_ge (y : ℝ) (hy : 0 < y) : 1 / (1 + y) ≤ uFun y := by
  have hl : 0 < log (1 + y) := log_pos (by linarith)
  have h1 : y / (1 + y) ≤ log (1 + y) := by
    have := one_sub_inv_le_log_of_pos (x := 1 + y) (by linarith)
    have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    linarith
  have hr : 1 / (1 + y) ≤ log (1 + y) / y := by
    rw [div_le_div_iff₀ (by linarith) hy]
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  have hlog : log (log (1 + y)) - log y = log (log (1 + y) / y) := (log_div hl.ne' hy.ne').symm
  have hge : -log (1 + y) ≤ log (log (1 + y) / y) := by
    have : log (1 / (1 + y)) ≤ log (log (1 + y) / y) :=
      log_le_log (by positivity) hr
    rwa [one_div, log_inv] at this
  unfold uFun
  linarith

theorem uFun_mono : MonotoneOn uFun (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro y hy
    exact (uFun_hasDerivAt hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact (uFun_hasDerivAt hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have hy' : (0 : ℝ) < y := hy
    rw [(uFun_hasDerivAt hy').deriv]
    have hl : 0 < log (1 + y) := log_pos (by linarith)
    have h := log_sq_le hy'
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- `ψ - ℓ + log ψ ≥ 1`. -/
theorem psi_log_ge {y : ℝ} (hy : 0 < y) :
    1 ≤ (1 + y) * log (1 + y) / y - log (1 + y) + log ((1 + y) * log (1 + y) / y) := by
  have hl : 0 < log (1 + y) := log_pos (by linarith)
  have e : (1 + y) * log (1 + y) / y - log (1 + y) + log ((1 + y) * log (1 + y) / y)
      = uFun y := by
    unfold uFun
    rw [log_div (by positivity) hy.ne', log_mul (by linarith) hl.ne']
    field_simp
    ring
  rw [e]
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < uFun y := lt_of_lt_of_le (by positivity) (uFun_ge y hy)
  set ε := min y ((1 / uFun y - 1) / 2) with hε
  have hg : 0 < 1 / uFun y - 1 := by
    rw [sub_pos, lt_div_iff₀ hpos]; linarith
  have hε0 : 0 < ε := lt_min hy (by linarith)
  have hεy : ε ≤ y := min_le_left _ _
  have hε2 : ε ≤ (1 / uFun y - 1) / 2 := min_le_right _ _
  have h1 := uFun_ge ε hε0
  have h2 := uFun_mono hε0 hy hεy
  have : uFun y < 1 / (1 + ε) := by
    rw [lt_div_iff₀ (by linarith)]
    have : ε < 1 / uFun y - 1 := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos] at this
    linarith
  linarith


/-- `1/(1+t)^2 + d/(1+t) ≤ 2/(1+tJ)^2` when `t v = 1 - d`, `d ≤ v`. -/
theorem g_le_two_div {t d v : ℝ} (ht : 0 ≤ t) (_hd : 0 ≤ d) (hdv : d ≤ v) (htv : t * v = 1 - d) :
    1 / (1 + t) ^ 2 + d / (1 + t) ≤ 2 / (1 + t * (1 + (v - d) / 4)) ^ 2 := by
  set u := t * (v - d) / 4 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]; have : 0 ≤ v - d := by linarith
    positivity
  have e : 1 / (1 + t) ^ 2 + d / (1 + t) = 2 * (1 - 2 * u) / (1 + t) ^ 2 := by
    rw [hu]; field_simp; linear_combination (4:ℝ) * htv
  have e2 : 1 + t * (1 + (v - d) / 4) = 1 + t + u := by rw [hu]; ring
  rw [e, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + t + u) ^ 2 ≤ ((1 + t) * (1 + u)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); nlinarith [mul_nonneg ht hu0]
  have h2 : (1 - 2 * u) * (1 + u) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hu0 hu0) hu0, sq_nonneg u]
  have h3 : 0 ≤ (1 + t) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- Lipschitz bound for `2/(1+s)^2`. -/
theorem two_div_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 / (1 + a) ^ 2 - 2 / (1 + b) ^ 2 ≤ 4 * (b - a) := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ (1 + a) * (1 + b) := by nlinarith
  have h2 : 1 + a + b ≤ ((1 + a) * (1 + b)) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)]

/-- The tangent bound for `f(s) = 2s/(1+s)^2` at `τ ∈ [0,1]`. -/
theorem tangent_bound {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hT : 0 ≤ T) :
    2 * T / (1 + T) ^ 2 ≤ 2 * (1 - τ) / (1 + τ) ^ 3 * T + 4 * τ ^ 2 / (1 + τ) ^ 3 := by
  rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (T - τ) ^ 2 * (2 * (1 - τ) * T + 4) := by
    apply mul_nonneg (sq_nonneg _); nlinarith
  nlinarith

/-- The claims (4) of `SCALAR.md` about `H = 4ψJ - 3h`, in abstract variables. -/
theorem H_claims {ψ ℓ v d p ρ : ℝ} (hψ1 : 1 ≤ ψ) (hψ4 : 3 * (1 + ℓ) + 1 / 8 ≤ 4 * ψ)
    (hψlog : 1 ≤ ψ - ℓ + log ψ) (hv0 : 0 < v) (hdv : d ≤ v) (hd1 : d < 1) (hp0 : 0 ≤ p)
    (hρ1 : 1 - 1 / v - p ≤ ρ) :
    -3 / 10 ≤ 4 * ψ * (1 + (v - d) / 4) - 3 * (1 + ℓ + log v - p / 2) ∧
    (4 * ψ * (1 + (v - d) / 4) - 3 * (1 + ℓ + log v - p / 2) < 0 →
      1 < v ∧ 7 / 10 < d ∧
        -3 / 2 * ρ ≤ 4 * ψ * (1 + (v - d) / 4) - 3 * (1 + ℓ + log v - p / 2)) := by
  have hl3 := log_three_lt
  have hψ0 : 0 < ψ := by linarith
  rcases le_or_gt v 1 with hv1 | hv1
  · have : log v ≤ 0 := log_nonpos hv0.le hv1
    have hJ : 0 ≤ ψ * (v - d) := mul_nonneg hψ0.le (by linarith)
    have : 1 / 8 ≤ 4 * ψ * (1 + (v - d) / 4) - 3 * (1 + ℓ + log v - p / 2) := by nlinarith
    exact ⟨by linarith, fun h => by linarith⟩
  · have hHK : 4 * ψ * (1 + (v - d) / 4) - 3 * (1 + ℓ + log v - p / 2)
        = ((3 + v) * ψ - 3 * (1 + ℓ + log v)) + (1 - d) * ψ + 3 * p / 2 := by ring
    rw [hHK]
    have hlogvψ : log (v * ψ / 3) ≤ v * ψ / 3 - 1 := log_le_sub_one_of_pos (by positivity)
    have hsplit : log (v * ψ / 3) = log v + log ψ - log 3 := by
      rw [log_div (by positivity) (by norm_num), log_mul hv0.ne' (by positivity)]
    have hK1 : -3 / 10 < (3 + v) * ψ - 3 * (1 + ℓ + log v) := by nlinarith
    have hK2 : 0 ≤ (3 + v) * ψ - 3 * (1 + ℓ + log v) + 3 / 2 * (1 - 1 / v) := by
      rcases le_or_gt (5 / 4) v with hv5 | hv5
      · have : 1 / v ≤ 4 / 5 := by rw [div_le_iff₀ hv0]; linarith
        linarith
      · have hlv := log_le_half_sub_inv hv1.le
        have hKl : 1 / 8 + (v - 1) - 3 * log v ≤ (3 + v) * ψ - 3 * (1 + ℓ + log v) := by
          nlinarith
        have e : 1 / 8 + (v - 1) - 3 * ((v - v⁻¹) / 2) + 3 / 2 * (1 - 1 / v)
            = 1 / 8 - (v - 1) / 2 := by field_simp; ring
        nlinarith
    have hd1' : 0 < 1 - d := by linarith
    have hψd : 0 ≤ (1 - d) * ψ := by positivity
    refine ⟨by linarith, fun hneg => ⟨hv1, ?_, by nlinarith⟩⟩
    have : (1 - d) * ψ < 3 / 10 := by linarith
    have : (1 - d) * 1 ≤ (1 - d) * ψ := mul_le_mul_of_nonneg_left hψ1 hd1'.le
    linarith

/-- Abstract form of the rational bound (5). -/
theorem neighbor_abstract {κ F ψ ℓ v d p ρ t k T h J β : ℝ}
    (hκ : (κ = 3 / 4 ∧ F = 1 / 5) ∨ (κ = 11 / 16 ∧ F = 0))
    (hψ1 : 1 ≤ ψ) (hψ4 : 3 * (1 + ℓ) + 1 / 8 ≤ 4 * ψ)
    (hψlog : 1 ≤ ψ - ℓ + log ψ) (hv0 : 0 < v) (hdv : d ≤ v) (hd0 : 0 < d) (hd1 : d < 1)
    (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : 1 - 1 / v - p ≤ ρ) (ht0 : 0 < t) (htv : t * v = 1 - d)
    (hk : 0 < k) (hT0 : 0 ≤ T) (hh : h = 1 + ℓ + log v - p / 2) (hJ : J = 1 + (v - d) / 4)
    (hβ : β = k * (1 - d)) (hT : T * ψ = κ * t * h) :
    β * (1 / (1 + t) ^ 2 + d / (1 + t)) ≤
      2 * β / (1 + T) ^ 2 + F * (k * d) * ρ := by
  obtain ⟨hHlow, hHneg⟩ := H_claims hψ1 hψ4 hψlog hv0 hdv hd1 hp0 hρ1
  rw [← hh, ← hJ] at hHlow hHneg
  have hJ1 : 1 ≤ J := by rw [hJ]; linarith
  have hβ0 : 0 < β := by rw [hβ]; exact mul_pos hk (by linarith)
  have hψ0 : 0 < ψ := by linarith
  have hF0 : 0 ≤ F := by rcases hκ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> norm_num [h1]
  have hFρ : 0 ≤ F * (k * d) * ρ := by positivity
  have step1 : β * (1 / (1 + t) ^ 2 + d / (1 + t)) ≤ β * (2 / (1 + t * J) ^ 2) :=
    mul_le_mul_of_nonneg_left (by rw [hJ]; exact g_le_two_div ht0.le hd0.le hdv htv) hβ0.le
  have hψJ : 1 ≤ ψ * J := by nlinarith
  have htJ : 0 ≤ t * J := by nlinarith
  by_cases hTJ : T ≤ t * J
  · have : 2 / (1 + t * J) ^ 2 ≤ 2 / (1 + T) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply pow_le_pow_left₀ (by linarith); linarith
    have : β * (2 / (1 + t * J) ^ 2) ≤ 2 * β / (1 + T) ^ 2 := by
      rw [mul_comm 2 β, mul_div_assoc]; exact mul_le_mul_of_nonneg_left this hβ0.le
    linarith
  · rw [not_le] at hTJ
    rcases hκ with ⟨hk', hF⟩ | ⟨hk', hF⟩
    · rcases le_or_gt 0 (4 * ψ * J - 3 * h) with hH0 | hH0
      · exfalso
        have : T * ψ ≤ t * J * ψ := by
          rw [hT, hk']; have := mul_le_mul_of_nonneg_left hH0 ht0.le; linarith
        have := le_of_mul_le_mul_right this hψ0
        linarith
      · obtain ⟨hv1, hd7, hHρ⟩ := hHneg hH0
        have h1 : T * ψ ≤ t * J * ψ + 3 * t * ρ / 8 := by
          rw [hT, hk']; have := mul_le_mul_of_nonneg_left hHρ ht0.le; linarith
        have h2 : T - t * J ≤ 3 * t * ρ / 8 := by
          have := mul_le_mul_of_nonneg_left hψ1 (sub_nonneg.2 hTJ.le); linarith
        have h3 := two_div_sq_sub_le htJ hTJ.le
        have ht3 : t < 3 / 10 := by
          have := mul_lt_mul_of_pos_left hv1 ht0; linarith
        have h4 : β * (3 / 2 * t) ≤ F * (k * d) := by
          rw [hF, hβ]
          rw [show k * (1 - d) * (3 / 2 * t) = k * ((1 - d) * (3 / 2 * t)) by ring,
            show 1 / 5 * (k * d) = k * (d / 5) by ring]
          apply mul_le_mul_of_nonneg_left _ hk.le
          have := mul_le_mul (by linarith : 1 - d ≤ 3 / 10) ht3.le ht0.le (by norm_num)
          linarith
        have h5 : β * (2 / (1 + t * J) ^ 2) ≤ 2 * β / (1 + T) ^ 2 + β * (3 / 2 * t) * ρ := by
          have : 2 / (1 + t * J) ^ 2 ≤ 2 / (1 + T) ^ 2 + 3 / 2 * t * ρ := by linarith
          calc β * (2 / (1 + t * J) ^ 2) ≤ β * (2 / (1 + T) ^ 2 + 3 / 2 * t * ρ) :=
                mul_le_mul_of_nonneg_left this hβ0.le
            _ = 2 * β / (1 + T) ^ 2 + β * (3 / 2 * t) * ρ := by ring
        have h6 : β * (3 / 2 * t) * ρ ≤ F * (k * d) * ρ := mul_le_mul_of_nonneg_right h4 hρ0
        linarith
    · exfalso
      have : T * ψ ≤ t * J * ψ := by
        rw [hT, hk']
        have : h ≤ 43 / 30 * (ψ * J) := by linarith
        have := mul_le_mul_of_nonneg_left this ht0.le
        nlinarith
      have := le_of_mul_le_mul_right this hψ0
      linarith


/-- Constants inequality (1) of `SCALAR.md` for a given `κ`. -/
theorem constants_ineq {κ R h : ℝ} (hκ : κ = 3 / 4 ∧ R < 1 / 2 ∨ κ = 11 / 16 ∧ 1 / 2 ≤ R)
    (hR : 0 < R) (hh : 0 < h) :
    2 * (1 - min 1 (κ * R)) / (1 + min 1 (κ * R)) ^ 3 * R +
      4 * min 1 (κ * R) ^ 2 / ((1 + min 1 (κ * R)) ^ 3 * κ * h) * h ≤ 1 - 1 / (1 + R) ^ 2 := by
  have hκ0 : 0 < κ := by rcases hκ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  rcases le_or_gt (κ * R) 1 with h1 | h1
  · rw [min_eq_right h1]
    have hκR : 0 < κ * R := by positivity
    have e : 2 * (1 - κ * R) / (1 + κ * R) ^ 3 * R +
        4 * (κ * R) ^ 2 / ((1 + κ * R) ^ 3 * κ * h) * h = 2 * R / (1 + κ * R) ^ 2 := by
      field_simp; ring
    rw [e, show 1 - 1 / (1 + R) ^ 2 = R * (2 + R) / (1 + R) ^ 2 by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : 0 ≤ 4 * κ - 3 + (2 * κ ^ 2 + 2 * κ - 2) * R + κ ^ 2 * R ^ 2 := by
      rcases hκ with ⟨hk, _⟩ | ⟨hk, hR2⟩ <;> subst hk <;> nlinarith
    have : (2 + R) * (1 + κ * R) ^ 2 - 2 * (1 + R) ^ 2 =
        R * (4 * κ - 3 + (2 * κ ^ 2 + 2 * κ - 2) * R + κ ^ 2 * R ^ 2) := by ring
    nlinarith [mul_nonneg hR.le key]
  · rw [min_eq_left h1.le]
    rcases hκ with ⟨hk, hR2⟩ | ⟨hk, hR2⟩
    · subst hk; linarith
    · subst hk
      have hR3 : 16 / 11 < R := by linarith
      rw [show 1 - 1 / (1 + R) ^ 2 = R * (2 + R) / (1 + R) ^ 2 by field_simp; ring]
      have e : 2 * (1 - 1) / (1 + 1) ^ 3 * R + 4 * 1 ^ 2 / ((1 + 1) ^ 3 * (11 / 16) * h) * h
          = (8 / 11 : ℝ) := by field_simp; norm_num
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith

/-- **Scalar lemma** of `SCALAR.md`: uniform coefficients `C, D, F`. -/
theorem scalar_estimate {z p R : ℝ} (hz : 1 ≤ z) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 - 1 / z)
    (hR : 0 < R) :
    ∃ C D F : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ F ∧
      C * R + D * (1 + log z - p / 2) ≤ 1 - 1 / (1 + R) ^ 2 ∧ 2 * F ≤ C ∧
      ∀ y d : ℝ, 0 < y → 0 < d → d < 1 → (1 + y) * d ≤ z →
        y * (1 - d) / z *
            (1 / (1 + (1 - d) * (1 + y) / z) ^ 2 + d / (1 + (1 - d) * (1 + y) / z))
          ≤ C * (y * (1 - d) / z) + D * log (1 + y) +
            F * (y * d / z) * max 0 (1 - (1 + y) / z - p) := by
  have hz0 : 0 < z := by linarith
  have hp1' : p ≤ 1 := by
    have : 0 < 1 / z := by positivity
    linarith
  have hh0 : 0 < 1 + log z - p / 2 := by
    have := log_nonneg hz; linarith
  set h := 1 + log z - p / 2 with hh
  obtain ⟨κ, F, hκF, hκR, hFC⟩ : ∃ κ F : ℝ, ((κ = 3 / 4 ∧ F = 1 / 5) ∨ (κ = 11 / 16 ∧ F = 0)) ∧
      (κ = 3 / 4 ∧ R < 1 / 2 ∨ κ = 11 / 16 ∧ 1 / 2 ≤ R) ∧ 2 * F ≤ 2 * (1 - min 1 (κ * R)) /
        (1 + min 1 (κ * R)) ^ 3 := by
    rcases lt_or_ge R (1 / 2) with hR2 | hR2
    · refine ⟨3 / 4, 1 / 5, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, hR2⟩, ?_⟩
      have h1 : 3 / 4 * R ≤ 1 := by linarith
      rw [min_eq_right h1, le_div_iff₀ (by positivity)]
      have hu0 : 0 ≤ 3 / 4 * R := by positivity
      have hu1 : 3 / 4 * R ≤ 3 / 8 := by linarith
      have h2 : (3 / 4 * R) ^ 2 ≤ 3 / 8 * (3 / 4 * R) := by nlinarith
      have h3 : (3 / 4 * R) ^ 3 ≤ 9 / 64 * (3 / 4 * R) := by nlinarith
      nlinarith
    · refine ⟨11 / 16, 0, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, hR2⟩, ?_⟩
      have : min 1 (11 / 16 * R) ≤ 1 := min_le_left _ _
      have : 0 ≤ min 1 (11 / 16 * R) := le_min (by norm_num) (by positivity)
      have : 0 ≤ 2 * (1 - min 1 (11 / 16 * R)) / (1 + min 1 (11 / 16 * R)) ^ 3 := by
        apply div_nonneg (by linarith) (by positivity)
      linarith
  have hκ0 : 0 < κ := by rcases hκF with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num [h1]
  have hF0 : 0 ≤ F := by rcases hκF with ⟨_, h1⟩ | ⟨_, h1⟩ <;> norm_num [h1]
  set τ := min 1 (κ * R) with hτ
  have hτ0 : 0 ≤ τ := le_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨2 * (1 - τ) / (1 + τ) ^ 3, 4 * τ ^ 2 / ((1 + τ) ^ 3 * κ * h), F,
    div_nonneg (by linarith) (by positivity), by positivity, hF0,
    constants_ineq hκR hR hh0, hFC, ?_⟩
  intro y d hy hd0 hd1 hyd
  have hy1 : 0 < 1 + y := by linarith
  have hℓ0 : 0 < log (1 + y) := log_pos (by linarith)
  have hψ1 := psi_ge_one hy
  have hψ0 : 0 < (1 + y) * log (1 + y) / y := by linarith
  have hv0 : 0 < z / (1 + y) := by positivity
  have hdv : d ≤ z / (1 + y) := by rw [le_div_iff₀ hy1]; linarith
  have hlogz : log z = log (1 + y) + log (z / (1 + y)) := by
    rw [log_div hz0.ne' hy1.ne']; ring
  have ht0 : 0 < (1 - d) * (1 + y) / z := by
    have : 0 < 1 - d := by linarith
    positivity
  have key := neighbor_abstract (κ := κ) (F := F) (ψ := (1 + y) * log (1 + y) / y)
    (ℓ := log (1 + y)) (v := z / (1 + y)) (d := d) (p := p)
    (ρ := max 0 (1 - (1 + y) / z - p)) (t := (1 - d) * (1 + y) / z) (k := y / z)
    (T := κ * ((1 - d) * (1 + y) / z) * h / ((1 + y) * log (1 + y) / y))
    (h := h) (J := 1 + (z / (1 + y) - d) / 4) (β := y * (1 - d) / z)
    hκF hψ1 (four_psi hy) (psi_log_ge hy) hv0 hdv hd0 hd1 hp0 (le_max_left _ _)
    (by rw [show 1 / (z / (1 + y)) = (1 + y) / z by field_simp]; exact le_max_right _ _)
    ht0 (by field_simp) (by positivity) (by positivity) (by rw [hh, hlogz]; ring) rfl
    (by ring) (by field_simp)
  have e1 : y / z * d = y * d / z := by ring
  rw [e1] at key
  set T := κ * ((1 - d) * (1 + y) / z) * h / ((1 + y) * log (1 + y) / y) with hT
  have hT0 : 0 ≤ T := by positivity
  have htan := tangent_bound hτ0 hτ1 hT0
  have hβT : T * log (1 + y) / (κ * h) = y * (1 - d) / z := by
    rw [hT]; field_simp
  have : 2 * (y * (1 - d) / z) / (1 + T) ^ 2 ≤
      2 * (1 - τ) / (1 + τ) ^ 3 * (y * (1 - d) / z) + 4 * τ ^ 2 / ((1 + τ) ^ 3 * κ * h) *
        log (1 + y) := by
    have hc : 0 ≤ log (1 + y) / (κ * h) := by positivity
    have := mul_le_mul_of_nonneg_left htan hc
    rw [← hβT]
    convert this using 1
    · field_simp
    · field_simp
  linarith

end DaviesKangOccupancy
