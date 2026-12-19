module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteScale.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteStage

/-! Uniform elimination of the losses in §7. The large coefficient C is
fixed first. The subsequent threshold works for every d ≤ log(log L). -/

@[expose] public section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

/-- Only C and ε determine the common threshold. The stage index and the
ages of all earlier bands are absent. -/
structure LargeScale (L h : ℝ) (C : ℕ) (ε : ℝ) : Prop where
  eq : h^100 = L
  large : 10 ≤ h
  coeff : (C : ℝ) ≤ h
  log_lo : 1 ≤ log L
  log_hi : log L ≤ h
  loglog : (C : ℝ) * (log (log L))^2 ≤ log L / 20
  error : 10*h^85 ≤ ε*L

theorem slow_square (C : ℕ) :
    ∀ᶠ x : ℝ in atTop, (C : ℝ) * (log x)^2 ≤ x / 20 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1 / (20*((C : ℝ)+1)) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  rw [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx0] at hx
  calc
    _ ≤ ((C : ℝ)+1) * (log x)^2 := by gcongr; linarith
    _ ≤ ((C : ℝ)+1) * (1 / (20*((C : ℝ)+1)) * x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by field_simp

theorem eventually_large (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ h : ℝ, LargeScale L h C ε := by
  let a : ℝ := ((100 : ℕ) : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hlog := (isLittleO_log_rpow_atTop ha).def (show (0 : ℝ) < 1 by norm_num)
  have ht := tendsto_rpow_atTop ha
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop 10,
    ht.eventually_ge_atTop C, ht.eventually_ge_atTop (10/ε),
    tendsto_log_atTop.eventually_ge_atTop 1, hlog,
    tendsto_log_atTop.eventually (slow_square C)] with L hL hl hc he' hl' hlog' hll
  have h0 := zero_le_one.trans hL
  let h := L ^ a
  have hpos : 0 < h := by unfold h; positivity
  have h100 : h^100 = L := Real.rpow_inv_natCast_pow h0 (by decide)
  refine ⟨h, h100, hl, hc, hl', ?_, hll, ?_⟩
  · simpa only [one_mul, Real.norm_of_nonneg (zero_le_one.trans hl'),
      Real.norm_of_nonneg (show 0 ≤ L ^ a from hpos.le)] using hlog'
  · have h1 : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans hl
    have ht' : 10 ≤ ε*h := (div_le_iff₀' he).mp he'
    calc
      _ ≤ (ε*h)*h^85 := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = ε*h^86 := by rw [mul_assoc, ← pow_succ']
      _ ≤ ε*h^100 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) he.le
      _ = _ := by rw [h100]

namespace LargeScale

variable {L h ε : ℝ} {C d : ℕ} (H : LargeScale L h C ε)

include H

theorem h_one : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 10).trans H.large

theorem L_pos : 0 < L := H.eq ▸ pow_pos (zero_lt_one.trans_le H.h_one) 100

theorem d_le (hd : (d : ℝ) ≤ log (log L)) : (d : ℝ) ≤ h :=
  hd.trans ((log_le_self (zero_le_one.trans H.log_lo)).trans H.log_hi)

/-- Any L^(C d) loss is smaller than exp(L^0.1). -/
theorem coarse_loss (hd : (d : ℝ) ≤ log (log L)) :
    L^(C*d) ≤ exp (h^10) := by
  have h0 := H.L_pos
  rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_mul]
  have hl : 0 ≤ log L := zero_le_one.trans H.log_lo
  calc
    _ ≤ h*h*h := mul_le_mul
      (mul_le_mul H.coeff (H.d_le hd) (Nat.cast_nonneg _) (zero_le_one.trans H.h_one))
      H.log_hi hl (mul_self_nonneg _)
    _ = h^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ H.h_one (by decide)

/-- Every (log L)^(C d) loss costs at most L^0.05. -/
theorem fine_loss (hd : (d : ℝ) ≤ log (log L)) :
    (log L)^(C*d) ≤ h^5 := by
  have hl : 0 < log L := zero_lt_one.trans_le H.log_lo
  have hh := zero_lt_one.trans_le H.h_one
  have hll : 0 ≤ log (log L) := log_nonneg H.log_lo
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_mul]
  calc
    _ ≤ (C : ℝ) * log (log L) * log (log L) := by gcongr
    _ = (C : ℝ) * log (log L)^2 := by ring
    _ ≤ log L / 20 := H.loglog
    _ = _ := by rw [← H.eq, log_pow]; norm_num; ring

theorem quadratic_loss : L^2 ≤ exp (h^10) := by
  rw [← log_le_iff_le_exp (pow_pos H.L_pos _), log_pow, Nat.cast_ofNat]
  have h' := gain H.large (show 1 < 10 by decide)
  rw [pow_one] at h'
  linarith only [h', H.log_hi, H.large]

/-- The gap exponent dominates both the polynomial losses and the tiny range. -/
theorem separation (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d) :
    4*h^90 ≤ L / (4*d) := by
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*h^90 * (4*h) := by gcongr; exact H.d_le hd
    _ = 16*h^91 := by ring
    _ ≤ h^100 := by
      linarith only [gain H.large (show 91 < 92 by decide),
        gain H.large (show 92 < 100 by decide), pow_nonneg hh.le 91]
    _ = L := H.eq

theorem gap (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {R : ℝ} (hR : R ≤ exp (-(L/(4*d)))) : √R ≤ exp (-(h^90)) := by
  refine (Real.sqrt_le_sqrt hR).trans ?_
  rw [← exp_half, exp_le_exp]
  linarith only [H.separation hd hd0, pow_nonneg (zero_le_one.trans H.h_one) 90]

theorem sampling (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {q : ℝ} (hq : q ≤ exp (h^10) * √(exp (-(L/(4*d))))) :
    q ≤ exp (-(h^90)) := by
  apply hq.trans
  rw [← exp_half, ← exp_add, exp_le_exp]
  linarith only [H.separation hd hd0, pow_le_pow_right₀ H.h_one (show 10 ≤ 90 by decide)]

/-- This is uniform over every older index whose dyadic endpoint reaches
exp(L^0.8), including an index many epochs before the later one. -/
theorem old_free (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {u : ℝ} (hu : exp (4*h^80/(9*d)) ≤ u) : exp (h^78) ≤ u := by
  refine le_trans (exp_le_exp.mpr ?_) hu
  have hh := zero_lt_one.trans_le H.h_one
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^78 * (9*h) := by gcongr; exact H.d_le hd
    _ = 9*h^79 := by ring
    _ ≤ _ := by linarith only [gain H.large (show 79 < 80 by decide), pow_nonneg hh.le 79]

theorem hash_size (hd : (d : ℝ) ≤ log (log L)) (hd0 : 0 < d)
    {Q T : ℝ} (hq : L/(4*d) ≤ log Q) (hq' : log Q ≤ L) (hlog : 0 < log (log Q))
    (ht : exp (log Q / (log (log Q))^2) ≤ T) : exp (h^96) ≤ T := by
  refine le_trans (exp_le_exp.mpr ?_) ht
  have hh := zero_lt_one.trans_le H.h_one
  have hq0 : 0 < log Q := lt_of_lt_of_le (div_pos H.L_pos (by positivity)) hq
  have hlog' := (log_le_log hq0 hq').trans H.log_hi
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hq
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ h^96 * h^2 * (4*h) := by gcongr; exact H.d_le hd
    _ = 4*h^99 := by ring
    _ ≤ h^100 := by linarith only [gain H.large (show 99 < 100 by decide), pow_nonneg hh.le 99]
    _ = _ := H.eq

end LargeScale
end Erdos66.Remote
