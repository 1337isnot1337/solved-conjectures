module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteHashScale.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The exact hash size T_Q from §4 and its cost in the number of lists. -/

@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

def hashSize (q : ℕ) : ℕ := ⌈exp (log q / (log (log q))^2)⌉₊

theorem hashSize_lower (q : ℕ) :
    exp (log q / (log (log q))^2) ≤ (hashSize q : ℝ) := Nat.le_ceil _

theorem hashSize_pos (q : ℕ) : 0 < hashSize q := by
  exact_mod_cast (exp_pos _).trans_le (hashSize_lower q)

theorem hashSize_log {q : ℕ} (h : 0 < log (log q)) :
    log q ≤ log (hashSize q) * (log (log q))^2 := by
  rw [← div_le_iff₀ (by positivity), ← exp_le_exp, exp_log (Nat.cast_pos.mpr (hashSize_pos q))]
  exact hashSize_lower q

theorem hashSize_upper {q : ℕ} (hQ : 1 ≤ (q : ℝ)) (h : 1 ≤ log (log q)) :
    hashSize q ≤ q := by
  rw [hashSize, Nat.ceil_le, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le hQ)]
  exact div_le_self (log_nonneg hQ) (one_le_pow₀ h)

theorem hashSize_cost {q : ℕ} (hQ : 1 ≤ (q : ℝ)) :
    log (hashSize q) ≤ log 2 + log q / (log (log q))^2 := by
  let x := log q / (log (log q))^2
  have hx : 1 ≤ exp x := Real.one_le_exp (div_nonneg (log_nonneg hQ) (sq_nonneg _))
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr (hashSize_pos q)), exp_add, exp_log (by norm_num)]
  exact (Nat.ceil_lt_add_one (exp_pos x).le).le.trans (by linarith only [hx])

theorem log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_atTop

theorem eventually_hash_cost {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, log (hashSize q) ≤ ε * log q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
      log_nat_atTop.eventually_ge_atTop (2*log 2 / ε),
      loglog_nat_atTop.eventually_ge_atTop 1,
      loglog_nat_atTop.eventually_ge_atTop (2 / ε)] with q hq hq' hl hl'
  have hx : 2*log 2 ≤ ε*log q := (div_le_iff₀' h).mp hq'
  have hy : 2 ≤ ε*(log (log q))^2 := (div_le_iff₀' h).mp
    (hl'.trans (le_self_pow₀ hl (by decide)))
  have h0 := zero_lt_one.trans_le hl
  have hdiv : log q / (log (log q))^2 ≤ ε*log q / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hy (log_nonneg hq)]
  exact (hashSize_cost hq).trans (by linarith only [hx,hdiv])

theorem eventually_cube : ∀ᶠ x : ℝ in atTop, 8*(log x)^3 ≤ x := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (s := 1) zero_lt_one).def
    (show (0 : ℝ) < 1/8 by norm_num)
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with x hx hx'
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg
    (pow_nonneg (log_nonneg hx') _), Real.norm_of_nonneg (zero_le_one.trans hx')] at hx
  linarith only [hx]

theorem eventually_hash_sqrt (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, exp 1 * (B*(log q)^3) ≤ √(hashSize q : ℝ) := by
  filter_upwards [log_nat_atTop.eventually_ge_atTop (exp 1 * B),
    log_nat_atTop.eventually_ge_atTop 1, loglog_nat_atTop.eventually_ge_atTop 1,
    log_nat_atTop.eventually eventually_cube] with q hb h1 h2 hc
  have hx := zero_lt_one.trans_le h1
  have hy := zero_lt_one.trans_le h2
  calc
    _ = (exp 1 * B)*(log q)^3 := by rw [mul_assoc]
    _ ≤ log q * (log q)^3 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = exp (4*log (log q)) := by
      rw [show (4 : ℝ)*log (log q) = log ((log q)^4) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
      ring
    _ ≤ exp ((log q / (log (log q))^2)/2) := by
      rw [exp_le_exp, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith only [hc]
    _ ≤ _ := by rw [exp_half]; exact Real.sqrt_le_sqrt (hashSize_lower q)

/-- The threshold is fixed before D and the tests are supplied. -/
theorem eventually_hash_exists (B : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (D : Finset ℕ) (S : Finset (Finset ℕ)),
      (S.card : ℝ) ≤ (log q)^5 → (∀ P ∈ S, ∀ y ∈ P, y < q) →
      (∀ P ∈ S, CyclicBound q P D (B*(log q)^3 * (1 + P.card / √(q : ℝ)))) →
      ∃ f : ℕ → Fin ((hashSize q)^2), ∀ P ∈ S, ∀ c,
        CyclicBound q P (hashClass D f c)
          (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / hashSize q)) := by
  filter_upwards [eventually_hash_sqrt B, loglog_nat_atTop.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ)] with q hb hy hq
  intro D S hs hp h
  exact hash_exists hq (hashSize_pos q) (hashSize_upper hq.le hy) (one_le_pow₀ hy)
    (hashSize_log (zero_lt_one.trans_le hy)) hb hs hp h

end Erdos66.Remote
