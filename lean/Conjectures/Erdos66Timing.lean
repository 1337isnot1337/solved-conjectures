module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Timing.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridMatch
public import Conjectures.Erdos66DigitsNear
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose thresholds before the schedule or its table of digits.
The single width delay is sufficient for every sample size and
every accuracy subsequently requested. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Digit Grid

structure Ready (c : ℝ) (d : ℕ) (L : ℝ) : Prop where
  size : 1 ≤ log L
  slow : (d:ℝ) ≤ log (log L)
  minLength : threshold c d ≤ L
  power : (2*log L)^(32*d) ≤ L

theorem eventually_ready (c : ℝ) (d : ℕ) : ∀ᶠ L : ℝ in atTop, Ready c d L := by
  let m := 32*d
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (s := 1) zero_lt_one).def
    (show (0:ℝ) < ((2:ℝ)^m)⁻¹ by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop d,
    eventually_ge_atTop (threshold c d)] with L hp hL hl hs ht
  refine ⟨hl,hs,ht,?_⟩
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg (log_nonneg hL) _),
    Real.norm_of_nonneg (zero_le_one.trans hL), ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hp
  rw [mul_pow]
  exact hp

def Timing (c : ℝ) (B : ℕ → ℕ) : Prop :=
  ∀ d, ∀ L : ℝ, (B d:ℝ) ≤ L → Ready c d L

theorem schedule_exists (hf : FiniteInput) (c : ℝ) :
    ∃ B A, Timing c B ∧ Prepared B A := by
  obtain ⟨U⟩ := supply_exists hf
  choose T hT using fun d ↦ eventually_atTop.mp (eventually_ready c d)
  let B d := max (max 64 (U.threshold d)) (⌈T d⌉₊)
  refine ⟨B, U.build B, ?_, Supply.prepared (fun d ↦
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩)⟩
  intro d L hL
  exact hT d L ((Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hL))

namespace Grid
variable {B : ℕ → ℕ} {i j : ℕ} {c : ℝ} {A : Library}

theorem log_X (B : ℕ → ℕ) (j : ℕ) : log (X B j) = (bits B j : ℝ)*log 2 :=
  log_power_two _

theorem log_X_ge (B : ℕ → ℕ) (j : ℕ) : ((schedule B j).l:ℝ) ≤ log (X B j) := by
  have v := valid B j
  have hx : 2*(schedule B j).l ≤ bits B j := (Nat.mul_le_mul
    ((by decide : 2 ≤ 8).trans v.big) v.l_le).trans (bits_bounds B j).1
  have h' : 2*((schedule B j).l:ℝ) ≤ bits B j := by exact_mod_cast hx
  rw [log_X]
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem log_X_mono (B : ℕ → ℕ) : Monotone (fun j ↦ log (X B j)) :=
  fun i _ hij ↦ log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))

theorem ready (ht : Timing c B) (hij : i ≤ j) :
    Ready c (schedule B i).d (log (X B j)) :=
  ht _ _ ((Nat.cast_le.mpr (valid_delay B i).2).trans
    ((log_X_ge B i).trans (log_X_mono B hij)))

theorem limit_cost (hA : Prepared B A) (hij : i ≤ j) {x w : ℕ}
    (hs : (schedule B i).Slot x w) : (A x w).cost ≤ log (log (X B j)) := by
  have hw := (valid B i).l_pos.trans_le (hs.range (valid B i)).1
  have hb : w ≤ bits B i := (hs.range (valid B i)).2.trans
    ((Nat.le_mul_of_pos_left _ (schedule B i).d_pos).trans (bits_bounds B i).1)
  rw [Word.cost, hA.radix, log_power_two, log_X]
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hb.trans ((strict_bits B).monotone hij))) hlog.le)

theorem catalog (hA : Prepared B A) {k : ℕ} (hi : i ≤ k) (hj : k ≤ j) :
    (schedule B k).Catalog A (precision (schedule B i).d) (log (log (X B j))) :=
  fun _ _ h ↦ (hA.stage_core h.1).relax (precision_anti (mono_d B hi)) (limit_cost hA hj h.1)

end Grid
end Erdos66
