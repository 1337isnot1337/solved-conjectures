import Conjectures.QueffelecContinuedFractionNormal.Blocks
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# The least block count of an irrational expansion

A sequence with at most `n` blocks of some length `n` is eventually periodic. A real number with
eventually periodic digits is rational.
-/

namespace QueffelecContinuedFractionNormal

open Finset

variable {α : Type*} {g : ℕ → α}

theorem bc_zero (g : ℕ → α) : bc g 0 = 1 := by
  have : Set.range (blk g 0) = {blk g 0 0} := by
    ext u
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun _ => Subsingleton.elim _ _, fun h => ⟨0, h.symm⟩⟩
  rw [bc, this, Set.ncard_singleton]

/-- The restriction of a block to its first letters. -/
def restr {n : ℕ} (u : Fin (n + 1) → α) : Fin n → α := fun j => u j.castSucc

theorem restr_image (g : ℕ → α) (n : ℕ) :
    restr '' Set.range (blk g (n + 1)) = Set.range (blk g n) := by
  rw [← Set.range_comp]; rfl

theorem bc_mono_succ {T : Set α} (hT : T.Finite) (hg : ∀ i, g i ∈ T) (n : ℕ) :
    bc g n ≤ bc g (n + 1) := by
  rw [bc, bc, ← restr_image]
  exact Set.ncard_image_le (finite_blocks hT hg _)

/-- The theorem of Morse and Hedlund for one-sided sequences. -/
theorem eventually_periodic_of_bc_le {T : Set α} (hT : T.Finite) (hg : ∀ i, g i ∈ T) {n : ℕ}
    (hn : bc g n ≤ n) : ∃ i P, 0 < P ∧ ∀ s, i ≤ s → g (s + P) = g s := by
  obtain ⟨k, hk⟩ : ∃ k, bc g (k + 1) = bc g k := by
    by_contra h
    push Not at h
    have : ∀ k, k + 1 ≤ bc g k := by
      intro k
      induction k with
      | zero => rw [bc_zero]
      | succ k ih => have := bc_mono_succ hT hg k; have := h k; omega
    have := this n; omega
  have hf := finite_blocks hT hg (k + 1)
  have hinj : Set.InjOn restr (Set.range (blk g (k + 1))) := by
    refine Set.injOn_of_ncard_image_eq ?_ hf
    rw [restr_image]; exact hk.symm
  have step : ∀ i j, blk g k i = blk g k j → blk g (k + 1) i = blk g (k + 1) j := fun i j h =>
    hinj ⟨i, rfl⟩ ⟨j, rfl⟩ h
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := blk g k)
    (fun i => Set.mem_range_self i) (finite_blocks hT hg k)
  have all : ∀ s, blk g k (i + s) = blk g k (j + s) := by
    intro s
    induction s with
    | zero => exact he
    | succ s ih =>
      funext c
      have := congrFun (step _ _ ih) c.succ
      simp only [blk, Fin.val_succ] at this ⊢
      rw [show i + (s + 1) + c.val = i + s + (c.val + 1) by ring,
        show j + (s + 1) + c.val = j + s + (c.val + 1) by ring]
      exact this
  refine ⟨i, j - i, by omega, fun s hs => ?_⟩
  have := congrFun (step _ _ (all (s - i))) 0
  simp only [blk, Fin.val_zero, add_zero] at this
  rw [show s + (j - i) = j + (s - i) by omega, ← this, show i + (s - i) = s by omega]

/-! ## Digits -/

theorem digit_lt {b : ℕ} (hb : 0 < b) (x : ℝ) (i : ℕ) : digit b x i < b := by
  rw [digit, Nat.floor_lt (by have := Int.fract_nonneg ((b : ℝ) ^ i * x); positivity)]
  have h1 := Int.fract_lt_one ((b : ℝ) ^ i * x)
  have h2 : (0 : ℝ) < b := by exact_mod_cast hb
  nlinarith

theorem digit_step {b : ℕ} (x : ℝ) (i : ℕ) :
    (b : ℝ) * Int.fract ((b : ℝ) ^ i * x) = digit b x i + Int.fract ((b : ℝ) ^ (i + 1) * x) := by
  have h0 : 0 ≤ (b : ℝ) * Int.fract ((b : ℝ) ^ i * x) := by
    have := Int.fract_nonneg ((b : ℝ) ^ i * x); positivity
  have h1 : Int.fract ((b : ℝ) * Int.fract ((b : ℝ) ^ i * x)) = Int.fract ((b : ℝ) ^ (i + 1) * x) := by
    have : (b : ℝ) * Int.fract ((b : ℝ) ^ i * x) =
        (b : ℝ) ^ (i + 1) * x - ((b * ⌊(b : ℝ) ^ i * x⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [this, Int.fract_sub_intCast]
  rw [← h1, digit, natCast_floor_eq_intCast_floor h0]
  exact (Int.floor_add_fract _).symm

/-- The digits from position `i` on give the fractional part of `b ^ i * x`. -/
theorem digit_sum {b : ℕ} (hb : 0 < b) (x : ℝ) (i n : ℕ) :
    ∑ k ∈ range n, (digit b x (i + k) : ℝ) / (b : ℝ) ^ (k + 1) =
      Int.fract ((b : ℝ) ^ i * x) - Int.fract ((b : ℝ) ^ (i + n) * x) / (b : ℝ) ^ n := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have h := digit_step (b := b) x (i + n)
    rw [sum_range_succ, ih, ← add_assoc, eq_sub_of_add_eq h.symm]
    field_simp
    ring

theorem fract_eq_of_digits {b : ℕ} (hb : 2 ≤ b) {x : ℝ} {i j : ℕ}
    (h : ∀ k, digit b x (i + k) = digit b x (j + k)) :
    Int.fract ((b : ℝ) ^ i * x) = Int.fract ((b : ℝ) ^ j * x) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have key : ∀ n : ℕ, |Int.fract ((b : ℝ) ^ i * x) - Int.fract ((b : ℝ) ^ j * x)| ≤
      1 / (b : ℝ) ^ n := by
    intro n
    have h1 := digit_sum (by omega : 0 < b) x i n
    have h2 := digit_sum (by omega : 0 < b) x j n
    simp only [h] at h1
    have e : Int.fract ((b : ℝ) ^ i * x) - Int.fract ((b : ℝ) ^ j * x) =
        (Int.fract ((b : ℝ) ^ (i + n) * x) - Int.fract ((b : ℝ) ^ (j + n) * x)) / (b : ℝ) ^ n := by
      rw [sub_div]; linarith
    have hp : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    rw [e, abs_div, abs_of_pos hp]
    gcongr
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg ((b : ℝ) ^ (i + n) * x),
      Int.fract_nonneg ((b : ℝ) ^ (j + n) * x), Int.fract_lt_one ((b : ℝ) ^ (i + n) * x),
      Int.fract_lt_one ((b : ℝ) ^ (j + n) * x)]
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
  refine ge_of_tendsto (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1))
    (Filter.Eventually.of_forall key)

/-- The digits of an irrational number are not eventually periodic. -/
theorem not_eventually_periodic {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x) {i P : ℕ}
    (hP : 0 < P) : ¬ ∀ s, i ≤ s → digit b x (s + P) = digit b x s := by
  intro h
  have h1 := fract_eq_of_digits hb (x := x) (i := i + P) (j := i) fun k => by
    rw [← h (i + k) (by omega)]; congr 1; ring
  obtain ⟨c, hc⟩ := Int.fract_eq_fract.1 h1
  have h2 : (b : ℤ) ^ (i + P) - (b : ℤ) ^ i ≠ 0 := by
    have : (b : ℤ) ^ i < (b : ℤ) ^ (i + P) :=
      pow_lt_pow_right₀ (by exact_mod_cast hb) (by omega)
    omega
  have h3 : (((b : ℤ) ^ (i + P) - (b : ℤ) ^ i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h2
  refine hx ⟨(c : ℚ) / ((b : ℤ) ^ (i + P) - (b : ℤ) ^ i : ℤ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff h3]
  push_cast
  linarith

theorem finite_digits {b : ℕ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    (Set.range (blk (digit b x) n)).Finite :=
  finite_blk (B := b) (fun i => (digit_lt hb x i).le) n

/-- An irrational number has at least `n + 1` blocks of length `n` in every base. -/
theorem succ_le_complexity {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x) (n : ℕ) :
    n + 1 ≤ complexity b x n := by
  by_contra h
  rw [complexity_eq] at h
  obtain ⟨i, P, hP, h1⟩ := eventually_periodic_of_bc_le (T := Set.Iio b) (Set.finite_Iio b)
    (fun i => digit_lt (by omega) x i) (by omega : bc (digit b x) n ≤ n)
  exact not_eventually_periodic hb hx hP h1

end QueffelecContinuedFractionNormal
