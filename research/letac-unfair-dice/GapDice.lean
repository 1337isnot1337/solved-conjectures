import GapConclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# From raw dice to the normalized gap restrictions

The endpoint normalization also occurs in the two-representation proof
`LetacUnfairDice.lean` (solved-conjectures PR #2586). Here an unrestricted
partner is translated by its least label. For a single lighter label, finite support gives a short
denominator argument excluding rational normalized light weights. This
recovers a consequence of twinheterodox, *One lighter label in Letac's dice
problem*, Theorem 2 (Hexagon 2612.03716v1), without a polynomial integrality
theorem.
-/

namespace LetacGapExcess

open Finset

private def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

private theorem whole_nat (n : ℕ) : Whole (n : ℝ) := ⟨n, by simp⟩

private theorem whole_binary {x : ℝ} (h : Binary x) : Whole x := by
  rcases h with rfl | rfl
  · exact ⟨0, by simp⟩
  exact ⟨1, by simp⟩

private theorem Whole.mul {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i * j, by rw [Int.cast_mul]⟩

private theorem Whole.sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i - j, by rw [Int.cast_sub]⟩

private theorem whole_sum (f : ℕ → ℝ) (m : ℕ) (h : ∀ i < m, Whole (f i)) :
    Whole (∑ i ∈ range m, f i) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b, hb⟩ := h m (by omega)
    exact ⟨a+b, by rw [sum_range_succ, ha, hb, Int.cast_add]⟩

/-- A common positive denominator is impossible because multiplying it by
the lighter weight would give a smaller positive denominator. -/
private theorem no_denominator {a : ℝ} {u : ℕ → ℕ} {m t : ℕ} {b : ℤ → ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : b 0 = 1)
    (hc : ∀ x : ℤ, Binary ((∑ k ∈ range (m + 1), b (x - u k)) + a * b (x - t))) :
    ∀ n : ℕ, 0 < n → (∀ x, Whole (n * b x)) → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hw
    have lower (x : ℤ) : Whole ((n * a) * b x) := by
      have h := (whole_nat n).mul (whole_binary (hc (x + t)))
      rw [mul_add, mul_sum, add_sub_cancel_right, ← mul_assoc] at h
      have hsum := whole_sum (fun k => n * b (x + t - u k)) (m + 1) (fun _ _ => hw _)
      simpa using h.sub hsum
    obtain ⟨z, hz⟩ := lower 0
    rw [hb, mul_one] at hz
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hz' : 0 < z := Int.cast_pos.mp (hz ▸ mul_pos hn' ha)
    have hzn : z < n := by
      have : (z : ℝ) < n := by rw [← hz]; exact mul_lt_of_lt_one_right hn' ha'
      exact_mod_cast this
    apply ih z.toNat (by omega) (by omega)
    intro x
    have hzcast : (z.toNat : ℝ) = n * a := by rw [hz]; exact_mod_cast Int.toNat_of_nonneg hz'.le
    rw [hzcast]
    exact lower x

/-- If an integer multiple of the lighter weight were integral, successive
powers of that multiplier would clear all denominators through any fixed
index. Finite support then contradicts the denominator descent. -/
theorem no_rational_weight {a : ℝ} {u : ℕ → ℕ} {m t N : ℕ} {b : ℤ → ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : b 0 = 1)
    (hzero : ∀ x < 0, b x = 0) (hfinite : ∀ x > (N : ℤ), b x = 0)
    (hu : u 0 = 0) (hpos : ∀ i < m, 0 < u (i + 1)) (ht : 0 < t)
    (hc : ∀ x : ℤ, Binary ((∑ k ∈ range (m + 1), b (x - u k)) + a * b (x - t)))
    (d : ℕ) (hd : 0 < d) (z : ℤ) : (d : ℝ) * a ≠ z := by
  intro he
  have aux (j : ℕ) : ∀ x : ℤ, x < j → Whole ((↑(d ^ j) : ℝ) * b x) := by
    induction j with
    | zero =>
      intro x hx
      exact ⟨0, by simp [hzero x (by omega)]⟩
    | succ j ih =>
      intro x hx
      have h := (whole_nat (d ^ (j+1))).mul (whole_binary (hc x))
      rw [sum_range_succ', hu, Nat.cast_zero, sub_zero, mul_add, mul_add, mul_sum] at h
      have hsum := whole_sum (fun k => (↑(d ^ (j + 1)) : ℝ) * b (x - u (k+1))) m
        (fun k hk => by
          have := hpos k hk
          rw [pow_succ', Nat.cast_mul, mul_assoc]
          exact (whole_nat d).mul (ih _ (by omega)))
      have hlight : Whole ((↑(d ^ (j + 1)) : ℝ) * (a * b (x - t))) := by
        rw [pow_succ, Nat.cast_mul, mul_assoc, ← mul_assoc (d : ℝ) a, mul_left_comm]
        exact (show Whole ((d : ℝ) * a) from ⟨z, he⟩).mul (ih _ (by omega))
      simpa using (h.sub hlight).sub hsum
  apply no_denominator ha ha' hb hc (d ^ (N+1)) (pow_pos hd _)
  intro x
  by_cases h : x ≤ N
  · exact aux _ x (by omega)
  exact ⟨0, by simp [hfinite x (by omega)]⟩

/-- Two finite positive-weight dice on natural numbers. On the first,
the labels `origin + u i` for i from zero to m have weight `high` and
`origin + t` has weight `light`. The partner has weight `q j` at each j in V.
Neither set of weights needs to be scaled to total one. -/
structure Dice where
  origin : ℕ
  m : ℕ
  u : ℕ → ℕ
  t : ℕ
  high : ℝ
  light : ℝ
  V : Finset ℕ
  q : ℕ → ℝ
  hu : u 0 = 0
  hpos : ∀ i < m, 0 < u (i + 1)
  ht : 0 < t
  hl : 0 < light
  hlt : light < high
  hV : V.Nonempty
  hq : ∀ j ∈ V, 0 < q j

namespace Dice

variable (R : Dice)

noncomputable section

/-- Sum of the raw products over every pair giving total n. -/
def total (n : ℤ) : ℝ :=
  (∑ i ∈ range (R.m + 1), ∑ j ∈ R.V,
      if (R.origin : ℤ) + R.u i + j = n then R.high * R.q j else 0) +
    ∑ j ∈ R.V, if (R.origin : ℤ) + R.t + j = n then R.light * R.q j else 0

/-- Constancy only at attainable totals. -/
def Uniform : Prop := ∀ m n : ℤ, R.total m ≠ 0 → R.total n ≠ 0 → R.total m = R.total n

/-- Least partner label. -/
def v := R.V.min' R.hV

/-- The raw partner translated to start at zero and extended by zero. -/
def shifted (x : ℤ) : ℝ :=
  ∑ j ∈ R.V, if (j : ℤ) = R.v + x then R.q j else 0

/-- Ratio of the lighter probability to the common higher probability. -/
def a := R.light / R.high

/-- Partner weights relative to the weight at the least label. -/
def b (x : ℤ) := R.shifted x / R.q R.v

private theorem high_pos : 0 < R.high := R.hl.trans R.hlt
private theorem first_pos : 0 < R.q R.v := R.hq _ (R.V.min'_mem R.hV)

private theorem shifted_zero : R.shifted 0 = R.q R.v := by
  have hv : R.v ∈ R.V := R.V.min'_mem R.hV
  simp [shifted, sum_ite_eq', hv]

private theorem shifted_neg (x : ℤ) (hx : x < 0) : R.shifted x = 0 := by
  apply sum_eq_zero
  intro j hj
  have hv : R.v ≤ j := R.V.min'_le _ hj
  exact ite_eq_right (by omega)

private theorem shifted_finite (x : ℤ) (hx : x > (R.V.max' R.hV : ℤ)) : R.shifted x = 0 := by
  apply sum_eq_zero
  intro j hj
  have hv := R.V.le_max' _ hj
  exact ite_eq_right (by omega)

private theorem row (x : ℤ) (k : ℕ) (c : ℝ) :
    (∑ j ∈ R.V, if (R.origin : ℤ) + k + j = R.origin + (R.v : ℤ) + x then c * R.q j else 0)
      = c * R.shifted (x - k) := by
  rw [shifted, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> split <;> first | rfl | omega | exact (mul_zero c).symm

private theorem translated_total (x : ℤ) :
    R.total (R.origin + (R.v : ℤ) + x) =
      (∑ i ∈ range (R.m + 1), R.high * R.shifted (x - R.u i)) +
      R.light * R.shifted (x - R.t) := by
  unfold total
  rw [R.row x R.t R.light]
  exact congrArg (· + _) (sum_congr rfl fun i _ => R.row x (R.u i) R.high)

private theorem least_total :
    R.total (R.origin + (R.v : ℤ) + 0) = R.high * R.q R.v := by
  rw [R.translated_total, sum_range_succ', sum_eq_zero, R.hu, Nat.cast_zero, sub_zero,
    R.shifted_zero, R.shifted_neg (0 - R.t) (by have := R.ht; omega)]
  · simp
  intro i hi
  have := R.hpos i (mem_range.mp hi)
  rw [R.shifted_neg _ (by omega), mul_zero]

private theorem scale (x : ℤ) :
    (R.high * R.q R.v) * ((∑ i ∈ range (R.m + 1), R.b (x - R.u i)) + R.a * R.b (x - R.t))
      = R.total (R.origin + (R.v : ℤ) + x) := by
  rw [R.translated_total, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [b, mul_assoc, mul_div_cancel₀ _ R.first_pos.ne']
  rw [a, b, ← mul_div_mul_comm, mul_div_cancel₀ _ (mul_pos R.high_pos R.first_pos).ne']

/-- The raw uniformity condition gives binary convolution coefficients, at
negative as well as nonnegative indices. -/
theorem convolution (h : R.Uniform) (x : ℤ) :
    Binary ((∑ i ∈ range (R.m + 1), R.b (x - R.u i)) + R.a * R.b (x - R.t)) := by
  have hp := (mul_pos R.high_pos R.first_pos).ne'
  by_cases hz : R.total (R.origin + (R.v : ℤ) + x) = 0
  · exact Or.inl ((mul_eq_zero.mp ((R.scale x).trans hz)).resolve_left hp)
  right
  apply mul_left_cancel₀ hp
  rw [R.scale, mul_one]
  exact (h _ _ hz (R.least_total ▸ hp)).trans R.least_total

theorem b_zero : R.b 0 = 1 := by rw [b, R.shifted_zero, div_self R.first_pos.ne']

theorem b_neg (x : ℤ) (hx : x < 0) : R.b x = 0 := by rw [b, R.shifted_neg _ hx, zero_div]

theorem b_nonneg (x : ℤ) : 0 ≤ R.b x := by
  apply div_nonneg _ R.first_pos.le
  refine sum_nonneg fun j hj => ?_
  split
  · exact (R.hq _ hj).le
  exact le_rfl

theorem a_pos : 0 < R.a := div_pos R.hl R.high_pos
theorem a_lt : R.a < 1 := (div_lt_one R.high_pos).mpr R.hlt

/-- In particular the least partner label carries maximum weight. -/
theorem b_le (h : R.Uniform) (x : ℤ) : R.b x ≤ 1 := by
  have hc := R.convolution h x
  rw [sum_range_succ', R.hu, Nat.cast_zero, sub_zero] at hc
  have hs := sum_nonneg (s := range R.m) (fun i _ => R.b_nonneg (x - R.u (i+1)))
  have hm := mul_nonneg R.a_pos.le (R.b_nonneg (x - R.t))
  rcases hc with hc | hc <;> linarith

/-- No positive integer multiple of the normalized lighter weight is integral. -/
theorem irrational (h : R.Uniform) (d : ℕ) (hd : 0 < d) (z : ℤ) :
    (d : ℝ) * R.a ≠ z := by
  apply no_rational_weight (N := R.V.max' R.hV) R.a_pos R.a_lt R.b_zero R.b_neg _
    R.hu R.hpos R.ht (R.convolution h) d hd z
  intro x hx
  rw [b, R.shifted_finite x hx, zero_div]

/-- The hypotheses on positions from OL, Theorems 1 and 2, in the orientation
where the lighter label is at least halfway along the span. -/
structure Shape : Prop where
  hmin : ∀ i < R.m, R.u i + R.u 1 ≤ R.u (i + 1)
  hsym : ∀ i ≤ R.m, R.u (R.m - i) + R.u i = R.u R.m
  hirreg : ∃ i : ℕ, i ≤ R.m ∧ R.u i ≠ i * R.u 1
  horient : R.u R.m ≤ 2 * R.t

/-- Number of shortest gaps before the first longer one. -/
def run (s : R.Shape) : ℕ := Nat.find s.hirreg - 1

private theorem run_data (s : R.Shape) :
    0 < R.run s ∧ R.run s < R.m ∧ 0 < R.u 1 ∧ R.run s * R.u 1 < R.t ∧
    (∀ i ≤ R.run s, R.u i = i * R.u 1) ∧
    (∀ i, R.run s < i → i ≤ R.m → (R.run s + 1) * R.u 1 < R.u i) := by
  let k := Nat.find s.hirreg
  have hk : k ≤ R.m ∧ R.u k ≠ k * R.u 1 := Nat.find_spec s.hirreg
  have hk' : 1 < k := by
    by_contra! hk'
    rcases (show k = 0 ∨ k = 1 by omega) with h | h
    · simp [h, R.hu] at hk
    · simp [h] at hk
  have kdef : k = R.run s + 1 := by unfold run; exact (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
  have hp : 0 < R.run s := by omega
  have hpm : R.run s < R.m := by omega
  have hr : 0 < R.u 1 := R.hpos 0 (by omega)
  have prefixRun (i : ℕ) (hi : i ≤ R.run s) : R.u i = i * R.u 1 := by
    by_contra he
    have : k ≤ i := Nat.find_min' s.hirreg ⟨by omega, he⟩
    omega
  have laterStrong : ∀ i, R.run s < i → i ≤ R.m → i * R.u 1 < R.u i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have h := s.hmin (R.run s) hpm
      rw [prefixRun _ le_rfl] at h
      rw [kdef, Nat.succ_mul] at hk
      rw [Nat.succ_mul]
      exact lt_of_le_of_ne h hk.2.symm
    | succ i _ ih =>
      intro him
      have := s.hmin i (by omega)
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have later (i : ℕ) (hi : R.run s < i) (him : i ≤ R.m) :
      (R.run s + 1) * R.u 1 < R.u i :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) (laterStrong i hi him)
  have hmid := s.hsym (R.run s) hpm.le
  rw [prefixRun _ le_rfl] at hmid
  have hpm' : R.run s < R.m - R.run s := by
    by_contra! he
    rw [prefixRun _ he, ← Nat.add_mul, Nat.sub_add_cancel hpm.le] at hmid
    exact (laterStrong R.m hpm le_rfl).ne hmid
  have := later _ hpm' (Nat.sub_le _ _)
  rw [Nat.succ_mul] at this
  have := s.horient
  exact ⟨hp, hpm, hr, by omega, prefixRun, later⟩

/-- Derive all normalized equations, including the non-half condition,
from the raw uniform sums and the positional hypotheses. -/
def normalized (h : R.Uniform) (s : R.Shape) : Setup where
  m := R.m
  p := R.run s
  r := R.u 1
  t := R.t
  u := R.u
  a := R.a
  b := R.b
  hp := (R.run_data s).1
  hpm := (R.run_data s).2.1.le
  hr := (R.run_data s).2.2.1
  ht := (R.run_data s).2.2.2.1
  hmin := s.hmin
  hrun := (R.run_data s).2.2.2.2.1
  hlater := (R.run_data s).2.2.2.2.2
  hsym := s.hsym
  ha := R.a_pos
  ha' := R.a_lt
  hhalf := by simpa using R.irrational h 2 (by decide) 1
  hzero := R.b_zero
  hneg := R.b_neg
  hb := R.b_nonneg
  hb' := R.b_le h
  hconv := R.convolution h

private theorem value_at (j : ℕ) :
    R.shifted j = if R.v + j ∈ R.V then R.q (R.v + j) else 0 := by
  unfold shifted
  simp only [← Nat.cast_add, Nat.cast_inj, sum_ite_eq']

/-- The forced partner labels have maximum probability in the original die. -/
theorem forced_partner (h : R.Uniform) (s : R.Shape) (j : ℕ)
    (hj : j < (R.run s + 1) * R.u 1)
    (hg : Generated {e | ∃ i < R.m, R.u (i + 1) = R.u i + R.u 1 + e} j) :
    R.v + j ∈ R.V ∧ ∀ y ∈ R.V, R.q y ≤ R.q (R.v + j) := by
  have hb : R.shifted j / R.q R.v = 1 := (R.normalized h s).forced j ⟨hj, hg⟩
  rw [div_eq_one_iff_eq R.first_pos.ne', R.value_at j] at hb
  split at hb
  · rename_i hmem
    refine ⟨hmem, ?_⟩
    intro y hy
    have hv : R.v ≤ y := R.V.min'_le _ hy
    have hz := R.b_le h (y - R.v : ℕ)
    rw [b, R.value_at, Nat.add_sub_of_le hv, ite_eq_left hy, div_le_one R.first_pos] at hz
    rwa [hb]
  exact (R.first_pos.ne hb).elim

/-- Even at arbitrary origins and with arbitrary positive partner weights,
there cannot be a unit gap one larger than the first. -/
theorem no_successor (h : R.Uniform) (s : R.Shape) (i : ℕ) (hi : i < R.m) :
    R.u (i + 1) ≠ R.u i + R.u 1 + 1 := by
  intro he
  apply (R.normalized h s).no_successor_gap
  exact ⟨i, hi, by simpa only [normalized, Nat.add_assoc] using he⟩

end
end Dice
end LetacGapExcess
