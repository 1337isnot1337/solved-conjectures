import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Erdős's aggregate inequality for maximal prefix power sums

For every sequence `z 0, z 1, …` of complex numbers of modulus one and every `n ≥ 1`,
the sum over `1 ≤ k ≤ n` of `max_{1 ≤ m ≤ n} ‖∑_{j < m} z j ^ k‖` is strictly larger than
`n log n / (2π)` (`aggregate_max_bound`).  The same strict bound holds for the suprema over
all prefix lengths (`aggregate_prefix_bound`) and for the limit superiors
(`aggregate_limsup_bound`).  All three follow from a finite estimate for `n` points with
arbitrary centres (`finite_estimate`).  For the rotation `z j = exp (2πi (j+1) √2)` the sum
of all suprema through `n` is at most `4 n H_n` (`rotation_upper_bound`).

Written proof: `results/erdos-aggregate-power-sums/PROOF.md`.  The written proof takes the
matrix `(D D*)^{-1/2}` and shows that its entries are nonnegative by a binomial series.  Here
the matrix is given by its sine expansion, and nonnegativity of the entries is proved by a
finite cotangent identity.

Throughout, `q = n + 1`, and the index `i < n` stands for the written index `i + 1`.
-/

open Finset Real
open scoped ENNReal Topology ComplexConjugate

namespace ErdosAggregatePowerSums

/-! ## Trigonometric sums -/

/-- The angle `(l + 1) π / (n + 1)`. -/
noncomputable def ang (n l : ℕ) : ℝ := ((l : ℝ) + 1) * π / ((n : ℝ) + 1)

lemma sin_int_mul_pi_div_ne_zero {d : ℤ} {N : ℕ} (hd : d ≠ 0) (h : d.natAbs < N) :
    Real.sin ((d : ℝ) * π / N) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := Real.sin_eq_zero_iff.mp h0
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have h1 : (c : ℝ) * N = d := by
    rw [eq_div_iff hN] at hc
    have : ((c : ℝ) * N) * π = (d : ℝ) * π := by linarith
    exact mul_right_cancel₀ Real.pi_ne_zero this
  have h2 : c * (N : ℤ) = d := by exact_mod_cast h1
  have h3 : N ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left c h2) |>.trans
    (by simp)
  have := Nat.le_of_dvd (by omega) h3
  omega

/-- Telescoped sum of cosines at the integer angles. -/
lemma two_sin_mul_sum_cos (x : ℝ) (N : ℕ) :
    2 * Real.sin (x / 2) * ∑ i ∈ range N, Real.cos (i * x)
      = Real.sin (N * x - x / 2) + Real.sin (x / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : (((N + 1 : ℕ) : ℝ)) * x - x / 2 = N * x + x / 2 := by push_cast; ring
    rw [h1, Real.sin_add, Real.sin_sub]
    ring

/-- Telescoped sum of sines at the integer angles. -/
lemma two_sin_mul_sum_sin (x : ℝ) (N : ℕ) :
    2 * Real.sin (x / 2) * ∑ i ∈ range N, Real.sin (i * x)
      = Real.cos (x / 2) - Real.cos (N * x - x / 2) := by
  induction N with
  | zero => simp [Real.cos_neg]
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : (((N + 1 : ℕ) : ℝ)) * x - x / 2 = N * x + x / 2 := by push_cast; ring
    rw [h1, Real.cos_add, Real.cos_sub]
    ring

/-- Telescoped sum of cosines at the half-integer angles. -/
lemma two_sin_mul_sum_cos_half (x : ℝ) (N : ℕ) :
    2 * Real.sin (x / 2) * ∑ i ∈ range N, Real.cos (((i : ℝ) + 1 / 2) * x)
      = Real.sin (N * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : (((N + 1 : ℕ) : ℝ)) * x = ((N : ℝ) + 1 / 2) * x + x / 2 := by push_cast; ring
    have h2 : (N : ℝ) * x = ((N : ℝ) + 1 / 2) * x - x / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

lemma sum_cos_int {n : ℕ} {d : ℤ} (hd : d ≠ 0) (h : d.natAbs < 2 * (n + 1)) :
    ∑ i ∈ range (n + 1), Real.cos (i * ((d : ℝ) * π / ((n : ℝ) + 1)))
      = (1 - Real.cos (d * π)) / 2 := by
  set x : ℝ := (d : ℝ) * π / ((n : ℝ) + 1) with hx
  have hs : Real.sin (x / 2) ≠ 0 := by
    have := sin_int_mul_pi_div_ne_zero hd h
    have e : (d : ℝ) * π / ((2 * (n + 1) : ℕ) : ℝ) = x / 2 := by
      rw [hx]; push_cast; field_simp
    rwa [e] at this
  have hq : ((n + 1 : ℕ) : ℝ) * x = d * π := by
    rw [hx]; push_cast; field_simp
  have key := two_sin_mul_sum_cos x (n + 1)
  rw [hq, Real.sin_sub, Real.sin_int_mul_pi] at key
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) ?_
  rw [key]
  ring

/-- Orthogonality of the sine system. -/
lemma sin_orth {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ l ∈ range n, Real.sin (((a : ℝ) + 1) * ang n l) * Real.sin (((b : ℝ) + 1) * ang n l)
      = if a = b then ((n : ℝ) + 1) / 2 else 0 := by
  have hshift : ∑ l ∈ range n, Real.sin (((a : ℝ) + 1) * ang n l)
        * Real.sin (((b : ℝ) + 1) * ang n l)
      = ∑ i ∈ range (n + 1),
          (Real.cos (i * ((((a : ℤ) - b : ℤ) : ℝ) * π / ((n : ℝ) + 1)))
            - Real.cos (i * ((((a : ℤ) + b + 2 : ℤ) : ℝ) * π / ((n : ℝ) + 1)))) / 2 := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, sub_self, zero_div, add_zero]
    refine sum_congr rfl fun l _ => ?_
    have e1 : ((l + 1 : ℕ) : ℝ) * ((((a : ℤ) - b : ℤ) : ℝ) * π / ((n : ℝ) + 1))
        = ((a : ℝ) + 1) * ang n l - ((b : ℝ) + 1) * ang n l := by
      unfold ang; push_cast; ring
    have e2 : ((l + 1 : ℕ) : ℝ) * ((((a : ℤ) + b + 2 : ℤ) : ℝ) * π / ((n : ℝ) + 1))
        = ((a : ℝ) + 1) * ang n l + ((b : ℝ) + 1) * ang n l := by
      unfold ang; push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  rw [hshift, ← sum_div, sum_sub_distrib]
  rw [sum_cos_int (d := (a : ℤ) + b + 2) (by omega) (by omega)]
  split_ifs with hab
  · subst hab
    have e : ((((a : ℤ) + a + 2 : ℤ)) : ℝ) * π = ((a + 1 : ℕ) : ℤ) * (2 * π) := by
      push_cast; ring
    rw [e, Real.cos_int_mul_two_pi]
    simp
  · rw [sum_cos_int (d := (a : ℤ) - b) (by omega) (by omega)]
    have e : (((a : ℤ) + b + 2 : ℤ) : ℝ) * π
        = (((a : ℤ) - b : ℤ) : ℝ) * π + ((b + 1 : ℕ) : ℤ) * (2 * π) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi]
    ring

/-- Orthogonality of the half-integer cosine system. -/
lemma cos_orth {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ m ∈ range (n + 1), Real.cos (((m : ℝ) + 1 / 2) * ang n a)
        * Real.cos (((m : ℝ) + 1 / 2) * ang n b)
      = if a = b then ((n : ℝ) + 1) / 2 else 0 := by
  have zero : ∀ d : ℤ, d ≠ 0 → d.natAbs < 2 * (n + 1) →
      ∑ m ∈ range (n + 1), Real.cos (((m : ℝ) + 1 / 2) * ((d : ℝ) * π / ((n : ℝ) + 1)))
        = 0 := by
    intro d hd h
    set x : ℝ := (d : ℝ) * π / ((n : ℝ) + 1) with hx
    have hs : Real.sin (x / 2) ≠ 0 := by
      have := sin_int_mul_pi_div_ne_zero hd h
      have e : (d : ℝ) * π / ((2 * (n + 1) : ℕ) : ℝ) = x / 2 := by
        rw [hx]; push_cast; field_simp
      rwa [e] at this
    have hq : ((n + 1 : ℕ) : ℝ) * x = d * π := by
      rw [hx]; push_cast; field_simp
    have key := two_sin_mul_sum_cos_half x (n + 1)
    rw [hq, Real.sin_int_mul_pi] at key
    exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero two_ne_zero hs)
  have hsplit : ∑ m ∈ range (n + 1), Real.cos (((m : ℝ) + 1 / 2) * ang n a)
        * Real.cos (((m : ℝ) + 1 / 2) * ang n b)
      = ∑ m ∈ range (n + 1),
          (Real.cos (((m : ℝ) + 1 / 2) * ((((a : ℤ) - b : ℤ) : ℝ) * π / ((n : ℝ) + 1)))
            + Real.cos (((m : ℝ) + 1 / 2)
                * ((((a : ℤ) + b + 2 : ℤ) : ℝ) * π / ((n : ℝ) + 1)))) / 2 := by
    refine sum_congr rfl fun m _ => ?_
    have e1 : ((m : ℝ) + 1 / 2) * ((((a : ℤ) - b : ℤ) : ℝ) * π / ((n : ℝ) + 1))
        = ((m : ℝ) + 1 / 2) * ang n a - ((m : ℝ) + 1 / 2) * ang n b := by
      unfold ang; push_cast; ring
    have e2 : ((m : ℝ) + 1 / 2) * ((((a : ℤ) + b + 2 : ℤ) : ℝ) * π / ((n : ℝ) + 1))
        = ((m : ℝ) + 1 / 2) * ang n a + ((m : ℝ) + 1 / 2) * ang n b := by
      unfold ang; push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  rw [hsplit, ← sum_div, sum_add_distrib, zero ((a : ℤ) + b + 2) (by omega) (by omega)]
  split_ifs with hab
  · subst hab
    simp
  · rw [zero ((a : ℤ) - b) (by omega) (by omega)]
    simp

/-! ## The matrix -/

/-- The eigenvalue `1 / (2 sin ((l+1) π / (2 (n+1))))`. -/
noncomputable def lam (n l : ℕ) : ℝ := 1 / (2 * Real.sin (ang n l / 2))

/-- The entries of `(D D*)^{-1/2}`, written in the sine eigenbasis. -/
noncomputable def P (n i j : ℕ) : ℝ :=
  2 / ((n : ℝ) + 1) * ∑ l ∈ range n,
    lam n l * (Real.sin (((i : ℝ) + 1) * ang n l) * Real.sin (((j : ℝ) + 1) * ang n l))

lemma ang_half {n l : ℕ} (hl : l < n) :
    ((l : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.sin (ang n l / 2) := by
  have h1 : ang n l / 2 ≤ π / 2 := by
    have : ang n l ≤ π := by
      unfold ang
      rw [div_le_iff₀ (by positivity), mul_comm π]
      have : (l : ℝ) ≤ n := by exact_mod_cast hl.le
      exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
    linarith
  have h0 : 0 ≤ ang n l / 2 := by unfold ang; positivity
  have := Real.mul_le_sin h0 h1
  have e : 2 / π * (ang n l / 2) = ((l : ℝ) + 1) / ((n : ℝ) + 1) := by
    unfold ang; field_simp
  rwa [e] at this

lemma sin_half_pos {n l : ℕ} (hl : l < n) : 0 < Real.sin (ang n l / 2) :=
  lt_of_lt_of_le (by positivity) (ang_half hl)

lemma lam_nonneg {n l : ℕ} (hl : l < n) : 0 ≤ lam n l := by
  have := sin_half_pos hl
  unfold lam; positivity

lemma lam_le {n l : ℕ} (hl : l < n) : lam n l ≤ ((n : ℝ) + 1) / 2 := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ Real.sin (ang n l / 2) :=
    le_trans (by gcongr; simp) (ang_half hl)
  unfold lam
  rw [div_le_iff₀ (by have := sin_half_pos hl; positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

lemma le_lam {n l : ℕ} (hl : l < n) : ((n : ℝ) + 1) / π * (1 / ((l : ℝ) + 1)) ≤ lam n l := by
  have h0 : 0 ≤ ang n l / 2 := by unfold ang; positivity
  have h1 : Real.sin (ang n l / 2) ≤ ang n l / 2 := Real.sin_le h0
  have h2 := sin_half_pos hl
  have e : ((n : ℝ) + 1) / π * (1 / ((l : ℝ) + 1)) = 1 / (2 * (ang n l / 2)) := by
    unfold ang; field_simp
  rw [e]
  unfold lam
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### Nonnegativity of the entries -/

/-- The cosine transform of the eigenvalues. -/
noncomputable def F (n : ℕ) (d : ℤ) : ℝ :=
  ∑ l ∈ range n, Real.cos ((d : ℝ) * ang n l) / Real.sin (ang n l / 2)

lemma F_reflect (n : ℕ) (d : ℤ) : F n (2 * (n + 1) - d) = F n d := by
  unfold F
  refine sum_congr rfl fun l _ => ?_
  have e : (((2 * ((n : ℤ) + 1) - d : ℤ)) : ℝ) * ang n l
      = ((l + 1 : ℕ) : ℤ) * (2 * π) - (d : ℝ) * ang n l := by
    unfold ang; push_cast; field_simp
  rw [e, Real.cos_int_mul_two_pi_sub]

lemma F_neg (n : ℕ) (d : ℤ) : F n (-d) = F n d := by
  unfold F
  simp [neg_mul, Real.cos_neg]

/-- A sine sum at a half-integer multiple of `π / (n+1)`. -/
lemma sum_sin_half (n d : ℕ) (hd : d < n + 1) :
    ∑ l ∈ range n, Real.sin (((d : ℝ) + 1 / 2) * ang n l)
      = (Real.cot (((d : ℝ) + 1 / 2) * π / ((n : ℝ) + 1) / 2) - Real.cos (d * π)) / 2 := by
  set x : ℝ := ((d : ℝ) + 1 / 2) * π / ((n : ℝ) + 1) with hx
  have hxpos : 0 < x := by positivity
  have hxlt : x < 2 * π := by
    rw [hx, div_lt_iff₀ (by positivity)]
    have : (d : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hd
    nlinarith [Real.pi_pos]
  have hs : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsum : ∑ l ∈ range n, Real.sin (((d : ℝ) + 1 / 2) * ang n l)
      = ∑ i ∈ range (n + 1), Real.sin (i * x) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, add_zero]
    refine sum_congr rfl fun l _ => ?_
    congr 1
    rw [hx]; unfold ang; push_cast; ring
  have hq : ((n + 1 : ℕ) : ℝ) * x = d * π + π / 2 := by
    rw [hx]; push_cast; field_simp
  have key := two_sin_mul_sum_sin x (n + 1)
  have e : Real.cos (d * π + π / 2 - x / 2) = Real.cos (d * π) * Real.sin (x / 2) := by
    rw [Real.cos_sub, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi]
    ring
  rw [hq, e, ← hsum] at key
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) ?_
  rw [key, Real.cot_eq_cos_div_sin]
  field_simp

lemma F_step (n d : ℕ) (hd : d + 2 ≤ n + 1) : F n (d + 2) ≤ F n d := by
  have hdiff : F n d - F n (d + 2)
      = 2 * ((∑ l ∈ range n, Real.sin (((d : ℝ) + 1 / 2) * ang n l))
        + ∑ l ∈ range n, Real.sin ((((d + 1 : ℕ) : ℝ) + 1 / 2) * ang n l)) := by
    unfold F
    rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hs := (sin_half_pos (mem_range.mp hl)).ne'
    set φ := ang n l with hφ
    have e1 : (((d : ℤ)) : ℝ) * φ = ((d : ℝ) + 1) * φ - φ := by push_cast; ring
    have e2 : ((((d : ℤ) + 2 : ℤ)) : ℝ) * φ = ((d : ℝ) + 1) * φ + φ := by push_cast; ring
    have e3 : ((d : ℝ) + 1 / 2) * φ = ((d : ℝ) + 1) * φ - φ / 2 := by ring
    have e4 : (((d + 1 : ℕ) : ℝ) + 1 / 2) * φ = ((d : ℝ) + 1) * φ + φ / 2 := by
      push_cast; ring
    have e5 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [e1, e2, e3, e4, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, e5]
    field_simp
    ring
  have hcot : ∀ e : ℕ, e < n + 1 →
      0 ≤ Real.cot (((e : ℝ) + 1 / 2) * π / ((n : ℝ) + 1) / 2) := by
    intro e he
    have h1 : ((e : ℝ) + 1 / 2) * π / ((n : ℝ) + 1) ≤ π := by
      rw [div_le_iff₀ (by positivity), mul_comm π]
      have : (e : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp he
      exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
    have h0 : 0 ≤ ((e : ℝ) + 1 / 2) * π / ((n : ℝ) + 1) := by positivity
    rw [Real.cot_eq_cos_div_sin]
    apply div_nonneg
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : Real.cos (((d + 1 : ℕ) : ℝ) * π) = -Real.cos (d * π) := by
    rw [Nat.cast_add_one, add_one_mul, Real.cos_add_pi]
  rw [sum_sin_half n d (by omega), sum_sin_half n (d + 1) (by omega), hcos] at hdiff
  have := hcot d (by omega)
  have := hcot (d + 1) (by omega)
  linarith

lemma F_mono (n a t : ℕ) (h : a + 2 * t ≤ n + 1) : F n ((a : ℤ) + 2 * t) ≤ F n a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := F_step n (a + 2 * t) (by omega)
    push_cast at h1 ⊢
    rw [show (a : ℤ) + 2 * (t + 1) = a + 2 * t + 2 by ring]
    exact h1.trans (ih (by omega))

lemma P_eq (n i j : ℕ) :
    P n i j = (F n ((i : ℤ) - j) - F n ((i : ℤ) + j + 2)) / (2 * ((n : ℝ) + 1)) := by
  unfold P F lam
  rw [← sum_sub_distrib, sum_div, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hs := (sin_half_pos (mem_range.mp hl)).ne'
  have e1 : ((((i : ℤ) - j : ℤ)) : ℝ) * ang n l
      = ((i : ℝ) + 1) * ang n l - ((j : ℝ) + 1) * ang n l := by push_cast; ring
  have e2 : ((((i : ℤ) + j + 2 : ℤ)) : ℝ) * ang n l
      = ((i : ℝ) + 1) * ang n l + ((j : ℝ) + 1) * ang n l := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]
  field_simp
  ring

/-- All entries of the matrix are nonnegative. -/
lemma P_nonneg {n i j : ℕ} (hi : i < n) (hj : j < n) : 0 ≤ P n i j := by
  rw [P_eq]
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg]
  set a : ℕ := ((i : ℤ) - j).natAbs with ha
  have hF : F n ((i : ℤ) - j) = F n a := by
    rcases Int.natAbs_eq ((i : ℤ) - j) with h | h
    · rw [ha, ← h]
    · conv_lhs => rw [h, F_neg]
  rw [hF]
  rcases le_or_gt (i + j + 2) (n + 1) with h | h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, i + j + 2 = a + 2 * t := ⟨min i j + 1, by omega⟩
    have e : (i : ℤ) + j + 2 = a + 2 * t := by exact_mod_cast ht
    rw [e]
    exact F_mono n a t (by omega)
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * (n + 1) - (i + j + 2) = a + 2 * t :=
      ⟨n - max i j, by omega⟩
    have e : (i : ℤ) + j + 2 = 2 * (n + 1) - (a + 2 * t) := by omega
    rw [e, F_reflect]
    exact F_mono n a t (by omega)

/-! ### The quadratic form -/

/-- The sine transform. -/
noncomputable def sineT (n : ℕ) (w : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ i ∈ range n, (Real.sin (((i : ℝ) + 1) * ang n l) : ℂ) * w i

/-- The quadratic form `w* P w`. -/
noncomputable def Q (n : ℕ) (w : ℕ → ℂ) : ℝ :=
  2 / ((n : ℝ) + 1) * ∑ l ∈ range n, lam n l * ‖sineT n w l‖ ^ 2

lemma norm_sq_sum_mul (s : Finset ℕ) (c : ℕ → ℝ) (w : ℕ → ℂ) :
    ‖∑ i ∈ s, (c i : ℂ) * w i‖ ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (w i * conj (w j)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

lemma Q_eq (n : ℕ) (w : ℕ → ℂ) :
    Q n w = ∑ i ∈ range n, ∑ j ∈ range n, P n i j * (w i * conj (w j)).re := by
  unfold Q sineT P
  simp only [norm_sq_sum_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

/-- Parseval's identity for the sine transform. -/
lemma sum_sineT (n : ℕ) (w : ℕ → ℂ) :
    ∑ l ∈ range n, ‖sineT n w l‖ ^ 2 = ((n : ℝ) + 1) / 2 * ∑ i ∈ range n, ‖w i‖ ^ 2 := by
  unfold sineT
  simp only [norm_sq_sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have : ∀ j ∈ range n, ∑ l ∈ range n,
      Real.sin (((i : ℝ) + 1) * ang n l) * Real.sin (((j : ℝ) + 1) * ang n l)
        * (w i * conj (w j)).re
      = if i = j then ((n : ℝ) + 1) / 2 * ‖w i‖ ^ 2 else 0 := by
    intro j hj
    rw [← sum_mul, sin_orth (mem_range.mp hi) (mem_range.mp hj)]
    split_ifs with h
    · subst h
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · rw [zero_mul]
  rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hi]

/-- Bessel's inequality for the half-integer cosine system. -/
lemma sum_cosT_le (n : ℕ) (u : ℕ → ℂ) :
    ∑ l ∈ range n, ‖∑ m ∈ range (n + 1), (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m‖ ^ 2
      ≤ ((n : ℝ) + 1) / 2 * ∑ m ∈ range (n + 1), ‖u m‖ ^ 2 := by
  set r : ℝ := Real.sqrt (((n : ℝ) + 1) / 2) with hr
  have hr2 : r ^ 2 = ((n : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let e : Fin n → EuclideanSpace ℂ (Fin (n + 1)) := fun l =>
    WithLp.toLp 2 fun m => ((Real.cos ((((m : ℕ) : ℝ) + 1 / 2) * ang n l) / r : ℝ) : ℂ)
  let v : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 fun m => u m
  have hinner : ∀ (l : Fin n) (y : EuclideanSpace ℂ (Fin (n + 1))),
      inner ℂ (e l) y = ∑ m : Fin (n + 1),
        ((Real.cos ((((m : ℕ) : ℝ) + 1 / 2) * ang n l) / r : ℝ) : ℂ) * y m := by
    intro l y
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun m _ => ?_
    simp only [e, RCLike.inner_apply, Complex.conj_ofReal]
    rw [mul_comm]
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [hinner]
    have : ∑ m : Fin (n + 1),
        ((Real.cos ((((m : ℕ) : ℝ) + 1 / 2) * ang n a) / r : ℝ) : ℂ) * e b m
        = (((∑ m ∈ range (n + 1), Real.cos (((m : ℝ) + 1 / 2) * ang n a)
            * Real.cos (((m : ℝ) + 1 / 2) * ang n b)) / r ^ 2 : ℝ) : ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => Real.cos (((m : ℝ) + 1 / 2) * ang n a)
        * Real.cos (((m : ℝ) + 1 / 2) * ang n b)), sum_div, Complex.ofReal_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [e]
      rw [← Complex.ofReal_mul, div_mul_div_comm, sq]
    rw [this, cos_orth a.2 b.2, hr2]
    by_cases h : a = b
    · subst h
      have : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
      rw [ite_eq_left rfl, ite_eq_left rfl, div_self this, Complex.ofReal_one]
    · rw [ite_eq_right (fun hh => h (Fin.ext hh)), ite_eq_right h, zero_div, Complex.ofReal_zero]
  have hb := horth.sum_inner_products_le v (s := univ)
  have hv : ‖v‖ ^ 2 = ∑ m ∈ range (n + 1), ‖u m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fin.sum_univ_eq_sum_range (fun m => ‖u m‖ ^ 2) (n + 1)
  have hl : ∀ l : Fin n, ‖inner ℂ (e l) v‖ ^ 2
      = ‖∑ m ∈ range (n + 1), (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m‖ ^ 2
        / r ^ 2 := by
    intro l
    have : inner ℂ (e l) v
        = (∑ m ∈ range (n + 1), (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m)
          / (r : ℂ) := by
      rw [hinner, ← Fin.sum_univ_eq_sum_range
        (fun m : ℕ => (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m), sum_div]
      refine sum_congr rfl fun m _ => ?_
      simp only [v]
      rw [Complex.ofReal_div]
      ring
    rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  simp only [hl] at hb
  rw [← sum_div, hv, div_le_iff₀ (by positivity), hr2, mul_comm] at hb
  rwa [Fin.sum_univ_eq_sum_range (fun l => ‖∑ m ∈ range (n + 1),
    (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m‖ ^ 2)] at hb

/-- The bound for the form on a difference vector, `‖P D‖ = 1`. -/
lemma Q_diff_le (n : ℕ) (u : ℕ → ℂ) :
    Q n (fun i => u (i + 1) - u i)
      ≤ Real.sqrt (∑ i ∈ range n, ‖u (i + 1) - u i‖ ^ 2)
        * Real.sqrt (∑ m ∈ range (n + 1), ‖u m‖ ^ 2) := by
  set x : ℕ → ℂ := fun i => u (i + 1) - u i with hx
  set d : ℕ → ℂ := fun l =>
    ∑ m ∈ range (n + 1), (Real.cos (((m : ℝ) + 1 / 2) * ang n l) : ℂ) * u m with hd
  have htr : ∀ l < n, sineT n x l = -(2 * (Real.sin (ang n l / 2) : ℂ)) * d l := by
    intro l _
    set s : ℕ → ℂ := fun m => (Real.sin ((m : ℝ) * ang n l) : ℂ) with hs
    have s0 : s 0 = 0 := by simp [hs]
    have sq0 : s (n + 1) = 0 := by
      have : ((n + 1 : ℕ) : ℝ) * ang n l = ((l + 1 : ℕ) : ℝ) * π := by
        unfold ang; push_cast; field_simp
      simp only [hs, this, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have h1 : ∑ i ∈ range n, s (i + 1) * u (i + 1) = ∑ m ∈ range (n + 1), s m * u m := by
      rw [sum_range_succ' (fun m => s m * u m), s0, zero_mul, add_zero]
    have h2 : ∑ i ∈ range n, s (i + 1) * u i = ∑ m ∈ range (n + 1), s (m + 1) * u m := by
      rw [sum_range_succ (fun m => s (m + 1) * u m), sq0, zero_mul, add_zero]
    have h3 : sineT n x l = ∑ m ∈ range (n + 1), (s m - s (m + 1)) * u m := by
      have : sineT n x l = ∑ i ∈ range n, (s (i + 1) * u (i + 1) - s (i + 1) * u i) := by
        unfold sineT
        refine sum_congr rfl fun i _ => ?_
        simp only [hx, hs, Nat.cast_add_one]
        ring
      rw [this, sum_sub_distrib, h1, h2, ← sum_sub_distrib]
      exact sum_congr rfl fun m _ => (sub_mul _ _ _).symm
    rw [h3, hd, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have key : Real.sin ((m : ℝ) * ang n l) - Real.sin (((m + 1 : ℕ) : ℝ) * ang n l)
        = -(2 * Real.sin (ang n l / 2)) * Real.cos (((m : ℝ) + 1 / 2) * ang n l) := by
      have a1 : (m : ℝ) * ang n l = ((m : ℝ) + 1 / 2) * ang n l - ang n l / 2 := by ring
      have a2 : ((m + 1 : ℕ) : ℝ) * ang n l = ((m : ℝ) + 1 / 2) * ang n l + ang n l / 2 := by
        push_cast; ring
      rw [a1, a2, Real.sin_sub, Real.sin_add]
      ring
    have := congrArg (fun t : ℝ => (t : ℂ)) key
    push_cast at this
    simp only [hs]
    push_cast
    rw [this]
    ring
  have hterm : ∀ l ∈ range n, lam n l * ‖sineT n x l‖ ^ 2 = ‖sineT n x l‖ * ‖d l‖ := by
    intro l hl
    have hpos := sin_half_pos (mem_range.mp hl)
    have : ‖sineT n x l‖ = 2 * Real.sin (ang n l / 2) * ‖d l‖ := by
      rw [htr l (mem_range.mp hl), norm_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, RCLike.norm_ofNat]
    rw [this]
    unfold lam
    field_simp
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt (range n) (fun l => ‖sineT n x l‖) (fun l => ‖d l‖)
  have h2 : Real.sqrt (∑ l ∈ range n, ‖d l‖ ^ 2)
      ≤ Real.sqrt (((n : ℝ) + 1) / 2 * ∑ m ∈ range (n + 1), ‖u m‖ ^ 2) :=
    Real.sqrt_le_sqrt (sum_cosT_le n u)
  rw [sum_sineT] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by positivity
  rw [Real.sqrt_mul hq, Real.sqrt_mul hq, mul_mul_mul_comm, Real.mul_self_sqrt hq] at h3
  unfold Q
  rw [sum_congr rfl hterm]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp
  ring

/-! ## The finite estimate -/

/-- The power sum `S_m(k)` of the first `m` points. -/
noncomputable def S (z : ℕ → ℂ) (k m : ℕ) : ℂ := ∑ j ∈ range m, z j ^ k

/-- The root mean square distance of `S_0(k), …, S_n(k)` from `b`. -/
noncomputable def R (z : ℕ → ℂ) (n k : ℕ) (b : ℂ) : ℝ :=
  Real.sqrt ((∑ m ∈ range (n + 1), ‖S z k m - b‖ ^ 2) / ((n : ℝ) + 1))

lemma sum_sum_dist (f : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ range N, ∑ b ∈ range N, f (Nat.dist a b)
      = N * f 0 + 2 * ∑ k ∈ range N, ((N : ℝ) - k) * f k - 2 * N * f 0 := by
  have hrow : ∀ N : ℕ, ∑ a ∈ range N, f (Nat.dist a N) = ∑ k ∈ range N, f (k + 1) := by
    intro N
    rw [← sum_range_reflect (fun k => f (k + 1)) N]
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.mp ha
    rw [Nat.dist_eq_sub_of_le (by omega)]
    congr 1
    omega
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ b ∈ range N, f (Nat.dist N b) = ∑ k ∈ range N, f (k + 1) := by
      rw [← hrow N]
      exact sum_congr rfl fun b _ => by rw [Nat.dist_comm]
    have h2 : ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f (Nat.dist a b)
        = (∑ a ∈ range N, ∑ b ∈ range N, f (Nat.dist a b))
          + 2 * ∑ k ∈ range N, f (k + 1) + f 0 := by
      simp only [sum_range_succ, sum_add_distrib]
      rw [hrow N, h1, Nat.dist_self]
      ring
    have h3 : ∑ k ∈ range (N + 1), (((N + 1 : ℕ) : ℝ) - k) * f k
        = (∑ k ∈ range N, ((N : ℝ) - k) * f k) + (∑ k ∈ range N, f (k + 1)) + f 0 := by
      have : ∑ k ∈ range (N + 1), (((N + 1 : ℕ) : ℝ) - k) * f k
          = (∑ k ∈ range (N + 1), ((N : ℝ) - k) * f k) + ∑ k ∈ range (N + 1), f k := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by push_cast; ring
      rw [this, sum_range_succ (fun k => ((N : ℝ) - k) * f k), sum_range_succ' f]
      ring
    rw [h2, h3, ih]
    push_cast
    ring

/-- The diagonal of the Fejér-kernel pairing is at most the whole pairing. -/
lemma fejer_le {n : ℕ} {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ((n : ℝ) + 1) ^ 2 * ∑ i ∈ range n, P n i i
      ≤ ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
          Q n (fun i => z i ^ Nat.dist a b) := by
  have hone : ∀ j, z j * conj (z j) = 1 := by
    intro j
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  set K : ℕ → ℕ → ℝ := fun i j =>
    ‖∑ a ∈ range (n + 1), (z i * conj (z j)) ^ a‖ ^ 2 with hK
  have hdiag : ∀ i, K i i = ((n : ℝ) + 1) ^ 2 := by
    intro i
    simp only [hK, hone, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    push_cast
    ring
  have hle : ((n : ℝ) + 1) ^ 2 * ∑ i ∈ range n, P n i i
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, P n i j * K i j := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm, ← hdiag i]
    exact single_le_sum (f := fun j => P n i j * K i j)
      (fun j hj => mul_nonneg (P_nonneg (mem_range.mp hi) (mem_range.mp hj)) (sq_nonneg _)) hi
  refine hle.trans_eq ?_
  have hpow : ∀ (i j a b : ℕ),
      ((z i * conj (z j)) ^ a * conj ((z i * conj (z j)) ^ b)).re
        = (z i ^ Nat.dist a b * conj (z j ^ Nat.dist a b)).re := by
    intro i j a b
    have main : ∀ c e : ℕ, (z i * conj (z j)) ^ (e + c) * conj ((z i * conj (z j)) ^ e)
        = z i ^ c * conj (z j ^ c) := by
      intro c e
      have h : (z i * conj (z j)) * conj (z i * conj (z j)) = 1 := by
        rw [map_mul, Complex.conj_conj, mul_mul_mul_comm, hone, one_mul, mul_comm, hone]
      rw [pow_add, map_pow, mul_right_comm, ← mul_pow, h, one_pow, one_mul, mul_pow, map_pow]
    rcases le_total b a with hab | hab
    · rw [Nat.dist_eq_sub_of_le_right hab]
      conv_lhs => rw [← Nat.add_sub_cancel' hab, main]
    · rw [Nat.dist_eq_sub_of_le hab, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
      conv_lhs => rw [← Nat.add_sub_cancel' hab, main]
  have hKexp : ∀ i j, K i j = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
      (z i ^ Nat.dist a b * conj (z j ^ Nat.dist a b)).re := by
    intro i j
    simp only [hK]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact sum_congr rfl fun b _ => hpow i j a b
  simp only [Q_eq, hKexp, mul_sum]
  symm
  calc _ = ∑ a ∈ range (n + 1), ∑ i ∈ range n, ∑ b ∈ range (n + 1), ∑ j ∈ range n,
            P n i j * (z i ^ Nat.dist a b * conj (z j ^ Nat.dist a b)).re := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]

/-- The lower bound `H_n ≥ log n + 1/2 + 1/(2n)`. -/
lemma log_le_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.log n + 1 / 2 + 1 / (2 * (n : ℝ)) ≤ ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set x : ℝ := ((n : ℝ) + 1) / n with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hn0]; linarith
    have h1 : Real.log x ≤ Real.sinh (Real.log x) :=
      Real.self_le_sinh_iff.mpr (Real.log_nonneg hx1)
    rw [Real.sinh_log (by linarith)] at h1
    have h2 : Real.log x = Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [hx, Real.log_div (by positivity) hn0.ne']
    have h3 : (x - x⁻¹) / 2 = 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
      rw [hx]; field_simp; ring
    have h4 : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
    rw [sum_range_succ, Nat.cast_add_one, h4]
    linarith

/-- The right side of the finite estimate (F). -/
noncomputable def bound (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) / n) *
    (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))

/-- The second inequality of (F): the right side exceeds `(n + 1) log n`. -/
lemma lt_bound {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) + 1) * Real.log n < bound n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set H := ∑ k ∈ range n, 1 / ((k : ℝ) + 1) with hH
  have h1 := log_le_harmonic hn
  rw [← hH] at h1
  have h2 : (2 : ℝ) ≤ ((n : ℝ) + 1) * (1 / 2 + 1 / (2 * (n : ℝ))) := by
    have e : ((n : ℝ) + 1) * (1 / 2 + 1 / (2 * (n : ℝ))) = ((n : ℝ) + 1) ^ 2 / (2 * n) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have h3 : π * n / (2 * ((n : ℝ) + 1)) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h4 : ((n : ℝ) + 1) * Real.log n < ((n : ℝ) + 1) * H - π * n / (2 * ((n : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    nlinarith
  have h5 : 1 ≤ Real.sqrt (((n : ℝ) + 1) / n) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hn0]; linarith
  have h6 : 0 ≤ ((n : ℝ) + 1) * Real.log n :=
    mul_nonneg (by positivity) (Real.log_nonneg hn1)
  unfold bound
  rw [← hH]
  exact h4.trans_le (le_mul_of_one_le_left (h6.trans h4.le) h5)

/-- The first inequality of (F), for `n` unit points and arbitrary centres. -/
theorem bound_le {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    bound n ≤ 2 * π * ∑ k ∈ Icc 1 n, R z n k (b k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (n : ℝ) + 1 with hq
  have hq0 : 0 < q := by positivity
  set H := ∑ k ∈ range n, 1 / ((k : ℝ) + 1) with hH
  set r : ℕ → ℝ := fun k => R z n (k + 1) (b (k + 1)) with hr
  have hsumR : ∑ k ∈ Icc 1 n, R z n k (b k) = ∑ k ∈ range n, r k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => by rw [add_comm]
  -- the centred prefix vectors
  have hdiff : ∀ k i : ℕ, (S z k (i + 1) - b k) - (S z k i - b k) = z i ^ k := by
    intro k i
    simp only [S, sum_range_succ]
    ring
  have hnorm : ∀ k : ℕ, ∑ i ∈ range n, ‖z i ^ k‖ ^ 2 = n := by
    intro k
    simp [norm_pow, hz]
  have hu : ∀ k : ℕ, ∑ m ∈ range (n + 1), ‖S z k m - b k‖ ^ 2 = q * R z n k (b k) ^ 2 := by
    intro k
    unfold R
    rw [Real.sq_sqrt (by positivity), ← hq, mul_div_cancel₀ _ hq0.ne']
  have hQ : ∀ k : ℕ, Q n (fun i => z i ^ k) ≤ Real.sqrt n * Real.sqrt q * R z n k (b k) := by
    intro k
    have h := Q_diff_le n (fun m => S z k m - b k)
    simp only [hdiff] at h
    rw [hnorm, hu, Real.sqrt_mul hq0.le,
      Real.sqrt_sq (show 0 ≤ R z n k (b k) from Real.sqrt_nonneg _), ← mul_assoc] at h
    exact h
  -- `√n ≤ 2 √q R_k`
  have hlow : ∀ k : ℕ, (n : ℝ) ≤ 4 * (q * R z n k (b k) ^ 2) := by
    intro k
    rw [← hu, ← hnorm k]
    have h1 : ∀ i ∈ range n, ‖z i ^ k‖ ^ 2
        ≤ 2 * ‖S z k (i + 1) - b k‖ ^ 2 + 2 * ‖S z k i - b k‖ ^ 2 := by
      intro i _
      have := norm_sub_le (S z k (i + 1) - b k) (S z k i - b k)
      rw [hdiff] at this
      nlinarith [norm_nonneg (z i ^ k),
        sq_nonneg (‖S z k (i + 1) - b k‖ - ‖S z k i - b k‖)]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 : ∑ i ∈ range n, ‖S z k (i + 1) - b k‖ ^ 2
        ≤ ∑ m ∈ range (n + 1), ‖S z k m - b k‖ ^ 2 := by
      rw [sum_range_succ' (fun m => ‖S z k m - b k‖ ^ 2)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h3 : ∑ i ∈ range n, ‖S z k i - b k‖ ^ 2
        ≤ ∑ m ∈ range (n + 1), ‖S z k m - b k‖ ^ 2 := by
      rw [sum_range_succ (fun m => ‖S z k m - b k‖ ^ 2)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith
  -- trace, diagonal term and kernel
  have htr : q / π * H ≤ ∑ i ∈ range n, P n i i := by
    have : ∑ i ∈ range n, P n i i = ∑ l ∈ range n, lam n l := by
      unfold P
      rw [← mul_sum, sum_comm, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [← mul_sum, sin_orth (mem_range.mp hl) (mem_range.mp hl) |> fun h =>
        show ∑ i ∈ range n, Real.sin (((i : ℝ) + 1) * ang n l)
            * Real.sin (((i : ℝ) + 1) * ang n l) = q / 2 by
          have e : ∀ i : ℕ, ((i : ℝ) + 1) * ang n l = ((l : ℝ) + 1) * ang n i := by
            intro i; unfold ang; ring
          simp only [e]
          rw [ite_eq_left rfl] at h
          exact h]
      rw [← hq]
      field_simp
    rw [this, hH, mul_sum]
    exact sum_le_sum fun l hl => le_lam (mem_range.mp hl)
  have hQ0 : Q n (fun i => z i ^ 0) ≤ q * n / 2 := by
    have h1 : ∑ l ∈ range n, lam n l * ‖sineT n (fun i => z i ^ 0) l‖ ^ 2
        ≤ q / 2 * ∑ l ∈ range n, ‖sineT n (fun i => z i ^ 0) l‖ ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_right (lam_le (mem_range.mp hl)) (sq_nonneg _)
    rw [sum_sineT, hnorm, ← hq] at h1
    unfold Q
    rw [← hq]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have hfej := fejer_le (n := n) hz
  rw [sum_sum_dist (fun k => Q n (fun i => z i ^ k)), ← hq] at hfej
  have hqc : ((n + 1 : ℕ) : ℝ) = q := by rw [hq]; push_cast; ring
  have hsplit : ∑ k ∈ range (n + 1), (q - k) * Q n (fun i => z i ^ k)
      = (∑ k ∈ range n, (q - (k + 1)) * Q n (fun i => z i ^ (k + 1)))
        + q * Q n (fun i => z i ^ 0) := by
    rw [sum_range_succ', Nat.cast_zero, sub_zero]
    simp only [Nat.cast_add_one]
  rw [hqc, hsplit] at hfej
  have hW : ∑ k ∈ range n, (q - (k + 1)) * Q n (fun i => z i ^ (k + 1))
      ≤ Real.sqrt n * Real.sqrt q * ∑ k ∈ range n, (q - (k + 1)) * r k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have h0 : 0 ≤ q - (k + 1) := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hk
      rw [hq]; linarith
    exact (mul_le_mul_of_nonneg_left (hQ (k + 1)) h0).trans_eq (by simp only [hr]; ring)
  -- the weighted bound
  set s : ℝ := Real.sqrt n * Real.sqrt q with hs
  have hs0 : 0 < s := mul_pos (Real.sqrt_pos.mpr hn0) (Real.sqrt_pos.mpr hq0)
  set A := ∑ k ∈ range n, (q - (k + 1)) * r k with hA
  have hweighted : q ^ 2 * (q / π * H) ≤ q * (q * n / 2) + 2 * (s * A) := by
    have h1 := mul_le_mul_of_nonneg_left htr (sq_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left hQ0 hq0.le
    linarith
  -- the omitted weights
  have homit : (n : ℝ) / 2 * Real.sqrt n / (2 * Real.sqrt q)
      ≤ ∑ k ∈ range n, ((k : ℝ) + 1) / q * r k := by
    have h1 : ∀ k : ℕ, Real.sqrt n / (2 * Real.sqrt q) ≤ r k := by
      intro k
      have hr0 : 0 ≤ r k := Real.sqrt_nonneg _
      rw [div_le_iff₀ (by have := Real.sqrt_pos.mpr hq0; positivity)]
      have e : r k * (2 * Real.sqrt q) = Real.sqrt (4 * (q * r k ^ 2)) := by
        rw [show 4 * (q * r k ^ 2) = (r k * 2) ^ 2 * q by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      rw [e]
      exact Real.sqrt_le_sqrt (hlow (k + 1))
    have h2 : ∑ k ∈ range n, ((k : ℝ) + 1) / q = n / 2 := by
      have : ∀ m : ℕ, ∑ k ∈ range m, ((k : ℝ) + 1) = m * (m + 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [← sum_div, this, ← hq]
      field_simp
    calc (n : ℝ) / 2 * Real.sqrt n / (2 * Real.sqrt q)
        = ∑ k ∈ range n, ((k : ℝ) + 1) / q * (Real.sqrt n / (2 * Real.sqrt q)) := by
          rw [← sum_mul, h2]; ring
      _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (by positivity)
  have htotal : ∑ k ∈ range n, r k = A / q + ∑ k ∈ range n, ((k : ℝ) + 1) / q * r k := by
    rw [hA, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    field_simp
    ring
  rw [hsumR, htotal]
  have hbound : bound n = q / s * (q * H - π * n / (2 * q)) := by
    unfold bound
    rw [← hq, ← hH]
    congr 1
    rw [Real.sqrt_div hq0.le, hs, div_eq_div_iff (Real.sqrt_pos.mpr hn0).ne' (hs ▸ hs0.ne')]
    have := Real.mul_self_sqrt hq0.le
    linear_combination (Real.sqrt n) * this
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have h1 : q / s * (q * H - π * n / 2) ≤ 2 * π * (A / q) := by
    have key : q ^ 2 * (q * H - π * n / 2) ≤ 2 * π * A * s := by
      have h := mul_le_mul_of_nonneg_left hweighted Real.pi_pos.le
      have e : π * (q ^ 2 * (q / π * H)) = q ^ 3 * H := by field_simp
      rw [e] at h
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    have e : 2 * π * (A / q) * s = 2 * π * A * s / q := by ring
    rw [e, le_div_iff₀ hq0]
    linarith
  have h2 : q / s * (π * n ^ 2 / (2 * q)) = 2 * π * ((n : ℝ) / 2 * Real.sqrt n
      / (2 * Real.sqrt q)) := by
    have a : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have c : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    rw [hs]
    field_simp
    rw [Real.sq_sqrt hn0.le]
  have h3 : q / s * (q * H - π * n / (2 * q))
      = q / s * (q * H - π * n / 2) + q / s * (π * n ^ 2 / (2 * q)) := by
    rw [← mul_add]
    congr 1
    have : (n : ℝ) = q - 1 := by rw [hq]; ring
    rw [this]
    field_simp
    ring
  rw [hbound, h3, h2, mul_add]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left homit (by positivity))

/-- **The finite estimate (F)** of the written proof, for `n` unit points and arbitrary
complex centres `b k`. -/
theorem finite_estimate {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))
      ≤ 2 * π * ∑ k ∈ Icc 1 n, R z n k (b k) ∧
    ((n : ℝ) + 1) * Real.log n <
      Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1))) :=
  ⟨bound_le hz hn b, lt_bound hn⟩

/-! ## The three forms of the inequality -/

lemma R_le_of_forall {z : ℕ → ℂ} {n k : ℕ} {b : ℂ} {M : ℝ}
    (h : ∀ m ≤ n, ‖S z k m - b‖ ≤ M) : R z n k b ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  unfold R
  rw [Real.sqrt_le_left hM, div_le_iff₀ (by positivity)]
  have := sum_le_card_nsmul (range (n + 1)) (fun m => ‖S z k m - b‖ ^ 2) (M ^ 2)
    (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (h m (by simpa [Nat.lt_succ_iff] using hm)) 2)
  rw [card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma log_mul_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n ≤ ((n : ℝ) + 1) * Real.log n := by
  have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith

/-- **Maxima through time `n`**: `∑_{k ≤ n} max_{1 ≤ m ≤ n} |S_m(k)| > n log n / (2π)`. -/
theorem aggregate_max_bound (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log n / (2 * π) <
      ∑ k ∈ Icc 1 n, (Icc 1 n).sup' (nonempty_Icc.mpr hn) fun m => ‖S z k m‖ := by
  have hn' : 1 ≤ n := hn
  rw [div_lt_iff₀' (by positivity)]
  refine (log_mul_le hn').trans_lt ((lt_bound hn').trans_le
    ((bound_le hz hn' fun _ => 0).trans ?_))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => R_le_of_forall fun m hm => ?_)
    (by positivity)
  rw [sub_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [S, range_zero, sum_empty, norm_zero]
    exact (norm_nonneg (S z k 1)).trans
      (le_sup' (fun m => ‖S z k m‖) (mem_Icc.mpr ⟨le_rfl, hn'⟩))
  · exact le_sup' (fun m => ‖S z k m‖) (mem_Icc.mpr ⟨hm0, hm⟩)

/-! ### Extended-real forms -/

/-- A sequence on the unit circle; index zero is the first point. -/
def IsUnitSequence (z : ℕ → ℂ) : Prop := ∀ j : ℕ, ‖z j‖ = 1

/-- `|S_m(k)|` as an extended nonnegative real. -/
noncomputable def prefixMagnitude (z : ℕ → ℂ) (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖∑ j ∈ Finset.range m, (z j) ^ k‖

/-- `B_k`, the supremum over all positive prefix lengths. -/
noncomputable def prefixSup (z : ℕ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ m : ℕ, prefixMagnitude z k (m + 1)

/-- `L_k`, the limit superior of the prefix moduli. -/
noncomputable def prefixLimsup (z : ℕ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  Filter.limsup (prefixMagnitude z k) Filter.atTop

/-- The finite estimate applied to the block after time `t`. -/
lemma bound_le_tail {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ENNReal.ofReal (bound n / (2 * π))
      ≤ ∑ k ∈ Icc 1 n, ⨆ s ≥ t, prefixMagnitude z k s := by
  set T : ℕ → ℝ≥0∞ := fun k => ⨆ s ≥ t, prefixMagnitude z k s with hT
  by_cases htop : ∃ k ∈ Icc 1 n, T k = ⊤
  · rw [ENNReal.sum_eq_top.mpr htop]; exact le_top
  push Not at htop
  have hR : ∀ k ∈ Icc 1 n, R (fun i => z (t + i)) n k (-S z k t) ≤ (T k).toReal := by
    intro k hk
    refine R_le_of_forall fun m _ => ?_
    have e : S (fun i => z (t + i)) k m - -S z k t = S z k (t + m) := by
      rw [sub_neg_eq_add, add_comm]
      exact (sum_range_add (fun j => z j ^ k) t m).symm
    rw [e]
    have h : prefixMagnitude z k (t + m) ≤ T k :=
      le_iSup₂ (f := fun s (_ : s ≥ t) => prefixMagnitude z k s) (t + m) (Nat.le_add_right t m)
    exact (ENNReal.ofReal_le_iff_le_toReal (htop k hk)).mp h
  have h1 := bound_le (z := fun i => z (t + i)) (fun j => hz _) hn (fun k => -S z k t)
  have h2 : bound n / (2 * π) ≤ ∑ k ∈ Icc 1 n, (T k).toReal := by
    rw [div_le_iff₀' (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum hR) (by positivity))
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [← ENNReal.toReal_sum htop, ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr htop)]

lemma ofReal_lt_ofReal_bound {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi))
      < ENNReal.ofReal (bound n / (2 * π)) := by
  have h := (log_mul_le hn).trans_lt (lt_bound hn)
  have h0 : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (h0.trans_lt h) (by positivity))]
  gcongr

/-- **Limit superiors**: `∑_{k ≤ n} L_k > n log n / (2π)`. -/
theorem aggregate_limsup_bound (z : ℕ → ℂ) (hz : IsUnitSequence z) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) <
      ∑ k ∈ Finset.Icc 1 n, prefixLimsup z k := by
  refine (ofReal_lt_ofReal_bound hn).trans_le ?_
  have hlim : Filter.Tendsto (fun t => ∑ k ∈ Icc 1 n, ⨆ s ≥ t, prefixMagnitude z k s)
      Filter.atTop (𝓝 (∑ k ∈ Icc 1 n, prefixLimsup z k)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h : prefixLimsup z k = ⨅ t, ⨆ s ≥ t, prefixMagnitude z k s :=
      Filter.limsup_eq_iInf_iSup_of_nat
    rw [h]
    exact tendsto_atTop_iInf fun a b hab =>
      iSup₂_le fun s hs => le_iSup₂_of_le s (hab.trans hs) le_rfl
  exact ge_of_tendsto' hlim (bound_le_tail hz hn)

/-- **Suprema over all prefix lengths** (Erdős's question (2)):
`∑_{k ≤ n} B_k > n log n / (2π)`. -/
theorem aggregate_prefix_bound (z : ℕ → ℂ) (hz : IsUnitSequence z) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) <
      ∑ k ∈ Finset.Icc 1 n, prefixSup z k := by
  refine (aggregate_limsup_bound z hz n hn).trans_le (sum_le_sum fun k _ => ?_)
  refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact le_iSup (fun m => prefixMagnitude z k (m + 1)) j

/-- The suprema dominate the maxima through time `n`: the first inequality of the written
theorem. -/
theorem sum_max_le_sum_prefixSup (z : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal
        (∑ k ∈ Icc 1 n, (Icc 1 n).sup' (nonempty_Icc.mpr hn) fun m => ‖S z k m‖)
      ≤ ∑ k ∈ Finset.Icc 1 n, prefixSup z k := by
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (norm_nonneg (S z k 1)).trans
    (le_sup' (fun m => ‖S z k m‖) (mem_Icc.mpr ⟨le_rfl, hn⟩))]
  refine sum_le_sum fun k _ => ?_
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hn) fun m => ‖S z k m‖
  rw [he]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have := (mem_Icc.mp hm).1; omega⟩
  exact le_iSup (fun m => prefixMagnitude z k (m + 1)) j

/-! ## Order of growth: the rotation by `√2` -/

/-- The point `exp (2πi (j+1) √2)`. -/
noncomputable def rot (j : ℕ) : ℂ :=
  Complex.exp ((2 * π * (((j : ℝ) + 1) * Real.sqrt 2) : ℝ) * Complex.I)

lemma isUnitSequence_rot : IsUnitSequence rot := fun _ => Complex.norm_exp_ofReal_mul_I _

/-- The signed distance of `h √2` from the nearest integer. -/
noncomputable def res (h : ℤ) : ℝ := h * Real.sqrt 2 - round ((h : ℝ) * Real.sqrt 2)

lemma abs_res_le (h : ℤ) : |res h| ≤ 1 / 2 := abs_sub_round _

/-- `‖h √2‖ > 1 / (4h)`, in the form: every integer is that far from `h √2`. -/
lemma lt_abs_sub {h : ℕ} (hh : 0 < h) (p : ℤ) :
    1 / (4 * (h : ℝ)) < |(h : ℝ) * Real.sqrt 2 - p| := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h15 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set t : ℝ := (h : ℝ) * Real.sqrt 2 - p with ht
  by_contra hcon
  push Not at hcon
  have hsmall : |t| ≤ 1 / 4 :=
    hcon.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hne : (2 * (h : ℤ) ^ 2 - p ^ 2) ≠ 0 := by
    intro h0'
    have h1 : (p : ℝ) ^ 2 = 2 * (h : ℝ) ^ 2 := by
      have : p ^ 2 = 2 * (h : ℤ) ^ 2 := by omega
      exact_mod_cast this
    refine irrational_sqrt_two ⟨|(p : ℚ)| / h, ?_⟩
    have h3 : Real.sqrt 2 = |(p : ℝ)| / h := by
      rw [eq_div_iff (by positivity)]
      have h4 : |(p : ℝ)| = Real.sqrt (2 * (h : ℝ) ^ 2) := by
        rw [← h1, Real.sqrt_sq_eq_abs]
      rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [h3]; push_cast; ring
  have hge : (1 : ℝ) ≤ |2 * (h : ℝ) ^ 2 - (p : ℝ) ^ 2| := by
    have h1 := Int.one_le_abs hne
    have h3 : ((1 : ℤ) : ℝ) ≤ ((|2 * (h : ℤ) ^ 2 - p ^ 2| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h3
  have hfac : 2 * (h : ℝ) ^ 2 - (p : ℝ) ^ 2 = t * ((h : ℝ) * Real.sqrt 2 + p) := by
    rw [ht]; linear_combination (-(h : ℝ) ^ 2) * h2
  have hsum : |(h : ℝ) * Real.sqrt 2 + p| < 4 * h := by
    have e : (h : ℝ) * Real.sqrt 2 + p = 2 * ((h : ℝ) * Real.sqrt 2) - t := by rw [ht]; ring
    have h3 : (h : ℝ) * Real.sqrt 2 ≤ h * (3 / 2) :=
      mul_le_mul_of_nonneg_left h15.le (by positivity)
    have h4 : 0 ≤ (h : ℝ) * Real.sqrt 2 := by positivity
    have h5 := abs_le.mp hsmall
    rw [e, abs_lt]
    constructor <;> linarith [h5.1, h5.2]
  rw [hfac, abs_mul] at hge
  have h6 : |t| * |(h : ℝ) * Real.sqrt 2 + p| ≤ 1 / (4 * h) * |(h : ℝ) * Real.sqrt 2 + p| :=
    mul_le_mul_of_nonneg_right hcon (abs_nonneg _)
  have h7 : 1 / (4 * (h : ℝ)) * |(h : ℝ) * Real.sqrt 2 + p| < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    exact hsum
  linarith

lemma res_ne_zero {k : ℕ} (hk : 0 < k) : res k ≠ 0 := by
  intro h
  have := lt_abs_sub hk (round (((k : ℤ) : ℝ) * Real.sqrt 2))
  unfold res at h
  rw [Int.cast_natCast] at h this
  rw [h, abs_zero] at this
  exact absurd this (not_lt.mpr (by positivity))

lemma res_sep {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a ≠ b) :
    1 / (4 * (n : ℝ)) ≤ |res a - res b| := by
  wlog h : b < a generalizing a b
  · rw [abs_sub_comm]
    exact this hb ha hab.symm (by omega)
  have h1 := lt_abs_sub (h := a - b) (by omega)
    (round (((a : ℤ) : ℝ) * Real.sqrt 2) - round (((b : ℤ) : ℝ) * Real.sqrt 2))
  have e : (((a - b : ℕ)) : ℝ) * Real.sqrt 2
      - ((round (((a : ℤ) : ℝ) * Real.sqrt 2) - round (((b : ℤ) : ℝ) * Real.sqrt 2) : ℤ) : ℝ)
      = res a - res b := by
    unfold res
    rw [Nat.cast_sub h.le]
    push_cast
    ring
  rw [e] at h1
  refine le_trans ?_ h1.le
  have h2 : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by
    have : 0 < a - b := by omega
    exact_mod_cast this
  have h3 : ((a - b : ℕ) : ℝ) ≤ n := by
    have : a - b ≤ n := by omega
    exact_mod_cast this
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Reciprocals of `δ`-separated numbers that are at least `δ`. -/
lemma sum_inv_le_of_separated {δ : ℝ} (hδ : 0 < δ) (f : ℕ → ℝ) (s : Finset ℕ)
    (h0 : ∀ a ∈ s, δ ≤ f a) (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ |f a - f b|) :
    ∑ a ∈ s, 1 / f a ≤ 1 / δ * ∑ k ∈ range s.card, 1 / ((k : ℝ) + 1) := by
  induction s using Finset.induction_on_max_value f with
  | empty => simp
  | insert a s ha hmax ih =>
    have h0' : ∀ b ∈ s, δ ≤ f b := fun b hb => h0 b (mem_insert_of_mem hb)
    have hsep' : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → δ ≤ |f b - f c| := fun b hb c hc =>
      hsep b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)
    have htop : ∀ (t : Finset ℕ), (∀ b ∈ t, δ ≤ f b) →
        (∀ b ∈ t, ∀ c ∈ t, b ≠ c → δ ≤ |f b - f c|) →
        ∀ x, (∀ b ∈ t, f b ≤ x) → t.Nonempty → (t.card : ℝ) * δ ≤ x := by
      intro t
      induction t using Finset.induction_on_max_value f with
      | empty => intro _ _ _ _ h; exact absurd h not_nonempty_empty
      | insert c t hc hm iht =>
        intro g0 gsep x hx _
        rw [card_insert_of_notMem hc]
        push_cast
        rcases t.eq_empty_or_nonempty with rfl | hne
        · simpa using (g0 c (mem_insert_self _ _)).trans (hx c (mem_insert_self _ _))
        have h1 := iht (fun b hb => g0 b (mem_insert_of_mem hb))
          (fun b hb d hd => gsep b (mem_insert_of_mem hb) d (mem_insert_of_mem hd))
          (f c - δ) (fun b hb => by
            have hne' : c ≠ b := fun h => hc (h ▸ hb)
            have := gsep c (mem_insert_self _ _) b (mem_insert_of_mem hb) hne'
            rw [abs_of_nonneg (sub_nonneg.mpr (hm b hb))] at this
            linarith) hne
        have := hx c (mem_insert_self _ _)
        linarith
    have hcard := htop (insert a s) h0 hsep (f a) (fun b hb => by
      rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact hmax b hb) (insert_nonempty _ _)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, mul_add, add_comm]
    rw [card_insert_of_notMem ha, Nat.cast_add_one] at hcard
    refine add_le_add (ih h0' hsep') ?_
    rw [one_div_mul_one_div, mul_comm δ]
    exact one_div_le_one_div_of_le (by positivity) hcard

lemma two_res_le_sin (h : ℤ) : 2 * |res h| ≤ |Real.sin (π * ((h : ℝ) * Real.sqrt 2))| := by
  have e : |Real.sin (π * ((h : ℝ) * Real.sqrt 2))| = |Real.sin (π * res h)| := by
    have : π * ((h : ℝ) * Real.sqrt 2)
        = π * res h + (round ((h : ℝ) * Real.sqrt 2) : ℝ) * π := by
      unfold res; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have h1 : |π * res h| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left (abs_res_le h) Real.pi_pos.le
    linarith
  have h2 := Real.mul_abs_le_abs_sin h1
  have e2 : 2 / π * |π * res h| = 2 * |res h| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; field_simp
  rw [e]
  linarith

/-- `B_k ≤ 1 / (2 ‖k √2‖)` for the rotation. -/
lemma prefixSup_rot_le {k : ℕ} (hk : 0 < k) :
    prefixSup rot k ≤ ENNReal.ofReal (1 / (2 * |res k|)) := by
  refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
  set θ : ℝ := 2 * π * ((k : ℝ) * Real.sqrt 2) with hθ
  set w : ℂ := Complex.exp (Complex.I * θ) with hw
  have hpow : ∀ j : ℕ, rot j ^ k = w * w ^ j := by
    intro j
    rw [← pow_succ', rot, hw, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hθ]
    congr 1
    push_cast
    ring
  have hw1 : ‖w‖ = 1 := by
    rw [hw, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hdist : ‖w - 1‖ = 2 * |Real.sin (π * (((k : ℤ) : ℝ) * Real.sqrt 2))| := by
    rw [hw, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_two, hθ, Int.cast_natCast]
    congr 3
    ring
  have hr : 0 < |res k| := abs_pos.mpr (res_ne_zero hk)
  have h4 : 4 * |res k| ≤ ‖w - 1‖ := by
    rw [hdist]
    have := two_res_le_sin k
    linarith
  have hne : w ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h4
    linarith
  have hsum : ∑ j ∈ range (m + 1), rot j ^ k = w * ((w ^ (m + 1) - 1) / (w - 1)) := by
    rw [← geom_sum_eq hne, mul_sum]
    exact sum_congr rfl fun j _ => hpow j
  have hnum : ‖w ^ (m + 1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, hw1, one_pow, norm_one]
    norm_num
  rw [hsum, norm_mul, hw1, one_mul, norm_div]
  calc ‖w ^ (m + 1) - 1‖ / ‖w - 1‖ ≤ 2 / (4 * |res k|) :=
        div_le_div₀ (by norm_num) hnum (by positivity) h4
    _ = 1 / (2 * |res k|) := by field_simp; ring

/-- **Matching order**: for the single sequence `exp (2πi (j+1) √2)` and every `n`,
`∑_{k ≤ n} B_k ≤ 4 n H_n`. -/
theorem rotation_upper_bound (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, prefixSup rot k
      ≤ ENNReal.ofReal (4 * n * ∑ k ∈ range n, 1 / ((k : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set H := ∑ k ∈ range n, 1 / ((k : ℝ) + 1) with hH
  have hk : ∀ k ∈ Icc 1 n, 0 < k ∧ k ≤ n := fun k hk => by
    have := mem_Icc.mp hk; omega
  refine (sum_le_sum fun k h => prefixSup_rot_le (hk k h).1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hside : ∀ (σ : ℝ), |σ| = 1 → ∀ s ⊆ Icc 1 n, (∀ k ∈ s, 0 < σ * res k) →
      ∑ k ∈ s, 1 / (σ * res k) ≤ 4 * n * H := by
    intro σ hσ s hs hpos
    have habs : ∀ k ∈ s, σ * res k = |res k| := by
      intro k h
      rw [← abs_of_pos (hpos k h), abs_mul, hσ, one_mul]
    have h1 := sum_inv_le_of_separated (δ := 1 / (4 * (n : ℝ))) (by positivity)
      (fun k : ℕ => σ * res k) s
      (fun a ha => by
        rw [habs a ha]
        have h2 := hk a (hs ha)
        have h3 := lt_abs_sub h2.1 (round (((a : ℤ) : ℝ) * Real.sqrt 2))
        refine le_trans ?_ (h3.le.trans_eq (by unfold res; rw [Int.cast_natCast]))
        have h4 : (a : ℝ) ≤ n := by exact_mod_cast h2.2
        have h5 : (0 : ℝ) < a := by exact_mod_cast h2.1
        exact one_div_le_one_div_of_le (by positivity) (by linarith))
      (fun a ha b hb hab => by
        rw [← mul_sub, abs_mul, hσ, one_mul]
        exact res_sep (hk a (hs ha)).2 (hk b (hs hb)).2 hab)
    rw [one_div_one_div] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hc : s.card ≤ n := (card_le_card hs).trans_eq (by simp)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hc) fun _ _ _ => by positivity
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 n) (fun k : ℕ => 0 < res k)
    (fun k => 1 / (2 * |res k|))
  have hp : ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => 0 < res k), 1 / (2 * |res k|)
      ≤ 2 * n * H := by
    have h1 := hside 1 abs_one _ (filter_subset (fun k : ℕ => 0 < res k) _)
      (fun k h => by rw [one_mul]; exact (mem_filter.mp h).2)
    have e : ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => 0 < res k), 1 / (2 * |res k|)
        = (∑ k ∈ (Icc 1 n).filter (fun k : ℕ => 0 < res k), 1 / (1 * res k)) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun k h => ?_
      rw [abs_of_pos (mem_filter.mp h).2]; ring
    rw [e]; linarith
  have hm : ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => ¬0 < res k), 1 / (2 * |res k|)
      ≤ 2 * n * H := by
    have hneg : ∀ k ∈ (Icc 1 n).filter (fun k : ℕ => ¬0 < res k), res k < 0 := by
      intro k h
      have := mem_filter.mp h
      exact lt_of_le_of_ne (not_lt.mp this.2) (res_ne_zero (hk k this.1).1)
    have h1 := hside (-1) (by simp) _ (filter_subset (fun k : ℕ => ¬0 < res k) _)
      (fun k h => by linarith [hneg k h])
    have e : ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => ¬0 < res k), 1 / (2 * |res k|)
        = (∑ k ∈ (Icc 1 n).filter (fun k : ℕ => ¬0 < res k), 1 / (-1 * res k)) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun k h => ?_
      rw [abs_of_neg (hneg k h)]; ring
    rw [e]; linarith
  linarith

end ErdosAggregatePowerSums
