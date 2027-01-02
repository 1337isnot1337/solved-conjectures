import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Set.Card

/-!
# Erdős #1206: a Sidon set of cubes at every scale (partial formalization)

This module formalizes the written results in `results/erdos-1206-sidon-cubes`
(`infinite.md`, `two-small-roots.md`, README claims).

**Main statement, conditional.**  `main_of_phaseThinningOutcome : PhaseThinningOutcome →
MainStatement`.  `MainStatement` is the theorem of `infinite.md`: there is an infinite set `A`
of positive integers whose sums `a^3 + b^3` (`a ≤ b`, doubles included) are all distinct, with
`|A ∩ [x, 2x)| ≥ C x^{8/9} / ((log x)^{5/3} (log log x)^{2/3})` for all large real `x`.
The hypothesis `PhaseThinningOutcome` is a claim of the written note itself: the existence of
the realization fixed at the end of its Section 4 (half-block counts `≥ m_j ≥ κ M_j` and at
most `m_j / 2` surviving collisions with largest root in `B_j`).  Its probabilistic and Fourier
analytic proof (Sections 1–4 second-moment arguments, the uniform count of Section 2 and the
two-small-roots proposition) is not formalized.  The deterministic end of the argument
(deletion of the largest root of every collision, both halves of every block, arbitrary real
cutoffs and the conversion of `M_j` into the stated bound) is proved.

**Proved unconditionally.**
* normal form of collisions (`collision_of_ne`, `cubeSidon_of_no_collision`), `d^2 < b^3`
  (`sq_top_lt_cube_second`), `d^3 < 2 c^3` (`top_cube_lt`), `i(d) ≤ i(c) + 1`;
* Section 1 of `infinite.md`, deterministic part: for every phase pair `(α, β)` a collision
  with all four roots provisionally retained has `i(b) ≤ i(a) + 2` and `b < 8a`
  (`provisional_collision_close`), including the decrease of the interval lengths
  `|I_j| = 1/log j - 1/log (j+1)` (`phaseEnd_width`);
* Section 2 divisor bounds (`sum_two_cubes_card_le`, `diff_two_cubes_card_le`) and the edge
  weight bound `q_e ≤ X^{2/27}` (`weight_le`);
* Section 1 of `two-small-roots.md` (the three fractions: `three_fractions`,
  `three_fractions_row_small`) and the algebra of Section 2 there (`three_rows_conic`,
  `minors_dvd_nine`, `fibre_common_divisor`), and `d < Y^{3/2}` (`top_lt_of_second_le`);
* Section 4 deletion (`deleteTops_cubeSidon`, `card_filter_le_deleteTops`).

The two-small-roots proposition is stated as `TwoSmallRootsProposition` but not proved.
-/

namespace Erdos1206SidonCubes

/-- `r = b + c - a - d` divides `3 (d-c)(d-b)(b+c)`, via the identity
`r (3 s^2 - 3 s r + r^2) = 3 (d-c)(d-b)(b+c)` with `s = b + c - d`. -/
theorem r_dvd_three_mul {a b c d : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    (b + c - a - d) ∣ 3 * (d - c) * (d - b) * (b + c) := by
  refine ⟨3 * (b + c - d) ^ 2 - 3 * (b + c - d) * (b + c - a - d) + (b + c - a - d) ^ 2, ?_⟩
  linear_combination h

theorem r_pos_bound {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    (b - a) * (c - a) * c ≤ 3 * d ^ 2 * (b + c - a - d) ∧ 0 < b + c - a - d := by
  have key : (b + c - a - d) * (d ^ 2 + d * c + c ^ 2) =
      (b - a) * ((d ^ 2 - b ^ 2) + (d * c - a * b) + (c ^ 2 - a ^ 2)) := by
    linear_combination (-1 : ℤ) * h
  have h1 : 0 < b - a := by linarith
  have h2 : 0 < c - a := by linarith
  have h3 : (c - a) * c ≤ (d ^ 2 - b ^ 2) + (d * c - a * b) + (c ^ 2 - a ^ 2) := by
    nlinarith
  have h4 : 0 < (b - a) * (c - a) * c := mul_pos (mul_pos h1 h2) (by linarith)
  have hD : 0 < d ^ 2 + d * c + c ^ 2 := by nlinarith
  have hr : 0 < b + c - a - d := by
    by_contra hneg
    rw [not_lt] at hneg
    have : (b + c - a - d) * (d ^ 2 + d * c + c ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hD.le
    nlinarith
  refine ⟨?_, hr⟩
  have hD3 : d ^ 2 + d * c + c ^ 2 ≤ 3 * d ^ 2 := by nlinarith
  nlinarith

/-- The gcd `g = gcd(L, R)` of a row, as an integer. -/
def gz (L R : ℤ) : ℤ := (Int.gcd L R : ℤ)

/-- The reduced numerator `u = L / g` of a row. -/
def slopeU (L R : ℤ) : ℤ := L / gz L R

/-- The reduced denominator `v = R / g` of a row. -/
def slopeV (L R : ℤ) : ℤ := R / gz L R

/-- A row `(L, R, M, N)` with `0 < L < R` and `L (L^2 + 3M^2) = R (R^2 + 3N^2)`: writing
`(L, R) = g (u, v)` gives `0 < u < v`, `gcd(u, v) = 1` and the conic equation
`3 u M^2 - 3 v N^2 - (v^3 - u^3) g^2 = 0`. -/
theorem row_facts {L R M N : ℤ} (hL : 0 < L) (hLR : L < R)
    (hid : L * (L ^ 2 + 3 * M ^ 2) = R * (R ^ 2 + 3 * N ^ 2)) :
    0 < gz L R ∧ L = gz L R * slopeU L R ∧ R = gz L R * slopeV L R ∧
      0 < slopeU L R ∧ slopeU L R < slopeV L R ∧ Int.gcd (slopeU L R) (slopeV L R) = 1 ∧
      3 * slopeU L R * M ^ 2 - 3 * slopeV L R * N ^ 2 =
        (slopeV L R ^ 3 - slopeU L R ^ 3) * gz L R ^ 2 := by
  have hgpos' : 0 < Int.gcd L R := Int.gcd_pos_of_ne_zero_left R hL.ne'
  have hg : 0 < gz L R := by unfold gz; exact_mod_cast hgpos'
  have hLg : L = gz L R * slopeU L R := (Int.mul_ediv_cancel' (Int.gcd_dvd_left L R)).symm
  have hRg : R = gz L R * slopeV L R := (Int.mul_ediv_cancel' (Int.gcd_dvd_right L R)).symm
  set g := gz L R
  set u := slopeU L R
  set v := slopeV L R
  have hu : 0 < u := by
    by_contra hc; rw [not_lt] at hc
    have : g * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le hc
    linarith
  have huv : u < v := by
    by_contra hc; rw [not_lt] at hc
    have : g * v ≤ g * u := mul_le_mul_of_nonneg_left hc hg.le
    linarith
  have hcop : Int.gcd u v = 1 := Int.gcd_div_gcd_div_gcd hgpos'
  refine ⟨hg, hLg, hRg, hu, huv, hcop, ?_⟩
  rw [hLg, hRg] at hid
  have h2 : g * (3 * u * M ^ 2 - 3 * v * N ^ 2 - (v ^ 3 - u ^ 3) * g ^ 2) = g * 0 := by
    linear_combination hid
  have := mul_left_cancel₀ hg.ne' h2
  linarith

/-- The two-by-two minors `9uv, 3uΔ, 3vΔ` (with `Δ = v^3 - u^3`) of the diagonal conic have
all their common divisors dividing `9`, when `gcd(u, v) = 1`. -/
theorem minors_dvd_nine {u v k : ℤ} (hcop : Int.gcd u v = 1) (h1 : k ∣ 9 * u * v)
    (h2 : k ∣ 3 * u * (v ^ 3 - u ^ 3)) (h3 : k ∣ 3 * v * (v ^ 3 - u ^ 3)) : k ∣ 9 := by
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hk3 : k ∣ 3 * (v ^ 3 - u ^ 3) := by
    have : 3 * (v ^ 3 - u ^ 3) = x * (3 * u * (v ^ 3 - u ^ 3)) + y * (3 * v * (v ^ 3 - u ^ 3)) := by
      linear_combination (-3 * (v ^ 3 - u ^ 3)) * hxy
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h3 _)
  have hc : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hu : IsCoprime u (v ^ 3 - u ^ 3) := by
    obtain ⟨p, q, hpq⟩ := hc.pow_right (n := 3)
    exact ⟨p + q * u ^ 2, q, by linear_combination hpq⟩
  have hv : IsCoprime v (v ^ 3 - u ^ 3) := by
    obtain ⟨p, q, hpq⟩ := hc.symm.pow_right (n := 3)
    exact ⟨p + q * v ^ 2, -q, by linear_combination hpq⟩
  obtain ⟨p, q, hpq⟩ := hu.mul_left hv
  have : (9 : ℤ) = p * (9 * u * v) + (3 * q) * (3 * (v ^ 3 - u ^ 3)) := by
    linear_combination (-9) * hpq
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hk3 _)

/-- If `r ∣ 3xyz` then `r ∣ 3 gcd(r,x) gcd(r,y) gcd(r,z)` ("by taking valuations"). -/
theorem dvd_three_gcds {r x y z : ℤ} (h : r ∣ 3 * x * y * z) :
    r ∣ 3 * gcd r x * gcd r y * gcd r z := by
  have h1 : r ∣ gcd r x * (3 * y * z) :=
    dvd_gcd_mul_iff_dvd_mul.mpr (by rw [show x * (3 * y * z) = 3 * x * y * z by ring]; exact h)
  have h2 : r ∣ gcd r y * (3 * gcd r x * z) :=
    dvd_gcd_mul_iff_dvd_mul.mpr
      (by rw [show y * (3 * gcd r x * z) = gcd r x * (3 * y * z) by ring]; exact h1)
  have h3 : r ∣ gcd r z * (3 * gcd r x * gcd r y) :=
    dvd_gcd_mul_iff_dvd_mul.mpr
      (by rw [show z * (3 * gcd r x * gcd r y) = gcd r y * (3 * gcd r x * z) by ring]; exact h2)
  rw [show 3 * gcd r x * gcd r y * gcd r z = gcd r z * (3 * gcd r x * gcd r y) by ring]
  exact h3

theorem gz_eq_gcd_add {L r : ℤ} : gz L (L + r) = gcd r L := by
  unfold gz; rw [Int.gcd_self_add_right, Int.gcd_comm, Int.coe_gcd]

theorem gz_eq_gcd_sub {R r : ℤ} : gz (R - r) R = gcd r R := by
  unfold gz
  rw [Int.gcd_comm, show R - r = R + -r by ring, Int.gcd_self_add_right, Int.gcd_neg,
    Int.gcd_comm, Int.coe_gcd]


theorem d_lt_two_c {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : d < 2 * c := by
  by_contra hc; rw [not_lt] at hc
  have h1 : (2 * c) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (by linarith) hc 3
  have h2 : b ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by linarith) hbc 3
  have h3 : 0 < a ^ 3 := by positivity
  have h4 : 0 < c ^ 3 := pow_pos (by linarith) 3
  have e : (2 * c) ^ 3 = 8 * c ^ 3 := by ring
  linarith

theorem r_le_b_sub_a {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : b + c - a - d ≤ b - a := by
  have key : (b + c - a - d) * (d ^ 2 + d * c + c ^ 2) =
      (b - a) * ((d ^ 2 - b ^ 2) + (d * c - a * b) + (c ^ 2 - a ^ 2)) := by
    linear_combination (-1 : ℤ) * h
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := by linarith
  have hD : 0 < d ^ 2 + d * c + c ^ 2 := by positivity
  have hE : 0 ≤ b ^ 2 + a * b + a ^ 2 := by
    have := mul_pos ha (ha.trans hab); have := sq_nonneg a; have := sq_nonneg b; linarith
  have : (b + c - a - d) * (d ^ 2 + d * c + c ^ 2) ≤ (b - a) * (d ^ 2 + d * c + c ^ 2) := by
    rw [key]; apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  exact le_of_mul_le_mul_right this hD

theorem row1_slope {a b c d g u v : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v)
    (hL : d - c = g * u) (hR : b - a = g * v) : u * d ^ 2 ≤ 3 * v * b ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := by linarith
  have e0 : (d - c) * (d ^ 2 + d * c + c ^ 2) = (b - a) * (b ^ 2 + a * b + a ^ 2) := by
    linear_combination h
  rw [hL, hR] at e0
  have e : g * (u * (d ^ 2 + d * c + c ^ 2)) = g * (v * (b ^ 2 + a * b + a ^ 2)) := by
    linear_combination e0
  have huE := mul_left_cancel₀ hg.ne' e
  have hx : d ^ 2 ≤ d ^ 2 + d * c + c ^ 2 := by
    have := mul_pos hd0 hc0; have := pow_pos hc0 2; linarith
  have hy : b ^ 2 + a * b + a ^ 2 ≤ 3 * b ^ 2 := by
    have : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab.le (by linarith)
    have : a * a ≤ b * b := mul_le_mul hab.le hab.le ha.le (by linarith)
    nlinarith
  have h1 : u * d ^ 2 ≤ u * (d ^ 2 + d * c + c ^ 2) := mul_le_mul_of_nonneg_left hx hu.le
  have h2 : v * (b ^ 2 + a * b + a ^ 2) ≤ v * (3 * b ^ 2) := mul_le_mul_of_nonneg_left hy hv.le
  linarith

/-- Rows 2 and 3: if `g (v - u) = r` and `g v = R` with `r d ≤ 4 R b`, then `(v-u) d ≤ 4 v b`. -/
theorem row_slope_of {g u v r R d b : ℤ} (hg : 0 < g) (e1 : g * (v - u) = r) (e2 : g * v = R)
    (hmain : r * d ≤ 4 * R * b) : (v - u) * d ≤ 4 * v * b := by
  have : g * ((v - u) * d) ≤ g * (4 * v * b) := by
    rw [← mul_assoc, e1, show g * (4 * v * b) = 4 * (g * v) * b by ring, e2]; exact hmain
  exact le_of_mul_le_mul_left this hg

theorem row2_main {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : (b + c - a - d) * d ≤ 4 * (c - a) * b := by
  have hrba := r_le_b_sub_a ha hab hbc hcd h
  have hd2c := d_lt_two_c ha hab hbc h
  have h1 : (b + c - a - d) * d ≤ (b - a) * d := mul_le_mul_of_nonneg_right hrba (by linarith)
  have h2 : (b - a) * d ≤ (b - a) * (2 * c) := mul_le_mul_of_nonneg_left hd2c.le (by linarith)
  have h3 : (b - a) * (2 * c) ≤ 4 * (c - a) * b := by
    have : a * c ≤ a * b + (c - b) * b + a * c := by nlinarith
    nlinarith
  linarith

theorem row3_main {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : (b + c - a - d) * d ≤ 4 * (c + b) * b := by
  have hrba := r_le_b_sub_a ha hab hbc hcd h
  have hd2c := d_lt_two_c ha hab hbc h
  have h1 : (b + c - a - d) * d ≤ (b - a) * d := mul_le_mul_of_nonneg_right hrba (by linarith)
  have h2 : (b - a) * d ≤ (b - a) * (2 * c) := mul_le_mul_of_nonneg_left hd2c.le (by linarith)
  have h3 : (b - a) * (2 * c) ≤ 4 * (c + b) * b := by nlinarith
  linarith

/-- **Section 1 of the two-small-roots note (the three fractions).**  For positive integers
`a < b ≤ c < d` with `a^3 + d^3 = b^3 + c^3`, with the rows
`(L, R) = (d-c, b-a), (d-b, c-a), (d+a, c+b)` reduced to `g_i (u_i, v_i)` and
`r = b + c - a - d = R - L`:
`r > 0` with `(b-a)(c-a)c ≤ 3 d^2 r`; `r ∣ 3 (d-c)(d-b)(b+c)`; `r ∣ 3 g_1 g_2 g_3`;
`r v_1 v_2 v_3 ≤ 3 (b-a)(c-a)(b+c)`; `v_1 v_2 v_3 ≤ 18 d^2`; the slope bounds
`u_1 d^2 ≤ 3 v_1 b^2` and `(v_i - u_i) d ≤ 4 v_i b` for `i = 2, 3`. -/
theorem three_fractions {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    0 < b + c - a - d ∧ (b - a) * (c - a) * c ≤ 3 * d ^ 2 * (b + c - a - d) ∧
    (b + c - a - d) ∣ 3 * (d - c) * (d - b) * (b + c) ∧
    (b + c - a - d) ∣ 3 * gz (d - c) (b - a) * gz (d - b) (c - a) * gz (d + a) (c + b) ∧
    (b + c - a - d) * (slopeV (d - c) (b - a) * slopeV (d - b) (c - a) * slopeV (d + a) (c + b))
      ≤ 3 * (b - a) * (c - a) * (b + c) ∧
    slopeV (d - c) (b - a) * slopeV (d - b) (c - a) * slopeV (d + a) (c + b) ≤ 18 * d ^ 2 ∧
    slopeU (d - c) (b - a) * d ^ 2 ≤ 3 * slopeV (d - c) (b - a) * b ^ 2 ∧
    (slopeV (d - b) (c - a) - slopeU (d - b) (c - a)) * d ≤ 4 * slopeV (d - b) (c - a) * b ∧
    (slopeV (d + a) (c + b) - slopeU (d + a) (c + b)) * d ≤ 4 * slopeV (d + a) (c + b) * b := by
  obtain ⟨hbound, hr⟩ := r_pos_bound ha hab hbc hcd h
  have hdiv := r_dvd_three_mul h
  set r := b + c - a - d with hr_def
  -- the three rows
  have id1 : (d - c) * ((d - c) ^ 2 + 3 * (d + c) ^ 2) = (b - a) * ((b - a) ^ 2 + 3 * (b + a) ^ 2) := by
    linear_combination 4 * h
  have id2 : (d - b) * ((d - b) ^ 2 + 3 * (d + b) ^ 2) = (c - a) * ((c - a) ^ 2 + 3 * (c + a) ^ 2) := by
    linear_combination 4 * h
  have id3 : (d + a) * ((d + a) ^ 2 + 3 * (d - a) ^ 2) = (c + b) * ((c + b) ^ 2 + 3 * (c - b) ^ 2) := by
    linear_combination 4 * h
  obtain ⟨hg1, hL1, hR1, hu1, huv1, -, -⟩ := row_facts (by linarith) (by linarith) id1
  obtain ⟨hg2, hL2, hR2, hu2, huv2, -, -⟩ := row_facts (by linarith) (by linarith) id2
  obtain ⟨hg3, hL3, hR3, hu3, huv3, -, -⟩ := row_facts (by linarith) (by linarith) id3
  set g1 := gz (d - c) (b - a)
  set g2 := gz (d - b) (c - a)
  set g3 := gz (d + a) (c + b)
  set u1 := slopeU (d - c) (b - a)
  set u2 := slopeU (d - b) (c - a)
  set u3 := slopeU (d + a) (c + b)
  set v1 := slopeV (d - c) (b - a)
  set v2 := slopeV (d - b) (c - a)
  set v3 := slopeV (d + a) (c + b)
  have hG : r ∣ 3 * g1 * g2 * g3 := by
    have e1 : g1 = gcd r (d - c) := by
      simp only [g1]; rw [show b - a = (d - c) + r by simp only [hr_def]; ring]; exact gz_eq_gcd_add
    have e2 : g2 = gcd r (d - b) := by
      simp only [g2]; rw [show c - a = (d - b) + r by simp only [hr_def]; ring]; exact gz_eq_gcd_add
    have e3 : g3 = gcd r (c + b) := by
      simp only [g3]; rw [show d + a = (c + b) - r by simp only [hr_def]; ring]; exact gz_eq_gcd_sub
    rw [e1, e2, e3]
    apply dvd_three_gcds
    rw [show 3 * (d - c) * (d - b) * (c + b) = 3 * (d - c) * (d - b) * (b + c) by ring]
    exact hdiv
  have hGle : r ≤ 3 * g1 * g2 * g3 := Int.le_of_dvd (by positivity) hG
  have hV : 0 < v1 * v2 * v3 := by
    have := hu1.trans huv1; have := hu2.trans huv2; have := hu3.trans huv3; positivity
  have hprod : r * (v1 * v2 * v3) ≤ 3 * (b - a) * (c - a) * (b + c) := by
    have e : 3 * (b - a) * (c - a) * (b + c) = (3 * g1 * g2 * g3) * (v1 * v2 * v3) := by
      rw [show b + c = c + b by ring, hR1, hR2, hR3]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hGle hV.le
  have h1 : 0 < b - a := by linarith
  have h2 : 0 < c - a := by linarith
  have hc0 : 0 < c := by linarith
  have h18 : v1 * v2 * v3 ≤ 18 * d ^ 2 := by
    have hA : 0 < (b - a) * (c - a) := mul_pos h1 h2
    have step : (b - a) * (c - a) * (c * (v1 * v2 * v3)) ≤
        (b - a) * (c - a) * (9 * d ^ 2 * (b + c)) := by
      have h8 := mul_le_mul_of_nonneg_right hbound hV.le
      have h9 : 3 * d ^ 2 * (r * (v1 * v2 * v3)) ≤ 3 * d ^ 2 * (3 * (b - a) * (c - a) * (b + c)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      calc (b - a) * (c - a) * (c * (v1 * v2 * v3)) = (b - a) * (c - a) * c * (v1 * v2 * v3) := by
            ring
        _ ≤ 3 * d ^ 2 * r * (v1 * v2 * v3) := h8
        _ = 3 * d ^ 2 * (r * (v1 * v2 * v3)) := by ring
        _ ≤ 3 * d ^ 2 * (3 * (b - a) * (c - a) * (b + c)) := h9
        _ = (b - a) * (c - a) * (9 * d ^ 2 * (b + c)) := by ring
    have step2 := le_of_mul_le_mul_left step hA
    have step3 : c * (v1 * v2 * v3) ≤ c * (18 * d ^ 2) := by
      have : 9 * d ^ 2 * (b + c) ≤ 9 * d ^ 2 * (2 * c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact le_of_mul_le_mul_left step3 hc0
  refine ⟨hr, hbound, hdiv, hG, hprod, h18, ?_, ?_, ?_⟩
  · exact row1_slope ha hab hbc hcd h hg1 hu1 (hu1.trans huv1) hL1 hR1
  · refine row_slope_of hg2 ?_ hR2.symm (row2_main ha hab hbc hcd h)
    rw [mul_sub, ← hR2, ← hL2]; linarith
  · refine row_slope_of hg3 ?_ hR3.symm (row3_main ha hab hbc hcd h)
    rw [mul_sub, ← hR3, ← hL3]; linarith

/-- **Section 2 of the two-small-roots note: the conic fibres.**  In each of the three rows
`(L, R, M, N) = (d-c, b-a, d+c, b+a), (d-b, c-a, d+b, c+a), (d+a, c+b, d-a, c-b)` one has
`0 < u < v`, `gcd(u, v) = 1` and `3 u M^2 - 3 v N^2 - (v^3 - u^3) g^2 = 0`. -/
theorem three_rows_conic {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    (0 < slopeU (d - c) (b - a) ∧ slopeU (d - c) (b - a) < slopeV (d - c) (b - a) ∧
      Int.gcd (slopeU (d - c) (b - a)) (slopeV (d - c) (b - a)) = 1 ∧
      3 * slopeU (d - c) (b - a) * (d + c) ^ 2 - 3 * slopeV (d - c) (b - a) * (b + a) ^ 2 =
        (slopeV (d - c) (b - a) ^ 3 - slopeU (d - c) (b - a) ^ 3) * gz (d - c) (b - a) ^ 2) ∧
    (0 < slopeU (d - b) (c - a) ∧ slopeU (d - b) (c - a) < slopeV (d - b) (c - a) ∧
      Int.gcd (slopeU (d - b) (c - a)) (slopeV (d - b) (c - a)) = 1 ∧
      3 * slopeU (d - b) (c - a) * (d + b) ^ 2 - 3 * slopeV (d - b) (c - a) * (c + a) ^ 2 =
        (slopeV (d - b) (c - a) ^ 3 - slopeU (d - b) (c - a) ^ 3) * gz (d - b) (c - a) ^ 2) ∧
    (0 < slopeU (d + a) (c + b) ∧ slopeU (d + a) (c + b) < slopeV (d + a) (c + b) ∧
      Int.gcd (slopeU (d + a) (c + b)) (slopeV (d + a) (c + b)) = 1 ∧
      3 * slopeU (d + a) (c + b) * (d - a) ^ 2 - 3 * slopeV (d + a) (c + b) * (c - b) ^ 2 =
        (slopeV (d + a) (c + b) ^ 3 - slopeU (d + a) (c + b) ^ 3) * gz (d + a) (c + b) ^ 2) := by
  have hr := (r_pos_bound ha hab hbc hcd h).2
  have id1 : (d - c) * ((d - c) ^ 2 + 3 * (d + c) ^ 2) = (b - a) * ((b - a) ^ 2 + 3 * (b + a) ^ 2) := by
    linear_combination 4 * h
  have id2 : (d - b) * ((d - b) ^ 2 + 3 * (d + b) ^ 2) = (c - a) * ((c - a) ^ 2 + 3 * (c + a) ^ 2) := by
    linear_combination 4 * h
  have id3 : (d + a) * ((d + a) ^ 2 + 3 * (d - a) ^ 2) = (c + b) * ((c + b) ^ 2 + 3 * (c - b) ^ 2) := by
    linear_combination 4 * h
  obtain ⟨-, -, -, a1, b1, c1, d1⟩ := row_facts (by linarith) (by linarith) id1
  obtain ⟨-, -, -, a2, b2, c2, d2⟩ := row_facts (by linarith) (by linarith) id2
  obtain ⟨-, -, -, a3, b3, c3, d3⟩ := row_facts (by linarith) (by linarith) id3
  exact ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩⟩

theorem common_dvd_of_row {k g L R M N : ℤ} (hM : k ∣ M) (hN : k ∣ N) (hg : k ∣ g)
    (hL : g ∣ L) (hR : g ∣ R) : k ∣ M + L ∧ k ∣ M - L ∧ k ∣ N + R ∧ k ∣ N - R :=
  ⟨dvd_add hM (hg.trans hL), dvd_sub hM (hg.trans hL), dvd_add hN (hg.trans hR),
    dvd_sub hN (hg.trans hR)⟩

/-- **Recovering the roots from a fibre point.**  For each row, a common divisor of
`M`, `N` and `g` divides twice each root (so the gcd of `(M, N, g)` divides
`2 gcd(a, b, c, d)`, and the roots are half-sums and half-differences). -/
theorem fibre_common_divisor {a b c d k : ℤ} :
    (k ∣ d + c → k ∣ b + a → k ∣ gz (d - c) (b - a) →
      k ∣ 2 * a ∧ k ∣ 2 * b ∧ k ∣ 2 * c ∧ k ∣ 2 * d) ∧
    (k ∣ d + b → k ∣ c + a → k ∣ gz (d - b) (c - a) →
      k ∣ 2 * a ∧ k ∣ 2 * b ∧ k ∣ 2 * c ∧ k ∣ 2 * d) ∧
    (k ∣ d - a → k ∣ c - b → k ∣ gz (d + a) (c + b) →
      k ∣ 2 * a ∧ k ∣ 2 * b ∧ k ∣ 2 * c ∧ k ∣ 2 * d) := by
  refine ⟨fun hM hN hg => ?_, fun hM hN hg => ?_, fun hM hN hg => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := common_dvd_of_row hM hN hg (Int.gcd_dvd_left _ _)
      (Int.gcd_dvd_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h4 using 1; ring
    · convert h3 using 1; ring
    · convert h2 using 1; ring
    · convert h1 using 1; ring
  · obtain ⟨h1, h2, h3, h4⟩ := common_dvd_of_row hM hN hg (Int.gcd_dvd_left _ _)
      (Int.gcd_dvd_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h4 using 1; ring
    · convert h2 using 1; ring
    · convert h3 using 1; ring
    · convert h1 using 1; ring
  · obtain ⟨h1, h2, h3, h4⟩ := common_dvd_of_row hM hN hg (Int.gcd_dvd_left _ _)
      (Int.gcd_dvd_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert dvd_neg.mpr h2 using 1; ring
    · convert dvd_neg.mpr h4 using 1; ring
    · convert h3 using 1; ring
    · convert h1 using 1; ring

/-- **The choice of a row.**  With `λ = Y / X` and the cutoffs `V_1 = 5 X^{2/3} λ^{-1/3}`,
`V_2 = V_3 = 5 X^{2/3} λ^{1/6}` (so `V_1 V_2 V_3 = 125 X^2`), if `v_1 v_2 v_3 ≤ 18 d^2` and
`d < 2X` then some row has `v_i ≤ V_i`. -/
theorem exists_row_small {X Y : ℝ} {d v1 v2 v3 : ℤ} (hX : 0 < X) (hY : 0 < Y)
    (hd0 : 0 ≤ d) (hd : (d : ℝ) < 2 * X) (hv : v1 * v2 * v3 ≤ 18 * d ^ 2) :
    (v1 : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ (-(1 : ℝ) / 3) ∨
      (v2 : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ ((1 : ℝ) / 6) ∨
      (v3 : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ ((1 : ℝ) / 6) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hl : 0 < Y / X := div_pos hY hX
  set A := X ^ ((2 : ℝ) / 3)
  set p := (Y / X) ^ ((1 : ℝ) / 6)
  set q := (Y / X) ^ (-(1 : ℝ) / 3)
  have hA : 0 < A := Real.rpow_pos_of_pos hX _
  have hp : 0 < p := Real.rpow_pos_of_pos hl _
  have hq : 0 < q := Real.rpow_pos_of_pos hl _
  have hA3 : A ^ 3 = X ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  have hqp : q * p ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]; norm_num
  have hprod : (5 * A * q) * (5 * A * p) * (5 * A * p) = 125 * X ^ 2 := by
    rw [← hA3]; linear_combination 125 * A ^ 3 * hqp
  have hlt : (5 * A * q) * (5 * A * p) * (5 * A * p) < (v1 : ℝ) * v2 * v3 := by
    have := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    exact mul_lt_mul'' this h3 (by positivity) (by positivity)
  have hvR : ((v1 * v2 * v3 : ℤ) : ℝ) ≤ ((18 * d ^ 2 : ℤ) : ℝ) := by exact_mod_cast hv
  push_cast at hvR
  have hd0' : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  nlinarith

/-- The three fractions together with the choice of a row: for a collision with
`X ≤ d < 2X`, some row satisfies `v_i ≤ V_i` with the cutoffs of `exists_row_small`. -/
theorem three_fractions_row_small {a b c d : ℤ} {X Y : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) (hX : 0 < X) (hY : 0 < Y)
    (hd : (d : ℝ) < 2 * X) :
    (slopeV (d - c) (b - a) : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ (-(1 : ℝ) / 3) ∨
      (slopeV (d - b) (c - a) : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ ((1 : ℝ) / 6) ∨
      (slopeV (d + a) (c + b) : ℝ) ≤ 5 * X ^ ((2 : ℝ) / 3) * (Y / X) ^ ((1 : ℝ) / 6) :=
  exists_row_small hX hY (by linarith) hd (three_fractions ha hab hbc hcd h).2.2.2.2.2.1

/-- `A` is a Sidon set for sums of two cubes: all sums `a^3 + b^3` with `a ≤ b` in `A` are
distinct (repeated summands `a = b` included). -/
def CubeSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
    a = c ∧ b = d

/-- An ordered nontrivial collision `a^3 + d^3 = b^3 + c^3` with `0 < a < b ≤ c < d`. -/
def IsCollision (a b c d : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b ≤ c ∧ c < d ∧ a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3

/-- Every nontrivial equality of two sums of two positive cubes is, after ordering, a
collision `a < b ≤ c < d` (the extreme pair balances the middle pair). -/
theorem collision_of_ne {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d)
    (h : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) (hne : ¬ (a = c ∧ b = d)) :
    IsCollision a c d b ∨ IsCollision c a b d := by
  rcases lt_trichotomy a c with hac | hac | hac
  · left
    have h3 : a ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hac (by norm_num)
    have hdb : d ^ 3 < b ^ 3 := by omega
    have : d < b := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hdb
    exact ⟨ha, hac, hcd, this, by omega⟩
  · exfalso
    subst hac
    have : b ^ 3 = d ^ 3 := by omega
    exact hne ⟨rfl, Nat.pow_left_injective (by norm_num) this⟩
  · right
    have h3 : c ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hac (by norm_num)
    have hdb : b ^ 3 < d ^ 3 := by omega
    have : b < d := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hdb
    exact ⟨hc, hac, hab, this, by omega⟩

/-- A set of positive integers containing no collision is a cube-Sidon set. -/
theorem cubeSidon_of_no_collision {A : Set ℕ} (hpos : ∀ n ∈ A, 0 < n)
    (h : ∀ a b c d, a ∈ A → b ∈ A → c ∈ A → d ∈ A → ¬ IsCollision a b c d) : CubeSidon A := by
  intro a ha b hb c hc d hd hab hcd heq
  by_contra hne
  rcases collision_of_ne (hpos a ha) (hpos c hc) hab hcd heq hne with h1 | h1
  · exact h a c d b ha hc hd hb h1
  · exact h c a b d hc ha hb hd h1

/-- The largest root is bounded by the second-smallest: `d^2 < b^3`. -/
theorem sq_top_lt_cube_second {a b c d : ℕ} (h : IsCollision a b c d) : d ^ 2 < b ^ 3 := by
  obtain ⟨ha, hab, hbc, hcd, he⟩ := h
  have h1 : c ≤ d - 1 := by omega
  have h2 : c ^ 3 ≤ (d - 1) ^ 3 := Nat.pow_le_pow_left h1 3
  have hd : 1 ≤ d := by omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  have : 0 < a ^ 3 := by positivity
  nlinarith

/-- `d^3 < 2 c^3`, i.e. `c > 2^{-1/3} d`; in particular `d < 2c`. -/
theorem top_cube_lt {a b c d : ℕ} (h : IsCollision a b c d) : d ^ 3 < 2 * c ^ 3 ∧ d < 2 * c := by
  obtain ⟨ha, hab, hbc, hcd, he⟩ := h
  have h1 : b ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hbc 3
  have h0 : 0 < a ^ 3 := by positivity
  have h3 : d ^ 3 < 2 * c ^ 3 := by omega
  refine ⟨h3, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have : (2 * c) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hc 3
  have e : (2 * c) ^ 3 = 8 * c ^ 3 := by ring
  omega

/-- The two largest dyadic indices differ by at most one. -/
theorem log_top_le {a b c d : ℕ} (h : IsCollision a b c d) :
    Nat.log 2 d ≤ Nat.log 2 c + 1 := by
  have h2 := (top_cube_lt h).2
  have hc : 0 < c := by obtain ⟨ha, hab, hbc, -, -⟩ := h; omega
  have : Nat.log 2 d ≤ Nat.log 2 (2 * c) := Nat.log_mono_right h2.le
  rwa [mul_comm, Nat.log_mul_base (by norm_num) hc.ne'] at this

/-- Ramanujan's example `1^3 + 12^3 = 9^3 + 10^3`: a collision whose smallest root is far
below the other three. -/
theorem collision_1729 : IsCollision 1 9 10 12 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Without an upper bound on the larger roots, `b ≤ Y` forces `d < Y^{3/2}`. -/
theorem top_lt_of_second_le {a b c d : ℕ} (h : IsCollision a b c d) {Y : ℝ} (hb : (b : ℝ) ≤ Y) :
    (d : ℝ) < Y ^ ((3 : ℝ) / 2) := by
  have h1 : (d : ℝ) ^ 2 < (b : ℝ) ^ 3 := by exact_mod_cast sq_top_lt_cube_second h
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hY : 0 ≤ Y := hb0.trans hb
  have h2 : (b : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hb0 hb 3
  have h3 : (Y ^ ((3 : ℝ) / 2)) ^ 2 = Y ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hY _) (by rw [h3]; linarith)

/-- The edge weights of Section 2: if `X ≤ d` and `d^2 < b^3` then
`q_e = (X / b)^{2/9} ≤ X^{2/27}`. -/
theorem weight_le {X b d : ℝ} (hX : 1 ≤ X) (hd : X ≤ d) (hb : 0 < b) (h : d ^ 2 < b ^ 3) :
    (X / b) ^ ((2 : ℝ) / 9) ≤ X ^ ((2 : ℝ) / 27) := by
  have hX0 : 0 < X := by linarith
  have hA3 : (X ^ ((2 : ℝ) / 3)) ^ 3 = X ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hbA : X ^ ((2 : ℝ) / 3) ≤ b := by
    have : (X ^ ((2 : ℝ) / 3)) ^ 3 ≤ b ^ 3 := by
      rw [hA3]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hb.le this
  have hA : 0 < X ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hX0 _
  have h1 : X / b ≤ X ^ ((1 : ℝ) / 3) := by
    have e : X = X ^ ((1 : ℝ) / 3) * X ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [div_le_iff₀ hb]
    calc X = X ^ ((1 : ℝ) / 3) * X ^ ((2 : ℝ) / 3) := e
      _ ≤ X ^ ((1 : ℝ) / 3) * b :=
        mul_le_mul_of_nonneg_left hbA (Real.rpow_nonneg hX0.le _)
  calc (X / b) ^ ((2 : ℝ) / 9) ≤ (X ^ ((1 : ℝ) / 3)) ^ ((2 : ℝ) / 9) :=
        Real.rpow_le_rpow (div_nonneg hX0.le hb.le) h1 (by norm_num)
    _ = X ^ ((2 : ℝ) / 27) := by rw [← Real.rpow_mul hX0.le]; norm_num

/-- **The two-small-roots proposition** (stated, *not proved* here): the number of collisions
`a < b ≤ c < d` with `X ≤ d < 2X` and `b ≤ Y`, for `X ≥ 1` and `1 ≤ Y ≤ 2X`, is
`O(Y^{4/3} (log 2Y)^4)` with an absolute constant.  Its written proof uses
`three_fractions`, `three_rows_conic`, `minors_dvd_nine` and `three_fractions_row_small`
(formalized above) together with the published conic-point count of Browning and
Heath-Brown, the rectangular divisor-sum bound of de la Bretèche and Browning, and Mertens'
theorem in residue classes modulo three, which are not formalized. -/
def TwoSmallRootsProposition : Prop :=
  ∃ C : ℝ, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ 2 * X →
    ({t : ℕ × ℕ × ℕ × ℕ | IsCollision t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
        X ≤ t.2.2.2 ∧ (t.2.2.2 : ℝ) < 2 * X ∧ (t.2.1 : ℝ) ≤ Y}.ncard : ℝ) ≤
      C * Y ^ ((4 : ℝ) / 3) * Real.log (2 * Y) ^ 4

section Phase

variable {e : ℕ → ℝ} {j0 : ℕ}

theorem endpoint_anti (hmono : ∀ j ≥ j0, e (j + 1) ≤ e j) {n m : ℕ} (hn : j0 ≤ n) (hnm : n ≤ m) :
    e m ≤ e n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (hmono k (hn.trans hk)).trans ih

theorem width_anti (hw : ∀ j ≥ j0, e (j + 1) - e (j + 2) ≤ e j - e (j + 1)) {n m : ℕ}
    (hn : j0 ≤ n) (hnm : n ≤ m) : e m - e (m + 1) ≤ e n - e (n + 1) := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (hw k (hn.trans hk)).trans ih

/-- **The order argument of Section 1.**  Let the endpoints `e j` decrease and have
nonincreasing gaps `w_j = e j - e (j+1)` from `j0` on.  If phases satisfy
`θ_n ∈ [e (i_n + 1), e i_n)` at indices with `j0 ≤ i_a`, `i_b ≤ i_c ≤ i_d ≤ i_c + 1` and
`θ_a - θ_b = θ_c - θ_d`, then `i_b ≤ i_a + 2`. -/
theorem phase_gap (hmono : ∀ j ≥ j0, e (j + 1) ≤ e j)
    (hw : ∀ j ≥ j0, e (j + 1) - e (j + 2) ≤ e j - e (j + 1))
    {θa θb θc θd : ℝ} {ia ib ic id : ℕ} (h0 : j0 ≤ ia) (hbc : ib ≤ ic)
    (hcd : ic ≤ id) (hdc : id ≤ ic + 1) (hθa : e (ia + 1) ≤ θa) (hθb : θb < e ib)
    (hθc : θc < e ic) (hθd : e (id + 1) ≤ θd) (heq : θa - θb = θc - θd) : ib ≤ ia + 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : e ib ≤ e (ia + 3) := endpoint_anti hmono (by omega) (by omega)
  have h2 : e (ic + 2) ≤ e (id + 1) := endpoint_anti hmono (by omega) (by omega)
  have w1 : e ic - e (ic + 1) ≤ e (ia + 1) - e (ia + 2) := width_anti hw (by omega) (by omega)
  have w2 : e ic - e (ic + 1) ≤ e (ia + 2) - e (ia + 3) := width_anti hw (by omega) (by omega)
  have w3 : e (ic + 1) - e (ic + 2) ≤ e ic - e (ic + 1) := hw ic (by omega)
  linarith

/-- Phases of a collision: if `θ_n = {α n^3 + β}` and all four phases lie in `[0, 1/4)`, then
the cubic identity holds for the phases as real numbers, so `θ_a - θ_b = θ_c - θ_d`. -/
theorem phase_eq (α β : ℝ) {a b c d : ℕ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    (ha : Int.fract (α * a ^ 3 + β) < 1 / 4) (hb : Int.fract (α * b ^ 3 + β) < 1 / 4)
    (hc : Int.fract (α * c ^ 3 + β) < 1 / 4) (hd : Int.fract (α * d ^ 3 + β) < 1 / 4) :
    Int.fract (α * a ^ 3 + β) - Int.fract (α * b ^ 3 + β) =
      Int.fract (α * c ^ 3 + β) - Int.fract (α * d ^ 3 + β) := by
  have hR : (a : ℝ) ^ 3 + d ^ 3 = b ^ 3 + c ^ 3 := by exact_mod_cast h
  set k : ℤ := ⌊α * b ^ 3 + β⌋ + ⌊α * c ^ 3 + β⌋ - ⌊α * a ^ 3 + β⌋ - ⌊α * d ^ 3 + β⌋
  have hk : Int.fract (α * a ^ 3 + β) + Int.fract (α * d ^ 3 + β) -
      Int.fract (α * b ^ 3 + β) - Int.fract (α * c ^ 3 + β) = (k : ℝ) := by
    simp only [← Int.self_sub_floor, k]; push_cast; linear_combination α * hR
  have f1 := Int.fract_nonneg (α * a ^ 3 + β)
  have f2 := Int.fract_nonneg (α * b ^ 3 + β)
  have f3 := Int.fract_nonneg (α * c ^ 3 + β)
  have f4 := Int.fract_nonneg (α * d ^ 3 + β)
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk2 : (-1 : ℝ) < k := by linarith
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [this] at hk; push_cast at hk; linarith

/-- The phase endpoints `1 / log j`, so that `I_j = [phaseEnd (j+1), phaseEnd j)`. -/
noncomputable def phaseEnd (j : ℕ) : ℝ := 1 / Real.log j

theorem log_pos_of_two_le {j : ℕ} (hj : 2 ≤ j) : 0 < Real.log j :=
  Real.log_pos (by exact_mod_cast hj)

theorem phaseEnd_succ_le {j : ℕ} (hj : 2 ≤ j) : phaseEnd (j + 1) ≤ phaseEnd j := by
  unfold phaseEnd
  apply one_div_le_one_div_of_le (log_pos_of_two_le hj)
  have : (2 : ℝ) ≤ j := by exact_mod_cast hj
  exact Real.log_le_log (by linarith) (by push_cast; linarith)

/-- The lengths `|I_j|` decrease (convexity of `1 / log t`, via AM–HM and
`j (j+2) ≤ (j+1)^2`). -/
theorem phaseEnd_width {j : ℕ} (hj : 2 ≤ j) :
    phaseEnd (j + 1) - phaseEnd (j + 2) ≤ phaseEnd j - phaseEnd (j + 1) := by
  unfold phaseEnd
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hx := log_pos_of_two_le hj
  have hz := log_pos_of_two_le (show 2 ≤ j + 1 by omega)
  have hy := log_pos_of_two_le (show 2 ≤ j + 2 by omega)
  set x := Real.log j
  set z := Real.log ((j + 1 : ℕ) : ℝ)
  set y := Real.log ((j + 2 : ℕ) : ℝ)
  have hsum : x + y ≤ 2 * z := by
    have h1 : x + y = Real.log ((j : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : 2 * z = Real.log (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    rw [h1, h2]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have key : 2 / z ≤ 1 / x + 1 / y := by
    rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ hz (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  have e1 : 2 / z = 1 / z + 1 / z := by ring
  linarith

theorem phaseEnd_lt_quarter {j : ℕ} (hj : 81 ≤ j) : phaseEnd j < 1 / 4 := by
  unfold phaseEnd
  have hj81 : (81 : ℝ) ≤ j := by exact_mod_cast hj
  have h4 : (4 : ℝ) < Real.log j := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_three
    have h0 := Real.exp_pos 1
    have : Real.exp 1 ^ 4 < 3 ^ 4 := by gcongr
    have : (81 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- `n` is *provisionally retained* by the phase pair `(α, β)`: its dyadic index
`i(n) = ⌊log₂ n⌋` is at least `81` (blocks before a fixed index are ignored) and
`{α n^3 + β} ∈ I_{i(n)} = [1 / log (i(n)+1), 1 / log i(n))`. -/
def Provisional (α β : ℝ) (n : ℕ) : Prop :=
  81 ≤ Nat.log 2 n ∧
    Int.fract (α * n ^ 3 + β) ∈ Set.Ico (phaseEnd (Nat.log 2 n + 1)) (phaseEnd (Nat.log 2 n))

/-- **Section 1 of the infinite construction (deterministic part).**  For every phase pair
`(α, β)`, a collision `a < b ≤ c < d` whose four roots are all provisionally retained has
`i(b) - i(a) ≤ 2`, hence `a > b / 8`. -/
theorem provisional_collision_close (α β : ℝ) {a b c d : ℕ} (h : IsCollision a b c d)
    (ha : Provisional α β a) (hb : Provisional α β b) (hc : Provisional α β c)
    (hd : Provisional α β d) : Nat.log 2 b ≤ Nat.log 2 a + 2 ∧ b < 8 * a := by
  obtain ⟨ha0, hab, hbc, hcd, he⟩ := h
  have hlog := log_top_le ⟨ha0, hab, hbc, hcd, he⟩
  have hmono : ∀ j ≥ 81, phaseEnd (j + 1) ≤ phaseEnd j := fun j hj => phaseEnd_succ_le (by omega)
  have hw : ∀ j ≥ 81, phaseEnd (j + 1) - phaseEnd (j + 2) ≤ phaseEnd j - phaseEnd (j + 1) :=
    fun j hj => phaseEnd_width (by omega)
  have quarter : ∀ n, Provisional α β n → Int.fract (α * n ^ 3 + β) < 1 / 4 := fun n hn =>
    hn.2.2.trans_le ((endpoint_anti hmono (le_refl 81) hn.1).trans
      (phaseEnd_lt_quarter le_rfl).le)
  have heq := phase_eq α β he (quarter a ha) (quarter b hb) (quarter c hc) (quarter d hd)
  have hib : Nat.log 2 b ≤ Nat.log 2 a + 2 :=
    phase_gap (j0 := 81) hmono hw ha.1 (Nat.log_mono_right hbc) (Nat.log_mono_right hcd.le) hlog
      ha.2.1 hb.2.2 hc.2.2 hd.2.1 heq
  refine ⟨hib, ?_⟩
  have h1 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have h2 : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (Nat.log 2 a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  have : 2 ^ (Nat.log 2 a + 3) = 8 * 2 ^ Nat.log 2 a := by ring
  omega

end Phase

/-! ### Section 2: divisor bounds for fixed roots -/

theorem fibre_sum_cubes {x y x0 y0 : ℕ} (hx0 : 0 < x0) (hs : x + y = x0 + y0)
    (hm : x ^ 3 + y ^ 3 = x0 ^ 3 + y0 ^ 3) : (x, y) = (x0, y0) ∨ (x, y) = (y0, x0) := by
  have hsZ : (x : ℤ) + y = x0 + y0 := by exact_mod_cast hs
  have hmZ : (x : ℤ) ^ 3 + y ^ 3 = x0 ^ 3 + y0 ^ 3 := by exact_mod_cast hm
  have hy : (y : ℤ) = x0 + y0 - x := by linarith
  rw [hy] at hmZ
  have hprod : ((x : ℤ) - x0) * ((x : ℤ) - y0) * (3 * ((x0 : ℤ) + y0)) = 0 := by
    linear_combination hmZ
  have hne : (3 * ((x0 : ℤ) + y0)) ≠ 0 := by omega
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h1 | h1
    · left; ext <;> simp <;> omega
    · right; ext <;> simp <;> omega
  · exact absurd h hne

/-- **Section 2.** `x^3 + y^3 = m` has at most `2 τ(m)` ordered positive solutions: the sum
`x + y` divides `m` and determines the pair up to order. -/
theorem sum_two_cubes_card_le (m : ℕ) :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = m}.ncard ≤ 2 * m.divisors.card := by
  classical
  set s := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p : ℕ × ℕ => p.1 ^ 3 + p.2 ^ 3 = m)
  have hset : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = m} = ↑s := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, s]
    constructor
    · rintro ⟨hx, hy, h⟩
      have h1 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
      have h2 : y ≤ y ^ 3 := Nat.le_self_pow (by norm_num) y
      exact ⟨⟨⟨hx, by omega⟩, ⟨hy, by omega⟩⟩, h⟩
    · rintro ⟨⟨⟨hx, -⟩, ⟨hy, -⟩⟩, h⟩; exact ⟨hx, hy, h⟩
  rw [hset, Set.ncard_coe_finset]
  have himg : s.image (fun p => p.1 + p.2) ⊆ m.divisors := by
    intro t ht
    simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    obtain ⟨⟨x, y⟩, ⟨⟨⟨hx, -⟩, -⟩, h⟩, rfl⟩ := ht
    simp only at hx h ⊢
    rw [Nat.mem_divisors]
    refine ⟨?_, by have := pow_pos (show 0 < x by omega) 3; omega⟩
    rw [← h]
    exact Int.natCast_dvd_natCast.mp ⟨(x : ℤ) ^ 2 - x * y + y ^ 2, by push_cast; ring⟩
  refine (Finset.card_le_mul_card_image s 2 ?_).trans
    (Nat.mul_le_mul_left 2 (Finset.card_le_card himg))
  intro t _
  by_cases hne : (s.filter (fun p => p.1 + p.2 = t)).Nonempty
  · obtain ⟨⟨x0, y0⟩, h0⟩ := hne
    simp only [Finset.mem_filter, s, Finset.mem_product, Finset.mem_Icc] at h0
    have hsub : s.filter (fun p => p.1 + p.2 = t) ⊆ {(x0, y0), (y0, x0)} := by
      intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, s, Finset.mem_product, Finset.mem_Icc] at hp
      have := fibre_sum_cubes (x := x) (y := y) (x0 := x0) (y0 := y0) h0.1.1.1.1 (by omega) (by omega)
      rcases this with h | h <;> simp [h]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Section 2.** A nonzero difference of cubes `x^3 - y^3 = m` (`x > y ≥ 1`) has at most
`τ(m)` solutions: the difference `x - y` divides `m` and determines the pair. -/
theorem diff_two_cubes_card_le (m : ℕ) :
    {p : ℕ × ℕ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + m}.ncard ≤ m.divisors.card := by
  classical
  set s := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun p : ℕ × ℕ => 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + m)
  have hset : {p : ℕ × ℕ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + m} = ↑s := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, s]
    constructor
    · rintro ⟨hy, hyx, h⟩
      refine ⟨⟨⟨by omega, ?_⟩, ⟨hy, ?_⟩⟩, hy, hyx, h⟩
      · obtain ⟨e, rfl⟩ : ∃ e, x = e + 1 := ⟨x - 1, by omega⟩
        have : y ^ 3 ≤ e ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith
      · obtain ⟨e, rfl⟩ : ∃ e, x = e + 1 := ⟨x - 1, by omega⟩
        have : y ^ 3 ≤ e ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith
    · rintro ⟨-, h⟩; exact h
  rw [hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) ↑s := by
    intro ⟨x, y⟩ hp ⟨x0, y0⟩ hp0 heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq, s] at hp hp0
    simp only at heq
    obtain ⟨-, hy, hyx, h⟩ := hp
    obtain ⟨-, hy0, hyx0, h0⟩ := hp0
    have hxZ : (x : ℤ) = y + ((x : ℤ) - y) := by ring
    have hsZ : (x : ℤ) - y = (x0 : ℤ) - y0 := by omega
    have hZ : (x : ℤ) ^ 3 - y ^ 3 = (x0 : ℤ) ^ 3 - y0 ^ 3 := by
      have : (x : ℤ) ^ 3 = y ^ 3 + m := by exact_mod_cast h
      have : (x0 : ℤ) ^ 3 = y0 ^ 3 + m := by exact_mod_cast h0
      linarith
    have hx0 : (x0 : ℤ) = y0 + ((x : ℤ) - y) := by linarith
    have hprod : ((y : ℤ) - y0) * (3 * ((x : ℤ) - y) * ((y : ℤ) + y0 + ((x : ℤ) - y))) = 0 := by
      rw [hx0] at hZ; linear_combination hZ
    have hne : 3 * ((x : ℤ) - y) * ((y : ℤ) + y0 + ((x : ℤ) - y)) ≠ 0 := by
      have : (0 : ℤ) < (x : ℤ) - y := by omega
      have : (0 : ℤ) < (y : ℤ) + y0 + ((x : ℤ) - y) := by omega
      positivity
    have hyy : (y : ℤ) = y0 := by
      rcases mul_eq_zero.mp hprod with h1 | h1
      · linarith
      · exact absurd h1 hne
    have : y = y0 := by exact_mod_cast hyy
    subst this
    ext <;> simp; omega
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
  obtain ⟨⟨x, y⟩, ⟨-, hy, hyx, h⟩, rfl⟩ := ht
  simp only at hy hyx h ⊢
  rw [Nat.mem_divisors]
  refine ⟨?_, ?_⟩
  · have hm : m = x ^ 3 - y ^ 3 := by omega
    rw [hm]
    exact Nat.sub_dvd_pow_sub_pow x y 3
  · intro hm0; subst hm0
    have : y ^ 3 < x ^ 3 := Nat.pow_lt_pow_left hyx (by norm_num)
    omega

/-! ### Section 4: deletion of the largest roots and arbitrary cutoffs -/

/-- The dyadic block `B_j = [2^j, 2^{j+1})`. -/
def block (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))

/-- The first half `[2^j, 3·2^{j-1})` of `B_j` (used for `j ≥ 1`). -/
def halfLow (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (3 * 2 ^ (j - 1))

/-- The second half `[3·2^{j-1}, 2^{j+1})` of `B_j` (used for `j ≥ 1`). -/
def halfHigh (j : ℕ) : Finset ℕ := Finset.Ico (3 * 2 ^ (j - 1)) (2 ^ (j + 1))

open Classical in
/-- The collisions `a < b ≤ c < d` with all four roots in `S` and largest root `d ∈ B_j`. -/
noncomputable def collisionsTop (S : Set ℕ) (j : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (2 ^ (j + 1)) ×ˢ Finset.range (2 ^ (j + 1)) ×ˢ Finset.range (2 ^ (j + 1)) ×ˢ
      block j).filter
    (fun t => IsCollision t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2.1 ∈ S ∧ t.2.2.2 ∈ S)

/-- Delete from `S` the largest root of every collision inside `S`. -/
def deleteTops (S : Set ℕ) : Set ℕ :=
  {n ∈ S | ¬ ∃ a b c, IsCollision a b c n ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S}

theorem deleteTops_subset (S : Set ℕ) : deleteTops S ⊆ S := fun _ h => h.1

/-- Deleting the largest root of each collision leaves a cube-Sidon set (no collision can be
created by deletion). -/
theorem deleteTops_cubeSidon {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n) : CubeSidon (deleteTops S) := by
  apply cubeSidon_of_no_collision (fun n hn => hpos n hn.1)
  intro a b c d ha hb hc hd hcol
  exact hd.2 ⟨a, b, c, hcol, ha.1, hb.1, hc.1⟩

open Classical in
/-- Each deleted element of a part `H` of `B_j` is the largest root of a collision counted in
`collisionsTop S j`. -/
theorem card_filter_le_deleteTops (S : Set ℕ) (j : ℕ) (H : Finset ℕ) (hH : H ⊆ block j) :
    (H.filter (· ∈ S)).card ≤ (H.filter (· ∈ deleteTops S)).card + (collisionsTop S j).card := by
  have hsub : H.filter (· ∈ S) ⊆
      H.filter (· ∈ deleteTops S) ∪ (collisionsTop S j).image (fun t => t.2.2.2) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    by_cases hdel : n ∈ deleteTops S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hdel⟩)
    · apply Finset.mem_union_right
      have : ∃ a b c, IsCollision a b c n ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S := by
        by_contra hno; exact hdel ⟨hn.2, hno⟩
      obtain ⟨a, b, c, hcol, ha, hb, hc⟩ := this
      have hnB := hH hn.1
      have hn2 : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hnB).2
      have ⟨_, hab, hbc, hcn, _⟩ := hcol
      refine Finset.mem_image.mpr ⟨(a, b, c, n), ?_, rfl⟩
      simp only [collisionsTop, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega, hnB⟩, hcol, ha, hb, hc, hn.2⟩
  calc (H.filter (· ∈ S)).card
      ≤ (H.filter (· ∈ deleteTops S) ∪ (collisionsTop S j).image (fun t => t.2.2.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (H.filter (· ∈ deleteTops S)).card + ((collisionsTop S j).image (fun t => t.2.2.2)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

theorem halfLow_subset {j : ℕ} (hj : 1 ≤ j) : halfLow j ⊆ block j := by
  intro n hn
  simp only [halfLow, block, Finset.mem_Ico] at hn ⊢
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hn
  refine ⟨hn.1, ?_⟩
  have : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
  omega

theorem halfHigh_subset {j : ℕ} (hj : 1 ≤ j) : halfHigh j ⊆ block j := by
  intro n hn
  simp only [halfHigh, block, Finset.mem_Ico] at hn ⊢
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hn
  refine ⟨?_, hn.2⟩
  have : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  omega

/-- The target size `M_j = 2^{8j/9} / (j^{5/3} (log j)^{2/3})` of the two halves of `B_j`
(the note's `M_j = X^{8/9} L_j w_j ≍ X^{8/9} j^{-5/3} (log j)^{-2/3}`, `X = 2^j`). -/
noncomputable def M (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j) ^ ((8 : ℝ) / 9) / ((j : ℝ) ^ ((5 : ℝ) / 3) * Real.log j ^ ((2 : ℝ) / 3))

open Classical in
/-- **The realization fixed at the end of Section 4 of the infinite construction.**  There is a
set `S` of positive integers (the provisionally retained and then independently thinned roots),
sizes `m j` and constants `κ > 0`, `j₀` such that for every `j ≥ j₀`: `m j ≥ κ M_j`, each half
of `B_j` contains at least `m j` elements of `S`, and at most `m j / 2` collisions
`a < b ≤ c < d` inside `S` have their largest root in `B_j` (the four-distinct-root collisions
and the repeated-middle-root ones together).  In the note, `m j = c₀ η M_j / 2` with its own
`M_j = X^{8/9} L_j w_j ≍ M j`.

This is a claim of the written note itself (the conclusion of its Sections 1–4, which rest on
the two-small-roots proposition, the uniform counting of Section 2 and the second-moment
arguments); it is **not** proved here and is used only as the explicit hypothesis of
`main_of_phaseThinningOutcome`. -/
def PhaseThinningOutcome : Prop :=
  ∃ S : Set ℕ, (∀ n ∈ S, 0 < n) ∧ ∃ m : ℕ → ℝ, ∃ κ : ℝ, 0 < κ ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
    κ * M j ≤ m j ∧
    m j ≤ ((halfLow j).filter (· ∈ S)).card ∧
    m j ≤ ((halfHigh j).filter (· ∈ S)).card ∧
    ((collisionsTop S j).card : ℝ) ≤ m j / 2

/-- The conclusion of the main theorem of the infinite construction: an infinite cube-Sidon
set of positive integers with
`|A ∩ [x, 2x)| ≥ C x^{8/9} / ((log x)^{5/3} (log log x)^{2/3})` for all sufficiently large
real `x`. -/
def MainStatement : Prop :=
  ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ A.Infinite ∧ CubeSidon A ∧
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      C * x ^ ((8 : ℝ) / 9) / (Real.log x ^ ((5 : ℝ) / 3) * Real.log (Real.log x) ^ ((2 : ℝ) / 3))
        ≤ ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ).ncard

/-- Lower bound for `M_k` in terms of `x` when `2^k ≥ x / 2` and `3 ≤ k ≤ 3 log x`. -/
theorem M_lower {x : ℝ} {k : ℕ} (hk3 : 3 ≤ k) (hx : 0 < x) (hxk : x / 2 ≤ (2 : ℝ) ^ k)
    (hkL : (k : ℝ) ≤ 3 * Real.log x) (hL : 3 ≤ Real.log x) :
    x ^ ((8 : ℝ) / 9) /
        (36 * (Real.log x ^ ((5 : ℝ) / 3) * Real.log (Real.log x) ^ ((2 : ℝ) / 3))) ≤ M k := by
  set L := Real.log x
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  -- numerator
  have hnum : x ^ ((8 : ℝ) / 9) / 2 ≤ ((2 : ℝ) ^ k) ^ ((8 : ℝ) / 9) := by
    have h1 : (x / 2) ^ ((8 : ℝ) / 9) ≤ ((2 : ℝ) ^ k) ^ ((8 : ℝ) / 9) :=
      Real.rpow_le_rpow (by positivity) hxk (by norm_num)
    rw [Real.div_rpow hx.le (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ ((8 : ℝ) / 9) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (8 : ℝ) / 9 ≤ 1 by norm_num)
      simpa using this
    have h3 : 0 < x ^ ((8 : ℝ) / 9) := Real.rpow_pos_of_pos hx _
    calc x ^ ((8 : ℝ) / 9) / 2 ≤ x ^ ((8 : ℝ) / 9) / (2 : ℝ) ^ ((8 : ℝ) / 9) :=
          div_le_div_of_nonneg_left h3.le (by positivity) h2
      _ ≤ _ := h1
  -- denominator
  have hd1 : (k : ℝ) ^ ((5 : ℝ) / 3) ≤ 9 * L ^ ((5 : ℝ) / 3) := by
    have h1 : (k : ℝ) ^ ((5 : ℝ) / 3) ≤ (3 * L) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hkL (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2 : (3 : ℝ) ^ ((5 : ℝ) / 3) ≤ 9 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) (show (5 : ℝ) / 3 ≤ 2 by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
    have h3 : 0 ≤ L ^ ((5 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hd2 : Real.log k ^ ((2 : ℝ) / 3) ≤ 2 * Real.log L ^ ((2 : ℝ) / 3) := by
    have h1 : Real.log k ≤ 2 * Real.log L := by
      have : Real.log k ≤ Real.log (L ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h2 : Real.log k ^ ((2 : ℝ) / 3) ≤ (2 * Real.log L) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hlogk.le h1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hlogL.le] at h2
    have h3 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (2 : ℝ) / 3 ≤ 1 by norm_num)
      simpa using this
    have h4 : 0 ≤ Real.log L ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hlogL.le _
    nlinarith
  have hk53 : 0 < (k : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hlk : 0 < Real.log k ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlogk _
  have hden : (k : ℝ) ^ ((5 : ℝ) / 3) * Real.log k ^ ((2 : ℝ) / 3) ≤
      18 * (L ^ ((5 : ℝ) / 3) * Real.log L ^ ((2 : ℝ) / 3)) := by
    have := mul_le_mul hd1 hd2 hlk.le (by positivity)
    nlinarith
  unfold M
  calc x ^ ((8 : ℝ) / 9) / (36 * (L ^ ((5 : ℝ) / 3) * Real.log L ^ ((2 : ℝ) / 3)))
      = (x ^ ((8 : ℝ) / 9) / 2) / (18 * (L ^ ((5 : ℝ) / 3) * Real.log L ^ ((2 : ℝ) / 3))) := by
        rw [div_div]; ring_nf
    _ ≤ ((2 : ℝ) ^ k) ^ ((8 : ℝ) / 9) /
          ((k : ℝ) ^ ((5 : ℝ) / 3) * Real.log k ^ ((2 : ℝ) / 3)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden

open Classical in
/-- Counting in a part `H` of `[x, 2x)`. -/
theorem card_le_ncard_window (A : Set ℕ) (x : ℝ) (H : Finset ℕ)
    (hH : ∀ n ∈ H, x ≤ n ∧ (n : ℝ) < 2 * x) :
    ((H.filter (· ∈ A)).card : ℝ) ≤ ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ).ncard := by
  have hfin : ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ).Finite :=
    (Set.finite_Iio ⌈2 * x⌉₊).subset (fun n hn => Nat.lt_ceil.mpr hn.2.2)
  have := Set.ncard_le_ncard (s := ↑(H.filter (· ∈ A)))
    (t := ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ))
    (by intro n hn
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn
        exact ⟨hn.2, hH n hn.1⟩) hfin
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

/-- **Main theorem of the infinite construction, conditional on the note's Section 1–4
realization.**  From the realization `PhaseThinningOutcome`, deleting the largest root of every
collision gives an infinite cube-Sidon set `A` of positive integers with
`|A ∩ [x, 2x)| ≥ C x^{8/9} / ((log x)^{5/3} (log log x)^{2/3})` for all large real `x`. -/
theorem main_of_phaseThinningOutcome (h : PhaseThinningOutcome) : MainStatement := by
  classical
  obtain ⟨S, hpos, m, κ, hκ, j₀, hS⟩ := h
  set A := deleteTops S with hA
  have hApos : ∀ a ∈ A, 0 < a := fun a ha => hpos a ha.1
  have hcount : ∀ j, j₀ ≤ j → ∀ H : Finset ℕ, H ⊆ block j →
      m j ≤ (H.filter (· ∈ S)).card → κ * M j / 2 ≤ (H.filter (· ∈ A)).card := by
    intro j hj H hH hHS
    have h1 := card_filter_le_deleteTops S j H hH
    have h2 := (hS j hj).2.2.2
    have h3 := (hS j hj).1
    have h1' : ((H.filter (· ∈ S)).card : ℝ) ≤
        (H.filter (· ∈ A)).card + (collisionsTop S j).card := by exact_mod_cast h1
    linarith
  set J := max j₀ 7
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- the bound for all `x ≥ 2^J`
  have hbound : ∀ x : ℝ, (2 : ℝ) ^ J ≤ x →
      (κ / 72) * x ^ ((8 : ℝ) / 9) /
          (Real.log x ^ ((5 : ℝ) / 3) * Real.log (Real.log x) ^ ((2 : ℝ) / 3))
        ≤ ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ).ncard := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hn0 : 2 ^ J ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
    set n0 := ⌊x⌋₊
    set j := Nat.log 2 n0 with hj_def
    have hjJ : J ≤ j := Nat.le_log_of_pow_le (by norm_num) hn0
    have hn0pos : n0 ≠ 0 := by have := Nat.one_le_two_pow (n := J); omega
    have h2j : 2 ^ j ≤ n0 := Nat.pow_log_le_self 2 hn0pos
    have hn0lt : n0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n0
    have h2jx : (2 : ℝ) ^ j ≤ x := by
      have : ((2 ^ j : ℕ) : ℝ) ≤ n0 := by exact_mod_cast h2j
      push_cast at this; exact this.trans (Nat.floor_le hx0.le)
    have hx2j : x < 2 * (2 : ℝ) ^ j := by
      have h1 := Nat.lt_floor_add_one x
      have : ((n0 + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hn0lt
      push_cast at this; rw [pow_succ] at this; linarith
    set L := Real.log x
    have hjL : (j : ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2jx
    have hj7 : (7 : ℝ) ≤ j := by exact_mod_cast (le_trans (le_max_right _ _) hjJ)
    have hL3 : 3 ≤ L := by nlinarith
    have hj2L : (j : ℝ) ≤ 2 * L := by nlinarith
    have hj0 : j₀ ≤ j := le_trans (le_max_left _ _) hjJ
    have hj3 : 3 ≤ j := by exact_mod_cast (show (3 : ℝ) ≤ j by linarith)
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hgoal : (κ / 72) * x ^ ((8 : ℝ) / 9) /
        (L ^ ((5 : ℝ) / 3) * Real.log L ^ ((2 : ℝ) / 3)) =
        κ / 2 * (x ^ ((8 : ℝ) / 9) /
          (36 * (L ^ ((5 : ℝ) / 3) * Real.log L ^ ((2 : ℝ) / 3)))) := by
      field_simp; ring
    rw [hgoal]
    have h2i : (2 : ℝ) ^ j = 2 * 2 ^ i := by rw [hi, pow_succ]; ring
    by_cases hcase : x ≤ 3 * (2 : ℝ) ^ i
    · -- second half of `B_j`
      have hsub : halfHigh j ⊆ block j := halfHigh_subset (by omega)
      have hwin : ∀ n ∈ halfHigh j, x ≤ n ∧ (n : ℝ) < 2 * x := by
        intro n hn
        simp only [halfHigh, Finset.mem_Ico, hi, Nat.add_sub_cancel] at hn
        have h1 : ((3 * 2 ^ i : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
        have h2 : (n : ℝ) < ((2 ^ (i + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
        push_cast at h1 h2
        rw [pow_succ, pow_succ] at h2
        constructor <;> nlinarith
      have hc := hcount j hj0 _ hsub (hS j hj0).2.2.1
      have hM := M_lower hj3 hx0 (by linarith) (by linarith) hL3
      have hwA := card_le_ncard_window A x _ hwin
      nlinarith
    · -- first half of `B_{j+1}`
      rw [not_le] at hcase
      have hsub : halfLow (j + 1) ⊆ block (j + 1) := halfLow_subset (by omega)
      have hwin : ∀ n ∈ halfLow (j + 1), x ≤ n ∧ (n : ℝ) < 2 * x := by
        intro n hn
        simp only [halfLow, Finset.mem_Ico, Nat.add_sub_cancel] at hn
        have h1 : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
        have h2 : (n : ℝ) < ((3 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast hn.2
        push_cast at h1 h2
        rw [pow_succ] at h1
        constructor <;> nlinarith
      have hc := hcount (j + 1) (by omega) _ hsub (hS (j + 1) (by omega)).2.1
      have hM := M_lower (k := j + 1) (by omega) hx0 (by rw [pow_succ]; linarith)
        (by push_cast; linarith) hL3
      have hwA := card_le_ncard_window A x _ hwin
      nlinarith
  refine ⟨A, hApos, ?_, deleteTops_cubeSidon hpos, κ / 72, by positivity, (2 : ℝ) ^ J, hbound⟩
  -- infinitude: the window counts are eventually positive
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  set x : ℝ := max ((2 : ℝ) ^ J) ((N : ℝ) + 1 + 16)
  have hxJ : (2 : ℝ) ^ J ≤ x := le_max_left _ _
  have hxN : (N : ℝ) + 17 ≤ x := by have := le_max_right ((2 : ℝ) ^ J) ((N : ℝ) + 1 + 16); linarith
  have hb := hbound x hxJ
  have hempty : ({n ∈ A | x ≤ n ∧ (n : ℝ) < 2 * x} : Set ℕ) = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hn hxn
    have : n ≤ N := hN hn
    have : (n : ℝ) ≤ N := by exact_mod_cast this
    linarith
  rw [hempty, Set.ncard_empty] at hb
  have hx0 : (17 : ℝ) ≤ x := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_three; linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have : 0 < (κ / 72) * x ^ ((8 : ℝ) / 9) /
      (Real.log x ^ ((5 : ℝ) / 3) * Real.log (Real.log x) ^ ((2 : ℝ) / 3)) := by
    have := Real.rpow_pos_of_pos (show 0 < x by linarith) ((8 : ℝ) / 9)
    have := Real.rpow_pos_of_pos (show 0 < Real.log x by linarith) ((5 : ℝ) / 3)
    have := Real.rpow_pos_of_pos hLL ((2 : ℝ) / 3)
    positivity
  push_cast at hb
  linarith

end Erdos1206SidonCubes


namespace Erdos1206SidonCubes

/-- Sanity: the definition `CubeSidon` rejects the Ramanujan collision. -/
theorem not_cubeSidon_1729 : ¬ CubeSidon {1, 9, 10, 12} := by
  intro h
  have := h 1 (by simp) 12 (by simp) 9 (by simp) 10 (by simp) (by norm_num) (by norm_num)
    (by norm_num)
  omega

/-- Sanity: `CubeSidon` is not vacuous, a singleton set is cube-Sidon. -/
theorem cubeSidon_singleton : CubeSidon {5} := by
  intro a ha b hb c hc d hd _ _ _
  simp at ha hb hc hd; subst ha hb hc hd; exact ⟨rfl, rfl⟩

/-- Sanity: the half-blocks partition the block for `j ≥ 1`. -/
example : halfLow 3 = Finset.Ico 8 12 ∧ halfHigh 3 = Finset.Ico 12 16 := by decide

/-- Sanity: `collisionsTop` sees the Ramanujan collision with top 12 ∈ B_3. -/
theorem mem_collisionsTop_1729 : ((1, 9, 10, 12) : ℕ × ℕ × ℕ × ℕ) ∈ collisionsTop {1, 9, 10, 12} 3 := by
  classical
  unfold collisionsTop
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, block, Finset.mem_Ico]
  refine ⟨by norm_num, collision_1729, by simp, by simp, by simp, by simp⟩

/-- Sanity: deleting tops of `{1, 9, 10, 12}` removes exactly `12`. -/
theorem twelve_not_mem_deleteTops : 12 ∉ deleteTops {1, 9, 10, 12} := by
  intro h; exact h.2 ⟨1, 9, 10, collision_1729, by simp, by simp, by simp⟩

/-- The "in particular" corollary's first step, written as the note does: `d^2 ≤ d^3 - c^3`. -/
theorem sq_top_le_cube_diff {a b c d : ℕ} (h : IsCollision a b c d) : d ^ 2 ≤ d ^ 3 - c ^ 3 := by
  obtain ⟨ha, hab, hbc, hcd, he⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e, d = c + 1 + e := ⟨d - c - 1, by omega⟩
  have : c ^ 3 + (c + 1 + e) ^ 2 ≤ (c + 1 + e) ^ 3 := by nlinarith [sq_nonneg c, sq_nonneg e]
  omega

end Erdos1206SidonCubes

