import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Complex ball arithmetic with integer endpoints

A `Ball` is a center and a radius, all integers with the common denominator `10^30`. The
operations below are evaluated by the kernel; each `Mem` lemma states the analytic fact that the
integers certify. This replaces the dyadic rectangles of `verify.py`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex

/-- A ball with center `(re + im I)/den` and radius `rad/den`. -/
structure Ball where
  re : ℤ
  im : ℤ
  rad : ℕ

namespace Ball

/-- The common denominator. -/
def den : ℕ := 10 ^ 30

lemma den_pos : (0 : ℝ) < den := by unfold den; positivity
lemma den_ne : (den : ℂ) ≠ 0 := by exact_mod_cast den_pos.ne'

/-- The center, multiplied by the denominator. -/
noncomputable def ctr (b : Ball) : ℂ := b.re + b.im * I

/-- Membership of a complex number in a ball. -/
def Mem (z : ℂ) (b : Ball) : Prop := ‖z * den - b.ctr‖ ≤ b.rad

lemma mem_congr {z w : ℂ} {b : Ball} (h : Mem z b) (e : w = z) : Mem w b := e ▸ h

def zero : Ball := ⟨0, 0, 0⟩
def add (a b : Ball) : Ball := ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩
def neg (a : Ball) : Ball := ⟨-a.re, -a.im, a.rad⟩
/-- Multiplication by `-I`. -/
def rot (b : Ball) : Ball := ⟨b.im, -b.re, b.rad⟩
def mul (a b : Ball) : Ball :=
  ⟨(a.re * b.re - a.im * b.im) / den, (a.re * b.im + a.im * b.re) / den,
    (a.rad * (b.re.natAbs + b.im.natAbs + b.rad) + b.rad * (a.re.natAbs + a.im.natAbs)) / den + 3⟩
/-- Multiplication by the rational number `p/q`. -/
def smulQ (p : ℤ) (q : ℕ) (b : Ball) : Ball :=
  ⟨b.re * p / q, b.im * p / q, b.rad * p.natAbs / q + 3⟩
/-- The Gaussian rational `(p + r I)/q`. -/
def ofQ (p r : ℤ) (q : ℕ) : Ball := ⟨p * den / q, r * den / q, 2⟩
def widen (e : ℕ) (b : Ball) : Ball := ⟨b.re, b.im, b.rad + e⟩
/-- Inverse of a ball whose center has real part larger than the radius. -/
def inv (b : Ball) : Ball :=
  ⟨b.re * (den * den) / (b.re * b.re + b.im * b.im), -b.im * (den * den) /
    (b.re * b.re + b.im * b.im),
    b.rad * (den * den) / (b.re.natAbs * (b.re.natAbs - b.rad)) + 3⟩

lemma mem_zero : Mem 0 zero := by simp [Mem, zero, ctr]

lemma mem_add {z w : ℂ} {a b : Ball} (hz : Mem z a) (hw : Mem w b) : Mem (z + w) (add a b) := by
  unfold Mem at *
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le hz hw).trans (le_of_eq ?_))
  · congr 1; simp only [ctr, add]; push_cast; ring
  · simp [add]

lemma mem_neg {z : ℂ} {a : Ball} (hz : Mem z a) : Mem (-z) (neg a) := by
  unfold Mem at *
  rw [← norm_neg] at hz
  refine le_trans (le_of_eq ?_) hz
  congr 1; simp only [ctr, neg]; push_cast; ring

lemma mem_sub {z w : ℂ} {a b : Ball} (hz : Mem z a) (hw : Mem w b) :
    Mem (z - w) (add a (neg b)) := by
  rw [sub_eq_add_neg]; exact mem_add hz (mem_neg hw)

lemma mem_rot {z : ℂ} {a : Ball} (hz : Mem z a) : Mem (-I * z) (rot a) := by
  unfold Mem at *
  have h : -I * z * den - (rot a).ctr = -I * (z * den - a.ctr) := by
    simp only [ctr, rot]; push_cast; linear_combination (-(a.im : ℂ)) * I_mul_I
  rw [h, norm_mul]; simpa [rot] using hz

lemma mem_widen {z w : ℂ} {a : Ball} {e : ℕ} (hz : Mem z a) (h : ‖w - z‖ * den ≤ e) :
    Mem w (widen e a) := by
  unfold Mem at *
  have h1 : w * den - (widen e a).ctr = (z * den - a.ctr) + (w - z) * den := by
    simp only [ctr, widen]; ring
  rw [h1]
  refine (norm_add_le_of_le hz (le_of_eq_of_le ?_ h)).trans (by simp [widen])
  rw [norm_mul, norm_natCast]

lemma floor_err (n : ℤ) {q : ℤ} (hq : 0 < q) : |((n / q : ℤ) : ℝ) - (n : ℝ) / q| ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Int.emod_add_mul_ediv n q
  have h2 := Int.emod_nonneg n hq.ne'
  have h3 := Int.emod_lt_of_pos n hq
  have h1' : ((n % q : ℤ) : ℝ) + q * ((n / q : ℤ) : ℝ) = n := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ ((n % q : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((n % q : ℤ) : ℝ) < q := by exact_mod_cast h3
  have h4 : (n : ℝ) / q = ((n / q : ℤ) : ℝ) + ((n % q : ℤ) : ℝ) / q := by
    rw [← h1']; field_simp; ring
  have h5 : ((n % q : ℤ) : ℝ) / q ≤ 1 := (div_le_one hq').2 h3'.le
  have h6 : 0 ≤ ((n % q : ℤ) : ℝ) / q := by positivity
  rw [h4, abs_le]; constructor <;> linarith

lemma floor_err₂ (m n : ℤ) {q : ℤ} (hq : 0 < q) :
    ‖((m : ℂ) + n * I) / q - (((m / q : ℤ) : ℂ) + ((n / q : ℤ) : ℂ) * I)‖ ≤ 2 := by
  have e : ((m : ℂ) + n * I) / q - (((m / q : ℤ) : ℂ) + ((n / q : ℤ) : ℂ) * I) =
      ((-(((m / q : ℤ) : ℝ) - (m : ℝ) / q) : ℝ) : ℂ) +
        ((-(((n / q : ℤ) : ℝ) - (n : ℝ) / q) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_neg]
  linarith [floor_err m hq, floor_err n hq]

lemma nat_floor (n q : ℕ) (hq : 0 < q) : (n : ℝ) / q ≤ ((n / q : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hq)]
  have := Nat.lt_div_mul_add hq (a := n)
  have h : (n : ℝ) < ((n / q : ℕ) : ℝ) * q + q := by exact_mod_cast this
  linarith

lemma norm_ctr_le (b : Ball) : ‖b.ctr‖ ≤ b.re.natAbs + b.im.natAbs := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_I, mul_one, norm_intCast, norm_intCast, Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast; rfl

lemma mem_mul {z w : ℂ} {a b : Ball} (hz : Mem z a) (hw : Mem w b) : Mem (z * w) (mul a b) := by
  unfold Mem at *
  have hd := den_ne
  set e₁ := z * den - a.ctr
  set e₂ := w * den - b.ctr
  have h1 : z * w * den - (mul a b).ctr = (e₁ * (b.ctr + e₂) + e₂ * a.ctr) / den +
      ((((a.re * b.re - a.im * b.im : ℤ) : ℂ) + ((a.re * b.im + a.im * b.re : ℤ) : ℂ) * I) /
        ((den : ℤ) : ℂ) - (mul a b).ctr) := by
    have h2 : z * w * den = ((z * den) * (w * den)) / den := by field_simp
    rw [h2, show z * den = a.ctr + e₁ by simp [e₁], show w * den = b.ctr + e₂ by simp [e₂],
      ← sub_eq_zero]
    have h3 : a.ctr * b.ctr = ((a.re * b.re - a.im * b.im : ℤ) : ℂ) +
        ((a.re * b.im + a.im * b.re : ℤ) : ℂ) * I := by
      simp only [ctr]; push_cast; linear_combination (a.im * b.im : ℂ) * I_mul_I
    rw [← h3, Int.cast_natCast]; ring
  rw [h1]
  have h4 := floor_err₂ (a.re * b.re - a.im * b.im) (a.re * b.im + a.im * b.re)
    (q := (den : ℤ)) (by unfold den; norm_num)
  have h5 : ‖(e₁ * (b.ctr + e₂) + e₂ * a.ctr) / den‖ ≤
      ((a.rad * (b.re.natAbs + b.im.natAbs + b.rad) +
        b.rad * (a.re.natAbs + a.im.natAbs) : ℕ) : ℝ) / den := by
    rw [norm_div, norm_natCast]
    refine div_le_div_of_nonneg_right ?_ den_pos.le
    have h6 : ‖b.ctr + e₂‖ ≤ b.re.natAbs + b.im.natAbs + b.rad :=
      norm_add_le_of_le (norm_ctr_le b) hw
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]; push_cast
    have := norm_ctr_le a
    simp only [Nat.cast_natAbs, Int.cast_abs] at this h6 ⊢
    gcongr
  have h7 := nat_floor (a.rad * (b.re.natAbs + b.im.natAbs + b.rad) +
    b.rad * (a.re.natAbs + a.im.natAbs)) den (by unfold den; positivity)
  refine (norm_add_le_of_le (h5.trans h7) h4).trans (le_of_eq ?_)
  simp only [mul]; push_cast; ring

lemma mem_smulQ {z : ℂ} {a : Ball} (hz : Mem z a) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    Mem ((p : ℂ) / q * z) (smulQ p q a) := by
  unfold Mem at *
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (p : ℂ) / q * z * den - (smulQ p q a).ctr = (p : ℂ) / q * (z * den - a.ctr) +
      ((((a.re * p : ℤ) : ℂ) + ((a.im * p : ℤ) : ℂ) * I) / ((q : ℤ) : ℂ) - (smulQ p q a).ctr) := by
    have : (p : ℂ) / q * a.ctr =
        (((a.re * p : ℤ) : ℂ) + ((a.im * p : ℤ) : ℂ) * I) / ((q : ℤ) : ℂ) := by
      simp only [ctr]; push_cast; ring
    rw [← this]; ring
  have h2 := floor_err₂ (a.re * p) (a.im * p) (q := (q : ℤ)) (by exact_mod_cast hq)
  have h3 : ‖(p : ℂ) / q * (z * den - a.ctr)‖ ≤ ((a.rad * p.natAbs : ℕ) : ℝ) / q := by
    rw [norm_mul, norm_div, norm_natCast, norm_intCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, div_mul_eq_mul_div, mul_comm]
    gcongr
  have h4 := nat_floor (a.rad * p.natAbs) q hq
  rw [h1]
  refine (norm_add_le_of_le (h3.trans h4) h2).trans (le_of_eq ?_)
  simp only [smulQ]; push_cast; ring

lemma mem_ofQ (p r : ℤ) {q : ℕ} (hq : 0 < q) :
    Mem (((p : ℂ) + r * I) / q) (ofQ p r q) := by
  unfold Mem
  have h := floor_err₂ (p * den) (r * den) (q := (q : ℤ)) (by exact_mod_cast hq)
  refine le_trans (le_of_eq ?_) h
  congr 1; simp only [ctr, ofQ]; push_cast; ring

lemma mem_inv {z : ℂ} {b : Ball} (hz : Mem z b) (hb : b.rad < b.re.natAbs) :
    z ≠ 0 ∧ Mem z⁻¹ (inv b) := by
  unfold Mem at *
  have hdp := den_pos
  have hd := den_ne
  have hbr : (b.rad : ℝ) < b.re.natAbs := by exact_mod_cast hb
  have hre : (b.re.natAbs : ℝ) ≤ ‖b.ctr‖ := by
    have := abs_re_le_norm b.ctr
    simpa [ctr, Nat.cast_natAbs] using this
  have hzl : (b.re.natAbs : ℝ) - b.rad ≤ ‖z * den‖ := by
    have := norm_sub_norm_le b.ctr (z * den)
    rw [norm_sub_rev] at this; linarith
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_mul, norm_zero] at hzl; linarith
  refine ⟨hz0, ?_⟩
  have hn0 : (0 : ℝ) < b.re.natAbs := lt_of_le_of_lt (Nat.cast_nonneg _) hbr
  have hc0 : b.ctr ≠ 0 := norm_pos_iff.1 (hn0.trans_le hre)
  have hre0 : b.re ≠ 0 := by rintro h; rw [h] at hn0; simp at hn0
  have hN : 0 < b.re * b.re + b.im * b.im := by
    have := mul_self_pos.2 hre0
    nlinarith [mul_self_nonneg b.im]
  have h1 : (((b.re * (den * den) : ℤ) : ℂ) + ((-b.im * (den * den) : ℤ) : ℂ) * I) /
      ((b.re * b.re + b.im * b.im : ℤ) : ℂ) = den * den / b.ctr := by
    have hNc : ((b.re * b.re + b.im * b.im : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_eq_div_iff hNc hc0]
    simp only [ctr]; push_cast; linear_combination (-(b.im : ℂ) * b.im * den * den) * I_mul_I
  have h2 := floor_err₂ (b.re * (den * den)) (-b.im * (den * den)) hN
  rw [h1] at h2
  have h3 : z⁻¹ * den - (inv b).ctr = -((z * den - b.ctr) * (den * den) / (z * den * b.ctr)) +
      (den * den / b.ctr - (inv b).ctr) := by field_simp; ring
  have h4 : ‖(z * den - b.ctr) * (den * den) / (z * den * b.ctr)‖ ≤
      ((b.rad * (den * den) : ℕ) : ℝ) / ((b.re.natAbs * (b.re.natAbs - b.rad) : ℕ) : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul (z * (den : ℂ)), norm_natCast]
    push_cast [Nat.cast_sub hb.le]
    have h5 : 0 < (b.re.natAbs : ℝ) - b.rad := by linarith
    rw [mul_comm ‖z * (den : ℂ)‖]
    gcongr
  have h6 := nat_floor (b.rad * (den * den)) (b.re.natAbs * (b.re.natAbs - b.rad))
    (Nat.mul_pos (by omega) (by omega))
  rw [h3]
  refine (norm_add_le_of_le ((norm_neg _).le.trans (h4.trans h6)) h2).trans (le_of_eq ?_)
  simp only [inv]; push_cast; ring

/-! ### Reading off real bounds -/

lemma re_bounds {z : ℂ} {b : Ball} (hz : Mem z b) :
    (((b.re - b.rad : ℤ)) : ℝ) ≤ z.re * den ∧ z.re * den ≤ ((b.re + b.rad : ℤ) : ℝ) := by
  have h := (abs_re_le_norm _).trans hz
  have e : (z * den - b.ctr).re = z.re * den - b.re := by
    simp [ctr]
  rw [e, abs_le] at h
  push_cast; constructor <;> linarith [h.1, h.2]

lemma im_bounds {z : ℂ} {b : Ball} (hz : Mem z b) :
    (((b.im - b.rad : ℤ)) : ℝ) ≤ z.im * den ∧ z.im * den ≤ ((b.im + b.rad : ℤ) : ℝ) := by
  have h := (abs_im_le_norm _).trans hz
  have e : (z * den - b.ctr).im = z.im * den - b.im := by
    simp [ctr]
  rw [e, abs_le] at h
  push_cast; constructor <;> linarith [h.1, h.2]

lemma bound_aux {x : ℝ} {m n : ℤ} (h : (m : ℝ) ≤ x * den ∧ x * den ≤ n) {lo hi : ℤ} {q : ℕ}
    (hq : 0 < q) (h1 : lo * den ≤ m * q) (h2 : n * q ≤ hi * den) :
    (lo : ℝ) / q ≤ x ∧ x ≤ (hi : ℝ) / q := by
  have hd := den_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1' : (lo : ℝ) * den ≤ m * q := by exact_mod_cast h1
  have h2' : (n : ℝ) * q ≤ hi * den := by exact_mod_cast h2
  constructor
  · rw [div_le_iff₀ hq']
    have := mul_le_mul_of_nonneg_right h.1 hq'.le
    nlinarith
  · rw [le_div_iff₀ hq']
    have := mul_le_mul_of_nonneg_right h.2 hq'.le
    nlinarith

lemma re_mem {z : ℂ} {b : Ball} (hz : Mem z b) {lo hi : ℤ} {q : ℕ} (hq : 0 < q)
    (h : lo * den ≤ (b.re - b.rad) * q ∧ (b.re + b.rad) * q ≤ hi * den) :
    (lo : ℝ) / q ≤ z.re ∧ z.re ≤ (hi : ℝ) / q := bound_aux (re_bounds hz) hq h.1 h.2

lemma im_mem {z : ℂ} {b : Ball} (hz : Mem z b) {lo hi : ℤ} {q : ℕ} (hq : 0 < q)
    (h : lo * den ≤ (b.im - b.rad) * q ∧ (b.im + b.rad) * q ≤ hi * den) :
    (lo : ℝ) / q ≤ z.im ∧ z.im ≤ (hi : ℝ) / q := bound_aux (im_bounds hz) hq h.1 h.2

/-! ### Logarithms -/

/-- Powers and partial sums of `∑ x^(2i+1)/(2i+1)` at `x = p/q`. -/
def atanh (p q : ℕ) : ℕ → Ball × Ball
  | 0 => (ofQ p 0 q, zero)
  | n + 1 => (smulQ (p * p) (q * q) (atanh p q n).1,
      add (atanh p q n).2 (smulQ 1 (2 * n + 1) (atanh p q n).1))

lemma mem_atanh (p : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    Mem ((((p : ℝ) / q) ^ (2 * n + 1) : ℝ)) (atanh p q n).1 ∧
      Mem ((∑ i ∈ Finset.range n, ((p : ℝ) / q) ^ (2 * i + 1) / (2 * i + 1) : ℝ))
        (atanh p q n).2 := by
  induction n with
  | zero =>
    constructor
    · have := mem_ofQ p 0 hq
      simpa [atanh] using this
    · simpa [atanh] using mem_zero
  | succ n ih =>
    constructor
    · have := mem_smulQ ih.1 (p * p) (q := q * q) (by positivity)
      refine mem_congr this ?_
      push_cast; ring
    · have := mem_add ih.2 (mem_smulQ ih.1 1 (q := 2 * n + 1) (by positivity))
      refine mem_congr this ?_
      rw [Finset.sum_range_succ]; push_cast; ring

/-- A ball for `log ((q+p)/(q-p))`. -/
def logRatio (p q : ℕ) : Ball := widen 2 (smulQ 2 1 (atanh p q 32).2)

lemma mem_logRatio {p q : ℕ} (h : 3 * p ≤ q) (hq : 0 < q) :
    Mem ((Real.log (((q : ℝ) + p) / (q - p)) : ℝ)) (logRatio p q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : 3 * (p : ℝ) ≤ q := by exact_mod_cast h
  set x : ℝ := (p : ℝ) / q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : x ≤ 1 / 3 := by rw [hx, div_le_iff₀ hq']; linarith
  have e : (1 + x) / (1 - x) = ((q : ℝ) + p) / (q - p) := by
    have : (q : ℝ) - p ≠ 0 := by
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      intro h2; linarith
    rw [hx]; field_simp
  have h1 := Real.sum_range_le_log_div hx0 (by linarith) 32
  have h2 := Real.log_div_le_sum_range_add hx0 (by linarith) 32
  rw [e] at h1 h2
  have h3 := mem_smulQ (mem_atanh p hq 32).2 2 (q := 1) one_pos
  refine mem_widen h3 ?_
  rw [← hx]
  set s : ℝ := ∑ i ∈ Finset.range 32, x ^ (2 * i + 1) / (2 * i + 1)
  set l := Real.log (((q : ℝ) + p) / (q - p))
  have h4 : ((l : ℝ) : ℂ) - ((2 : ℤ) : ℂ) / ((1 : ℕ) : ℂ) * ((s : ℝ) : ℂ) =
      ((l - 2 * s : ℝ) : ℂ) := by
    push_cast; ring
  rw [h4, norm_real, Real.norm_of_nonneg (by linarith)]
  have h5 : x ^ (2 * 32 + 1) / (1 - x ^ 2) ≤ (1 / 3) ^ 65 / (1 - (1 / 3) ^ 2) := by
    have : (0 : ℝ) < 1 - (1 / 3) ^ 2 := by norm_num
    gcongr
  have h6 : l - 2 * s ≤ 2 * ((1 / 3) ^ 65 / (1 - (1 / 3) ^ 2)) := by linarith
  calc (l - 2 * s) * den ≤ 2 * ((1 / 3) ^ 65 / (1 - (1 / 3) ^ 2)) * den := by
        have := den_pos; gcongr
    _ ≤ _ := by unfold den; norm_num

/-- A ball for `log n`, by summing `log (k/(k-1))`. -/
def logNat : ℕ → Ball
  | 0 => zero
  | n + 1 => if n = 0 then zero else add (logNat n) (logRatio 1 (2 * n + 1))

lemma mem_logNat : ∀ n : ℕ, Mem ((Real.log n : ℝ)) (logNat n)
  | 0 => by simpa [logNat] using mem_zero
  | n + 1 => by
    by_cases hn : n = 0
    · subst hn; simpa [logNat] using mem_zero
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := mem_add (mem_logNat n) (mem_logRatio (p := 1) (q := 2 * n + 1)
        (by omega) (by omega))
      rw [logNat, ite_eq_right hn]
      refine mem_congr h1 ?_
      have h2 : (((2 * n + 1 : ℕ) : ℝ) + (1 : ℕ)) / (((2 * n + 1 : ℕ) : ℝ) - (1 : ℕ)) =
          ((n + 1 : ℕ) : ℝ) / n := by push_cast; field_simp; ring
      rw [h2, ← ofReal_add, ← Real.log_mul hn'.ne' (by positivity)]
      congr 2
      field_simp

/-! ### The exponential -/

/-- Terms and partial sums of the exponential series. -/
def expSeries (z : Ball) : ℕ → Ball × Ball
  | 0 => (ofQ 1 0 1, zero)
  | n + 1 => (smulQ 1 (n + 1) (mul (expSeries z n).1 z), add (expSeries z n).2 (expSeries z n).1)

lemma mem_expSeries {w : ℂ} {z : Ball} (h : Mem w z) (n : ℕ) :
    Mem (w ^ n / n.factorial) (expSeries z n).1 ∧
      Mem (∑ m ∈ Finset.range n, w ^ m / m.factorial) (expSeries z n).2 := by
  induction n with
  | zero =>
    constructor
    · simpa [expSeries] using mem_ofQ 1 0 (q := 1) one_pos
    · simpa [expSeries] using mem_zero
  | succ n ih =>
    constructor
    · have := mem_smulQ (mem_mul ih.1 h) 1 (q := n + 1) n.succ_pos
      refine mem_congr this ?_
      have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h2 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    · have := mem_add ih.2 ih.1
      rw [Finset.sum_range_succ]; exact this

/-- Repeated squaring. -/
def sqr (b : Ball) : ℕ → Ball
  | 0 => b
  | n + 1 => mul (sqr b n) (sqr b n)

lemma mem_sqr {z : ℂ} {b : Ball} (h : Mem (exp z) b) (n : ℕ) : Mem (exp (2 ^ n * z)) (sqr b n) := by
  induction n with
  | zero => simpa [sqr] using h
  | succ n ih =>
    have := mem_mul ih ih
    rw [← exp_add] at this
    refine mem_congr this ?_
    congr 1; ring

/-- A ball for `exp (-8 I x)`, from a ball for `x`. -/
def cis8 (x : Ball) : Ball := sqr (widen 1 (expSeries (rot (smulQ 1 64 x)) 20).2) 9

lemma mem_cis8 {x : ℝ} {b : Ball} (h : Mem x b) (h0 : 0 ≤ x) (h8 : x ≤ 8) :
    Mem (exp (-8 * I * x)) (cis8 b) := by
  have h1 := mem_rot (mem_smulQ h 1 (q := 64) (by norm_num))
  set w : ℂ := -I * (((1 : ℤ) : ℂ) / ((64 : ℕ) : ℂ) * (x : ℂ)) with hw
  have hwn : ‖w‖ ≤ 1 / 8 := by
    rw [hw]; simp only [norm_mul, norm_neg, norm_I, norm_real, Real.norm_of_nonneg h0]
    norm_num; linarith
  have h2 := exp_bound (x := w) (by linarith) (n := 20) (by norm_num)
  have h3 : Mem (exp w) (widen 1 (expSeries (rot (smulQ 1 64 b)) 20).2) := by
    refine mem_widen (mem_expSeries h1 20).2 ?_
    have h4 : ‖w‖ ^ 20 ≤ (1 / 8) ^ 20 := by gcongr
    calc _ ≤ (1 / 8 : ℝ) ^ 20 * (((20 : ℕ).succ : ℝ) * ((20 : ℕ).factorial * (20 : ℕ) : ℝ)⁻¹) *
          den := by
          have := den_pos
          gcongr
          exact h2.trans (by gcongr)
      _ ≤ _ := by
          unfold den
          rw [show (20 : ℕ).factorial = 2432902008176640000 by decide +kernel]; norm_num
  have h5 := mem_sqr h3 9
  refine mem_congr h5 ?_
  congr 1; rw [hw]; push_cast; ring

end Ball

end ChaudharyKhmiriMazhouda
