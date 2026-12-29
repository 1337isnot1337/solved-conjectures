import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Positive definite integer functions on cyclic groups of prime order

Two rigidity statements, used to exclude interlacing polynomials for `2 cos (2π / n)`.
-/

namespace BukhGraphMultiplicity

open Finset Polynomial

variable {q : ℕ} [NeZero q]

/-- The standard additive character of `ZMod q`. -/
noncomputable def ec (t : ZMod q) : ℂ := ZMod.stdAddChar t

theorem ec_add (s t : ZMod q) : ec (s + t) = ec s * ec t := AddChar.map_add_eq_mul _ _ _

theorem ec_zero : ec (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _

theorem ec_inj {s t : ZMod q} : ec s = ec t ↔ s = t := ZMod.injective_stdAddChar.eq_iff

theorem conj_ec (t : ZMod q) : (starRingEnd ℂ) (ec t) = ec (-t) := by
  rw [ec, ec, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem norm_ec (t : ZMod q) : ‖ec t‖ = 1 := by
  rw [ec, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The cosine `cos (2 π t / q)`. -/
noncomputable def cc (t : ZMod q) : ℝ := (ec t).re

theorem cc_eq (t : ZMod q) : cc t = Real.cos (2 * Real.pi * t.val / q) := by
  have h : ec t = Complex.exp (((2 * Real.pi * t.val / q : ℝ) : ℂ) * Complex.I) := by
    have h1 := ZMod.stdAddChar_coe (N := q) (t.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id] at h1
    rw [ec, h1]
    congr 1
    push_cast; ring
  rw [cc, h, Complex.exp_ofReal_mul_I_re]

theorem cc_neg (t : ZMod q) : cc (-t) = cc t := by
  rw [cc, ← conj_ec, Complex.conj_re, cc]

theorem cc_zero : cc (0 : ZMod q) = 1 := by rw [cc, ec_zero, Complex.one_re]

theorem ec_sq (t : ZMod q) : (ec t).re ^ 2 + (ec t).im ^ 2 = 1 := by
  have h := Complex.sq_norm (ec t)
  rw [norm_ec, Complex.normSq_apply] at h
  linarith

theorem cc_two_mul (t : ZMod q) : cc (2 * t) = 2 * cc t ^ 2 - 1 := by
  rw [two_mul, cc, ec_add, Complex.mul_re, cc]
  linarith [ec_sq t]

theorem cc_le_one (t : ZMod q) : cc t ≤ 1 := by
  unfold cc; nlinarith [ec_sq t, sq_nonneg (ec t).im]

theorem neg_one_le_cc (t : ZMod q) : -1 ≤ cc t := by
  unfold cc; nlinarith [ec_sq t, sq_nonneg (ec t).im]

theorem cc_lt_one {t : ZMod q} (ht : t ≠ 0) : cc t < 1 := by
  refine lt_of_le_of_ne (cc_le_one t) fun h => ht ?_
  have h1 := ec_sq t
  have h2 : (ec t).im = 0 := by
    have : (ec t).re = 1 := h
    rw [this] at h1; nlinarith
  rw [← ec_inj, ec_zero]
  exact Complex.ext h (by rw [h2, Complex.one_im])

theorem neg_one_lt_cc (hq : Odd q) (t : ZMod q) : -1 < cc t := by
  refine lt_of_le_of_ne (neg_one_le_cc t) fun h => ?_
  have h1 := cc_two_mul t
  rw [← h] at h1
  have h2 : 2 * t = 0 := by
    by_contra h2
    have := cc_lt_one h2
    linarith
  have h3 : IsUnit (2 : ZMod q) := by
    have := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 hq)
    exact_mod_cast this
  have h4 : t = 0 := h3.mul_left_cancel (by rw [h2, mul_zero])
  rw [h4, cc_zero] at h
  norm_num at h

/-- Values of the cosine away from `0`. -/
theorem cc_le_cos (t : ZMod q) (m : ℕ) (h1 : m ≤ t.val) (h2 : t.val + m ≤ q) :
    cc t ≤ Real.cos (2 * Real.pi * m / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpi := Real.pi_pos
  have h1' : (m : ℝ) ≤ t.val := by exact_mod_cast h1
  have h2' : (t.val + m : ℝ) ≤ q := by exact_mod_cast h2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [cc_eq]
  rcases le_total (2 * t.val) q with h | h
  · have h' : (2 * t.val : ℝ) ≤ q := by exact_mod_cast h
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ hq]; nlinarith
    · gcongr
  · have h' : (q : ℝ) ≤ 2 * t.val := by exact_mod_cast h
    rw [← Real.cos_two_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hq]; nlinarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hq]; nlinarith

/-- Orthogonality. -/
theorem sum_ec (a : ZMod q) : ∑ t, ec (a * t) = if a = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  simp only [ec, mul_comm a]
  rw [h]; split_ifs <;> simp

theorem sum_cc (a : ZMod q) : ∑ t, cc (a * t) = if a = 0 then (q : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_ec a)
  rw [Complex.re_sum] at h
  simp only [cc]
  rw [h]; split_ifs <;> simp

/-- The Fourier transform. -/
noncomputable def ft (F : ZMod q → ℤ) (a : ZMod q) : ℂ := ∑ y, (F y : ℂ) * ec (a * y)

theorem ft_zero (F : ZMod q → ℤ) : ft F 0 = ((∑ y, F y : ℤ) : ℂ) := by
  simp [ft, ec_zero]

theorem ft_shift (F : ZMod q → ℤ) (d a : ZMod q) :
    ft (fun y => F (y + d)) a = ec (-(a * d)) * ft F a := by
  unfold ft
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight d) fun y => ec (-(a * d)) * ((F y : ℂ) * ec (a * y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ← ec_add]
  congr 2; ring

theorem inversion (F : ZMod q → ℤ) (y : ZMod q) : ∑ a, ft F a * ec (-(a * y)) = q * F y := by
  unfold ft
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ x, ∑ a, (F x : ℂ) * ec (a * x) * ec (-(a * y)) = if x = y then (q : ℂ) * F y else 0 :=
    fun x => by
      have h1 : ∀ a : ZMod q, (F x : ℂ) * ec (a * x) * ec (-(a * y)) = F x * ec ((x - y) * a) :=
        fun a => by rw [mul_assoc, ← ec_add]; congr 2; ring
      simp only [h1]
      rw [← Finset.mul_sum, sum_ec]
      by_cases hxy : x = y
      · subst hxy; simp [mul_comm]
      · simp [hxy, sub_ne_zero.2 hxy]
  simp only [h]
  simp

theorem normSq_ft (F : ZMod q → ℤ) (a : ZMod q) :
    ‖ft F a‖ ^ 2 = ∑ s, ∑ t, (F s * F t : ℝ) * cc (a * (s - t)) := by
  have h : ((‖ft F a‖ ^ 2 : ℝ) : ℂ) = ∑ s, ∑ t, (F s * F t : ℂ) * ec (a * (s - t)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ft, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, conj_ec, map_intCast, mul_mul_mul_comm, ← ec_add]
    congr 2; ring
  have h1 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : (F s * F t : ℂ) = ((F s * F t : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, cc]

theorem parseval (F : ZMod q → ℤ) : ∑ a, ‖ft F a‖ ^ 2 = q * ∑ s, (F s : ℝ) ^ 2 := by
  simp only [normSq_ft]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ t, ∑ a, (F s * F t : ℝ) * cc (a * (s - t)) = if s = t then q * (F s : ℝ) ^ 2 else 0 :=
    fun t => by
      rw [← Finset.mul_sum]
      simp only [mul_comm _ (s - t)]
      rw [sum_cc]
      by_cases hst : s = t
      · subst hst; simp; ring
      · simp [hst, sub_ne_zero.2 hst]
  simp only [h]
  simp

/-! ### The first rigidity statement -/

/-- Positive definite symmetric functions with value `2` at `0` and sum `0`. -/
structure Pos (F : ZMod q → ℤ) : Prop where
  zero : F 0 = 2
  symm : ∀ y, F (-y) = F y
  sum : ∑ y, F y = 0
  nonneg : ∀ a, ∃ t : ℝ, 0 ≤ t ∧ ft F a = t

theorem Pos.abs_le (hq : Odd q) {F : ZMod q → ℤ} (h : Pos F) {y : ZMod q}
    (hy : ∀ a : ZMod q, a ≠ 0 → a * y ≠ 0) : |F y| ≤ 1 := by
  choose t ht0 ht using h.nonneg
  have hinv : ∀ x, ∑ a, t a * cc (a * x) = q * F x := fun x => by
    have h1 := congrArg Complex.re (inversion F x)
    simp only [ht] at h1
    rw [Complex.re_sum] at h1
    simp only [Complex.re_ofReal_mul] at h1
    have h2 : ((q : ℂ) * F x).re = q * F x := by
      rw [show ((q : ℂ) * F x) = ((q * F x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [h2] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => by rw [← cc_neg]; rfl
  have h0 := hinv 0
  simp only [mul_zero, cc_zero, mul_one, h.zero] at h0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have ht00 : t 0 = 0 := by
    have := ht 0
    rw [ft_zero, h.sum] at this
    exact_mod_cast this.symm
  have hpos : ∃ a, 0 < t a := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos fun a (_ : a ∈ univ) => hcon a
    rw [h0] at this
    push_cast at this
    linarith
  obtain ⟨a₀, ha₀⟩ := hpos
  have ha0 : a₀ ≠ 0 := fun h' => by rw [h', ht00] at ha₀; exact lt_irrefl _ ha₀
  have hy1 := hinv y
  have h1 : ∑ a, t a * cc (a * y) < ∑ a, t a := Finset.sum_lt_sum
    (fun a _ => mul_le_of_le_one_right (ht0 a) (cc_le_one _))
    ⟨a₀, mem_univ _, mul_lt_of_lt_one_right ha₀ (cc_lt_one (hy a₀ ha0))⟩
  have h2 : ∑ a, -t a < ∑ a, t a * cc (a * y) := Finset.sum_lt_sum
    (fun a _ => by nlinarith [ht0 a, neg_one_le_cc (a * y)])
    ⟨a₀, mem_univ _, by nlinarith [neg_one_lt_cc hq (a₀ * y)]⟩
  rw [Finset.sum_neg_distrib] at h2
  rw [h0, hy1] at h1 h2
  have h3 : (F y : ℝ) < 2 := by
    refine lt_of_mul_lt_mul_left ?_ hq0.le
    exact_mod_cast h1
  have h4 : (-2 : ℝ) < F y := by
    refine lt_of_mul_lt_mul_left ?_ hq0.le
    push_cast at h2
    linarith
  have h3' : F y < 2 := by exact_mod_cast h3
  have h4' : -2 < F y := by exact_mod_cast h4
  rw [_root_.abs_le]; omega

/-- The function `(1 - x^d) (1 - x^{-d}) F`. -/
def twist (d : ZMod q) (F : ZMod q → ℤ) (y : ZMod q) : ℤ := 2 * F y - F (y + d) - F (y + -d)

theorem Pos.twist {F : ZMod q → ℤ} (h : Pos F) {d : ZMod q} (hd : F d = 1) :
    Pos (twist d F) := by
  have hsh : ∀ e, ∑ y, F (y + e) = ∑ y, F y := fun e => Equiv.sum_comp (Equiv.addRight e) F
  refine ⟨?_, fun y => ?_, ?_, fun a => ?_⟩
  · simp only [BukhGraphMultiplicity.twist, zero_add, h.symm, hd, h.zero]; norm_num
  · simp only [BukhGraphMultiplicity.twist, h.symm]
    rw [← h.symm (-y + d), ← h.symm (-y + -d), show -(-y + d) = y + -d by ring,
      show -(-y + -d) = y + d by ring]
    ring
  · simp only [BukhGraphMultiplicity.twist, Finset.sum_sub_distrib, ← Finset.mul_sum, hsh, h.sum]
    norm_num
  · obtain ⟨t, ht0, ht⟩ := h.nonneg a
    refine ⟨(2 - 2 * cc (a * d)) * t, mul_nonneg (by linarith [cc_le_one (a * d)]) ht0, ?_⟩
    have h1 : ft (BukhGraphMultiplicity.twist d F) a =
        2 * ft F a - ft (fun y => F (y + d)) a - ft (fun y => F (y + -d)) a := by
      simp only [ft, BukhGraphMultiplicity.twist, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast; ring
    have h2 : ec (a * d) + ec (-(a * d)) = ((2 * cc (a * d) : ℝ) : ℂ) := by
      rw [← conj_ec, Complex.add_conj, cc]
    rw [h1, ft_shift, ft_shift, mul_neg, neg_neg, ht]
    push_cast at h2 ⊢
    linear_combination (-(t : ℂ)) * h2

section prime

variable [hp : Fact q.Prime]

omit [NeZero q] in
theorem natDegree_diff_lt {n : ℕ} (P : (ZMod q)[X]) (hP : P.natDegree < n + 1) (hn : 0 < n)
    (d : ZMod q) : (P - taylor d P).natDegree < n := by
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0]; simpa using hn
  · by_cases h1 : P - taylor d P = 0
    · rw [h1, natDegree_zero]; exact hn
    have h2 : P ≠ 0 := fun h => h0 (by rw [h, natDegree_zero])
    refine lt_of_lt_of_le (natDegree_lt_natDegree h1 (degree_sub_lt_left ?_ h2 ?_)) (by omega)
    · rw [degree_eq_natDegree h2, degree_eq_natDegree fun h => h2 (taylor_injective d
        (by rw [h, map_zero])), natDegree_taylor]
    · rw [leadingCoeff, leadingCoeff, natDegree_taylor, coeff_taylor_natDegree, leadingCoeff]

omit [NeZero q] in
theorem two_ne (hq : 5 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h'
  have h3 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h'
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 q).1 h3)
  omega

/-- A positive definite function without the value `1` has exactly two nonzero values away from
`0`. -/
theorem Pos.pair_of_ne_one {F : ZMod q → ℤ} (hq : 5 ≤ q) (h : Pos F) (hne : ∀ d, F d ≠ 1) :
    ∃ c : ZMod q, c ≠ 0 ∧ c ≠ -c ∧
      ∀ y, F y = (if y = 0 then 2 else 0) - if y ∈ ({c, -c} : Finset (ZMod q)) then 1 else 0 := by
  have hodd : Odd q := hp.out.odd_of_ne_two (by omega)
  have hval : ∀ y, y ≠ 0 → F y = 0 ∨ F y = -1 := fun y hy => by
    have h3 := _root_.abs_le.1 (h.abs_le hodd (y := y) fun a ha => mul_ne_zero ha hy)
    have h4 := hne y
    omega
  set N : Finset (ZMod q) := univ.filter fun y => F y = -1 with hN
  have h0N : (0 : ZMod q) ∉ N := by simp [hN, h.zero]
  have hrep : ∀ y, F y = (if y = 0 then 2 else 0) - if y ∈ N then 1 else 0 := fun y => by
    by_cases hy : y = 0
    · subst hy; simp [h.zero, h0N]
    · rcases hval y hy with h5 | h5 <;> simp [hN, h5, hy]
  have hcard : #N = 2 := by
    have h5 := h.sum
    simp only [hrep, Finset.sum_sub_distrib] at h5
    simp at h5
    omega
  obtain ⟨c, hc⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hc0 : c ≠ 0 := fun h' => h0N (h' ▸ hc)
  have hcneg : -c ∈ N := by
    simp only [hN, mem_filter, mem_univ, true_and] at hc ⊢
    rw [h.symm, hc]
  have hcc : c ≠ -c := fun h' => by
    have : 2 * c = 0 := by linear_combination h'
    exact (mul_ne_zero (two_ne hq) hc0) this
  have hNe : N = {c, -c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcard, Finset.card_pair hcc]
  exact ⟨c, hc0, hcc, fun y => by rw [← hNe]; exact hrep y⟩

/-- Repeated twisting gives functions with many vanishing moments modulo `q`. -/
theorem exists_twisted {F : ZMod q → ℤ} (hq : 5 ≤ q) (h : Pos F) (hF : ∃ d, F d = 1) (n : ℕ) :
    ∃ F' : ZMod q → ℤ, Pos F' ∧ (∃ d, F' d = 1) ∧
      ∀ P : (ZMod q)[X], P.natDegree < n + 1 → ∑ y, (F' y : ZMod q) * P.eval y = 0 := by
  induction n with
  | zero =>
    refine ⟨F, h, hF, fun P hP => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]
    simp only [eval_C]
    rw [← Finset.sum_mul, ← Int.cast_sum, h.sum, Int.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨F', hF', ⟨d, hd⟩, hmom⟩ := ih
    have hd0 : d ≠ 0 := fun h' => by rw [h', hF'.zero] at hd; norm_num at hd
    have hsum : ∀ P : (ZMod q)[X], ∑ y, (twist d F' y : ZMod q) * P.eval y =
        ∑ y, (F' y : ZMod q) * ((P - taylor d P) + (P - taylor (-d) P)).eval y := fun P => by
      have hs : ∀ e, ∑ y, (F' (y + e) : ZMod q) * P.eval y =
          ∑ y, (F' y : ZMod q) * P.eval (y + -e) := fun e => by
        rw [← Equiv.sum_comp (Equiv.addRight e) fun y => (F' y : ZMod q) * P.eval (y + -e)]
        simp
      simp only [twist, eval_add, eval_sub, taylor_eval]
      push_cast
      simp only [sub_mul, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs,
        neg_neg, mul_assoc, ← Finset.mul_sum]
      ring
    have hall : ∀ P : (ZMod q)[X], P.natDegree < n + 1 + 1 →
        ∑ y, (twist d F' y : ZMod q) * P.eval y = 0 := fun P hP => by
      rw [hsum]
      refine hmom _ (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_))
      · exact natDegree_diff_lt P hP n.succ_pos d
      · exact natDegree_diff_lt P hP n.succ_pos (-d)
    have hT := hF'.twist hd
    refine ⟨twist d F', hT, ?_, hall⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc0, hcc, hrep⟩ := hT.pair_of_ne_one hq hcon
    have hsq : ∑ y, (twist d F' y : ZMod q) * y ^ 2 = 0 := by
      have h6 := hsum (X ^ 2)
      simp only [eval_pow, eval_X, eval_add, eval_sub, taylor_eval] at h6
      rw [h6]
      have h7 : ∀ y : ZMod q, (F' y : ZMod q) * (y ^ 2 - (y + d) ^ 2 + (y ^ 2 - (y + -d) ^ 2)) =
          F' y * (-2 * d ^ 2) := fun y => by ring
      simp only [h7]
      rw [← Finset.sum_mul, ← Int.cast_sum, hF'.sum, Int.cast_zero, zero_mul]
    simp only [hrep] at hsq
    push_cast at hsq
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_mem,
      Finset.sum_ite_eq', univ_inter, Finset.sum_pair hcc] at hsq
    simp at hsq
    have h8 : 2 * c ^ 2 = 0 := by linear_combination -hsq
    exact mul_ne_zero (two_ne hq) (pow_ne_zero 2 hc0) h8

/-- Such functions never take the value `1`. -/
theorem Pos.ne_one {F : ZMod q → ℤ} (hq : 5 ≤ q) (h : Pos F) (d : ZMod q) : F d ≠ 1 := by
  intro hd
  obtain ⟨F', hF', -, hmom⟩ := exists_twisted hq h ⟨d, hd⟩ (q - 1)
  have h1 := hmom (1 - X ^ (q - 1)) (lt_of_le_of_lt (natDegree_sub_le _ _) (by simp))
  have h2 : ∀ y : ZMod q, (F' y : ZMod q) * (1 - X ^ (q - 1) : (ZMod q)[X]).eval y =
      if y = 0 then 2 else 0 := fun y => by
    rw [eval_sub, eval_one, eval_pow, eval_X]
    by_cases hy : y = 0
    · subst hy
      rw [zero_pow (by omega), hF'.zero]; simp
    · rw [ZMod.pow_card_sub_one_eq_one hy]; simp [hy]
  simp only [h2] at h1
  simp at h1
  have h3 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h1
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 q).1 h3)
  omega

end prime

end BukhGraphMultiplicity
