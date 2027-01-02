import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The scalar recursion of Li and Liu

`cc a` is the optimal ratio of a child weight to its parent weight and `psi a` is the resulting
change of the cubic coefficient. `eff p s e` is the root coefficient of a path whose vertices
have the numbers of leaves listed in `p` and whose last vertex has coefficient `e`.
-/

namespace MubayiInitialInterval

noncomputable def cc (a : ℝ) : ℝ := 1 / (√(1 + 3 * a) - 1)

noncomputable def psi (a : ℝ) : ℝ := (2 * cc a + cc a ^ 2) / 3

section
variable {a b : ℝ}

theorem cc_pos (ha : 0 < a) : 0 < cc a := by
  have : 1 < √(1 + 3 * a) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  unfold cc; have : 0 < √(1 + 3 * a) - 1 := by linarith
  positivity

/-- The quadratic equation for `cc a`. -/
theorem cc_eq (ha : 0 < a) : 3 * a * cc a ^ 2 = 2 * cc a + 1 := by
  have h1 : 1 < √(1 + 3 * a) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h2 : √(1 + 3 * a) ^ 2 = 1 + 3 * a := Real.sq_sqrt (by linarith)
  have h3 : √(1 + 3 * a) - 1 ≠ 0 := by linarith
  unfold cc
  field_simp
  linarith

theorem psi_pos (ha : 0 < a) : 0 < psi a := by
  have := cc_pos ha; unfold psi; positivity

theorem psi_eq (ha : 0 < a) : (2 * a * cc a - 1) * cc a ^ 2 = psi a := by
  have := cc_eq ha; unfold psi; linear_combination (2 / 3 * cc a) * this

theorem two_mul_cc (ha : 0 < a) : 0 < 2 * a * cc a - 1 := by
  have h1 := psi_eq ha
  have h2 := psi_pos ha
  have h3 := cc_pos ha
  rw [← h1] at h2
  exact pos_of_mul_pos_left h2 (by positivity)

theorem cc_le {k : ℝ} (ha : 0 < a) (hk : 0 < k) (h : 2 * k + 1 ≤ 3 * a * k ^ 2) : cc a ≤ k := by
  have h1 := cc_eq ha
  have h2 := cc_pos ha
  by_contra hc
  push Not at hc
  have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg (cc a))
  have h4 : (cc a - k) * (2 * cc a * k + cc a + k) ≤ 0 := by
    linear_combination h3 + k ^ 2 * h1
  have h5 : 0 < (cc a - k) * (2 * cc a * k + cc a + k) :=
    mul_pos (by linarith) (by positivity)
  linarith

theorem le_cc {k : ℝ} (ha : 0 < a) (hk : 0 < k) (h : 3 * a * k ^ 2 ≤ 2 * k + 1) : k ≤ cc a := by
  have h1 := cc_eq ha
  have h2 := cc_pos ha
  by_contra hc
  push Not at hc
  have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg (cc a))
  have h4 : (k - cc a) * (2 * cc a * k + cc a + k) ≤ 0 := by
    linear_combination h3 - k ^ 2 * h1
  have h5 : 0 < (k - cc a) * (2 * cc a * k + cc a + k) :=
    mul_pos (by linarith) (by positivity)
  linarith

theorem cc_anti (ha : 0 < a) (h : a ≤ b) : cc b ≤ cc a := by
  refine cc_le (ha.trans_le h) (cc_pos ha) ?_
  rw [← cc_eq ha]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem psi_le_of_cc {k : ℝ} (ha : 0 < a) (h : cc a ≤ k) : psi a ≤ (2 * k + k ^ 2) / 3 := by
  have := cc_pos ha
  unfold psi; gcongr

theorem le_psi_of_cc {k : ℝ} (hk : 0 < k) (h : k ≤ cc a) : (2 * k + k ^ 2) / 3 ≤ psi a := by
  unfold psi; gcongr

theorem psi_anti (ha : 0 < a) (h : a ≤ b) : psi b ≤ psi a :=
  psi_le_of_cc (ha.trans_le h) (cc_anti ha h)

/-- The contraction estimate. -/
theorem psi_sub_le {k : ℝ} (ha : 0 < a) (h : a ≤ b) (hk : cc a ≤ k) (hk1 : k ≤ 1) :
    psi a - psi b ≤ k ^ 2 * (b - a) := by
  have hb := ha.trans_le h
  have h1 := cc_eq ha
  have h2 := cc_eq hb
  have h3 := cc_pos ha
  have h4 := cc_pos hb
  have h5 := cc_anti ha h
  set c := cc a
  set d := cc b
  -- `3 c² d² (b - a) = (c - d)(2 c d + c + d)`
  have e : 3 * (c ^ 2 * d ^ 2 * (b - a)) = (c - d) * (2 * c * d + c + d) := by
    linear_combination c ^ 2 * h2 - d ^ 2 * h1
  have hcd : c * d ≤ k ^ 2 := by nlinarith
  have hc1 : c ≤ 1 := hk.trans hk1
  have h6 : (2 + c + d) * (c * d) ≤ 2 * c * d + c + d := by nlinarith [mul_pos h3 h4]
  have h7 : c ^ 2 * d ^ 2 * (b - a) ≥ (c - d) * ((2 + c + d) * (c * d)) / 3 := by
    have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h5)
    linarith
  have h8 : psi a - psi b = (c - d) * (2 + c + d) / 3 := by
    change (2 * c + c ^ 2) / 3 - (2 * d + d ^ 2) / 3 = _; ring
  have h9 : c * d * (psi a - psi b) ≤ c * d * (c * d * (b - a)) := by
    rw [h8]; linarith
  have h10 := le_of_mul_le_mul_left h9 (mul_pos h3 h4)
  exact h10.trans (mul_le_mul_of_nonneg_right hcd (by linarith))

end

/-! ## Words -/

/-- The root coefficient for a list of leaf counts and a terminal coefficient. -/
noncomputable def eff : List ℕ → ℝ → ℝ → ℝ
  | [], _, e => e
  | d :: p, s, e => s - d * psi s - psi (eff p s e)

/-- The range of the ratio parameter. -/
def SR (s : ℝ) : Prop := 999 / 100 ≤ s ∧ s ≤ 1001 / 100

/-- The common range of all effective coefficients. -/
def ER (e : ℝ) : Prop := 1825 / 1728 ≤ e ∧ e ≤ 11

/-- All leaf counts are between 10 and 48. -/
def Digits (p : List ℕ) : Prop := ∀ d ∈ p, 10 ≤ d ∧ d ≤ 48

theorem ER.pos {e : ℝ} (h : ER e) : 0 < e := by have := h.1; linarith

theorem ER.one_le {e : ℝ} (h : ER e) : 1 ≤ e := by have := h.1; linarith

theorem SR.er {s : ℝ} (h : SR s) : ER s := ⟨by have := h.1; linarith, by have := h.2; linarith⟩

theorem ER.cc_le {e : ℝ} (h : ER e) : cc e ≤ 24 / 25 :=
  MubayiInitialInterval.cc_le h.pos (by norm_num) (by have := h.1; linarith)

theorem psi_le_one {e : ℝ} (h : 1 ≤ e) : psi e ≤ 1 := by
  have := psi_le_of_cc (by linarith) (cc_le (k := 1) (by linarith) one_pos (by linarith))
  linarith

theorem SR.cc_le {s : ℝ} (h : SR s) : cc s ≤ 2 / 9 :=
  MubayiInitialInterval.cc_le h.er.pos (by norm_num) (by have := h.1; linarith)

theorem SR.psi_le {s : ℝ} (h : SR s) : psi s ≤ 40 / 243 := by
  have := psi_le_of_cc h.er.pos h.cc_le; linarith

theorem SR.le_psi {s : ℝ} (h : SR s) : 4 / 25 ≤ psi s := by
  have := le_psi_of_cc (by norm_num) (le_cc (k := 7 / 32) h.er.pos (by norm_num)
    (by have := h.2; linarith))
  linarith

theorem step_ER {s e : ℝ} (hs : SR s) (he : ER e) {d : ℕ} (hd : 10 ≤ d ∧ d ≤ 48) :
    ER (s - d * psi s - psi e) := by
  have h1 := hs.psi_le
  have h2 := hs.le_psi
  have h3 := psi_le_one he.one_le
  have h4 := psi_pos he.pos
  have h5 : (10:ℝ) ≤ d := by exact_mod_cast hd.1
  have h6 : (d:ℝ) ≤ 48 := by exact_mod_cast hd.2
  have h7 : (d:ℝ) * psi s ≤ 48 * (40 / 243) := mul_le_mul h6 h1 (by linarith) (by norm_num)
  have h8 : 0 ≤ (d:ℝ) * psi s := by positivity
  constructor
  · have := hs.1; linarith
  · have := hs.2; linarith

theorem eff_ER {s e : ℝ} (hs : SR s) (he : ER e) : ∀ {p : List ℕ}, Digits p → ER (eff p s e)
  | [], _ => he
  | d :: p, hp => step_ER hs (eff_ER hs he fun x hx => hp x (by simp [hx])) (hp d (by simp))

theorem eff_mono {s e e' : ℝ} (hs : SR s) (he : ER e) (he' : ER e') (h : e ≤ e') :
    ∀ {p : List ℕ}, Digits p → eff p s e ≤ eff p s e'
  | [], _ => h
  | d :: p, hp => by
    have hp' : Digits p := fun x hx => hp x (by simp [hx])
    have := psi_anti (eff_ER hs he hp').pos (eff_mono hs he he' h hp')
    unfold eff; linarith

/-- The dependence on the terminal coefficient decays geometrically in the length. -/
theorem eff_sub_le {s e e' : ℝ} (hs : SR s) (he : ER e) (he' : ER e') (h : e ≤ e') :
    ∀ {p : List ℕ}, Digits p → eff p s e' - eff p s e ≤ ((24 / 25 : ℝ) ^ 2) ^ p.length * 10
  | [], _ => by have h1 := he.1; have h2 := he'.2; simp only [eff, List.length_nil]; linarith
  | d :: p, hp => by
    have hp' : Digits p := fun x hx => hp x (by simp [hx])
    have h1 := eff_ER hs he hp'
    have h2 := psi_sub_le h1.pos (eff_mono hs he he' h hp') h1.cc_le (by norm_num)
    have h3 := eff_sub_le hs he he' h hp'
    rw [List.length_cons, pow_succ]
    unfold eff
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (24 / 25 : ℝ))
    linarith

theorem eff_append (p q : List ℕ) (s e : ℝ) : eff (p ++ q) s e = eff p s (eff q s e) := by
  induction p with
  | nil => rfl
  | cons d p ih => simp only [List.cons_append, eff, ih]

theorem er_eight : ER 8 := ⟨by norm_num, by norm_num⟩
theorem er_seven_fourths : ER (7 / 4) := ⟨by norm_num, by norm_num⟩

theorem psi_eight : psi 8 ≤ 3 / 16 := by
  have := psi_le_of_cc (by norm_num) (cc_le (a := 8) (k := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num))
  linarith

theorem psi_seven_fourths : psi (7 / 4) = 16 / 27 := by
  have h : cc (7 / 4) = 2 / 3 := le_antisymm
    (cc_le (by norm_num) (by norm_num) (by norm_num)) (le_cc (by norm_num) (by norm_num) (by norm_num))
  unfold psi; rw [h]; norm_num

/-- The extreme digits cover the ends of the parent interval. -/
theorem first_child {s : ℝ} (hs : SR s) : 8 ≤ eff [10] s 8 := by
  have h1 := hs.psi_le
  have h2 := psi_eight
  have := hs.1
  simp only [eff]; push_cast; linarith

theorem last_child {s : ℝ} (hs : SR s) : eff [48] s (7 / 4) ≤ 7 / 4 := by
  have h1 := hs.le_psi
  have := hs.2
  simp only [eff]; rw [psi_seven_fourths]; push_cast; linarith

/-- Consecutive children overlap. -/
theorem child_overlap {s : ℝ} (hs : SR s) (d : ℕ) : eff [d] s (7 / 4) ≤ eff [d + 1] s 8 := by
  have h1 := hs.psi_le
  have h2 := psi_eight
  simp only [eff]; rw [psi_seven_fourths]; push_cast; linarith

end MubayiInitialInterval
