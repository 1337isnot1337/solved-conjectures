import Conjectures.ChaudharyKhmiriMazhouda.Completed
import Conjectures.ChaudharyKhmiriMazhouda.Jets
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The interval certificate

The kernel evaluates the ball program of `Jets.lean` with `decide +kernel`. The results are the
enclosures of `L`, `L'`, `L''` at `1 + 8i` in the table of section 5, the enclosure of the gamma
terms, and the enclosure (19) of the expression (7). The intervals stated here are the decimal
intervals printed in the written proof.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Ball

/-- Enclosure with simpler integers. -/
def Ball.within (a b : Ball) : Prop :=
  (a.re - b.re).natAbs + (a.im - b.im).natAbs + a.rad ≤ b.rad

instance (a b : Ball) : Decidable (a.within b) := by unfold Ball.within; infer_instance

lemma Ball.Mem.mono {z : ℂ} {a b : Ball} (h : Mem z a) (hab : a.within b) : Mem z b := by
  unfold Mem at *
  have h1 : z * den - b.ctr = (z * den - a.ctr) + Ball.ctr ⟨a.re - b.re, a.im - b.im, 0⟩ := by
    simp only [ctr]; push_cast; ring
  rw [h1]
  refine (norm_add_le_of_le h (norm_ctr_le _)).trans ?_
  have : (((a.re - b.re).natAbs + (a.im - b.im).natAbs + a.rad : ℕ) : ℝ) ≤ b.rad := by
    exact_mod_cast hab
  push_cast at this ⊢
  linarith

/-- The value at `1 + 8i`, with the analytic error included. -/
def ball0 : Ball := ⟨416426149624879274280771361408, -103816348534597025042740617943,
  10000000000000000100000000⟩
/-- The first derivative at `1 + 8i`. -/
def ball1 : Ball := ⟨608587213441161127321268555002, -59491344747592128844787685488,
  40000000000000000100000000⟩
/-- The second derivative at `1 + 8i`. -/
def ball2 : Ball := ⟨-752568883500590757428822410606, 183272382430826250473597501676,
  320000000000000000100000000⟩

set_option maxRecDepth 100000 in
/-- The kernel evaluation of the finite expression (8) and its derivatives. -/
lemma em_within : (widen (10 ^ 25) JetBall.em.b0).within ball0 ∧
    (widen (4 * 10 ^ 25) JetBall.em.b1).within ball1 ∧
    (widen (32 * 10 ^ 25) JetBall.em.b2).within ball2 := by decide +kernel

lemma mem_L : Mem (Lchi s₀) ball0 ∧ Mem (deriv Lchi s₀) ball1 ∧
    Mem (iteratedDeriv 2 Lchi s₀) ball2 := by
  obtain ⟨a, b, c, hj, h0, h1, h2⟩ := JetBall.mem_em
  obtain ⟨e0, e1, e2⟩ := cauchy_errors
  rw [hj.value] at e0
  rw [hj.deriv_one] at e1
  rw [hj.deriv_two] at e2
  have hd : (den : ℝ) = 10 ^ 30 := by unfold den; norm_num
  refine ⟨(mem_widen h0 ?_).mono em_within.1, (mem_widen h1 ?_).mono em_within.2.1,
    (mem_widen h2 ?_).mono em_within.2.2⟩ <;> rw [hd] <;> push_cast <;> linarith

/-- The table in section 5: enclosures of `L₀`, `L₁`, `L₂`. -/
theorem L_table :
    ((416416149624 / 10 ^ 12 : ℝ) ≤ (Lchi (1 + 8 * I)).re ∧
      (Lchi (1 + 8 * I)).re ≤ 416436149625 / 10 ^ 12) ∧
    ((-103826348535 / 10 ^ 12 : ℝ) ≤ (Lchi (1 + 8 * I)).im ∧
      (Lchi (1 + 8 * I)).im ≤ -103806348534 / 10 ^ 12) ∧
    ((608547213441 / 10 ^ 12 : ℝ) ≤ (deriv Lchi (1 + 8 * I)).re ∧
      (deriv Lchi (1 + 8 * I)).re ≤ 608627213442 / 10 ^ 12) ∧
    ((-59531344748 / 10 ^ 12 : ℝ) ≤ (deriv Lchi (1 + 8 * I)).im ∧
      (deriv Lchi (1 + 8 * I)).im ≤ -59451344747 / 10 ^ 12) ∧
    ((-752888883501 / 10 ^ 12 : ℝ) ≤ (iteratedDeriv 2 Lchi (1 + 8 * I)).re ∧
      (iteratedDeriv 2 Lchi (1 + 8 * I)).re ≤ -752248883500 / 10 ^ 12) ∧
    ((182952382430 / 10 ^ 12 : ℝ) ≤ (iteratedDeriv 2 Lchi (1 + 8 * I)).im ∧
      (iteratedDeriv 2 Lchi (1 + 8 * I)).im ≤ 183592382431 / 10 ^ 12) := by
  obtain ⟨h0, h1, h2⟩ := mem_L
  have a1 := re_mem h0 (lo := 416416149624) (hi := 416436149625) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  have a2 := im_mem h0 (lo := -103826348535) (hi := -103806348534) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  have a3 := re_mem h1 (lo := 608547213441) (hi := 608627213442) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  have a4 := im_mem h1 (lo := -59531344748) (hi := -59451344747) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  have a5 := re_mem h2 (lo := -752888883501) (hi := -752248883500) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  have a6 := im_mem h2 (lo := 182952382430) (hi := 183592382431) (q := 10 ^ 12) (by norm_num)
    (by decide +kernel)
  push_cast at a1 a2 a3 a4 a5 a6
  have e : (10 : ℝ) ^ 12 = 1000000000000 := by norm_num
  rw [e]
  exact ⟨a1, a2, a3, a4, a5, a6⟩

/-! ### The gamma terms -/

/-- Partial sums of a series of rational numbers. -/
def sumQ (p : ℕ → ℤ) (q : ℕ → ℕ) : ℕ → Ball
  | 0 => zero
  | n + 1 => add (sumQ p q n) (ofQ (p n) 0 (q n))

lemma mem_sumQ (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (n : ℕ) :
    Mem ((∑ k ∈ Finset.range n, (p k : ℝ) / q k : ℝ)) (sumQ p q n) := by
  induction n with
  | zero => simpa [sumQ] using mem_zero
  | succ n ih =>
    refine mem_congr (mem_add ih (mem_ofQ (p n) 0 (hq n))) ?_
    rw [Finset.sum_range_succ]; push_cast; ring

/-- Equation (16), for every `n ≥ 1`. -/
theorem eulerMascheroni_bounds {n : ℕ} (hn : 0 < n) :
    ((harmonic n : ℚ) : ℝ) - Real.log n - 1 / n < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < ((harmonic n : ℚ) : ℝ) - Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    rw [Real.eulerMascheroniSeq] at h1
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 / n := by
      have h3 : (n : ℝ) + 1 = n * (1 + 1 / n) := by field_simp
      rw [h3, Real.log_mul hn'.ne' (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity)
      linarith
    linarith
  · have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    rwa [Real.eulerMascheroniSeq', ite_eq_right hn.ne'] at h1

/-- The gamma terms of (7). -/
noncomputable def gammaPart : ℝ :=
  1 / 2 * Real.log (3 / Real.pi) + 1 / 2 * (digamma (1 + 4 * I)).re +
    1 / 4 * (deriv digamma (1 + 4 * I)).re

/-- `log r` for `r = (q+p)/(q-p)`, between decimals. -/
lemma log_bounds {p q : ℕ} (h : 3 * p ≤ q) (hq : 0 < q) {lo hi : ℤ}
    (hc : lo * den ≤ ((logRatio p q).re - (logRatio p q).rad) * (10 ^ 16 : ℕ) ∧
      ((logRatio p q).re + (logRatio p q).rad) * (10 ^ 16 : ℕ) ≤ hi * den) :
    (lo : ℝ) / 10 ^ 16 ≤ Real.log (((q : ℝ) + p) / (q - p)) ∧
      Real.log (((q : ℝ) + p) / (q - p)) ≤ (hi : ℝ) / 10 ^ 16 := by
  have := re_mem (mem_logRatio h hq) (by norm_num) hc
  rw [ofReal_re] at this; push_cast at this
  have e : (10 : ℝ) ^ 16 = 10000000000000000 := by norm_num
  rw [e]; exact this

set_option maxRecDepth 100000 in
/-- The gamma terms lie in the interval stated after the table. -/
theorem gammaPart_bounds :
    (680255755273 / 10 ^ 12 : ℝ) ≤ gammaPart ∧ gammaPart ≤ 680788259534 / 10 ^ 12 := by
  obtain ⟨g1, g2⟩ := eulerMascheroni_bounds (n := 1000) (by norm_num)
  obtain ⟨d1, d2⟩ := re_digamma_bounds (K := 100) (by norm_num)
  obtain ⟨t1, t2⟩ := re_deriv_digamma_bounds (K := 100) (by norm_num)
  -- finite sums
  have hH := mem_sumQ (fun _ => 1) (fun k => k + 1) (fun k => k.succ_pos) 1000
  have hH' := re_mem hH (lo := 74854708605503449) (hi := 74854708605503450) (q := 10 ^ 16)
    (by norm_num) (by decide +kernel)
  rw [ofReal_re] at hH'
  have eH : ∑ k ∈ Finset.range 1000, (((1 : ℤ)) : ℝ) / ((k + 1 : ℕ) : ℝ) =
      ((harmonic 1000 : ℚ) : ℝ) := by
    rw [harmonic]; push_cast; simp only [one_div]
  rw [eH] at hH'
  have hA := mem_sumQ (fun _ => 16) (fun k => (k + 1) * ((k + 1) ^ 2 + 16))
    (fun k => by positivity) 100
  have hA' := re_mem hA (lo := 19679605394695318) (hi := 19679605394695319) (q := 10 ^ 16)
    (by norm_num) (by decide +kernel)
  rw [ofReal_re] at hA'
  have hB := mem_sumQ (fun k => ((k : ℤ) + 1) ^ 2 - 16) (fun k => ((k + 1) ^ 2 + 16) ^ 2)
    (fun k => by positivity) 100
  have hB' := re_mem hB (lo := 213155697696105) (hi := 213155697696106) (q := 10 ^ 16)
    (by norm_num) (by decide +kernel)
  rw [ofReal_re] at hB'
  push_cast at hH' hA' hB' d1 d2 t1 t2 g1 g2
  -- logarithms
  have hl := re_mem (mem_logNat 10) (lo := 23025850929940456) (hi := 23025850929940457)
    (q := 10 ^ 16) (by norm_num) (by decide +kernel)
  rw [ofReal_re] at hl
  push_cast at hl
  have hl3 : Real.log 1000 = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
  have u1 := log_bounds (p := 8) (q := 10209) (by norm_num) (by norm_num) (lo := 15672449089047)
    (hi := 15672449089048) (by decide +kernel)
  have u2 := log_bounds (p := 8) (q := 10008) (by norm_num) (by norm_num) (lo := 15987213636970)
    (hi := 15987213636971) (by decide +kernel)
  have v1 := log_bounds (p := 14159265358979323846) (q := 614159265358979323846) (by norm_num)
    (by norm_num) (lo := 461175971812904) (hi := 461175971812905) (by decide +kernel)
  have v2 := log_bounds (p := 14159265358979323847) (q := 614159265358979323847) (by norm_num)
    (by norm_num) (lo := 461175971812904) (hi := 461175971812905) (by decide +kernel)
  have e1 : ((10209 : ℕ) + (8 : ℕ) : ℝ) / ((10209 : ℕ) - (8 : ℕ)) = 1 + 16 / (100 + 1) ^ 2 := by
    norm_num
  have e2 : ((10008 : ℕ) + (8 : ℕ) : ℝ) / ((10008 : ℕ) - (8 : ℕ)) = 1 + 16 / 100 ^ 2 := by
    norm_num
  rw [e1] at u1
  rw [e2] at u2
  have hpi := Real.pi_pos
  have p1 : Real.log (((614159265358979323846 : ℕ) + (14159265358979323846 : ℕ) : ℝ) /
      ((614159265358979323846 : ℕ) - (14159265358979323846 : ℕ))) ≤ Real.log (Real.pi / 3) := by
    apply Real.log_le_log (by norm_num)
    have := Real.pi_gt_d20
    push_cast; norm_num at this ⊢; linarith
  have p2 : Real.log (Real.pi / 3) ≤
      Real.log (((614159265358979323847 : ℕ) + (14159265358979323847 : ℕ) : ℝ) /
      ((614159265358979323847 : ℕ) - (14159265358979323847 : ℕ))) := by
    apply Real.log_le_log (by positivity)
    have := Real.pi_lt_d20
    push_cast; norm_num at this ⊢; linarith
  have p3 : Real.log (3 / Real.pi) = -Real.log (Real.pi / 3) := by
    rw [← Real.log_inv, inv_div]
  rw [hl3] at g1 g2
  rw [gammaPart, p3]
  push_cast at u1 u2 v1 v2
  constructor <;> linarith [v1.1, v2.2, u1.1, u2.2, hH'.1, hH'.2, hA'.1, hA'.2, hB'.1, hB'.2,
    hl.1, hl.2]

/-! ### The expression (7) -/

/-- The expression `D` of (7). -/
noncomputable def Dvalue : ℝ :=
  1 / 2 * Real.log (3 / Real.pi) + 1 / 2 * (digamma (1 + 4 * I)).re +
    1 / 4 * (deriv digamma (1 + 4 * I)).re +
    (deriv Lchi (1 + 8 * I) / Lchi (1 + 8 * I) +
      iteratedDeriv 2 Lchi (1 + 8 * I) / Lchi (1 + 8 * I) -
      (deriv Lchi (1 + 8 * I) / Lchi (1 + 8 * I)) ^ 2).re

/-- A ball for the L-function terms of (7). -/
def ratioBall : Ball :=
  let r := ball1.mul ball0.inv
  (r.add (ball2.mul ball0.inv)).add (r.mul r).neg

/-- Equation (19). -/
theorem Dvalue_bounds : (-1660157075630 / 10 ^ 12 : ℝ) ≤ Dvalue ∧
    Dvalue ≤ -1655616272869 / 10 ^ 12 := by
  obtain ⟨h0, h1, h2⟩ := mem_L
  have hi := (mem_inv h0 (by decide +kernel)).2
  have hr := mem_mul h1 hi
  have hall := mem_sub (mem_add hr (mem_mul h2 hi)) (mem_mul hr hr)
  have h3 := re_mem (b := ratioBall) hall (lo := -2340008182262) (hi := -2336808894744)
    (q := 10 ^ 12) (by norm_num) (by decide +kernel)
  have hg := gammaPart_bounds
  have e : Dvalue = gammaPart + (deriv Lchi s₀ * (Lchi s₀)⁻¹ +
      iteratedDeriv 2 Lchi s₀ * (Lchi s₀)⁻¹ -
      deriv Lchi s₀ * (Lchi s₀)⁻¹ * (deriv Lchi s₀ * (Lchi s₀)⁻¹)).re := by
    rw [Dvalue, gammaPart, s₀]; simp only [div_eq_mul_inv, sq]
  rw [e]
  push_cast at h3
  constructor <;> linarith [h3.1, h3.2, hg.1, hg.2]

/-- The comparison that the certificate script checks at the end. -/
theorem Dvalue_lt : Dvalue < -3 / 2 := by
  have := Dvalue_bounds.2
  linarith

end ChaudharyKhmiriMazhouda
