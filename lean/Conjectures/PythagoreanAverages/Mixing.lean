import Conjectures.PythagoreanAverages.Phases

/-!
# Pythagorean averages: inequivalent phases

In the independent model, the exponents of the second ratio are determined by whether each label
is `2`, is `3`, or is one of `0`, `1`.  The remaining choice between `0` and `1` averages out the
first ratio.  The Hilbert–Schmidt norm of the resulting operator is controlled by the distance
`∑ |ξ(p) - ζ(p)|² / p` between two independent spectral phases.
-/

noncomputable section

namespace PythagoreanAverages

open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Comparison of a weighted average of squared correlations with the Hilbert–Schmidt norm. -/
theorem sum_inner_sq_le {ι : Type*} (s : Finset ι) (π : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (v : ι → H) (w : H) :
    ∑ i ∈ s, π i * ‖⟪v i, w⟫_ℂ‖ ^ 2 ≤
      ‖w‖ ^ 2 * Real.sqrt (∑ i ∈ s, ∑ j ∈ s, π i * π j * ‖⟪v i, v j⟫_ℂ‖ ^ 2) := by
  set L := ∑ i ∈ s, π i * ‖⟪v i, w⟫_ℂ‖ ^ 2 with hL
  set K := ∑ i ∈ s, ∑ j ∈ s, π i * π j * ‖⟪v i, v j⟫_ℂ‖ ^ 2 with hK
  have hL0 : 0 ≤ L := sum_nonneg fun i hi => mul_nonneg (hπ i hi) (sq_nonneg _)
  have hK0 : 0 ≤ K := sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (hπ i hi) (hπ j hj)) (sq_nonneg _)
  let T : H := ∑ i ∈ s, ((π i : ℂ) * ⟪v i, w⟫_ℂ) • v i
  have h1 : ⟪w, T⟫_ℂ = (L : ℂ) := by
    simp only [T, inner_sum, inner_smul_right, hL, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← inner_conj_symm w (v i), Complex.mul_conj']
  have h2 : L ≤ ‖w‖ * ‖T‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) w T
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hL0] at this
  have h3 : ‖T‖ ^ 2 ≤ L * Real.sqrt K := by
    have e : ((‖T‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s,
        ((π i : ℂ) * conj ⟪v i, w⟫_ℂ) * (((π j : ℂ) * ⟪v j, w⟫_ℂ) * ⟪v i, v j⟫_ℂ) := by
      rw [Complex.ofReal_pow]
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) T
      rw [RCLike.ofReal_eq_complex_ofReal] at this
      rw [← this]
      simp only [T, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul,
        Complex.conj_ofReal, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have h4 : ‖T‖ ^ 2 ≤ ∑ x ∈ s ×ˢ s, (Real.sqrt (π x.1 * π x.2) *
        (‖⟪v x.1, w⟫_ℂ‖ * ‖⟪v x.2, w⟫_ℂ‖)) *
        (Real.sqrt (π x.1 * π x.2) * ‖⟪v x.1, v x.2⟫_ℂ‖) := by
      have h5 : ‖T‖ ^ 2 = ‖((‖T‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [h5, e, ← sum_product']
      refine norm_sum_le_of_le _ fun x hx => ?_
      have hx' := mem_product.mp hx
      have h6 := Real.mul_self_sqrt (mul_nonneg (hπ _ hx'.1) (hπ _ hx'.2))
      simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (hπ _ hx'.1), Real.norm_of_nonneg (hπ _ hx'.2)]
      refine le_of_eq ?_
      calc _ = (π x.1 * π x.2) * (‖⟪v x.1, w⟫_ℂ‖ * ‖⟪v x.2, w⟫_ℂ‖ * ‖⟪v x.1, v x.2⟫_ℂ‖) := by ring
        _ = (Real.sqrt (π x.1 * π x.2) * Real.sqrt (π x.1 * π x.2)) *
            (‖⟪v x.1, w⟫_ℂ‖ * ‖⟪v x.2, w⟫_ℂ‖ * ‖⟪v x.1, v x.2⟫_ℂ‖) := by rw [h6]
        _ = _ := by ring
    have h7 := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) (fun x => Real.sqrt (π x.1 * π x.2) *
        (‖⟪v x.1, w⟫_ℂ‖ * ‖⟪v x.2, w⟫_ℂ‖))
        fun x => Real.sqrt (π x.1 * π x.2) * ‖⟪v x.1, v x.2⟫_ℂ‖
    refine (h4.trans h7).trans (le_of_eq ?_)
    have h8 : ∑ x ∈ s ×ˢ s, (Real.sqrt (π x.1 * π x.2) *
        (‖⟪v x.1, w⟫_ℂ‖ * ‖⟪v x.2, w⟫_ℂ‖)) ^ 2 = L * L := by
      rw [hL, sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_product.mp hx
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hπ _ hx'.1) (hπ _ hx'.2))]; ring
    have h9 : ∑ x ∈ s ×ˢ s, (Real.sqrt (π x.1 * π x.2) * ‖⟪v x.1, v x.2⟫_ℂ‖) ^ 2 = K := by
      rw [hK, ← sum_product']
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_product.mp hx
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hπ _ hx'.1) (hπ _ hx'.2))]
    rw [h8, h9, Real.sqrt_mul_self hL0]
  rcases eq_or_lt_of_le hL0 with h0 | h0
  · rw [← h0]; positivity
  have h10 : L * L ≤ L * (‖w‖ ^ 2 * Real.sqrt K) := by
    calc L * L ≤ (‖w‖ * ‖T‖) * (‖w‖ * ‖T‖) := mul_le_mul h2 h2 hL0 (by positivity)
      _ = ‖w‖ ^ 2 * ‖T‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * (L * Real.sqrt K) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h10 h0

/-- Grouping of independent coordinates. -/
theorem sum_pushforward {S U V : Type*} [Fintype S] [DecidableEq S] [Fintype U] [Fintype V]
    [DecidableEq V] (w : S → U → ℝ) (g : U → V) (Φ : (S → V) → ℝ) :
    ∑ u : S → U, (∏ p, w p (u p)) * Φ (fun p => g (u p)) =
      ∑ z : S → V, (∏ p, ∑ i ∈ univ.filter (fun i => g i = z p), w p i) * Φ z := by
  classical
  rw [← sum_fiberwise (g := fun (u : S → U) p => g (u p))]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_univ_sum, sum_mul]
  refine sum_congr ?_ fun u hu => ?_
  · ext u; simp [Fintype.mem_piFinset, funext_iff]
  · rw [Fintype.mem_piFinset] at hu
    rw [show (fun p => g (u p)) = z from funext fun p => (mem_filter.mp (hu p)).2]

/-- The label determined by the revealed part `y` and the remaining choice `x`. -/
def comb (u : Fin 3 × Fin 2) : Fin 4 :=
  if u.1 = 0 then (if u.2 = 0 then 0 else 1) else if u.1 = 1 then 2 else 3

/-- The exponent of a prime in the first ratio. -/
def aexp (j : Fin 4) : ℤ := if j = 1 then 1 else if j = 3 then -1 else 0

/-- The exponent of a prime in the second ratio. -/
def bexp (j : Fin 4) : ℤ := if j = 2 then 1 else if j = 3 then -1 else 0

theorem bexp_comb (y : Fin 3) (x : Fin 2) : bexp (comb (y, x)) = bexp (comb (y, 0)) := by
  fin_cases y <;> fin_cases x <;> rfl

/-- The weight of the revealed part. -/
def wy (q : Fin 3 → Quad) (p : ℕ) (y : Fin 3) : ℝ :=
  if y = 0 then freq q p 0 + freq q p 1 else if y = 1 then freq q p 2 else freq q p 3

/-- The weight of the remaining choice. -/
def wx (q : Fin 3 → Quad) (p : ℕ) (x : Fin 2) : ℝ :=
  (if x = 0 then freq q p 0 else freq q p 1) / (freq q p 0 + freq q p 1)

theorem freq_zero_ge {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ} (hp : p.Prime)
    (hp29 : 29 ≤ p) : 1 / 2 ≤ freq q p 0 := by
  have := nz_le_half hq hp hp29
  unfold nz at this; linarith

theorem wy_nonneg (q : Fin 3 → Quad) (p : ℕ) (y : Fin 3) : 0 ≤ wy q p y := by
  have := freq_nonneg q p
  unfold wy; split_ifs
  · exact add_nonneg (this _) (this _)
  · exact this _
  · exact this _

theorem wx_nonneg (q : Fin 3 → Quad) (p : ℕ) (x : Fin 2) : 0 ≤ wx q p x := by
  have := freq_nonneg q p
  unfold wx
  refine div_nonneg ?_ (add_nonneg (this _) (this _))
  split_ifs <;> exact this _

theorem sum_wx {q : Fin 3 → Quad} {p : ℕ} (h : 1 / 2 ≤ freq q p 0) : ∑ x, wx q p x = 1 := by
  have := freq_nonneg q p 1
  rw [Fin.sum_univ_two]
  simp only [wx, ite_true, one_ne_zero, ite_false]
  rw [← add_div, div_self (by linarith)]

theorem sum_wy (q : Fin 3 → Quad) {p : ℕ} (hp : 0 < p) : ∑ y, wy q p y = 1 := by
  rw [← sum_freq q hp, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [wy, ite_true, one_ne_zero, ite_false, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

theorem sum_comb {q : Fin 3 → Quad} {p : ℕ} (h : 1 / 2 ≤ freq q p 0) (j : Fin 4) :
    ∑ u ∈ univ.filter (fun u => comb u = j), wy q p u.1 * wx q p u.2 = freq q p j := by
  have h1 := freq_nonneg q p 1
  have h0 : freq q p 0 + freq q p 1 ≠ 0 := by linarith
  have e : ∀ j, univ.filter (fun u : Fin 3 × Fin 2 => comb u = j) =
      if j = 0 then {(0, 0)} else if j = 1 then {(0, 1)} else if j = 2 then {(1, 0), (1, 1)}
        else {(2, 0), (2, 1)} := by decide
  rw [e]
  fin_cases j
  · simp [wy, wx]; field_simp
  · simp [wy, wx]; field_simp
  · simp [wy, wx]; field_simp
  · simp [wy, wx]; field_simp

/-- The model expectation in terms of the revealed part and the remaining choices. -/
theorem modelE_reveal {q : Fin 3 → Quad} {S : Finset ℕ} (h : ∀ p ∈ S, 1 / 2 ≤ freq q p 0)
    (Φ : (S → Fin 4) → ℝ) :
    modelE q S Φ = ∑ y : S → Fin 3, (∏ p : S, wy q p (y p)) *
      ∑ x : S → Fin 2, (∏ p : S, wx q p (x p)) * Φ fun p => comb (y p, x p) := by
  have h1 := sum_pushforward (fun (p : S) (u : Fin 3 × Fin 2) => wy q p u.1 * wx q p u.2) comb Φ
  simp only [fun (p : S) j => sum_comb (h p p.2) j] at h1
  rw [modelE, ← h1, ← (Equiv.arrowProdEquivProdArrow S (fun _ => Fin 3) fun _ => Fin 2).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← prod_mul_distrib]; rfl

/-- The product of the primes with the exponents prescribed by a pattern. -/
def patProd {S : Finset ℕ} (e : Fin 4 → ℤ) (z : S → Fin 4) : PosRat :=
  ∏ p : S, pr p ^ e (z p)

theorem coe_circle_prod {ι : Type*} (s : Finset ι) (g : ι → Circle) :
    ((∏ i ∈ s, g i : Circle) : ℂ) = ∏ i ∈ s, (g i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, Circle.coe_mul, ih]

theorem phase_patProd (ξ : Phase) {S : Finset ℕ} (e : Fin 4 → ℤ) (z : S → Fin 4) :
    (ξ (patProd e z) : ℂ) = ∏ p : S, (ξ (pr p) : ℂ) ^ e (z p) := by
  unfold patProd
  rw [map_prod, coe_circle_prod]
  exact prod_congr rfl fun p _ => by rw [map_zpow, Circle.coe_zpow]

/-- The bound for the Hilbert–Schmidt average. -/
def decayKer (S : Finset ℕ) (ξ ζ : Phase) : ℝ := Real.exp (-(1 / 4) * ∑ p ∈ S, sqTerm ξ ζ p)

theorem decayKer_nonneg (S : Finset ℕ) (ξ ζ : Phase) : 0 ≤ decayKer S ξ ζ := (Real.exp_pos _).le

theorem decayKer_le_one (S : Finset ℕ) (ξ ζ : Phase) : decayKer S ξ ζ ≤ 1 := by
  rw [decayKer, Real.exp_le_one_iff]
  have : 0 ≤ ∑ p ∈ S, sqTerm ξ ζ p := sum_nonneg fun p _ => sqTerm_nonneg _ _ _
  linarith

theorem measurable_decayKer (S : Finset ℕ) :
    Measurable fun x : Phase × Phase => decayKer S x.1 x.2 := by
  unfold decayKer
  exact Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun p _ => measurable_sqTerm p).const_mul _)

theorem factor_le {q : Fin 3 → Quad} (hq : Function.Injective q) (h0 : q 0 ≠ .add) {p : ℕ}
    (hp : p.Prime) (hp29 : 29 ≤ p) (ξ ζ : Phase) :
    ∑ y, wy q p y * ‖∑ x, (wx q p x : ℂ) *
      (conj (ξ (pr p) : ℂ) * ζ (pr p)) ^ aexp (comb (y, x))‖ ^ 2 ≤
      Real.exp (-(1 / 4) * sqTerm ξ ζ p) := by
  have hz := freq_zero_ge hq hp hp29
  have h1 := freq_nonneg q p 1
  have hs := sum_freq q hp.pos
  rw [Fin.sum_univ_four] at hs
  have h2 := freq_nonneg q p 2
  have h3 := freq_nonneg q p 3
  have hlow : 1 / (2 * (p : ℝ)) ≤ freq q p 1 := le_freq hq hp (by omega) 0 h0
  set z : ℂ := conj (ξ (pr p) : ℂ) * ζ (pr p) with hzdef
  have hzn : ‖z‖ = 1 := by rw [hzdef, norm_mul, RCLike.norm_conj, norm_phase, norm_phase, one_mul]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact zero_ne_one hzn
  have hsum : ((wx q p 0 : ℝ) : ℂ) + (wx q p 1 : ℝ) = 1 := by
    have := sum_wx hz
    rw [Fin.sum_univ_two] at this
    exact_mod_cast this
  have e1 : ‖(wx q p 0 : ℂ) * z ^ aexp (comb (1, 0)) + (wx q p 1 : ℂ) * z ^ aexp (comb (1, 1))‖ = 1 := by
    change ‖(wx q p 0 : ℂ) * z ^ (0 : ℤ) + (wx q p 1 : ℂ) * z ^ (0 : ℤ)‖ = 1
    rw [← add_mul, hsum]; simp
  have e2 : ‖(wx q p 0 : ℂ) * z ^ aexp (comb (2, 0)) + (wx q p 1 : ℂ) * z ^ aexp (comb (2, 1))‖ = 1 := by
    change ‖(wx q p 0 : ℂ) * z ^ (-1 : ℤ) + (wx q p 1 : ℂ) * z ^ (-1 : ℤ)‖ = 1
    rw [← add_mul, hsum]; simp [hzn]
  have hdist : ‖z - 1‖ = ‖(ξ (pr p) : ℂ) - ζ (pr p)‖ := by
    have : z - 1 = conj (ξ (pr p) : ℂ) * (ζ (pr p) - ξ (pr p)) := by
      rw [mul_sub, mul_comm (conj _) (ξ (pr p) : ℂ), phase_mul_conj]
    rw [this, norm_mul, RCLike.norm_conj, norm_phase, one_mul, norm_sub_rev]
  have e0 : ‖(wx q p 0 : ℂ) * z ^ aexp (comb (0, 0)) + (wx q p 1 : ℂ) * z ^ aexp (comb (0, 1))‖ ^ 2 =
      1 - wx q p 0 * wx q p 1 * ‖z - 1‖ ^ 2 := by
    change ‖(wx q p 0 : ℂ) * z ^ (0 : ℤ) + (wx q p 1 : ℂ) * z ^ (1 : ℤ)‖ ^ 2 = _
    have hsum' : wx q p 0 + wx q p 1 = 1 := by exact_mod_cast hsum
    have hn : z.re * z.re + z.im * z.im = 1 := by
      have : ‖z‖ ^ 2 = 1 := by rw [hzn, one_pow]
      rwa [Complex.sq_norm, Complex.normSq_apply] at this
    rw [zpow_zero, zpow_one, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.one_re, Complex.ofReal_im,
      Complex.one_im, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    have : wx q p 0 = 1 - wx q p 1 := by linarith
    rw [this]
    linear_combination (wx q p 1) * hn
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two]
  rw [e0, e1, e2, hdist]
  have hwx : wy q p 0 * (wx q p 0 * wx q p 1) = freq q p 0 * freq q p 1 / (freq q p 0 + freq q p 1) := by
    simp only [wy, wx, ite_true, one_ne_zero, ite_false]
    have : freq q p 0 + freq q p 1 ≠ 0 := by linarith
    field_simp
  have hwy := sum_wy q hp.pos
  rw [Fin.sum_univ_three] at hwy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hge : 1 / (4 * (p : ℝ)) ≤ freq q p 0 * freq q p 1 / (freq q p 0 + freq q p 1) := by
    have h5 : freq q p 0 * freq q p 1 ≤ freq q p 0 * freq q p 1 / (freq q p 0 + freq q p 1) :=
      le_div_self (mul_nonneg (by linarith) h1) (by linarith) (by linarith)
    refine le_trans ?_ h5
    calc 1 / (4 * (p : ℝ)) = 1 / 2 * (1 / (2 * (p : ℝ))) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hz hlow (by positivity) (by linarith)
  have h6 := Real.add_one_le_exp (-(1 / 4) * sqTerm ξ ζ p)
  refine le_trans ?_ h6
  have h7 : 1 / (4 * (p : ℝ)) * ‖(ξ (pr p) : ℂ) - ζ (pr p)‖ ^ 2 = 1 / 4 * sqTerm ξ ζ p := by
    unfold sqTerm; field_simp
  have h8 := mul_le_mul_of_nonneg_right hge (sq_nonneg ‖(ξ (pr p) : ℂ) - ζ (pr p)‖)
  rw [h7, ← hwx] at h8
  nlinarith

/-- The Hilbert–Schmidt average in spectral terms. -/
theorem hs_average_le {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν)
    {q : Fin 3 → Quad} (hq : Function.Injective q) (h0 : q 0 ≠ .add) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS29 : ∀ p ∈ S, 29 ≤ p) :
    ∑ y : S → Fin 3, (∏ p : S, wy q p (y p)) * ∑ x : S → Fin 2, ∑ x' : S → Fin 2,
      (∏ p : S, wx q p (x p)) * (∏ p : S, wx q p (x' p)) *
        ‖⟪U.op (patProd aexp fun p => comb (y p, x p)) f,
          U.op (patProd aexp fun p => comb (y p, x' p)) f⟫_ℂ‖ ^ 2 ≤
      ∫ z, decayKer S z.1 z.2 ∂(ν.prod ν) := by
  have := hν.finite
  -- the phase factor of a pair of points
  let φ : PosRat → Phase × Phase → ℂ := fun g z => conj (z.1 g : ℂ) * z.2 g
  have hφm : ∀ g, Measurable (φ g) := fun g =>
    (Complex.continuous_conj.measurable.comp ((measurable_eval g).comp measurable_fst)).mul
      ((measurable_eval g).comp measurable_snd)
  have hφn : ∀ g z, ‖φ g z‖ = 1 := fun g z => by simp [φ]
  have hint : ∀ g k, Integrable (fun z => conj (φ g z) * φ k z) (ν.prod ν) := fun g k =>
    Integrable.of_bound ((Complex.continuous_conj.measurable.comp (hφm g)).mul
      (hφm k)).aestronglyMeasurable 1 (.of_forall fun z => by simp [hφn])
  have key : ∀ g k : PosRat, ((‖⟪U.op g f, U.op k f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, conj (φ g z) * φ k z ∂(ν.prod ν) := by
    intro g k
    have e : ∀ z : Phase × Phase, conj (φ g z) * φ k z =
        conj (conj (z.1 g : ℂ) * (z.1 k : ℂ)) * (conj (z.2 g : ℂ) * (z.2 k : ℂ)) := by
      intro z; simp only [φ, map_mul, Complex.conj_conj]; ring
    simp only [e]
    rw [integral_prod_mul (fun ξ : Phase => conj (conj (ξ g : ℂ) * (ξ k : ℂ)))
      fun ξ : Phase => conj (ξ g : ℂ) * (ξ k : ℂ), 
      integral_conj (f := fun ξ : Phase => conj (ξ g : ℂ) * (ξ k : ℂ)), ← hν.inner_eq,
      Complex.ofReal_pow, Complex.conj_mul']
  have hreal : ∀ y : S → Fin 3, ∑ x : S → Fin 2, ∑ x' : S → Fin 2,
      (∏ p : S, wx q p (x p)) * (∏ p : S, wx q p (x' p)) *
        ‖⟪U.op (patProd aexp fun p => comb (y p, x p)) f,
          U.op (patProd aexp fun p => comb (y p, x' p)) f⟫_ℂ‖ ^ 2 =
      ∫ z, ‖∑ x : S → Fin 2, ((∏ p : S, wx q p (x p) : ℝ) : ℂ) *
        φ (patProd aexp fun p => comb (y p, x p)) z‖ ^ 2 ∂(ν.prod ν) := by
    intro y
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
    push_cast [key]
    have e : ∀ z, ((‖∑ x : S → Fin 2, (∏ p : S, (wx q p (x p) : ℂ)) *
        φ (patProd aexp fun p => comb (y p, x p)) z‖ : ℂ)) ^ 2 = ∑ x : S → Fin 2, ∑ x' : S → Fin 2,
        ((∏ p : S, (wx q p (x p) : ℂ)) * (∏ p : S, (wx q p (x' p) : ℂ))) *
        (conj (φ (patProd aexp fun p => comb (y p, x p)) z) *
          φ (patProd aexp fun p => comb (y p, x' p)) z) := by
      intro z
      rw [← Complex.conj_mul', map_sum, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      rw [map_mul, map_prod]
      simp only [Complex.conj_ofReal]; ring
    simp only [e]
    rw [integral_finsetSum]
    swap
    · exact fun x _ => integrable_finsetSum _ fun x' _ => (hint _ _).const_mul _
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum]
    swap
    · exact fun x' _ => (hint _ _).const_mul _
    refine sum_congr rfl fun x' _ => ?_
    rw [integral_const_mul]
  simp only [hreal]
  have hbd : ∀ y : S → Fin 3, Integrable (fun z => ‖∑ x : S → Fin 2,
      ((∏ p : S, wx q p (x p) : ℝ) : ℂ) * φ (patProd aexp fun p => comb (y p, x p)) z‖ ^ 2)
      (ν.prod ν) := by
    intro y
    refine Integrable.of_bound (C := (∑ x : S → Fin 2, |∏ p : S, wx q p (x p)|) ^ 2)
      ((Finset.measurable_sum _ fun x _ => (hφm _).const_mul _).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine norm_sum_le_of_le _ fun x _ => ?_
    rw [norm_mul, hφn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun y _ => (hbd y).const_mul _]
  refine integral_mono (integrable_finsetSum _ fun y _ => (hbd y).const_mul _)
    (Integrable.of_bound (measurable_decayKer S).aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (decayKer_nonneg _ _ _)]; exact decayKer_le_one _ _ _)) fun z => ?_
  have e1 : ∀ y : S → Fin 3, ‖∑ x : S → Fin 2, ((∏ p : S, wx q p (x p) : ℝ) : ℂ) *
      φ (patProd aexp fun p => comb (y p, x p)) z‖ ^ 2 = ∏ p : S, ‖∑ x, (wx q p x : ℂ) *
        (conj (z.1 (pr p) : ℂ) * z.2 (pr p)) ^ aexp (comb (y p, x))‖ ^ 2 := by
    intro y
    rw [prod_pow, ← norm_prod, prod_univ_sum, Fintype.piFinset_univ]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    simp only [φ]
    rw [phase_patProd, phase_patProd, map_prod, prod_mul_distrib, Complex.ofReal_prod, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun p _ => ?_
    rw [map_zpow₀, mul_zpow]
  simp only [e1, ← prod_mul_distrib]
  have e2 := prod_univ_sum (fun _ : S => (univ : Finset (Fin 3))) fun (p : S) y =>
    wy q p y * ‖∑ x, (wx q p x : ℂ) * (conj (z.1 (pr p) : ℂ) * z.2 (pr p)) ^ aexp (comb (y, x))‖ ^ 2
  rw [Fintype.piFinset_univ] at e2
  rw [← e2, decayKer, mul_sum, Real.exp_sum, ← prod_coe_sort S]
  exact prod_le_prod₀ (fun p _ => sum_nonneg fun y _ => mul_nonneg (wy_nonneg _ _ _) (sq_nonneg _))
    fun p _ => factor_le hq h0 (hS p p.2) (hS29 p p.2) _ _

theorem modelE_mul_self_le {q : Fin 3 → Quad} {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p)
    {Φ : (S → Fin 4) → ℝ} : modelE q S Φ ^ 2 ≤ modelE q S fun z => Φ z ^ 2 := by
  have h1 := modelE_one q hS
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z : S → Fin 4 => Real.sqrt (∏ p : S, freq q p (z p)))
    fun z => Real.sqrt (∏ p : S, freq q p (z p)) * Φ z
  have h2 : ∀ z : S → Fin 4, 0 ≤ ∏ p : S, freq q p (z p) := fun z =>
    prod_nonneg fun _ _ => freq_nonneg _ _ _
  simp only [← mul_assoc, Real.mul_self_sqrt (h2 _), mul_pow, Real.sq_sqrt (h2 _)] at h
  simp only [modelE, mul_one] at h1 ⊢
  rwa [h1, one_mul] at h

/-- **Uniform decay in the model.**  If the operators `M b` are bounded by `C`, then the average
correlation of `U_{A₀ r} f` with the vectors `M_{B₀ s}† w` is bounded by the Hilbert–Schmidt
average, uniformly in `w`, `r` and `s`. -/
theorem model_decay {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν)
    {q : Fin 3 → Quad} (hq : Function.Injective q) (h0 : q 0 ≠ .add) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS29 : ∀ p ∈ S, 29 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (M : PosRat → H →L[ℂ] H) (hM : ∀ b, ‖M b‖ ≤ C) (r s : PosRat) {w : H} (hw : ‖w‖ ≤ 1) :
    modelE q S (fun z => ‖⟪w, M (patProd bexp z * s) (U.op (patProd aexp z * r) f)⟫_ℂ‖) ≤
      Real.sqrt (C ^ 2 * Real.sqrt (∫ z, decayKer S z.1 z.2 ∂(ν.prod ν))) := by
  have hz : ∀ p ∈ S, 1 / 2 ≤ freq q p 0 := fun p hp => freq_zero_ge hq (hS p hp) (hS29 p hp)
  refine Real.le_sqrt_of_sq_le ((modelE_mul_self_le fun p hp => (hS p hp).pos).trans ?_)
  rw [modelE_reveal hz]
  have hwx : ∀ x : S → Fin 2, 0 ≤ ∏ p : S, wx q p (x p) := fun x =>
    prod_nonneg fun _ _ => wx_nonneg _ _ _
  have hwy : ∀ y : S → Fin 3, 0 ≤ ∏ p : S, wy q p (y p) := fun y =>
    prod_nonneg fun _ _ => wy_nonneg _ _ _
  have hwy1 : ∑ y : S → Fin 3, ∏ p : S, wy q p (y p) = 1 := by
    have := prod_univ_sum (fun _ : S => (univ : Finset (Fin 3))) fun (p : S) y => wy q p y
    rw [Fintype.piFinset_univ] at this
    rw [← this]; exact prod_eq_one fun p _ => sum_wy q (hS p p.2).pos
  set HS : (S → Fin 3) → ℝ := fun y => ∑ x : S → Fin 2, ∑ x' : S → Fin 2,
      (∏ p : S, wx q p (x p)) * (∏ p : S, wx q p (x' p)) *
        ‖⟪U.op (patProd aexp fun p => comb (y p, x p)) f,
          U.op (patProd aexp fun p => comb (y p, x' p)) f⟫_ℂ‖ ^ 2 with hHS
  have hHS0 : ∀ y, 0 ≤ HS y := fun y => sum_nonneg fun x _ => sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (hwx x) (hwx x')) (sq_nonneg _)
  have h1 : ∀ y : S → Fin 3, ∑ x : S → Fin 2, (∏ p : S, wx q p (x p)) *
      ‖⟪w, M (patProd bexp (fun p => comb (y p, x p)) * s)
        (U.op (patProd aexp (fun p => comb (y p, x p)) * r) f)⟫_ℂ‖ ^ 2 ≤
      C ^ 2 * Real.sqrt (HS y) := by
    intro y
    set b := patProd bexp fun p : S => comb (y p, 0) with hb
    have hb' : ∀ x : S → Fin 2, patProd bexp (fun p : S => comb (y p, x p)) = b := by
      intro x
      unfold b patProd
      exact prod_congr rfl fun p _ => by rw [bexp_comb]
    set w' := (M (b * s)).adjoint w with hw'
    have hwn : ‖w'‖ ≤ C := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      calc _ ≤ C * 1 := mul_le_mul (hM _) hw (norm_nonneg _) hC
        _ = C := mul_one C
    have h2 := sum_inner_sq_le univ (fun x : S → Fin 2 => ∏ p : S, wx q p (x p))
      (fun x _ => hwx x) (fun x => U.op (patProd aexp (fun p => comb (y p, x p)) * r) f) w'
    have h3 : ∀ x x' : S → Fin 2, ⟪U.op (patProd aexp (fun p => comb (y p, x p)) * r) f,
        U.op (patProd aexp (fun p => comb (y p, x' p)) * r) f⟫_ℂ =
        ⟪U.op (patProd aexp (fun p => comb (y p, x p))) f,
          U.op (patProd aexp (fun p => comb (y p, x' p))) f⟫_ℂ := by
      intro x x'
      rw [mul_comm _ r, mul_comm _ r, op_mul, op_mul, inner_op]
    simp only [h3] at h2
    refine le_trans (le_of_eq ?_) (h2.trans ?_)
    · refine sum_congr rfl fun x _ => ?_
      rw [hb', hw', ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hwn 2) (Real.sqrt_nonneg _)
  calc _ ≤ ∑ y : S → Fin 3, (∏ p : S, wy q p (y p)) * (C ^ 2 * Real.sqrt (HS y)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hwy y)
    _ = C ^ 2 * ∑ y : S → Fin 3, Real.sqrt (∏ p : S, wy q p (y p)) *
          Real.sqrt ((∏ p : S, wy q p (y p)) * HS y) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [Real.sqrt_mul (hwy y), ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (hwy y)]; ring
    _ ≤ C ^ 2 * (Real.sqrt (∑ y : S → Fin 3, ∏ p : S, wy q p (y p)) *
          Real.sqrt (∑ y : S → Fin 3, (∏ p : S, wy q p (y p)) * HS y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        exact Real.sum_sqrt_mul_sqrt_le _ (fun y => hwy y) fun y => mul_nonneg (hwy y) (hHS0 y)
    _ ≤ _ := by
        rw [hwy1, Real.sqrt_one, one_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hs_average_le hν hq h0 hS hS29)) (sq_nonneg C)

theorem sum_primes_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (M : ℕ) (s : Finset Nat.Primes) :
    ∃ Y, M ≤ Y ∧ ∑ p ∈ s, a p ≤ ∑ p ∈ Nat.primesLE M, a p + ∑ p ∈ primesIn M Y, a p := by
  classical
  let t : Finset ℕ := s.map ⟨fun p : Nat.Primes => (p : ℕ), Subtype.val_injective⟩
  refine ⟨max M (t.sup id), le_max_left _ _, ?_⟩
  rw [← sum_union (primesLE_disjoint _ _), ← primesLE_split (le_max_left _ _)]
  have h : ∑ p ∈ s, a p = ∑ p ∈ t, a p := by rw [sum_map]; rfl
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ha p
  have h1 : p ≤ t.sup id := le_sup (f := id) hp
  obtain ⟨p', _, rfl⟩ := mem_map.mp hp
  exact Nat.mem_primesLE.mpr ⟨h1.trans (le_max_right _ _), p'.2⟩

theorem equi_of_bound {ξ ζ : Phase} (M : ℕ) (C : ℝ)
    (h : ∀ Y, ∑ p ∈ primesIn M Y, sqTerm ξ ζ p ≤ C) : Equi ξ ζ := by
  refine summable_of_sum_le (c := ∑ p ∈ Nat.primesLE M, sqTerm ξ ζ p + C)
    (fun p => sqTerm_nonneg _ _ _) fun s => ?_
  obtain ⟨Y, _, hY⟩ := sum_primes_le (sqTerm_nonneg ξ ζ) M s
  have := h Y
  linarith

/-- For almost surely inequivalent pairs the decay bound tends to zero. -/
theorem tendsto_decayKer {ν : Measure Phase} [IsFiniteMeasure ν]
    (hν : (ν.prod ν) {x | Equi x.1 x.2} = 0) (M : ℕ) :
    Filter.Tendsto (fun Y => ∫ z, decayKer (primesIn M Y) z.1 z.2 ∂(ν.prod ν)) Filter.atTop
      (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν.prod ν)
    (F := fun Y (z : Phase × Phase) => decayKer (primesIn M Y) z.1 z.2) (f := fun _ => 0)
    (fun _ => 1) (fun Y => (measurable_decayKer _).aestronglyMeasurable) (integrable_const 1)
    (fun Y => .of_forall fun z => by
      rw [Real.norm_of_nonneg (decayKer_nonneg _ _ _)]; exact decayKer_le_one _ _ _) ?_
  · simpa using h
  have h1 : ∀ᵐ z ∂(ν.prod ν), ¬ Equi z.1 z.2 := by rw [ae_iff]; simpa using hν
  filter_upwards [h1] with z hz
  unfold decayKer
  have hmono : Monotone fun Y => ∑ p ∈ primesIn M Y, sqTerm z.1 z.2 p := fun Y Y' h =>
    sum_le_sum_of_subset_of_nonneg (fun p hp => by
      rw [mem_primesIn] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.trans h⟩) fun p _ _ => sqTerm_nonneg _ _ _
  have hT : Filter.Tendsto (fun Y => ∑ p ∈ primesIn M Y, sqTerm z.1 z.2 p) Filter.atTop
      Filter.atTop := by
    refine Filter.tendsto_atTop_atTop_of_monotone' hmono ?_
    rintro ⟨C, hC⟩
    exact hz (equi_of_bound M C fun Y => hC ⟨Y, rfl⟩)
  have := (hT.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num))
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun Y => ?_
  simp [neg_mul]

end PythagoreanAverages

end
