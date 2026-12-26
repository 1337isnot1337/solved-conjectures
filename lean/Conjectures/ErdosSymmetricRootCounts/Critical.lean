import Conjectures.ErdosSymmetricRootCounts.Construct
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The examples at the Chebyshev density
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real
open scoped Classical

lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) : |sin (m * θ)| ≤ m * |sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
    rw [e, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ih (abs_cos_le_one θ) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (abs_cos_le_one (m * θ)) (abs_nonneg (sin θ))
    push_cast
    linarith

lemma abs_chebyshev_sin (h : ℕ) (θ : ℝ) :
    |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval (sin θ)| = |sin ((2 * h + 1 : ℕ) * θ)| := by
  rw [← cos_pi_div_two_sub, Chebyshev.T_real_cos]
  have e : (((2 * h + 1 : ℕ) : ℤ) : ℝ) * (π / 2 - θ) =
      (π / 2 - (2 * h + 1 : ℕ) * θ) + (h : ℤ) * π := by
    push_cast
    ring
  rw [e, cos_add_int_mul_pi, abs_mul, cos_pi_div_two_sub, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul]

lemma abs_chebyshev_odd_le (h : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval x| ≤ (2 * h + 1 : ℕ) * |x| := by
  have e := sin_arcsin hx.1 hx.2
  have h1 := abs_chebyshev_sin h (arcsin x)
  rw [e] at h1
  rw [h1]
  refine (abs_sin_nat_mul_le _ _).trans_eq ?_
  rw [e]

lemma tendsto_sin_mul_div (k : ℝ) :
    Filter.Tendsto (fun θ => sin (k * θ) / θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds k) := by
  have h : HasDerivAt (fun θ => sin (k * θ)) k 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul k).sin
    simpa using this
  have h2 := h.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h2

/-- The product of the squares of the positive zeros of an odd Chebyshev polynomial. -/
lemma prodDist_oddZeros_zero (h : ℕ) :
    2 ^ (2 * h) * prodDist (oddZeros h) 0 = (2 * h + 1 : ℕ) := by
  set m : ℕ := 2 * h + 1 with hm
  have hc : Continuous fun θ => 2 ^ (2 * h) * prodDist (oddZeros h) (sin θ) := by
    unfold prodDist
    fun_prop
  have h1 : Filter.Tendsto (fun θ => 2 ^ (2 * h) * prodDist (oddZeros h) (sin θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 ^ (2 * h) * prodDist (oddZeros h) 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using hc.tendsto 0
  have h2 : Filter.Tendsto (fun θ => (sin (m * θ) / θ) / (sin (1 * θ) / θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((m : ℝ) / 1)) :=
    (tendsto_sin_mul_div m).div (tendsto_sin_mul_div 1) one_ne_zero
  rw [div_one] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hm0 : (0 : ℝ) < m := by positivity
  have hpi := pi_pos
  have hsmall : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), θ < π / (2 * m) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin] with θ hθ (hθ0 : 0 < θ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmθ : m * θ < π / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hθ
    linarith
  have hθm : θ ≤ m * θ := le_mul_of_one_le_left hθ0.le hm1
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsm : 0 < sin (m * θ) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h3 := abs_chebyshev_odd h (sin θ)
  rw [← hm, abs_chebyshev_sin, ← hm, abs_of_pos hsm, abs_of_pos hs] at h3
  rw [one_mul, div_div_div_cancel_right₀ hθ0.ne', div_eq_iff hs.ne', h3]
  ring

/-! ### The interlaced polynomial -/

/-- Roots `-ε`, the positive zeros of `T_{2h}`, and the negative zeros of `T_{2h+1}`. -/
noncomputable def mixed (h : ℕ) (ε : ℝ) : Finset ℝ :=
  insert (-ε) ((Finset.range h).image (evenZero h) ∪ (Finset.range h).image fun j => -oddZero h j)

lemma evenZero_lt_oddZero {h j : ℕ} (hj : j < h) : evenZero h j < oddZero h j := by
  have hpi := pi_pos
  have hj' : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
  have hh : (0 : ℝ) < h := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have h1 : (j + 1 / 2) * π / (2 * h) < (j + 1) * π / (2 * h + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (j + 1 / 2) * (2 * (h : ℝ) + 1) < (j + 1) * (2 * h) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hpi]
  refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ h1
  · have : (0 : ℝ) ≤ (j + 1 / 2) * π / (2 * h) := by positivity
    linarith
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

lemma oddZero_lt_evenZero_succ {h j : ℕ} (hj : j + 1 < h) : oddZero h j < evenZero h (j + 1) := by
  have hpi := pi_pos
  have hj' : (j : ℝ) + 2 ≤ h := by exact_mod_cast hj
  have hh : (0 : ℝ) < h := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have h1 : (j + 1) * π / (2 * h + 1) < ((j + 1 : ℕ) + 1 / 2) * π / (2 * h) := by
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (j + 1) * (2 * (h : ℝ)) < (j + 1 + 1 / 2) * (2 * h + 1) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hpi]
  refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ h1
  · have : (0 : ℝ) ≤ (j + 1) * π / (2 * h + 1) := by positivity
    linarith
  · push_cast
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

lemma evenZero_zero_ge {h : ℕ} (hh : 0 < h) : 1 / (2 * (h : ℝ)) ≤ evenZero h 0 := by
  have hpi := pi_pos
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 : (((0 : ℕ) : ℝ) + 1 / 2) * π / (2 * h) = π / (4 * h) := by
    push_cast
    field_simp
    ring
  have h2 : π / (4 * h) ≤ π / 2 := div_le_div_of_nonneg_left hpi.le two_pos (by linarith)
  have h3 := mul_le_sin (by positivity : (0 : ℝ) ≤ π / (4 * h)) h2
  rw [evenZero, h1]
  refine le_trans (le_of_eq ?_) h3
  field_simp
  ring

lemma mixed_facts {h : ℕ} {ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε' : ε < 1 / (2 * h)) :
    (-ε) ∉ (Finset.range h).image (evenZero h) ∪ (Finset.range h).image (fun j => -oddZero h j) ∧
    Disjoint ((Finset.range h).image (evenZero h))
      ((Finset.range h).image fun j => -oddZero h j) ∧
    (mixed h ε).card = 2 * h + 1 := by
  have he := evenZero_facts hh
  have ho := oddZero_facts h
  have hne : ∀ j < h, oddZero h j ≠ ε := by
    intro j hj e
    have h1 := evenZero_lt_oddZero hj
    have h2 : evenZero h 0 ≤ evenZero h j := by
      have hpi := pi_pos
      have hh' : (0 : ℝ) < h := by exact_mod_cast hh
      have hj' : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
      have h3 : (((0 : ℕ) : ℝ) + 1 / 2) * π / (2 * h) ≤ (j + 1 / 2) * π / (2 * h) := by
        push_cast
        gcongr
        positivity
      refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ h3
      · have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) + 1 / 2) * π / (2 * h) := by positivity
        linarith
      · rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
    linarith [evenZero_zero_ge hh]
  have h1 : (-ε) ∉ (Finset.range h).image (evenZero h) ∪
      (Finset.range h).image (fun j => -oddZero h j) := by
    rw [Finset.mem_union, not_or]
    constructor
    · intro hx
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hx
      linarith [he.2 j (Finset.mem_range.1 hj)]
    · intro hx
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hx
      exact hne j (Finset.mem_range.1 hj) (neg_inj.1 e)
  have h2 : Disjoint ((Finset.range h).image (evenZero h))
      ((Finset.range h).image fun j => -oddZero h j) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hb
    linarith [he.2 i (Finset.mem_range.1 hi), ho.2 j (Finset.mem_range.1 hj)]
  refine ⟨h1, h2, ?_⟩
  have i1 : Set.InjOn (evenZero h) (Finset.range h) := by
    rw [Finset.coe_range]
    exact he.1
  have i2 : Set.InjOn (fun j => -oddZero h j) (Finset.range h) := by
    rw [Finset.coe_range]
    exact fun a ha b hb e => ho.1 ha hb (neg_inj.1 e)
  rw [mixed, Finset.card_insert_of_notMem h1, Finset.card_union_of_disjoint h2,
    Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2, Finset.card_range]
  ring

lemma prodDist_mixed {h : ℕ} {ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε' : ε < 1 / (2 * h))
    (x : ℝ) : prodDist (mixed h ε) x =
      |x + ε| * ((∏ j ∈ Finset.range h, |x - evenZero h j|) *
        ∏ j ∈ Finset.range h, |x + oddZero h j|) := by
  have f := mixed_facts hh hε hε'
  have i1 : Set.InjOn (evenZero h) (Finset.range h) := by
    rw [Finset.coe_range]
    exact (evenZero_facts hh).1
  have i2 : Set.InjOn (fun j => -oddZero h j) (Finset.range h) := by
    rw [Finset.coe_range]
    exact fun a ha b hb e => (oddZero_facts h).1 ha hb (neg_inj.1 e)
  rw [prodDist, mixed, Finset.prod_insert f.1, Finset.prod_union f.2.1, Finset.prod_image i1,
    Finset.prod_image i2]
  simp only [sub_neg_eq_add]

lemma prodDist_symm_split {h : ℕ} {f : ℕ → ℝ} (hf : Set.InjOn f (Set.Iio h))
    (hpos : ∀ j < h, 0 < f j) (x : ℝ) :
    prodDist ((Finset.range h).image f ∪ (Finset.range h).image fun j => -f j) x =
      (∏ j ∈ Finset.range h, |x - f j|) * ∏ j ∈ Finset.range h, |x + f j| := by
  have i1 : Set.InjOn f (Finset.range h) := by rwa [Finset.coe_range]
  have i2 : Set.InjOn (fun j => -f j) (Finset.range h) := fun a ha b hb e =>
    i1 ha hb (neg_inj.1 e)
  have hd : Disjoint ((Finset.range h).image f) ((Finset.range h).image fun j => -f j) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hb
    linarith [hpos i (Finset.mem_range.1 hi), hpos j (Finset.mem_range.1 hj)]
  rw [prodDist, Finset.prod_union hd, Finset.prod_image i1, Finset.prod_image i2]
  simp only [sub_neg_eq_add]

lemma prod_ratio_le {h : ℕ} {x : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∀ k < h, ∏ j ∈ Finset.range (k + 1), (x + oddZero h j) / (x + evenZero h j) ≤
      (x + oddZero h k) / (x + evenZero h 0) := by
  have he := (evenZero_facts hh).2
  have ho := (oddZero_facts h).2
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' : k < h := by omega
    have h0 := he 0 hh
    have h1 := he (k + 1) hk
    have h2 := ho k hk'
    have h3 := ho (k + 1) hk
    have h4 := oddZero_lt_evenZero_succ hk
    have e1 : 0 < x + evenZero h 0 := by linarith
    have e2 : 0 < x + evenZero h (k + 1) := by linarith
    rw [Finset.prod_range_succ]
    refine (mul_le_mul_of_nonneg_right (ih hk')
      (div_nonneg (by linarith) e2.le)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos e1 e2) e1]
    have h5 : x + oddZero h k ≤ x + evenZero h (k + 1) := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5
      (mul_nonneg (by linarith : (0 : ℝ) ≤ x + oddZero h (k + 1)) e1.le)
    nlinarith

/-- The norm and the central value of the interlaced polynomial. -/
lemma mixed_bounds {h : ℕ} {ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε' : ε < 1 / (2 * h))
    (hεm : ε * (2 * h + 1 : ℕ) ≤ 1) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 2 ^ (2 * h) * prodDist (mixed h ε) x ≤ 4) ∧
      (2 ^ (2 * h) * prodDist (mixed h ε) 0) ^ 2 = 2 * (2 * h + 1 : ℕ) * ε ^ 2 := by
  have he := evenZero_facts hh
  have ho := oddZero_facts h
  have hTe : ∀ x : ℝ, |(Chebyshev.T ℝ (2 * h : ℕ)).eval x| =
      2 ^ (2 * h - 1) * ((∏ j ∈ Finset.range h, |x - evenZero h j|) *
        ∏ j ∈ Finset.range h, |x + evenZero h j|) := by
    intro x
    rw [abs_chebyshev_even hh, evenZeros, prodDist_symm_split he.1 he.2]
  have hTo : ∀ x : ℝ, |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval x| =
      2 ^ (2 * h) * (|x| * ((∏ j ∈ Finset.range h, |x - oddZero h j|) *
        ∏ j ∈ Finset.range h, |x + oddZero h j|)) := by
    intro x
    rw [abs_chebyshev_odd, oddZeros, prodDist_symm_split ho.1 ho.2]
  have h2 : (2 : ℝ) ^ (2 * h) = 2 * 2 ^ (2 * h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨fun x hx => ?_, ?_⟩
  swap
  · have h1 := hTe 0
    have h3 : |(Chebyshev.T ℝ (2 * h : ℕ)).eval 0| = 1 := by
      rw [← cos_pi_div_two, Chebyshev.T_real_cos]
      have : (((2 * h : ℕ) : ℤ) : ℝ) * (π / 2) = (h : ℤ) * π := by
        push_cast
        ring
      rw [this, abs_cos_int_mul_pi]
    have h4 := prodDist_oddZeros_zero h
    rw [oddZeros, prodDist_symm_split ho.1 ho.2] at h4
    simp only [zero_sub, zero_add, abs_neg] at h1 h4
    rw [h3] at h1
    have ea : ∀ j < h, |evenZero h j| = evenZero h j := fun j hj => abs_of_pos (he.2 j hj)
    have eb : ∀ j < h, |oddZero h j| = oddZero h j := fun j hj => abs_of_pos (ho.2 j hj)
    rw [prodDist_mixed hh hε hε']
    simp only [zero_sub, zero_add, abs_neg, abs_of_pos hε]
    set A := ∏ j ∈ Finset.range h, |evenZero h j|
    set B := ∏ j ∈ Finset.range h, |oddZero h j|
    have e : (2 ^ (2 * h) * (ε * (A * B))) ^ 2 =
        2 * ε ^ 2 * (2 ^ (2 * h - 1) * (A * A)) * (2 ^ (2 * h) * (B * B)) := by
      linear_combination (ε ^ 2 * A ^ 2 * B ^ 2 * 2 ^ (2 * h)) * h2
    rw [e, ← h1, h4]
    ring
  rw [prodDist_mixed hh hε hε']
  rcases lt_or_ge x 0 with hx0 | hx0
  · have h1 : ∏ j ∈ Finset.range h, |x - evenZero h j| ≤
        ∏ j ∈ Finset.range h, |x - oddZero h j| := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have h2 := evenZero_lt_oddZero hj
      have h3 := he.2 j hj
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    set Y := (∏ j ∈ Finset.range h, |x - oddZero h j|) *
      ∏ j ∈ Finset.range h, |x + oddZero h j| with hY
    have hY0 : 0 ≤ Y := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    have h2' : 2 ^ (2 * h) * (|x + ε| * ((∏ j ∈ Finset.range h, |x - evenZero h j|) *
        ∏ j ∈ Finset.range h, |x + oddZero h j|)) ≤ |x + ε| * (2 ^ (2 * h) * Y) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    refine h2'.trans ?_
    have h3 := hTo x
    rw [← hY] at h3
    have h4 : |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval x| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
    have h5 := abs_chebyshev_odd_le h hx
    have hax : 0 < |x| := abs_pos.2 hx0.ne
    have h6 : 2 ^ (2 * h) * Y ≤ (2 * h + 1 : ℕ) := by
      rw [h3, mul_left_comm, mul_comm ((2 * h + 1 : ℕ) : ℝ)] at h5
      exact le_of_mul_le_mul_left h5 hax
    have h7 : |x + ε| ≤ |x| + ε := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hε]
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (2 * h)) hY0)
    have h9 := mul_le_mul_of_nonneg_left h6 hε.le
    nlinarith
  · have h1 := prod_ratio_le hx0 hh (h - 1) (by omega)
    rw [show h - 1 + 1 = h by omega] at h1
    have ha : ∀ j ∈ Finset.range h, 0 < x + evenZero h j := fun j hj => by
      linarith [he.2 j (Finset.mem_range.1 hj)]
    have hb : ∀ j ∈ Finset.range h, |x + oddZero h j| =
        (x + oddZero h j) / (x + evenZero h j) * |x + evenZero h j| := by
      intro j hj
      have h2 := ha j hj
      have h3 := ho.2 j (Finset.mem_range.1 hj)
      rw [abs_of_pos h2, abs_of_pos (by linarith), div_mul_cancel₀ _ h2.ne']
    rw [Finset.prod_congr rfl hb, Finset.prod_mul_distrib]
    set Q := ∏ j ∈ Finset.range h, (x + oddZero h j) / (x + evenZero h j) with hQ
    set A := ∏ j ∈ Finset.range h, |x - evenZero h j|
    set B := ∏ j ∈ Finset.range h, |x + evenZero h j|
    have h2' : 2 ^ (2 * h - 1) * (A * B) ≤ 1 := by
      rw [← hTe]
      exact Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
    have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun j hj => by
      have := ho.2 j (Finset.mem_range.1 hj)
      exact div_nonneg (by linarith) (ha j hj).le
    have h3 : |x + ε| * Q ≤ 2 := by
      have hε0 : |x + ε| = x + ε := abs_of_pos (by linarith)
      have ha0 := evenZero_zero_ge hh
      have hbl : oddZero h (h - 1) ≤ 1 := sin_le_one _
      have ha1 := he.2 0 hh
      have e1 : 0 < x + evenZero h 0 := by linarith
      rw [hε0]
      refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ e1]
      have h4 := ho.2 (h - 1) (by omega)
      have h5 := mul_le_mul (show x + ε ≤ x + evenZero h 0 by linarith)
        (show x + oddZero h (h - 1) ≤ 2 by linarith [hx.2]) (by linarith) e1.le
      linarith
    have e : 2 ^ (2 * h) * (|x + ε| * (A * (Q * B))) =
        2 * (|x + ε| * Q) * (2 ^ (2 * h - 1) * (A * B)) := by
      rw [h2]
      ring
    rw [e]
    have := mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) h2'
      (mul_nonneg (by positivity) (mul_nonneg hA hB)) (by norm_num : (0 : ℝ) ≤ 2 * 2)
    linarith

/-! ### The inward shift -/

noncomputable def shift (m : ℕ) (u : ℝ) : ℝ := u - 8 / m * u * (1 - u ^ 2)

lemma shift_sub (m : ℕ) (x u : ℝ) :
    shift m x - shift m u = (x - u) * (1 - 8 / m + 8 / m * (x ^ 2 + x * u + u ^ 2)) := by
  unfold shift
  ring

lemma shift_factor {m : ℕ} (hm : 16 ≤ m) {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 - 8 / (m : ℝ) + 8 / m * (x ^ 2 + x * u + u ^ 2) ∧
      |shift m x - shift m u| ≤ (1 + 16 / m) * |x - u| := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : 8 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 two_pos]
    linarith
  have h80 : 0 ≤ 8 / (m : ℝ) := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hq : 0 ≤ x ^ 2 + x * u + u ^ 2 := by nlinarith [sq_nonneg (x + u)]
  have hq3 : x ^ 2 + x * u + u ^ 2 ≤ 3 := by nlinarith [sq_nonneg (x - u)]
  have h1 := mul_nonneg h80 hq
  have h2 := mul_le_mul_of_nonneg_left hq3 h80
  refine ⟨by linarith, ?_⟩
  rw [shift_sub, abs_mul, mul_comm, abs_of_pos (by linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have e : 16 / (m : ℝ) = 8 / m * 2 := by ring
  linarith

lemma shift_bounds {S : Finset ℝ} {m : ℕ} (hm : 16 ≤ m) (hS : Inside S) {A B : ℝ}
    (hA : ∀ x ∈ Set.Icc (-1 : ℝ) 1, prodDist S x ≤ A) (hB : B = prodDist S 0) :
    Set.InjOn (shift m) S ∧ Inside (S.image (shift m)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, prodDist (S.image (shift m)) y ≤ (1 + 16 / m) ^ S.card * A) ∧
      (1 - 8 / m) ^ S.card * B ≤ prodDist (S.image (shift m)) 0 := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : 8 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 two_pos]
    linarith
  have hI : ∀ s ∈ S, s ∈ Set.Icc (-1 : ℝ) 1 := fun s hs => ⟨(hS s hs).1.le, (hS s hs).2.le⟩
  have hinj : Set.InjOn (shift m) S := by
    intro a ha b hb e
    have h1 := (shift_factor hm (hI a ha) (hI b hb)).1
    have h2 := shift_sub m a b
    rw [e, sub_self] at h2
    rcases mul_eq_zero.1 h2.symm with h | h
    exacts [sub_eq_zero.1 h, absurd h h1.ne']
  have h1 : shift m 1 = 1 := by simp [shift]
  have h2 : shift m (-1) = -1 := by simp [shift]
  have h0 : shift m 0 = 0 := by simp [shift]
  have hp : ∀ y, prodDist (S.image (shift m)) y = ∏ s ∈ S, |y - shift m s| := fun y => by
    rw [prodDist, Finset.prod_image hinj]
  refine ⟨hinj, ?_, fun y hy => ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have hs' := hS s hs
    have mono : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, a < b →
        shift m a < shift m b := by
      intro a ha b hb hab
      have h3 := (shift_factor hm hb ha).1
      have h4 := shift_sub m b a
      have := mul_pos (sub_pos.2 hab) h3
      linarith
    constructor
    · rw [← h2]
      exact mono _ (by norm_num) _ (hI s hs) hs'.1
    · rw [← h1]
      exact mono _ (hI s hs) _ (by norm_num) hs'.2
  · have hc : ContinuousOn (shift m) (Set.Icc (-1) 1) := by
      unfold shift
      fun_prop
    have h3 := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
    rw [h1, h2] at h3
    obtain ⟨x, hx, rfl⟩ := h3 hy
    rw [hp]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun s hs => (shift_factor hm hx (hI s hs)).2) ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact mul_le_mul_of_nonneg_left (hA x hx) (by positivity)
  · rw [hp, hB, prodDist, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun s _ => mul_nonneg (by linarith) (abs_nonneg _)) fun s hs => ?_
    have h3 := shift_sub m s 0
    rw [h0, sub_zero, sub_zero] at h3
    rw [zero_sub, zero_sub, abs_neg, abs_neg, h3, abs_mul, mul_comm |s|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine le_trans ?_ (le_abs_self _)
    have h4 : 0 ≤ 8 / (m : ℝ) * (s ^ 2 + s * 0 + 0 ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [sq_nonneg s])
    linarith

/-! ### Composition with an odd Chebyshev polynomial -/

/-- `J` distinct preimages of `r ∈ (-1,1)` under `T_J`. -/
lemma exists_fiber {J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ F : Finset ℝ, F.card = J ∧ Inside F ∧ (∀ x ∈ F, (Chebyshev.T ℝ J).eval x = r) ∧
      ∀ x, |(Chebyshev.T ℝ J).eval x - r| = 2 ^ (J - 1) * prodDist F x := by
  have hpi := pi_pos
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  set α := arccos r with hα
  have hα0 : 0 < α := arccos_pos.2 hr.2
  have hαπ : α < π := arccos_lt_pi.2 hr.1
  have hcα : cos α = r := cos_arccos hr.1.le hr.2.le
  set β : ℕ → ℝ := fun k => if Even k then α else π - α with hβ
  have hβ0 : ∀ k, 0 < β k ∧ β k < π := by
    intro k
    simp only [hβ]
    split_ifs
    exacts [⟨hα0, hαπ⟩, ⟨by linarith, by linarith⟩]
  set ang : ℕ → ℝ := fun k => (k * π + β k) / J with hang
  have hang0 : ∀ k < J, ang k ∈ Set.Ioo 0 π := by
    intro k hk
    have h1 : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
    have h2 := (hβ0 k).1
    refine ⟨div_pos (by positivity) hJ', ?_⟩
    simp only [hang]
    rw [div_lt_iff₀ hJ']
    have := mul_le_mul_of_nonneg_right h1 hpi.le
    linarith [(hβ0 k).2]
  have hmono : ∀ i k : ℕ, i < k → ang i < ang k := by
    intro i k h
    have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h1 hpi.le
    exact div_lt_div_of_pos_right (by linarith [(hβ0 i).2, (hβ0 k).1]) hJ'
  set F := (Finset.range J).image fun k => cos (ang k) with hF
  have hinj : Set.InjOn (fun k => cos (ang k)) (Finset.range J) := by
    intro i hi k hk e
    rw [Finset.coe_range] at hi hk
    have h1 := hang0 i hi
    have h2 := hang0 k hk
    have := injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ e
    rcases lt_trichotomy i k with h | h | h
    exacts [absurd this (hmono i k h).ne, h, absurd this (hmono k i h).ne']
  have hcard : F.card = J := by rw [hF, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hval : ∀ x ∈ F, (Chebyshev.T ℝ J).eval x = r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx
    rw [Chebyshev.T_real_cos]
    have e : ((J : ℤ) : ℝ) * ang k = β k + (k : ℤ) * π := by
      simp only [hang, Int.cast_natCast]
      field_simp
      ring
    rw [e, cos_add_int_mul_pi, zpow_natCast]
    simp only [hβ]
    split_ifs with h
    · rw [h.neg_one_pow, one_mul, hcα]
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, cos_pi_sub, hcα]
      ring
  have hIn : Inside F := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have h1 := hang0 k (Finset.mem_range.1 hk)
    constructor
    · rw [← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi h1.1.le le_rfl h1.2
    · rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.2.le h1.1
  refine ⟨F, hcard, hIn, hval, fun x => ?_⟩
  set p : ℝ[X] := Chebyshev.T ℝ J - C r with hp
  have hdT : (Chebyshev.T ℝ J).natDegree = J := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hdeg : p.natDegree = J := by rw [hp, natDegree_sub_C, hdT]
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hle : F.val ≤ p.roots := by
    refine (Multiset.le_iff_subset F.nodup).2 fun y hy => ?_
    rw [mem_roots hp0, IsRoot.def, hp, eval_sub, eval_C, hval y hy, sub_self]
  have hroots : F.val = p.roots := by
    refine Multiset.eq_of_le_of_card_le hle ((card_roots' p).trans_eq ?_)
    rw [hdeg, ← Finset.card_def, hcard]
  have hlc : p.leadingCoeff = 2 ^ (J - 1) := by
    have h1 : (C r).degree < (Chebyshev.T ℝ J).degree := by
      rw [Chebyshev.degree_T, Int.natAbs_natCast]
      exact degree_C_le.trans_lt (by exact_mod_cast hJ)
    rw [hp, leadingCoeff_sub_of_degree_lt h1, Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    (by rw [← hroots, hdeg, ← Finset.card_def, hcard])
  rw [← hroots, hlc] at h
  have e : (Chebyshev.T ℝ J).eval x - r = p.eval x := by rw [hp, eval_sub, eval_C]
  rw [e, ← h, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (J - 1))]
  congr 1
  rw [prodDist, ← Finset.abs_prod, Finset.prod_eq_multiset_prod]
  congr 2
  exact Multiset.map_congr rfl fun s _ => by simp

lemma eval_chebyshev_sin {J : ℕ} (hJ : Odd J) (θ : ℝ) :
    (Chebyshev.T ℝ J).eval (sin θ) = (-1) ^ (J / 2) * sin (J * θ) := by
  obtain ⟨h, rfl⟩ := hJ
  have e2 : (2 * h + 1) / 2 = h := by omega
  rw [e2, ← cos_pi_div_two_sub, Chebyshev.T_real_cos]
  have e : (((2 * h + 1 : ℕ) : ℤ) : ℝ) * (π / 2 - θ) =
      (π / 2 - (2 * h + 1 : ℕ) * θ) + (h : ℤ) * π := by
    push_cast
    ring
  rw [e, cos_add_int_mul_pi, cos_pi_div_two_sub, zpow_natCast]

/-- The preimages of a whole set of roots. -/
lemma compose_chebyshev {S : Finset ℝ} {J : ℕ} (hJ : Odd J) (hS : Inside S) {c : ℝ}
    (hg : Good S c) : ∃ G : Finset ℝ, G.card = J * S.card ∧ Inside G ∧ Good G c ∧
      ∀ r ∈ S, ∃ x ∈ G, (Chebyshev.T ℝ J).eval x = r ∧ arcsin |x| = arcsin |r| / J := by
  have hJ0 : 0 < J := hJ.pos
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hpi := pi_pos
  have hfib : ∀ r : ℝ, ∃ F : Finset ℝ, r ∈ S → F.card = J ∧ Inside F ∧
      (∀ x ∈ F, (Chebyshev.T ℝ J).eval x = r) ∧
      ∀ x, |(Chebyshev.T ℝ J).eval x - r| = 2 ^ (J - 1) * prodDist F x := by
    intro r
    by_cases hr : r ∈ S
    · obtain ⟨F, h⟩ := exists_fiber hJ0 (hS r hr)
      exact ⟨F, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hr⟩
  choose F hF using hfib
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) F := by
    intro a ha b hb hab
    refine Finset.disjoint_left.2 fun x hxa hxb => hab ?_
    rw [← (hF a ha).2.2.1 x hxa, (hF b hb).2.2.1 x hxb]
  have hprod : ∀ x, prodDist S ((Chebyshev.T ℝ J).eval x) =
      (2 ^ (J - 1)) ^ S.card * prodDist (S.biUnion F) x := by
    intro x
    rw [prodDist, prodDist, Finset.prod_biUnion hdisj, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r hr => (hF r hr).2.2.2 x
  refine ⟨S.biUnion F, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun r hr => (hF r hr).1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.1 hx
    exact (hF r hr).2.1 x hx
  · intro x hx
    have h0 : (Chebyshev.T ℝ J).eval 0 = 0 := by
      have := eval_chebyshev_sin hJ 0
      simpa using this
    have h1 : |(Chebyshev.T ℝ J).eval x| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
    have h2 := hg _ (abs_le.1 h1)
    have h3 := hprod 0
    rw [h0] at h3
    rw [hprod x, h3, mul_left_comm] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  · intro r hr
    have hr' := hS r hr
    set σ : ℝ := (-1) ^ (J / 2) with hσ
    have hσ1 : σ = 1 ∨ σ = -1 := neg_one_pow_eq_or ℝ _
    set φ := arcsin (σ * r) with hφ
    have hσr : -1 ≤ σ * r ∧ σ * r ≤ 1 := by
      rcases hσ1 with h | h <;> rw [h]
      · exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
      · exact ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    set x := sin (φ / J) with hx
    have hval : (Chebyshev.T ℝ J).eval x = r := by
      rw [hx, eval_chebyshev_sin hJ, mul_div_cancel₀ _ hJ'.ne', hφ, sin_arcsin hσr.1 hσr.2, ← hσ]
      rcases hσ1 with h | h <;> rw [h] <;> ring
    refine ⟨x, ?_, hval, ?_⟩
    · have h1 := (hF r hr).2.2.2 x
      rw [hval, sub_self, abs_zero] at h1
      have h2 : prodDist (F r) x = 0 := by
        have h3 : (0 : ℝ) < 2 ^ (J - 1) := by positivity
        exact (mul_eq_zero.1 h1.symm).resolve_left h3.ne'
      obtain ⟨y, hy, hy0⟩ := Finset.prod_eq_zero_iff.1 h2
      rw [abs_eq_zero, sub_eq_zero] at hy0
      exact Finset.mem_biUnion.2 ⟨r, hr, hy0 ▸ hy⟩
    · have hφ1 : |φ| = arcsin |r| := by
        have h1 : |σ * r| = |r| := by
          rcases hσ1 with h | h <;> rw [h] <;> simp
        rw [← h1, hφ]
        rcases le_total 0 (σ * r) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.2 h)]
        · rw [abs_of_nonpos h, abs_of_nonpos (arcsin_nonpos.2 h), arcsin_neg]
      have h2 : |φ| / J ≤ π / 2 := by
        refine le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast hJ0)) ?_
        rw [hφ1]
        exact arcsin_le_pi_div_two _
      have h3 : 0 ≤ |φ| / J := by positivity
      have h4 : |x| = sin (|φ| / J) := by
        have h5 : |φ / J| = |φ| / J := by rw [abs_div, Nat.abs_cast]
        rw [hx, ← h5]
        rcases le_total 0 (φ / J) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by
            have := (le_abs_self (φ / J)).trans (h5.le.trans h2)
            linarith))]
        · have h6 : -(φ / J) ≤ π / 2 := (neg_le_abs _).trans (h5.le.trans h2)
          rw [abs_of_nonpos h, sin_neg, abs_of_nonpos]
          have := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith)
          rw [sin_neg] at this
          linarith
      rw [h4, arcsin_sin (by linarith) h2, hφ1]

/-! ### The example -/

lemma arcsin_mul_le {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    arcsin (c * u) ≤ c * arcsin u := by
  have hpi := pi_pos
  set θ := arcsin u with hθ
  have h0 : 0 ≤ θ := arcsin_nonneg.2 hu0
  have h1 : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have h2 := strictConcaveOn_sin_Icc.concaveOn.2 (show θ ∈ Set.Icc 0 π from ⟨h0, by linarith⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hpi.le⟩) hc0 (sub_nonneg.2 hc1) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at h2
  rw [hθ, sin_arcsin (by linarith) hu1] at h2
  rw [← hθ] at h2
  have h3 : c * θ ≤ θ := mul_le_of_le_one_left h0 hc1
  have h4 := monotone_arcsin h2
  rwa [arcsin_sin (by linarith [mul_nonneg hc0 h0]) (h3.trans h1)] at h4

lemma arcsin_abs_shift_le {m : ℕ} (hm : 16 ≤ m) {u : ℝ} (hu : u ^ 2 ≤ 1 / 2) :
    arcsin |shift m u| ≤ (1 - 4 / m) * arcsin |u| := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : 8 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 two_pos]
    linarith
  have h80 : 0 ≤ 8 / (m : ℝ) := by positivity
  have h4 : 0 ≤ 4 / (m : ℝ) := by positivity
  have e4 : 4 / (m : ℝ) = 8 / m / 2 := by ring
  have hu1 : |u| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h1 : |shift m u| = |u| * (1 - 8 / m * (1 - u ^ 2)) := by
    have e : shift m u = u * (1 - 8 / m * (1 - u ^ 2)) := by
      unfold shift
      ring
    have : 8 / (m : ℝ) * (1 - u ^ 2) ≤ 1 / 2 * 1 :=
      mul_le_mul h8 (by linarith [sq_nonneg u]) (by linarith) (by norm_num)
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 1 - 8 / (m : ℝ) * (1 - u ^ 2) by linarith)]
  have h2 : |shift m u| ≤ (1 - 4 / m) * |u| := by
    rw [h1, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - u ^ 2 by linarith) h80
    linarith
  exact (monotone_arcsin h2).trans
    (arcsin_mul_le (by linarith) (by linarith) (abs_nonneg _) hu1)

lemma one_sub_pow_ge {m : ℕ} (hm : 16 ≤ m) : exp (-16) ≤ (1 - 8 / (m : ℝ)) ^ m := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : 8 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 two_pos]
    linarith
  have h80 : 0 ≤ 8 / (m : ℝ) := by positivity
  set t := 8 / (m : ℝ) with ht
  have h1 : exp (-(2 * t)) ≤ 1 - t := by
    rw [exp_neg]
    refine inv_le_of_inv_le₀ (by linarith) ?_
    refine le_trans ?_ (add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have := mul_nonneg h80 (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
    nlinarith
  have h2 := pow_le_pow_left₀ (exp_pos _).le h1 m
  rw [← exp_nat_mul] at h2
  have e : (m : ℝ) * -(2 * t) = -16 := by
    rw [ht]
    field_simp
    ring
  rwa [e] at h2

set_option maxHeartbeats 2000000 in
/-- **At the Chebyshev density** the central value is at least of order `R^{-1/2}`. -/
theorem example_critical {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 10 ≤ R → ∀ n : ℕ, 10 * R + 2 ≤ n →
      Example n (2 / π) t₁ ⌈2 / π * R⌉₊ (c / sqrt R) := by
  have hpi := pi_pos
  set μ := min t₁ 1 with hμ
  have hμ0 : 0 < μ := lt_min ht₁ one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  refine ⟨exp (-32) * μ / 250, by positivity, fun R hR n hn => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  set x : ℝ := n / (10 * R + 2) with hx
  have hx1 : 1 ≤ x := by rwa [hx, one_le_div (by linarith)]
  set q := ⌊x⌋₊ with hq
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast hx1)
  have hqx : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxq : x < q + 1 := Nat.lt_floor_add_one _
  obtain ⟨J, hJo, hJx, hxJ⟩ : ∃ J : ℕ, Odd J ∧ (J : ℝ) ≤ x ∧ x < J + 2 := by
    rcases Nat.even_or_odd q with h | h
    swap
    · exact ⟨q, h, hqx, by linarith⟩
    have h2 : 2 ≤ q := by
      obtain ⟨k, hk⟩ := h
      omega
    refine ⟨q - 1, ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨k - 1, by omega⟩
    · rw [Nat.cast_sub hq1]
      push_cast
      linarith
    · rw [Nat.cast_sub hq1]
      push_cast
      linarith
  have hJ0 : 0 < J := hJo.pos
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ0
  set q' := n / J with hq'
  have hdiv1 : q' * J ≤ n := Nat.div_mul_le_self _ _
  have hdiv2 : n < (q' + 1) * J := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ n hJ0
  have hnJ : (J : ℝ) * (10 * R + 2) ≤ n := by
    rw [hx, le_div_iff₀ (by linarith)] at hJx
    exact hJx
  have hnJ2 : (n : ℝ) < (J + 2) * (10 * R + 2) := by
    rw [hx, div_lt_iff₀ (by linarith)] at hxJ
    exact hxJ
  have hq'R : 10 * R + 2 < q' + 1 := by
    have h1 : (n : ℝ) < (q' + 1) * J := by exact_mod_cast hdiv2
    have h2 := hnJ.trans_lt h1
    rw [mul_comm] at h2
    exact lt_of_mul_lt_mul_right h2 hJ'.le
  have hq'102 : 102 ≤ q' := by
    have : (102 : ℝ) < q' + 1 := by linarith
    have : (102 : ℕ) < q' + 1 := by exact_mod_cast this
    omega
  obtain ⟨h, hmq, hqm⟩ : ∃ h : ℕ, 2 * h + 1 ≤ q' ∧ q' ≤ 2 * h + 2 :=
    ⟨(q' - 1) / 2, by omega, by omega⟩
  set m := 2 * h + 1 with hm
  have hmq' : (m : ℝ) ≤ q' := by exact_mod_cast hmq
  have hqm' : (q' : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : q' ≤ m + 1)
  have hmR : 10 * R < m := by linarith
  have hm101 : 101 ≤ m := by omega
  have hm16 : 16 ≤ m := by omega
  have hh0 : 0 < h := by omega
  have hmr : (101 : ℝ) ≤ m := by exact_mod_cast hm101
  have hmh : (m : ℝ) = 2 * h + 1 := by
    rw [hm]
    push_cast
    ring
  have hmJ : m * J ≤ n := le_trans (Nat.mul_le_mul_right _ hmq) hdiv1
  have hnm : (n : ℝ) < (m + 2) * J := by
    have h1 : (n : ℝ) < (q' + 1) * J := by exact_mod_cast hdiv2
    refine h1.trans_le (mul_le_mul_of_nonneg_right (by linarith) hJ'.le)
  have hm36 : (m : ℝ) ≤ 36 * R := by
    have h1 : (q' : ℝ) * J ≤ n := by exact_mod_cast hdiv1
    have h2 : (m : ℝ) * J ≤ n := (mul_le_mul_of_nonneg_right hmq' hJ'.le).trans h1
    have h3 := h2.trans_lt hnJ2
    have h4 : ((J : ℝ) + 2) * (10 * R + 2) ≤ (36 * R) * J := by
      have h5 := mul_le_mul_of_nonneg_right hJ1 (by linarith : (0 : ℝ) ≤ 26 * R - 2)
      nlinarith
    exact (lt_of_mul_lt_mul_right (h3.trans_le h4) hJ'.le).le
  set ε := μ / (4 * m) with hε
  have hε0 : 0 < ε := by positivity
  have hεh : ε < 1 / (2 * h) := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh0
    rw [hε, div_lt_div_iff₀ (by positivity) (by positivity), hmh]
    have := mul_le_mul_of_nonneg_right hμ1 (by positivity : (0 : ℝ) ≤ 2 * h)
    linarith
  have hεm : ε * (2 * h + 1 : ℕ) ≤ 1 := by
    rw [← hm, hε]
    have e : μ / (4 * m) * m = μ / 4 := by field_simp
    rw [e]
    linarith
  set S := mixed h ε with hS
  have hScard : S.card = m := (mixed_facts hh0 hε0 hεh).2.2
  have hSin : Inside S := by
    intro y hy
    have hε1 : ε < 1 := by
      have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh0
      refine hεh.trans_le ?_
      rw [div_le_one (by positivity)]
      linarith
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨by linarith, by linarith⟩
    have hb : ∀ j < h, oddZero h j < 1 := by
      intro j hj
      have h1 : (j + 1) * π / (2 * h + 1) < π / 2 := by
        have hj' : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith
      have h2 := sin_lt_sin_of_lt_of_le_pi_div_two (x := (j + 1) * π / (2 * h + 1)) (by
        have : (0 : ℝ) ≤ (j + 1) * π / (2 * h + 1) := by positivity
        linarith) le_rfl h1
      rwa [sin_pi_div_two] at h2
    rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy <;>
      have hj := Finset.mem_range.1 hj
    · have h1 := (evenZero_facts hh0).2 j hj
      exact ⟨by linarith, (evenZero_lt_oddZero hj).trans (hb j hj)⟩
    · have h1 := (oddZero_facts h).2 j hj
      exact ⟨by linarith [hb j hj], by linarith⟩
  obtain ⟨hbig, hcentre⟩ := mixed_bounds hh0 hε0 hεh hεm
  rw [← hS] at hbig hcentre
  have h2h : (0 : ℝ) < 2 ^ (2 * h) := by positivity
  have hbig' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, prodDist S y ≤ 4 / 2 ^ (2 * h) := by
    intro y hy
    rw [le_div_iff₀' h2h]
    exact hbig y hy
  obtain ⟨hinj, hTin, hTbig, hT0⟩ := shift_bounds hm16 hSin hbig' rfl
  set T := S.image (shift m) with hT
  have hTcard : T.card = m := by rw [hT, Finset.card_image_of_injOn hinj, hScard]
  set c₀ : ℝ := exp (-32) * μ / 250 / sqrt R with hc₀
  have hTgood : Good T (3 * c₀) := by
    intro y hy
    have h1 := hTbig y hy
    rw [hScard] at h1 hT0
    have h16 : (1 + 16 / (m : ℝ)) ^ m ≤ exp 16 := by
      have h2 : 1 + 16 / (m : ℝ) ≤ exp (16 / m) := by
        rw [add_comm]
        exact add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) h2 m).trans_eq ?_
      rw [← exp_nat_mul, mul_div_cancel₀]
      exact_mod_cast (by omega : m ≠ 0)
    have h3 := one_sub_pow_ge hm16
    have hV : ε * sqrt (2 * m) ≤ 2 ^ (2 * h) * prodDist S 0 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg h2h.le (prodDist_nonneg _ _))
      rw [mul_pow, sq_sqrt (by positivity), hcentre, ← hm]
      exact le_of_eq (by ring)
    have hV2 : 12 * μ / 250 / sqrt R ≤ ε * sqrt (2 * m) := by
      have hsm : 0 < sqrt (m : ℝ) := sqrt_pos.2 (by linarith)
      have hsR : 0 < sqrt R := sqrt_pos.2 hR0
      have h4 : sqrt (m : ℝ) ≤ 6 * sqrt R := by
        have h5 : sqrt (36 * R) = 6 * sqrt R := by
          rw [sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
            sqrt_sq (by norm_num)]
        rw [← h5]
        exact sqrt_le_sqrt hm36
      have h6 : (7 : ℝ) / 5 ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
      have h7 : ε * sqrt (2 * m) = μ * sqrt 2 / (4 * sqrt m) := by
        have h8 := mul_self_sqrt (show (0 : ℝ) ≤ m by linarith)
        rw [sqrt_mul (by norm_num), hε, div_mul_eq_mul_div,
          div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (4 * μ * sqrt 2) * h8
      rw [h7, div_le_div_iff₀ hsR (by positivity)]
      have h9 : 12 * μ / 250 * (4 * sqrt m) ≤ 12 * μ / 250 * (4 * (6 * sqrt R)) := by
        gcongr
      have h10 : μ * (7 / 5) * sqrt R ≤ μ * sqrt 2 * sqrt R := by gcongr
      have h11 : 0 ≤ μ * sqrt R := by positivity
      nlinarith
    have h4 : (4 : ℝ) / 2 ^ (2 * h) * ((1 + 16 / (m : ℝ)) ^ m) * (3 * c₀) ≤
        (1 - 8 / (m : ℝ)) ^ m * prodDist S 0 := by
      have h5 : exp (-16) * (12 * μ / 250 / sqrt R / 2 ^ (2 * h)) ≤
          (1 - 8 / (m : ℝ)) ^ m * prodDist S 0 := by
        refine mul_le_mul h3 ?_ (by positivity) ((exp_pos _).le.trans h3)
        rw [div_le_iff₀' h2h]
        exact hV2.trans hV
      refine le_trans ?_ h5
      have h6 : (1 + 16 / (m : ℝ)) ^ m * exp (-32) ≤ exp (-16) := by
        have h7 := mul_le_mul_of_nonneg_right h16 (exp_pos (-32)).le
        rw [← exp_add] at h7
        norm_num at h7 ⊢
        exact h7
      have h8 : 0 ≤ 12 * μ / 250 / sqrt R / 2 ^ (2 * h) := by positivity
      have h9 := mul_le_mul_of_nonneg_right h6 h8
      refine le_trans (le_of_eq ?_) h9
      rw [hc₀]
      ring
    have hc₀0 : 0 ≤ 3 * c₀ := by positivity
    calc 3 * c₀ * prodDist T y ≤ 3 * c₀ * ((1 + 16 / (m : ℝ)) ^ m * (4 / 2 ^ (2 * h))) :=
          mul_le_mul_of_nonneg_left h1 hc₀0
      _ = 4 / 2 ^ (2 * h) * ((1 + 16 / (m : ℝ)) ^ m) * (3 * c₀) := by ring
      _ ≤ _ := h4
      _ ≤ prodDist T 0 := hT0
  obtain ⟨G, hGcard, hGin, hGgood, hGpre⟩ := compose_chebyshev hJo hTin hTgood
  set K := ⌈2 / π * R⌉₊ with hK
  have hKR : (K : ℝ) ≤ 2 / π * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2pi : 2 / π ≤ 1 := by
    rw [div_le_one hpi]
    exact two_le_pi
  have hKR' : (K : ℝ) ≤ R + 1 := by
    have := mul_le_mul_of_nonneg_right h2pi hR0.le
    linarith
  have hKh : K ≤ h := by
    have h1 : (K : ℝ) ≤ h := by linarith
    exact_mod_cast h1
  set base : ℕ → ℝ := fun k =>
    if k = 0 then -ε else if Even k then -oddZero h (k / 2 - 1) else evenZero h (k / 2) with hbase
  have hbmem : ∀ k < K, base k ∈ S := by
    intro k hk
    simp only [hbase]
    split_ifs with h0 he
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨k / 2 - 1, Finset.mem_range.2 (by omega), rfl⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨k / 2, Finset.mem_range.2 (by omega), rfl⟩))
  have hbinj : Set.InjOn base (Set.Iio K) := by
    intro i hi j hj e
    have hi' : i < K := hi
    have hj' : j < K := hj
    have he := evenZero_facts hh0
    have ho := oddZero_facts h
    have fε := (mixed_facts hh0 hε0 hεh).1
    have aux : ∀ k < K, k ≠ 0 → base k ∈ (Finset.range h).image (evenZero h) ∪
        (Finset.range h).image (fun j => -oddZero h j) := by
      intro k hk h0
      simp only [hbase, h0, ite_false]
      split_ifs with he'
      · obtain ⟨a, ha⟩ := he'
        exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨k / 2 - 1, Finset.mem_range.2 (by omega), rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.2
          ⟨k / 2, Finset.mem_range.2 (by omega), rfl⟩)
    have hz : base 0 = -ε := by simp only [hbase, ite_true]
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · rw [hi0, hj0]
      have h1 := aux j hj' hj0
      rw [← e, hi0, hz] at h1
      exact absurd h1 fε
    by_cases hj0 : j = 0
    · have h1 := aux i hi' hi0
      rw [e, hj0, hz] at h1
      exact absurd h1 fε
    simp only [hbase, hi0, hj0, ite_false] at e
    split_ifs at e with a b b
    · rw [neg_inj] at e
      obtain ⟨a', ha'⟩ := a
      obtain ⟨b', hb'⟩ := b
      have := ho.1 (show i / 2 - 1 < h by omega) (show j / 2 - 1 < h by omega) e
      omega
    · have h1 := ho.2 (i / 2 - 1) (by omega)
      have h2 := he.2 (j / 2) (by omega)
      linarith
    · have h1 := ho.2 (j / 2 - 1) (by omega)
      have h2 := he.2 (i / 2) (by omega)
      linarith
    · have := he.1 (show i / 2 < h by omega) (show j / 2 < h by omega) e
      rw [Nat.not_even_iff_odd] at a b
      obtain ⟨a', ha'⟩ := a
      obtain ⟨b', hb'⟩ := b
      omega
  have hbarc : ∀ k < K, k ≠ 0 → arcsin |base k| ≤ k * π / 2 / (m - 1) := by
    intro k hk h0
    have hm1 : (m : ℝ) - 1 = 2 * h := by linarith
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh0
    have hkh : k < h := hk.trans_le hKh
    simp only [hbase, h0, ite_false]
    split_ifs with he
    · rw [abs_neg, abs_of_pos ((oddZero_facts h).2 _ (by omega))]
      obtain ⟨a, ha⟩ := he
      have e1 : ((k / 2 - 1 : ℕ) : ℝ) + 1 = k / 2 := by
        have h1 : k / 2 - 1 + 1 = a := by omega
        have h2 : (k : ℝ) = 2 * a := by exact_mod_cast (by omega : k = 2 * a)
        have h3 : (((k / 2 - 1) + 1 : ℕ) : ℝ) = a := by exact_mod_cast h1
        push_cast at h3
        rw [h3, h2]
        ring
      have e2 : arcsin (oddZero h (k / 2 - 1)) = k / 2 * π / (2 * h + 1) := by
        rw [oddZero, e1]
        refine arcsin_sin ?_ ?_
        · have : (0 : ℝ) ≤ k / 2 * π / (2 * h + 1) := by positivity
          linarith
        · have h1 : (k : ℝ) ≤ h := by exact_mod_cast hkh.le
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
      rw [e2, hm1, show (k : ℝ) * π / 2 = k / 2 * π by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · rw [abs_of_pos ((evenZero_facts hh0).2 _ (by omega))]
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨a, ha⟩ := he
      have e1 : ((k / 2 : ℕ) : ℝ) + 1 / 2 = k / 2 := by
        have h1 : k / 2 = a := by omega
        have h2 : (k : ℝ) = 2 * a + 1 := by exact_mod_cast ha
        rw [h1, h2]
        ring
      have e2 : arcsin (evenZero h (k / 2)) = k / 2 * π / (2 * h) := by
        rw [evenZero, e1]
        refine arcsin_sin ?_ ?_
        · have : (0 : ℝ) ≤ k / 2 * π / (2 * h) := by positivity
          linarith
        · have h1 : (k : ℝ) ≤ h := by exact_mod_cast hkh.le
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
      rw [e2, hm1]
      exact le_of_eq (by ring)
  have hbsq : ∀ k < K, base k ^ 2 ≤ 1 / 2 := by
    intro k hk
    have hb1 : |base k| ≤ 1 := by
      have := hSin _ (hbmem k hk)
      exact abs_le.2 ⟨this.1.le, this.2.le⟩
    have h1 : |base k| ≤ 1 / 2 := by
      by_cases h0 : k = 0
      · have hz : base k = -ε := by simp only [hbase, h0, ite_true]
        rw [hz, abs_neg, abs_of_pos hε0, hε, div_le_iff₀ (by positivity)]
        linarith
      have h2 := hbarc k hk h0
      have h3 : (k : ℝ) * π / 2 / (m - 1) ≤ 1 / 2 := by
        have hkR : (k : ℝ) ≤ R := by
          have h4 : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_right h2pi hR0.le
          linarith
        rw [div_le_iff₀ (by linarith)]
        have h5 := mul_le_mul hkR pi_le_four hpi.le hR0.le
        linarith
      have h6 := h2.trans h3
      have h7 := sin_le_sin_of_le_of_le_pi_div_two
        (le_trans (by linarith) (arcsin_nonneg.2 (abs_nonneg (base k))))
        (by linarith [two_le_pi]) h6
      rw [sin_arcsin (le_trans (by norm_num) (abs_nonneg _)) hb1] at h7
      exact h7.trans (sin_le (by norm_num))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith
  have hpre : ∀ k : ℕ, ∃ y : ℝ, k < K → y ∈ G ∧ (Chebyshev.T ℝ J).eval y = shift m (base k) ∧
      arcsin |y| = arcsin |shift m (base k)| / J := by
    intro k
    by_cases hk : k < K
    · obtain ⟨y, hy⟩ := hGpre _ (Finset.mem_image.2 ⟨base k, hbmem k hk, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose ρ hρ using hpre
  have hnJm : (n : ℝ) / J < m + 2 := by rwa [div_lt_iff₀ hJ']
  have hρbound : ∀ k < K, ∀ B : ℝ, 0 ≤ B → arcsin |base k| ≤ B →
      (n : ℝ) * arcsin |ρ k| ≤ (m + 2) * ((1 - 4 / m) * B) := by
    intro k hk B hB0 hB
    have h1 := arcsin_abs_shift_le hm16 (hbsq k hk)
    have h4 : 0 ≤ 1 - 4 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hB h4)
    rw [(hρ k hk).2.2]
    have h3 : (n : ℝ) * (arcsin |shift m (base k)| / J) = n / J * arcsin |shift m (base k)| := by
      ring
    rw [h3]
    exact mul_le_mul hnJm.le h2 (arcsin_nonneg.2 (abs_nonneg _)) (by positivity)
  have hladder : Ladder G n (2 / π) t₁ K := by
    refine ⟨ρ, fun i hi j hj e => ?_, fun k hk => (hρ k hk).1, fun h0 => ?_, fun k hk1 hk => ?_⟩
    · have hi' : i < K := hi
      have hj' : j < K := hj
      have h1 : shift m (base i) = shift m (base j) := by
        rw [← (hρ i hi').2.1, ← (hρ j hj').2.1, e]
      exact hbinj hi hj (hinj (hbmem i hi') (hbmem j hj') h1)
    · have hz : base 0 = -ε := by simp only [hbase, ite_true]
      have h1 : arcsin |base 0| ≤ 2 * ε := by
        rw [hz, abs_neg, abs_of_pos hε0]
        have hε2 : ε ≤ 1 / 2 := by
          rw [hε, div_le_iff₀ (by positivity)]
          linarith
        have h2 := mul_le_sin (arcsin_nonneg.2 hε0.le) (arcsin_le_pi_div_two ε)
        rw [sin_arcsin (by linarith) (by linarith)] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ π / 2)
        have e : π / 2 * (2 / π * arcsin ε) = arcsin ε := by field_simp
        rw [e] at h3
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
        linarith [pi_le_four]
      refine lt_of_le_of_lt (hρbound 0 h0 _ (by positivity) h1) ?_
      have h2 : (m + 2 : ℝ) * (1 - 4 / m) < m := by
        have e : (m + 2 : ℝ) * (1 - 4 / m) = m - 2 - 8 / m := by
          field_simp
          ring
        have : 0 ≤ 8 / (m : ℝ) := by positivity
        linarith
      have h3 : (m : ℝ) * (2 * ε) = μ / 2 := by
        rw [hε]
        field_simp
        ring
      rw [← mul_assoc]
      refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
      rw [h3]
      linarith [min_le_left t₁ 1]
    · have hk0 : k ≠ 0 := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hm1 : (0 : ℝ) < m - 1 := by linarith
      refine lt_of_le_of_lt (hρbound k hk _ (by positivity) (hbarc k hk hk0)) ?_
      have e : (k : ℝ) / (2 / π) = k * π / 2 := by
        field_simp
      rw [e]
      have h1 : (m + 2 : ℝ) * (1 - 4 / m) / (m - 1) < 1 := by
        rw [div_lt_one hm1]
        have e2 : (m + 2 : ℝ) * (1 - 4 / m) = m - 2 - 8 / m := by
          field_simp
          ring
        have : 0 ≤ 8 / (m : ℝ) := by positivity
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < k * π / 2 by positivity)
      rw [mul_one] at h2
      refine lt_of_eq_of_lt ?_ h2
      ring
  have hGn : G.card ≤ n := by
    rw [hGcard, hTcard, mul_comm]
    exact hmJ
  have := example_of_le (n := n) hGn hGin hladder hGgood
  rwa [show 3 * c₀ / 3 = c₀ by ring] at this

end ErdosSymmetricRootCounts
