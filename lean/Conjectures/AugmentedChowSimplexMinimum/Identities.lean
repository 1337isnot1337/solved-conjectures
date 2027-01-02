import Conjectures.AugmentedChowSimplexMinimum.Words

/-!
# Lemma 1 for words, Lemma 2 and Corollary 2
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W

set_option linter.unusedSectionVars false

/-! ### Lemma 1 -/

/-- The coefficient functional that is `1` on powers of `c` and `0` on words containing `d`. -/
def eps : W → ℝ
  | one => 1
  | c w => eps w
  | d _ => 0

@[simp] lemma eps_one : eps one = 1 := rfl
@[simp] lemma eps_c (w : W) : eps (c w) = eps w := rfl
@[simp] lemma eps_d (w : W) : eps (d w) = 0 := rfl

/-- The polynomial `h(w)` from the proof of Lemma 1. -/
noncomputable def hw (w : W) : ℝ[X] :=
  eps w • (X - 1) ^ w.deg + cop (fun u v => eps v • (gam u * (X - 1) ^ v.deg)) w

lemma hw_c (u : W) : hw (c u) = (X - 1) * hw u + 2 * gam u := by
  have h := cop_map (LinearMap.mulLeft ℝ (X - 1 : ℝ[X]))
    (fun u v => eps v • (gam u * (X - 1) ^ v.deg)) u
  simp only [LinearMap.mulLeft_apply] at h
  have h2 : cop (fun x y => eps (c y) • (gam x * (X - 1) ^ (c y).deg)) u =
      (X - 1) * cop (fun u v => eps v • (gam u * (X - 1) ^ v.deg)) u := by
    rw [← h]
    refine cop_congr _ fun x y _ => ?_
    simp only [eps_c, deg_c, pow_succ, smul_eq_C_mul]; ring
  rw [hw, hw, cop_c, h2]
  generalize cop (fun u v => eps v • (gam u * (X - 1) ^ v.deg)) u = z
  simp only [eps_c, eps_one, deg_c, deg_one, pow_succ, pow_zero, smul_eq_C_mul, map_ofNat, map_one]
  ring

lemma hw_d (u : W) : hw (d u) = gam (d u) := by
  have h2 : cop (fun x y => eps (d y) • (gam x * (X - 1) ^ (d y).deg)) u = 0 := by
    simp only [eps_d, zero_smul, cop_zero]
  rw [hw, cop_d, h2]
  simp only [gam_c, eps_c, eps_d, eps_one, deg_c, deg_one, pow_succ, pow_zero,
    smul_eq_C_mul, map_zero, map_one]
  ring

/-- Equation (1.2). -/
theorem one_sub_X_mul_hw (w : W) : (1 - X) * hw w = gam w - hgam w := by
  induction w with
  | one => simp [hw, hgam, hat, reflect_one]
  | c u ih =>
    rw [hw_c, hgam_c, gam_c]
    linear_combination (X - 1) * ih
  | d u ih => rw [hw_d, hgam_d]; ring

/-! ### Lemma 2 -/

/-- The polynomial `ℓ_f = ∑ f_j (t ^ j + ⋯ + t ^ (p - j))`. -/
noncomputable def ellf (p : ℕ) (f : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p + 1), C (∑ j ∈ Finset.range (min i (p - i) + 1), f.coeff j) * X ^ i

lemma coeff_ellf (p : ℕ) (f : ℝ[X]) (i : ℕ) : (ellf p f).coeff i =
    if i ≤ p then ∑ j ∈ Finset.range (min i (p - i) + 1), f.coeff j else 0 := by
  simp only [ellf, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (p + 1)) i]
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | omega

lemma natDegree_ellf (p : ℕ) (f : ℝ[X]) : (ellf p f).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun i hi => by rw [coeff_ellf, ite_eq_right (by omega)]

lemma reflect_ellf (p : ℕ) (f : ℝ[X]) : reflect p (ellf p f) = ellf p f := by
  ext i
  rw [coeff_reflect]
  by_cases h : i ≤ p
  · rw [revAt_le h, coeff_ellf, coeff_ellf, ite_eq_left h, ite_eq_left (by omega),
      show min (p - i) (p - (p - i)) = min i (p - i) by omega]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma one_sub_X_mul_ellf {p : ℕ} {f : ℝ[X]} (hf : Lo p f) :
    (1 - X) * ellf p f = f - hat p f := by
  ext i
  cases i with
  | zero =>
    rw [coeff_one_sub_X_mul_zero, coeff_ellf, coeff_sub, coeff_hat f (by omega)]
    rw [hf (p + 1 - 0) (by omega)]
    simp
  | succ i =>
    rw [coeff_one_sub_X_mul_succ, coeff_ellf, coeff_ellf, coeff_sub]
    by_cases h1 : i + 1 ≤ p + 1
    · rw [coeff_hat f h1]
      rcases lt_trichotomy (2 * i + 1) p with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show min (i + 1) (p - (i + 1)) = i + 1 by omega,
          show min i (p - i) = i by omega, Finset.sum_range_succ _ (i + 1),
          hf (p + 1 - (i + 1)) (by omega)]
        ring
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show min (i + 1) (p - (i + 1)) = i by omega,
          show min i (p - i) = i by omega, hf (p + 1 - (i + 1)) (by omega), hf (i + 1) (by omega)]
        ring
      · rw [hf (i + 1) (by omega), ite_eq_left (by omega : i ≤ p)]
        rcases eq_or_lt_of_le (show i ≤ p by omega) with rfl | h2
        · rw [ite_eq_right (by omega)]; simp
        · rw [ite_eq_left (by omega), show min (i + 1) (p - (i + 1)) = p - (i + 1) by omega,
            show min i (p - i) = p - (i + 1) + 1 by omega, Finset.sum_range_succ _ (p - (i + 1) + 1),
            show p + 1 - (i + 1) = p - (i + 1) + 1 by omega]
          ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hf (i + 1) (by omega), hat, coeff_reflect,
        revAt_eq_self_of_lt (by omega), hf (i + 1) (by omega)]

/-- `A(w) = [f γ̂(w)]_{p + |w| + 1}`. -/
noncomputable def Af (p : ℕ) (f : ℝ[X]) (w : W) : ℝ[X] := tr (p + w.deg + 1) (f * hgam w)

/-- `Y(w) = f · w + ∑ A(w₁) · w₂`. -/
noncomputable def Yf (p : ℕ) (f : ℝ[X]) (w : W) : ℝ[X] :=
  act p f w + cop (fun x y => act (p + x.deg + 1) (Af p f x) y) w

/-- `X(w) = f · Pyr(w) + ∑ A(w₁) · Pyr(w₂)`. -/
noncomputable def Xf (p : ℕ) (f : ℝ[X]) (w : W) : ℝ[X] :=
  pyr (act p f) w + cop (fun x y => pyr (act (p + x.deg + 1) (Af p f x)) y) w

section
variable {p : ℕ} {f : ℝ[X]}

lemma Yf_c (u : W) : Yf p f (c u) = actC (p + u.deg) (Yf p f u) + (2 : ℝ) • Af p f u := by
  rw [Yf, Yf, map_add, ← cop_map, cop_c, act_c, act_one]
  have : cop (fun x y => act (p + x.deg + 1) (Af p f x) (c y)) u =
      cop (fun x y => actC (p + u.deg) (act (p + x.deg + 1) (Af p f x) y)) u := by
    refine cop_congr _ fun x y h => ?_
    rw [act_c]; congr 2; omega
  rw [this]; abel

lemma Yf_d (u : W) : Yf p f (d u) = actD (p + u.deg) (Yf p f u) + Af p f (c u) +
    actC (p + u.deg + 1) (Af p f u) := by
  rw [Yf, Yf, map_add, ← cop_map, cop_d, act_d, act_one, act_c, act_one]
  have : cop (fun x y => act (p + x.deg + 1) (Af p f x) (d y)) u =
      cop (fun x y => actD (p + u.deg) (act (p + x.deg + 1) (Af p f x) y)) u := by
    refine cop_congr _ fun x y h => ?_
    rw [act_d]; congr 2; omega
  rw [this, deg_one]; simp only [add_zero]; abel

lemma Xf_c (u : W) : Xf p f (c u) = actC (p + u.deg + 1) (Xf p f u) +
    actD (p + u.deg) (Yf p f u) + (2 : ℝ) • actC (p + u.deg + 1) (Af p f u) := by
  rw [Xf, Xf, Yf, map_add, map_add, ← cop_map, ← cop_map, cop_c, pyr_c, pyr_one, act_c, act_one,
    ← pyr_map]
  have h1 : cop (fun x y => pyr (act (p + x.deg + 1) (Af p f x)) (c y)) u =
      cop (fun x y => actC (p + u.deg + 1) (pyr (act (p + x.deg + 1) (Af p f x)) y)) u +
      cop (fun x y => actD (p + u.deg) (act (p + x.deg + 1) (Af p f x) y)) u := by
    rw [← cop_add]
    refine cop_congr _ fun x y h => ?_
    rw [pyr_c, ← pyr_map, act_d, show p + x.deg + 1 + y.deg = p + u.deg by omega]
    congr 1
    refine pyr_congr _ fun z hz => ?_
    rw [act_c]; congr 2; omega
  have h2 : pyr (fun v => act p f (c v)) u =
      pyr (fun v => actC (p + u.deg + 1) (act p f v)) u := by
    refine pyr_congr _ fun z hz => ?_
    rw [act_c]; congr 2; omega
  rw [h1, h2, act_d, deg_one]; simp only [add_zero]; abel

lemma Xf_d (u : W) : Xf p f (d u) = actD (p + u.deg + 1) (Xf p f u + Af p f u) +
    actC (p + u.deg + 2) (Yf p f (d u)) := by
  rw [Yf_d, Xf, Xf, Yf]
  simp only [map_add]
  rw [← cop_map, ← cop_map, ← cop_map, cop_d, pyr_d, pyr_one, ← pyr_map, pyr_c, pyr_one]
  have h1 : cop (fun x y => pyr (act (p + x.deg + 1) (Af p f x)) (d y)) u =
      cop (fun x y => actD (p + u.deg + 1) (pyr (act (p + x.deg + 1) (Af p f x)) y)) u +
      cop (fun x y => actC (p + u.deg + 2) (actD (p + u.deg)
        (act (p + x.deg + 1) (Af p f x) y))) u := by
    rw [← cop_add]
    refine cop_congr _ fun x y h => ?_
    rw [pyr_d, ← pyr_map, act_c, act_d, deg_d, show p + x.deg + 1 + y.deg = p + u.deg by omega,
      show p + x.deg + 1 + (y.deg + 2) = p + u.deg + 2 by omega]
    congr 1
    refine pyr_congr _ fun z hz => ?_
    rw [act_d]; congr 2; omega
  have h2 : pyr (fun v => act p f (d v)) u =
      pyr (fun v => actD (p + u.deg + 1) (act p f v)) u := by
    refine pyr_congr _ fun z hz => ?_
    rw [act_d]; congr 2; omega
  rw [h1, h2]
  simp only [act_c, act_d, act_one, deg_c, deg_d, deg_one, add_zero, ← add_assoc]
  abel

lemma Hi.sub {m : ℕ} {f g : ℝ[X]} (hf : Hi m f) (hg : Hi m g) : Hi m (f - g) := fun i hi => by
  rw [coeff_sub, hf i hi, hg i hi, sub_zero]

lemma tr_eq_of_Hi_sub {m : ℕ} {f g : ℝ[X]} (h : Hi m (f - g)) : tr m f = tr m g := by
  rw [← sub_eq_zero, ← map_sub, tr_of_Hi h]

/-- The facts about one word `u` that the induction for Lemma 2 uses: equations (2.3) and the
value of `Y(u) · c`. -/
lemma two_three (hf : Lo p f) (u : W)
    (hY : Yf p f u = tr (p + u.deg) (ellf p f * (gam u - hgam u))) :
    actC (p + u.deg) (Yf p f u) = tr (p + u.deg + 1) ((f - hat p f) * (gam u - hgam u)) ∧
    actC (p + u.deg + 1) (Af p f u) + actD (p + u.deg) (Yf p f u) =
      tr (p + u.deg + 2) ((1 - X) * (f * hgam u)) := by
  have ha := Lo_gam u
  have hB1 : (1 - X) * (ellf p f * (gam u - hgam u)) = (f - hat p f) * (gam u - hgam u) := by
    rw [← mul_assoc, one_sub_X_mul_ellf hf]
  have hnd : (gam u - hgam u).natDegree ≤ u.deg + 1 :=
    (natDegree_sub_le _ _).trans (max_le (ha.natDegree.trans (Nat.le_succ _)) (natDegree_hat ha))
  have hB2 : reflect (p + u.deg + 1) (ellf p f * (gam u - hgam u)) =
      -(ellf p f * (gam u - hgam u)) := by
    have := reflect_mul _ _ (natDegree_ellf p f) hnd
    rw [show p + u.deg + 1 = p + (u.deg + 1) by ring, this, reflect_ellf, reflect_sub]
    simp only [hgam, hat, reflect_reflect]; ring
  have hK : reflect (p + u.deg + 2) (f * hgam u) = hat p f * gam u := reflect_mul_hat hf ha
  have hfa := hf.mul ha
  have hhh := (Hi_hat hf).mul (Hi_hgam u)
  set q := p + u.deg with hq
  set B := ellf p f * (gam u - hgam u) with hBdef
  have hBi : ∀ i, i ≤ q + 1 → B.coeff (q + 1 - i) = -B.coeff i := fun i hi => by
    have := congrArg (fun g => coeff g i) hB2
    simpa only [coeff_reflect, revAt_le hi, coeff_neg] using this
  have hKi : ∀ i, i ≤ q + 2 → (f * hgam u).coeff (q + 2 - i) = (hat p f * gam u).coeff i :=
    fun i hi => by
      have := congrArg (fun g => coeff g i) hK
      simpa only [coeff_reflect, revAt_le hi] using this
  have hYi : ∀ i, (Yf p f u).coeff i = if 2 * i ≤ q then B.coeff i else 0 := fun i => by
    rw [hY, coeff_tr]
  constructor
  · rw [← hB1]
    ext i
    rw [actC_apply, coeff_tr, coeff_tr]
    split_ifs with h
    · cases i with
      | zero => rw [coeff_one_sub_X_mul_zero, coeff_one_sub_X_mul_zero, hYi, ite_eq_left (by omega)]
      | succ i =>
        rw [coeff_one_sub_X_mul_succ, coeff_one_sub_X_mul_succ, hYi, hYi, ite_eq_left (by omega : 2 * i ≤ q)]
        by_cases h2 : 2 * (i + 1) ≤ q
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2]
          have := hBi (i + 1) (by omega)
          rw [show q + 1 - (i + 1) = i + 1 by omega] at this
          rw [show B.coeff (i + 1) = 0 by linarith]
    · rfl
  · ext i
    rw [actC_apply, coeff_add, coeff_tr, coeff_tr, coeff_actD, Af, ← hq]
    cases i with
    | zero =>
      rw [ite_eq_right (by omega : ¬ 2 * 0 = q + 2), coeff_one_sub_X_mul_zero, coeff_one_sub_X_mul_zero, coeff_tr,
        ite_eq_left (by omega : 2 * 0 ≤ q + 1)]
      simp
    | succ i =>
      rw [coeff_one_sub_X_mul_succ, coeff_one_sub_X_mul_succ, coeff_tr, coeff_tr, Nat.add_sub_cancel, hYi]
      by_cases h1 : 2 * (i + 1) ≤ q + 1
      · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega : 2 * i ≤ q + 1),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        ring
      · by_cases h2 : 2 * (i + 1) = q + 2
        · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left (by omega : 2 * i ≤ q + 1), ite_eq_left h2,
            ite_eq_left (by omega : 2 * i ≤ q), ite_eq_left (by omega)]
          have e1 := congrArg (fun g => coeff g (i + 1)) hB1
          rw [show (f - hat p f) * (gam u - hgam u) =
            f * gam u - f * hgam u - hat p f * gam u + hat p f * hgam u by ring] at e1
          simp only [coeff_one_sub_X_mul_succ, coeff_sub, coeff_add] at e1
          have e2 := hBi i (by omega)
          rw [show q + 1 - i = i + 1 by omega] at e2
          have e3 := hKi (i + 1) (by omega)
          rw [show q + 2 - (i + 1) = i + 1 by omega] at e3
          rw [hfa (i + 1) (by omega), hhh (i + 1) (by omega)] at e1
          linarith
        · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega), add_zero]

/-- **Lemma 2**: equations (2.1) and (2.2). -/
theorem lemma_two (hf : Lo p f) (w : W) :
    Yf p f w = tr (p + w.deg) (ellf p f * (gam w - hgam w)) ∧
    Xf p f w = f * gam w - Af p f w := by
  induction w with
  | one =>
    have h1 : ellf p f * (1 - X) = f - hat p f := by rw [mul_comm, one_sub_X_mul_ellf hf]
    have h2 : hgam one = X := by simp [hgam, hat, reflect_one]
    constructor
    · rw [Yf, cop_one, act_one, gam_one, h2, h1, map_sub, deg_one, add_zero, add_zero, tr_of_Lo hf,
        tr_of_Hi ((Hi_hat hf).mono (Nat.le_succ p)), sub_zero]
    · rw [Xf, cop_one, pyr_one, act_c, act_one, actC_apply, gam_one, Af, h2, deg_one, sub_mul, one_mul,
        map_sub, add_zero, add_zero, tr_of_Lo (hf.mono (Nat.le_succ p)), mul_one, mul_comm X f]
  | c u ih =>
    obtain ⟨h1, h2⟩ := two_three hf u ih.1
    have hfa := hf.mul (Lo_gam u)
    have hhh := (Hi_hat hf).mul (Hi_hgam u)
    constructor
    · have e : ellf p f * (gam (c u) - hgam (c u)) = (f - hat p f) * (gam u + hgam u) := by
        rw [gam_c, hgam_c, ← one_sub_X_mul_ellf hf]; ring
      rw [Yf_c, h1, e, Af, ← map_smul, ← map_add]
      refine tr_eq_of_Hi_sub ?_
      have : (f - hat p f) * (gam u - hgam u) + (2 : ℝ) • (f * hgam u) -
          (f - hat p f) * (gam u + hgam u) = C 2 * (hat p f * hgam u) := by
        rw [smul_eq_C_mul, map_ofNat]; ring
      rw [this]
      exact (hhh.mul_left _).mono (by simp; omega)
    · have e1 : actC (p + u.deg + 1) (f * gam u) = (1 - X) * (f * gam u) := by
        rw [actC_apply, tr_of_Lo]
        intro i hi
        cases i with
        | zero => omega
        | succ i =>
          rw [coeff_one_sub_X_mul_succ, hfa _ (by omega), hfa _ (by omega), sub_zero]
      have e2 : Af p f (c u) = f * gam (d u) - tr (p + u.deg + 2) ((1 - X) * (f * hgam u)) := by
        rw [Af, hgam_c, show f * (gam (d u) - (1 - X) * hgam u) =
          f * gam (d u) - (1 - X) * (f * hgam u) by ring, map_sub]
        rw [show p + (c u).deg + 1 = p + u.deg + 2 by simp; omega,
          tr_of_Lo (show Lo (p + u.deg + 2) _ from hf.mul (Lo_gam (d u)))]
      rw [Xf_c, ih.2, e2, ← h2, gam_c, map_sub, e1, two_smul]
      ring
  | d u ih =>
    obtain ⟨h1, h2⟩ := two_three hf u ih.1
    have hfa := hf.mul (Lo_gam u)
    have hfb := hf.mul (Lo_gam (d u))
    have hY : Yf p f (d u) = f * gam (d u) := by
      have e2 : Af p f (c u) = f * gam (d u) - tr (p + u.deg + 2) ((1 - X) * (f * hgam u)) := by
        rw [Af, hgam_c, show f * (gam (d u) - (1 - X) * hgam u) =
          f * gam (d u) - (1 - X) * (f * hgam u) by ring, map_sub]
        rw [show p + (c u).deg + 1 = p + u.deg + 2 by simp; omega,
          tr_of_Lo (show Lo (p + u.deg + 2) _ from hfb)]
      rw [Yf_d, e2, ← h2]; abel
    constructor
    · rw [hY, hgam_d, show ellf p f * (gam (d u) - X * gam (d u)) =
        ((1 - X) * ellf p f) * gam (d u) by ring, one_sub_X_mul_ellf hf, sub_mul, map_sub,
        tr_of_Lo hfb, tr_of_Hi, sub_zero]
      intro i hi
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_antidiagonal.1 hx
      rw [deg_d] at hi
      by_cases h3 : 2 * x.1 ≤ p + 1
      · rw [Hi_hat hf _ h3, zero_mul]
      · rw [gam_d, coeff_actD, ite_eq_right (by omega), mul_zero]
    · rw [Xf_d, hY, ih.2, sub_add_cancel, actC_apply, Af, hgam_d, show p + u.deg + 2 + 1 = p + (d u).deg + 1 by simp; omega,
        sub_mul, one_mul, map_sub, tr_of_Lo (hfb.mono (Nat.le_succ _))]
      have : actD (p + u.deg + 1) (f * gam u) = 0 := by
        ext i
        rw [coeff_actD, coeff_zero]
        split_ifs with h3
        · exact hfa _ (by omega)
        · rfl
      rw [this, zero_add, show X * (f * gam (d u)) = f * (X * gam (d u)) by ring]

end

/-! ### Linearity of the action, and Corollary 2 -/

/-- The action of a word is linear in the polynomial. -/
noncomputable def actL (p : ℕ) : W → (ℝ[X] →ₗ[ℝ] ℝ[X])
  | one => LinearMap.id
  | c w => (actC (p + w.deg)).comp (actL p w)
  | d w => (actD (p + w.deg)).comp (actL p w)

lemma act_eq_actL (p : ℕ) (f : ℝ[X]) (w : W) : act p f w = actL p w f := by
  induction w with
  | one => rfl
  | c u ih => rw [act_c, ih]; rfl
  | d u ih => rw [act_d, ih]; rfl

lemma pyr_zero (w : W) : pyr (fun _ => (0 : ℝ[X])) w = 0 := by
  induction w with
  | one => rfl
  | c u ih => rw [pyr_c, ih, add_zero]
  | d u ih => rw [pyr_d, ih, add_zero]

/-- **Corollary 2(i)** for words: `γ(Pyr w) = γ(w)`. -/
theorem pyr_gam (w : W) : pyr gam w = gam w := by
  have h := (lemma_two Lo_one w).2
  have hA : ∀ x : W, Af 0 1 x = 0 := fun x => by
    rw [Af, one_mul, zero_add, tr_of_Hi (Hi_hgam x)]
  have h0 : (fun x y => pyr (act (0 + x.deg + 1) (Af 0 1 x)) y) = fun _ _ => (0 : ℝ[X]) := by
    funext x y
    have : act (0 + x.deg + 1) (Af 0 1 x) = fun _ => (0 : ℝ[X]) := by
      funext z; rw [hA, act_eq_actL, map_zero]
    rw [this, pyr_zero]
  rw [Xf, h0, cop_zero, hA, add_zero, sub_zero, one_mul] at h
  exact h

/-- **Corollary 2(ii)**, as a statement about polynomials: `f`, `a ≥ 0` implies
`[ℓ_f (a - â)]_{p + r} ≥ 0`. -/
theorem ellf_mul_nonneg {p r : ℕ} {f a : ℝ[X]} (hf : ∀ i, 0 ≤ f.coeff i) (ha : Lo r a)
    (ha0 : ∀ i, 0 ≤ a.coeff i) (j : ℕ) :
    0 ≤ (tr (p + r) (ellf p f * (a - hat r a))).coeff j := by
  rw [coeff_tr]
  split_ifs with hj
  swap; · exact le_rfl
  have key : ∀ i, 2 * i ≤ r → 0 ≤ (ellf p f * (X ^ i - X ^ (r + 1 - i))).coeff j := by
    intro i hi
    rw [mul_sub, coeff_sub, coeff_mul_X_pow', coeff_mul_X_pow']
    have h0 : ∀ k, 0 ≤ (ellf p f).coeff k := fun k => by
      rw [coeff_ellf]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => hf _
      · exact le_rfl
    by_cases h1 : r + 1 - i ≤ j
    · rw [ite_eq_left h1, ite_eq_left (by omega), coeff_ellf, coeff_ellf, ite_eq_left (by omega),
        ite_eq_left (by omega), sub_nonneg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · rw [ite_eq_right h1, sub_zero]
      split_ifs
      · exact h0 _
      · exact le_rfl
  have hsum : a = ∑ i ∈ Finset.range (r + 1), C (a.coeff i) * X ^ i :=
    a.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha.natDegree)
  have hsum2 : hat r a = ∑ i ∈ Finset.range (r + 1), C (a.coeff i) * X ^ (r + 1 - i) := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : 1 ≤ k ∧ k ≤ r + 1
    · rw [coeff_hat a hk.2, Finset.sum_eq_single (r + 1 - k)]
      · rw [ite_eq_left (by omega)]
      · intro b hb hbk
        rw [Finset.mem_range] at hb
        rw [ite_eq_right (by omega)]
      · intro h; rw [Finset.mem_range] at h; omega
    · rw [Finset.sum_eq_zero fun b hb => by
        rw [Finset.mem_range] at hb; rw [ite_eq_right (by omega)]]
      rw [hat, coeff_reflect]
      rcases Nat.eq_zero_or_pos k with rfl | h
      · rw [revAt_le (by omega)]; exact ha _ (by omega)
      · rw [revAt_eq_self_of_lt (by omega)]; exact ha _ (by omega)
  have : ellf p f * (a - hat r a) =
      ∑ i ∈ Finset.range (r + 1), C (a.coeff i) * (ellf p f * (X ^ i - X ^ (r + 1 - i))) := by
    conv_lhs => rw [hsum2]; enter [2, 1]; rw [hsum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [coeff_C_mul]
  by_cases hi : 2 * i ≤ r
  · exact mul_nonneg (ha0 i) (key i hi)
  · rw [ha i (by omega), zero_mul]

/-! ### Removing a right factor: Lemma 7 for words -/

section Suffix

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- The operation `A_v`, evaluated: `B u` if `w = u v`, and `0` if `w` does not end in `v`. -/
def sfx (B : W → N) : W → W → N
  | one, w => B w
  | c v, c w => sfx B v w
  | d v, d w => sfx B v w
  | c _, one => 0
  | c _, d _ => 0
  | d _, one => 0
  | d _, c _ => 0

@[simp] lemma sfx_one (B : W → N) (w : W) : sfx B one w = B w := by cases w <;> rfl
@[simp] lemma sfx_cc (B : W → N) (v w : W) : sfx B (c v) (c w) = sfx B v w := rfl
@[simp] lemma sfx_dd (B : W → N) (v w : W) : sfx B (d v) (d w) = sfx B v w := rfl
@[simp] lemma sfx_c_one (B : W → N) (v : W) : sfx B (c v) one = 0 := rfl
@[simp] lemma sfx_cd (B : W → N) (v w : W) : sfx B (c v) (d w) = 0 := rfl
@[simp] lemma sfx_d_one (B : W → N) (v : W) : sfx B (d v) one = 0 := rfl
@[simp] lemma sfx_dc (B : W → N) (v w : W) : sfx B (d v) (c w) = 0 := rfl

lemma sfx_add (B B' : W → N) (v w : W) :
    sfx (fun u => B u + B' u) v w = sfx B v w + sfx B' v w := by
  induction v generalizing w with
  | one => simp
  | c v ih => cases w <;> simp [ih]
  | d v ih => cases w <;> simp [ih]

/-- The word begins with the letter `d`. -/
def BeginsD : W → Prop
  | one => False
  | c v => BeginsD v
  | d v => v = one ∨ BeginsD v

lemma BeginsD.sfx_one_right {v : W} (hv : BeginsD v) (B : W → N) : sfx B v one = 0 := by
  cases v with
  | one => exact hv.elim
  | c v => rfl
  | d v => rfl

/-- `B w` if `w` ends in `d`, and `0` otherwise. -/
def endD (B : W → N) : W → N
  | one => 0
  | c _ => 0
  | d v => B (d v)

/-- The sum `∑ ν_ω B ω`, where `ν_ω` is the coefficient of `v` in `G* ω` and `G*` is the derivation
with `G* c = d` and `G* d = d c`. -/
def nuS (B : W → N) : W → N
  | one => 0
  | c v => nuS (fun ω => B (c ω)) v + endD B v
  | d v => nuS (fun ω => B (d ω)) v + B (c v)

lemma nuS_c (B : W → N) (v : W) : nuS B (c v) = nuS (fun ω => B (c ω)) v + endD B v := rfl
lemma nuS_d (B : W → N) (v : W) : nuS B (d v) = nuS (fun ω => B (d ω)) v + B (c v) := rfl

lemma nuS_zero (v : W) : nuS (fun _ => (0 : N)) v = 0 := by
  induction v with
  | one => rfl
  | c v ih => rw [nuS_c, ih]; cases v <;> simp [endD]
  | d v ih => rw [nuS_d, ih, add_zero]

lemma nuS_add (B B' : W → N) (v : W) :
    nuS (fun ω => B ω + B' ω) v = nuS B v + nuS B' v := by
  induction v generalizing B B' with
  | one => simp [nuS]
  | c v ih => simp only [nuS_c, ih]; cases v <;> simp only [endD] <;> abel
  | d v ih => simp only [nuS_d, ih]; abel

lemma nuS_map {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (L : N →ₗ[ℝ] N') (B : W → N) (v : W) :
    nuS (fun ω => L (B ω)) v = L (nuS B v) := by
  induction v generalizing B with
  | one => simp [nuS]
  | c v ih => simp only [nuS_c, ih, map_add]; cases v <;> simp [endD]
  | d v ih => simp only [nuS_d, ih, map_add]

lemma nuS_sfx_one_right {v : W} (hv : BeginsD v) (B : W → N) : nuS (fun ω => sfx B ω one) v = 0 := by
  cases v with
  | one => exact hv.elim
  | c v =>
    rw [nuS_c]
    simp only [sfx_c_one, nuS_zero]
    cases v <;> simp [endD]
  | d v => simp [nuS_d, nuS_zero]

lemma cop_nuS (F : W → W → W → N) (v w : W) :
    cop (fun x y => nuS (fun ω => F x y ω) v) w = nuS (fun ω => cop (fun x y => F x y ω) w) v := by
  induction v generalizing F with
  | one => simp [nuS, cop_zero]
  | c v ih =>
    simp only [nuS_c, cop_add, ih]
    cases v <;> simp [endD, cop_zero]
  | d v ih => simp only [nuS_d, cop_add, ih]

/-- **Lemma 7(i)**, equation (5.1). -/
theorem pyr_sfx (B : W → N) {v : W} (hv : BeginsD v) (y : W) :
    pyr (sfx B v) y = sfx (pyr B) v y + nuS (fun ω => sfx B ω y) v := by
  have pz : ∀ w, pyr (fun _ => (0 : N)) w = 0 := fun w => by
    induction w with
    | one => rfl
    | c u ih => rw [pyr_c, ih, add_zero]
    | d u ih => rw [pyr_d, ih, add_zero]
  induction v generalizing y with
  | one => exact hv.elim
  | c v ih =>
    have hv' : BeginsD v := hv
    cases y with
    | one =>
      simp only [pyr_one, sfx_cc, sfx_c_one, nuS_c, nuS_zero, hv'.sfx_one_right]
      cases v <;> simp [endD]
    | c y =>
      simp only [pyr_c, sfx_cc, sfx_cd, nuS_c, ih hv' y, add_zero]
      cases v <;> simp [endD]
    | d y =>
      simp only [pyr_d, sfx_cc, sfx_cd, nuS_c, nuS_zero, pz]
      cases v with
      | one => exact hv'.elim
      | c v => simp [endD]
      | d v => simp [endD]
  | d v ih =>
    cases y with
    | one => simp [pyr_one, nuS_d, nuS_zero]
    | c y => simp [pyr_c, nuS_d, nuS_zero, pz]
    | d y =>
      simp only [pyr_d, sfx_dd, sfx_dc, sfx_cd, nuS_d, add_zero]
      rcases hv with rfl | hv
      · simp [nuS]
      · exact ih hv y

lemma cop_sfx (B : W → W → N) {v : W} (hv : v = one ∨ BeginsD v) (w : W) :
    cop (fun x y => sfx (B x) v y) w = sfx (cop B) v w := by
  induction v generalizing w with
  | one => simp
  | c v ih =>
    have hv' : BeginsD v := hv.resolve_left (by simp)
    cases w with
    | one => rfl
    | c w => simp [cop_c, ih (Or.inr hv')]
    | d w => simp [cop_d, hv'.sfx_one_right, cop_zero]
  | d v ih =>
    have hv' : v = one ∨ BeginsD v := hv.resolve_left (by simp)
    cases w with
    | one => rfl
    | c w => simp [cop_c, cop_zero]
    | d w => simp [cop_d, ih hv']

lemma nuS_cop_sfx (B : W → W → N) {v : W} (hv : BeginsD v) (w : W) :
    nuS (fun ω => cop (fun x y => sfx (B x) ω y) w) v =
      nuS (fun ω => sfx (cop B) ω w) v + sfx (fun u => B u one) v w := by
  induction v generalizing w with
  | one => exact hv.elim
  | c v ih =>
    have hv' : BeginsD v := hv
    have e : endD (fun ω => cop (fun x y => sfx (B x) ω y) w) v = endD (fun ω => sfx (cop B) ω w) v := by
      cases v with
      | one => rfl
      | c v => rfl
      | d v => exact cop_sfx B (Or.inr hv') w
    rw [nuS_c, nuS_c, e]
    cases w with
    | one => simp [nuS_zero]
    | c w => simp only [cop_c, sfx_c_one, smul_zero, zero_add, sfx_cc, ih hv' w]; abel
    | d w =>
      simp only [cop_d, sfx_c_one, sfx_cc, sfx_cd, cop_zero, zero_add, add_zero, nuS_zero,
        nuS_sfx_one_right hv']
  | d v ih =>
    have hv' : v = one ∨ BeginsD v := hv
    rw [nuS_d, nuS_d]
    cases w with
    | one => simp [nuS_zero]
    | c w => simp [cop_c, cop_zero, nuS_zero, cop_sfx B hv']
    | d w =>
      rcases hv' with rfl | hv'
      · simp [cop_d, nuS, cop_zero]
      · simp only [cop_d, sfx_d_one, sfx_dc, sfx_dd, sfx_cc, sfx_c_one, sfx_cd, cop_zero, zero_add,
          add_zero, ih hv' w, hv'.sfx_one_right]

end Suffix

/-- **Lemma 7(ii)**, equation (5.2).  The terms with `|W₁| ≥ r` vanish and are not excluded. -/
theorem five_two {p : ℕ} {f : ℝ[X]} (hf : Lo p f) {v : W} (hv : BeginsD v) (w : W) :
    pyr (sfx (act p f) v) w +
        cop (fun x y => pyr (sfx (act (p + x.deg + 1) (Af p f x)) v) y) w =
      sfx (fun u => f * gam u) v w + nuS (fun ω => sfx (Yf p f) ω w) v := by
  have h1 : sfx (pyr (act p f)) v w +
      cop (fun x y => sfx (pyr (act (p + x.deg + 1) (Af p f x))) v y) w = sfx (Xf p f) v w := by
    rw [cop_sfx (fun x y => pyr (act (p + x.deg + 1) (Af p f x)) y) (Or.inr hv)]
    exact (sfx_add _ _ _ _).symm
  have h2 : cop (fun x y => nuS (fun ω => sfx (act (p + x.deg + 1) (Af p f x)) ω y) v) w =
      nuS (fun ω => cop (fun x y => sfx (act (p + x.deg + 1) (Af p f x)) ω y) w) v := by
    exact cop_nuS _ v w
  have h3 : Xf p f = fun u => f * gam u - Af p f u := funext fun u => (lemma_two hf u).2
  simp only [pyr_sfx _ hv, cop_add]
  rw [h2, nuS_cop_sfx (fun x y => act (p + x.deg + 1) (Af p f x) y) hv]
  have h4 : sfx (fun u => f * gam u) v w = sfx (Xf p f) v w + sfx (Af p f) v w := by
    rw [h3, ← sfx_add]; simp
  have h5 : (fun ω => sfx (Yf p f) ω w) = fun ω => sfx (act p f) ω w +
      sfx (cop (fun x y => act (p + x.deg + 1) (Af p f x) y)) ω w := by
    funext ω; exact sfx_add _ _ _ _
  rw [h4, h5, nuS_add, ← h1]
  simp only [act_one]
  abel

end AugmentedChowSimplexMinimum
