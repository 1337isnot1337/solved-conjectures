import Conjectures.FinchContinuousMaximum.Bound
import Mathlib.Topology.Order.Compact

/-!
# A local improvement

Every feasible `f` with `f x = 2 (x - 1)` on `[2, 3]` has a feasible modification whose reciprocal
integral is larger by more than `10⁻⁷`. The modification raises `f` near 1, lowers it on
`[9/4, 5/2]`, and raises it on a part of `[44/5, 51/5]` to pay for that.
-/

open Set MeasureTheory

namespace FinchContinuousMaximum

/-- The size of the modification. -/
noncomputable def eps : ℝ := 1 / 10000

/-- The increase near 1. -/
noncomputable def bumpB (x : ℝ) : ℝ := max (eps - (x - 1) / 4) 0

/-- The triangular function supported on `[9/4, 5/2]`. -/
noncomputable def bumpD (x : ℝ) : ℝ := max (1 - 8 * |x - 19 / 8|) 0

/-- The constraint lines from `[9/4, 5/2]` after lowering `f` there. -/
noncomputable def lowered (x y : ℝ) : ℝ := (y + 1) * (x - (2 * (y - 1) - eps * bumpD y))

/-- The upper envelope of the lines `lowered`. -/
noncomputable def envelope (x : ℝ) : ℝ := sSup (lowered x '' Icc (9 / 4) (5 / 2))

/-- The modification `g` of `f`. -/
noncomputable def improve (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  max (f x) (envelope x) + bumpB x - eps * bumpD x

lemma eps_eq : eps = 1 / 10000 := rfl

lemma bumpB_nonneg (x : ℝ) : 0 ≤ bumpB x := le_max_right _ _

lemma le_bumpB (x : ℝ) : eps - (x - 1) / 4 ≤ bumpB x := le_max_left _ _

lemma bumpB_le {x : ℝ} (hx : 1 ≤ x) : bumpB x ≤ eps :=
  max_le (by linarith) (by norm_num [eps])

lemma bumpB_eq_zero {x : ℝ} (hx : 1 + 4 * eps ≤ x) : bumpB x = 0 :=
  max_eq_right (by linarith)

lemma bumpD_nonneg (x : ℝ) : 0 ≤ bumpD x := le_max_right _ _

lemma bumpD_le (x : ℝ) : bumpD x ≤ 1 :=
  max_le (by linarith [abs_nonneg (x - 19 / 8)]) zero_le_one

lemma bumpD_eq_zero {x : ℝ} (hx : x ≤ 9 / 4 ∨ 5 / 2 ≤ x) : bumpD x = 0 := by
  refine max_eq_right ?_
  rcases hx with h | h
  · linarith [neg_abs_le (x - 19 / 8)]
  · linarith [le_abs_self (x - 19 / 8)]

lemma bumpD_left {x : ℝ} (h1 : 9 / 4 ≤ x) (h2 : x ≤ 19 / 8) : bumpD x = 8 * x - 18 := by
  rw [bumpD, abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring

lemma bumpD_right {x : ℝ} (h1 : 19 / 8 ≤ x) (h2 : x ≤ 5 / 2) : bumpD x = 20 - 8 * x := by
  rw [bumpD, abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring

lemma continuous_bumpB : Continuous bumpB := by unfold bumpB; fun_prop

lemma continuous_bumpD : Continuous bumpD := by unfold bumpD; fun_prop

lemma continuous_lowered : Continuous (Function.uncurry lowered) := by
  have := continuous_bumpD
  unfold lowered Function.uncurry
  fun_prop

lemma continuous_envelope : Continuous envelope :=
  isCompact_Icc.continuous_sSup continuous_lowered

lemma lowered_le_envelope {x y : ℝ} (hy : y ∈ Icc (9 / 4 : ℝ) (5 / 2)) :
    lowered x y ≤ envelope x := by
  refine le_csSup (isCompact_Icc.image ?_).bddAbove ⟨y, hy, rfl⟩
  exact continuous_lowered.comp (Continuous.prodMk_right x)

lemma envelope_le {x c : ℝ} (h : ∀ y ∈ Icc (9 / 4 : ℝ) (5 / 2), lowered x y ≤ c) :
    envelope x ≤ c := by
  refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

section

variable {f : ℝ → ℝ} (hf : Feasible f) (h2 : ∀ x ∈ Icc (2 : ℝ) 3, f x = 2 * (x - 1))
include hf h2

/-- Outside `[44/5, 51/5]` the envelope stays below `f`. -/
lemma envelope_le_of_notMem {x : ℝ} (hx : 1 ≤ x) (hK : x ≤ 44 / 5 ∨ 51 / 5 ≤ x) :
    envelope x ≤ f x := by
  refine envelope_le fun y hy => ?_
  have hD0 := bumpD_nonneg y
  have hD1 := bumpD_le y
  have hpay : (y + 1) * (eps * bumpD y) ≤ 7 / 20000 := by
    have : eps * bumpD y ≤ 1 / 10000 := by rw [eps]; linarith
    have : 0 ≤ eps * bumpD y := by rw [eps]; positivity
    nlinarith [hy.1, hy.2]
  have hexp : lowered x y = (y + 1) * (x - 2 * (y - 1)) + (y + 1) * (eps * bumpD y) := by
    rw [lowered]; ring
  rw [hexp]
  rcases lt_or_ge x (11 / 5) with hl | hl
  · have := hf.pos hx
    nlinarith [hy.1, hy.2]
  · rcases hK with h | h
    · have hs := hf.step x (11 / 5) (by linarith) (by norm_num) hl
      rw [h2 _ (by constructor <;> norm_num)] at hs
      have h1 : 0 ≤ (y - 11 / 5) * (44 / 5 - x) :=
        mul_nonneg (by linarith [hy.1]) (by linarith)
      have h3 : (1 / 400 : ℝ) ≤ (y - 11 / 5) ^ 2 := by nlinarith [hy.1]
      nlinarith
    · have hs := hf.step x (51 / 20) (by linarith) (by norm_num) (by linarith)
      rw [h2 _ (by constructor <;> norm_num)] at hs
      have h1 : 0 ≤ (51 / 20 - y) * (x - 51 / 5) :=
        mul_nonneg (by linarith [hy.2]) (by linarith)
      have h3 : (1 / 400 : ℝ) ≤ (51 / 20 - y) ^ 2 := by nlinarith [hy.2]
      nlinarith

/-- On `[44/5, 51/5]` the envelope exceeds `f` by at most `(7/2) eps`. -/
lemma envelope_le_add {x : ℝ} (hx : 44 / 5 ≤ x) : envelope x ≤ f x + 7 / 2 * eps := by
  refine envelope_le fun y hy => ?_
  have hs := hf.step x y (by linarith) (by linarith [hy.1]) (by linarith [hy.2])
  rw [h2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩] at hs
  have hD0 := bumpD_nonneg y
  have hD1 := bumpD_le y
  have h3 : (y + 1) * bumpD y ≤ 7 / 2 := by nlinarith [hy.1, hy.2]
  rw [lowered, eps]
  nlinarith

lemma twenty_lt {x : ℝ} (hx : 44 / 5 ≤ x) : 20 < f x := by
  have hs := hf.step x (11 / 5) (by linarith) (by norm_num) (by linarith)
  rw [h2 _ (by constructor <;> norm_num)] at hs
  linarith

omit hf h2 in
lemma le_improve (x : ℝ) : f x + bumpB x - eps * bumpD x ≤ improve f x := by
  rw [improve]; linarith [le_max_left (f x) (envelope x)]

lemma improve_of_notMem {x : ℝ} (hx : 1 ≤ x) (hK : x ≤ 44 / 5 ∨ 51 / 5 ≤ x) :
    improve f x = f x + bumpB x - eps * bumpD x := by
  rw [improve, max_eq_left (envelope_le_of_notMem hf h2 hx hK)]

/-- The modification is feasible. -/
theorem improve_feasible : Feasible (improve f) where
  cont := by
    have h := (((hf.cont.sup continuous_envelope.continuousOn).add
      continuous_bumpB.continuousOn).sub (continuous_bumpD.continuousOn.const_smul eps))
    exact h
  init x hx1 hx2 := by
    have := le_improve (f := f) x
    rw [bumpD_eq_zero (Or.inl (by linarith))] at this
    linarith [hf.init x hx1 hx2, bumpB_nonneg x]
  step x y hx hy hyx := by
    have hgx := le_improve (f := f) x
    have hgy := le_improve (f := f) y
    have hB := bumpB_nonneg y
    by_cases hJ : x ∈ Icc (9 / 4 : ℝ) (5 / 2)
    · have hy3 : y + bumpB y ≤ improve f y := by
        rcases lt_or_ge y 2 with h | h
        · rw [bumpD_eq_zero (Or.inl (by linarith))] at hgy
          linarith [hf.init y hy h]
        · rw [h2 y ⟨h, by linarith [hJ.2]⟩] at hgy
          by_cases h' : y ≤ 9 / 4
          · rw [bumpD_eq_zero (Or.inl h')] at hgy
            linarith
          · have := bumpD_le y
            rw [eps] at hgy
            linarith
      rw [h2 x ⟨hx, by linarith [hJ.2]⟩] at hgx
      have hD := bumpD_le x
      have hD' : eps * bumpD x ≤ eps := by rw [eps]; linarith
      have hBx := bumpB_nonneg x
      have hB' := le_bumpB y
      have e1 : (y + 1) * (x - improve f y) ≤ (y + 1) * (x - y - bumpB y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e2 : 0 ≤ (5 / 2 - x) * (y - 1) := mul_nonneg (by linarith [hJ.2]) (by linarith)
      have e3 : 0 ≤ (y - 1) * bumpB y := mul_nonneg (by linarith) hB
      have e4 : 0 < eps := by norm_num [eps]
      nlinarith [sq_nonneg (y - 1)]
    · have hDx : bumpD x = 0 := bumpD_eq_zero (by
        rcases lt_or_ge x (9 / 4) with h | h
        · exact Or.inl h.le
        · exact Or.inr (not_lt.mp fun h' => hJ ⟨h, h'.le⟩))
      have hBx := bumpB_nonneg x
      have hle : max (f x) (envelope x) ≤ improve f x := by rw [improve, hDx]; linarith
      by_cases hyJ : y ∈ Icc (9 / 4 : ℝ) (5 / 2)
      · refine le_trans ?_ (((lowered_le_envelope (x := x) hyJ).trans (le_max_right _ _)).trans hle)
        rw [h2 y ⟨by linarith [hyJ.1], by linarith [hyJ.2]⟩] at hgy
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      · have hDy : bumpD y = 0 := bumpD_eq_zero (by
          rcases lt_or_ge y (9 / 4) with h | h
          · exact Or.inl h.le
          · exact Or.inr (not_lt.mp fun h' => hyJ ⟨h, h'.le⟩))
        rw [hDy] at hgy
        refine le_trans ?_ (((hf.step x y hx hy hyx).trans (le_max_left _ _)).trans hle)
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end

/-- A lower bound for `1 / g - 1 / f`, supported on the three modified intervals. -/
noncomputable def gainBound (x : ℝ) : ℝ :=
  (Ioc (9 / 4 : ℝ) (19 / 8)).indicator (fun x => eps / 9 * (8 * x - 18)) x
    + (Ioc (19 / 8 : ℝ) (5 / 2)).indicator (fun x => eps / 9 * (20 - 8 * x)) x
    - (Ioc (1 : ℝ) (1 + 4 * eps)).indicator (fun _ => eps) x
    - (Ioc (44 / 5 : ℝ) (51 / 5)).indicator (fun _ => 7 / 800 * eps) x

lemma integrable_indicator_Ioc {a b : ℝ} {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable ((Ioc a b).indicator h) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma integral_indicator_Ioc {a b : ℝ} (hab : a ≤ b) (h : ℝ → ℝ) :
    ∫ x, (Ioc a b).indicator h x = ∫ x in a..b, h x := by
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]

lemma integrable_gainBound : Integrable gainBound := by
  refine (((integrable_indicator_Ioc ?_).add (integrable_indicator_Ioc ?_)).sub
    (integrable_indicator_Ioc ?_)).sub (integrable_indicator_Ioc ?_) <;> fun_prop

lemma integral_gainBound : ∫ x, gainBound x = eps * (1 / 72 - 49 / 4000 - 4 * eps) := by
  have i1 : Integrable ((Ioc (9 / 4 : ℝ) (19 / 8)).indicator fun x => eps / 9 * (8 * x - 18)) :=
    integrable_indicator_Ioc (by fun_prop)
  have i2 : Integrable ((Ioc (19 / 8 : ℝ) (5 / 2)).indicator fun x => eps / 9 * (20 - 8 * x)) :=
    integrable_indicator_Ioc (by fun_prop)
  have i3 : Integrable ((Ioc (1 : ℝ) (1 + 4 * eps)).indicator fun _ => eps) :=
    integrable_indicator_Ioc (by fun_prop)
  have i4 : Integrable ((Ioc (44 / 5 : ℝ) (51 / 5)).indicator fun _ => 7 / 800 * eps) :=
    integrable_indicator_Ioc (by fun_prop)
  have hsum : gainBound = ((Ioc (9 / 4 : ℝ) (19 / 8)).indicator (fun x => eps / 9 * (8 * x - 18))
      + (Ioc (19 / 8 : ℝ) (5 / 2)).indicator (fun x => eps / 9 * (20 - 8 * x))
      - (Ioc (1 : ℝ) (1 + 4 * eps)).indicator (fun _ => eps))
      - (Ioc (44 / 5 : ℝ) (51 / 5)).indicator (fun _ => 7 / 800 * eps) := rfl
  rw [hsum, integral_sub' ((i1.add i2).sub i3) i4, integral_sub' (i1.add i2) i3,
    integral_add' i1 i2,
    integral_indicator_Ioc (by norm_num), integral_indicator_Ioc (by norm_num),
    integral_indicator_Ioc (by norm_num [eps]), integral_indicator_Ioc (by norm_num),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma one_div_sub_ge {p q c d : ℝ} (hc : 0 < c) (hp : c ≤ p) (hpq : p ≤ q) (hqd : q ≤ p + d) :
    -(d / c ^ 2) ≤ 1 / q - 1 / p := by
  have hp0 : 0 < p := hc.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have : 1 / p - 1 / q = (q - p) / (p * q) := by field_simp
  have h2 : (q - p) / (p * q) ≤ d / c ^ 2 :=
    div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
  linarith

section

variable {f : ℝ → ℝ} (hf : Feasible f) (h2 : ∀ x ∈ Icc (2 : ℝ) 3, f x = 2 * (x - 1))
include hf h2

lemma gain_middle {x : ℝ} (hx1 : 9 / 4 < x) (hx2 : x ≤ 5 / 2) :
    eps / 9 * bumpD x ≤ 1 / improve f x - 1 / f x := by
  have hD0 := bumpD_nonneg x
  have hD1 := bumpD_le x
  have hfx := h2 x ⟨by linarith, by linarith⟩
  have hg : improve f x = f x - eps * bumpD x := by
    rw [improve_of_notMem hf h2 (by linarith) (Or.inl (by linarith)),
      bumpB_eq_zero (by rw [eps]; linarith), add_zero]
  have he : eps * bumpD x ≤ 1 / 10000 := by rw [eps]; linarith
  have he0 : 0 ≤ eps * bumpD x := by rw [eps]; positivity
  have hg0 : 0 < improve f x := by linarith
  have hf0 : 0 < f x := by linarith
  have : 1 / improve f x - 1 / f x = eps * bumpD x / (improve f x * f x) := by
    field_simp
    linarith
  rw [this, le_div_iff₀ (by positivity)]
  have h9 : improve f x * f x ≤ 9 := by nlinarith
  nlinarith

lemma gainBound_le {x : ℝ} (hx : 1 < x) : gainBound x ≤ 1 / improve f x - 1 / f x := by
  have he := eps_eq
  simp only [gainBound, indicator, mem_Ioc]
  rcases le_or_gt x (1 + 4 * eps) with h | h
  · have hg := improve_of_notMem hf h2 hx.le (Or.inl (by linarith))
    rw [bumpD_eq_zero (Or.inl (by linarith))] at hg
    have := one_div_sub_ge (c := 1) (d := eps) one_pos
      (hx.le.trans (hf.init x hx.le (by linarith))) (q := improve f x)
      (by linarith [bumpB_nonneg x]) (by linarith [bumpB_le hx.le])
    split_ifs <;> first | linarith | (exfalso; grind)
  have hB := bumpB_eq_zero h.le
  rcases le_or_gt x (9 / 4) with h1 | h1
  · have hg := improve_of_notMem hf h2 hx.le (Or.inl (by linarith))
    rw [bumpD_eq_zero (Or.inl h1), hB] at hg
    rw [show improve f x = f x by linarith]
    split_ifs <;> linarith
  rcases le_or_gt x (5 / 2) with h3 | h3
  · have hm := gain_middle hf h2 h1 h3
    rcases le_or_gt x (19 / 8) with h4 | h4
    · rw [bumpD_left h1.le h4] at hm
      split_ifs <;> first | linarith | (exfalso; grind)
    · rw [bumpD_right h4.le h3] at hm
      split_ifs <;> first | linarith | (exfalso; grind)
  have hD := bumpD_eq_zero (Or.inr h3.le)
  by_cases hK : 44 / 5 < x ∧ x ≤ 51 / 5
  · have hg := le_improve (f := f) x
    have hg' : improve f x ≤ f x + 7 / 2 * eps := by
      rw [improve, hB, hD, mul_zero, add_zero, sub_zero]
      exact max_le (by linarith) (envelope_le_add hf h2 hK.1.le)
    rw [hB, hD] at hg
    have := one_div_sub_ge (c := 20) (d := 7 / 2 * eps) (by norm_num)
      (twenty_lt hf h2 hK.1.le).le (q := improve f x) (by linarith) hg'
    split_ifs <;> linarith
  · have hg := improve_of_notMem hf h2 hx.le (by
      rcases le_or_gt x (44 / 5) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (not_le.mp fun h'' => hK ⟨h', h''⟩).le)
    rw [hB, hD] at hg
    rw [show improve f x = f x by linarith]
    split_ifs <;> linarith

/-- The gain of Section 2 for the explicit modification `improve f`. -/
theorem lt_recipIntegral_improve :
    recipIntegral f + 1 / 10 ^ 7 < recipIntegral (improve f) := by
  have hi := hf.integrable.mono_set Ioi_subset_Ici_self
  have hi' := (improve_feasible hf h2).integrable.mono_set Ioi_subset_Ici_self
  have hdiff : recipIntegral (improve f) - recipIntegral f
      = ∫ x in Ioi (1 : ℝ), (1 / improve f x - 1 / f x) := by
    rw [recipIntegral, recipIntegral, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      integral_sub hi' hi]
  have hzero : ∀ x, x ∉ Ioi (1 : ℝ) → gainBound x = 0 := by
    intro x hx
    have hx' : x ≤ 1 := not_lt.mp hx
    simp [gainBound, show ¬ 9 / 4 < x by linarith, show ¬ 19 / 8 < x by linarith,
      show ¬ 1 < x by linarith, show ¬ 44 / 5 < x by linarith]
  have hle : ∫ x, gainBound x ≤ ∫ x in Ioi (1 : ℝ), (1 / improve f x - 1 / f x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact setIntegral_mono_on integrable_gainBound.integrableOn (hi'.sub hi) measurableSet_Ioi
      fun x hx => gainBound_le hf h2 hx
  rw [integral_gainBound, ← hdiff, eps] at hle
  norm_num at hle ⊢
  linarith

end

/-- Every feasible function equal to `2 (x - 1)` on `[2, 3]` can be improved by more
than `10⁻⁷`. -/
theorem exists_improvement {f : ℝ → ℝ} (hf : Feasible f)
    (h2 : ∀ x ∈ Icc (2 : ℝ) 3, f x = 2 * (x - 1)) :
    ∃ g, Feasible g ∧ recipIntegral f + 1 / 10 ^ 7 < recipIntegral g :=
  ⟨improve f, improve_feasible hf h2, lt_recipIntegral_improve hf h2⟩

/-- It is enough that `f` has Finch's values on `[2, 3)`; continuity gives the value at 3. -/
theorem exists_improvement_of_Ico {f : ℝ → ℝ} (hf : Feasible f)
    (h2 : ∀ x ∈ Ico (2 : ℝ) 3, f x = 2 * (x - 1)) :
    ∃ g, Feasible g ∧ recipIntegral f + 1 / 10 ^ 7 < recipIntegral g := by
  refine exists_improvement hf ?_
  have hcl : closure (Ico (2 : ℝ) 3) = Icc 2 3 := closure_Ico (by norm_num)
  have : EqOn f (fun x => 2 * (x - 1)) (closure (Ico (2 : ℝ) 3)) := by
    refine EqOn.of_subset_closure (s := Ico (2 : ℝ) 3) h2 ?_ (by fun_prop) subset_closure le_rfl
    rw [hcl]
    exact hf.cont.mono fun x hx => by simp only [mem_Ici]; linarith [hx.1]
  intro x hx
  exact this (hcl ▸ hx)

end FinchContinuousMaximum
