import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's formula with explicit test functions in a half-plane

Functions on `ℂ` are written as functions of two real variables `s + iτ`. The module contains
an integral over a half-disc that is monotone under dilations for negative subharmonic functions
(`chain`), a formula for integrals over a real segment (`segment`), and two comparison
inequalities for positive superharmonic functions (`strip`, `hopf`).
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace BerndtssonZeros

/-- `F` has continuous second derivatives `Fss` and `Ftt`, with first derivatives `Fs` and `Ft`. -/
structure C2 (F Fs Fss Ft Ftt : ℝ → ℝ → ℝ) : Prop where
  ds : ∀ s t, HasDerivAt (fun s => F s t) (Fs s t) s
  dss : ∀ s t, HasDerivAt (fun s => Fs s t) (Fss s t) s
  dt : ∀ s t, HasDerivAt (fun t => F s t) (Ft s t) t
  dtt : ∀ s t, HasDerivAt (fun t => Ft s t) (Ftt s t) t
  c : Continuous fun p : ℝ × ℝ => F p.1 p.2
  cs : Continuous fun p : ℝ × ℝ => Fs p.1 p.2
  css : Continuous fun p : ℝ × ℝ => Fss p.1 p.2
  ct : Continuous fun p : ℝ × ℝ => Ft p.1 p.2
  ctt : Continuous fun p : ℝ × ℝ => Ftt p.1 p.2

/-- Integral over a rectangle. -/
noncomputable def bx (a b c d : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := ∫ s in a..b, ∫ t in c..d, f s t

section bx

variable {a b c d : ℝ} {f g : ℝ → ℝ → ℝ}

lemma cont_inner (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    Continuous fun s => ∫ t in c..d, f s t :=
  continuous_parametric_intervalIntegral_of_continuous' (f := f) hf c d

lemma bx_swap (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    bx a b c d f = ∫ t in c..d, ∫ s in a..b, f s t := by
  rw [bx]
  refine intervalIntegral_intervalIntegral_swap ?_
  have h : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (uIcc a b ×ˢ uIcc c d) :=
    hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have h2 := h.mono_set (prod_mono (uIoc_subset_uIcc (a := a) (b := b))
    (uIoc_subset_uIcc (a := c) (b := d)))
  exact h2

lemma bx_add (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    bx a b c d (fun s t => f s t + g s t) = bx a b c d f + bx a b c d g := by
  have h1 : ∀ s, Continuous (f s) := fun s => hf.comp (by fun_prop : Continuous fun t => (s, t))
  have h2 : ∀ s, Continuous (g s) := fun s => hg.comp (by fun_prop : Continuous fun t => (s, t))
  rw [bx, bx, bx, ← intervalIntegral.integral_add ((cont_inner hf).intervalIntegrable _ _)
    ((cont_inner hg).intervalIntegrable _ _)]
  congr 1; ext s
  exact intervalIntegral.integral_add ((h1 s).intervalIntegrable _ _) ((h2 s).intervalIntegrable _ _)

lemma bx_const_mul (r : ℝ) : bx a b c d (fun s t => r * f s t) = r * bx a b c d f := by
  simp [bx]

lemma bx_sub (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) :
    bx a b c d (fun s t => f s t - g s t) = bx a b c d f - bx a b c d g := by
  have := bx_add (a := a) (b := b) (c := c) (d := d) hf (g := fun s t => (-1) * g s t) (by fun_prop)
  rw [bx_const_mul] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

lemma bx_mono (hab : a ≤ b) (hcd : c ≤ d) (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, f s t ≤ g s t) : bx a b c d f ≤ bx a b c d g := by
  have h1 : ∀ s, Continuous (f s) := fun s => hf.comp (by fun_prop : Continuous fun t => (s, t))
  have h2 : ∀ s, Continuous (g s) := fun s => hg.comp (by fun_prop : Continuous fun t => (s, t))
  refine integral_mono_on hab ((cont_inner hf).intervalIntegrable _ _)
    ((cont_inner hg).intervalIntegrable _ _) fun s hs => ?_
  exact integral_mono_on hcd ((h1 s).intervalIntegrable _ _) ((h2 s).intervalIntegrable _ _)
    fun t ht => h s hs t ht

lemma bx_nonneg (hab : a ≤ b) (hcd : c ≤ d) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, 0 ≤ f s t) :
    0 ≤ bx a b c d f :=
  intervalIntegral.integral_nonneg hab fun s hs =>
    intervalIntegral.integral_nonneg hcd fun t ht => h s hs t ht

end bx

/-- Integration by parts twice. -/
lemma parts2 {f f' f'' k k' k'' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hk' : ∀ x, HasDerivAt k' (k'' x) x) (cf : Continuous f'') (ck : Continuous k'') :
    ∫ x in a..b, f x * k'' x = (∫ x in a..b, f'' x * k x) +
      (f b * k' b - f a * k' a) - (f' b * k b - f' a * k a) := by
  have c0 : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) → Continuous g := fun h =>
    continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hf x) (fun x _ => hk' x)
    ((c0 hf').intervalIntegrable _ _) (ck.intervalIntegrable _ _),
    integral_mul_deriv_eq_deriv_mul (fun x _ => hf' x) (fun x _ => hk x)
    (cf.intervalIntegrable _ _) ((c0 hk').intervalIntegrable _ _)]
  ring

/-- Green's formula in a box of the right half-plane, for a test function that vanishes on the
imaginary axis. -/
lemma green {F Fs Fss Ft Ftt k ks kss kt ktt : ℝ → ℝ → ℝ} (hF : C2 F Fs Fss Ft Ftt)
    (hk : C2 k ks kss kt ktt) {R S : ℝ} (hR : 0 ≤ R) (h0 : ∀ t, k 0 t = 0)
    (h1 : ∀ t, k R t = 0) (h2 : ∀ t, ks R t = 0)
    (h3 : ∀ s ∈ Icc 0 R, k s S = 0 ∧ k s (-S) = 0 ∧ kt s S = 0 ∧ kt s (-S) = 0) :
    bx 0 R (-S) S (fun s t => F s t * (kss s t + ktt s t)) =
      bx 0 R (-S) S (fun s t => (Fss s t + Ftt s t) * k s t) -
        ∫ t in (-S)..S, F 0 t * ks 0 t := by
  have := hF.c; have := hF.css; have := hF.ctt; have := hk.c; have := hk.css; have := hk.ctt
  have := hF.cs; have := hk.cs
  simp_rw [mul_add, add_mul]
  rw [bx_add (by fun_prop) (by fun_prop), bx_add (by fun_prop) (by fun_prop)]
  have e1 : bx 0 R (-S) S (fun s t => F s t * kss s t) =
      bx 0 R (-S) S (fun s t => Fss s t * k s t) - ∫ t in (-S)..S, F 0 t * ks 0 t := by
    rw [bx_swap (by fun_prop), bx_swap (by fun_prop), ← intervalIntegral.integral_sub]
    · congr 1; ext t
      rw [parts2 (fun s => hF.ds s t) (fun s => hF.dss s t) (fun s => hk.ds s t)
        (fun s => hk.dss s t) (by fun_prop) (by fun_prop), h0, h1, h2]
      ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  have e2 : bx 0 R (-S) S (fun s t => F s t * ktt s t) =
      bx 0 R (-S) S (fun s t => Ftt s t * k s t) := by
    rw [bx, bx]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hR] at hs
    obtain ⟨a1, a2, a3, a4⟩ := h3 s hs
    rw [parts2 (fun t => hF.dt s t) (fun t => hF.dtt s t) (fun t => hk.dt s t)
        (fun t => hk.dtt s t) (by fun_prop) (by fun_prop), a1, a2, a3, a4]
    ring
  rw [e1, e2]; ring

/-! ### The kernel -/

/-- A continuous bump on `[1, 4]`. -/
noncomputable def bump0 (v : ℝ) : ℝ := max 0 ((v - 1) * (4 - v))

/-- The bump on `[1, 4]` with integral `1`. -/
noncomputable def bh (v : ℝ) : ℝ := bump0 v / ∫ v in (0:ℝ)..4, bump0 v

/-- The primitive of `bh`. -/
noncomputable def Bf (w : ℝ) : ℝ := ∫ v in (0:ℝ)..w, bh v

/-- The function `1/w`, changed near `0`. -/
noncomputable def ei (w : ℝ) : ℝ := (max w (1/2))⁻¹

/-- The derivative of `kap`. -/
noncomputable def k1 (w : ℝ) : ℝ := -(Bf w - Bf (w / 4)) * ei w ^ 2

/-- The second derivative of `kap`. -/
noncomputable def k2 (w : ℝ) : ℝ :=
  -(bh w - bh (w / 4) / 4) * ei w ^ 2 + 2 * (Bf w - Bf (w / 4)) * ei w ^ 3

/-- A nonnegative function of `w = |λ|²` with support in `w ≤ 16`. -/
noncomputable def kap (w : ℝ) : ℝ := ∫ v in (16:ℝ)..w, k1 v

lemma continuous_bump0 : Continuous bump0 := by unfold bump0; fun_prop

lemma bump0_int_pos : 0 < ∫ v in (0:ℝ)..4, bump0 v := by
  refine intervalIntegral.integral_pos (by norm_num) continuous_bump0.continuousOn
    (fun x _ => le_max_left _ _) ⟨2, by norm_num, ?_⟩
  simp [bump0]; norm_num

lemma continuous_bh : Continuous bh := continuous_bump0.div_const _

lemma bh_nonneg (v : ℝ) : 0 ≤ bh v := div_nonneg (le_max_left _ _) bump0_int_pos.le

lemma bh_eq_zero {v : ℝ} (h : v ≤ 1 ∨ 4 ≤ v) : bh v = 0 := by
  have : bump0 v = 0 := by
    refine max_eq_left ?_
    obtain h | h := h <;> nlinarith
  simp [bh, this]

lemma bh_pos {v : ℝ} (h1 : 1 < v) (h2 : v < 4) : 0 < bh v :=
  div_pos (lt_max_of_lt_right (mul_pos (by linarith) (by linarith))) bump0_int_pos

lemma hasDerivAt_Bf (w : ℝ) : HasDerivAt Bf (bh w) w :=
  integral_hasDerivAt_right (continuous_bh.intervalIntegrable _ _)
    (continuous_bh.stronglyMeasurableAtFilter _ _) continuous_bh.continuousAt

lemma continuous_Bf : Continuous Bf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Bf x).continuousAt

lemma Bf_mono : Monotone Bf := monotone_of_hasDerivAt_nonneg hasDerivAt_Bf bh_nonneg

lemma Bf_zero {w : ℝ} (h : w ≤ 1) : Bf w = 0 := by
  rw [Bf, integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro x hx
  refine bh_eq_zero (Or.inl ?_)
  have := hx.2
  rcases max_choice 0 w with h' | h' <;> rw [h'] at this <;> linarith

lemma Bf_four : Bf 4 = 1 := by
  simp only [Bf, bh, intervalIntegral.integral_div]
  exact div_self bump0_int_pos.ne'

lemma Bf_one {w : ℝ} (h : 4 ≤ w) : Bf w = 1 := by
  rw [← Bf_four, Bf, Bf, ← integral_add_adjacent_intervals (b := 4)
    (continuous_bh.intervalIntegrable _ _) (continuous_bh.intervalIntegrable _ _), add_eq_left,
    integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro x hx
  rw [uIcc_of_le h] at hx
  exact bh_eq_zero (Or.inr hx.1)

lemma continuous_ei : Continuous ei := by
  unfold ei
  exact (by fun_prop : Continuous fun w : ℝ => max w (1/2)).inv₀ fun w =>
    (lt_max_of_lt_right (by norm_num)).ne'

lemma ei_pos (w : ℝ) : 0 < ei w := inv_pos.2 (lt_max_of_lt_right (by norm_num))

lemma ei_eq {w : ℝ} (h : 1 / 2 ≤ w) : ei w = w⁻¹ := by rw [ei, max_eq_left h]

lemma ei_le (w : ℝ) : ei w ≤ 2 := by
  have := inv_anti₀ (by norm_num) (le_max_right w (1/2))
  rwa [show (1/2 : ℝ)⁻¹ = 2 by norm_num] at this

lemma continuous_k1 : Continuous k1 := by
  have := continuous_Bf; have := continuous_ei
  unfold k1; fun_prop

lemma continuous_k2 : Continuous k2 := by
  have := continuous_Bf; have := continuous_ei; have := continuous_bh
  unfold k2; fun_prop

lemma hasDerivAt_kap (w : ℝ) : HasDerivAt kap (k1 w) w :=
  integral_hasDerivAt_right (continuous_k1.intervalIntegrable _ _)
    (continuous_k1.stronglyMeasurableAtFilter _ _) continuous_k1.continuousAt

lemma continuous_kap : Continuous kap :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_kap x).continuousAt

lemma hasDerivAt_k1 (w : ℝ) : HasDerivAt k1 (k2 w) w := by
  rcases lt_or_ge w 1 with h | h
  · have e : k1 =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with v hv
      rcases le_or_gt v 0 with h0 | h0
      · simp [k1, Bf_zero hv.le, Bf_zero (show v / 4 ≤ 1 by linarith)]
      · simp [k1, Bf_zero hv.le, Bf_zero (show v / 4 ≤ 1 by linarith)]
    have e2 : k2 w = 0 := by
      simp [k2, bh_eq_zero (Or.inl h.le), Bf_zero h.le, Bf_zero (show w / 4 ≤ 1 by linarith),
        bh_eq_zero (Or.inl (show w / 4 ≤ 1 by linarith))]
    rw [e2]
    exact (hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq e
  · have hw : w ≠ 0 := by linarith
    have e : k1 =ᶠ[𝓝 w] fun v => -(Bf v - Bf (v / 4)) * (v⁻¹) ^ 2 := by
      filter_upwards [eventually_gt_nhds (show (1/2:ℝ) < w by linarith)] with v hv
      rw [k1, ei_eq hv.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have h1 : HasDerivAt (fun v => Bf (v / 4)) (bh (w / 4) * (1 / 4)) w :=
      HasDerivAt.comp (h₂ := Bf) (h := fun v => v / 4) w (hasDerivAt_Bf (w / 4))
        ((hasDerivAt_id w).div_const 4)
    convert! ((hasDerivAt_Bf w).sub h1).neg.mul ((hasDerivAt_inv hw).pow 2) using 1
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.pow_apply]
    rw [k2, ei_eq (by linarith)]
    field_simp
    push_cast
    linear_combination (-8 * (Bf w - Bf (w / 4))) * mul_inv_cancel₀ hw

lemma k1_nonpos {w : ℝ} (h : 0 ≤ w) : k1 w ≤ 0 := by
  have := Bf_mono (show w / 4 ≤ w by linarith)
  rw [k1, neg_mul]
  exact neg_nonpos.2 (mul_nonneg (by linarith) (sq_nonneg _))

lemma kap_eq_zero {w : ℝ} (h : 16 ≤ w) : kap w = 0 := by
  rw [kap, integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro x hx
  rw [uIcc_of_le h] at hx
  have := hx.1
  simp [k1, Bf_one (show 4 ≤ x by linarith), Bf_one (show 4 ≤ x / 4 by linarith)]

lemma k1_eq_zero {w : ℝ} (h : 16 ≤ w) : k1 w = 0 := by
  simp [k1, Bf_one (show 4 ≤ w by linarith), Bf_one (show 4 ≤ w / 4 by linarith)]

lemma kap_anti : AntitoneOn kap (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_kap.continuousOn
    (fun x _ => (hasDerivAt_kap x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_kap x).deriv]; exact k1_nonpos (le_of_lt hx)

lemma kap_nonneg {w : ℝ} (h : 0 ≤ w) : 0 ≤ kap w := by
  rcases le_total w 16 with h1 | h1
  · rw [← kap_eq_zero (le_refl 16)]
    exact kap_anti h (by norm_num [mem_Ici]) h1
  · rw [kap_eq_zero h1]

lemma kap_four_pos : 0 < kap 4 := by
  rw [kap, integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by norm_num) (continuous_k1.neg.continuousOn)
    (fun x hx => neg_nonneg.2 (k1_nonpos (by linarith [hx.1]))) ⟨4, by norm_num, ?_⟩
  rw [k1, Bf_four, Bf_zero (by norm_num)]
  have := ei_pos 4
  simp; positivity

/-- The test function `s κ(|λ|²)`. -/
noncomputable def kk (s t : ℝ) : ℝ := s * kap (s ^ 2 + t ^ 2)

/-- The weight of the half-disc integral. It is positive for `1 < |λ| < 2`, `s > 0`. -/
noncomputable def gg (s t : ℝ) : ℝ := 4 * s * ei (s ^ 2 + t ^ 2) * bh (s ^ 2 + t ^ 2)

lemma continuous_gg : Continuous fun p : ℝ × ℝ => gg p.1 p.2 := by
  have := continuous_ei; have := continuous_bh
  unfold gg; fun_prop

lemma continuous_kk : Continuous fun p : ℝ × ℝ => kk p.1 p.2 := by
  have := continuous_kap
  unfold kk; fun_prop

lemma gg_nonneg {s : ℝ} (h : 0 ≤ s) (t : ℝ) : 0 ≤ gg s t := by
  have := ei_pos (s ^ 2 + t ^ 2); have := bh_nonneg (s ^ 2 + t ^ 2)
  unfold gg; positivity

lemma kk_nonneg {s : ℝ} (h : 0 ≤ s) (t : ℝ) : 0 ≤ kk s t :=
  mul_nonneg h (kap_nonneg (by positivity))

lemma kk_C2 : C2 kk (fun s t => kap (s ^ 2 + t ^ 2) + 2 * s ^ 2 * k1 (s ^ 2 + t ^ 2))
    (fun s t => 6 * s * k1 (s ^ 2 + t ^ 2) + 4 * s ^ 3 * k2 (s ^ 2 + t ^ 2))
    (fun s t => 2 * s * t * k1 (s ^ 2 + t ^ 2))
    (fun s t => 2 * s * k1 (s ^ 2 + t ^ 2) + 4 * s * t ^ 2 * k2 (s ^ 2 + t ^ 2)) := by
  have c0 := continuous_kap; have c1 := continuous_k1; have c2 := continuous_k2
  have ws : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 + t ^ 2) (2 * s) s := fun s t => by
    simpa using (hasDerivAt_pow 2 s).add_const (t ^ 2)
  have wt : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => s ^ 2 + t ^ 2) (2 * t) t := fun s t => by
    simpa using (hasDerivAt_pow 2 t).const_add (s ^ 2)
  constructor
  · intro s t
    convert! (hasDerivAt_id s).mul ((hasDerivAt_kap _).comp s (ws s t)) using 1
    simp; ring
  · intro s t
    convert! ((hasDerivAt_kap _).comp s (ws s t)).add
      (((hasDerivAt_pow 2 s).const_mul 2).mul ((hasDerivAt_k1 _).comp s (ws s t))) using 1
    simp; ring
  · intro s t
    convert! ((hasDerivAt_kap _).comp t (wt s t)).const_mul s using 1
    ring
  · intro s t
    convert! ((hasDerivAt_id t).const_mul (2 * s)).mul ((hasDerivAt_k1 _).comp t (wt s t)) using 1
    simp; ring
  all_goals (try unfold kk); fun_prop

lemma kk_lap (s t : ℝ) : 6 * s * k1 (s ^ 2 + t ^ 2) + 4 * s ^ 3 * k2 (s ^ 2 + t ^ 2) +
    (2 * s * k1 (s ^ 2 + t ^ 2) + 4 * s * t ^ 2 * k2 (s ^ 2 + t ^ 2)) =
    gg (s / 2) (t / 2) / 8 - gg s t := by
  have e : (s / 2) ^ 2 + (t / 2) ^ 2 = (s ^ 2 + t ^ 2) / 4 := by ring
  rw [gg, gg, e]
  have e2 : 6 * s * k1 (s ^ 2 + t ^ 2) + 4 * s ^ 3 * k2 (s ^ 2 + t ^ 2) +
    (2 * s * k1 (s ^ 2 + t ^ 2) + 4 * s * t ^ 2 * k2 (s ^ 2 + t ^ 2)) =
      4 * s * (2 * k1 (s ^ 2 + t ^ 2) + (s ^ 2 + t ^ 2) * k2 (s ^ 2 + t ^ 2)) := by ring
  rw [e2]
  set w := s ^ 2 + t ^ 2
  have h2 : ei (w / 4) * bh (w / 4) = 4 * ei w * bh (w / 4) := by
    rcases le_or_gt w 4 with h | h
    · simp [bh_eq_zero (Or.inl (show w / 4 ≤ 1 by linarith))]
    · rw [ei_eq (by linarith), ei_eq (by linarith)]; field_simp
  have h3 : 2 * k1 w + w * k2 w = -(bh w - bh (w / 4) / 4) * ei w := by
    rcases lt_or_ge w 1 with h | h
    · simp [k1, k2, bh_eq_zero (Or.inl h.le), Bf_zero h.le, Bf_zero (show w / 4 ≤ 1 by linarith),
        bh_eq_zero (Or.inl (show w / 4 ≤ 1 by linarith))]
    · rw [k1, k2, ei_eq (by linarith)]; field_simp; ring
  rw [h3]
  linear_combination (-s / 4) * h2

/-! ### The four integral formulas -/

/-- The weighted integral over the half-disc `|λ| < 2`, `Re λ > 0`. -/
noncomputable def JJ (F : ℝ → ℝ → ℝ) : ℝ := bx 0 2 (-2) 2 fun s t => F s t * gg s t

lemma gg_eq_zero {s t : ℝ} (h : 4 ≤ s ^ 2 + t ^ 2) : gg s t = 0 := by
  simp [gg, bh_eq_zero (Or.inr h)]

/-- The box may be enlarged. -/
lemma JJ_eq {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    JJ F = bx 0 4 (-4) 4 fun s t => F s t * gg s t := by
  have cg := continuous_gg
  have hc : Continuous fun p : ℝ × ℝ => F p.1 p.2 * gg p.1 p.2 := hF.mul cg
  have hs : ∀ s, Continuous fun t => F s t * gg s t := fun s =>
    hc.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
  have hc2 := cont_inner (f := fun s t => F s t * gg s t) (c := -4) (d := 4) hc
  rw [JJ, bx, bx, ← integral_add_adjacent_intervals (a := 0) (b := 2) (c := 4)
    (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have z : ∀ {a b : ℝ} {f : ℝ → ℝ}, a ≤ b → (∀ x ∈ Icc a b, f x = 0) → ∫ x in a..b, f x = 0 := by
    intro a b f hab h
    rw [integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    rwa [uIcc_of_le hab]
  rw [z (a := 2) (b := 4) (by norm_num) fun s hs' => z (by norm_num) fun t _ => by
    rw [gg_eq_zero (by nlinarith [hs'.1, sq_nonneg t]), mul_zero], add_zero]
  congr 1; ext s
  rw [← integral_add_adjacent_intervals (a := -4) (b := -2) (c := 4)
    ((hs s).intervalIntegrable _ _) ((hs s).intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (a := -2) (b := 2) (c := 4)
    ((hs s).intervalIntegrable _ _) ((hs s).intervalIntegrable _ _),
    z (a := -4) (b := -2) (by norm_num) fun t ht => by
      rw [gg_eq_zero (by nlinarith [ht.1, ht.2, sq_nonneg s]), mul_zero],
    z (a := 2) (b := 4) (by norm_num) fun t ht => by
      rw [gg_eq_zero (by nlinarith [ht.1, ht.2, sq_nonneg s]), mul_zero]]
  ring

/-- The behaviour of the half-disc integral under dilation by `2`. -/
theorem chain {F Fs Fss Ft Ftt : ℝ → ℝ → ℝ} (hF : C2 F Fs Fss Ft Ftt) :
    JJ (fun s t => F (2 * s) (2 * t) / 2) - JJ F =
      bx 0 4 (-4) 4 (fun s t => (Fss s t + Ftt s t) * kk s t) -
        ∫ t in (-4 : ℝ)..4, F 0 t * kap (t ^ 2) := by
  have cF := hF.c
  have cg := continuous_gg
  have hg := green hF kk_C2 (R := 4) (S := 4) (by norm_num) (fun t => by simp [kk])
    (fun t => by rw [kk, kap_eq_zero (by nlinarith [sq_nonneg t]), mul_zero])
    (fun t => by
      rw [kap_eq_zero (by nlinarith [sq_nonneg t]), k1_eq_zero (by nlinarith [sq_nonneg t])]
      ring)
    (fun s _ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try unfold kk) <;>
        first
        | rw [kap_eq_zero (by nlinarith [sq_nonneg s]), mul_zero]
        | rw [k1_eq_zero (by nlinarith [sq_nonneg s]), mul_zero])
  simp_rw [kk_lap, mul_sub] at hg
  rw [bx_sub (by fun_prop) (by fun_prop), ← JJ_eq cF] at hg
  have e : bx 0 4 (-4) 4 (fun s t => F s t * (gg (s / 2) (t / 2) / 8)) =
      JJ (fun s t => F (2 * s) (2 * t) / 2) := by
    rw [JJ, bx, bx]
    have h1 := intervalIntegral.mul_integral_comp_mul_left (a := (0:ℝ)) (b := 2)
      (f := fun s => ∫ t in (-4:ℝ)..4, F s t * (gg (s / 2) (t / 2) / 8)) (2 : ℝ)
    norm_num at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    congr 1; ext s
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := (-2:ℝ)) (b := 2)
      (f := fun t => F (2 * s) t * (gg s (t / 2) / 8)) (2 : ℝ)
    norm_num at h2
    rw [← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    ring
  rw [e] at hg
  rw [hg]
  congr 1
  refine integral_congr fun t _ => ?_
  simp

/-- A cutoff on `[5/4, 7/4]`. -/
noncomputable def om (s : ℝ) : ℝ := ((s - 5/4) * (7/4 - s)) ^ 3

/-- The second derivative of `om`. -/
noncomputable def om2 (s : ℝ) : ℝ :=
  6 * ((s - 5/4) * (7/4 - s)) * (3 - 2 * s) ^ 2 - 6 * ((s - 5/4) * (7/4 - s)) ^ 2

/-- A tent function on `[-1/4, 1/4]` with slopes `±1/2` at `0`. -/
noncomputable def tent (t : ℝ) : ℝ := 8 / 3 * (1/4 - |t|) ^ 3

/-- The regular part of the second derivative of `tent`. -/
noncomputable def tent2 (t : ℝ) : ℝ := 16 * (1/4 - |t|)

lemma continuous_om : Continuous om := by unfold om; fun_prop
lemma continuous_om2 : Continuous om2 := by unfold om2; fun_prop
lemma continuous_tent : Continuous tent := by unfold tent; fun_prop
lemma continuous_tent2 : Continuous tent2 := by unfold tent2; fun_prop

lemma om_nonneg {s : ℝ} (h : s ∈ Icc (5/4 : ℝ) (7/4)) : 0 ≤ om s :=
  pow_nonneg (mul_nonneg (by linarith [h.1]) (by linarith [h.2])) 3

lemma om_parts {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (cf : Continuous f'') :
    ∫ s in (5/4 : ℝ)..(7/4), f s * om2 s = ∫ s in (5/4 : ℝ)..(7/4), f'' s * om s := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s - 5/4) * (7/4 - s)) (3 - 2 * s) s := fun s => by
    convert! ((hasDerivAt_id s).sub_const (5/4)).mul ((hasDerivAt_id s).const_sub (7/4)) using 1
    simp; ring
  have h2 : ∀ s, HasDerivAt om (3 * ((s - 5/4) * (7/4 - s)) ^ 2 * (3 - 2 * s)) s := fun s => by
    simpa [om] using! (h1 s).pow 3
  have h3 : ∀ s, HasDerivAt (fun s => 3 * ((s - 5/4) * (7/4 - s)) ^ 2 * (3 - 2 * s)) (om2 s) s := by
    intro s
    convert! (((h1 s).pow 2).const_mul 3).mul (((hasDerivAt_id s).const_mul 2).const_sub 3) using 1
    simp [om2]; ring
  rw [parts2 hf hf' h2 h3 cf continuous_om2]
  norm_num [om]

/-- Integration by parts against an even function with a corner at `0`. -/
lemma even_parts {f f' f'' p p' p'' : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (cf : Continuous f'') (hp : ∀ x, HasDerivAt p (p' x) x)
    (hp' : ∀ x, HasDerivAt p' (p'' x) x) (cp : Continuous p'') (h0 : p h = 0) (h1 : p' h = 0) :
    ∫ t in (-h)..h, f t * p'' |t| = -2 * p' 0 * f 0 + ∫ t in (-h)..h, f'' t * p |t| := by
  have c0 : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have c1 : Continuous p := continuous_iff_continuousAt.2 fun x => (hp x).continuousAt
  have i : ∀ {g : ℝ → ℝ} {a b : ℝ}, Continuous g → IntervalIntegrable g volume a b :=
    fun h => h.intervalIntegrable _ _
  have red : ∀ {g q : ℝ → ℝ}, Continuous g → Continuous q →
      ∫ t in (-h)..h, g t * q |t| = ∫ t in (0:ℝ)..h, (g t + g (-t)) * q t := by
    intro g q hg hq
    have e1 : ∫ t in (-h)..0, g t * q |t| = ∫ t in (0:ℝ)..h, g (-t) * q t := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := h) (fun t => g t * q |t|)
      rw [neg_zero] at this
      rw [← this]
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hh] at ht; simp [abs_of_nonneg ht.1]
    have e2 : ∫ t in (0:ℝ)..h, g t * q |t| = ∫ t in (0:ℝ)..h, g t * q t :=
      integral_congr fun t ht => by
        rw [uIcc_of_le hh] at ht; simp [abs_of_nonneg ht.1]
    rw [← integral_add_adjacent_intervals (b := 0) (i (by fun_prop)) (i (by fun_prop)), e1, e2,
      ← intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
    congr 1; ext t; ring
  rw [red c0 cp, red cf c1, parts2 (f' := fun t => f' t - f' (-t)) (f'' := fun t => f'' t + f'' (-t))
    (fun x => ?_) (fun x => ?_) hp hp' (by fun_prop) cp, h0, h1]
  · simp; ring
  · convert! (hf x).add ((hf (-x)).comp x (hasDerivAt_neg x)) using 1; ring
  · convert! (hf' x).sub ((hf' (-x)).comp x (hasDerivAt_neg x)) using 1; ring

lemma tent_parts {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (cf : Continuous f'') :
    ∫ t in (-(1/4) : ℝ)..(1/4), f t * tent2 t =
      f 0 + ∫ t in (-(1/4) : ℝ)..(1/4), f'' t * tent t := by
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 8 / 3 * (1/4 - t) ^ 3) (-8 * (1/4 - t) ^ 2) t := by
    intro t
    convert! (((hasDerivAt_id t).const_sub (1/4)).pow 3).const_mul (8/3) using 1
    simp; ring
  have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -8 * (1/4 - t) ^ 2) (16 * (1/4 - t)) t := by
    intro t
    convert! (((hasDerivAt_id t).const_sub (1/4)).pow 2).const_mul (-8) using 1
    simp; ring
  have := even_parts (h := 1/4) (by norm_num) hf hf' cf h3 h4 (by fun_prop) (by norm_num)
    (by norm_num)
  simp only [tent, tent2]
  rw [this]; norm_num

/-- The kernel that represents the integral over the real segment `[5/4, 7/4]`. -/
noncomputable def segW (s t : ℝ) : ℝ := om2 s * tent t + om s * tent2 t

/-- An integral over a segment of the real axis as an area integral, with a correction that
involves the Laplacian. -/
theorem segment {F Fs Fss Ft Ftt : ℝ → ℝ → ℝ} (hF : C2 F Fs Fss Ft Ftt) :
    ∫ s in (5/4 : ℝ)..(7/4), om s * F s 0 =
      bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => F s t * segW s t) -
        bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => (Fss s t + Ftt s t) * (om s * tent t)) := by
  have := hF.c; have := hF.css; have := hF.ctt
  have := continuous_om; have := continuous_om2; have := continuous_tent; have := continuous_tent2
  simp_rw [segW, mul_add, add_mul]
  rw [bx_add (by fun_prop) (by fun_prop), bx_add (by fun_prop) (by fun_prop)]
  have e1 : bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => F s t * (om2 s * tent t)) =
      bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => Fss s t * (om s * tent t)) := by
    rw [bx_swap (by fun_prop), bx_swap (by fun_prop)]
    congr 1; ext t
    have := om_parts (fun s => hF.ds s t) (fun s => hF.dss s t) (by fun_prop)
    have h2 : ∀ a b : ℝ → ℝ, ∫ s in (5/4:ℝ)..(7/4), a s * (b s * tent t) =
        (∫ s in (5/4:ℝ)..(7/4), a s * b s) * tent t := fun a b => by
      rw [← intervalIntegral.integral_mul_const]; congr 1; ext s; ring
    rw [h2, h2, this]
  have e2 : bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => F s t * (om s * tent2 t)) =
      (∫ s in (5/4 : ℝ)..(7/4), om s * F s 0) +
      bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => Ftt s t * (om s * tent t)) := by
    rw [bx, bx, ← intervalIntegral.integral_add]
    · congr 1; ext s
      have := tent_parts (fun t => hF.dt s t) (fun t => hF.dtt s t) (by fun_prop)
      have h2 : ∀ a b : ℝ → ℝ, ∫ t in (-(1/4):ℝ)..(1/4), a t * (om s * b t) =
          om s * ∫ t in (-(1/4):ℝ)..(1/4), a t * b t := fun a b => by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [h2, h2, this]; ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [e1, e2]; ring

lemma seg_bounds : ∃ C > 0, ∀ s ∈ Icc (5/4 : ℝ) (7/4), ∀ t ∈ Icc (-(1/4) : ℝ) (1/4),
    |segW s t| ≤ C * gg s t ∧ om s * tent t ≤ C * kk s t ∧ 0 ≤ om s * tent t := by
  have cg := continuous_gg; have ck := continuous_kk
  have := continuous_om; have := continuous_om2; have := continuous_tent; have := continuous_tent2
  have cW : Continuous fun p : ℝ × ℝ => segW p.1 p.2 := by unfold segW; fun_prop
  set Q : Set (ℝ × ℝ) := Icc (5/4 : ℝ) (7/4) ×ˢ Icc (-(1/4) : ℝ) (1/4)
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hw : ∀ p ∈ Q, 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4 ∧ 0 < p.1 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    dsimp only at hs ht ⊢
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have gpos : ∀ p ∈ Q, 0 < gg p.1 p.2 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hw p hp
    have := ei_pos (p.1 ^ 2 + p.2 ^ 2); have := bh_pos h1 h2
    unfold gg; positivity
  have kpos : ∀ p ∈ Q, 0 < kk p.1 p.2 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hw p hp
    exact mul_pos h3 (kap_four_pos.trans_le (kap_anti (by rw [mem_Ici]; positivity)
      (by norm_num [mem_Ici]) h2.le))
  obtain ⟨C1, h1⟩ := hQ.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => segW p.1 p.2 / gg p.1 p.2)
    (cW.continuousOn.div cg.continuousOn fun p hp => (gpos p hp).ne')
  obtain ⟨C2, h2⟩ := hQ.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => (om p.1 * tent p.2) / kk p.1 p.2)
    ((by fun_prop : Continuous fun p : ℝ × ℝ => om p.1 * tent p.2).continuousOn.div ck.continuousOn
      fun p hp => (kpos p hp).ne')
  refine ⟨max 1 (max C1 C2), by positivity, fun s hs t ht => ?_⟩
  have hp : (s, t) ∈ Q := ⟨hs, ht⟩
  have g0 := gpos _ hp; have k0 := kpos _ hp
  have a1 := h1 _ hp; have a2 := h2 _ hp
  dsimp only at g0 k0 a1 a2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos g0, div_le_iff₀ g0] at a1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos k0, div_le_iff₀ k0] at a2
  have m1 : C1 ≤ max 1 (max C1 C2) := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : C2 ≤ max 1 (max C1 C2) := (le_max_right _ _).trans (le_max_right _ _)
  have ht' : |t| ≤ 1/4 := abs_le.2 ht
  refine ⟨a1.trans (by gcongr), (le_abs_self _).trans (a2.trans (by gcongr)),
    mul_nonneg (om_nonneg hs) ?_⟩
  unfold tent
  have : 0 ≤ 1/4 - |t| := by linarith
  positivity

lemma bx_mono_set {a b c d a' b' c' d' : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b')
    (hc : c' ≤ c) (hcd : c ≤ d) (hd : d ≤ d')
    (h : ∀ s ∈ Icc a' b', ∀ t ∈ Icc c' d', 0 ≤ f s t) : bx a b c d f ≤ bx a' b' c' d' f := by
  have h1 : ∀ s, Continuous (f s) := fun s => hf.comp (by fun_prop : Continuous fun t => (s, t))
  have hI : ∀ s, IntervalIntegrable (f s) volume c' d' := fun s => (h1 s).intervalIntegrable _ _
  calc bx a b c d f ≤ bx a b c' d' f := by
        refine integral_mono_on hab ((cont_inner hf).intervalIntegrable _ _)
          ((cont_inner hf).intervalIntegrable _ _) fun s hs => ?_
        refine integral_mono_interval hc hcd hd ?_ (hI s)
        refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
        exact h s ⟨ha.trans hs.1, hs.2.trans hb⟩ t (Ioc_subset_Icc_self ht)
    _ ≤ _ := by
        refine integral_mono_interval ha hab hb ?_ ((cont_inner hf).intervalIntegrable _ _)
        refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
        exact intervalIntegral.integral_nonneg (by linarith)
          fun t ht => h s (Ioc_subset_Icc_self hs) t ht

/-- The mass of a positive superharmonic function in a square is controlled by its integral over the
middle segment of a larger square. -/
theorem strip {F Fs Fss Ft Ftt : ℝ → ℝ → ℝ} (hF : C2 F Fs Fss Ft Ftt)
    (h0 : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, 0 ≤ F s t)
    (h1 : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, Fss s t + Ftt s t ≤ 0) :
    bx (-1) 1 (-1) 1 F ≤ 4096 * ∫ s in (-2 : ℝ)..2, F s 0 := by
  have := hF.c; have := hF.css; have := hF.ctt
  set A : ℝ → ℝ := fun s => (4 - s ^ 2) ^ 3 with hA
  set A2 : ℝ → ℝ := fun s => 6 * (4 - s ^ 2) * (5 * s ^ 2 - 4) with hA2
  set T : ℝ → ℝ := fun t => (2 - |t|) ^ 4 with hT
  set T2 : ℝ → ℝ := fun t => 12 * (2 - |t|) ^ 2 with hT2
  have cA : Continuous A := by fun_prop
  have cA2 : Continuous A2 := by fun_prop
  have cT : Continuous T := by fun_prop
  have cT2 : Continuous T2 := by fun_prop
  have a1 : ∀ s : ℝ, HasDerivAt A (-6 * s * (4 - s ^ 2) ^ 2) s := fun s => by
    convert! ((hasDerivAt_pow 2 s).const_sub 4).pow 3 using 1
    simp; ring
  have a2 : ∀ s : ℝ, HasDerivAt (fun s => -6 * s * (4 - s ^ 2) ^ 2) (A2 s) s := fun s => by
    convert! ((hasDerivAt_id s).const_mul (-6)).mul (((hasDerivAt_pow 2 s).const_sub 4).pow 2) using 1
    simp [hA2]; ring
  have t1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (2 - t) ^ 4) (-4 * (2 - t) ^ 3) t := fun t => by
    convert! ((hasDerivAt_id t).const_sub 2).pow 4 using 1
    simp
  have t2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -4 * (2 - t) ^ 3) (12 * (2 - t) ^ 2) t := fun t => by
    convert! (((hasDerivAt_id t).const_sub 2).pow 3).const_mul (-4) using 1
    simp; ring
  have abst : ∀ {t : ℝ}, t ∈ Icc (-2 : ℝ) 2 → |t| ≤ 2 := fun h => abs_le.2 h
  have key : bx (-2) 2 (-2) 2 (fun s t => F s t * (A2 s * T t + A s * T2 t)) =
      bx (-2) 2 (-2) 2 (fun s t => (Fss s t + Ftt s t) * (A s * T t)) +
        64 * ∫ s in (-2 : ℝ)..2, A s * F s 0 := by
    simp_rw [mul_add, add_mul]
    rw [bx_add (by fun_prop) (by fun_prop), bx_add (by fun_prop) (by fun_prop)]
    have e1 : bx (-2) 2 (-2) 2 (fun s t => F s t * (A2 s * T t)) =
        bx (-2) 2 (-2) 2 (fun s t => Fss s t * (A s * T t)) := by
      rw [bx_swap (by fun_prop), bx_swap (by fun_prop)]
      congr 1; ext t
      have h2 : ∀ a b : ℝ → ℝ, ∫ s in (-2:ℝ)..2, a s * (b s * T t) =
          (∫ s in (-2:ℝ)..2, a s * b s) * T t := fun a b => by
        rw [← intervalIntegral.integral_mul_const]; congr 1; ext s; ring
      rw [h2, h2, parts2 (fun s => hF.ds s t) (fun s => hF.dss s t) a1 a2 (by fun_prop) cA2]
      norm_num [hA]
    have e2 : bx (-2) 2 (-2) 2 (fun s t => F s t * (A s * T2 t)) =
        64 * (∫ s in (-2 : ℝ)..2, A s * F s 0) +
        bx (-2) 2 (-2) 2 (fun s t => Ftt s t * (A s * T t)) := by
      rw [bx, bx, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · congr 1; ext s
        have h3 := even_parts (h := 2) (by norm_num) (fun t => hF.dt s t) (fun t => hF.dtt s t)
          (by fun_prop) t1 t2 (by fun_prop) (by norm_num) (by norm_num)
        have h2 : ∀ a b : ℝ → ℝ, ∫ t in (-2:ℝ)..2, a t * (A s * b t) =
            A s * ∫ t in (-2:ℝ)..2, a t * b t := fun a b => by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
        rw [h2, h2, hT2, hT, h3]
        ring
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
    rw [e1, e2]; ring
  have low : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, 0 ≤ A2 s * T t + A s * T2 t ∧
      (s ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → 1 ≤ A2 s * T t + A s * T2 t) := by
    intro s hs t ht
    have b0 : 0 ≤ 2 - |t| := by linarith [abst ht]
    have b2 : 2 - |t| ≤ 2 := by linarith [abs_nonneg t]
    have hs2 : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
    have e : A2 s * T t + A s * T2 t = (4 - s ^ 2) * (2 - |t|) ^ 2 *
        (6 * (5 * s ^ 2 - 4) * (2 - |t|) ^ 2 + 12 * (4 - s ^ 2) ^ 2) := by
      simp only [hA2, hT, hA, hT2]; ring
    set b := 2 - |t|
    have hb4 : b ^ 2 ≤ 4 := by nlinarith
    have hX : 0 ≤ 6 * (5 * s ^ 2 - 4) * b ^ 2 + 12 * (4 - s ^ 2) ^ 2 := by
      rcases le_total (5 * s ^ 2) 4 with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hb4)]
      · have : 0 ≤ (5 * s ^ 2 - 4) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg (4 - s ^ 2)]
    rw [e]
    have h4 : 0 ≤ 4 - s ^ 2 := by linarith
    refine ⟨by positivity, fun hs1 ht1 => ?_⟩
    have b1 : 1 ≤ b := by have := abs_le.2 ht1; linarith
    have hs3 : 3 ≤ 4 - s ^ 2 := by nlinarith [hs1.1, hs1.2]
    have b3 : 1 ≤ b ^ 2 := by nlinarith
    have hX1 : 1 ≤ 6 * (5 * s ^ 2 - 4) * b ^ 2 + 12 * (4 - s ^ 2) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg b)]
    have : 1 ≤ (4 - s ^ 2) * b ^ 2 := by nlinarith
    nlinarith
  have s1 : bx (-1) 1 (-1) 1 F ≤
      bx (-1) 1 (-1) 1 (fun s t => F s t * (A2 s * T t + A s * T2 t)) := by
    refine bx_mono (by norm_num) (by norm_num) hF.c (by fun_prop) fun s hs t ht => ?_
    have hs' : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact le_mul_of_one_le_right (h0 s hs' t ht') ((low s hs' t ht').2 hs ht)
  have s2 := bx_mono_set (a := -1) (b := 1) (c := -1) (d := 1) (a' := -2) (b' := 2) (c' := -2)
    (d' := 2) (f := fun s t => F s t * (A2 s * T t + A s * T2 t)) (by fun_prop) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun s hs t ht => mul_nonneg (h0 s hs t ht) (low s hs t ht).1
  have s3 : 0 ≤ bx (-2) 2 (-2) 2 (fun s t => -((Fss s t + Ftt s t) * (A s * T t))) := by
    refine bx_nonneg (by norm_num) (by norm_num) fun s hs t ht => ?_
    have : 0 ≤ A s * T t := by
      have h3 : 0 ≤ 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h4 : 0 ≤ 2 - |t| := by linarith [abst ht]
      simp only [hA, hT]; positivity
    nlinarith [h1 s hs t ht]
  have s4 : bx (-2) 2 (-2) 2 (fun s t => -((Fss s t + Ftt s t) * (A s * T t))) =
      -bx (-2) 2 (-2) 2 (fun s t => (Fss s t + Ftt s t) * (A s * T t)) := by
    have := bx_const_mul (a := -2) (b := 2) (c := -2) (d := 2)
      (f := fun s t => (Fss s t + Ftt s t) * (A s * T t)) (-1)
    simpa using this
  have s5 : ∫ s in (-2 : ℝ)..2, A s * F s 0 ≤ 64 * ∫ s in (-2 : ℝ)..2, F s 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    have h3 : 0 ≤ 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h4 : 4 - s ^ 2 ≤ 4 := by nlinarith
    have : A s ≤ 64 := by
      calc A s ≤ 4 ^ 3 := by simp only [hA]; gcongr
        _ = 64 := by norm_num
    exact mul_le_mul_of_nonneg_right this (h0 s hs 0 (by norm_num))
  linarith

lemma hasDerivAt_maxpow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ (m + 2)) ((m + 2 : ℕ) * max x 0 ^ (m + 1)) x := by
  have hne : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (fun x : ℝ => max x 0 ^ (m + 2)) ((m + 2 : ℕ) * max y 0 ^ (m + 1)) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · rw [max_eq_right h.le]
      have : (fun x : ℝ => max x 0 ^ (m + 2)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds h] with v hv
        simp [max_eq_right hv.le]
      simpa using (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq this
    · rw [max_eq_left h.le]
      have : (fun x : ℝ => max x 0 ^ (m + 2)) =ᶠ[𝓝 y] fun x => x ^ (m + 2) := by
        filter_upwards [eventually_gt_nhds h] with v hv
        simp [max_eq_left hv.le]
      exact (hasDerivAt_pow (m + 2) y).congr_of_eventuallyEq this
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_of_hasDerivAt_of_ne (f := fun x : ℝ => max x 0 ^ (m + 2))
      (g := fun x => ((m + 2 : ℕ) : ℝ) * max x 0 ^ (m + 1)) (x := 0) hne
      (by fun_prop) (by fun_prop)
  · exact hne x hx

/-- A cutoff that vanishes near `s = 0` and is `1` for `s ≥ 1/10`. -/
noncomputable def eta (s : ℝ) : ℝ := max 0 (min 1 (20 * s - 1))

lemma continuous_eta : Continuous eta := by unfold eta; fun_prop
lemma eta_nonneg (s : ℝ) : 0 ≤ eta s := le_max_left _ _
lemma eta_le_one (s : ℝ) : eta s ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma eta_one {s : ℝ} (h : 1/10 ≤ s) : eta s = 1 := by
  rw [eta, min_eq_left (by linarith)]; simp
lemma eta_zero {s : ℝ} (h : s ≤ 1/20) : eta s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The half-disc integral of a positive superharmonic function is controlled by its integral over
a box at a positive distance from the imaginary axis. -/
theorem hopf : ∃ C > 0, ∀ F Fs Fss Ft Ftt : ℝ → ℝ → ℝ, C2 F Fs Fss Ft Ftt →
    (∀ s, 0 ≤ s → ∀ t, 0 ≤ F s t) → (∀ s, 0 ≤ s → ∀ t, Fss s t + Ftt s t ≤ 0) →
    JJ F ≤ C * bx 0 5 (-3) 3 (fun s t => F s t * eta s) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 4)
    continuous_bh.continuousOn
  set G : ℝ := 16 * max B 1
  have hG : 0 < G := by positivity
  have hgG : ∀ s, 0 ≤ s → ∀ t, gg s t ≤ G := by
    intro s hs t
    rcases le_or_gt 4 (s ^ 2 + t ^ 2) with h | h
    · rw [gg_eq_zero h]; exact hG.le
    · have h1 : s ≤ 2 := by nlinarith [sq_nonneg t]
      have h2 := hB (s ^ 2 + t ^ 2) ⟨by positivity, h.le⟩
      rw [Real.norm_eq_abs] at h2
      have h3 := (le_abs_self _).trans (h2.trans (le_max_left B 1))
      calc gg s t ≤ 4 * 2 * 2 * max B 1 := by
            unfold gg
            have := ei_le (s ^ 2 + t ^ 2); have := ei_pos (s ^ 2 + t ^ 2)
            have := bh_nonneg (s ^ 2 + t ^ 2)
            gcongr
        _ = G := by ring
  refine ⟨G * 116641, by positivity, fun F Fs Fss Ft Ftt hF h0 h1 => ?_⟩
  set Q : ℝ → ℝ → ℝ := fun s t => max (9 - ((s - 2) ^ 2 + t ^ 2)) 0 with hQ
  have cQ : Continuous fun p : ℝ × ℝ => Q p.1 p.2 := by fun_prop
  have ds : ∀ s t : ℝ, HasDerivAt (fun s : ℝ => 9 - ((s - 2) ^ 2 + t ^ 2)) (-(2 * (s - 2))) s := by
    intro s t
    convert! ((((hasDerivAt_id s).sub_const 2).pow 2).add_const (t ^ 2)).const_sub 9 using 1
    simp
  have dt : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => 9 - ((s - 2) ^ 2 + t ^ 2)) (-(2 * t)) t := by
    intro s t
    convert! (((hasDerivAt_id t).pow 2).const_add ((s - 2) ^ 2)).const_sub 9 using 1
    simp
  have Qs : ∀ (m : ℕ) (s t : ℝ), HasDerivAt (fun s => Q s t ^ (m + 2))
      ((m + 2 : ℕ) * Q s t ^ (m + 1) * -(2 * (s - 2))) s := fun m s t =>
    (hasDerivAt_maxpow m _).comp s (ds s t)
  have Qt : ∀ (m : ℕ) (s t : ℝ), HasDerivAt (fun t => Q s t ^ (m + 2))
      ((m + 2 : ℕ) * Q s t ^ (m + 1) * -(2 * t)) t := fun m s t =>
    (hasDerivAt_maxpow m _).comp t (dt s t)
  have hk : C2 (fun s t => s * Q s t ^ 4)
      (fun s t => Q s t ^ 4 - 8 * s * (s - 2) * Q s t ^ 3)
      (fun s t => -16 * (s - 2) * Q s t ^ 3 - 8 * s * Q s t ^ 3 + 48 * s * (s - 2) ^ 2 * Q s t ^ 2)
      (fun s t => -8 * s * t * Q s t ^ 3)
      (fun s t => -8 * s * Q s t ^ 3 + 48 * s * t ^ 2 * Q s t ^ 2) := by
    constructor
    · intro s t
      convert! (hasDerivAt_id s).mul (Qs 2 s t) using 1
      simp; ring
    · intro s t
      have h2 : HasDerivAt (fun s : ℝ => 8 * s * (s - 2)) (16 * s - 16) s := by
        convert! ((hasDerivAt_id s).const_mul 8).mul ((hasDerivAt_id s).sub_const 2) using 1
        simp; ring
      convert! (Qs 2 s t).sub (h2.mul (Qs 1 s t)) using 1
      simp; ring
    · intro s t
      convert! (Qt 2 s t).const_mul s using 1
      simp; ring
    · intro s t
      convert! ((hasDerivAt_id t).const_mul (-8 * s)).mul (Qt 1 s t) using 1
      simp; ring
    all_goals fun_prop
  have hQ0 : ∀ {s t : ℝ}, 9 ≤ (s - 2) ^ 2 + t ^ 2 → Q s t = 0 := fun h =>
    max_eq_right (by linarith)
  have hg := green hF hk (R := 5) (S := 3) (by norm_num) (fun t => by simp)
    (fun t => by rw [hQ0 (by nlinarith [sq_nonneg t])]; simp)
    (fun t => by rw [hQ0 (by nlinarith [sq_nonneg t])]; simp)
    (fun s _ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hQ0 (by nlinarith [sq_nonneg (s - 2)])] <;> simp)
  set L : ℝ → ℝ → ℝ := fun s t => -16 * (s - 2) * Q s t ^ 3 - 8 * s * Q s t ^ 3 +
    48 * s * (s - 2) ^ 2 * Q s t ^ 2 + (-8 * s * Q s t ^ 3 + 48 * s * t ^ 2 * Q s t ^ 2) with hL
  have hQnn : ∀ s t, 0 ≤ Q s t := fun s t => le_max_right _ _
  have cF := hF.c; have cF1 := hF.css; have cF2 := hF.ctt
  have cL : Continuous fun p : ℝ × ℝ => L p.1 p.2 := by fun_prop
  have n1 : bx 0 5 (-3) 3 (fun s t => F s t * L s t) ≤ 0 := by
    rw [hg]
    have a1 : bx 0 5 (-3) 3 (fun s t => (Fss s t + Ftt s t) * (s * Q s t ^ 4)) ≤
        bx 0 5 (-3) 3 (fun _ _ => 0) := by
      refine bx_mono (by norm_num) (by norm_num) (by fun_prop) (by fun_prop) fun s hs t _ => ?_
      have := hQnn s t
      have h3 : 0 ≤ s * Q s t ^ 4 := mul_nonneg hs.1 (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (h1 s hs.1 t) h3
    have a2 : 0 ≤ ∫ t in (-3:ℝ)..3, F 0 t * (Q 0 t ^ 4 - 8 * 0 * (0 - 2) * Q 0 t ^ 3) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
      have := hQnn 0 t
      refine mul_nonneg (h0 0 le_rfl t) ?_
      simp; positivity
    have a3 : bx 0 5 (-3) 3 (fun _ _ => 0) = 0 := by simp [bx]
    linarith
  have pt : ∀ s ∈ Icc (0:ℝ) 5, ∀ t, gg s t ≤ G * L s t + G * 116641 * eta s := by
    intro s hs t
    have hs0 := hs.1
    have hη := eta_nonneg s
    have eL : L s t = 16 * Q s t ^ 2 * (2 * Q s t + s * (3 * ((s - 2) ^ 2 + t ^ 2) - 2 * Q s t)) := by
      simp only [hL]; ring
    rcases le_or_gt ((18:ℝ)/5) ((s - 2) ^ 2 + t ^ 2) with h | h
    · rcases le_or_gt 9 ((s - 2) ^ 2 + t ^ 2) with h9 | h9
      · rw [gg_eq_zero (by nlinarith), eL, hQ0 h9]; simp; positivity
      · have hQe : Q s t = 9 - ((s - 2) ^ 2 + t ^ 2) := max_eq_left (by linarith)
        have h5 : 0 ≤ s * (3 * ((s - 2) ^ 2 + t ^ 2) - 2 * Q s t) :=
          mul_nonneg hs0 (by rw [hQe]; linarith)
        have h6 : 32 * Q s t ^ 3 ≤ L s t := by
          rw [eL]; nlinarith [mul_nonneg (sq_nonneg (Q s t)) h5]
        rcases le_or_gt 4 (s ^ 2 + t ^ 2) with h4 | h4
        · rw [gg_eq_zero h4]
          have : 0 ≤ Q s t ^ 3 := pow_nonneg (hQnn s t) 3
          have : 0 ≤ L s t := by linarith
          positivity
        · have h7 : 1 ≤ Q s t := by rw [hQe]; nlinarith
          have h8 : 1 ≤ Q s t ^ 3 := one_le_pow₀ h7
          have : 1 ≤ L s t := by linarith
          calc gg s t ≤ G * 1 := by rw [mul_one]; exact hgG s hs0 t
            _ ≤ G * L s t := by gcongr
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h1 : 1/10 ≤ s := by nlinarith [sq_nonneg t]
      have hQ9 : Q s t ≤ 9 := max_le (by nlinarith [sq_nonneg t, sq_nonneg (s - 2)]) (by norm_num)
      have hq := hQnn s t
      have hq2 : Q s t ^ 2 ≤ 81 := by nlinarith
      have h10 : Q s t ^ 2 * (s * Q s t) ≤ 81 * (5 * 9) := by
        have := hs.2
        gcongr
      have h11 : -116640 ≤ L s t := by
        have h12 : 0 ≤ Q s t ^ 2 * (2 * Q s t + s * (3 * ((s - 2) ^ 2 + t ^ 2))) := by positivity
        rw [eL]; nlinarith
      rw [eta_one h1]
      have := hgG s hs0 t
      nlinarith
  have cg := continuous_gg; have ce := continuous_eta
  have s1 : JJ F ≤ bx 0 5 (-3) 3 (fun s t => F s t * gg s t) :=
    bx_mono_set (by fun_prop) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) fun s hs t _ => mul_nonneg (h0 s hs.1 t) (gg_nonneg hs.1 t)
  have s2 : bx 0 5 (-3) 3 (fun s t => F s t * gg s t) ≤ bx 0 5 (-3) 3
      (fun s t => G * (F s t * L s t) + G * 116641 * (F s t * eta s)) := by
    refine bx_mono (by norm_num) (by norm_num) (by fun_prop) (by fun_prop) fun s hs t _ => ?_
    have := mul_le_mul_of_nonneg_left (pt s hs t) (h0 s hs.1 t)
    linarith
  rw [bx_add (by fun_prop) (by fun_prop), bx_const_mul, bx_const_mul] at s2
  nlinarith

end BerndtssonZeros
