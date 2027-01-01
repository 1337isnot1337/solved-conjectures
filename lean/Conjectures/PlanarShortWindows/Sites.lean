import Conjectures.PlanarShortWindows.Limit

/-! # Missing one or two sites: asymptotic form -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι}

lemma pot_one (y x : Site) : pot {y} 0 x = pk (x - y) := by simp [pot]
lemma Umx_one (r : ℝ) (y : Site) : Umx r {y} 0 = al r + C₃ := by simp [Umx, lead]
lemma Umn_one (r : ℝ) (y : Site) : Umn r {y} 0 = al r - C₃ := by simp [Umn, lead]
lemma rU_one (r : ℝ) (y : Site) : rU r {y} 0 = 1 - (dd - 2 * eps r) / (al r + C₃) := by
  simp [rU, Umx_one]
lemma rL_one (r : ℝ) (y : Site) : rL r {y} 0 = 1 - (dd + 2 * eps r) / (al r - C₃) := by
  simp [rL, Umn_one]

lemma pk_le_near {r : ℝ} (h0 : 0 ≤ al r) {y : Site} (hy : nm y ≤ r) : pk y ≤ al r + C₀ := by
  have := pk_bd hy; rwa [abs_of_nonneg h0] at this

lemma one_sub_pow_le {x : ℝ} (h : x ≤ 1) (k : ℕ) : (1 - x) ^ k ≤ Real.exp (-(k * x)) := by
  have h1 := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) k
  rwa [← Real.exp_nat_mul, mul_neg] at h1

lemma le_one_sub_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
    Real.exp (-(k * (a / (b - a)))) ≤ (1 - a / b) ^ k := by
  have hb : 0 < b := by linarith
  have h1 : 0 < 1 - a / b := by rw [sub_pos, div_lt_one hb]; exact hab
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : 1 - (1 - a / b)⁻¹ = -(a / (b - a)) := by
    have : b - a ≠ 0 := by linarith
    field_simp; ring
  rw [h3] at h2
  have h4 := Real.exp_le_exp.2 h2
  rw [Real.exp_log h1] at h4
  have := pow_le_pow_left₀ (Real.exp_pos _).le h4 k
  rwa [← Real.exp_nat_mul, mul_neg] at this

/-- **First moment bound** for one site, from the start and from an exit, for any radius `r → ∞`. -/
lemma miss_one_le {r : ι → ℝ} (hr : Tendsto r l atTop) :
    ∀ᶠ i in l, ∀ y : Site, nm y ≤ r i / 2 → ∀ E : ℕ, 1 ≤ E →
      Pr (Miss (r i) {y} E st₀) ≤
        2 * Real.exp (-(((E - 1 : ℕ) : ℝ) * ((dd - 2 * eps (r i)) / (al (r i) + C₃)))) ∧
      ∀ s, Exit (r i) s → Pr (Miss (r i) {y} E s) ≤
        2 * Real.exp (-(((E - s.c : ℕ) : ℝ) * ((dd - 2 * eps (r i)) / (al (r i) + C₃)))) := by
  have he := (eps_tendsto hr).const_mul 2
  rw [mul_zero] at he
  filter_upwards [hr.eventually_ge_atTop 4, he.eventually_lt_const dd_pos,
    (al_tendsto.comp hr).eventually_ge_atTop (4 * C₃ + 4 * C₀ + dd)] with i h1 h2 h3
  intro y hy E hE
  have h3' : 4 * C₃ + 4 * C₀ + dd ≤ al (r i) := h3
  have hC := C₃_pos; have hC0 := C₀_nonneg; have hd := dd_pos
  have hE' := eps_nonneg (r := r i) (by linarith)
  have h4 := miss_le h1 (equi_one hy) (by rw [Umn_one]; linarith) h2.le hE
  rw [rU_one, Umn_one, Umx_one, pot_one, zero_sub, pk_neg] at h4
  have h5 : (dd - 2 * eps (r i)) / (al (r i) + C₃) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h6 : pk y / (al (r i) - C₃) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := pk_le_near (r := r i) (by linarith) (hy.trans (by linarith)); linarith
  have h7 : (al (r i) + C₃) / (al (r i) - C₃) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨h4.1.trans ?_, fun s hs => (h4.2 s hs).trans ?_⟩
  · rw [mul_comm]
    exact mul_le_mul h6 (one_sub_pow_le h5 _) (pow_nonneg (by linarith) _) (by norm_num)
  · rw [mul_comm]
    exact mul_le_mul h7 (one_sub_pow_le h5 _) (pow_nonneg (by linarith) _) (by norm_num)

/-- The radius `r = √m e^b` with `b → ∞` and `b = o(log m)`. -/
structure Mid (l : Filter ι) (m : ι → ℕ) (b r : ι → ℝ) : Prop where
  m_top : Tendsto m l atTop
  b_top : Tendsto b l atTop
  small : Tendsto (fun i => b i / Real.log (m i)) l (𝓝 0)
  r_eq : ∀ i, r i = √(m i) * Real.exp (b i)

namespace Mid
variable {m : ι → ℕ} {b r : ι → ℝ}

lemma mr (h : Mid l m b r) : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.m_top

lemma L_top (h : Mid l m b r) : Tendsto (fun i => Real.log (m i)) l atTop :=
  Real.tendsto_log_atTop.comp h.mr

lemma ev (h : Mid l m b r) : ∀ᶠ i in l, 2 ≤ m i ∧ 1 ≤ Real.log (m i) ∧ 1 ≤ b i := by
  filter_upwards [h.m_top.eventually_ge_atTop 2, h.L_top.eventually_ge_atTop 1,
    h.b_top.eventually_ge_atTop 1] with i h1 h2 h3 using ⟨h1, h2, h3⟩

lemma log_r (h : Mid l m b r) : ∀ᶠ i in l, Real.log (r i) = Real.log (m i) / 2 + b i := by
  filter_upwards [h.ev] with i hi
  have : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  rw [h.r_eq, Real.log_mul (Real.sqrt_pos.2 this).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_sqrt this.le]

lemma r_ge (h : Mid l m b r) : ∀ᶠ i in l, √(m i) ≤ r i := by
  filter_upwards [h.ev] with i hi
  rw [h.r_eq]
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (by linarith [hi.2.2]))

lemma r_top (h : Mid l m b r) : Tendsto r l atTop :=
  tendsto_atTop_mono' l h.r_ge (Real.tendsto_sqrt_atTop.comp h.mr)

/-- `al r / log m → 1/π`. -/
lemma al_lim (h : Mid l m b r) : Tendsto (fun i => al (r i) / Real.log (m i)) l (𝓝 (κ / 2)) := by
  have h1 := ((h.small.const_add (1 / 2)).const_mul κ).add (h.L_top.inv_tendsto_atTop.const_mul c₀)
  rw [mul_zero, add_zero, add_zero] at h1
  refine (h1.congr' ?_).trans (le_of_eq (by ring_nf))
  filter_upwards [h.ev, h.log_r] with i hi hr
  have : Real.log (m i) ≠ 0 := by linarith [hi.2.1]
  simp only [Pi.inv_apply]; unfold al; rw [hr]; field_simp

lemma eps_lim (h : Mid l m b r) : Tendsto (fun i => Real.log (m i) ^ 2 * eps (r i)) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / √x) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)), ← Real.rpow_mul hx.le]
    norm_num
  have h2 := (h1.comp h.mr).const_mul (2 * C₀ + 2 * κ)
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [h.r_top.eventually_ge_atTop 0] with i hi
    exact mul_nonneg (sq_nonneg _) (eps_nonneg hi)
  · filter_upwards [h.r_ge, h.ev] with i hi h3
    have h4 : 0 < √(m i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m i))
    have h5 := eps_anti h4 hi
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [Function.comp, eps]; ring

end Mid

/-- The rate for one site. -/
lemma rate_lim {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) (C : ℝ) :
    Tendsto (fun i => (dd - 2 * eps (r i)) / (al (r i) + C) * Real.log (m i)) l (𝓝 cc) := by
  have he := (eps_tendsto h.r_top).const_mul 2 |>.const_sub dd
  have h1 := h.al_lim.add (h.L_top.inv_tendsto_atTop.const_mul C)
  have h2 := he.div h1 (by have := κ_pos; rw [mul_zero, add_zero]; positivity)
  refine (h2.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [h.ev, (al_tendsto.comp h.r_top).eventually_gt_atTop (-C)] with i hi hal
    have h3 : Real.log (m i) ≠ 0 := by linarith [hi.2.1]
    have h4 : al (r i) + C ≠ 0 := by have : -C < al (r i) := hal; linarith
    simp only [Pi.div_apply, Pi.inv_apply]
    rw [← div_eq_mul_inv, ← add_div, div_div_eq_mul_div, div_mul_eq_mul_div]
  · congr 1; rw [mul_zero, mul_zero, add_zero, sub_zero, cc_eq]; unfold κ; field_simp

/-- **First moment bound, leading order.** -/
lemma miss_first {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ y : Site, nm y ≤ r i / 2 → ∀ E : ℕ, 1 ≤ E →
      Pr (Miss (r i) {y} E st₀) ≤
        2 * Real.exp (-(((E - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i)))) ∧
      ∀ s, Exit (r i) s → Pr (Miss (r i) {y} E s) ≤
        2 * Real.exp (-(((E - s.c : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i)))) := by
  have hcc := cc_pos
  filter_upwards [miss_one_le h.r_top, h.ev,
    (rate_lim h C₃).eventually_const_lt (show (1 - η) * cc < cc by nlinarith)] with i h1 h2 h3 y hy E hE
  have hL : 0 < Real.log (m i) := by linarith [h2.2.1]
  have h4 : (1 - η) * cc / Real.log (m i) ≤ (dd - 2 * eps (r i)) / (al (r i) + C₃) := by
    rw [div_le_iff₀ hL]; exact h3.le
  obtain ⟨h5, h6⟩ := h1 y hy E hE
  refine ⟨h5.trans ?_, fun s hs => (h6 s hs).trans ?_⟩ <;> gcongr

/-- `k (1 + b) = o(L²)`: the rates agree to the precision needed. -/
lemma fine_rate {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) {k : ι → ℕ}
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) (s C : ℝ) :
    Tendsto (fun i => k i * ((dd + s * eps (r i)) / (al (r i) + C) - cc / Real.log (m i))) l (𝓝 0) := by
  have h1 := h.al_lim.add (h.L_top.inv_tendsto_atTop.const_mul C)
  rw [mul_zero, add_zero] at h1
  have h1' := h1.inv₀ (by have := κ_pos; positivity)
  -- `k/L² → 0`
  have hk1 : Tendsto (fun i => (k i : ℝ) / Real.log (m i) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hk
    filter_upwards [h.ev] with i hi
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hi.2.2])
  have hk2 : Tendsto (fun i => (k i : ℝ) * b i / Real.log (m i) ^ 2) l (𝓝 0) := by
    have := hk.sub hk1
    rw [sub_zero] at this
    exact this.congr fun i => by ring
  have t1 := ((hk1.mul h.eps_lim).mul h1').const_mul s |>.mul h.L_top.inv_tendsto_atTop
  have t2 := ((hk2.const_mul κ).add (hk1.const_mul (c₀ + C))).mul h1' |>.const_mul cc
  have t := t1.sub t2
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [h.ev, h.log_r, (al_tendsto.comp h.r_top).eventually_gt_atTop (-C)] with i hi hlr hal
  have h3 : Real.log (m i) ≠ 0 := by linarith [hi.2.1]
  have h4 : al (r i) + C ≠ 0 := by have : -C < al (r i) := hal; linarith
  have e : (al (r i) / Real.log (m i) + C * (Real.log (m i))⁻¹)⁻¹ = Real.log (m i) / (al (r i) + C) := by
    rw [← div_eq_mul_inv, ← add_div, inv_div]
  simp only [Pi.inv_apply]
  rw [e]
  have h5 : cc * (al (r i) + C) = dd * Real.log (m i) + cc * (κ * b i + (c₀ + C)) := by
    have h6 : cc * κ = 2 * dd := by rw [cc_eq]; unfold κ; field_simp
    unfold al; rw [hlr]; linear_combination (Real.log (m i) / 2) * h6
  field_simp
  linear_combination (k i : ℝ) * h5

/-- The leading probability `exp (-c k / log m)` of missing a site. -/
noncomputable def pm (m k : ℕ) : ℝ := Real.exp (-(k * (cc / Real.log m)))

lemma pm_pos (m k : ℕ) : 0 < pm m k := Real.exp_pos _

lemma ev_le_of_lim {f : ι → ℝ} {a x : ℝ} (h : Tendsto f l (𝓝 a)) (hx : a < x) : ∀ᶠ i in l, f i ≤ x :=
  (h.eventually_lt_const hx).mono fun _ => le_of_lt

lemma ev_ge_of_lim {f : ι → ℝ} {a x : ℝ} (h : Tendsto f l (𝓝 a)) (hx : x < a) : ∀ᶠ i in l, x ≤ f i :=
  (h.eventually_const_lt hx).mono fun _ => le_of_lt

/-- **One site, upper bound** at leading order. -/
lemma one_up {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) {k : ι → ℕ} (hk1 : ∀ i, 1 ≤ k i)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y : Site, nm y ≤ r i / 2 → Pr (Miss (r i) {y} (k i) st₀) ≤ (1 + δ) * pm (m i) (k i) := by
  have hC := C₃_pos; have hC0 := C₀_nonneg
  have h1 := fine_rate h hk (-2) C₃
  have h2 : Tendsto (fun i => (dd - 2 * eps (r i)) / (al (r i) + C₃)) l (𝓝 0) :=
    ((eps_tendsto h.r_top).const_mul 2 |>.const_sub dd).div_atTop
      (tendsto_atTop_add_const_right _ _ (al_tendsto.comp h.r_top))
  have h3 : Tendsto (fun i => (al (r i) + C₀) / (al (r i) - C₃) *
      Real.exp ((dd - 2 * eps (r i)) / (al (r i) + C₃) -
        k i * ((dd + -2 * eps (r i)) / (al (r i) + C₃) - cc / Real.log (m i)))) l (𝓝 1) := by
    have a1 : Tendsto (fun i => (al (r i) + C₀) / (al (r i) - C₃)) l (𝓝 1) := by
      have a2 := h.al_lim.add (h.L_top.inv_tendsto_atTop.const_mul C₀)
      have a3 := h.al_lim.sub (h.L_top.inv_tendsto_atTop.const_mul C₃)
      have hk2 : κ / 2 ≠ 0 := by have := κ_pos; positivity
      have a4 := a2.div a3 (by rw [mul_zero, sub_zero]; exact hk2)
      rw [mul_zero, mul_zero, add_zero, sub_zero, div_self hk2] at a4
      refine a4.congr' ?_
      filter_upwards [h.ev] with i hi
      have h3 : Real.log (m i) ≠ 0 := by linarith [hi.2.1]
      simp only [Pi.div_apply, Pi.inv_apply]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← add_div, ← sub_div, div_div_div_cancel_right₀ h3]
    have a5 := a1.mul ((Real.continuous_exp.tendsto _).comp (h2.sub h1))
    simpa using a5
  filter_upwards [h.ev, h.r_top.eventually_ge_atTop 4,
    ((eps_tendsto h.r_top).const_mul 2).eventually_lt_const (show 2 * 0 < dd by have := dd_pos; linarith),
    (al_tendsto.comp h.r_top).eventually_ge_atTop (C₃ + dd + 1),
    ev_le_of_lim h3 (show (1 : ℝ) < 1 + δ by linarith)] with i hi hr4 he hal h6 y hy
  have hal' : C₃ + dd + 1 ≤ al (r i) := hal
  have hd := dd_pos
  have he0 := eps_nonneg (r := r i) (by linarith)
  have h7 := (miss_le hr4 (equi_one hy) (by rw [Umn_one]; linarith) he.le (hk1 i)).1
  rw [rU_one, Umn_one, pot_one, zero_sub, pk_neg] at h7
  have hx1 : (dd - 2 * eps (r i)) / (al (r i) + C₃) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h8 := one_sub_pow_le hx1 (k i - 1)
  have h9 : pk y / (al (r i) - C₃) ≤ (al (r i) + C₀) / (al (r i) - C₃) :=
    div_le_div_of_nonneg_right (pk_le_near (by linarith) (hy.trans (by linarith))) (by linarith)
  refine (h7.trans (mul_le_mul h8 h9 (div_nonneg (pk_nonneg _) (by linarith)) (Real.exp_pos _).le)).trans ?_
  have h10 := mul_le_mul_of_nonneg_right h6 (pm_pos (m i) (k i)).le
  refine le_trans (le_of_eq ?_) h10
  rw [pm, mul_assoc ((al (r i) + C₀) / (al (r i) - C₃)), ← Real.exp_add, mul_comm]
  congr 2
  have : ((k i - 1 : ℕ) : ℝ) = k i - 1 := by rw [Nat.cast_sub (hk1 i)]; simp
  rw [this]; ring

/-- **One site, lower bound** at leading order, away from the origin. -/
lemma one_low {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) {k : ι → ℕ} (hk1 : ∀ i, 1 ≤ k i)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y : Site, √(m i) * Real.exp (-b i) < nm y → nm y ≤ r i / 2 →
      (1 - δ) * pm (m i) (k i) ≤ Pr (Miss (r i) {y} (k i) st₀) := by
  have hC := C₃_pos; have hC0 := C₀_nonneg
  have h1 := fine_rate h hk 2 (-(C₃ + dd + 1))
  have h3 : Tendsto (fun i => (κ * (Real.log (m i) / 2 - b i) + c₀ - C₀) / (al (r i) + C₃) *
      Real.exp (-(k i * ((dd + 2 * eps (r i)) / (al (r i) + -(C₃ + dd + 1)) - cc / Real.log (m i)))))
      l (𝓝 1) := by
    have a1 : Tendsto (fun i => (κ * (Real.log (m i) / 2 - b i) + c₀ - C₀) / (al (r i) + C₃)) l (𝓝 1) := by
      have a2 := ((h.small.const_sub (1 / 2)).const_mul κ).add
        (h.L_top.inv_tendsto_atTop.const_mul (c₀ - C₀))
      have a3 := h.al_lim.add (h.L_top.inv_tendsto_atTop.const_mul C₃)
      have hk2 : κ / 2 ≠ 0 := by have := κ_pos; positivity
      have a4 := a2.div a3 (by rw [mul_zero, add_zero]; exact hk2)
      rw [mul_zero, mul_zero, add_zero, add_zero, sub_zero,
        show κ * (1 / 2) = κ / 2 by ring, div_self hk2] at a4
      refine a4.congr' ?_
      filter_upwards [h.ev] with i hi
      have h3 : Real.log (m i) ≠ 0 := by linarith [hi.2.1]
      simp only [Pi.div_apply, Pi.inv_apply]
      have e1 : κ * (1 / 2 - b i / Real.log (m i)) + (c₀ - C₀) * (Real.log (m i))⁻¹ =
          (κ * (Real.log (m i) / 2 - b i) + c₀ - C₀) / Real.log (m i) := by field_simp; ring
      rw [e1, ← div_eq_mul_inv, ← add_div, div_div_div_cancel_right₀ h3]
    have a5 := a1.mul ((Real.continuous_exp.tendsto _).comp h1.neg)
    simpa using a5
  filter_upwards [h.ev, h.r_top.eventually_ge_atTop 4,
    ((eps_tendsto h.r_top).const_mul 2).eventually_lt_const (show 2 * 0 < min dd 1 by
      have := dd_pos; rw [mul_zero]; exact lt_min this one_pos),
    (al_tendsto.comp h.r_top).eventually_ge_atTop (5 * C₃ + dd + 2),
    ev_ge_of_lim h3 (show 1 - δ < (1 : ℝ) by linarith)] with i hi hr4 he hal h6 y hy1 hy
  have hal' : 5 * C₃ + dd + 2 ≤ al (r i) := hal
  have hd := dd_pos
  have he0 := eps_nonneg (r := r i) (by linarith)
  have he1 : 2 * eps (r i) < 1 := he.trans_le (min_le_right _ _)
  have h7 := (miss_ge hr4 (equi_one hy) (by rw [Umn_one]; simp; linarith) (by rw [Umn_one]; linarith)
    (he.le.trans (min_le_left _ _)) (hk1 i)).1
  rw [rL_one, Umx_one, pot_one, zero_sub, pk_neg] at h7
  have h8 := le_one_sub_pow (a := dd + 2 * eps (r i)) (b := al (r i) - C₃) (by linarith) (by linarith) (k i - 1)
  have hm0 : 0 < √(m i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m i))
  have hlow : 0 < √(m i : ℝ) * Real.exp (-b i) := mul_pos hm0 (Real.exp_pos _)
  have hy0 : y ≠ 0 := by rintro rfl; rw [nm_zero] at hy1; linarith
  have h9 : (κ * (Real.log (m i) / 2 - b i) + c₀ - C₀) / (al (r i) + C₃) ≤ pk y / (al (r i) + C₃) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have a1 := (abs_le.1 (pk_asymp hy0)).1
    have a2 : C₀ / nm y ≤ C₀ := div_le_self C₀_nonneg (one_le_nm hy0)
    have a3 := al_mono hlow hy1.le
    have a4 : al (√(m i : ℝ) * Real.exp (-b i)) = κ * (Real.log (m i) / 2 - b i) + c₀ := by
      unfold al
      rw [Real.log_mul hm0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt (Nat.cast_nonneg _)]
      ring
    linarith
  have h10 : 0 ≤ pk y / (al (r i) + C₃) := div_nonneg (pk_nonneg _) (by linarith)
  have h11 : Real.exp (-(k i * ((dd + 2 * eps (r i)) / (al (r i) + -(C₃ + dd + 1))))) ≤
      Real.exp (-(((k i - 1 : ℕ) : ℝ) * ((dd + 2 * eps (r i)) / (al (r i) - C₃ - (dd + 2 * eps (r i)))))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul (by exact_mod_cast Nat.sub_le _ _) ?_ ?_ (Nat.cast_nonneg _)))
    · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right (h11.trans h8) h10) h7)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le)
  have h12 := mul_le_mul_of_nonneg_right h6 (pm_pos (m i) (k i)).le
  refine h12.trans (le_of_eq ?_)
  rw [pm, mul_assoc, ← Real.exp_add, mul_comm]
  congr 2; ring

/-- The exponent `λ` of the pair correlation. -/
noncomputable def lam₂ (m k : ℕ) : ℝ := 16 * dd / κ * (k / Real.log m ^ 2)

lemma lam₂_nonneg (m k : ℕ) : 0 ≤ lam₂ m k := by
  have := dd_pos; have := κ_pos; unfold lam₂; positivity

/-- The comparison of exponents for a pair. -/
lemma pair_exponent {K d c L U b lg k e C₅ : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 1 ≤ L)
    (hU : K / 4 * L ≤ U) (hk : 0 ≤ k) (he : 0 ≤ e) (hlg : 0 ≤ lg) (hb : 0 ≤ b) (hC₅ : 0 ≤ C₅)
    (h : c * U - d * L ≤ 2 * d * lg + 4 * d * b + C₅) :
    -((k - 1) * (2 * (d - 2 * e) / U)) ≤ -(2 * (k * (c / L))) + 16 * d / K * (k / L ^ 2) * lg +
      (8 / K * (4 * d * (k * b / L ^ 2) + C₅ * (k / L ^ 2)) + 8 * d / K * L⁻¹ +
        16 / K * (k / L ^ 2 * (L ^ 2 * e))) := by
  have hL0 : 0 < L := by linarith
  have hKL : 0 < K * L := by positivity
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hKU : K * L ≤ 4 * U := by linarith
  have c10 : 2 * k * (c / L) - 2 * k * d / U ≤ 8 * k / (K * L ^ 2) * (2 * d * lg + 4 * d * b + C₅) := by
    have d1 : 2 * k * (c / L) - 2 * k * d / U = 2 * k / (L * U) * (c * U - d * L) := by field_simp
    rw [d1]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hKU (by positivity : 0 ≤ 2 * k * L)
    linarith
  have c11 : 2 * d / U ≤ 8 * d / K * L⁻¹ := by
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hU0 hKL]
    have h1 := mul_le_mul_of_nonneg_left hKU (by positivity : 0 ≤ 2 * d)
    linarith
  have c12 : 4 * k * e / U ≤ 16 / K * (k / L ^ 2 * (L ^ 2 * e)) := by
    have d1 : 16 / K * (k / L ^ 2 * (L ^ 2 * e)) = 16 * k * e / K := by field_simp
    rw [d1, div_le_div_iff₀ hU0 hK]
    have h2 : K ≤ 4 * U := (le_mul_of_one_le_right hK.le hL).trans hKU
    have h1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * k * e)
    linarith
  have c13 : -((k - 1) * (2 * (d - 2 * e) / U)) =
      -(2 * k * d / U) + 2 * d / U + 4 * k * e / U - 4 * e / U := by ring
  have c14 : 0 ≤ 4 * e / U := by positivity
  have c15 : 8 * k / (K * L ^ 2) * (2 * d * lg + 4 * d * b + C₅) = 16 * d / K * (k / L ^ 2) * lg +
      8 / K * (4 * d * (k * b / L ^ 2) + C₅ * (k / L ^ 2)) := by field_simp; ring
  rw [c13]; linarith

lemma exp_convex_bound {q x : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hx : 0 < x) :
    Real.exp (q * max 0 (Real.log x)) ≤ 1 + q * x := by
  have e1 := convexOn_exp.2 (mem_univ (max 0 (Real.log x))) (mem_univ 0) h0
    (by linarith : 0 ≤ 1 - q) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at e1
  have e2 : Real.exp (max 0 (Real.log x)) ≤ 1 + x := by
    rcases le_total 0 (Real.log x) with e3 | e3
    · rw [max_eq_right e3, Real.exp_log hx]; linarith
    · rw [max_eq_left e3, Real.exp_zero]; linarith
  have := mul_le_mul_of_nonneg_left e2 h0
  linarith

/-- **Two sites, upper bound.** -/
lemma two_up {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) {k : ι → ℕ} (hk1 : ∀ i, 1 ≤ k i)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y z : Site, y ≠ z → nm y ≤ r i / 2 → nm z ≤ r i / 2 →
      Pr (Miss (r i) {y, z} (k i) st₀) ≤
        (1 + δ) * pm (m i) (k i) ^ 2 * (1 + lam₂ (m i) (k i) * (√(m i) / nm (y - z))) := by
  have hC := C₃_pos; have hC0 := C₀_nonneg; have hκ := κ_pos; have hd := dd_pos; have hcc := cc_pos
  set C₅ := |cc * (c₀ + 2 * C₃ + C₀)| with hC5
  have hk1' : Tendsto (fun i => (k i : ℝ) / Real.log (m i) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hk
    filter_upwards [h.ev] with i hi
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hi.2.2])
  have hk2 : Tendsto (fun i => (k i : ℝ) * b i / Real.log (m i) ^ 2) l (𝓝 0) := by
    have := hk.sub hk1'
    rw [sub_zero] at this
    exact this.congr fun i => by ring
  have hLi := h.L_top.inv_tendsto_atTop
  have hkε := hk1'.mul h.eps_lim
  -- the total error in the exponent
  let err : ι → ℝ := fun i => 8 / κ * (4 * dd * (k i * b i / Real.log (m i) ^ 2) + C₅ * (k i / Real.log (m i) ^ 2)) +
    8 * dd / κ * (Real.log (m i))⁻¹ +
    16 / κ * (k i / Real.log (m i) ^ 2 * (Real.log (m i) ^ 2 * eps (r i)))
  have herr : Tendsto err l (𝓝 0) := by
    have := (((hk2.const_mul (4 * dd)).add (hk1'.const_mul C₅)).const_mul (8 / κ)).add
      (hLi.const_mul (8 * dd / κ)) |>.add (hkε.const_mul (16 / κ))
    simpa using this
  have hpre : Tendsto (fun i => (1 + 8 * (2 * C₀ + 2 * C₃) / κ * (Real.log (m i))⁻¹) * Real.exp (err i)) l (𝓝 1) := by
    have := ((hLi.const_mul (8 * (2 * C₀ + 2 * C₃) / κ)).const_add 1).mul
      ((Real.continuous_exp.tendsto _).comp herr)
    simpa using this
  have hlam : Tendsto (fun i => lam₂ (m i) (k i)) l (𝓝 0) := by
    have := hk1'.const_mul (16 * dd / κ); rwa [mul_zero] at this
  filter_upwards [h.ev, h.r_top.eventually_ge_atTop 4, h.log_r,
    ((eps_tendsto h.r_top).const_mul 2).eventually_lt_const (show 2 * 0 < dd by linarith),
    (al_tendsto.comp h.r_top).eventually_ge_atTop (2 * C₃ + 2 * C₀ + 2 * dd + 1),
    ev_ge_of_lim h.al_lim (show κ / 4 < κ / 2 by linarith),
    h.L_top.eventually_ge_atTop (8 * (C₀ + 2 * C₃) / κ),
    ev_le_of_lim hpre (show (1 : ℝ) < 1 + δ by linarith),
    ev_le_of_lim hlam zero_lt_one] with i hi hr4 hlr he hal hal2 hL8 h6 hl1 y z hyz hy hz
  set L := Real.log (m i) with hL
  have hL0 : 0 < L := by linarith [hi.2.1]
  have hal' : 2 * C₃ + 2 * C₀ + 2 * dd + 1 ≤ al (r i) := hal
  have he0 := eps_nonneg (r := r i) (by linarith)
  have hm0 : 0 < √(m i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m i))
  have hwne : y - z ≠ 0 := sub_ne_zero.2 hyz
  set a := pk (y - z) with ha
  set w := nm (y - z) with hw
  have hw1 : 1 ≤ w := one_le_nm hwne
  have hwr : w ≤ r i := (nm_sub_le y z).trans (by linarith)
  have hal3 : κ / 4 * L ≤ al (r i) := by rwa [le_div_iff₀ hL0] at hal2
  have hL8' : 8 * (C₀ + 2 * C₃) ≤ κ * L := by rw [div_le_iff₀ hκ] at hL8; linarith
  have ha1 : a ≤ al (r i) + C₀ := pk_le_near (by linarith) hwr
  have ha2 : κ * Real.log w + c₀ - C₀ ≤ a := by
    have a1 := (abs_le.1 (pk_asymp hwne)).1
    have a2 : C₀ / nm (y - z) ≤ C₀ := div_le_self C₀_nonneg hw1
    change -_ ≤ a - (κ * Real.log w + c₀) at a1
    linarith
  have hcard : ((({y, z} : Finset Site).card : ℕ) : ℝ) = 2 := by rw [Finset.card_pair hyz]; norm_num
  have hUx : Umx (r i) {y, z} a = 2 * al (r i) - a + 2 * C₃ := by rw [Umx, lead, hcard]
  have hUn : Umn (r i) {y, z} a = 2 * al (r i) - a - 2 * C₃ := by rw [Umn, lead, hcard]
  have hpot : pot {y, z} a 0 = pk y + pk z - a := by
    rw [pot, Finset.sum_pair hyz]; simp [pk_neg]
  have hC03 : C₀ ≤ C₃ := by unfold C₃; linarith [C₁_nonneg]
  have hUn1 : κ / 8 * L ≤ Umn (r i) {y, z} a := by rw [hUn]; linarith
  have hUx1 : κ / 4 * L ≤ Umx (r i) {y, z} a := by rw [hUx]; linarith
  have hUn0 : 0 < Umn (r i) {y, z} a := by rw [hUn]; linarith
  have h7 := (miss_le hr4 (equi_two hy hz hyz) hUn0 he.le (hk1 i)).1
  rw [← ha, hpot, rU, hcard] at h7
  set U := Umx (r i) {y, z} a with hU
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hUx1
  have hx1 : 2 * (dd - 2 * eps (r i)) / U ≤ 1 := by rw [div_le_one hU0, hUx]; linarith
  have h8 := one_sub_pow_le hx1 (k i - 1)
  have h9 : (pk y + pk z - a) / Umn (r i) {y, z} a ≤ 1 + 8 * (2 * C₀ + 2 * C₃) / κ * L⁻¹ := by
    have b1 := pk_le_near (r := r i) (by linarith) (hy.trans (by linarith))
    have b2 := pk_le_near (r := r i) (by linarith) (hz.trans (by linarith))
    calc _ ≤ (Umn (r i) {y, z} a + (2 * C₀ + 2 * C₃)) / Umn (r i) {y, z} a :=
          div_le_div_of_nonneg_right (by rw [hUn]; linarith) hUn0.le
      _ = 1 + (2 * C₀ + 2 * C₃) / Umn (r i) {y, z} a := by rw [add_div, div_self hUn0.ne']
      _ ≤ 1 + (2 * C₀ + 2 * C₃) / (κ / 8 * L) := by gcongr
      _ = _ := by field_simp
  -- the exponent
  set lg := max 0 (Real.log (√(m i : ℝ) / w)) with hlg
  have hw0 : 0 < w := by linarith
  have hexp : -(((k i - 1 : ℕ) : ℝ) * (2 * (dd - 2 * eps (r i)) / U)) ≤
      -(2 * (k i * (cc / L))) + lam₂ (m i) (k i) * lg + err i := by
    have c1 : ((k i - 1 : ℕ) : ℝ) = k i - 1 := by rw [Nat.cast_sub (hk1 i)]; simp
    have c2 : cc * U - dd * L ≤ 2 * dd * lg + 4 * dd * b i + C₅ := by
      have c3 : Real.log (√(m i : ℝ) / w) = L / 2 - Real.log w := by
        rw [Real.log_div hm0.ne' hw0.ne', Real.log_sqrt (Nat.cast_nonneg _)]
      have c4 := le_max_right 0 (Real.log (√(m i : ℝ) / w))
      rw [← hlg, c3] at c4
      have c5 : cc * κ = 2 * dd := by rw [cc_eq]; unfold κ; field_simp
      have c6 : al (r i) = κ * (L / 2 + b i) + c₀ := by unfold al; rw [hlr]
      have c7 := le_abs_self (cc * (c₀ + 2 * C₃ + C₀))
      rw [← hC5] at c7
      have c8 := mul_le_mul_of_nonneg_left ha2 hcc.le
      have c9 := mul_le_mul_of_nonneg_left c4 (by linarith : 0 ≤ 2 * dd)
      rw [hUx, c6]
      have c10 : cc * (2 * (κ * (L / 2 + b i) + c₀) - a + 2 * C₃) =
          (cc * κ) * (L + 2 * b i) + cc * (2 * c₀ + 2 * C₃) - cc * a := by ring
      have c11 : cc * (κ * Real.log w + c₀ - C₀) = (cc * κ) * Real.log w + cc * (c₀ - C₀) := by ring
      rw [c11, c5] at c8
      rw [c10, c5]
      linarith
    rw [c1]
    exact pair_exponent hκ hd hi.2.1 hUx1 (Nat.cast_nonneg _) he0 (le_max_left _ _)
      (by linarith [hi.2.2]) (abs_nonneg _) c2
  have hconv : Real.exp (lam₂ (m i) (k i) * lg) ≤ 1 + lam₂ (m i) (k i) * (√(m i) / w) :=
    exp_convex_bound (lam₂_nonneg _ _) hl1 (by positivity)
  refine (h7.trans (mul_le_mul h8 h9 ?_ (Real.exp_pos _).le)).trans ?_
  · rw [← hpot]
    exact div_nonneg (pot_nonneg hr4 (equi_two hy hz hyz) hUn0.le (by rw [nm_zero]; linarith)) hUn0.le
  have hpre0 : 0 ≤ 1 + 8 * (2 * C₀ + 2 * C₃) / κ * L⁻¹ := by positivity
  calc _ ≤ Real.exp (-(2 * (k i * (cc / L))) + lam₂ (m i) (k i) * lg + err i) *
        (1 + 8 * (2 * C₀ + 2 * C₃) / κ * L⁻¹) := by gcongr
    _ = ((1 + 8 * (2 * C₀ + 2 * C₃) / κ * L⁻¹) * Real.exp (err i)) * pm (m i) (k i) ^ 2 *
        Real.exp (lam₂ (m i) (k i) * lg) := by
      rw [pm, ← hL, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; push_cast
      rw [show 2 * -(k i * (cc / L)) = -(2 * (k i * (cc / L))) by ring]; ring
    _ ≤ _ := by
      have := pm_pos (m i) (k i)
      gcongr

end PlanarShortWindows
