import Conjectures.ExcursionCoverage.Transforms
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The rate `I(x)`: existence of the minimizer and uniform estimates -/

open MeasureTheory Set

namespace ExcursionCoverage

lemma quot_aux1 {p q : ℝ} (b : ℝ) (hq : q ≠ 0) : p / b = q / b * (p / q) := by field_simp

lemma quot_aux2 {p q : ℝ} (hq : q ≠ 0) : 1 - p / q = (q - p) / q := by field_simp

lemma quot_aux4 {z d : ℝ} (c h : ℝ) (hz : z ≠ 0) (hd : d ≠ 0) :
    c * h / d = z * (c / d / z * h) := by field_simp

lemma quot_aux3 {p q : ℝ} (hq : q ≠ 0) : p / q - 1 = (p - q) / q := by field_simp

/-- `a = x / (1 - x)`. -/
noncomputable def ax (x : ℝ) : ℝ := x / (1 - x)

lemma ax_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) : ax x ≤ ax y := by
  have h1 : 0 < 1 - y := by linarith
  unfold ax; exact div_le_div₀ (hx.trans h) h h1 (by linarith)

lemma ax_sub {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) : y - x ≤ ax y - ax x := by
  have h1 : 0 < 1 - y := by linarith
  have h2 : 0 < 1 - x := by linarith
  have : ax y - ax x = (y - x) / ((1 - y) * (1 - x)) := by unfold ax; field_simp; ring
  rw [this, le_div_iff₀ (by positivity)]
  refine mul_le_of_le_one_right (by linarith) ?_
  nlinarith

lemma ax_sub_le {x y x1 : ℝ} (h : x ≤ y) (hy : y ≤ x1) (h1 : x1 < 1) :
    ax y - ax x ≤ (y - x) / (1 - x1) ^ 2 := by
  have h1 : 0 < 1 - y := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h3 : 0 < 1 - x1 := by linarith
  have : ax y - ax x = (y - x) / ((1 - y) * (1 - x)) := by unfold ax; field_simp; ring
  rw [this, sq]
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  exact mul_le_mul (by linarith) (by linarith) h3.le h1.le

lemma ax_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < ax x := div_pos h0 (by linarith)

lemma F_contOn {t0 : ℝ} (h0 : 0 < t0) : ContinuousOn F (Ici t0) := by
  refine LipschitzOnWith.continuousOn (K := (1 / t0).toNNReal)
    (LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_)
  rw [Real.coe_toNNReal _ (by positivity)]
  have key : ∀ a b : ℝ, t0 ≤ a → a ≤ b → dist (F a) (F b) ≤ 1 / t0 * dist a b := by
    intro a b ha hab
    rw [dist_comm a, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (by linarith [F_anti (h0.le.trans ha) hab]), abs_of_nonneg (by linarith)]
    refine (F_sub_le h0 ha hab).trans (by rw [div_mul_eq_mul_div, one_mul])
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [dist_comm, dist_comm a]; exact key b a hb h

lemma mx_nonneg {x s : ℝ} (h0 : 0 < x) (h1 : x < 1) (hs : 0 < s) (hB : B s < 1) : 0 < mx x s :=
  div_pos (F_pos (mul_nonneg (ax_pos h0 h1).le hs.le)) (by linarith)

/-- For small `s` the quotient is smaller than one. -/
lemma exists_mx_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ s, 0 < s ∧ B s < 1 ∧ mx x s < 1 := by
  have ha := ax_pos h0 h1
  set a := ax x
  -- choose `s = min (1/4) (min (1/a) (a/64))`-like
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ : ∃ s > 0, s ≤ 1 / 4 ∧ a * s ≤ 1 ∧ s < a / 64 := by
    refine ⟨min (1 / 4) (min (1 / a) (a / 128)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have : min (1 / 4) (min (1 / a) (a / 128)) ≤ 1 / a :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ a * (1 / a) := by gcongr
        _ = 1 := by field_simp
    · have : min (1 / 4) (min (1 / a) (a / 128)) ≤ a / 128 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
  have hB : B s ≤ 3 * s := by
    refine (B_le hs0.le).trans ?_
    have : Real.exp s ≤ 3 :=
      (Real.exp_le_exp.2 (by linarith : s ≤ 1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    nlinarith
  have hB1 : B s < 1 := by linarith
  refine ⟨s, hs0, hB1, ?_⟩
  rw [mx, div_lt_one (by linarith)]
  have h2 := F_le_small (t := a * s) (by positivity) hs2
  have h3 : 8 * s < √(a * s) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  change F (a * s) < _
  linarith

/-- The minimizers, uniformly for `x` in a compact subinterval of `(0, 1)`. -/
lemma opt {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ s0 s1 δ : ℝ, 0 < s0 ∧ s0 ≤ s1 ∧ 0 < δ ∧ B s1 ≤ 1 - δ ∧ ∀ x ∈ Icc x0 x1,
      ∃ s ∈ Icc s0 s1, mx x s = rho x ∧ rho x < 1 ∧
        ∀ s', 0 < s' → B s' < 1 → rho x ≤ mx x s' := by
  obtain ⟨sm, hm0, hmB, hm1⟩ := exists_mx_lt h0 (h01.trans_lt h1)
  have ha1 : 0 < ax x1 := ax_pos (h0.trans_le h01) h1
  obtain ⟨t0, ht0, hF⟩ := F_near_one (sub_pos.2 hm1)
  obtain ⟨β, hβ0, hβ⟩ := exists_B_eq zero_le_one
  have hβpos : 0 < β := by
    rcases hβ0.eq_or_lt with h | h
    · rw [← h, B_zero] at hβ; norm_num at hβ
    · exact h
  set δ := F (ax x1 * β) with hδ
  have hδ0 : 0 < δ := F_pos (by positivity)
  have hδ1 : δ ≤ 1 := F_le_one (by positivity)
  obtain ⟨s1, hs1, hB1⟩ := exists_B_eq (sub_nonneg.2 hδ1)
  have hsβ : ∀ s, 0 < s → B s < 1 → s ≤ β := fun s hs hB => by
    by_contra h; push Not at h
    have := B_lt hβ0 h; linarith
  have hmdec : ∀ x ∈ Icc x0 x1, mx x sm < 1 := fun x hx => by
    refine lt_of_le_of_lt ?_ hm1
    refine div_le_div_of_nonneg_right (F_anti ?_ ?_) (by linarith)
    · exact mul_nonneg (ax_pos h0 (h01.trans_lt h1)).le hm0.le
    · exact mul_le_mul_of_nonneg_right (ax_mono h0.le hx.1 (hx.2.trans_lt h1)) hm0.le
  have hmle : ∀ x ∈ Icc x0 x1, mx x sm ≤ mx x0 sm := fun x hx => by
    refine div_le_div_of_nonneg_right (F_anti ?_ ?_) (by linarith)
    · exact mul_nonneg (ax_pos h0 (h01.trans_lt h1)).le hm0.le
    · exact mul_le_mul_of_nonneg_right (ax_mono h0.le hx.1 (hx.2.trans_lt h1)) hm0.le
  set s0 := t0 / ax x1 with hs0
  have hs0pos : 0 < s0 := by positivity
  have hxp : ∀ x ∈ Icc x0 x1, 0 < x ∧ x < 1 := fun x hx => ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hsmall : ∀ x ∈ Icc x0 x1, ∀ s, 0 < s → B s < 1 → s < s0 → mx x0 sm < mx x s := by
    intro x hx s hs hB hss
    have hax := ax_pos (hxp x hx).1 (hxp x hx).2
    have e1 : ax x * s ≤ t0 := by
      rw [hs0, lt_div_iff₀ ha1] at hss
      have := ax_mono (hxp x hx).1.le hx.2 h1
      nlinarith
    have e2 := hF (ax x * s) (by positivity) e1
    have e3 := B_nonneg hs.le
    have : F (ax x * s) ≤ mx x s := by
      rw [mx, le_div_iff₀ (by linarith)]
      change F (ax x * s) * _ ≤ F (ax x * s)
      have := F_pos (t := ax x * s) (by positivity)
      nlinarith
    linarith
  have hlarge : ∀ x ∈ Icc x0 x1, ∀ s, 0 < s → B s < 1 → s1 < s → 1 ≤ mx x s := by
    intro x hx s hs hB hss
    have hax := ax_pos (hxp x hx).1 (hxp x hx).2
    have e1 := B_lt hs1 hss
    rw [mx, one_le_div (by linarith)]
    have e2 : δ ≤ F (ax x * s) := F_anti (by positivity)
      (mul_le_mul (ax_mono (hxp x hx).1.le hx.2 h1) (hsβ s hs hB) hs.le ha1.le)
    change _ ≤ F (ax x * s)
    linarith
  have hx0 : x0 ∈ Icc x0 x1 := ⟨le_rfl, h01⟩
  have hsm0 : s0 ≤ sm := by
    by_contra h; push Not at h
    exact lt_irrefl _ (hsmall x0 hx0 sm hm0 hmB h)
  have hsm1 : sm ≤ s1 := by
    by_contra h; push Not at h
    have := hlarge x0 hx0 sm hm0 hmB h; linarith
  refine ⟨s0, s1, δ, hs0pos, hsm0.trans hsm1, hδ0, hB1.le, fun x hx => ?_⟩
  have hax := ax_pos (hxp x hx).1 (hxp x hx).2
  have hBs : ∀ s ∈ Icc s0 s1, B s ≤ 1 - δ := fun s hs =>
    (B_mono (hs0pos.le.trans hs.1) hs.2).trans hB1.le
  have hcont : ContinuousOn (mx x) (Icc s0 s1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine (F_contOn (mul_pos hax hs0pos)).comp (by fun_prop) fun s hs => ?_
      exact mul_le_mul_of_nonneg_left hs.1 hax.le
    · exact continuousOn_const.sub ((B_contOn s1).mono (Icc_subset_Icc_left hs0pos.le))
    · intro s hs; have := hBs s hs; linarith
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨sm, hsm0, hsm1⟩ hcont
  have hall : ∀ s', 0 < s' → B s' < 1 → mx x s ≤ mx x s' := by
    intro s' hs' hB'
    have hle : mx x s ≤ mx x sm := hmin ⟨hsm0, hsm1⟩
    rcases lt_or_ge s' s0 with h | h
    · exact (hle.trans (hmle x hx)).trans (hsmall x hx s' hs' hB' h).le
    · rcases lt_or_ge s1 s' with h' | h'
      · exact (hle.trans (hmdec x hx).le).trans (hlarge x hx s' hs' hB' h')
      · exact hmin ⟨h, h'⟩
  have hsB : B s < 1 := by have := hBs s hs; linarith
  have e : rho x = mx x s := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨s, ⟨hs0pos.trans_le hs.1, hsB⟩, rfl⟩
      rintro _ ⟨s', hs', rfl⟩
      exact (mx_nonneg (hxp x hx).1 (hxp x hx).2 hs'.1 hs'.2).le
    · refine le_csInf ⟨_, ⟨s, ⟨hs0pos.trans_le hs.1, hsB⟩, rfl⟩⟩ ?_
      rintro _ ⟨s', hs', rfl⟩
      exact hall s' hs'.1 hs'.2
  refine ⟨s, hs, e.symm, ?_, fun s' h h' => e.le.trans (hall s' h h')⟩
  rw [e]; exact (hmin ⟨hsm0, hsm1⟩).trans_lt (hmdec x hx)

lemma rho_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < rho x ∧ rho x < 1 := by
  obtain ⟨s0, s1, δ, hs0, hs01, hδ, hB, h⟩ := opt h0 le_rfl h1
  obtain ⟨s, hs, e, hlt, -⟩ := h x ⟨le_rfl, le_rfl⟩
  have := B_mono (hs0.le.trans hs.1) hs.2
  exact ⟨e ▸ mx_nonneg h0 h1 (hs0.trans_le hs.1) (by linarith), hlt⟩

/-- `ρ(x)` is the minimum of the quotient over `0 < s`, `B(s) < 1`. -/
theorem rho_isLeast {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    IsLeast (mx x '' {s | 0 < s ∧ B s < 1}) (rho x) := by
  obtain ⟨s0, s1, δ, hs0, hs01, hδ, hB, h⟩ := opt h0 le_rfl h1
  obtain ⟨s, hs, e, hlt, hmin⟩ := h x ⟨le_rfl, le_rfl⟩
  have := B_mono (hs0.le.trans hs.1) hs.2
  refine ⟨⟨s, ⟨hs0.trans_le hs.1, by linarith⟩, e⟩, ?_⟩
  rintro _ ⟨s', hs', rfl⟩
  exact hmin s' hs'.1 hs'.2

/-- `β` exists and is unique, and `{s > 0 : B(s) < 1} = (0, β)`. -/
theorem exists_beta : ∃! β : ℝ, 0 < β ∧ B β = 1 ∧ {s | 0 < s ∧ B s < 1} = Ioo 0 β := by
  obtain ⟨β, hβ0, hβ⟩ := exists_B_eq zero_le_one
  have hβpos : 0 < β := by
    rcases hβ0.eq_or_lt with h | h
    · rw [← h, B_zero] at hβ; norm_num at hβ
    · exact h
  refine ⟨β, ⟨hβpos, hβ, ?_⟩, ?_⟩
  · ext s
    simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
    intro hs
    constructor
    · intro h; by_contra h'; push Not at h'
      have := B_mono hβ0 h'; linarith
    · intro h; rw [← hβ]; exact B_lt hs.le h
  · rintro β' ⟨h1, h2, -⟩
    rcases lt_trichotomy β β' with h | h | h
    · have := B_lt hβ0 h; linarith
    · exact h.symm
    · have := B_lt h1.le h; linarith

lemma exp_neg_rate {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : Real.exp (-rate x) = rho x := by
  rw [rate, neg_neg, Real.exp_log (rho_pos h0 h1).1]

lemma rate_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < rate x := by
  have := rho_pos h0 h1
  rw [rate, neg_pos]; exact Real.log_neg this.1 this.2

/-- `I` is increasing with slope bounded above and below on compact intervals. -/
lemma rate_sub {x0 x1 : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc x0 x1, ∀ y ∈ Icc x0 x1, x ≤ y →
      c * (y - x) ≤ rate y - rate x ∧ rate y - rate x ≤ C * (y - x) := by
  obtain ⟨s0, s1, δ, hs0, hs01, hδ, hB, h⟩ := opt h0 h01 h1
  have ha0 := ax_pos h0 (h01.trans_lt h1)
  have ha1 : 0 < ax x1 := ax_pos (h0.trans_le h01) h1
  have hs1 : 0 < s1 := hs0.trans_le hs01
  set T := ax x1 * s1
  have hT : 0 < T := by positivity
  have hx1 : 0 < 1 - x1 := by linarith
  have hFT := F_pos hT.le
  refine ⟨Real.exp (-(4 * T)) / 2 * s0, s1 / (ax x0 * s0) / F T / (1 - x1) ^ 2,
    by positivity, by positivity, ?_⟩
  intro x hx y hy hxy
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hy' : 0 < y ∧ y < 1 := ⟨h0.trans_le hy.1, hy.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  have hay := ax_pos hy'.1 hy'.2
  have haxy := ax_mono hx'.1.le hxy hy'.2
  obtain ⟨sx, hsx, ex, -, minx⟩ := h x hx
  obtain ⟨sy, hsy, ey, -, miny⟩ := h y hy
  have hρx := (rho_pos hx'.1 hx'.2).1
  have hρy := (rho_pos hy'.1 hy'.2).1
  have hsx0 := hs0.trans_le hsx.1
  have hsy0 := hs0.trans_le hsy.1
  have bx : B sx < 1 := by have := B_mono hsx0.le hsx.2; linarith
  have bY : B sy < 1 := by have := B_mono hsy0.le hsy.2; linarith
  have er : rate y - rate x = Real.log (rho x / rho y) := by
    rw [rate, rate, Real.log_div hρx.ne' hρy.ne']; ring
  have er' : rate y - rate x = -Real.log (rho y / rho x) := by
    rw [rate, rate, Real.log_div hρy.ne' hρx.ne']; ring
  have bT : ∀ z ∈ Icc x0 x1, ∀ s ∈ Icc s0 s1, ax z * s ≤ T := fun z hz s hs =>
    mul_le_mul (ax_mono (h0.le.trans hz.1) hz.2 h1) hs.2 (hs0.le.trans hs.1) ha1.le
  constructor
  · -- use the minimizer for `x`
    have k1 : rho y ≤ rho x * (F (ax y * sx) / F (ax x * sx)) := by
      refine (miny sx hsx0 bx).trans (le_of_eq ?_)
      rw [← ex, mx, mx]
      exact quot_aux1 _ (F_pos (t := ax x * sx) (by positivity)).ne'
    have hFx := F_pos (t := ax x * sx) (by positivity)
    have k2 : rho y / rho x ≤ F (ax y * sx) / F (ax x * sx) := by
      rw [div_le_iff₀ hρx]; linarith
    have k3 := Real.log_le_sub_one_of_pos (div_pos hρy hρx)
    have k4 := F_sub_ge (t := ax x * sx) (t' := ax y * sx) (by positivity) (by gcongr)
      (bT y hy sx hsx)
    have k5 : F (ax x * sx) - F (ax y * sx) ≤ 1 - F (ax y * sx) / F (ax x * sx) := by
      have h2 := F_le_one (t := ax x * sx) (by positivity)
      have h3 := F_anti (t := ax x * sx) (t' := ax y * sx) (by positivity) (by gcongr)
      have h4 : 1 - F (ax y * sx) / F (ax x * sx) =
        (F (ax x * sx) - F (ax y * sx)) / F (ax x * sx) := quot_aux2 hFx.ne'
      rw [h4, le_div_iff₀ hFx]; nlinarith
    have k6 := ax_sub hx'.1.le hxy hy'.2
    have k7 : s0 * (y - x) ≤ ax y * sx - ax x * sx := by
      have : s0 * (y - x) ≤ sx * (ax y - ax x) :=
        mul_le_mul hsx.1 k6 (by linarith) hsx0.le
      linarith
    have k8 : Real.exp (-(4 * T)) / 2 * (s0 * (y - x)) ≤
        Real.exp (-(4 * T)) / 2 * (ax y * sx - ax x * sx) := by gcongr
    rw [er']; linarith
  · have hFy := F_pos (t := ax y * sy) (by positivity)
    have k1 : rho x ≤ rho y * (F (ax x * sy) / F (ax y * sy)) := by
      refine (minx sy hsy0 bY).trans (le_of_eq ?_)
      rw [← ey, mx, mx]
      exact quot_aux1 _ hFy.ne'
    have k2 : rho x / rho y ≤ F (ax x * sy) / F (ax y * sy) := by
      rw [div_le_iff₀ hρy]; linarith
    have k3 := Real.log_le_sub_one_of_pos (div_pos hρx hρy)
    have k4 := F_sub_le (t := ax x * sy) (t' := ax y * sy) (t0 := ax x0 * s0) (by positivity)
      (mul_le_mul (ax_mono h0.le hx.1 hx'.2) hsy.1 hs0.le hax.le) (by gcongr)
    have k5 : F T ≤ F (ax y * sy) := F_anti (by positivity) (bT y hy sy hsy)
    have k6 := ax_sub_le hxy hy.2 h1
    rw [er]
    calc _ ≤ F (ax x * sy) / F (ax y * sy) - 1 := by linarith
      _ = (F (ax x * sy) - F (ax y * sy)) / F (ax y * sy) := quot_aux3 hFy.ne'
      _ ≤ ((ax y * sy - ax x * sy) / (ax x0 * s0)) / F (ax y * sy) := by gcongr
      _ = ((ax y - ax x) * sy / (ax x0 * s0)) / F (ax y * sy) := by ring_nf
      _ ≤ ((y - x) / (1 - x1) ^ 2 * s1 / (ax x0 * s0)) / F T := by
          have h5 : 0 ≤ (y - x) / (1 - x1) ^ 2 := div_nonneg (by linarith) (by positivity)
          have h4 : (ax y - ax x) * sy ≤ (y - x) / (1 - x1) ^ 2 * s1 :=
            mul_le_mul k6 hsy.2 hsy0.le h5
          refine div_le_div₀ (by positivity) ?_ hFT k5
          gcongr
      _ = _ := by field_simp

set_option maxHeartbeats 600000 in
-- many elementary estimates in one proof
/-- At the minimizer the quotient grows at most quadratically. -/
lemma mx_quad {x0 x1 s0 s1 δ : ℝ} (h0 : 0 < x0) (h01 : x0 ≤ x1) (h1 : x1 < 1)
    (hs0 : 0 < s0) (hs01 : s0 ≤ s1) (hδ : 0 < δ) (hB : B s1 ≤ 1 - δ) :
    ∃ h0 C : ℝ, 0 < h0 ∧ h0 ≤ s0 / 2 ∧ 0 < C ∧ ∀ x ∈ Icc x0 x1, ∀ s ∈ Icc s0 s1, mx x s = rho x →
      (∀ s', 0 < s' → B s' < 1 → rho x ≤ mx x s') → ∀ h, |h| ≤ h0 →
        B (s + h) ≤ 1 - δ / 2 ∧ mx x (s + h) ≤ rho x * (1 + C * h ^ 2) := by
  have ha0 := ax_pos h0 (h01.trans_lt h1)
  have ha1 : 0 < ax x1 := ax_pos (h0.trans_le h01) h1
  have hs1 : 0 < s1 := hs0.trans_le hs01
  set E := Real.exp (s1 + s0)
  have hE : 0 < E := Real.exp_pos _
  set t0 := ax x0 * s0 with ht0
  have ht0' : 0 < t0 := by positivity
  set C1 := 8 / t0 ^ 2 * ax x1 ^ 2 with hC1
  have hC1' : 0 < C1 := by positivity
  set C2 := C1 + E with hC2
  have hFT := F_pos (t := ax x1 * s1) (by positivity)
  refine ⟨min (s0 / 2) (min (ax x0 * s0 / (2 * ax x1)) (δ / (2 * E))),
    C2 / (δ * (δ / 2)) / F (ax x1 * s1), by positivity, min_le_left _ _, by positivity, ?_⟩
  intro x hx s hs e hmin
  have hx' : 0 < x ∧ x < 1 := ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩
  have hax := ax_pos hx'.1 hx'.2
  have hax1 := ax_mono hx'.1.le hx.2 h1
  have hax0 := ax_mono h0.le hx.1 hx'.2
  have hsp := hs0.trans_le hs.1
  set f := F (ax x * s) with hf
  set b := 1 - B s with hb
  have hbδ : δ ≤ b := by have := B_mono hsp.le hs.2; linarith
  have hb1 : b ≤ 1 := by have := B_nonneg hsp.le; linarith
  have hfp : 0 < f := F_pos (by positivity)
  have hf1 : f ≤ 1 := F_le_one (by positivity)
  set θ := f * B1 s - ax x * F1 (ax x * s) * b with hθ
  -- the expansion of the numerator of the difference
  have key : ∀ h, |h| ≤ min (s0 / 2) (min (ax x0 * s0 / (2 * ax x1)) (δ / (2 * E))) →
      B (s + h) ≤ 1 - δ / 2 ∧
      |F (ax x * (s + h)) * b - f * (1 - B (s + h)) - h * θ| ≤ C2 * h ^ 2 := by
    intro h hh
    have hh1 := hh.trans (min_le_left _ _)
    have hh2 := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hh3 := (hh.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh' := abs_le.1 hh1
    have e1 := F_expand (t := ax x * s) (h := ax x * h) ht0'
      (mul_le_mul hax0 hs.1 hs0.le hax.le) (by
        rw [abs_mul, abs_of_pos hax]
        calc _ ≤ ax x1 * (ax x0 * s0 / (2 * ax x1)) := by gcongr
          _ = _ := by rw [ht0]; field_simp)
    have hsh : 0 ≤ s + h := by linarith [hs.1]
    have e2 := B_expand (s := s) (h := h) hsp.le hsh
    have e2' : |B (s + h) - B s - h * B1 s| ≤ E * h ^ 2 := by
      refine e2.trans ?_
      have : Real.exp (s + |h|) ≤ E := Real.exp_le_exp.2 (by linarith [hs.2])
      gcongr
    have e1' : |F (ax x * (s + h)) - f + ax x * h * F1 (ax x * s)| ≤ C1 * h ^ 2 := by
      rw [mul_add]
      refine e1.trans ?_
      rw [hC1, mul_assoc]
      have : (ax x * h) ^ 2 ≤ ax x1 ^ 2 * h ^ 2 := by rw [mul_pow]; gcongr
      gcongr
    constructor
    · rcases le_or_gt h 0 with hn | hp
      · have := B_mono (s := s + h) (s' := s) hsh (by linarith); linarith
      · have h3 := B_sub_le (s := s) (s' := s + h) hsp.le (by linarith)
        have h4 : Real.exp (s + h) ≤ E := Real.exp_le_exp.2 (by linarith [hs.2])
        rw [abs_of_pos hp] at hh3
        have h5 : (s + h - s) * Real.exp (s + h) ≤ δ / (2 * E) * E := by
          rw [add_sub_cancel_left]; gcongr
        have h6 : δ / (2 * E) * E = δ / 2 := by field_simp
        linarith
    · have e3 : F (ax x * (s + h)) * b - f * (1 - B (s + h)) - h * θ =
          (F (ax x * (s + h)) - f + ax x * h * F1 (ax x * s)) * b +
            f * (B (s + h) - B s - h * B1 s) := by rw [hθ, hb]; ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hfp, abs_of_pos (hδ.trans_le hbδ), hC2, add_mul]
      have i1 := abs_nonneg (F (ax x * (s + h)) - f + ax x * h * F1 (ax x * s))
      have i2 := abs_nonneg (B (s + h) - B s - h * B1 s)
      nlinarith
  have hdiff : ∀ h, B (s + h) ≤ 1 - δ / 2 → mx x (s + h) - mx x s =
      (F (ax x * (s + h)) * b - f * (1 - B (s + h))) / (b * (1 - B (s + h))) := by
    intro h hh
    have h1 : b ≠ 0 := by linarith
    have h2 : 1 - B (s + h) ≠ 0 := by linarith
    change F (ax x * (s + h)) / (1 - B (s + h)) - f / b = _
    rw [div_sub_div _ _ h2 h1, mul_comm b, mul_comm f]
  set h0' := min (s0 / 2) (min (ax x0 * s0 / (2 * ax x1)) (δ / (2 * E))) with hh0
  have hh0' : 0 < h0' := by positivity
  have hnum : ∀ h, |h| ≤ h0' → 0 ≤ F (ax x * (s + h)) * b - f * (1 - B (s + h)) := by
    intro h hh
    obtain ⟨k1, -⟩ := key h hh
    have hh' := abs_le.1 (hh.trans (min_le_left _ _))
    have h1 := hmin (s + h) (by linarith [hs.1]) (by linarith)
    have h2 := hdiff h k1
    rw [e] at h2
    have h3 : 0 < b * (1 - B (s + h)) := mul_pos (by linarith) (by linarith)
    by_contra hneg; push Not at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hθ0 : θ = 0 := by
    by_contra hne
    have hθp : 0 < |θ| := abs_pos.2 hne
    set r := min h0' (|θ| / (2 * C2)) with hr
    have hC2' : 0 < C2 := by positivity
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ h0' := min_le_left _ _
    have hr2 : C2 * r ≤ |θ| / 2 := by
      calc _ ≤ C2 * (|θ| / (2 * C2)) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp
    have main : ∀ h, |h| = r → h * θ = -(r * |θ|) → False := by
      intro h h1 h2
      have k1 := hnum h (by rw [h1]; exact hr1)
      have k2 := (abs_le.1 (key h (by rw [h1]; exact hr1)).2).2
      have k3 : h ^ 2 = r ^ 2 := by rw [← sq_abs, h1]
      rw [h2, k3] at k2
      nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact main r (abs_of_pos hr0) (by rw [abs_of_neg h]; ring)
    · exact main (-r) (by rw [abs_neg, abs_of_pos hr0]) (by rw [abs_of_pos h]; ring)
  intro h hh
  obtain ⟨k1, k2⟩ := key h hh
  have hC2p : 0 < C2 := by positivity
  clear_value C2
  refine ⟨k1, ?_⟩
  rw [hθ0, mul_zero, sub_zero] at k2
  have k3 := hdiff h k1
  have h3 : δ * (δ / 2) ≤ b * (1 - B (s + h)) := mul_le_mul hbδ (by linarith) (by positivity) (by linarith)
  have k4 : mx x (s + h) - mx x s ≤ C2 * h ^ 2 / (δ * (δ / 2)) := by
    rw [k3]
    exact div_le_div₀ (by positivity) ((le_abs_self _).trans k2) (by positivity) h3
  have k5 : F (ax x1 * s1) ≤ rho x := by
    rw [← e, mx, le_div_iff₀ (by linarith)]
    change _ ≤ f
    have i1 : F (ax x1 * s1) ≤ f := F_anti (by positivity) (mul_le_mul hax1 hs.2 hsp.le ha1.le)
    have i2 := B_nonneg hsp.le
    nlinarith
  rw [e] at k4
  have k6 : C2 * h ^ 2 / (δ * (δ / 2)) ≤
      rho x * (C2 / (δ * (δ / 2)) / F (ax x1 * s1) * h ^ 2) := by
    rw [quot_aux4 C2 (h ^ 2) hFT.ne' (by positivity)]
    exact mul_le_mul_of_nonneg_right k5 (by positivity)
  linarith

/-- `I` takes arbitrarily small values on `(0, 1)`. -/
lemma exists_rate_lt {e : ℝ} (he : 0 < e) : ∃ x, 0 < x ∧ x < 1 ∧ rate x < e := by
  obtain ⟨t0, ht0, hF⟩ := F_near_one (e := 1 - Real.exp (-e))
    (by have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 he); linarith)
  obtain ⟨β, hβ0, hβ⟩ := exists_B_eq zero_le_one
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x, 0 < x ∧ x ≤ 1 / 2 ∧ 2 * x * β ≤ t0 := by
    refine ⟨min (1 / 2) (t0 / (2 * (β + 1))), by positivity, min_le_left _ _, ?_⟩
    have : min (1 / 2) (t0 / (2 * (β + 1))) ≤ t0 / (2 * (β + 1)) := min_le_right _ _
    calc _ ≤ 2 * (t0 / (2 * (β + 1))) * (β + 1) := by gcongr; linarith
      _ = t0 := by field_simp
  refine ⟨x, hx0, by linarith, ?_⟩
  obtain ⟨⟨s, ⟨hs0, hs1⟩, e1⟩, -⟩ := rho_isLeast hx0 (by linarith)
  have hsβ : s ≤ β := by
    by_contra h; push Not at h
    have := B_lt hβ0 h; linarith
  have ha := ax_pos hx0 (by linarith)
  have ha2 : ax x ≤ 2 * x := by
    unfold ax; rw [div_le_iff₀ (by linarith)]; nlinarith
  have h1 := hF (ax x * s) (by positivity) (le_trans (by gcongr) hx)
  have h2 : F (ax x * s) ≤ rho x := by
    rw [← e1, mx, le_div_iff₀ (by linarith)]
    have := B_nonneg hs0.le
    have := F_pos (t := ax x * s) (by positivity)
    change _ ≤ F (ax x * s); nlinarith
  rw [rate, neg_lt, Real.lt_log_iff_exp_lt (rho_pos hx0 (by linarith)).1]
  linarith

end ExcursionCoverage
