import Conjectures.BerndtssonZeros.Core

/-!
# Averages over real segments

The bounds of the dyadic iteration are transferred from half-discs to real segments. This controls
the symmetric second differences of `y ↦ ∫∫ ω(s) χ(x) u(sx + iy) dx ds`.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral

namespace BerndtssonZeros

variable {n : ℕ} {u : (Fin n → ℂ) → ℝ} {x₀ : Fin n → ℝ} {ρ : ℝ} {η : (Fin n → ℝ) → ℝ}

/-- The average over the real segment `[5/4, 7/4]`. -/
noncomputable def sg (F : ℝ → ℝ → ℝ) : ℝ := ∫ s in (5/4 : ℝ)..(7/4), om s * F s 0

lemma sg_cont {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    IntervalIntegrable (fun s => om s * F s 0) volume (5/4) (7/4) := by
  have := continuous_om
  exact (by fun_prop : Continuous fun s => om s * F s 0).intervalIntegrable _ _

lemma sg_lin {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (a b : ℝ) :
    sg (fun s t => a * F s t + b * G s t) = a * sg F + b * sg G := by
  rw [sg, sg, sg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((sg_cont hF).const_mul a) ((sg_cont hG).const_mul b)]
  congr 1; ext s; ring

lemma sg_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (h : ∀ s ∈ Icc (5/4 : ℝ) (7/4), F s 0 ≤ G s 0) : sg F ≤ sg G :=
  integral_mono_on (by norm_num) (sg_cont hF) (sg_cont hG) fun s hs =>
    mul_le_mul_of_nonneg_left (h s hs) (om_nonneg hs)

lemma continuous_segW : Continuous fun p : ℝ × ℝ => segW p.1 p.2 := by
  have := continuous_om; have := continuous_om2; have := continuous_tent; have := continuous_tent2
  unfold segW; fun_prop

lemma seg_mass {Cs : ℝ} (hCs : 0 < Cs) (hs : ∀ s ∈ Icc (5/4 : ℝ) (7/4),
      ∀ t ∈ Icc (-(1/4) : ℝ) (1/4), |segW s t| ≤ Cs * gg s t ∧ om s * tent t ≤ Cs * kk s t ∧
        0 ≤ om s * tent t) (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    0 ≤ bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => LL η u y s t * (om s * tent t)) ∧
    bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => LL η u y s t * (om s * tent t)) ≤
      Cs * bx 0 4 (-4) 4 (fun s t => LL η u y s t * kk s t) := by
  have c1 := continuous_LL hη hu y; have c2 := continuous_kk
  have := continuous_om; have := continuous_tent
  have hL : ∀ s, 0 ≤ s → ∀ t, 0 ≤ LL η u y s t := fun s hs t => LL_nonneg hη hu y hs t
  refine ⟨bx_nonneg (by norm_num) (by norm_num) fun s h1 t h2 =>
    mul_nonneg (hL s (by linarith [h1.1]) t) (hs s h1 t h2).2.2, ?_⟩
  refine (bx_mono (g := fun s t => Cs * (LL η u y s t * kk s t)) (by norm_num) (by norm_num)
    (by fun_prop) (by fun_prop) fun s h1 t h2 => ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left (hs s h1 t h2).2.1 (hL s (by linarith [h1.1]) t)
    linarith
  · rw [bx_const_mul]
    refine mul_le_mul_of_nonneg_left (bx_mono_set (by fun_prop) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun s hs t _ =>
        mul_nonneg (hL s hs.1 t) (kk_nonneg hs.1 t)) hCs.le

lemma seg_gg {Cs : ℝ} (hCs : 0 < Cs) (hs : ∀ s ∈ Icc (5/4 : ℝ) (7/4),
      ∀ t ∈ Icc (-(1/4) : ℝ) (1/4), |segW s t| ≤ Cs * gg s t) {F G : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (h : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, 1 ≤ s ^ 2 + t ^ 2 → |F s t| ≤ G s t) :
    bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => F s t * segW s t) ≤ Cs * JJ G := by
  have c1 := continuous_segW; have c2 := continuous_gg
  refine (bx_mono (g := fun s t => Cs * (G s t * gg s t)) (by norm_num) (by norm_num)
    (by fun_prop) (by fun_prop) fun s h1 t h2 => ?_).trans ?_
  · have h3 := h s ⟨by linarith [h1.1], by linarith [h1.2]⟩ t ⟨by linarith [h2.1],
      by linarith [h2.2]⟩ (by nlinarith [h1.1, sq_nonneg t])
    calc F s t * segW s t ≤ |F s t| * |segW s t| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ G s t * (Cs * gg s t) :=
          mul_le_mul h3 (hs s h1 t h2) (abs_nonneg _) ((abs_nonneg _).trans h3)
      _ = _ := by ring
  · rw [bx_const_mul]
    refine mul_le_mul_of_nonneg_left (bx_mono_set (by fun_prop) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun s hs t ht => ?_) hCs.le
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; simp [gg]
    rcases le_or_gt 1 (s ^ 2 + t ^ 2) with h1 | h1
    · exact mul_nonneg ((abs_nonneg _).trans (h s ⟨h0, hs.2⟩ t ht h1)) (gg_nonneg hs.1 t)
    · have : gg s t = 0 := by rw [gg, bh_eq_zero (Or.inl h1.le)]; ring
      simp [this]

lemma segment_PP (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    sg (PP η u y) = bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => PP η u y s t * segW s t) -
        bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => LL η u y s t * (om s * tent t)) := by
  obtain ⟨_, _, _, _, h, e⟩ := PP_C2 hη hu y
  rw [sg, segment h]; simp only [e]

/-- The choice of the scale `ε`. -/
lemma choose_scale {A C c τ : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) (hc : 0 < c)
    (hτ : 0 < τ) (hτc : τ ≤ c) : ∃ ε, τ ≤ ε ∧ ε ≤ c ∧
      τ / ε * (A + ε ^ 2) ≤ (2 + C / c ^ 2) * (τ * (√A + τ)) := by
  have hC : 0 ≤ C := hA.trans hAC
  set q := √A
  have hq : 0 ≤ q := Real.sqrt_nonneg A
  have hq2 : A = q ^ 2 := (Real.sq_sqrt hA).symm
  have hCc : 0 ≤ C / c ^ 2 := by positivity
  rcases le_total q τ with h | h
  · refine ⟨τ, le_rfl, hτc, ?_⟩
    rw [div_self hτ.ne', one_mul, hq2]
    nlinarith [mul_nonneg hCc (mul_nonneg hτ.le (add_nonneg hq hτ.le)), mul_nonneg hτ.le hq]
  rcases le_total q c with h2 | h2
  · refine ⟨q, h, h2, ?_⟩
    have hq0 : 0 < q := hτ.trans_le h
    rw [hq2, show τ / q * (q ^ 2 + q ^ 2) = 2 * (τ * q) by field_simp; norm_num]
    nlinarith [mul_nonneg hCc (mul_nonneg hτ.le (add_nonneg hq hτ.le)), mul_nonneg hτ.le hq]
  · refine ⟨c, hτc, le_rfl, ?_⟩
    have h3 : A ≤ C * (q / c) := by
      have : 1 ≤ q / c := by rw [le_div_iff₀ hc]; linarith
      nlinarith
    have h4 : τ / c * (A + c ^ 2) ≤ τ / c * (C * (q / c) + c ^ 2) := by gcongr
    have h5 : τ / c * (C * (q / c) + c ^ 2) = C / c ^ 2 * (τ * q) + τ * c := by field_simp
    nlinarith [mul_nonneg hCc (mul_nonneg hτ.le hτ.le), mul_nonneg hτ.le hq,
      mul_le_mul_of_nonneg_left h2 hτ.le, mul_nonneg hτ.le hτ.le]

/-- The bounds on real segments at all dyadic scales. -/
theorem segment_bounds {χ : (Fin n → ℝ) → ℝ} (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (M : ℝ) : ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → JJ (Nr u x₀ ρ) ≤ M → ∃ A : ℕ → ℝ,
      (∀ k, 0 ≤ A k) ∧ (∀ N, ∑ k ∈ Finset.range N, A k ≤ C) ∧
      ∀ k, sg (Nr (uk u k) x₀ ρ) ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ ρ / 32 → ∀ y : Fin n → ℝ, ‖y‖ ≤ τ →
        |sg (SS χ (uk u k) y)| ≤ C * (τ * (√(A k) + τ)) := by
  obtain ⟨Cs, hCs, hs⟩ := seg_bounds
  obtain ⟨C0, hC0, hconv⟩ := SS_conv hχ hρ hρ1
  obtain ⟨C1, hC1, hit⟩ := iteration hχ hρ hρ1 M
  have hw := hχ.wt hρ
  set D := Cs * C1 + Cs * C1 with hD
  set D1 := Cs * (2 + C1 + 2 * C0 * C1) + C0 * D with hD1
  have hD0 : 0 < D := by positivity
  have hD10 : 0 < D1 := by positivity
  set c := ρ / 32 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C1 + D + D1 * (2 + C1 / c ^ 2), by positivity, fun u hu huM => ?_⟩
  obtain ⟨A, hA0, hAs, hk⟩ := hit u hu huM
  have g := hu.uk
  have hE : 0 ≤ D1 * (2 + C1 / c ^ 2) := by positivity
  refine ⟨A, hA0, fun N => (hAs N).trans (by linarith), fun k => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := hk k
  have cN := continuous_Nr hρ (g k)
  have cS := fun y => continuous_SS hw (g k) y
  have cP := fun y => continuous_PP hw (g k) y
  have N0 : ∀ s, 0 ≤ s → ∀ t, 0 ≤ Nr (uk u k) x₀ ρ s t := fun s hs t => Nr_nonneg hρ (g k) hs t
  have N1 : sg (Nr (uk u k) x₀ ρ) ≤ D := by
    have h1 := segment_PP (wt_ct hρ) (g k) 0
    have h2 := (seg_mass hCs hs (wt_ct hρ) (g k) 0).2
    have h3 := (chain_ineq (wt_ct hρ) (g k) 0).2
    rw [smul_zero] at h3
    have h4 := seg_gg hCs (fun s h t h' => (hs s h t h').1) (F := Nr (uk u k) x₀ ρ) cN cN
      fun s hs t _ _ => (abs_of_nonneg (N0 s hs.1.le t)).le
    have e1 : ∀ F : ℝ → ℝ → ℝ, bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => -F s t * segW s t) =
        -bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => F s t * segW s t) := fun F => by
      have := bx_const_mul (a := 5/4) (b := 7/4) (c := -(1/4)) (d := 1/4)
        (f := fun s t => F s t * segW s t) (-1)
      simpa using this
    have e2 : sg (Nr (uk u k) x₀ ρ) = -sg (PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) (uk u k) 0) := by
      rw [sg, sg, ← intervalIntegral.integral_neg]; congr 1; ext s; rw [Nr]; ring
    have e3 : JJ (Nr (uk u k) x₀ ρ) - JJ (Nr (uk u (k + 1)) x₀ ρ) =
        JJ (PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) (dil (uk u k)) 0) -
          JJ (PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) (uk u k) 0) := by
      unfold Nr; rw [JJ_neg, JJ_neg, uk]; ring
    rw [show (fun s t => Nr (uk u k) x₀ ρ s t * segW s t) = fun s t =>
      -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) (uk u k) 0 s t * segW s t from rfl, e1] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hCs.le
    rw [← e3] at h5
    have h6 := mul_le_mul_of_nonneg_left k3 hCs.le
    have h7 := mul_le_mul_of_nonneg_left k1 hCs.le
    rw [e2, h1]; linarith
  have N2 : 0 ≤ sg (Nr (uk u k) x₀ ρ) := intervalIntegral.integral_nonneg (by norm_num)
    fun s hs => mul_nonneg (om_nonneg hs) (N0 s (by linarith [hs.1]) 0)
  have W1 : ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ : ℝ, 0 < σ → σ ≤ c →
      sg (SS χ (uk u k) (σ • h)) ≤ Cs * (2 + C1 + 2 * C0 * C1) * (A k + σ ^ 2) := by
    intro h hh σ h0 h1
    set y := σ • h
    have cs := cS y
    have cp1 := cP y; have cp2 := cP (-y); have cp3 := cP 0
    have cw := continuous_segW
    have e1 : sg (SS χ (uk u k) y) = (sg (PP χ (uk u k) y) + sg (PP χ (uk u k) (-y))) / 2 -
        sg (PP χ (uk u k) 0) := by
      have a := sg_lin cp1 cp2 (1/2) (1/2)
      have b := sg_lin (F := fun s t => 1/2 * PP χ (uk u k) y s t + 1/2 * PP χ (uk u k) (-y) s t)
        (by fun_prop) cp3 1 (-1)
      rw [a] at b
      rw [show SS χ (uk u k) y = fun s t => 1 * (1/2 * PP χ (uk u k) y s t +
        1/2 * PP χ (uk u k) (-y) s t) + -1 * PP χ (uk u k) 0 s t from
        funext fun s => funext fun t => by rw [SS]; ring, b]
      ring
    have e2 : bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => SS χ (uk u k) y s t * segW s t) =
        (bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => PP χ (uk u k) y s t * segW s t) +
        bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => PP χ (uk u k) (-y) s t * segW s t)) / 2 -
        bx (5/4) (7/4) (-(1/4)) (1/4) (fun s t => PP χ (uk u k) 0 s t * segW s t) := by
      have a := bx_add (a := 5/4) (b := 7/4) (c := -(1/4)) (d := 1/4)
        (f := fun s t => PP χ (uk u k) y s t * segW s t)
        (g := fun s t => PP χ (uk u k) (-y) s t * segW s t) (by fun_prop) (by fun_prop)
      have b := bx_sub (a := 5/4) (b := 7/4) (c := -(1/4)) (d := 1/4)
        (f := fun s t => 1/2 * (PP χ (uk u k) y s t * segW s t + PP χ (uk u k) (-y) s t * segW s t))
        (g := fun s t => PP χ (uk u k) 0 s t * segW s t) (by fun_prop) (by fun_prop)
      rw [bx_const_mul, a] at b
      refine Eq.trans ?_ (b.trans (by ring))
      congr 1; ext s t; rw [SS]; ring
    have m1 := (seg_mass hCs hs hw (g k) y).1
    have m2 := (seg_mass hCs hs hw (g k) (-y)).1
    have m3 := (seg_mass hCs hs hw (g k) 0).2
    have h3 := (chain_ineq hw (g k) 0).2
    rw [smul_zero] at h3
    have h5 := mul_le_mul_of_nonneg_left (h3.trans k2) hCs.le
    have h4 := seg_gg hCs (fun s h t h' => (hs s h t h').1) (F := SS χ (uk u k) y)
      (G := fun s t => 1 * SS χ (uk u k) y s t + 2 * C0 * σ ^ 2 * Nr (uk u k) x₀ ρ s t) cs
      (by fun_prop) fun s hs t ht hst => by
        have := (hconv _ (g k) s t hs.1 hs.2 (abs_le.2 ht) hst h hh σ σ h0 le_rfl h1).1
        have h9 : 0 ≤ C0 * σ ^ 2 * Nr (uk u k) x₀ ρ s t :=
          mul_nonneg (by positivity) (N0 s hs.1.le t)
        rw [abs_le]; constructor <;> linarith
    rw [JJ_lin cs cN] at h4
    have h6 := k4 h hh σ h0 h1
    have h7 : 2 * C0 * σ ^ 2 * JJ (Nr (uk u k) x₀ ρ) ≤ 2 * C0 * σ ^ 2 * C1 := by gcongr
    have h8 : Cs * (1 * JJ (SS χ (uk u k) y) + 2 * C0 * σ ^ 2 * JJ (Nr (uk u k) x₀ ρ)) ≤
        Cs * (A k + C1 * σ ^ 2 + 2 * C0 * σ ^ 2 * C1) := by gcongr; linarith
    have h9 : 0 ≤ Cs * (C1 + 2 * C0 * C1) * A k := mul_nonneg (by positivity) (hA0 k)
    have h10 : 0 ≤ Cs * σ ^ 2 := by positivity
    have h11 := m3.trans h5
    rw [e1, segment_PP hw (g k), segment_PP hw (g k), segment_PP hw (g k)]
    rw [e2] at h4
    linarith
  have W2 : ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ ε : ℝ, 0 < σ → σ ≤ ε → ε ≤ c →
      -(D1 * σ ^ 2) ≤ sg (SS χ (uk u k) (σ • h)) ∧
      sg (SS χ (uk u k) (σ • h)) ≤ σ / ε * (D1 * (A k + ε ^ 2)) := by
    intro h hh σ ε h0 h1 h2
    have hε := h0.trans_le h1
    have P := fun s (hs : s ∈ Icc (5/4 : ℝ) (7/4)) => hconv _ (g k) s 0 (by linarith [hs.1])
      (by linarith [hs.2]) (by simp) (by nlinarith [hs.1]) h hh σ ε h0 h1 h2
    have c1 := cS (σ • h); have c2 := cS (ε • h)
    have p1 := sg_mono (F := fun s t => 0 * SS χ (uk u k) (σ • h) s t +
      0 * Nr (uk u k) x₀ ρ s t) (G := fun s t => 1 * SS χ (uk u k) (σ • h) s t +
      C0 * σ ^ 2 * Nr (uk u k) x₀ ρ s t) (by fun_prop) (by fun_prop) fun s hs => by
        linarith [(P s hs).1]
    have p2 := sg_mono (F := fun s t => 1 * SS χ (uk u k) (σ • h) s t +
      C0 * σ ^ 2 * Nr (uk u k) x₀ ρ s t) (G := fun s t => σ / ε * SS χ (uk u k) (ε • h) s t +
      σ / ε * (C0 * ε ^ 2) * Nr (uk u k) x₀ ρ s t) (by fun_prop) (by fun_prop) fun s hs => by
        linarith [(P s hs).2]
    rw [sg_lin c1 cN, sg_lin c1 cN] at p1
    rw [sg_lin c1 cN, sg_lin c2 cN] at p2
    have q1 : C0 * σ ^ 2 * sg (Nr (uk u k) x₀ ρ) ≤ C0 * σ ^ 2 * D := by gcongr
    have q2 : C0 * ε ^ 2 * sg (Nr (uk u k) x₀ ρ) ≤ C0 * ε ^ 2 * D := by gcongr
    have q3 : 0 ≤ C0 * σ ^ 2 * sg (Nr (uk u k) x₀ ρ) := by positivity
    have q4 := W1 h hh ε hε h2
    have q5 : 0 ≤ Cs * (2 + C1 + 2 * C0 * C1) * σ ^ 2 := by positivity
    have q6 : 0 ≤ C0 * D * A k := mul_nonneg (by positivity) (hA0 k)
    constructor
    · rw [hD1]; linarith
    · have : SS χ (uk u k) (ε • h) = SS χ (uk u k) (ε • h) := rfl
      have q7 : sg (SS χ (uk u k) (ε • h)) + C0 * ε ^ 2 * sg (Nr (uk u k) x₀ ρ) ≤
          D1 * (A k + ε ^ 2) := by rw [hD1]; linarith
      have q8 := mul_le_mul_of_nonneg_left q7 (show 0 ≤ σ / ε by positivity)
      linarith
  refine ⟨N1.trans (by linarith), fun τ h0 h1 y hy => ?_⟩
  have hh : ‖τ⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]; linarith
  have ey : τ • τ⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hAk : A k ≤ C1 := (Finset.single_le_sum (fun i _ => hA0 i)
    (Finset.self_mem_range_succ k)).trans (hAs (k + 1))
  obtain ⟨ε, e1, e2, e3⟩ := choose_scale (hA0 k) hAk hc0 h0 h1
  have := W2 _ hh τ ε h0 e1 e2
  rw [ey] at this
  have h5 := mul_le_mul_of_nonneg_left e3 hD10.le
  have h6 : 0 ≤ τ * (√(A k) + τ) := by positivity
  have h7 : 0 ≤ (C1 + D) * (τ * (√(A k) + τ)) := by positivity
  have h8 : τ ^ 2 ≤ τ * (√(A k) + τ) := by
    nlinarith [mul_nonneg h0.le (Real.sqrt_nonneg (A k))]
  have h9 : D1 * τ ^ 2 ≤ D1 * (2 + C1 / c ^ 2) * (τ * (√(A k) + τ)) := by
    have : D1 * 1 ≤ D1 * (2 + C1 / c ^ 2) := by
      gcongr; linarith [show 0 ≤ C1 / c ^ 2 by positivity]
    calc _ ≤ D1 * (τ * (√(A k) + τ)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  rw [abs_le]
  constructor <;> linarith

end BerndtssonZeros
