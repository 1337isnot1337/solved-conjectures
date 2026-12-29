import Conjectures.BksSkewNormality.Mix

/-!
# The characteristic function when the number of cells outside a longest line is large

The characteristic function of the standardized major index is close to that of the standard normal
law, uniformly over all skew diagrams with many cells outside a longest line.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

open Straight

variable {s : Diagram}

/-- The characteristic function, conditioned on the random shape. -/
theorem Ph_mix (hs : skew s) (z : ℂ) :
    Ph s z = (∑ f ∈ tabs s, Complex.exp (Complex.I * ((avg (V f) : ℂ) - avg s) * z) *
      Ph (V f) z) / (tabs s).card := by
  have key : ∀ G : Diagram → ℕ → ℂ, ∑ f ∈ tabs s, G (V f) (major f) =
      ∑ f ∈ tabs s, (∑ q ∈ tabs (V f), G (V f) (major q)) / (tabs (V f)).card := by
    intro G
    have hre := sum_V hs fun ν d => (G ν (wsum 1 d)).re
    have him := sum_V hs fun ν d => (G ν (wsum 1 d)).im
    simp only [major_eq]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.re_sum]
      simp only [Complex.div_natCast_re, Complex.re_sum]
      exact hre
    · rw [Complex.im_sum, Complex.im_sum]
      simp only [Complex.div_natCast_im, Complex.im_sum]
      exact him
  rw [Ph, key fun _ x => Complex.exp (Complex.I * ((x : ℂ) - avg s) * z)]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  rw [Ph, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [← Complex.exp_add]; congr 1; ring

theorem norm_exp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

/-- Comparison of a mixture of characteristic functions with a constant. -/
theorem Ph_sub_le (hs : skew s) (z : ℝ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖Ph s z - c‖ ≤ Ex s (fun f => ‖Ph (V f) z - c‖) + Ex s fun f => |avg (V f) - avg s| * |z| := by
  have h0 : (0 : ℝ) < (tabs s).card := by exact_mod_cast card_tabs_pos s
  have h0' : ((tabs s).card : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have e : Ph s z - c = (∑ f ∈ tabs s, (Complex.exp (Complex.I * ((avg (V f) : ℂ) - avg s) * z) *
      Ph (V f) z - c)) / (tabs s).card := by
    rw [Ph_mix hs, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h0']
  rw [e, norm_div, Complex.norm_natCast, ← Ex_add]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)) h0.le
  have e1 : Complex.I * ((avg (V f) : ℂ) - avg s) * z =
      Complex.I * (((avg (V f) - avg s) * z : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  set x : ℝ := (avg (V f) - avg s) * z with hx
  have h1 : ‖Complex.exp (Complex.I * x) - 1‖ ≤ |x| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    simpa using this
  calc _ = ‖Complex.exp (Complex.I * x) * (Ph (V f) z - c) + (Complex.exp (Complex.I * x) - 1) * c‖ := by
        congr 1; ring
    _ ≤ ‖Ph (V f) z - c‖ + |x| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_exp_I_mul, one_mul]
        · rw [norm_mul]
          exact (mul_le_mul h1 hc (norm_nonneg _) (abs_nonneg _)).trans (mul_one _).le
    _ = _ := by rw [hx, abs_mul]

theorem exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
    intro x y hx hxy
    have h1 := Real.add_one_le_exp (-(y - x))
    have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.exp_pos (-x)
    have h5 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
    nlinarith
  rcases le_total x y with h | h
  · exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key hy h

/-- The characteristic function of a straight shape at the scale of a nearby variance. -/
theorem straight.Ph_gauss {ν : Diagram} (hν : straight ν) (h0 : 0 < ν.card) {σ t a : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (haf : (aft ν : ℝ) ≤ a) (h1 : a * (ν.card : ℝ) ^ 2 / 576 ≤ σ ^ 2)
    (h2 : 2 * 576 ^ 2 * t ^ 4 ≤ a) (h3 : 576 * t ^ 2 ≤ a) :
    ‖Ph ν ((t / σ : ℝ) : ℂ) - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤
      4 * 576 ^ 2 * t ^ 4 / a + t ^ 2 / 2 * (|sd ν ^ 2 - σ ^ 2| / σ ^ 2) := by
  have hn : (0 : ℝ) < ν.card := by exact_mod_cast h0
  set n : ℝ := (ν.card : ℝ) with hnn
  have hq : (n / σ) ^ 2 ≤ 576 / a := by
    rw [div_pow, div_le_div_iff₀ (by positivity) ha]
    linarith
  have hz : ‖((t / σ : ℝ) : ℂ)‖ = |t| / σ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hσ]
  obtain ⟨E, hE, hP⟩ := (hν.small h0).1 ((t / σ : ℝ) : ℂ) (by
    rw [hz]
    refine le_of_sq_le_sq ?_ zero_le_one
    calc (|t| / σ * n) ^ 2 = t ^ 2 * (n / σ) ^ 2 := by rw [mul_pow, div_pow, sq_abs]; ring
      _ ≤ t ^ 2 * (576 / a) := by gcongr
      _ ≤ 1 ^ 2 := by rw [mul_div_assoc', div_le_iff₀ ha]; linarith)
  have hE' : ‖E‖ ≤ 2 * 576 ^ 2 * t ^ 4 / a := by
    refine hE.trans ?_
    rw [hz]
    calc 2 * (aft ν : ℝ) * n ^ 4 * (|t| / σ) ^ 4 = 2 * aft ν * t ^ 4 * ((n / σ) ^ 2) ^ 2 := by
          rw [div_pow, show |t| ^ 4 = t ^ 4 by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
          ring
      _ ≤ 2 * a * t ^ 4 * (576 / a) ^ 2 := by gcongr
      _ = _ := by field_simp
  have hE1 : ‖E‖ ≤ 1 := hE'.trans ((div_le_one ha).2 h2)
  have hx0 : (0 : ℝ) ≤ sd ν ^ 2 * (t / σ) ^ 2 / 2 := by positivity
  have e1 : Complex.exp (-((sd ν) ^ 2 : ℝ) * ((t / σ : ℝ) : ℂ) ^ 2 / 2 + E) =
      ((Real.exp (-(sd ν ^ 2 * (t / σ) ^ 2 / 2)) : ℝ) : ℂ) * Complex.exp E := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-(t : ℂ) ^ 2 / 2) = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hP, e1, e2]
  have h4 := Complex.norm_exp_sub_one_le hE1
  have h5 : Real.exp (-(sd ν ^ 2 * (t / σ) ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 := exp_neg_sub_le hx0 (show 0 ≤ t ^ 2 / 2 by positivity)
  set P := Real.exp (-(sd ν ^ 2 * (t / σ) ^ 2 / 2))
  have hP0 : 0 ≤ P := (Real.exp_pos _).le
  calc _ = ‖(P : ℂ) * (Complex.exp E - 1) + ((P - Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)‖ := by
        congr 1; push_cast; ring
    _ ≤ 1 * (2 * ‖E‖) + |sd ν ^ 2 * (t / σ) ^ 2 / 2 - t ^ 2 / 2| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP0]; gcongr
        · rw [Complex.norm_real, Real.norm_eq_abs]; exact h6
    _ ≤ _ := by
        have e3 : sd ν ^ 2 * (t / σ) ^ 2 / 2 - t ^ 2 / 2 =
            t ^ 2 / 2 * ((sd ν ^ 2 - σ ^ 2) / σ ^ 2) := by field_simp
        rw [e3, abs_mul, abs_div (sd ν ^ 2 - σ ^ 2), abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity),
          abs_of_nonneg (show 0 ≤ σ ^ 2 by positivity)]
        have : 1 * (2 * (2 * 576 ^ 2 * t ^ 4 / a)) = 4 * 576 ^ 2 * t ^ 4 / a := by ring
        rw [← this]; gcongr

/-- The characteristic function of the standardized major index is nearly Gaussian. -/
theorem Ph_near_gauss (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℕ, ∀ s : Diagram, skew s → A ≤ aft s →
    ‖Ph s ((t / sd s : ℝ) : ℂ) - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤ ε := by
  set κ := min 1 (ε / (4 * (1 + t ^ 2))) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (1 + t ^ 2) ≤ ε / 4 := by
    calc _ ≤ ε / (4 * (1 + t ^ 2)) * (1 + t ^ 2) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨A, hA⟩ := concentration (η := κ ^ 2) (by positivity) (pow_le_one₀ hκ0.le hκ1)
  refine ⟨max (max A 1) ⌈2 * 576 ^ 2 * t ^ 4 + 576 * t ^ 2 + 8 * 576 ^ 2 * t ^ 4 / ε⌉₊,
    fun s hs hsA => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hA s hs (by omega)
  have ha0 : 0 < aft s := by omega
  have ha : (0 : ℝ) < aft s := by exact_mod_cast ha0
  have hn0 : 0 < s.card := lt_of_lt_of_le ha0 (Nat.sub_le _ _)
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hn0
  have hbig : 2 * 576 ^ 2 * t ^ 4 + 576 * t ^ 2 + 8 * 576 ^ 2 * t ^ 4 / ε ≤ aft s :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hsA)
  have p1 : 0 ≤ 2 * 576 ^ 2 * t ^ 4 := by positivity
  have p2 : 0 ≤ 576 * t ^ 2 := by positivity
  have p3 : 0 ≤ 8 * 576 ^ 2 * t ^ 4 / ε := by positivity
  have hσ : 0 < sd s := by
    have h4 : 0 < sd s ^ 2 := lt_of_lt_of_le (by positivity) h1
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => by rw [← h] at h4; norm_num at h4
  have hc : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff,
      show -(t : ℂ) ^ 2 / 2 = ((-(t ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    nlinarith [sq_nonneg t]
  refine (Ph_sub_le hs _ hc).trans ?_
  have i1 : Ex s (fun f => ‖Ph (V f) ((t / sd s : ℝ) : ℂ) - Complex.exp (-(t : ℂ) ^ 2 / 2)‖) ≤
      4 * 576 ^ 2 * t ^ 4 / aft s + t ^ 2 / 2 * κ ^ 2 := by
    calc _ ≤ Ex s fun f => t ^ 2 / 2 * (1 / sd s ^ 2) * |sd (V f) ^ 2 - sd s ^ 2| +
          4 * 576 ^ 2 * t ^ 4 / aft s := Ex_mono s fun f hf => by
            refine ((V_straight f).Ph_gauss (by rwa [V_card]) hσ ha
              (by exact_mod_cast aft_V_le hs hn0 hf) (by rwa [V_card]) (by linarith)
              (by linarith)).trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [Ex_add, Ex_const, Ex_const_mul]
          have : t ^ 2 / 2 * (1 / sd s ^ 2) * Ex s (fun f => |sd (V f) ^ 2 - sd s ^ 2|) ≤
              t ^ 2 / 2 * (1 / sd s ^ 2) * (κ ^ 2 * sd s ^ 2) := by gcongr
          have e : t ^ 2 / 2 * (1 / sd s ^ 2) * (κ ^ 2 * sd s ^ 2) = t ^ 2 / 2 * κ ^ 2 := by
            field_simp
          linarith
  have i2 : Ex s (fun f => |avg (V f) - avg s| * |t / sd s|) ≤ κ * (1 + t ^ 2) / 2 := by
    calc _ ≤ Ex s fun f => (t ^ 2 / (2 * κ * sd s ^ 2)) * (avg (V f) - avg s) ^ 2 + κ / 2 :=
          Ex_mono s fun f _ => by
            set x := |avg (V f) - avg s| * |t / sd s| with hx
            have h4 : t ^ 2 / (2 * κ * sd s ^ 2) * (avg (V f) - avg s) ^ 2 = x ^ 2 / (2 * κ) := by
              rw [hx, mul_pow, sq_abs, sq_abs, div_pow]; field_simp
            rw [h4, ← sub_nonneg]
            have : x ^ 2 / (2 * κ) + κ / 2 - x = (x - κ) ^ 2 / (2 * κ) := by field_simp; ring
            rw [this]; positivity
      _ ≤ _ := by
          rw [Ex_add, Ex_const, Ex_const_mul]
          have : t ^ 2 / (2 * κ * sd s ^ 2) * Ex s (fun f => (avg (V f) - avg s) ^ 2) ≤
              t ^ 2 / (2 * κ * sd s ^ 2) * (κ ^ 2 * sd s ^ 2) := by gcongr
          have e : t ^ 2 / (2 * κ * sd s ^ 2) * (κ ^ 2 * sd s ^ 2) = κ * t ^ 2 / 2 := by field_simp
          linarith
  have i3 : 4 * 576 ^ 2 * t ^ 4 / aft s ≤ ε / 2 := by
    rw [div_le_iff₀ ha]
    have h4 : 8 * 576 ^ 2 * t ^ 4 / ε ≤ aft s := by linarith
    rw [div_le_iff₀ hε] at h4; linarith
  have i4 : t ^ 2 / 2 * κ ^ 2 ≤ κ * (1 + t ^ 2) / 2 := by
    have : κ ^ 2 ≤ κ := by nlinarith
    nlinarith [sq_nonneg t]
  linarith

end BksSkewNormality
