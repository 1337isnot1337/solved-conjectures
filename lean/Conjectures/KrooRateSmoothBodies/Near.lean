import Conjectures.KrooRateSmoothBodies.Kernel

/-!
# Comparison of the kernel with a radial function

For `z` near the boundary point `x` the product of the kernel and `f (z / p z)` is compared with
`f x * D (‖x - z‖ / R) ^ j`. Together with the bound for the kernel in the whole shell this gives
one pointwise estimate for all `z`.
-/

open Set Metric

namespace KrooRateSmoothBodies

/-- The arithmetic of the estimate near `x`. -/
lemma near_arith {F f β D D' t w M A l c c₁ c₂ c₃ : ℝ} {j : ℕ} (hj : 2 ≤ j)
    (hf : |f| ≤ A) (hl : 0 ≤ l) (hw : 0 ≤ w) (hc : 1 ≤ c)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hM : 0 < M) (ht : 1 ≤ t) (hMt : M * w ≤ t)
    (hFf : |F - f| ≤ l * (c₁ * w)) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hβ' : 1 - β ≤ c₂ * M * w ^ 2)
    (hD' : |D'| ≤ c / t) (hD : |D| ≤ c / t) (hDD : |D' - D| ≤ c₃ * w) :
    |F * (β * D' ^ j) - f * D ^ j| ≤
      (c ^ j * (c₁ + c₂ + j * c₃)) * (A + l) / M / t ^ (j - 2) := by
  have hA : 0 ≤ A := (abs_nonneg f).trans hf
  have ht0 : 0 < t := by linarith
  have hwt : w ≤ t / M := by rw [le_div_iff₀ hM]; linarith
  have hD'j : |D'| ^ j ≤ c ^ j / t ^ j := by rw [← div_pow]; gcongr
  have ht1 : t ^ j = t ^ (j - 2) * t ^ 2 := by rw [← pow_add]; congr 1; lia
  have ht2 : t ^ (j - 1) = t ^ (j - 2) * t := by rw [← pow_succ]; congr 1; lia
  have e1 : |(F - f) * (β * D' ^ j)| ≤ l * c₁ * c ^ j / M / t ^ (j - 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hβ]
    calc _ ≤ l * (c₁ * (t / M)) * (1 * (c ^ j / t ^ j)) := by
          have : |F - f| ≤ l * (c₁ * (t / M)) := hFf.trans (by gcongr)
          gcongr
      _ = l * c₁ * c ^ j / M / t ^ (j - 2) / t := by rw [ht1]; field_simp
      _ ≤ _ := div_le_self (by positivity) ht
  have e2 : |f * ((β - 1) * D' ^ j)| ≤ A * c₂ * c ^ j / M / t ^ (j - 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
    calc _ ≤ A * ((c₂ * M * (t / M) ^ 2) * (c ^ j / t ^ j)) := by
          have : 1 - β ≤ c₂ * M * (t / M) ^ 2 := hβ'.trans (by gcongr)
          gcongr
      _ = _ := by rw [ht1]; field_simp
  have e3 : |f * (D' ^ j - D ^ j)| ≤ A * (j * c₃) * c ^ j / M / t ^ (j - 2) := by
    rw [abs_mul]
    have h1 := abs_pow_sub_pow_le D' D j
    have h2 : max |D'| |D| ^ (j - 1) ≤ c ^ j / t ^ (j - 1) := by
      calc _ ≤ (c / t) ^ (j - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hD' hD) _
        _ = c ^ (j - 1) / t ^ (j - 1) := div_pow _ _ _
        _ ≤ _ := by gcongr; lia
    calc _ ≤ A * ((c₃ * (t / M)) * j * (c ^ j / t ^ (j - 1))) := by
          have h3 : |D' - D| ≤ c₃ * (t / M) := hDD.trans (by gcongr)
          have : |D' ^ j - D ^ j| ≤ (c₃ * (t / M)) * j * (c ^ j / t ^ (j - 1)) :=
            h1.trans (by gcongr)
          gcongr
      _ = _ := by rw [ht2]; field_simp
  have hs : F * (β * D' ^ j) - f * D ^ j =
      (F - f) * (β * D' ^ j) + f * ((β - 1) * D' ^ j) + f * (D' ^ j - D ^ j) := by ring
  rw [hs]
  refine (abs_add_three _ _ _).trans ((add_le_add_three e1 e2 e3).trans ?_)
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have key : l * c₁ + A * c₂ + A * (j * c₃) ≤ (c₁ + c₂ + j * c₃) * (A + l) := by
    nlinarith [mul_nonneg hl hc₂, mul_nonneg hA hc₁, mul_nonneg hl (mul_nonneg hj0 hc₃)]
  calc _ = c ^ j * (l * c₁ + A * c₂ + A * (j * c₃)) / M / t ^ (j - 2) := by ring
    _ ≤ c ^ j * ((c₁ + c₂ + j * c₃) * (A + l)) / M / t ^ (j - 2) := by gcongr
    _ = _ := by ring

section radial

variable {F : Type*} [NormedAddCommGroup F]

/-- The radial comparison function. -/
noncomputable def radial (ρ r₀ : ℝ) (j m : ℕ) (v : F) : ℝ :=
  (closedBall (0 : F) r₀).indicator (fun v ↦ ker m (‖v‖ / (4 * ρ)) ^ j) v

lemma radial_of_le {ρ r₀ : ℝ} {j m : ℕ} {v : F} (hv : ‖v‖ ≤ r₀) :
    radial ρ r₀ j m v = ker m (‖v‖ / (4 * ρ)) ^ j :=
  indicator_of_mem (by simpa using hv) _

lemma radial_of_lt {ρ r₀ : ℝ} {j m : ℕ} {v : F} (hv : r₀ < ‖v‖) : radial ρ r₀ j m v = 0 :=
  indicator_of_notMem (by simpa using hv) _

/-- The decreasing function that bounds the error. -/
noncomputable def weight (k m : ℕ) (v : F) : ℝ := ((1 + (2 * m + 1) * ‖v‖) ^ k)⁻¹

lemma weight_nonneg {k m : ℕ} (v : F) : 0 ≤ weight k m v := by unfold weight; positivity

end radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `r₀` is small enough for the estimates near a boundary point. -/
structure IsSmall (L ρ B r₀ : ℝ) : Prop where
  pos : 0 < r₀
  h1 : B * r₀ ≤ 1 / 2
  h2 : L * (1 + ρ * B) ^ 2 * r₀ ≤ 1 / 2
  h3 : 2 * ρ * (L * (1 + ρ * B) ^ 2) * r₀ ≤ 1 / 2
  h4 : r₀ ≤ ρ
  h5 : r₀ ≤ 1

lemma exists_isSmall {L ρ B : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ r₀, IsSmall L ρ B r₀ := by
  set q := L * (1 + ρ * B) ^ 2
  have hq : 0 ≤ q := by positivity
  set N := 2 * B + 2 * q + 4 * ρ * q + 1 / ρ + 1 with hN
  have hN0 : 0 < N := by positivity
  have hρ' : 0 < 1 / ρ := by positivity
  have hρq : 0 ≤ ρ * q := by positivity
  refine ⟨1 / N, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ hN0 two_pos]; linarith
  · rw [mul_one_div, div_le_div_iff₀ hN0 two_pos]; linarith
  · rw [mul_one_div, div_le_div_iff₀ hN0 two_pos]; linarith
  · rw [one_div_le hN0 hρ]; linarith
  · rw [div_le_one hN0]; linarith

variable {K : Set E} {ν : E → E →L[ℝ] ℝ} {L ρ B : ℝ} (h : IsBody K ν L ρ B)
include h

/-- Points of the shell near `x`. -/
lemma shell_of_near {r₀ : ℝ} (hr : IsSmall L ρ B r₀) {x z : E} (hx : gauge K x = 1)
    (hz : ‖x - z‖ ≤ r₀) : 1 / 2 ≤ gauge K z ∧ gauge K z ≤ 3 / 2 := by
  have h1 := h.abs_gauge_sub x z
  have h2 : B * ‖x - z‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hz h.B_pos.le).trans hr.h1
  rw [hx] at h1
  have := abs_le.1 (h1.trans h2)
  constructor <;> linarith [this.1, this.2]

lemma norm_proj_sub_le {x z : E} (hx : gauge K x = 1) (hz : 0 < gauge K z) :
    ‖x - (gauge K z)⁻¹ • z‖ ≤ (1 + ρ * B) * ‖x - z‖ := by
  have hρ := h.ρ_pos
  have hB := h.B_pos
  have h1 : ‖z - (gauge K z)⁻¹ • z‖ ≤ ρ * B * ‖x - z‖ := by
    have e : z - (gauge K z)⁻¹ • z = (1 - (gauge K z)⁻¹) • z := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    have e2 : 1 - (gauge K z)⁻¹ = -(gauge K x - gauge K z) * (gauge K z)⁻¹ := by
      rw [hx]; field_simp; ring
    rw [e2, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hz)]
    calc _ ≤ (B * ‖x - z‖) * (gauge K z)⁻¹ * (ρ * gauge K z) := by
          gcongr
          exacts [h.abs_gauge_sub x z, h.norm_le z]
      _ = _ := by field_simp
  calc _ ≤ ‖x - z‖ + ‖z - (gauge K z)⁻¹ • z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- The factor `a` differs from `1` by a term of second order. -/
lemma one_sub_coef_le {x z : E} (hx : gauge K x = 1) (hz : 0 < gauge K z) :
    1 - coef K ν x z ≤ L * (1 + ρ * B) ^ 2 * ‖x - z‖ ^ 2 := by
  have hL := h.L_nonneg
  calc _ ≤ L * ‖x - (gauge K z)⁻¹ • z‖ ^ 2 :=
        h.normal.quad _ (h.proj_mem hz) _ (h.mem_frontier.2 hx)
    _ ≤ L * ((1 + ρ * B) * ‖x - z‖) ^ 2 := by gcongr; exact norm_proj_sub_le h hx hz
    _ = _ := by ring

/-- The estimate near `x`. -/
lemma near_bound {r₀ : ℝ} (hr : IsSmall L ρ B r₀) {e j m : ℕ} (hj : 2 ≤ j) {κ A l : ℝ}
    (hκ : 0 ≤ κ) (hdeg : (e + 2 * m * j : ℕ) ≤ κ * (2 * m + 1)) (hl : 0 ≤ l) {f : E → ℝ}
    (hf : ∀ x ∈ frontier K, |f x| ≤ A)
    (hlip : ∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖) {x z : E}
    (hx : gauge K x = 1) (hz : ‖x - z‖ ≤ r₀) :
    |f ((gauge K z)⁻¹ • z) * kernel K ν (4 * ρ) e j m x z - f x * ker m (‖x - z‖ / (4 * ρ)) ^ j| ≤
      ((1 + 8 * ρ) ^ j * ((1 + ρ * B) + κ * (L * (1 + ρ * B) ^ 2) +
        j * (6 * ρ * (L * (1 + ρ * B) ^ 2)))) * (A + l) / (2 * m + 1) /
          (1 + (2 * m + 1) * ‖x - z‖) ^ (j - 2) := by
  have hρ := h.ρ_pos
  have hB := h.B_pos
  have hL := h.L_nonneg
  have hM : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨hz1, hz2⟩ := shell_of_near h hr hx hz
  have hz0 : 0 < gauge K z := by linarith
  have hq := one_sub_coef_le h hx hz0
  set q := L * (1 + ρ * B) ^ 2 with hq'
  have hq0 : 0 ≤ q := by positivity
  set w := ‖x - z‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  have hw1 : w ≤ 1 := hz.trans hr.h5
  have hqw : q * w ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hz hq0).trans hr.h2
  have hqw2 : q * w ^ 2 ≤ 1 / 2 := by nlinarith
  have ha1 := abs_coef_le h hx hz0
  set a := coef K ν x z with ha
  have ha2 : a ≤ 1 := (abs_le.1 ha1).2
  have ha3 : 1 / 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hxρ : ‖x‖ ≤ ρ := by simpa [hx] using h.norm_le x
  -- the displacement
  have hu : |‖a⁻¹ • x - z‖ - w| ≤ 2 * ρ * q * w ^ 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e1 : a⁻¹ • x - z - (x - z) = (a⁻¹ - 1) • x := by rw [sub_smul, one_smul]; abel
    have e2 : a⁻¹ - 1 ≤ 2 * (q * w ^ 2) := by
      have : a⁻¹ - 1 = (1 - a) * a⁻¹ := by field_simp
      rw [this]
      calc _ ≤ (q * w ^ 2) * 2 := by
            gcongr
            rw [inv_le_comm₀ ha0 two_pos]; linarith
        _ = _ := mul_comm _ _
    have e3 : 0 ≤ a⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ ha0).2 ha2)
    rw [e1, norm_smul, Real.norm_of_nonneg e3]
    calc _ ≤ 2 * (q * w ^ 2) * ρ := by gcongr
      _ = _ := by ring
  have hqw3 : 2 * ρ * q * w ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans hr.h3
  have hqw4 : 2 * ρ * q * w ^ 2 ≤ w / 2 := by nlinarith
  obtain ⟨hu1, hu2⟩ := abs_le.1 (hu.trans hqw4)
  set v := ‖a⁻¹ • x - z‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  have hwρ : w ≤ ρ := hz.trans hr.h4
  have hR : 0 < 4 * ρ := by positivity
  have hs1 : w / (4 * ρ) ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have hs2 : v / (4 * ρ) ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have hs1' : 0 ≤ w / (4 * ρ) := by positivity
  have hs2' : 0 ≤ v / (4 * ρ) := by positivity
  -- decay of the one-variable kernel
  have hdecay : ∀ s, 0 ≤ s → s / (4 * ρ) ≤ 1 / 2 → w ≤ 2 * s →
      |ker m (s / (4 * ρ))| ≤ (1 + 8 * ρ) / (1 + (2 * m + 1) * w) := by
    intro s hs hs' hws
    have h1 := mul_abs_ker_le (by positivity) (by linarith : s / (4 * ρ) ≤ 1) m
    have h2 := abs_ker_le_one (by positivity) (by linarith : s / (4 * ρ) ≤ 1) m
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ |ker m (s / (4 * ρ))| * (1 + (2 * m + 1) * (2 * s)) := by gcongr
      _ = |ker m (s / (4 * ρ))| +
          8 * ρ * ((2 * m + 1) * (s / (4 * ρ)) * |ker m (s / (4 * ρ))|) := by field_simp; ring
      _ ≤ 1 + 8 * ρ * 1 := by gcongr
      _ = _ := by ring
  rw [kernel_eq ha0.ne']
  refine near_arith hj (hf x (h.mem_frontier.2 hx)) hl hw0 (by linarith) (by positivity)
    (by positivity) (by positivity) (by linarith) ?_ (by linarith) ?_ (by positivity)
    (pow_le_one₀ ha0.le ha2) ?_ (hdecay v hv0 hs2 (by linarith)) (hdecay w hw0 hs1 (by linarith)) ?_
  · have : 0 ≤ (2 * m + 1) * w := by positivity
    linarith
  · rw [abs_sub_comm]
    refine (hlip x (h.mem_frontier.2 hx) _ (h.proj_mem hz0)).trans ?_
    gcongr
    exact norm_proj_sub_le h hx hz0
  · have h1 := one_add_mul_le_pow (a := a - 1) (by linarith) (e + 2 * m * j)
    rw [add_sub_cancel] at h1
    calc _ ≤ ((e + 2 * m * j : ℕ) : ℝ) * (1 - a) := by linarith
      _ ≤ κ * (2 * m + 1) * (q * w ^ 2) := by gcongr
      _ = _ := by ring
  · change |ker m (v / (4 * ρ)) - ker m (w / (4 * ρ))| ≤ _
    rcases hw0.eq_or_lt with h0 | h0
    · have : v = w := by
        have := abs_nonneg (v - w)
        rw [← h0] at hu ⊢
        simpa using hu
      rw [this, sub_self, abs_zero]; positivity
    · have h1 := mul_abs_ker_sub_le hs1' hs1 hs2' hs2 m
      rw [← sub_div, abs_div, abs_of_pos hR, abs_sub_comm w v] at h1
      have h2 : w * |ker m (w / (4 * ρ)) - ker m (v / (4 * ρ))| ≤ 3 * |v - w| := by
        have := mul_le_mul_of_nonneg_left h1 hR.le
        field_simp at this
        linarith
      rw [abs_sub_comm]
      refine le_of_mul_le_mul_left (h2.trans ?_) h0
      linarith

/-- The shell over which the kernel is integrated. -/
def shell (K : Set E) : Set E := {z | 1 / 2 ≤ gauge K z ∧ gauge K z ≤ 3 / 2}

/-- The pointwise estimate for all `z`. The constant depends on neither `m`, `x`, `z` nor `f`. -/
theorem pointwise_bound {r₀ : ℝ} (hr : IsSmall L ρ B r₀) {j k : ℕ} (hjk : k + 2 ≤ j) {κ : ℝ}
    (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (e m : ℕ), Even e → j ≤ e →
      (e + 2 * m * j : ℕ) ≤ κ * (2 * m + 1) → ∀ (A l : ℝ), 0 ≤ l → ∀ f : E → ℝ,
      (∀ x ∈ frontier K, |f x| ≤ A) →
      (∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖) →
      (∀ x ∈ frontier K, f (-x) = f x) → ∀ x ∈ frontier K, ∀ z,
      |(shell K).indicator (fun z ↦ f ((gauge K z)⁻¹ • z) * kernel K ν (4 * ρ) e j m x z) z -
        f x * (radial ρ r₀ j m (x - z) + radial ρ r₀ j m (x + z))| ≤
        C * (A + l) / (2 * m + 1) * (weight k m (x - z) + weight k m (x + z)) := by
  have hρ := h.ρ_pos
  have hB := h.B_pos
  have hL := h.L_nonneg
  have hr0 := hr.pos
  set C₁ := (1 + 8 * ρ) ^ j * ((1 + ρ * B) + κ * (L * (1 + ρ * B) ^ 2) +
        j * (6 * ρ * (L * (1 + ρ * B) ^ 2))) with hC₁
  set c := 1 + 4 * ρ * (1 + 2 * B * ρ) with hc
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hc0 : 0 ≤ c := by positivity
  refine ⟨C₁ + c ^ j / r₀, by positivity, fun e m he hje hdeg A l hl f hf hlip heven x hx z ↦ ?_⟩
  have hx1 := h.mem_frontier.1 hx
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf x hx)
  have hM : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hx2 : 4 * r₀ ≤ 2 * ‖x‖ := by
    have h1 := h.gauge_le x
    rw [hx1] at h1
    have h2 : B * (2 * r₀) ≤ B * ‖x‖ := by linarith [hr.h1]
    linarith [le_of_mul_le_mul_left h2 hB]
  have hfar : ∀ {z : E}, ‖x - z‖ ≤ r₀ → r₀ < ‖x + z‖ := by
    intro z hz
    have : ‖(2 : ℝ) • x‖ ≤ ‖x - z‖ + ‖x + z‖ := by
      have e : (2 : ℝ) • x = (x - z) + (x + z) := by rw [two_smul]; abel
      rw [e]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg two_pos.le] at this
    linarith
  -- both near cases
  have hnear : ∀ {x' : E}, gauge K x' = 1 → f x' = f x → ‖x' - z‖ ≤ r₀ →
      |f ((gauge K z)⁻¹ • z) * kernel K ν (4 * ρ) e j m x' z -
        f x * ker m (‖x' - z‖ / (4 * ρ)) ^ j| ≤
        (C₁ + c ^ j / r₀) * (A + l) / (2 * m + 1) * weight k m (x' - z) := by
    intro x' hx' hfx hz
    have h1 := near_bound h hr (e := e) (m := m) (by lia : 2 ≤ j) hκ hdeg hl hf hlip hx' hz
    rw [hfx] at h1
    refine h1.trans ?_
    rw [div_eq_mul_inv _ ((1 + (2 * m + 1) * ‖x' - z‖) ^ (j - 2)), weight]
    have h2 : 1 ≤ 1 + (2 * m + 1) * ‖x' - z‖ := le_add_of_nonneg_right (by positivity)
    have h3 : (1 + (2 * m + 1) * ‖x' - z‖) ^ k ≤ (1 + (2 * m + 1) * ‖x' - z‖) ^ (j - 2) :=
      pow_le_pow_right₀ h2 (by lia)
    have h4 : 0 ≤ c ^ j / r₀ := by positivity
    gcongr
    linarith
  have hC : 0 ≤ (C₁ + c ^ j / r₀) * (A + l) / (2 * m + 1) := by positivity
  by_cases h1 : ‖x - z‖ ≤ r₀
  · rw [indicator_of_mem (show z ∈ shell K from shell_of_near h hr hx1 h1), radial_of_le h1,
      radial_of_lt (hfar h1),
      add_zero]
    refine (hnear hx1 rfl h1).trans ?_
    gcongr
    exact le_add_of_nonneg_right (weight_nonneg _)
  by_cases h2 : ‖x + z‖ ≤ r₀
  · have e1 : ‖-x - z‖ = ‖x + z‖ := by rw [← norm_neg]; congr 1; abel
    have hx' : gauge K (-x) = 1 := by rw [h.gauge_neg', hx1]
    rw [indicator_of_mem (show z ∈ shell K from shell_of_near h hr hx' (e1.trans_le h2)),
      radial_of_le h2, radial_of_lt (not_le.1 h1), zero_add]
    have h3 := hnear hx' (heven x hx) (e1.trans_le h2)
    rw [kernel_neg he, e1, weight, e1] at h3
    refine h3.trans ?_
    gcongr
    exact le_add_of_nonneg_left (weight_nonneg _)
  rw [radial_of_lt (not_le.1 h1), radial_of_lt (not_le.1 h2), add_zero, mul_zero, sub_zero]
  by_cases hz : z ∈ shell K
  · rw [indicator_of_mem hz, abs_mul]
    have hz0 : 0 < gauge K z := by linarith [hz.1]
    have h3 := kernel_bound h hx1 hz0 hz.2 hje (m := m) (by lia)
    set μ := min ‖x - z‖ ‖x + z‖ with hμ
    have hμ0 : r₀ < μ := lt_min (not_le.1 h1) (not_le.1 h2)
    have hμ1 : 0 < μ := hr0.trans hμ0
    set t := 1 + (2 * m + 1) * μ with ht
    have ht1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
    have ht2 : (2 * m + 1) * r₀ ≤ t := by
      have : (2 * m + 1) * r₀ ≤ (2 * m + 1) * μ := by gcongr
      linarith
    have h4 : (t ^ k)⁻¹ ≤ weight k m (x - z) + weight k m (x + z) := by
      rcases min_choice ‖x - z‖ ‖x + z‖ with e1 | e1
      · rw [ht, hμ, e1]; exact le_add_of_nonneg_right (weight_nonneg _)
      · rw [ht, hμ, e1]; exact le_add_of_nonneg_left (weight_nonneg _)
    have h5 : t ^ k * ((2 * m + 1) * r₀) ≤ t ^ j := by
      calc _ ≤ t ^ k * t := by gcongr
        _ = t ^ (k + 1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ ht1 (by lia)
    calc _ ≤ A * (c / t) ^ j := by
          gcongr
          exact hf _ (h.proj_mem hz0)
      _ = A * (c ^ j / t ^ j) := by rw [div_pow]
      _ ≤ A * (c ^ j / (t ^ k * ((2 * m + 1) * r₀))) := by gcongr
      _ = c ^ j / r₀ * A / (2 * m + 1) * (t ^ k)⁻¹ := by field_simp
      _ ≤ (C₁ + c ^ j / r₀) * (A + l) / (2 * m + 1) * (t ^ k)⁻¹ := by gcongr <;> linarith
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hz, abs_zero]
    exact mul_nonneg hC (add_nonneg (weight_nonneg _) (weight_nonneg _))

end KrooRateSmoothBodies
