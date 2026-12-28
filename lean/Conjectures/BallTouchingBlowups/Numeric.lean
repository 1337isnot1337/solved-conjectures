import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Numerical inequalities for cut trees

* `two_holder`, `list_holder`: Hölder's inequality for `x ^ ε * y ^ (1 - ε)`.
* `exists_potential`: a function `G` with `G x ≤ 2 x` that pays for all cuts of a cut tree. It takes
  the place of the chain and antichain argument in Lemma 8 of the written proof.
-/

namespace BallTouchingBlowups

open Real

/-- Hölder's inequality for two pairs. -/
lemma two_holder {ε x y X Y : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    x ^ ε * y ^ (1 - ε) + X ^ ε * Y ^ (1 - ε) ≤ (x + X) ^ ε * (y + Y) ^ (1 - ε) := by
  rcases (add_nonneg hx hX).eq_or_lt with h | hS
  · have hx0 : x = 0 := by linarith
    have hX0 : X = 0 := by linarith
    simp [hx0, hX0, zero_rpow hε.ne']
  rcases (add_nonneg hy hY).eq_or_lt with h | hT
  · have hy0 : y = 0 := by linarith
    have hY0 : Y = 0 := by linarith
    simp [hy0, hY0, zero_rpow (by linarith : (1 - ε) ≠ 0)]
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ ε * v ^ (1 - ε) ≤
      (ε * (u / (x + X)) + (1 - ε) * (v / (y + Y))) * ((x + X) ^ ε * (y + Y) ^ (1 - ε)) := by
    intro u v hu hv
    have h := geom_mean_le_arith_mean2_weighted hε.le (by linarith : 0 ≤ 1 - ε)
      (div_nonneg hu hS.le) (div_nonneg hv hT.le) (by ring)
    have h2 := mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ (x + X) ^ ε * (y + Y) ^ (1 - ε))
    refine le_trans (le_of_eq ?_) h2
    rw [div_rpow hu hS.le, div_rpow hv hT.le]
    have := rpow_pos_of_pos hS ε
    have := rpow_pos_of_pos hT (1 - ε)
    field_simp
  refine (add_le_add (key x y hx hy) (key X Y hX hY)).trans (le_of_eq ?_)
  have : (ε * (x / (x + X)) + (1 - ε) * (y / (y + Y))) +
      (ε * (X / (x + X)) + (1 - ε) * (Y / (y + Y))) = 1 := by field_simp; ring
  rw [← add_mul, this, one_mul]

/-- Hölder's inequality for sums over a list. -/
lemma list_holder {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {β : Type*} (l : List β) (f g : β → ℝ)
    (hf : ∀ b ∈ l, 0 ≤ f b) (hg : ∀ b ∈ l, 0 ≤ g b) :
    (l.map fun b => f b ^ ε * g b ^ (1 - ε)).sum ≤ (l.map f).sum ^ ε * (l.map g).sum ^ (1 - ε) := by
  induction l with
  | nil => simp [zero_rpow hε.ne']
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons, forall_eq_or_imp] at hf hg
    refine (add_le_add le_rfl (ih hf.2 hg.2)).trans (two_holder hε hε1 hf.1 hg.1 ?_ ?_)
    · exact List.sum_nonneg (by simpa using hf.2)
    · exact List.sum_nonneg (by simpa using hg.2)

/-- A function `G` that pays for the cuts below a set of measure `x`. If a set of measure `x > K`
is divided into sets of measures `y₁` and `y₂`, then `G` grows enough to pay for one more cut. -/
structure Potential (ε σ C₁ K : ℝ) (G : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  le_two_mul : ∀ x, K < x → G x ≤ 2 * x
  count : ∀ x y₁ y₂, K < x → y₁ ≤ (1 - σ / 2) * x → y₂ ≤ (1 - σ / 2) * x →
    y₁ + y₂ ≤ x + C₁ * x ^ (1 - ε) → 1 + G y₁ + G y₂ ≤ G x
  pow : ∀ x y₁ y₂, K < x → y₁ ≤ (1 - σ / 2) * x → y₂ ≤ (1 - σ / 2) * x →
    y₁ + y₂ ≤ x + C₁ * x ^ (1 - ε) → 1 + (G y₁ + G y₂) ^ ε ≤ G x ^ ε

/-- One step of the induction over a cut tree, for the sum of `μ(U) ^ (1 - ε)` over all cuts. -/
lemma Potential.holder {ε σ C₁ K : ℝ} {G : ℝ → ℝ} (h : Potential ε σ C₁ K G) (hε : 0 < ε)
    (hε1 : ε < 1) {x y₁ y₂ μ μ₁ μ₂ : ℝ} (hx : K < x) (h₁ : y₁ ≤ (1 - σ / 2) * x)
    (h₂ : y₂ ≤ (1 - σ / 2) * x) (h₃ : y₁ + y₂ ≤ x + C₁ * x ^ (1 - ε)) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hμ : μ₁ + μ₂ ≤ μ) :
    μ ^ (1 - ε) + (G y₁ ^ ε * μ₁ ^ (1 - ε) + G y₂ ^ ε * μ₂ ^ (1 - ε)) ≤ G x ^ ε * μ ^ (1 - ε) := by
  have h4 := two_holder hε hε1 (h.nonneg y₁) hμ₁ (h.nonneg y₂) hμ₂
  have h5 : (μ₁ + μ₂) ^ (1 - ε) ≤ μ ^ (1 - ε) :=
    rpow_le_rpow (by positivity) hμ (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5
    (rpow_nonneg (add_nonneg (h.nonneg y₁) (h.nonneg y₂)) ε)
  have h7 := mul_le_mul_of_nonneg_right (h.pow x y₁ y₂ hx h₁ h₂ h₃)
    (rpow_nonneg (by linarith : 0 ≤ μ) (1 - ε))
  linarith

/-- The tangent inequality for the power `ε` that is used in `exists_potential`. -/
lemma pow_step {ε x s g : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hx0 : 0 < x) (hs0 : 0 ≤ s) (hgx : x ≤ g)
    (hgx2 : g ≤ 2 * x) (h : s ≤ g - 2 / ε * x ^ (1 - ε)) : 1 + s ^ ε ≤ g ^ ε := by
  have hr0 : 0 < x ^ (1 - ε) := rpow_pos_of_pos hx0 _
  have hgx0 : 0 < g := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 2 / ε * x ^ (1 - ε) / g := ⟨_, rfl⟩
  have hqg : g * q = 2 / ε * x ^ (1 - ε) := by rw [hq]; field_simp
  have h1 : s ≤ g * (1 + -q) := by linarith
  have h2 : 0 ≤ 1 + -q := by
    by_contra hcon
    have := mul_neg_of_pos_of_neg hgx0 (not_le.1 hcon)
    linarith
  have h3 := rpow_le_rpow hs0 h1 hε.le
  rw [mul_rpow hgx0.le h2] at h3
  have h4 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -q) hε.le hε1.le
  have h5 : 0 < g ^ ε := rpow_pos_of_pos hgx0 _
  have h6 := mul_le_mul_of_nonneg_left h4 h5.le
  have h7 : 1 ≤ g ^ ε * (ε * q) := by
    have e1 : g ^ ε * g ^ (1 - ε) = g := by
      rw [← rpow_add hgx0]; simp
    have h8 : g ^ (1 - ε) ≤ 2 * x ^ (1 - ε) := by
      refine (rpow_le_rpow hgx0.le hgx2 (by linarith)).trans ?_
      rw [mul_rpow (by norm_num) hx0.le]
      refine mul_le_mul_of_nonneg_right ?_ hr0.le
      calc (2 : ℝ) ^ (1 - ε) ≤ 2 ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := rpow_one 2
    have e3 : ε * q = 2 * x ^ (1 - ε) / g := by rw [hq]; field_simp
    rw [e3, mul_div_assoc', le_div_iff₀ hgx0, one_mul]
    calc g = g ^ ε * g ^ (1 - ε) := e1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 h5.le
  linarith

theorem exists_potential {ε σ C₁ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hC : 0 ≤ C₁) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∃ G, Potential ε σ C₁ K G := by
  set ρ : ℝ := 1 - σ / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  set δ : ℝ := ρ ^ (-ε) - 1 with hδ
  have hδ0 : 0 < δ := by
    have := one_lt_rpow_of_pos_of_lt_one_of_neg hρ0 hρ1 (neg_lt_zero.2 hε)
    linarith
  set κ : ℝ := (2 * C₁ + 2 / ε + 1) / δ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκδ : κ * δ = 2 * C₁ + 2 / ε + 1 := by rw [hκ]; field_simp
  set M : ℝ := (κ + 1) ^ (1 / ε) with hM
  have hM1 : 1 ≤ M := one_le_rpow (by linarith) (by positivity)
  have hMε : M ^ ε = κ + 1 := by
    rw [hM, ← rpow_mul (by linarith), one_div_mul_cancel hε.ne', rpow_one]
  have hK₀ : 1 ≤ 2 / σ * M := by
    have : 1 ≤ 2 / σ := by rw [le_div_iff₀ hσ]; linarith
    nlinarith
  refine ⟨2 / σ * M, hK₀, fun K hK => ?_⟩
  set K₁ : ℝ := σ / 2 * K with hK₁
  have hMK : M ≤ K₁ := by
    have := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ σ / 2)
    have e : σ / 2 * (2 / σ * M) = M := by field_simp
    rw [e] at this; exact this
  have hK0 : 0 < K := by linarith
  have hK₁K : K₁ ≤ K := by rw [hK₁]; nlinarith
  -- the function
  set g : ℝ → ℝ := fun x => 2 * x - κ * x ^ (1 - ε) with hg
  have split : ∀ x : ℝ, 0 < x → x ^ (1 - ε) = x * x ^ (-ε) := by
    intro x hx
    rw [show 1 - ε = 1 + -ε by ring, rpow_add hx, rpow_one]
  have small : ∀ x, K₁ ≤ x → κ * x ^ (-ε) ≤ 1 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : κ + 1 ≤ x ^ ε := hMε ▸ rpow_le_rpow (by linarith) (hMK.trans hx) hε.le
    rw [rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have g_ge : ∀ x, K₁ ≤ x → x ≤ g x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 := mul_le_mul_of_nonneg_left (small x hx) hx0.le
    simp only [hg, split x hx0]; nlinarith
  have g_mono : ∀ x y, K₁ ≤ x → x ≤ y → g x ≤ g y := by
    intro x y hx hxy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have h1 : y ^ (-ε) ≤ x ^ (-ε) := rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
    have h2 := small x hx
    simp only [hg, split x hx0, split y hy0]
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hy0.le hκ0.le)
    have h4 := mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ 2 - κ * x ^ (-ε))
    nlinarith
  have main : ∀ x y₁ y₂, K < x → y₁ ≤ (1 - σ / 2) * x → y₂ ≤ (1 - σ / 2) * x →
      y₁ + y₂ ≤ x + C₁ * x ^ (1 - ε) →
      g (max y₁ K₁) + g (max y₂ K₁) ≤ g x - (2 / ε + 1) * x ^ (1 - ε) := by
    intro x y₁ y₂ hx h₁ h₂ h₃
    have hx0 : 0 < x := by linarith
    have hr0 : 0 < x ^ (1 - ε) := rpow_pos_of_pos hx0 _
    have hx₁ : K₁ ≤ σ / 2 * x := by rw [hK₁]; nlinarith
    have hhalf : σ / 2 * x ≤ (1 - σ / 2) * x := by nlinarith
    obtain ⟨x₁, x₂, a₁, a₂, b₁, b₂, c₁, c₂⟩ : ∃ x₁ x₂, max y₁ K₁ ≤ x₁ ∧ max y₂ K₁ ≤ x₂ ∧
        x₁ ≤ (1 - σ / 2) * x ∧ x₂ ≤ (1 - σ / 2) * x ∧ x ≤ x₁ + x₂ ∧
        x₁ + x₂ ≤ x + C₁ * x ^ (1 - ε) := by
      set z₁ := max y₁ (σ / 2 * x)
      set z₂ := max y₂ (σ / 2 * x)
      have hz₁ : z₁ ≤ (1 - σ / 2) * x := max_le h₁ hhalf
      have hz₂ : z₂ ≤ (1 - σ / 2) * x := max_le h₂ hhalf
      have w₁ : max y₁ K₁ ≤ z₁ := max_le_max le_rfl hx₁
      have w₂ : max y₂ K₁ ≤ z₂ := max_le_max le_rfl hx₁
      have v₁ : σ / 2 * x ≤ z₁ := le_max_right _ _
      have hCr : 0 ≤ C₁ * x ^ (1 - ε) := by positivity
      rcases le_total x (z₁ + z₂) with h | h
      · refine ⟨z₁, z₂, w₁, w₂, hz₁, hz₂, h, ?_⟩
        rcases max_cases y₁ (σ / 2 * x) with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
        rcases max_cases y₂ (σ / 2 * x) with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;>
        simp only [z₁, z₂, e₁, e₂] at hz₁ hz₂ ⊢ <;> linarith
      · exact ⟨z₁, x - z₁, w₁, by linarith, hz₁, by linarith, by linarith, by linarith⟩
    have hy₁ : K₁ ≤ x₁ := (le_max_right _ _).trans a₁
    have hy₂ : K₁ ≤ x₂ := (le_max_right _ _).trans a₂
    have m₁ := g_mono _ _ (le_max_right y₁ K₁) a₁
    have m₂ := g_mono _ _ (le_max_right y₂ K₁) a₂
    -- the powers of the parts
    have part : ∀ u, 0 < u → u ≤ ρ * x → u * (ρ ^ (-ε) * x ^ (-ε)) ≤ u ^ (1 - ε) := by
      intro u hu hux
      rw [split u hu, ← mul_rpow hρ0.le hx0.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hu hux (by linarith)) hu.le
    have p₁ := part x₁ (by linarith) b₁
    have p₂ := part x₂ (by linarith) b₂
    have hq : (1 + δ) * x ^ (1 - ε) ≤ x₁ ^ (1 - ε) + x₂ ^ (1 - ε) := by
      have h5 : 0 ≤ ρ ^ (-ε) * x ^ (-ε) := by positivity
      have h6 := mul_le_mul_of_nonneg_right c₁ h5
      have : (1 + δ) * x ^ (1 - ε) = x * (ρ ^ (-ε) * x ^ (-ε)) := by
        rw [split x hx0, hδ]; ring
      rw [this]; nlinarith
    have hq' := mul_le_mul_of_nonneg_left hq hκ0.le
    have e : κ * ((1 + δ) * x ^ (1 - ε)) =
        κ * x ^ (1 - ε) + (2 * C₁ + 2 / ε + 1) * x ^ (1 - ε) := by rw [← hκδ]; ring
    rw [e] at hq'
    simp only [hg] at m₁ m₂ ⊢
    linarith
  have hnn : ∀ y, 1 ≤ g (max y K₁) := fun y =>
    (hM1.trans hMK).trans ((le_max_right y K₁).trans (g_ge _ (le_max_right y K₁)))
  refine ⟨fun x => g (max x K₁), fun x => zero_le_one.trans (hnn x), ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 < x := by linarith
    simp only [max_eq_left (hK₁K.trans hx.le), hg]
    have : 0 ≤ κ * x ^ (1 - ε) := by positivity
    linarith
  · intro x y₁ y₂ hx h₁ h₂ h₃
    have h := main x y₁ y₂ hx h₁ h₂ h₃
    have hx1 : 1 ≤ x ^ (1 - ε) := one_le_rpow (by linarith) (by linarith)
    have h2ε : 0 ≤ 2 / ε * x ^ (1 - ε) := by positivity
    simp only [max_eq_left (hK₁K.trans hx.le)]
    linarith
  · intro x y₁ y₂ hx h₁ h₂ h₃
    have h := main x y₁ y₂ hx h₁ h₂ h₃
    have hx0 : 0 < x := by linarith
    simp only [max_eq_left (hK₁K.trans hx.le)]
    have hr0 : 0 < x ^ (1 - ε) := rpow_pos_of_pos hx0 _
    have hκr : 0 ≤ κ * x ^ (1 - ε) := by positivity
    refine pow_step hε hε1 hx0 (add_nonneg (zero_le_one.trans (hnn y₁))
      (zero_le_one.trans (hnn y₂))) (g_ge x (hK₁K.trans hx.le)) ?_ (by linarith)
    simp only [hg]; linarith

/-- A function that bounds the number of nested cuts below a set of measure `x`. -/
theorem exists_height {σ K : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hK : 1 ≤ K) :
    ∃ (ψ : ℝ → ℝ) (c : ℝ), 0 < c ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x y, K < x → y ≤ (1 - σ / 2) * x → 1 + ψ y ≤ ψ x) ∧
      ∀ x n, 1 ≤ n → x ≤ 4 * K * n → ψ x ≤ c * (1 + log n) := by
  set ρ : ℝ := 1 - σ / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hlρ : 0 < -log ρ := neg_pos.2 (log_neg hρ0 hρ1)
  have hρK : 0 < ρ * K := by positivity
  have hmax : ∀ x, 0 < max x (ρ * K) := fun x => hρK.trans_le (le_max_right _ _)
  have h4 : 1 < 4 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  refine ⟨fun x => (log (max x (ρ * K)) - log (ρ * K)) / (-log ρ),
    (1 + log (4 / ρ)) / (-log ρ), ?_, fun x => ?_, fun x y hx hy => ?_, fun x n hn hx => ?_⟩
  · have := log_pos h4; positivity
  · exact div_nonneg (sub_nonneg.2 (log_le_log hρK (le_max_right _ _))) hlρ.le
  · have hx0 : 0 < x := by linarith
    have h1 : max y (ρ * K) ≤ ρ * x := max_le hy (by nlinarith)
    have h2 := log_le_log (hmax y) h1
    rw [log_mul hρ0.ne' hx0.ne'] at h2
    have h3 : max x (ρ * K) = x := max_eq_left (by nlinarith)
    change 1 + (log (max y (ρ * K)) - log (ρ * K)) / (-log ρ) ≤
      (log (max x (ρ * K)) - log (ρ * K)) / (-log ρ)
    rw [h3, ← sub_nonneg, ← sub_sub, sub_right_comm, ← sub_div, sub_nonneg, le_div_iff₀ hlρ]
    linarith
  · have hn0 : 0 < n := by linarith
    have hK0 : 0 < K := by linarith
    have h1 : max x (ρ * K) ≤ 4 * K * n := max_le hx (by nlinarith)
    have h2 := log_le_log (hmax x) h1
    have h3 : log (4 * K * n) - log (ρ * K) = log (4 / ρ) + log n := by
      rw [← log_div (by positivity) hρK.ne', ← log_mul (by positivity) hn0.ne']
      congr 1; field_simp
    have h5 := log_pos h4
    have h6 := log_nonneg hn
    change (log (max x (ρ * K)) - log (ρ * K)) / (-log ρ) ≤ _
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlρ.le
    nlinarith

end BallTouchingBlowups
