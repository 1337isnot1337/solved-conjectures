import Conjectures.ErdosReddyReciprocal.Nodes

/-!
# Scaled power series and the choice of large terms

For `log f(r) ~ τ r ^ ρ` the scaled functions `x ↦ f (scale * x)`, with `τ * scale ^ ρ = n`, have
logarithms `n * x ^ ρ + o(n)`, uniformly on bounded sets. The lemma `exists_large_term` finds a
large term of a nonnegative series in a prescribed window of indices by the exponential Markov
inequality, from the values of the series at `r`, `r * exp v` and `r * exp (-v)`.
-/

namespace ErdosReddyReciprocal

open Real Set Filter
open scoped Topology

/-- The data of a power series with nonnegative coefficients and regular growth on the ray. -/
structure Regular (ρ τ : ℝ) (a : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  order_pos : 0 < ρ
  type_pos : 0 < τ
  zero_pos : 0 < a 0
  nonneg : ∀ k, 0 ≤ a k
  hasSum : ∀ x, HasSum (fun k => a k * x ^ k) (f x)
  growth : Tendsto (fun x => log (f x) / x ^ ρ) atTop (𝓝 τ)

/-- The scaling factor. -/
noncomputable def scale (ρ τ : ℝ) (n : ℕ) : ℝ := (n / τ) ^ ρ⁻¹

lemma eventually_const_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ ε * n := by
  filter_upwards [eventually_ge_atTop ⌈C / ε⌉₊] with n hn
  have := (Nat.le_ceil (C / ε)).trans (Nat.cast_le.2 hn)
  rw [div_le_iff₀ hε] at this; linarith

lemma eventually_log_le {ε : ℝ} (hε : 0 < ε) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, log (M * (n + 1)) ≤ ε * n := by
  filter_upwards [eventually_const_le (half_pos hε) (ε / 2 - log (ε / 2) + log M)] with n hn
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 := log_le_sub_one_of_pos (mul_pos (half_pos hε) h1)
  rw [log_mul (half_pos hε).ne' h1.ne'] at h2
  rw [log_mul hM.ne' h1.ne']
  linarith

section Terms

/-- A nonnegative series has a term in the window `[lo, hi]` which is large, once the exponential
Markov bounds of both tails are at most a quarter of the sum. -/
lemma exists_large_term {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) {r v lo hi A B C : ℝ} (hr : 0 < r)
    (hv : 0 < v) (hA : HasSum (fun k => p k * r ^ k) A) (hA0 : 0 < A)
    (hB : HasSum (fun k => p k * (r * exp v) ^ k) B)
    (hC : HasSum (fun k => p k * (r * exp (-v)) ^ k) C) (hhi : 0 ≤ hi)
    (h1 : B * exp (-(v * hi)) ≤ A / 4) (h2 : C * exp (v * lo) ≤ A / 4) :
    ∃ k : ℕ, lo ≤ k ∧ k ≤ hi ∧ A / (4 * (hi + 1)) ≤ p k * r ^ k := by
  by_contra! hcon
  set M := A / (4 * (hi + 1)) with hM
  have hM0 : 0 < M := by positivity
  let w : ℕ → ℝ := fun k => if k ∈ Finset.range (⌊hi⌋₊ + 1) then M else 0
  have hw : HasSum w (∑ k ∈ Finset.range (⌊hi⌋₊ + 1), w k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by simp only [w]; rw [ite_eq_right hk]
  have hws : ∑ k ∈ Finset.range (⌊hi⌋₊ + 1), w k ≤ A / 4 := by
    rw [Finset.sum_congr rfl fun k hk => show w k = M by simp only [w]; rw [ite_eq_left hk],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : ((⌊hi⌋₊ + 1 : ℕ) : ℝ) ≤ hi + 1 := by push_cast; linarith [Nat.floor_le hhi]
    calc _ ≤ (hi + 1) * M := mul_le_mul_of_nonneg_right h3 hM0.le
      _ = A / 4 := by rw [hM]; field_simp
  have hsum := ((hB.mul_right (exp (-(v * hi)))).add (hC.mul_right (exp (v * lo)))).add hw
  have hle : ∀ k, p k * r ^ k ≤ p k * (r * exp v) ^ k * exp (-(v * hi))
      + p k * (r * exp (-v)) ^ k * exp (v * lo) + w k := by
    intro k
    have h0 : 0 ≤ p k * r ^ k := mul_nonneg (hp k) (pow_nonneg hr.le k)
    have e1 : p k * (r * exp v) ^ k * exp (-(v * hi)) = p k * r ^ k * exp (v * (k - hi)) := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, mul_assoc, ← exp_add, mul_assoc]; ring_nf
    have e2 : p k * (r * exp (-v)) ^ k * exp (v * lo) = p k * r ^ k * exp (v * (lo - k)) := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, mul_assoc, ← exp_add, mul_assoc]; ring_nf
    rw [e1, e2]
    have g1 := mul_nonneg h0 (exp_pos (v * (k - hi))).le
    have g2 := mul_nonneg h0 (exp_pos (v * (lo - k))).le
    have g3 : 0 ≤ w k := by simp only [w]; split_ifs <;> linarith
    rcases le_or_gt lo (k : ℝ) with hlo | hlo
    · rcases le_or_gt (k : ℝ) hi with hk | hk
      · have hk' : k ∈ Finset.range (⌊hi⌋₊ + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hk))
        have : w k = M := by simp only [w]; rw [ite_eq_left hk']
        linarith [hcon k hlo hk]
      · have : 1 ≤ exp (v * (k - hi)) := one_le_exp (mul_nonneg hv.le (by linarith))
        nlinarith
    · have : 1 ≤ exp (v * (lo - k)) := one_le_exp (mul_nonneg hv.le (by linarith))
      nlinarith
  have := hasSum_le hle hA hsum
  linarith

/-- The first-order expansion used for the two Markov bounds. -/
lemma exists_step {g : ℝ → ℝ} {κ : ℝ} (hg : HasDerivAt g κ 0) {ξ v₀ : ℝ} (hξ : 0 < ξ)
    (hv₀ : 0 < v₀) :
    ∃ v, 0 < v ∧ v < v₀ ∧ g v - g 0 ≤ v * (κ + ξ) ∧ g (-v) - g 0 ≤ -v * (κ - ξ) := by
  have h := (hasDerivAt_iff_isLittleO.1 hg).def hξ
  have h' : ∀ᶠ v in 𝓝 (0 : ℝ), ‖g (-v) - g 0 - (-v - 0) • κ‖ ≤ ξ * ‖-v - 0‖ := by
    have : Tendsto (fun v : ℝ => -v) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : ℝ))
    exact this.eventually h
  have h3 := (h.and (h'.and (Iio_mem_nhds hv₀))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨v, ⟨h4, h5, h6⟩, h7⟩ := (h3.and self_mem_nhdsWithin).exists
  have h7' : 0 < v := h7
  simp only [sub_zero, smul_eq_mul, norm_eq_abs, abs_neg, abs_of_pos h7'] at h4 h5
  refine ⟨v, h7, h6, ?_, ?_⟩
  · linarith [(abs_le.1 h4).2]
  · linarith [(abs_le.1 h5).2]

end Terms

namespace Regular

variable {ρ τ : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

lemma zero_le_value (h : Regular ρ τ a f) {x : ℝ} (hx : 0 ≤ x) : a 0 ≤ f x := by
  have := le_hasSum (h.hasSum x) 0 fun k _ => mul_nonneg (h.nonneg k) (pow_nonneg hx k)
  simpa using this

lemma pos (h : Regular ρ τ a f) {x : ℝ} (hx : 0 ≤ x) : 0 < f x :=
  h.zero_pos.trans_le (h.zero_le_value hx)

lemma mono (h : Regular ρ τ a f) {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) : f x ≤ f z :=
  hasSum_le (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxz k) (h.nonneg k))
    (h.hasSum x) (h.hasSum z)

/-- The growth condition with an additive constant, valid on the whole ray. -/
lemma growth_bound (h : Regular ρ τ a f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ r, 0 ≤ r → |log (f r) - τ * r ^ ρ| ≤ δ * r ^ ρ + C := by
  have h1 := (Metric.tendsto_nhds.1 h.growth δ hδ).and (eventually_gt_atTop 0)
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  have hR0 : 0 < R := (hR R le_rfl).2
  refine ⟨|log (a 0)| + |log (f R)| + τ * R ^ ρ, fun r hr => ?_⟩
  have hrρ : 0 ≤ r ^ ρ := rpow_nonneg hr ρ
  have hRρ : 0 ≤ R ^ ρ := rpow_nonneg hR0.le ρ
  have g1 : 0 ≤ |log (a 0)| := abs_nonneg _
  have g2 : 0 ≤ |log (f R)| := abs_nonneg _
  have g3 : 0 ≤ τ * R ^ ρ := mul_nonneg h.type_pos.le hRρ
  rcases le_total R r with h2 | h2
  · have h3 := (hR r h2).1
    have h4 : 0 < r ^ ρ := rpow_pos_of_pos (hR r h2).2 ρ
    rw [dist_eq] at h3
    have h5 : log (f r) - τ * r ^ ρ = (log (f r) / r ^ ρ - τ) * r ^ ρ := by field_simp
    rw [h5, abs_mul, abs_of_pos h4]
    have := mul_le_mul_of_nonneg_right h3.le h4.le
    linarith
  · have h3 := log_le_log h.zero_pos (h.zero_le_value hr)
    have h4 := log_le_log (h.pos hr) (h.mono hr h2)
    have h5 : τ * r ^ ρ ≤ τ * R ^ ρ :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hr h2 h.order_pos.le) h.type_pos.le
    have h6 : 0 ≤ τ * r ^ ρ := mul_nonneg h.type_pos.le hrρ
    have h7 : 0 ≤ δ * r ^ ρ := mul_nonneg hδ.le hrρ
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (log (a 0))]
    · linarith [le_abs_self (log (f R))]

lemma scale_nonneg (h : Regular ρ τ a f) (n : ℕ) : 0 ≤ scale ρ τ n :=
  rpow_nonneg (div_nonneg (Nat.cast_nonneg n) h.type_pos.le) _

lemma scale_pos (h : Regular ρ τ a f) {n : ℕ} (hn : 0 < n) : 0 < scale ρ τ n :=
  rpow_pos_of_pos (div_pos (Nat.cast_pos.2 hn) h.type_pos) _

lemma scale_rpow (h : Regular ρ τ a f) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    τ * (scale ρ τ n * x) ^ ρ = n * x ^ ρ := by
  have h1 : (0 : ℝ) ≤ n / τ := div_nonneg (Nat.cast_nonneg n) h.type_pos.le
  have := h.type_pos.ne'
  rw [mul_rpow (h.scale_nonneg n) hx, scale, rpow_inv_rpow h1 h.order_pos.ne']
  field_simp

/-- Uniform asymptotics of the scaled functions on bounded sets. -/
lemma scaled (h : Regular ρ τ a f) (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc 0 X,
      |log (f (scale ρ τ n * x)) - n * x ^ ρ| ≤ ε * n := by
  have hτ := h.type_pos
  have hXρ : 0 ≤ (max X 0) ^ ρ := rpow_nonneg (le_max_right _ _) ρ
  obtain ⟨C, hC⟩ := h.growth_bound
    (δ := ε / 2 * τ / ((max X 0) ^ ρ + 1)) (by positivity)
  filter_upwards [eventually_const_le (half_pos hε) C] with n hn x hx
  have h1 := hC (scale ρ τ n * x) (mul_nonneg (h.scale_nonneg n) hx.1)
  have h2 := h.scale_rpow n hx.1
  have h3 : (scale ρ τ n * x) ^ ρ = n * x ^ ρ / τ := by rw [← h2]; field_simp
  rw [h2, h3] at h1
  refine h1.trans ?_
  have h4 : x ^ ρ ≤ (max X 0) ^ ρ + 1 :=
    (rpow_le_rpow hx.1 (hx.2.trans (le_max_left _ _)) h.order_pos.le).trans (by linarith)
  have h5 : ε / 2 * τ / ((max X 0) ^ ρ + 1) * (n * x ^ ρ / τ)
      = ε / 2 * n * (x ^ ρ / ((max X 0) ^ ρ + 1)) := by field_simp
  have h6 : x ^ ρ / ((max X 0) ^ ρ + 1) ≤ 1 := (div_le_one (by positivity)).2 h4
  have h7 : 0 ≤ ε / 2 * n := by positivity
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h6 h7]

/-- The power series of the scaled function. -/
lemma hasSum_scaled (h : Regular ρ τ a f) (n : ℕ) (x : ℝ) :
    HasSum (fun k => a k * scale ρ τ n ^ k * x ^ k) (f (scale ρ τ n * x)) := by
  have := h.hasSum (scale ρ τ n * x)
  simp only [mul_pow, ← mul_assoc] at this
  exact this

lemma coeff_nonneg (h : Regular ρ τ a f) (n k : ℕ) : 0 ≤ a k * scale ρ τ n ^ k :=
  mul_nonneg (h.nonneg k) (pow_nonneg (h.scale_nonneg n) k)

end Regular

/-- `E` is a uniform error bound for some reciprocal polynomial of degree at most `n` without zeros
on the closed ray. -/
def IsErrorBound (f : ℝ → ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → P.eval x ≠ 0 ∧
    |1 / f x - 1 / P.eval x| ≤ E

lemma IsErrorBound.comp_mul {f : ℝ → ℝ} {n : ℕ} {E R : ℝ} (hR : 0 ≤ R) (h : IsErrorBound f n E) :
    IsErrorBound (fun x => f (R * x)) n E := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P.comp (Polynomial.C R * Polynomial.X), ?_, fun x hx => ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    calc _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      _ ≤ n := by omega
  · simpa using h (R * x) (mul_nonneg hR hx)

lemma isErrorBound_scale {f : ℝ → ℝ} {n : ℕ} {E R : ℝ} (hR : 0 < R) :
    IsErrorBound (fun x => f (R * x)) n E ↔ IsErrorBound f n E := by
  refine ⟨fun h => ?_, IsErrorBound.comp_mul hR.le⟩
  have := h.comp_mul (inv_nonneg.2 hR.le)
  simpa [mul_inv_cancel_left₀ hR.ne'] using this

/-- Eventual form of the upper bound for the node products. -/
lemma node_le_eventually {ρ : ℝ} (hρ : 0 < ρ) (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ y, IsNodes ρ d y → ∀ x ∈ Icc 0 X,
      |node y (d + 1) x| ≤ exp (d * (pot ρ x + ε)) := by
  obtain ⟨C, hC⟩ := node_le hρ X (half_pos hε)
  filter_upwards [eventually_const_le (half_pos hε) C] with d hd y hy x hx
  refine (hC d y hy x hx).trans (exp_le_exp.2 ?_)
  linarith

end ErdosReddyReciprocal
