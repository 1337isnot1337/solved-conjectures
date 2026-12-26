import Conjectures.CillerueloQuasiSidon.TransitionTau

/-!
# Decoding the upper part of a pair at a change of stage (README, "Consecutive stages")

At a change of stage, after the common lower positions are removed, the observed integer is
`Q_A(w, x) + r + F^2 Q_B(w', y)` (joins.md), with the old part `Q_A(w, x) = g(w) + c_w + a x`,
the line parameter `r ∈ S` of the new mark in an inserted position (`S = {0}` when `F = 1`) and the
new part `Q_B(w', y) = B_q w' + b y + c'_{w'}`.

* `cross_input_decode`: two old inputs whose observations modulo `Q` agree, and whose numbers
  `τ` are as close as the plane reading of planes.md allows (`plane_boundary_decode`), are the
  same input with the same line parameter. This uses the separation of `τ` given by
  `exists_tau_of_neighbors` and `transition_same_word`.
* `cross_decode`: the full upper part. The new word is read by division by `F^2 B_q`; modulo
  `Q = F^2 b` the observation of the old input remains; `cross_input_decode` gives the old input
  and `r`; then `y` follows.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **The old input from the observation and the plane.** Let the step `a` be invertible modulo
`Q` and separated for `D - D`, `D = S - S`, with `X ≤ A`, `X ≤ Q` and `S ⊆ [0, Q)`. Let `τ` separate
distinct conflicting inputs by `10^{-8} 2^{-min(lev i, lev j)}` (as `exists_tau_of_neighbors`
provides). If two inputs `i, j < n` with line parameters `r, r' ∈ S` have equal observations, and
`|τ i - τ j| ≤ 4 M ρ + δ 2^{-lev i} + δ 2^{-lev j}` (the conclusion of `plane_boundary_decode`)
with `4 M ρ ≤ δ 2^{-W}`, levels below `W` and `δ ≤ 10^{-9}`, then `i = j` and `r = r'`. -/
theorem cross_input_decode (W n Q a A X M : ℕ) (S : Finset ℤ) (g : ℕ → ℤ) (c : ℕ → ℕ)
    (word idx lev : ℕ → ℕ) (τ : ℕ → ℝ) (ρ δ : ℝ)
    (ha : IsUnit (a : ZMod Q)) (hsep : Separated Q a A (diffSet (diffSet S)))
    (hXA : X ≤ A) (hXQ : X ≤ Q) (hS : ∀ r ∈ S, 0 ≤ r ∧ r < Q)
    (hidx : ∀ j < n, idx j < X) (hlevW : ∀ j < n, lev j < W)
    (hτsep : ∀ i < n, ∀ j < n, i ≠ j →
      (∃ r ∈ S, ∃ r' ∈ S, obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (lev i) (lev j) < |τ i - τ j|)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    {i j : ℕ} (hi : i < n) (hj : j < n) {r r' : ℤ} (hr : r ∈ S) (hr' : r' ∈ S)
    (hobs : obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r')
    (hτ : |τ i - τ j| ≤ 4 * M * ρ + δ / 2 ^ lev i + δ / 2 ^ lev j)
    (hdistinct : word i = word j → idx i = idx j → i = j) :
    i = j ∧ r = r' := by
  have hij : i = j := by
    by_contra hne
    have h1 := hτsep i hi j hj hne ⟨r, hr, r', hr', hobs⟩
    set μ := min (lev i) (lev j)
    have hμ : (0 : ℝ) < (1 / 2) ^ μ := by positivity
    have e1 : δ / 2 ^ lev i ≤ δ * (1 / 2) ^ μ := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_left _ _)) hδ0
    have e2 : δ / 2 ^ lev j ≤ δ * (1 / 2) ^ μ := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_right _ _)) hδ0
    have e3 : δ / 2 ^ W ≤ δ * (1 / 2) ^ μ := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have : μ ≤ W := le_of_lt (lt_of_le_of_lt (min_le_left _ _) (hlevW i hi))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) this) hδ0
    have e4 : δ * (1 / 2) ^ μ ≤ 1 / 10 ^ 9 * (1 / 2) ^ μ := mul_le_mul_of_nonneg_right hδ hμ.le
    nlinarith
  subst hij
  refine ⟨rfl, ?_⟩
  unfold obs at hobs
  exact (transition_same_word hsep ha hXA hXQ hS _ (hidx i hi) (hidx i hi) hr hr' hobs).2

/-- **The upper part at a change of stage.** Two configurations
`V = (g(w_i) + c_{w_i} + a x_i) + r + F₂ (B_q w' + b y + c'_{w'})` with equal values, where the
part below `F₂ B_q` is smaller than `F₂ B_q` in both, `Q = F₂ b > 0`, and whose numbers `τ` are as
close as in `cross_input_decode`, have the same old input, line parameter, new word and new
index. -/
theorem cross_decode (W n Q a A X M F₂ Bq b : ℕ) (S : Finset ℤ) (g : ℕ → ℤ) (c c' : ℕ → ℕ)
    (word idx lev : ℕ → ℕ) (τ : ℕ → ℝ) (ρ δ : ℝ) (hQ : Q = F₂ * b) (hQpos : 0 < Q)
    (ha : IsUnit (a : ZMod Q)) (hsep : Separated Q a A (diffSet (diffSet S)))
    (hXA : X ≤ A) (hXQ : X ≤ Q) (hS : ∀ r ∈ S, 0 ≤ r ∧ r < Q)
    (hidx : ∀ j < n, idx j < X) (hlevW : ∀ j < n, lev j < W)
    (hτsep : ∀ i < n, ∀ j < n, i ≠ j →
      (∃ r ∈ S, ∃ r' ∈ S, obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (lev i) (lev j) < |τ i - τ j|)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10 ^ 9) (hρ : 4 * M * ρ ≤ δ / 2 ^ W)
    (hdistinct : ∀ i < n, ∀ j < n, word i = word j → idx i = idx j → i = j)
    {i j : ℕ} (hi : i < n) (hj : j < n) {r r' : ℤ} (hr : r ∈ S) (hr' : r' ∈ S)
    {w₁ w₂ y₁ y₂ : ℕ}
    (hlow₁ : 0 ≤ g (word i) + c (word i) + a * idx i + r + F₂ * (b * y₁ + c' w₁) ∧
      g (word i) + c (word i) + a * idx i + r + F₂ * (b * y₁ + c' w₁) < F₂ * Bq)
    (hlow₂ : 0 ≤ g (word j) + c (word j) + a * idx j + r' + F₂ * (b * y₂ + c' w₂) ∧
      g (word j) + c (word j) + a * idx j + r' + F₂ * (b * y₂ + c' w₂) < F₂ * Bq)
    (hV : g (word i) + c (word i) + a * idx i + r + F₂ * (Bq * w₁ + b * y₁ + c' w₁) =
      g (word j) + c (word j) + a * idx j + r' + F₂ * (Bq * w₂ + b * y₂ + c' w₂))
    (hτ : |τ i - τ j| ≤ 4 * M * ρ + δ / 2 ^ lev i + δ / 2 ^ lev j) :
    i = j ∧ r = r' ∧ w₁ = w₂ ∧ y₁ = y₂ := by
  -- the new word, by division
  have hFB : (0 : ℤ) < F₂ * Bq := lt_of_le_of_lt hlow₁.1 hlow₁.2
  have hw : w₁ = w₂ := by
    set L₁ := g (word i) + c (word i) + a * idx i + r + F₂ * (b * y₁ + c' w₁)
    set L₂ := g (word j) + c (word j) + a * idx j + r' + F₂ * (b * y₂ + c' w₂)
    have e1 : L₁ + (F₂ * Bq : ℤ) * w₁ = L₂ + (F₂ * Bq : ℤ) * w₂ := by
      simp only [L₁, L₂]; linear_combination hV
    have d1 : (L₁ + (F₂ * Bq : ℤ) * w₁) / (F₂ * Bq) = w₁ := by
      rw [Int.add_mul_ediv_left _ _ hFB.ne', Int.ediv_eq_zero_of_lt hlow₁.1 hlow₁.2, zero_add]
    have d2 : (L₂ + (F₂ * Bq : ℤ) * w₂) / (F₂ * Bq) = w₂ := by
      rw [Int.add_mul_ediv_left _ _ hFB.ne', Int.ediv_eq_zero_of_lt hlow₂.1 hlow₂.2, zero_add]
    have : (w₁ : ℤ) = w₂ := by rw [← d1, ← d2, e1]
    exact_mod_cast this
  subst hw
  -- the observation modulo `Q`
  have hobs : obs Q a g c (word i) (idx i) r = obs Q a g c (word j) (idx j) r' := by
    unfold obs
    have hcast := congrArg (fun z : ℤ => (z : ZMod Q)) hV
    have hQz : (F₂ : ZMod Q) * (b : ZMod Q) = 0 := by
      rw [← Nat.cast_mul, ← hQ, ZMod.natCast_self]
    push_cast at hcast ⊢
    linear_combination hcast + ((y₂ : ZMod Q) - y₁) * hQz
  obtain ⟨hij, hrr⟩ := cross_input_decode W n Q a A X M S g c word idx lev τ ρ δ ha hsep hXA hXQ hS
    hidx hlevW hτsep hδ0 hδ hρ hi hj hr hr' hobs hτ (hdistinct i hi j hj)
  subst hij hrr
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hb : (F₂ : ℤ) * b ≠ 0 := by
    have : (0 : ℤ) < F₂ * b := by rw [← Nat.cast_mul, ← hQ]; exact_mod_cast hQpos
    exact this.ne'
  have : (F₂ : ℤ) * b * y₁ = F₂ * b * y₂ := by linear_combination hV
  have := mul_left_cancel₀ hb this
  exact_mod_cast this

end CillerueloQuasiSidon
