import Conjectures.ErdosReddyReciprocal.Growth

/-!
# One denominator on the whole ray

Interpolation at `n + 1` quantiles gives a polynomial of degree at most `n` which is positive on
`[0, ∞)` and whose reciprocal error is at most `exp (n * (-A + 2 * ε))` for large `n`, where
`A = ell u`.
-/

namespace ErdosReddyReciprocal

open Real Set Filter
open scoped Topology

lemma recip_sub_le {F P : ℝ} (hF : 0 < F) (h : |F - P| ≤ F / 2) :
    F / 2 ≤ P ∧ |1 / F - 1 / P| ≤ 2 * |F - P| / F ^ 2 := by
  have h1 : F / 2 ≤ P := by linarith [(abs_le.1 h).2]
  have hP : 0 < P := by linarith
  refine ⟨h1, ?_⟩
  have e : 1 / F - 1 / P = -(F - P) / (F * P) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (mul_pos hF hP), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h2 : F ^ 2 ≤ 2 * (F * P) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (F - P))]

lemma recip_sub_le_of_ge {F P M : ℝ} (hM : 0 < M) (hF : M ≤ F) (hP : M ≤ P) :
    |1 / F - 1 / P| ≤ 1 / M := by
  have h1 := one_div_le_one_div_of_le hM hF
  have h2 := one_div_le_one_div_of_le hM hP
  have h3 : 0 < 1 / F := one_div_pos.2 (hM.trans_le hF)
  have h4 : 0 < 1 / P := one_div_pos.2 (hM.trans_le hP)
  rw [abs_le]; constructor <;> linarith

variable {ρ τ u : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

theorem upper (h : Regular ρ τ a f) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < ell u - edge ρ ^ ρ) :
    ∀ᶠ n : ℕ in atTop, IsErrorBound f n (exp (n * (-ell u + 2 * ε))) := by
  have hρ := h.order_pos
  have hb := edge_pos hρ
  have hbs := edge_lt_crit hρ hu
  have hs := hb.trans hbs
  set s := crit ρ u with hsdef
  have hAs : ell u ≤ s ^ ρ := ell_le_crit hρ hu hm
  have hUs : pot ρ s = level ρ + s ^ ρ + ell u := pot_crit hρ hu hm
  have hbρ := rpow_pos_of_pos hb ρ
  set X := (ell u - ε) ^ ρ⁻¹ with hX
  have hXρ : X ^ ρ = ell u - ε := rpow_inv_rpow (by linarith) hρ.ne'
  have hX0 : 0 ≤ X := rpow_nonneg (by linarith) _
  have hbX : edge ρ < X := (rpow_lt_rpow_iff hb.le hX0 hρ).1 (by rw [hXρ]; linarith)
  have hXs : X < s := (rpow_lt_rpow_iff hX0 hs.le hρ).1 (by rw [hXρ]; linarith)
  have hδ : 0 < ε / 8 := by positivity
  have hsX : 0 < s - X := by linarith
  have hsb : 0 < s - edge ρ := by linarith
  have hK : 0 < s / (s - X) / (s - edge ρ) := by positivity
  filter_upwards [h.scaled s hδ, node_le_eventually hρ s hδ,
    eventually_const_le hδ (log (s / (s - X) / (s - edge ρ))), eventually_const_le hδ (log 2),
    eventually_gt_atTop 0] with n hG hN hK1 hK2 hn
  refine (isErrorBound_scale (h.scale_pos hn)).1 ?_
  obtain ⟨y, hy⟩ := exists_nodes hρ hn
  set F : ℝ → ℝ := fun x => f (scale ρ τ n * x) with hFdef
  set c : ℕ → ℝ := fun k => a k * scale ρ τ n ^ k with hcdef
  have hc : ∀ k, 0 ≤ c k := h.coeff_nonneg n
  have hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x) := h.hasSum_scaled n
  have hFpos : ∀ x, 0 ≤ x → 0 < F x := fun x hx => h.pos (mul_nonneg (h.scale_nonneg n) hx)
  have hys : ∀ i, y i < s := fun i => (hy.le i).trans_lt hbs
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hFlow : ∀ x ∈ Icc 0 s, exp (n * x ^ ρ - ε / 8 * n) ≤ F x := fun x hx => by
    rw [← le_log_iff_exp_le (hFpos x hx.1)]; linarith [(abs_le.1 (hG x hx)).1]
  have hFs : F s ≤ exp (n * s ^ ρ + ε / 8 * n) := by
    rw [← log_le_iff_le_exp (hFpos s hs.le)]; linarith [(abs_le.1 (hG s ⟨hs.le, le_rfl⟩)).2]
  have hK1' : s / (s - X) / (s - edge ρ) ≤ exp (ε / 8 * n) := (log_le_iff_le_exp hK).1 hK1
  have hK2' : (2 : ℝ) ≤ exp (ε / 8 * n) := (log_le_iff_le_exp two_pos).1 hK2
  have hWs := hy.le_node hρ hbs
  have hWpos : 0 < node y (n + 1) s := (mul_pos hsb (exp_pos _)).trans_le hWs
  -- the interpolation error on `[0, X]`
  have herr : ∀ x ∈ Icc 0 X, |F x - (newton c y (n + 1)).eval x|
      ≤ exp (n * (2 * x ^ ρ - ell u) + 3 * (ε / 8 * n)) := by
    intro x hx
    have hxs : x < s := hx.2.trans_lt hXs
    refine (abs_sub_newton_le hc hF hy.nonneg hs hys (n + 1) hx.1 hxs).trans ?_
    have e1 : s / (s - x) ≤ s / (s - X) :=
      div_le_div_of_nonneg_left hs.le hsX (by linarith [hx.2])
    have e2 : F s / node y (n + 1) s
        ≤ exp (n * s ^ ρ + ε / 8 * n) / ((s - edge ρ) * exp (n * pot ρ s)) :=
      div_le_div₀ (exp_pos _).le hFs (mul_pos hsb (exp_pos _)) hWs
    have e3 : s / (s - x) * (F s / node y (n + 1) s)
        ≤ s / (s - X) * (exp (n * s ^ ρ + ε / 8 * n) / ((s - edge ρ) * exp (n * pot ρ s))) :=
      mul_le_mul e1 e2 (div_pos (hFpos s hs.le) hWpos).le (by positivity)
    have e4 : s / (s - X) * (exp (n * s ^ ρ + ε / 8 * n) / ((s - edge ρ) * exp (n * pot ρ s)))
        = s / (s - X) / (s - edge ρ) * exp (n * s ^ ρ + ε / 8 * n - n * pot ρ s) := by
      rw [exp_sub]; field_simp
    rw [e4] at e3
    have e5 := e3.trans (mul_le_mul_of_nonneg_right hK1' (exp_pos _).le)
    rw [← exp_add] at e5
    have e6 := mul_le_mul (hN y hy x ⟨hx.1, hxs.le⟩) e5
      (mul_nonneg (div_nonneg hs.le (by linarith)) (div_pos (hFpos s hs.le) hWpos).le)
      (exp_pos _).le
    rw [← exp_add] at e6
    refine e6.trans (exp_le_exp.2 ?_)
    have e7 := mul_le_mul_of_nonneg_left (pot_le hρ hx.1) hn'.le
    rw [hUs]
    linarith
  have hgood : ∀ x ∈ Icc 0 X, |F x - (newton c y (n + 1)).eval x| ≤ F x / 2 := by
    intro x hx
    have h1 := hFlow x ⟨hx.1, hx.2.trans hXs.le⟩
    have h2 : 2 * exp (n * (2 * x ^ ρ - ell u) + 3 * (ε / 8 * n)) ≤ F x := by
      refine le_trans ?_ h1
      refine (mul_le_mul_of_nonneg_right hK2' (exp_pos _).le).trans ?_
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h3 : x ^ ρ ≤ ell u - ε := by rw [← hXρ]; exact rpow_le_rpow hx.1 hx.2 hρ.le
      nlinarith [mul_le_mul_of_nonneg_left h3 hn'.le]
    linarith [herr x hx]
  refine ⟨newton c y (n + 1), ?_, fun x hx => ?_⟩
  · by_cases h0 : newton c y (n + 1) = 0
    · rw [h0]; simp
    · exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt h0).2 (degree_newton _))
  rcases le_or_gt x X with hxX | hxX
  · have hFx := hFpos x hx
    obtain ⟨h1, h2⟩ := recip_sub_le hFx (hgood x ⟨hx, hxX⟩)
    refine ⟨by linarith, h2.trans ?_⟩
    have h3 := hFlow x ⟨hx, hxX.trans hXs.le⟩
    rw [div_le_iff₀ (by positivity)]
    have h4 : exp (n * x ^ ρ - ε / 8 * n) ^ 2 ≤ F x ^ 2 := pow_le_pow_left₀ (exp_pos _).le h3 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (exp_pos _).le)
    refine (mul_le_mul hK2' (herr x ⟨hx, hxX⟩) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    nlinarith
  · obtain ⟨h1, -⟩ := recip_sub_le (hFpos X hX0) (hgood X ⟨hX0, le_rfl⟩)
    have h2 := h1.trans (newton_mono hc hy.nonneg (n + 1) (fun i => (hy.le i).trans hbX.le) hxX.le)
    have h3 : F X ≤ F x := h.mono (mul_nonneg (h.scale_nonneg n) hX0)
      (mul_le_mul_of_nonneg_left hxX.le (h.scale_nonneg n))
    have hFX := hFpos X hX0
    refine ⟨by linarith, (recip_sub_le_of_ge (half_pos hFX) (by linarith) h2).trans ?_⟩
    have h4 := hFlow X ⟨hX0, hXs.le⟩
    rw [one_div_div, div_le_iff₀ hFX]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (exp_pos _).le)
    rw [← exp_add]
    refine hK2'.trans (exp_le_exp.2 ?_)
    rw [hXρ]
    nlinarith

end ErdosReddyReciprocal
