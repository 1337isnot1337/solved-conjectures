import Conjectures.ErdosReddyReciprocal.Growth

/-!
# The divided difference and the lower bound for every denominator

The divided difference of the scaled function at `n + 2` quantiles has a term of size
at least `exp (n * (s ^ ρ - pot ρ s) - o(n))`, where `s = crit ρ u`. It annihilates every polynomial
of degree at most `n`, so it is bounded by the reciprocal error times `exp (-n * level ρ + o(n))`,
unless that error already exceeds `1 / (2 * F (edge ρ))` for the scaled function `F`.
-/

namespace ErdosReddyReciprocal

open Real Set Filter
open scoped Topology

variable {ρ τ u : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ}

/-- A large Taylor coefficient of the scaled function near a given index. -/
lemma exists_large_coeff (h : Regular ρ τ a f) {r : ℝ} (hr : 0 < r) {ξ δ : ℝ} (hξ : 0 < ξ)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (ρ * r ^ ρ - ξ) * n ≤ k ∧
      (k : ℝ) ≤ (ρ * r ^ ρ + ξ) * n ∧
      exp (n * r ^ ρ - δ * n) ≤ a k * scale ρ τ n ^ k * r ^ k := by
  have hρ := h.order_pos
  have hrρ := rpow_pos_of_pos hr ρ
  have hκ : 0 < ρ * r ^ ρ := mul_pos hρ hrρ
  have hg : HasDerivAt (fun v => (r * exp v) ^ ρ) (ρ * r ^ ρ) 0 := by
    have h1 : HasDerivAt (fun v => r ^ ρ * exp (v * ρ)) (r ^ ρ * (exp (0 * ρ) * (1 * ρ))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const ρ).exp).const_mul _
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp only; rw [mul_rpow hr.le (exp_pos v).le, ← exp_mul]
    · simp; ring
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_step hg (half_pos hξ) one_pos
  simp only [exp_zero, mul_one] at hv2 hv3
  have hη : 0 < v * ξ / 8 := by positivity
  have hr1 : r ≤ r * exp 1 := le_mul_of_one_le_right hr.le (one_le_exp zero_le_one)
  have hr2 : r * exp v ≤ r * exp 1 :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 hv1.le) hr.le
  have hr3 : r * exp (-v) ≤ r * exp 1 :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hr.le
  have hM : 0 < 4 * (ρ * r ^ ρ + ξ + 1) := by positivity
  filter_upwards [h.scaled (r * exp 1) hη, h.scaled (r * exp 1) (half_pos hδ),
    eventually_const_le hη (log 4), eventually_log_le (half_pos hδ) hM] with n hG hG' h4 hlog
  have hpos : ∀ x, 0 ≤ x → 0 < f (scale ρ τ n * x) :=
    fun x hx => h.pos (mul_nonneg (h.scale_nonneg n) hx)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4' : exp (-(v * ξ / 8 * n)) ≤ 1 / 4 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).1 h4)
  have hA := (abs_le.1 (hG r ⟨hr.le, hr1⟩)).1
  have tail : ∀ x w, x ∈ Icc 0 (r * exp 1) → n * (x ^ ρ - r ^ ρ) + w ≤ -(3 * (v * ξ / 8 * n)) →
      f (scale ρ τ n * x) * exp w ≤ f (scale ρ τ n * r) / 4 := by
    intro x w hx hw
    have h1 : f (scale ρ τ n * x) ≤ exp (n * x ^ ρ + v * ξ / 8 * n) := by
      rw [← log_le_iff_le_exp (hpos x hx.1)]; linarith [(abs_le.1 (hG x hx)).2]
    have h2 : exp (n * r ^ ρ - v * ξ / 8 * n) ≤ f (scale ρ τ n * r) := by
      rw [← le_log_iff_exp_le (hpos r hr.le)]; linarith
    calc _ ≤ exp (n * x ^ ρ + v * ξ / 8 * n) * exp w :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ exp (n * r ^ ρ - v * ξ / 8 * n) * exp (-(v * ξ / 8 * n)) := by
          rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by linarith)
      _ ≤ f (scale ρ τ n * r) * (1 / 4) := mul_le_mul h2 h4' (exp_pos _).le (hpos r hr.le).le
      _ = _ := by ring
  have hvn : 0 ≤ v * ξ * n := by positivity
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_large_term (h.coeff_nonneg n) hr hv
    (h.hasSum_scaled n r) (hpos r hr.le) (h.hasSum_scaled n _) (h.hasSum_scaled n _)
    (lo := (ρ * r ^ ρ - ξ) * n) (hi := (ρ * r ^ ρ + ξ) * n) (by positivity)
    (tail _ _ ⟨by positivity, hr2⟩ (by linarith [mul_le_mul_of_nonneg_left hv2 hn, hvn]))
    (tail _ _ ⟨by positivity, hr3⟩ (by linarith [mul_le_mul_of_nonneg_left hv3 hn, hvn]))
  refine ⟨k, hk1, hk2, le_trans ?_ hk3⟩
  have hden : 4 * ((ρ * r ^ ρ + ξ) * n + 1) ≤ exp (δ / 2 * n) := by
    refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).1 hlog)
    linarith
  have hFr : exp (n * r ^ ρ - δ / 2 * n) ≤ f (scale ρ τ n * r) := by
    rw [← le_log_iff_exp_le (hpos r hr.le)]
    linarith [(abs_le.1 (hG' r ⟨hr.le, hr1⟩)).1]
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ exp (n * r ^ ρ - δ * n) * exp (δ / 2 * n) :=
        mul_le_mul_of_nonneg_left hden (exp_pos _).le
    _ = exp (n * r ^ ρ - δ / 2 * n) := by rw [← exp_add]; ring_nf
    _ ≤ _ := hFr

/-- The index `ρ * s ^ ρ` of the matching Taylor coefficient is at least one. -/
lemma one_le_index (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    1 ≤ ρ * crit ρ u ^ ρ := by
  have h1 : ∫ t in (0 : ℝ)..u, t ^ (ρ - 1) = u ^ ρ / ρ := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hρ.ne', sub_zero]
  have h2 : u ^ ρ / ρ ≤ beta ρ u := by
    rw [← h1]
    refine intervalIntegral.integral_mono_on hu.1.le
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      ((intervalIntegrable_betaWeight hρ).mono_set ?_) fun t ht => ?_
    · rw [uIcc_of_le hu.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hu.2.le
    · have h3 : 0 < √(1 - t) := sqrt_pos.2 (by linarith [ht.2, hu.2])
      have h4 : √(1 - t) ≤ 1 := by
        exact sqrt_le_iff.2 ⟨zero_le_one, by linarith [ht.1]⟩
      exact le_div_self (rpow_nonneg ht.1 _) h3 h4
  have h5 := rpow_pos_of_pos hu.1 ρ
  rw [crit_rpow hρ hu hm, inv_mul_eq_div, mul_div_assoc', le_div_iff₀ h5, one_mul]
  rwa [div_le_iff₀ hρ, mul_comm] at h2

/-- A large homogeneous sum of the nodes near the matching index. -/
lemma exists_large_hom (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1)
    {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) : ∀ᶠ d : ℕ in atTop, ∀ y, IsNodes ρ d y → ∃ m : ℕ,
      (ρ * crit ρ u ^ ρ - 1 - ξ) * d ≤ m ∧ (m : ℝ) ≤ (ρ * crit ρ u ^ ρ - 1 + ξ) * d ∧
      exp (d * (log (crit ρ u) - pot ρ (crit ρ u)) - δ * d)
        ≤ hom y (d + 1) m * (crit ρ u)⁻¹ ^ m := by
  have hb := edge_pos hρ
  have hbs := edge_lt_crit hρ hu
  have hder := hasDerivAt_pot hρ hu hm
  set s := crit ρ u with hsdef
  have hs : 0 < s := hb.trans hbs
  have hsρ := rpow_pos_of_pos hs ρ
  have hκ : 1 ≤ ρ * s ^ ρ := one_le_index hρ hu hm
  have hg : HasDerivAt (fun v => log s - v - pot ρ (s * exp (-v))) (ρ * s ^ ρ - 1) 0 := by
    have h1 : HasDerivAt (fun v : ℝ => s * exp (-v)) (s * (exp (-0) * -1)) 0 :=
      ((hasDerivAt_neg (0 : ℝ)).exp).const_mul s
    have h2 : HasDerivAt (fun v : ℝ => pot ρ (s * exp (-v)))
        (ρ * s ^ (ρ - 1) * (s * (exp (-0) * -1))) 0 :=
      HasDerivAt.comp (h₂ := pot ρ) 0 (by simpa using hder) h1
    refine (((hasDerivAt_id (0 : ℝ)).const_sub (log s)).sub h2).congr_deriv ?_
    rw [rpow_sub_one hs.ne']; simp; field_simp; ring
  have hlogs : 0 < log (s / edge ρ) := log_pos ((one_lt_div hb).2 hbs)
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_step hg (half_pos hξ) hlogs
  simp only [neg_zero, exp_zero, mul_one, sub_zero, neg_neg, sub_neg_eq_add] at hv2 hv3
  have hbv : edge ρ < s * exp (-v) := by
    have : exp v < s / edge ρ := by
      rw [← exp_log (div_pos hs hb)]; exact exp_lt_exp.2 hv1
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos v)]
    rw [lt_div_iff₀ hb] at this; linarith
  have hsv : s ≤ s * exp v := le_mul_of_one_le_right hs.le (one_le_exp hv.le)
  have hη : 0 < v * ξ / 8 := by positivity
  have hM : 0 < 4 * (ρ * s ^ ρ + ξ + 1) := by linarith
  have hs1 : 0 < s * exp (-v) := by positivity
  filter_upwards [node_le_eventually hρ s hη, node_le_eventually hρ s (half_pos (half_pos hδ)),
    eventually_const_le hη (log 4), eventually_log_le (half_pos hδ) hM,
    eventually_const_le hη (log (s * exp (-v)) - log (s * exp (-v) - edge ρ) - log s),
    eventually_const_le hη (log (s * exp v) - log (s * exp v - edge ρ) - log s),
    eventually_const_le (half_pos (half_pos hδ)) (-log s)] with d hN hN' h4 hlog hc1 hc2 hc3 y hy
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hys : ∀ x, edge ρ < x → ∀ i < d + 1, y i < x := fun x hx i _ => (hy.le i).trans_lt hx
  have hnode : ∀ x, edge ρ < x → 0 < node y (d + 1) x := fun x hx =>
    (mul_pos (by linarith) (exp_pos _)).trans_le (hy.le_node hρ hx)
  -- the two sides of the generating function
  have hup : ∀ x, edge ρ < x → x ^ (d + 1) / node y (d + 1) x
      ≤ exp (d * (log x - pot ρ x) + (log x - log (x - edge ρ))) := fun x hx => by
    have hx0 : 0 < x := hb.trans hx
    rw [← log_le_iff_le_exp (div_pos (pow_pos hx0 _) (hnode x hx)),
      log_div (pow_pos hx0 _).ne' (hnode x hx).ne', log_pow]
    have h1 := log_le_log (mul_pos (by linarith) (exp_pos _)) (hy.le_node hρ hx)
    rw [log_mul (by linarith) (exp_pos _).ne', log_exp] at h1
    push_cast; linarith
  have hlow : ∀ e, node y (d + 1) s ≤ exp (d * (pot ρ s + e)) →
      exp (d * (log s - pot ρ s) + log s - d * e) ≤ s ^ (d + 1) / node y (d + 1) s := by
    intro e he
    rw [← le_log_iff_exp_le (div_pos (pow_pos hs _) (hnode s hbs)),
      log_div (pow_pos hs _).ne' (hnode s hbs).ne', log_pow]
    have h1 := (log_le_iff_le_exp (hnode s hbs)).2 he
    push_cast; linarith
  have hl1 := hlow _ ((le_abs_self _).trans (hN y hy s ⟨hs.le, le_rfl⟩))
  have hl2 := hlow _ ((le_abs_self _).trans (hN' y hy s ⟨hs.le, le_rfl⟩))
  set H := s ^ (d + 1) / node y (d + 1) s with hH
  have hH0 : 0 < H := div_pos (pow_pos hs _) (hnode s hbs)
  have h4' : exp (-(v * ξ / 8 * d)) ≤ 1 / 4 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).1 h4)
  have tail : ∀ x w, edge ρ < x → log x - log (x - edge ρ) - log s ≤ v * ξ / 8 * d →
      d * ((log x - pot ρ x) - (log s - pot ρ s)) + w ≤ -(3 * (v * ξ / 8 * d)) →
      x ^ (d + 1) / node y (d + 1) x * exp w ≤ H / 4 := by
    intro x w hx hx' hw
    calc _ ≤ exp (d * (log x - pot ρ x) + (log x - log (x - edge ρ))) * exp w :=
          mul_le_mul_of_nonneg_right (hup x hx) (exp_pos _).le
      _ ≤ exp (d * (log s - pot ρ s) + log s - d * (v * ξ / 8)) * exp (-(v * ξ / 8 * d)) := by
          rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by linarith)
      _ ≤ H * (1 / 4) := mul_le_mul hl1 h4' (exp_pos _).le hH0.le
      _ = _ := by ring
  have i1 : s⁻¹ * exp v = (s * exp (-v))⁻¹ := by rw [mul_inv, exp_neg, inv_inv]
  have i2 : s⁻¹ * exp (-v) = (s * exp v)⁻¹ := by rw [mul_inv, exp_neg]
  have s1 : log (s * exp (-v)) = log s - v := by
    rw [log_mul hs.ne' (exp_pos _).ne', log_exp]; ring
  have s2 : log (s * exp v) = log s + v := by rw [log_mul hs.ne' (exp_pos _).ne', log_exp]
  have hbv' := hbs.trans_le hsv
  have hvd : 0 ≤ v * ξ * d := by positivity
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_large_term (hom_nonneg hy.nonneg (d + 1)) (inv_pos.2 hs) hv
    (hasSum_hom_inv hy.nonneg hs (d + 1) (hys s hbs)) hH0
    (by rw [i1]; exact hasSum_hom_inv hy.nonneg hs1 (d + 1) (hys _ hbv))
    (by rw [i2]; exact hasSum_hom_inv hy.nonneg (hs.trans_le hsv) (d + 1) (hys _ hbv'))
    (lo := (ρ * s ^ ρ - 1 - ξ) * d) (hi := (ρ * s ^ ρ - 1 + ξ) * d)
    (mul_nonneg (by linarith) hd)
    (tail _ _ hbv hc1 (by
      rw [s1]
      linarith [mul_le_mul_of_nonneg_left hv2 hd, hvd]))
    (tail _ _ hbv' hc2 (by
      rw [s2]
      linarith [mul_le_mul_of_nonneg_left hv3 hd, hvd]))
  refine ⟨m, hm1, hm2, le_trans ?_ hm3⟩
  have hden : 4 * ((ρ * s ^ ρ - 1 + ξ) * d + 1) ≤ exp (δ / 2 * d) := by
    refine le_trans ?_ ((log_le_iff_le_exp (mul_pos hM (by positivity))).1 hlog)
    linarith
  rw [le_div_iff₀ (by linarith [mul_nonneg (by linarith : 0 ≤ ρ * s ^ ρ - 1 + ξ) hd])]
  calc _ ≤ exp (d * (log s - pot ρ s) - δ * d) * exp (δ / 2 * d) :=
        mul_le_mul_of_nonneg_left hden (exp_pos _).le
    _ ≤ exp (d * (log s - pot ρ s) + log s - d * (δ / 2 / 2)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    _ ≤ H := hl2

/-- The size of the divided difference at `n + 2` nodes. -/
lemma le_dd_nodes (h : Regular ρ τ a f) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ y, IsNodes ρ (n + 1) y →
      exp (n * (crit ρ u ^ ρ - pot ρ (crit ρ u)) - ε * n)
        ≤ dd (fun k => a k * scale ρ τ n ^ k) y (n + 1) := by
  have hρ := h.order_pos
  have hb := edge_pos hρ
  have hbs := edge_lt_crit hρ hu
  have hκ := one_le_index hρ hu hm
  have hhom := fun ξ δ hξ hδ => exists_large_hom (ξ := ξ) (δ := δ) hρ hu hm hξ hδ
  set s := crit ρ u with hsdef
  have hs : 0 < s := hb.trans hbs
  have hsρ := rpow_pos_of_pos hs ρ
  set κ := ρ * s ^ ρ with hκdef
  have hκ0 : 0 < κ := by linarith
  obtain ⟨c₀, hc₀, hlast⟩ := exists_last_lower hρ
  set G := |log c₀ - log s| with hG
  set K := 6 * G + 3 * (κ + 4) / (κ * ρ) + 1 with hK
  have hG0 : 0 ≤ G := abs_nonneg _
  have hK0 : 0 < K := by positivity
  set ξ := min 1 (ε / 8 / K) with hξdef
  have hξ : 0 < ξ := lt_min one_pos (by positivity)
  have hξ1 : ξ ≤ 1 := min_le_left _ _
  have hξK : ξ * K ≤ ε / 8 := by
    rw [← le_div_iff₀ hK0]; exact min_le_right _ _
  have hδ : 0 < ε / 8 := by positivity
  -- the larger point at which the Taylor coefficient is chosen
  set r := (s ^ ρ + 3 * ξ / ρ) ^ ρ⁻¹ with hrdef
  have hrρ : r ^ ρ = s ^ ρ + 3 * ξ / ρ := rpow_inv_rpow (by positivity) hρ.ne'
  have hr : 0 < r := rpow_pos_of_pos (by positivity) _
  have hrκ : ρ * r ^ ρ = κ + 3 * ξ := by rw [hrρ, hκdef]; field_simp
  have hsr : s ≤ r := by
    refine (rpow_le_rpow_iff hs.le hr.le hρ).1 ?_
    have : 0 ≤ 3 * ξ / ρ := by positivity
    linarith
  have hθ0 : 0 ≤ log r - log s := sub_nonneg.2 (log_le_log hs hsr)
  have hθ : log r - log s ≤ 3 * ξ / (κ * ρ) := by
    have h1 := log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos hr ρ) hsρ)
    rw [log_div (rpow_pos_of_pos hr ρ).ne' hsρ.ne', log_rpow hr, log_rpow hs, hrρ] at h1
    have e : (s ^ ρ + 3 * ξ / ρ) / s ^ ρ - 1 = 3 * ξ / κ := by rw [hκdef]; field_simp; ring
    rw [e] at h1
    rw [← div_div, le_div_iff₀ hρ]; linarith
  filter_upwards [exists_large_coeff h hr hξ hδ,
    (tendsto_add_atTop_nat 1).eventually (hhom ξ (ε / 8) hξ hδ),
    eventually_const_le hξ (κ + ξ), eventually_const_le hδ (pot ρ s),
    eventually_ge_atTop 1] with n hcoef hhomn hgap hpotn hn1 y hy
  obtain ⟨k, hk1, hk2, hk3⟩ := hcoef
  obtain ⟨m, hm1, hm2, hm3⟩ := hhomn y hy
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [hrκ] at hk1 hk2
  push_cast at hm1 hm2 hm3
  have hkm : n + 1 + m ≤ k := by
    have : ((n + 1 + m : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkm
  have hjR : (k : ℝ) = n + 1 + m + j := by rw [hj]; push_cast; ring
  have hjle : (j : ℝ) ≤ 6 * ξ * n := by
    have : ξ * 1 ≤ ξ * n := mul_le_mul_of_nonneg_left hn1' hξ.le
    linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc : ∀ k, 0 ≤ a k * scale ρ τ n ^ k := h.coeff_nonneg n
  have hys : ∀ i, y i < s := fun i => (hy.le i).trans_lt hbs
  have hterm := le_dd (F := fun x => f (scale ρ τ n * x)) hc (h.hasSum_scaled n) hy.nonneg hs hys
    (n + 1) (m + j)
  rw [← add_assoc, ← hj] at hterm
  refine le_trans ?_ hterm
  have hhomj : exp (j * log c₀) * hom y (n + 1 + 1) m ≤ hom y (n + 1 + 1) (m + j) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hom_nonneg hy.nonneg _ _))
      (mul_hom_le hy.nonneg (n + 1) m j)
    rw [exp_nat_mul, exp_log hc₀]
    exact pow_le_pow_left₀ hc₀.le (hlast _ y hy) j
  have e1 : a k * scale ρ τ n ^ k = a k * scale ρ τ n ^ k * r ^ k * exp (-(k * log r)) := by
    rw [exp_neg, exp_nat_mul, exp_log hr]; field_simp
  have e2 : hom y (n + 1 + 1) m = hom y (n + 1 + 1) m * s⁻¹ ^ m * exp (m * log s) := by
    rw [exp_nat_mul, exp_log hs, inv_pow]; field_simp
  have g1 : exp (n * r ^ ρ - ε / 8 * n) * exp (-(k * log r)) ≤ a k * scale ρ τ n ^ k := by
    rw [e1]; exact mul_le_mul_of_nonneg_right hk3 (exp_pos _).le
  have g2 : exp ((n + 1) * (log s - pot ρ s) - ε / 8 * (n + 1)) * exp (m * log s)
      ≤ hom y (n + 1 + 1) m := by
    rw [e2]; exact mul_le_mul_of_nonneg_right hm3 (exp_pos _).le
  have g3 := (mul_le_mul_of_nonneg_left g2 (exp_pos (j * log c₀)).le).trans hhomj
  refine le_trans ?_ (mul_le_mul g1 g3 (by positivity) (hc k))
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  -- the remaining inequality between exponents
  have q1 : (n : ℝ) * s ^ ρ ≤ n * r ^ ρ :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le hsr hρ.le) (by linarith)
  have q2 : (k : ℝ) * (log r - log s) ≤ ξ * (3 * (κ + 4) / (κ * ρ)) * n := by
    have h1 : (k : ℝ) ≤ (κ + 4) * n := hk2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    calc _ ≤ (κ + 4) * n * (3 * ξ / (κ * ρ)) := mul_le_mul h1 hθ hθ0 (by positivity)
      _ = _ := by ring
  have q3 : -(ξ * (6 * G) * n) ≤ j * (log c₀ - log s) := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (log c₀ - log s)) hj0
    have h2 := mul_le_mul_of_nonneg_right hjle hG0
    linarith
  have q4 : ξ * K * n ≤ ε / 8 * n := mul_le_mul_of_nonneg_right hξK (by linarith)
  have q5 : ξ * K * n = ξ * (6 * G) * n + ξ * (3 * (κ + 4) / (κ * ρ)) * n + ξ * n := by
    rw [hK]; ring
  have q6 : 0 ≤ ξ * n := by positivity
  have q7 : ε / 8 * 1 ≤ ε / 8 * n := mul_le_mul_of_nonneg_left hn1' hδ.le
  have q8 : (k : ℝ) * (log r - log s) = k * log r - (n + 1 + m + j) * log s := by
    rw [← hjR]; ring
  rw [q8] at q2
  linarith

lemma sub_le_of_recip {F P E : ℝ} (hF : 0 < F) (hP : P ≠ 0) (h : |1 / F - 1 / P| ≤ E)
    (hE : E ≤ 1 / (2 * F)) : |F - P| ≤ 2 * E * F ^ 2 := by
  have hP' := abs_pos.2 hP
  have e : 1 / F - 1 / P = -(F - P) / (F * P) := by field_simp; ring
  have h1 : 1 / F - 1 / |P| ≤ E := by
    have := abs_sub_abs_le_abs_sub (1 / F) (1 / P)
    rw [abs_div 1 P, abs_one, abs_of_pos (one_div_pos.2 hF)] at this
    exact this.trans h
  have h2 : |P| ≤ 2 * F := by
    have e2 : 1 / F = 1 / (2 * F) + 1 / (2 * F) := by field_simp; norm_num
    exact (one_div_le_one_div (by positivity) hP').1 (by linarith)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h
  rw [e, abs_div, abs_neg, abs_mul, abs_of_pos hF, div_le_iff₀ (by positivity)] at h
  calc _ ≤ E * (F * |P|) := h
    _ ≤ E * (F * (2 * F)) := by gcongr
    _ = _ := by ring

/-- The consequence of a small reciprocal error used in the lower bound. It holds for the real part
of a complex denominator as well. -/
def IsClose (f : ℝ → ℝ) (n : ℕ) (E : ℝ) : Prop :=
  0 ≤ E ∧ ∃ Q : Polynomial ℝ, Q.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → E ≤ 1 / (2 * f x) →
    |f x - Q.eval x| ≤ 2 * E * f x ^ 2

lemma IsErrorBound.isClose {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → 0 < f x) {n : ℕ} {E : ℝ}
    (h : IsErrorBound f n E) : IsClose f n E := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨(abs_nonneg _).trans (h 0 le_rfl).2, P, hP, fun x hx =>
    sub_le_of_recip (hf x hx) (h x hx).1 (h x hx).2⟩

lemma IsClose.comp_mul {f : ℝ → ℝ} {n : ℕ} {E R : ℝ} (hR : 0 ≤ R) (h : IsClose f n E) :
    IsClose (fun x => f (R * x)) n E := by
  obtain ⟨hE, P, hP, h⟩ := h
  refine ⟨hE, P.comp (Polynomial.C R * Polynomial.X), ?_, fun x hx => ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    calc _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      _ ≤ n := by omega
  · simpa using h (R * x) (mul_nonneg hR hx)

theorem lower (h : Regular ρ τ a f) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E, IsClose f n E → exp (n * (-ell u - ε)) ≤ E := by
  have hρ := h.order_pos
  have hb := edge_pos hρ
  have hbs := edge_lt_crit hρ hu
  have hbA := edge_rpow_lt_ell hρ hu hm
  have hs := hb.trans hbs
  have hδ : 0 < ε / 8 := by positivity
  filter_upwards [h.scaled (edge ρ) hδ, le_dd_nodes h hu hm hδ,
    eventually_log_le hδ (M := 4) (by norm_num), eventually_const_le hδ (log 2),
    eventually_const_le hδ (-level ρ), eventually_gt_atTop 0] with n hG hD hlog hlog2 hL hn E hE
  obtain ⟨hE0, P, hP, hE⟩ := hE.comp_mul (h.scale_nonneg n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F : ℝ → ℝ := fun x => f (scale ρ τ n * x) with hFdef
  have hFpos : ∀ x, 0 ≤ x → 0 < F x := fun x hx => h.pos (mul_nonneg (h.scale_nonneg n) hx)
  have hFup : ∀ x ∈ Icc 0 (edge ρ), F x ≤ exp (n * x ^ ρ + ε / 8 * n) := fun x hx => by
    rw [← log_le_iff_le_exp (hFpos x hx.1)]; linarith [(abs_le.1 (hG x hx)).2]
  have h2 : (2 : ℝ) ≤ exp (ε / 8 * n) := (log_le_iff_le_exp two_pos).1 hlog2
  have hεn : 0 < ε * n := mul_pos hε hn'
  have hFb := hFpos _ hb.le
  rcases lt_or_ge (1 / (2 * F (edge ρ))) E with hcase | hcase
  · refine le_trans ?_ hcase.le
    rw [le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul h2 (hFup _ ⟨hb.le, le_rfl⟩) hFb.le (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, ← exp_zero]
    refine exp_le_exp.2 ?_
    linarith [mul_le_mul_of_nonneg_left hbA.le hn'.le]
  obtain ⟨y, hy⟩ := exists_nodes hρ (d := n + 1) (Nat.succ_pos n)
  have hys : ∀ i, y i < crit ρ u := fun i => (hy.le i).trans_lt hbs
  have hinj : InjOn y (Finset.range (n + 1 + 1) : Finset ℕ) := by
    intro i hi j hj hij
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    rcases lt_trichotomy i j with h0 | h0 | h0
    · exact absurd hij (hy.lt i j h0 hj').ne
    · exact h0
    · exact absurd hij (hy.lt j i h0 hi').ne'
  have hdd := dd_eq_sum (F := F) (h.coeff_nonneg n) (h.hasSum_scaled n) hy.nonneg hs hys (n + 1)
    hinj P (Nat.lt_succ_of_le hP)
  have hterm : ∀ i ∈ Finset.range (n + 1 + 1), (F (y i) - P.eval (y i))
      / ∏ j ∈ (Finset.range (n + 1 + 1)).erase i, (y i - y j)
        ≤ 2 * E * exp (-(n * level ρ) + 3 * (ε / 8 * n)) := by
    intro i hi
    have hyi : y i ∈ Icc 0 (edge ρ) := ⟨hy.nonneg i, hy.le i⟩
    have hFy := hFpos _ hyi.1
    have hFyb : F (y i) ≤ F (edge ρ) := h.mono (mul_nonneg (h.scale_nonneg n) hyi.1)
      (mul_le_mul_of_nonneg_left hyi.2 (h.scale_nonneg n))
    have h3 := hE _ hyi.1
      (hcase.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
    have h4 := hy.le_prod_erase hρ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    refine (div_le_div₀ (by positivity) h3 (exp_pos _) h4).trans ?_
    rw [div_le_iff₀ (exp_pos _)]
    have h5 : F (y i) ^ 2 ≤ exp (n * y i ^ ρ + ε / 8 * n) ^ 2 :=
      pow_le_pow_left₀ hFy.le (hFup _ hyi) 2
    rw [mul_assoc (2 * E) (exp _) (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    rw [pot_of_le hρ hyi.1 hyi.2]
    have := rpow_nonneg hyi.1 ρ
    push_cast
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← hdd, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h6 := (hD y hy).trans hsum
  have h7 : ((n + 1 + 1 : ℕ) : ℝ) * (2 * E * exp (-(n * level ρ) + 3 * (ε / 8 * n)))
      ≤ E * exp (-(n * level ρ) + 4 * (ε / 8 * n)) := by
    have h8 : ((n + 1 + 1 : ℕ) : ℝ) * 2 ≤ exp (ε / 8 * n) := by
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).1 hlog)
      push_cast; linarith
    calc _ = E * (((n + 1 + 1 : ℕ) : ℝ) * 2 * exp (-(n * level ρ) + 3 * (ε / 8 * n))) := by ring
      _ ≤ E * (exp (ε / 8 * n) * exp (-(n * level ρ) + 3 * (ε / 8 * n))) := by gcongr
      _ = _ := by rw [← exp_add]; ring_nf
  have h9 := h6.trans h7
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub] at h9
  refine le_trans (exp_le_exp.2 ?_) h9
  rw [pot_crit hρ hu hm]
  linarith

end ErdosReddyReciprocal
