import Conjectures.YanPengGapLower

/-! The second-value gap is asymptotic to r!/q^r. The same threshold
in q works for all choices of the deleted edge. -/

namespace YanPengSparsePerfection
open Finset Filter Topology

theorem deleted_asymptotic {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ e : Finset (Fin q), e.card = r →
      (1-ε)*(r.factorial:ℝ)/(q:ℝ)^r ≤ dval r q - lagrangian r (deleted r e) ∧
      dval r q - lagrangian r (deleted r e) ≤ (r.factorial:ℝ)/(q:ℝ)^r := by
  intro ε hε
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let δ := min 1 (ε/(r:ℝ))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : δ ≤ 1 := min_le_left _ _
  have he : (r:ℝ)*δ ≤ ε := (le_div_iff₀' hr').mp (min_le_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_ge ((r:ℝ)*(r-1) + 2*(r.factorial:ℝ))
  obtain ⟨m,hm⟩ := exists_nat_ge (32*(r.factorial:ℝ)/δ^2)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop n,eventually_ge_atTop m]
    with q hq hqn hqm
  intro e hc
  have lower := Gap.lower hr hq hd hd' (hn.trans (Nat.cast_le.mpr hqn))
    (hm.trans (Nat.cast_le.mpr hqm)) hc
  exact ⟨le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (by positivity)) (by positivity)) lower,
    sub_le_comm.mp (deleted_lower hc (by omega))⟩

theorem deleted_ratio {r : ℕ} (hr : 3 ≤ r) (e : ∀ q, Finset (Fin q))
    (he : ∀ᶠ q in atTop, (e q).card = r) :
    Tendsto (fun q : ℕ =>
      (dval r q - lagrangian r (deleted r (e q))) / ((r.factorial:ℝ)/(q:ℝ)^r))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [deleted_asymptotic hr (ε/2) (by positivity),he,eventually_ge_atTop 1]
    with q hq hcard hp
  have hp' : 0 < q := hp
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have pos : 0 < (r.factorial:ℝ)/(q:ℝ)^r := by positivity
  obtain ⟨lo,hi⟩ := hq (e q) hcard
  rw [mul_div_assoc] at lo
  have lower := (le_div_iff₀ pos).mpr lo
  have upper := (div_le_one pos).mpr hi
  simp only [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith only [lower,upper,hε]

end YanPengSparsePerfection
