import Conjectures.Erdos917Bounds

/-!
# Erdős's critical graphs

The lower bound and the nine-color disproof are in `Erdos917Bounds`.
Here we also realize the limiting density along graphs with every proper
subgraph colorable with one fewer color.
-/

noncomputable section
namespace Erdos917
open Filter
open scoped Topology

variable {t : ℕ}

theorem order_limit (t : ℕ) :
    Tendsto (fun m : ℕ => (order t m : ℝ) / m^2) atTop (𝓝 (t : ℝ)) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h' : Tendsto
      (fun m : ℕ => (t : ℝ)+(2*t)*(m:ℝ)⁻¹ + (3*t+5)*((m:ℝ)⁻¹)^2) atTop (𝓝 (t:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (t:ℝ))).add (h.const_mul (2*(t:ℝ)))).add
      ((h.pow 2).const_mul (3*(t:ℝ)+5))
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold order
  push_cast
  field_simp
  ring

theorem critical_sequence (ht : 3 ≤ t) :
    ∃ n e : ℕ → ℕ, (∀ m > 0, Realized (t+3) (n m) (e m)) ∧
      Tendsto n atTop atTop ∧
      Tendsto (fun m => (e m : ℝ) / (n m : ℝ)^2) atTop (𝓝 (coefficient t)) := by
  have h : ∀ m : ℕ, ∃ n e, 0 < m →
      Realized (t+3) n e ∧ t*m^2 ≤ n ∧ n ≤ order t m ∧
      t*(t-1)*m^4 ≤ 2*e ∧ 2*e+t*m^4 ≤ order t m ^ 2 := by
    intro m
    by_cases hm : 0 < m
    · obtain ⟨n,e,h⟩ := strong_sample ht hm
      exact ⟨n,e,fun _ => h⟩
    · exact ⟨0,0,fun hh => (hm hh).elim⟩
  choose n e h using h
  refine ⟨n,e,fun m hm => (h m hm).1,?_,?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_gt_atTop b] with m hm
    have h0 : 0 < m := by omega
    exact le_trans (by nlinarith [Nat.mul_le_mul_right (m^2) ht]) (h m h0).2.1
  have ht0 : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn : Tendsto (fun m : ℕ => (n m:ℝ)/m^2) atTop (𝓝 (t:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (order_limit t)
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      apply (le_div_iff₀ (by positivity : (0:ℝ) < m^2)).2
      exact_mod_cast (h m hm).2.1
    · filter_upwards [eventually_gt_atTop 0] with m hm
      exact div_le_div_of_nonneg_right (by exact_mod_cast (h m hm).2.2.1) (by positivity)
  have hu : Tendsto (fun m : ℕ => (((order t m:ℝ)/m^2)^2-t)/2)
      atTop (𝓝 (((t:ℝ)*(t-1))/2)) := by
    rw [show (t:ℝ)*(t-1) = (t:ℝ)^2-t by ring]
    exact (((order_limit t).pow 2).sub_const _).div_const _
  have he : Tendsto (fun m : ℕ => (e m:ℝ)/m^4) atTop (𝓝 (((t:ℝ)*(t-1))/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have ht1 : 1 ≤ t := by omega
      have hl := (Nat.cast_le (α := ℝ)).mpr (h m hm).2.2.2.1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_one, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat] at hl
      apply (le_div_iff₀ (by positivity : (0:ℝ) < m^4)).2
      linarith
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have hhi := (Nat.cast_le (α := ℝ)).mpr (h m hm).2.2.2.2
      push_cast at hhi
      field_simp
      linarith
  have hlim := he.div (hn.pow 2) (by positivity)
  rw [show ((t:ℝ)*(t-1)/2)/(t:ℝ)^2 = coefficient t by
    unfold coefficient
    field_simp] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change ((e m:ℝ)/m^4)/((n m:ℝ)/m^2)^2 = _
  rw [div_pow, ← pow_mul, show 2*2=4 by decide, div_div_div_cancel_right₀ (by positivity)]

end Erdos917
