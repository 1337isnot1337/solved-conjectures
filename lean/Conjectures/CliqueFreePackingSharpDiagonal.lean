import Conjectures.CliqueFreePackingStopping

/-! Extract one integer order for each degree. Take the least valid
positive order at least d/log d whenever such a choice exists.
This does not assume that validity increases with the order. -/

namespace CliqueFreePacking.Sharp
open Real Filter
open scoped Classical Topology
noncomputable section

theorem diagonal (P : ℝ → ℕ → Prop)
    (h : ∀ C : ℝ, 1 < C → ∀ᶠ d : ℝ in atTop, P d ⌈C*d/log d⌉₊) :
    ∃ k : ℝ → ℕ, (∀ d, 0 < k d) ∧
      Tendsto (fun d => (k d:ℝ)*log d/d) atTop (𝓝 1) ∧
      ∀ᶠ d : ℝ in atTop, P d (k d) := by
  let A := fun (d : ℝ) (m : ℕ) => 0 < m ∧ d ≤ m*log d ∧ P d m
  have least (d : ℝ) : ∃ n : ℕ, 0 < n ∧ ∀ m, A d m → A d n ∧ n ≤ m := by
    by_cases ex : ∃ m, A d m
    · exact ⟨Nat.find ex,(Nat.find_spec ex).1,fun _ hm => ⟨Nat.find_spec ex,Nat.find_min' ex hm⟩⟩
    exact ⟨1,zero_lt_one,fun m hm => (ex ⟨m,hm⟩).elim⟩
  choose k hk hu using least
  have upper (C : ℝ) (hc : 1 < C) :
      ∀ᶠ d : ℝ in atTop, A d (k d) ∧ (k d:ℝ) < C*d/log d + 1 := by
    filter_upwards [h C hc,eventually_gt_atTop (1:ℝ)] with d hp hd
    have hd' := zero_lt_one.trans hd
    have hl := log_pos hd
    have h₁ : 0 < C*d/log d := div_pos (mul_pos (zero_lt_one.trans hc) hd') hl
    have h₂ := (div_le_iff₀ hl).mp (Nat.le_ceil (C*d/log d))
    have h₃ : A d ⌈C*d/log d⌉₊ :=
      ⟨Nat.ceil_pos.mpr h₁,(le_mul_of_one_le_left hd'.le hc.le).trans h₂,hp⟩
    obtain ⟨a,b⟩ := hu d _ h₃
    exact ⟨a,(Nat.cast_le.mpr b).trans_lt (Nat.ceil_lt_add_one h₁.le)⟩
  refine ⟨k,hk,?_,(upper 2 (by norm_num)).mono fun _ hd => hd.1.2.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [upper (1+ε/2) (by linarith),
    isLittleO_log_id_atTop.def (show 0 < ε/2 by linarith),eventually_gt_atTop (1:ℝ)]
    with d h₁ h₂ hd
  have hd' := zero_lt_one.trans hd
  have hl := log_pos hd
  simp only [id,Real.norm_eq_abs,abs_of_pos hd',abs_of_pos hl] at h₂
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mpr (by
    simpa only [one_mul] using h₁.1.2.1))),sub_lt_iff_lt_add,div_lt_iff₀ hd']
  have h₃ := mul_lt_mul_of_pos_right h₁.2 hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne'] at h₃
  linarith only [h₂,h₃]
end
end CliqueFreePacking.Sharp
