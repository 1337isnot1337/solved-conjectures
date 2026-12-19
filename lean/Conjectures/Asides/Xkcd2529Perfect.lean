import Conjectures.Asides.Xkcd2529Price

/-! # The per-step cost of a perfect line goes to zero uniformly in the number of marbles -/

namespace MarbleWalk.Perfect
open Finset Filter Topology
noncomputable section

variable {N k : ℕ}

theorem mean_excess (hN : 0 < N) (hk : 2 ≤ k) :
    ((k:ℝ)-2) * probability N k ≤ mean N k - 2 := by
  have hp : probability N k = chance (N*k) (fun w => maximum N k w = k) := by
    rw [chance,volume_eq]; rfl
  rw [hp,le_sub_iff_add_le,mean,Nat.cast_sum,le_div_iff₀ (count_pos _),add_mul,chance,
    ← mul_div_assoc,div_mul_cancel₀ _ (count_pos _).ne',volume,mul_sum]
  have e : 2 * ((space (N*k)).card:ℝ) = ∑ _ ∈ space (N*k), (2:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [e,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases h : maximum N k w = k
  · rw [bit_true h,mul_one,sub_add_cancel,h]
  rw [bit_false h,mul_zero,zero_add]
  exact_mod_cast two_le_maximum hN hk (mem_space.mp hw)

theorem cost (hN : 0 < N) (hk : 2 ≤ k) : 0 ≤ -Real.log (probability N k)/(N*k) ∧
    -Real.log (probability N k)/(N*k) ≤ 16 / Real.sqrt N := by
  have hs : 0 < Real.sqrt N := by positivity
  rw [probability,Real.log_div (zero_lt_one.trans_le (H_one hN k)).ne' (count_pos _).ne',neg_sub]
  obtain ⟨hl,hu⟩ := log_bounds hN hk
  refine ⟨div_nonneg hl (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) hs]
  apply (mul_le_mul_of_nonneg_right hu hs.le).trans
  nlinarith only [congrArg (fun x : ℝ => (k:ℝ)*x) (Real.sq_sqrt (Nat.cast_nonneg N))]

private theorem vanishing :
    Tendsto (fun N : ℕ => 16 / Real.sqrt N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem uniform_cost {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → |Real.log (probability N k)/(N*k)| < ε := by
  filter_upwards [vanishing.eventually_lt_const h,eventually_gt_atTop (0:ℕ)] with N hv hN
  intro k hk
  obtain ⟨hl,hu⟩ := cost hN hk
  rw [neg_div] at hl hu
  rw [abs_of_nonpos (neg_nonneg.mp hl)]
  exact hu.trans_lt hv

theorem rate_bounds (hN : 0 < N) :
    0 ≤ N*Real.log μ - growth N ∧ N*Real.log μ - growth N ≤ 16*Real.sqrt N := by
  have h := (growth_den hN).sub (growth_limit hN)
  have hb : ∀ᶠ k : ℕ in atTop, logCount (N*k) / k - Real.log (H N k) / k ∈
      Set.Icc (0:ℝ) (16*Real.sqrt N) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    obtain ⟨hl,hu⟩ := log_bounds hN hk
    rw [← sub_div]
    exact ⟨div_nonneg hl (Nat.cast_nonneg _),
      (div_le_iff₀ (by positivity)).mpr (hu.trans_eq (mul_comm _ _))⟩
  exact isClosed_Icc.mem_of_tendsto h hb

theorem rate_limit : Tendsto (fun N : ℕ => rate N ^ ((N:ℝ)⁻¹)) atTop (𝓝 μ) := by
  have h : Tendsto (fun N : ℕ => growth N / N) atTop (𝓝 (Real.log μ)) := by
    have h' := (tendsto_const_nhds (x := Real.log μ)).sub vanishing
    rw [sub_zero] at h'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hs : 0 < Real.sqrt N := by positivity
      have e : 16 / Real.sqrt N * N = 16 * Real.sqrt N := by
        calc
          _ = 16 / Real.sqrt N * (Real.sqrt N)^2 := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
          _ = _ := by field_simp
      rw [le_div_iff₀ (by positivity),sub_mul,e]
      linarith [(rate_bounds hN).2]
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      rw [div_le_iff₀ (by positivity)]
      linarith [(rate_bounds hN).1]
  have he := h.rexp
  rw [Real.exp_log (by unfold μ;positivity)] at he
  apply he.congr'
  exact Eventually.of_forall fun N => by
    dsimp only [rate]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,div_eq_mul_inv]

end
end MarbleWalk.Perfect
