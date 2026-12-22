import Conjectures.Asides.Xkcd2529Tilt

/-! # A sublinear number of exceptions does not change the exponential rate -/

namespace MarbleWalk.Perfect
open Filter Topology
noncomputable section

def growth (N : ℕ) :=
  sInf ((fun k : ℕ => Real.log (H N k) / k) '' Set.Ici 1)

def rate (N : ℕ) := Real.exp (growth N)

variable {N : ℕ} {j : ℕ → ℕ}

theorem growth_limit (hN : 0 < N) :
    Tendsto (fun k : ℕ => Real.log (H N k) / k) atTop (𝓝 (growth N)) := by
  have h := (H_sub hN).tendsto_lim (log_bdd (H_one hN))
  rw [Subadditive.lim] at h
  exact h

private theorem penalty {b : ℝ} (hN : 0 < N) (hb : growth N < b) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t, (Z_log_sub hN ht).lim < b := by
  obtain ⟨m,hm,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((growth_limit hN).eventually_lt_const hb)).exists
  have hp := zero_lt_one.trans_le (H_one hN m)
  have h := ((Z_limit N m).log hp.ne').div_const (m:ℝ)
  obtain ⟨t,ht,h₁⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.eventually_lt_const e)).exists
  exact ⟨t,ht,((Z_log_sub hN ht).lim_le_div (log_bdd (Z_one hN ht)) hm.ne').trans_lt h₁⟩

theorem near_pos (hN : 0 < N) (k j : ℕ) : 0 < (near N k j:ℝ) := by
  exact_mod_cast (H_pos hN k).trans_le (H_le _ _ j)

theorem near_log (hN : 0 < N) (hj : Tendsto (fun k : ℕ => (j k:ℝ)/k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => Real.log (near N k (j k)) / k) atTop (𝓝 (growth N)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [(growth_limit hN).eventually_const_lt hb] with k hk
    exact hk.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le (H_one hN k)) (Nat.cast_le.mpr (H_le N k (j k))))
      (Nat.cast_nonneg k))
  · intro b hb
    obtain ⟨t,ht,h⟩ := penalty hN hb
    have e := (hj.const_mul t).add ((Z_log_sub hN ht).tendsto_lim (log_bdd (Z_one hN ht)))
    rw [mul_zero,zero_add] at e
    filter_upwards [e.eventually_lt_const h] with k hk
    apply lt_of_le_of_lt _ hk
    have eq := Real.log_le_log (near_pos hN k (j k)) (near_bound N k (j k) ht)
    rw [Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le (Z_one hN ht k)).ne',
      Real.log_exp] at eq
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right eq (Nat.cast_nonneg k)

theorem near_root (hN : 0 < N) (hj : Tendsto (fun k : ℕ => (j k:ℝ)/k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (near N k (j k):ℝ) ^ ((k:ℝ)⁻¹)) atTop (𝓝 (rate N)) := by
  apply (near_log hN hj).rexp.congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [Real.rpow_def_of_pos (near_pos hN k (j k)),div_eq_mul_inv]

theorem perfect_root (hN : 0 < N) :
    Tendsto (fun k : ℕ => (count N k k:ℝ) ^ ((k:ℝ)⁻¹)) atTop (𝓝 (rate N)) := by
  apply (growth_limit hN).rexp.congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [Real.rpow_def_of_pos (by exact_mod_cast H_pos hN k : (0:ℝ)<count N k k),div_eq_mul_inv]
    rfl

theorem growth_den (hN : 0 < N) :
    Tendsto (fun k : ℕ => logCount (N*k) / k) atTop (𝓝 (N*Real.log μ)) := by
  have h : Tendsto (fun k : ℕ => N*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hN) tendsto_id
  apply ((log_growth.comp h).const_mul (N:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  dsimp only [Function.comp_def]
  rw [Nat.cast_mul]
  field_simp

theorem near_probability (hN : 0 < N)
    (hj : Tendsto (fun k : ℕ => (j k:ℝ)/k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((near N k (j k):ℝ) / (space (N*k)).card) ^ ((k:ℝ)⁻¹))
      atTop (𝓝 (rate N / μ^N)) := by
  have h := ((near_log hN hj).sub (growth_den hN)).rexp
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by unfold μ; positivity)] at h
  apply h.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [Real.rpow_def_of_pos (div_pos (near_pos hN k (j k)) (count_pos _)),
    Real.log_div (near_pos hN _ _).ne' (count_pos _).ne',← div_eq_mul_inv,sub_div]
  rfl

theorem rate_strict (hN : 0 < N) : rate N / μ^N < 1 := by
  obtain ⟨c,hc,h⟩ := uniform_exponential zero_lt_one
  have hg : growth N - N*Real.log μ ≤ -c := by
    apply le_of_tendsto ((growth_limit hN).sub (growth_den hN))
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with k hk hk'
    have H' := hk N hN
    have g : (H N k:ℝ) / (space (N*k)).card ≤ Real.exp (-c*k) := by
      apply le_trans _ H'
      rw [chance,volume_eq]
      apply div_le_div_of_nonneg_right _ (count_pos _).le
      apply Nat.cast_le.mpr
      unfold H count
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw,eq⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw,by rw [eq,one_mul]⟩
    have hp := zero_lt_one.trans_le (H_one hN k)
    rw [← Real.log_le_iff_le_exp (div_pos hp (count_pos _)),Real.log_div hp.ne' (count_pos _).ne'] at g
    rw [← sub_div,div_le_iff₀ (by exact_mod_cast hk' : (0:ℝ) < k)]
    exact g
  rw [rate,← Real.exp_log (by unfold μ; positivity : 0 < μ^N),Real.log_pow,← Real.exp_sub,
    Real.exp_lt_one_iff]
  linarith

end
end MarbleWalk.Perfect
