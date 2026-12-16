import Conjectures.Asides.Xkcd2529Uniform

/-! # Expectations and the two uniformity statements -/

namespace MarbleWalk
open Filter Topology Finset
noncomputable section

theorem mean_lower {N k : ℕ} {x : ℝ}
    (h : ∀ w, SAW (N*k) w → x ≤ (maximum N k w:ℝ)) : x ≤ mean N k := by
  rw [mean,Nat.cast_sum,le_div_iff₀ (count_pos _),mul_comm x,← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun w hw => h w (mem_space.mp hw)

theorem mean_upper {N k : ℕ} {x : ℝ}
    (h : ∀ w, SAW (N*k) w → (maximum N k w:ℝ) ≤ x) : mean N k ≤ x := by
  rw [mean,Nat.cast_sum,div_le_iff₀ (count_pos _),mul_comm x,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun w hw => h w (mem_space.mp hw)

theorem mean_nonneg (N k : ℕ) : 0 ≤ mean N k := mean_lower fun _ _ => Nat.cast_nonneg _

theorem mean_le (N k : ℕ) : mean N k ≤ k :=
  mean_upper fun w _ => Nat.cast_le.mpr (maximum_le N k w)

theorem two_le_mean {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ k) : 2 ≤ mean N k :=
  mean_lower fun _ hw => by exact_mod_cast two_le_maximum hN hk hw

theorem first_two {N : ℕ} (hN : 0 < N) : mean N 1 = 1 ∧ mean N 2 = 2 := by
  constructor
  · refine le_antisymm (by simpa using mean_le N 1) (mean_lower ?_)
    intro w hw
    have hp := score_pos (s := beads N 1 w) (card_pos.mp (by rw [beads_card hN hw]; decide))
    exact_mod_cast (show 1 ≤ maximum N 1 w from hp)
  · exact le_antisymm (by simpa using mean_le N 2) (two_le_mean hN le_rfl)

theorem mean_cutoff {N k : ℕ} {x : ℝ} (hx : 0 ≤ x) (P : Path → Prop)
    (h : ∀ w, SAW (N*k) w → ¬P w → (maximum N k w:ℝ) ≤ x) :
    mean N k ≤ x + k * chance (N*k) P := by
  rw [mean,Nat.cast_sum,div_le_iff₀ (count_pos _),add_mul,chance,← mul_div_assoc,
    div_mul_cancel₀ _ (count_pos _).ne',volume,mul_sum]
  have e : x * ((space (N*k)).card:ℝ) = ∑ _ ∈ space (N*k), x := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [e,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases hp : P w
  · rw [bit_true hp,mul_one]
    exact (Nat.cast_le.mpr (maximum_le N k w)).trans (le_add_of_nonneg_left hx)
  · rw [bit_false hp,mul_zero,add_zero]
    exact h w (mem_space.mp hw) hp

variable (sb : SubBallistic) (hw : WalkExcess) (pt : PatternFrequency)
include sb hw pt

theorem fixed_marks {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N => mean N k) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).add
    ((triple_vanishes sb hw pt (show 0 < k by omega)).const_mul (k:ℝ))
  rw [mul_zero,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN using two_le_mean hN hk
  · refine Eventually.of_forall fun N => mean_cutoff (by norm_num) _ ?_
    intro w _ h'
    exact_mod_cast (show maximum N k w ≤ 2 by omega)

theorem uniform_ratio {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 0 < N → mean N k / k < ε := by
  obtain ⟨c,hc,h⟩ := uniform_exponential sb hw pt (half_pos he)
  have e : Tendsto (fun k : ℕ => Real.exp (-c*k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [h, e.eventually_lt_const (half_pos he),eventually_gt_atTop (0:ℕ)]
    with k hk hk' hk0
  intro N hN
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk0
  rw [div_lt_iff₀ hk₁]
  have h' := (hk N hN).trans_lt hk'
  apply lt_of_le_of_lt (mean_cutoff (x := ε/2*k) (by positivity)
    (fun w => ε/2*k ≤ (maximum N k w:ℝ)) (fun _ _ h'' => (lt_of_not_ge h'').le))
  linarith [mul_lt_mul_of_pos_left h' hk₁]

theorem fixed_spacing {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k : ℕ => mean N k / k) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun k =>
    h.trans_le (div_nonneg (mean_nonneg _ _) (Nat.cast_nonneg _)),?_⟩
  intro ε he
  filter_upwards [uniform_ratio sb hw pt he] with k h using h N hN

/-- Uniform convergence of (mean N k − 2) / k to zero as N k tends to infinity,
with k at least two. -/
theorem uniform_product {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ N k : ℕ, 0 < N → 2 ≤ k → m ≤ N*k → |(mean N k - 2)/k| < ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (uniform_ratio sb hw pt he)
  have e : ∀ᶠ N in atTop, ∀ k ∈ range K, 2 ≤ k → mean N k < 2 + ε := by
    apply (range K).eventually_all.mpr
    intro k _
    by_cases hk : 2 ≤ k
    · filter_upwards [(fixed_marks sb hw pt hk).eventually_lt_const (lt_add_of_pos_right 2 he)]
        with N h using fun _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  obtain ⟨n,hn⟩ := eventually_atTop.mp e
  refine ⟨n*K,?_⟩
  intro N k hN hk h
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (two_le_mean hN hk)) hk₀.le)]
  by_cases h' : K ≤ k
  · exact (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hk₀.le).trans_lt (hK k h' N hN)
  have hn' : n ≤ N := by
    by_contra! h''
    exact h.not_gt (Nat.mul_lt_mul_of_lt_of_lt h'' (by omega))
  have H := hn N hn' k (mem_range.mpr (by omega)) hk
  rw [div_lt_iff₀ hk₀]
  nlinarith

end
end MarbleWalk
