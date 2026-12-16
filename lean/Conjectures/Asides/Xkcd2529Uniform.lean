import Conjectures.Asides.Xkcd2529Wide

/-! # Uniform exponential upper tail -/

namespace MarbleWalk
open Filter Topology
noncomputable section

private theorem absorb (k : ℕ) : (1+(k:ℝ)^2) * 2^k ≤ Real.exp (3*k) := by
  have h₁ : 1+(k:ℝ)^2 ≤ Real.exp (2*k) := by
    rw [two_mul,Real.exp_add,← sq]
    have he := (sq_le_sq₀ (by positivity) (Real.exp_pos k).le).mpr (Real.add_one_le_exp k)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h₂ : (2:ℝ)^k ≤ Real.exp k := by
    have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) e k
  apply (mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

private theorem wide_linear (sb : SubBallistic) (hw : WalkExcess) (pt : PatternFrequency)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ k : ℕ, 4 < ε*k →
      chance (N*k) (fun w => ε*k ≤ (maximum N k w:ℝ)) ≤ Real.exp (-(k:ℝ)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (wide_bound sb hw pt (show 0 < 16/ε by positivity)
    (show 0 < ε/4 by positivity))
  refine ⟨n,fun N hN k hk => ?_⟩
  have hk' : 0 < k := Nat.pos_of_ne_zero fun e => by norm_num [e] at hk
  apply le_trans (chance_mono ?_) ((hn N hN k hk').trans ?_)
  · intro w _ h
    linarith
  · apply (mul_le_mul_of_nonneg_right (absorb k) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by field_simp; ring)

theorem uniform_exponential (sb : SubBallistic) (hw : WalkExcess) (pt : PatternFrequency)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 0 < N →
      chance (N*k) (fun w => ε*k ≤ (maximum N k w:ℝ)) ≤ Real.exp (-c*k) := by
  obtain ⟨n,hn⟩ := wide_linear sb hw pt he
  let v := ε / (2*((n:ℝ)+1))
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨d,hd,H⟩ := sb.diam hv
  obtain ⟨m,hm⟩ := eventually_atTop.mp H
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  have he' : Tendsto (fun k : ℕ => ε*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop he
  filter_upwards [eventually_ge_atTop m,he'.eventually (eventually_gt_atTop 4)] with k hkm hk
  intro N hN
  by_cases h : n ≤ N
  · apply (hn N h k hk).trans
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have kn := Nat.le_mul_of_pos_left k hN
  apply le_trans (chance_mono ?_) ((hm (N*k) (hkm.trans kn)).trans ?_)
  · intro w hw' hscore
    have hu : (maximum N k w:ℝ) ≤ diameter w + (1:ℝ) := by
      exact_mod_cast (diameter_bounds hN hw').2
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast le_of_not_ge h
    have e : v*N ≤ ε/2 := by
      rw [show v = ε / (2*((n:ℝ)+1)) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hn' he.le]
    push_cast
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg k)]
  · rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul (min_le_right _ _) (Nat.cast_le.mpr kn) (by positivity) hd.le

/-- With a fixed number of marks, even a single aligned triple becomes unlikely. -/
theorem triple_vanishes (sb : SubBallistic) (hw : WalkExcess) (pt : PatternFrequency)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N => chance (N*k) (fun w => 3 ≤ maximum N k w)) atTop (𝓝 0) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let ρ : ℝ := 1/(2*k)
  have hr : 0 < ρ := by unfold ρ; positivity
  have e : ρ*k = 1/2 := by unfold ρ; field_simp
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun _ => h.trans_le (chance_nonneg _ _)
  intro ε he
  let A := (1+(k:ℝ)^2) * 2^k
  have hA : 0 < A := by unfold A; positivity
  let B := 2*(|Real.log (ε/A)|+1)
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [wide_bound sb hw pt hB hr] with N hN
  apply lt_of_le_of_lt (chance_mono ?_) ((hN k hk).trans_lt ?_)
  · intro w _ hw'
    have h' : (3:ℝ) ≤ maximum N k w := by exact_mod_cast hw'
    linarith
  · change A * Real.exp (-B*(ρ*k)) < ε
    rw [mul_comm,← lt_div_iff₀ hA,← Real.lt_log_iff_exp_lt (div_pos he hA),e]
    unfold B
    linarith [neg_le_abs (Real.log (ε/A))]

end
end MarbleWalk
