import Conjectures.PythagoreanAverages.PretSpace

/-!
# Pythagorean averages: vectors that are nearly constant on windows

The vectors of pretentious spectrum form a closed subspace, and they are orthogonal to the
vectors with mean zero along every arithmetic progression.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Rep H}

/-- Near constancy is inherited by vectors whose translates move less. -/
theorem NearConst.of_dom {f g h : H} {C : ℝ} (hC : 0 ≤ C) (hf : NearConst U f) (hg : NearConst U g)
    (hd : ∀ a b, ‖U.op a h - U.op b h‖ ^ 2 ≤
      C * (‖U.op a f - U.op b f‖ ^ 2 + ‖U.op a g - U.op b g‖ ^ 2)) : NearConst U h := by
  intro ε hε
  obtain ⟨K₁, h1⟩ := hf (ε / (2 * C + 1)) (by positivity)
  obtain ⟨K₂, h2⟩ := hg (ε / (2 * C + 1)) (by positivity)
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  filter_upwards [h1 K ((le_max_left _ _).trans hK), h2 K ((le_max_right _ _).trans hK)] with j h3 h4
  have h5 : osc U h K j ≤ C * (osc U f K j + osc U g K j) := by
    unfold osc
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun n _ => hd _ _
  refine h5.trans ?_
  have h6 : 2 * C * (ε / (2 * C + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  calc _ ≤ C * (ε / (2 * C + 1) * (j : ℝ) ^ 2 + ε / (2 * C + 1) * (j : ℝ) ^ 2) := by gcongr
    _ = 2 * C * (ε / (2 * C + 1)) * (j : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem NearConst.add {f g : H} (hf : NearConst U f) (hg : NearConst U g) :
    NearConst U (f + g) := by
  refine hf.of_dom (C := 2) (by norm_num) hg fun a b => ?_
  rw [map_add, map_add, add_sub_add_comm]
  have h1 := norm_add_le (U.op a f - U.op b f) (U.op a g - U.op b g)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖U.op a f - U.op b f‖ - ‖U.op a g - U.op b g‖)]

theorem NearConst.smul {f : H} (c : ℂ) (hf : NearConst U f) : NearConst U (c • f) := by
  refine hf.of_dom (C := ‖c‖ ^ 2) (by positivity) hf fun a b => ?_
  rw [map_smul, map_smul, ← smul_sub, norm_smul, mul_pow]
  nlinarith [sq_nonneg ‖U.op a f - U.op b f‖, sq_nonneg ‖c‖,
    mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖U.op a f - U.op b f‖)]

theorem NearConst.op {f : H} (g : PosRat) (hf : NearConst U f) : NearConst U (U.op g f) := by
  refine hf.of_dom (C := 1) zero_le_one hf fun a b => ?_
  rw [op_comm U a g, op_comm U b g, ← map_sub, norm_op]
  nlinarith [sq_nonneg ‖U.op a f - U.op b f‖]

theorem nearConst_of_fixed {f : H} (h : ∀ g, U.op g f = f) : NearConst U f := by
  intro ε hε
  refine ⟨0, fun K _ => .of_forall fun j => ?_⟩
  have : osc U f K j = 0 := by simp [osc, h]
  rw [this]; positivity

/-- Near constancy passes to limits. -/
theorem NearConst.of_approx {f : H} (h : ∀ ε : ℝ, 0 < ε → ∃ g, NearConst U g ∧ ‖f - g‖ ≤ ε) :
    NearConst U f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (Real.sqrt (ε / 16)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨K₀, hK₀⟩ := hg (ε / 4) (by positivity)
  refine ⟨K₀, fun K hK => ?_⟩
  filter_upwards [hK₀ K hK] with j hj
  have h1 : ‖f - g‖ ^ 2 ≤ ε / 16 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfg 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h2 : ∀ a b, ‖U.op a f - U.op b f‖ ^ 2 ≤ 2 * ‖U.op a g - U.op b g‖ ^ 2 + ε / 2 := by
    intro a b
    have e : U.op a f - U.op b f = (U.op a g - U.op b g) + (U.op a (f - g) - U.op b (f - g)) := by
      rw [map_sub, map_sub]; abel
    have h3 : ‖U.op a (f - g) - U.op b (f - g)‖ ≤ 2 * ‖f - g‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_op, norm_op]; linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (U.op a g - U.op b g) (U.op a (f - g) - U.op b (f - g))) 2
    rw [e]
    nlinarith [sq_nonneg (‖U.op a g - U.op b g‖ - ‖U.op a (f - g) - U.op b (f - g)‖)]
  calc osc U f K j ≤ ∑ m ∈ window K j, ∑ n ∈ window K j,
        (2 * ‖U.op (pr (K.factorial * m + 1)) g - U.op (pr (K.factorial * n + 1)) g‖ ^ 2 + ε / 2) :=
        sum_le_sum fun m _ => sum_le_sum fun n _ => h2 _ _
    _ = 2 * osc U g K j + ε / 2 * (j : ℝ) ^ 2 := by
        simp only [sum_add_distrib, sum_const, card_window, nsmul_eq_mul, ← mul_sum, osc]; ring
    _ ≤ _ := by linarith

/-- A vector with pretentious spectrum is orthogonal to a vector with mean zero. -/
theorem inner_eq_zero_of_nearConst {f g : H} (hg : NearConst U g) (hf : MeanZero U f) :
    ⟪g, f⟫_ℂ = 0 := by
  have key : ∀ ε : ℝ, 0 < ε → ‖⟪g, f⟫_ℂ‖ ≤ ε * (‖f‖ + ‖g‖) := by
    intro ε hε
    obtain ⟨K, hK⟩ := hg (ε ^ 2) (by positivity)
    have h1 := (tendsto_window (hf K.factorial (Nat.factorial_pos K) 1) K).norm
    rw [norm_zero] at h1
    obtain ⟨j, h2, h3, hj⟩ := ((hK K le_rfl).and ((h1.eventually_le_const hε).and
      (eventually_ge_atTop 1))).exists
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    set a : ℕ → PosRat := fun n => pr (K.factorial * n + 1)
    set W := window K j
    have h4 : (j : ℂ) ^ 2 * ⟪g, f⟫_ℂ = ∑ m ∈ W, ⟪U.op (a m) g, ∑ n ∈ W, U.op (a n) f⟫_ℂ +
        ∑ m ∈ W, ∑ n ∈ W, ⟪U.op (a n) g - U.op (a m) g, U.op (a n) f⟫_ℂ := by
      rw [← sum_add_distrib]
      have : ∀ m ∈ W, ⟪U.op (a m) g, ∑ n ∈ W, U.op (a n) f⟫_ℂ +
          ∑ n ∈ W, ⟪U.op (a n) g - U.op (a m) g, U.op (a n) f⟫_ℂ = j * ⟪g, f⟫_ℂ := by
        intro m _
        rw [inner_sum, ← sum_add_distrib]
        have h5 : ∀ n ∈ W, ⟪U.op (a m) g, U.op (a n) f⟫_ℂ +
            ⟪U.op (a n) g - U.op (a m) g, U.op (a n) f⟫_ℂ = ⟪g, f⟫_ℂ := fun n _ => by
          rw [inner_sub_left, add_sub_cancel, inner_op]
        rw [sum_congr rfl h5, sum_const, card_window, nsmul_eq_mul]
      rw [sum_congr rfl this, sum_const, card_window, nsmul_eq_mul]; ring
    have h5 : ‖∑ n ∈ W, U.op (a n) f‖ ≤ ε * j := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hj0] at h3
      linarith
    have h6 : ‖∑ m ∈ W, ⟪U.op (a m) g, ∑ n ∈ W, U.op (a n) f⟫_ℂ‖ ≤ j * (‖g‖ * (ε * j)) := by
      refine (norm_sum_le_of_le _ fun m _ => ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)))).trans (le_of_eq ?_)
      simp only [norm_op, sum_const, W, card_window, nsmul_eq_mul]
    have h7 : ∑ m ∈ W, ∑ n ∈ W, ‖U.op (a n) g - U.op (a m) g‖ ≤ ε * (j : ℝ) ^ 2 := by
      have h8 : (∑ m ∈ W, ∑ n ∈ W, ‖U.op (a n) g - U.op (a m) g‖) ^ 2 ≤
          (j : ℝ) ^ 2 * (ε ^ 2 * (j : ℝ) ^ 2) := by
        rw [← sum_product']
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [card_product, card_window, ← sq, Nat.cast_pow]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h2) (by positivity)
        rw [sum_product, sum_comm]; rfl
      refine le_of_sq_le_sq (h8.trans (le_of_eq (by ring))) (by positivity)
    have h8 : ‖∑ m ∈ W, ∑ n ∈ W, ⟪U.op (a n) g - U.op (a m) g, U.op (a n) f⟫_ℂ‖ ≤
        ε * (j : ℝ) ^ 2 * ‖f‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h7 (norm_nonneg f))
      rw [sum_mul]
      refine norm_sum_le_of_le _ fun m _ => ?_
      rw [sum_mul]
      refine norm_sum_le_of_le _ fun n _ => ?_
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [norm_op]
    have h9 : (j : ℝ) ^ 2 * ‖⟪g, f⟫_ℂ‖ ≤ (j : ℝ) ^ 2 * (ε * (‖f‖ + ‖g‖)) := by
      have : ‖(j : ℂ) ^ 2 * ⟪g, f⟫_ℂ‖ = (j : ℝ) ^ 2 * ‖⟪g, f⟫_ℂ‖ := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [← this, h4]
      refine (norm_add_le _ _).trans ((add_le_add h6 h8).trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_left h9 (by positivity)
  have h1 : ‖⟪g, f⟫_ℂ‖ ≤ 0 := by
    have h2 : Tendsto (fun ε : ℝ => ε * (‖f‖ + ‖g‖)) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (‖f‖ + ‖g‖)
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono key)
  exact norm_le_zero_iff.mp h1

end PythagoreanAverages

end
