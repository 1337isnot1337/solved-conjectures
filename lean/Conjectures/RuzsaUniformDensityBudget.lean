import Conjectures.RuzsaUniformDensityLabels
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Quantitative choice of the two scales as the target density goes to zero. -/

noncomputable section
namespace Conjectures.Ruzsa
open Real Filter
open scoped Topology

private theorem scale {C η T : ℝ} (hC : 0 < C) (hη : 0 < η)
    (ht : 3 ≤ T) (hl : 1 ≤ η * log T) :
    let x := η * T * log T
    let M := ⌈exp x⌉₊
    T ≤ x ∧ exp x ≤ M ∧
      C * log (M+1 : ℕ) / log (log (M+1 : ℕ)) ≤ 2*C*η*T := by
  intro x M
  have ht0 : 0 < T := by linarith
  have hx : T ≤ x := by unfold x; nlinarith [mul_le_mul_of_nonneg_right hl ht0.le]
  have hm : exp x ≤ M := Nat.le_ceil _
  refine ⟨hx,hm,?_⟩
  have hM : (M : ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos x).le
  have he : 3 ≤ exp x := by linarith [add_one_le_exp x]
  have hu : log (M+1 : ℕ) ≤ 2*x := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [two_mul, exp_add]
    push_cast
    nlinarith
  have hb : x ≤ log (M+1 : ℕ) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    push_cast; linarith
  have hlog := log_le_log ht0 (hx.trans hb)
  have hlog0 := log_pos (show 1 < T by linarith)
  apply (div_le_iff₀ (hlog0.trans_le hlog)).mpr
  calc
    _ ≤ C * (2*x) := mul_le_mul_of_nonneg_left hu hC.le
    _ = 2*C*η*T * log T := by unfold x; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- A palette K on M+1 integers handles any fixed cost P times K^r.
The step estimate has strict slack, so the finite-order errors can be absorbed. -/
theorem densityBudget {C P : ℝ} (hC : 0 < C) (hP : 0 < P)
    (r L N₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α ≤ 1 ∧
      ∃ M : ℕ, 1 ≤ M ∧ N₀ ≤ M+1 ∧
        (L+1 : ℝ) * (2 / M) < α ^ (c * log (log (1/α))) ∧
        ∀ K : ℕ, (K : ℝ) ≤ exp (C * log (M+1 : ℕ) / log (log (M+1 : ℕ))) →
          P * (K : ℝ)^r * α < 1 := by
  let η := 1 / (4*C*(r+1 : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 4*C*((r:ℝ)+1)*η = 1 := by unfold η; field_simp
  refine ⟨η/2, by positivity, ?_⟩
  have ht : Tendsto (fun α : ℝ => log (1/α)) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using
      tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin, (show Set.Iic (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)), ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (N₀ : ℝ)),
    ht.eventually (eventually_gt_atTop (2*log P)),
    ht.eventually (eventually_gt_atTop (2*log (2*(L+1 : ℝ)))),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1/η))]
    with α ha ha' ht₁ ht₂ ht₃ ht₄ ht₅
  change 0 < α at ha
  let T := log (1/α)
  let x := η*T*log T
  let M := ⌈exp x⌉₊
  change 3 ≤ T at ht₁
  change (N₀ : ℝ) ≤ T at ht₂
  change 2*log P < T at ht₃
  change 2*log (2*(L+1 : ℝ)) < T at ht₄
  change 1/η ≤ log T at ht₅
  obtain ⟨hx,hm,hcost⟩ := scale hC hη ht₁ (by rwa [← div_le_iff₀' hη] : 1 ≤ η * log T)
  change T ≤ x at hx
  change exp x ≤ (M : ℝ) at hm
  have hm' : 0 < (M : ℝ) := (exp_pos _).trans_le hm
  have hN : (N₀ : ℝ) ≤ M := by linarith [add_one_le_exp x]
  have eα : log α = -T := by simp [T, one_div]
  refine ⟨ha,ha',M, Nat.cast_pos.mp hm', Nat.le_succ_of_le (by exact_mod_cast hN), ?_, ?_⟩
  · rw [rpow_def_of_pos ha, eα, ← mul_div_assoc, div_lt_iff₀ hm']
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    rw [← exp_add]
    apply (log_lt_iff_lt_exp (by positivity)).mp
    change log ((L+1 : ℝ)*2) < -T * (η/2*log T) + x
    rw [mul_comm _ (2 : ℝ)]
    unfold x at *
    linarith
  · intro K hK
    have hkt : (K : ℝ)^r ≤ exp (T/2) := by
      have he := hK.trans (exp_le_exp.mpr hcost)
      refine (pow_le_pow_left₀ (by positivity) he r).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      have h : 0 < C*η*T := mul_pos (mul_pos hC hη) (by linarith)
      linarith only [h, congrArg (fun y => y*T) hη']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkt hP.le) ha.le) ?_
    rw [← exp_log hP, ← exp_add, ← exp_log ha, eα, ← exp_add, exp_lt_one_iff]
    linarith

end Conjectures.Ruzsa
