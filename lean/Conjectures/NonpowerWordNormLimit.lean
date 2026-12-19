import Conjectures.NonpowerWordUnitRankLaw

/-! On unit partitions, the overlap of a fixed number of initial parts
bounds the full distance in the sum norm. Passing first to the limit on
that head handles every bounded test continuous in this stronger metric. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def rankDistance (x y : RankSpace) := ∑' i, |x i - y i|

theorem rankDistance_head {x y : RankSpace} (hx : massPartition x) (hy : massPartition y)
    (m : ℕ) : rankDistance x y ≤ 2 - 2 * headSum m (fun i => min (x i) (y i)) := by
  let z := fun i => min (x i) (y i)
  have hn : ∀ i, 0 ≤ z i := fun i => le_min (hx.1 i) (hy.1 i)
  have hz : Summable z := Summable.of_nonneg_of_le hn (fun _ => min_le_left _ _) hx.2.2.summable
  have h : (fun i => |x i - y i|) = fun i => x i + y i - 2*z i := by
    funext i
    dsimp only [z]
    rcases le_total (x i) (y i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  unfold rankDistance
  rw [h,(hx.2.2.summable.add hy.2.2.summable).tsum_sub (hz.mul_left 2),
    hx.2.2.summable.tsum_add hy.2.2.summable,tsum_mul_left,hx.2.2.tsum_eq,hy.2.2.tsum_eq]
  change 1 + 1 - 2 * (∑' i, z i) ≤ 2 - 2 * ∑ i ∈ range m, z i
  linarith only [hz.sum_le_tsum (range m) fun i _ => hn i]

theorem rankDistance_limit {u : ℕ → UnitRanks} {x : UnitRanks}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => rankDistance (u n).val x.val) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (u n).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hu
  have hl : Tendsto (fun n i => min ((u n).val i) (x.val i)) atTop (𝓝 x.val) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hs := (tendsto_pi_nhds.mp ht i).min (tendsto_const_nhds (x := x.val i))
    rwa [min_self] at hs
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh : Tendsto (fun k => headSum k x.val) atTop (𝓝 1) := x.property.2.2.tendsto_sum_nat
  obtain ⟨m,hm⟩ := (hh.eventually (lt_mem_nhds (show 1 - ε/2 < 1 by linarith))).exists
  have hv := ((continuous_headSum m).tendsto x.val).comp hl
  filter_upwards [hv.eventually (lt_mem_nhds hm)] with j hj
  have h0 : 0 ≤ rankDistance (u j).val x.val := tsum_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  refine (rankDistance_head (u j).property x.property m).trans_lt ?_
  simp only [Function.comp_apply] at hj
  linarith

/-- The additional norm-topology conclusion in the written proof.
The test need be bounded and continuous only on the unit simplex, with
continuity stated for the sum of absolute coordinate differences. -/
theorem nonpower_l1_limit {n : ℕ} [NeZero n] {w : Fin n → Bool} (hw : NonPower w)
    (F : UnitRanks → ℝ) (hb : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hc : ∀ (u : ℕ → UnitRanks) (x : UnitRanks),
      Tendsto (fun j => rankDistance (u j).val x.val) atTop (𝓝 0) →
      Tendsto (fun j => F (u j)) atTop (𝓝 (F x))) :
    Tendsto (fun N => ∫ x, F x ∂(wordUnitLaw w N : Measure UnitRanks))
      atTop (𝓝 (∫ x, F x ∂(stickUnitLaw : Measure UnitRanks))) := by
  have hf : Continuous F := continuous_iff_seqContinuous.mpr fun {u x} h =>
    hc u x (rankDistance_limit h)
  obtain ⟨C,hC⟩ := hb
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (unit_rank_convergence hw)
    (BoundedContinuousFunction.ofNormedAddCommGroup F hf C (fun x => by
      rw [Real.norm_eq_abs]; exact hC x))


end
end FerayNonpower
