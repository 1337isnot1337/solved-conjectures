import Conjectures.JointWordMesh

/-! A uniform directed offset, normalized by the cycle length, converges
jointly with its residue to independent continuous and discrete uniforms. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

theorem mesh_integral (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => offsetMean (n+1) fun k => f (mesh n k)) atTop
      (𝓝 (∫ u, f u ∂unitUniform)) := by
  have hi : Integrable f unitUniform := hf.integrableOn_Icc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hd,hs⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Set.Icc (0 : ℝ) 1))) _ (half_pos hε)
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hz.eventually (gt_mem_nhds hd)] with n hn
  let g := fun k => f (mesh n k)
  rw [Real.dist_eq,← (bin_integral n g).2]
  refine lt_of_le_of_lt (integral_diff_bound (bin_integral n g).1 hi ?_) (half_lt_self hε)
  intro u hu
  obtain ⟨d,hk,he,hl,hh⟩ := bin_value n g hu
  rw [he]
  have hδ : dist (mesh n d) u < δ := by
    rw [Real.dist_eq,mesh,div_sub' (by positivity : (n : ℝ)+1 ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
    rw [Nat.cast_succ] at hl hh
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hn
    exact abs_le.mpr (by constructor <;> linarith only [hl,hh])
  exact (show |f (mesh n d) - f u| < ε/2 by
    rw [← Real.dist_eq]
    exact hs _ (mesh_mem hk.le) _ (Set.Ico_subset_Icc_self hu) hδ).le

variable {m : ℕ} [NeZero m]

theorem average_mesh (F : ZMod m → ℝ → ℝ) (n : ℕ) :
    uniformMean (fun b => markedGrid F b n) =
      offsetMean (n+1) fun k => uniformMean fun b => F b (mesh n k) := by
  have he (k : ℕ) :
      uniformMean (fun b : ZMod m => F (k + b) (mesh n k)) =
        uniformMean (fun b => F b (mesh n k)) :=
    mean_equiv (Equiv.addLeft (k : ZMod m)) (fun b => F b (mesh n k))
  simp_rw [← he]
  simp only [markedGrid,offsetMean,uniformMean,← Finset.sum_div]
  rw [sum_comm,div_right_comm]

theorem marked_mesh_limit (F : ZMod m → ℝ → ℝ) (hc : ∀ a, Continuous (F a)) :
    Tendsto (markedGrid F 0) atTop (𝓝 (∫ u, (uniformMean fun b => F b u) ∂unitUniform)) := by
  have hμ : Continuous (fun u => uniformMean fun b => F b u) :=
    (continuous_finsetSum _ fun b _ => hc b).div_const _
  have ha := mesh_integral _ hμ
  simp_rw [← average_mesh F] at ha
  have hv := tendsto_finsetSum univ fun b _ => translate_mesh F hc b
  have hh := hv.div_const (Fintype.card (ZMod m) : ℝ)
  simp only [sum_const_zero,zero_div] at hh
  have he : Tendsto (fun n => uniformMean (fun b => markedGrid F b n) - markedGrid F 0 n)
      atTop (𝓝 0) := by
    refine hh.congr fun n => ?_
    change uniformMean (fun b => markedGrid F b n - markedGrid F 0 n) = _
    rw [mean_sub,mean_const]
  simpa only [sub_sub_cancel,sub_zero] using ha.sub he

end
end FerayNonpower.Joint
