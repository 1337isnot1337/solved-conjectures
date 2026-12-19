import Conjectures.JointWordResidueTest
import Mathlib.Data.ZMod.Basic

/-! Asymptotic independence of directed distance and its residue on
a uniformly chosen split. Translate the residue by one and move the
fraction by one mesh step. Only two boundary terms remain. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

theorem offset_step (f : ℕ → ℝ) (n : ℕ) :
    offsetMean n (fun k => f (k+1)) - offsetMean n f = (f n - f 0) / n := by
  have h := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
  rw [offsetMean,offsetMean,← sub_div]
  exact congrArg (fun x : ℝ => x / n) (by linarith)

theorem offset_le (n : ℕ) (hn : 0 < n) (f g : ℕ → ℝ) {ε : ℝ}
    (h : ∀ k < n, |f k - g k| ≤ ε) : |offsetMean n f - offsetMean n g| ≤ ε := by
  rw [offsetMean,offsetMean,← sub_div,← Finset.sum_sub_distrib,abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ)),div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k hk => h k (mem_range.mp hk))).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

def mesh (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ)+1)

theorem mesh_mem {n k : ℕ} (hk : k ≤ n+1) : mesh n k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mesh
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast hk

theorem mesh_gap (n k : ℕ) : dist (mesh n k) (mesh n (k+1)) = 1 / ((n : ℝ)+1) := by
  rw [dist_comm,Real.dist_eq,mesh,mesh,← sub_div,Nat.cast_succ,add_sub_cancel_left,
    abs_of_pos (by positivity)]

def markedGrid (F : ZMod m → ℝ → ℝ) (b : ZMod m) (n : ℕ) :=
  offsetMean (n+1) (fun k => F (k+b) (mesh n k))

theorem common_mesh (F : ZMod m → ℝ → ℝ) (hc : ∀ a, Continuous (F a)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a k, k < n+1 →
      |F a (mesh n k) - F a (mesh n (k+1))| ≤ ε := by
  rw [Filter.eventually_all]
  intro a
  obtain ⟨δ,hd,hs⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((hc a).continuousOn (s := Set.Icc (0 : ℝ) 1))) ε he
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hz.eventually (gt_mem_nhds hd)] with n hn k hk
  rw [← Real.dist_eq]
  exact (hs _ (mesh_mem hk.le) _ (mesh_mem hk) (by rwa [mesh_gap])).le

theorem grid_boundary (F : ZMod m → ℝ → ℝ) (b : ZMod m) :
    Tendsto (fun n : ℕ => (F ((↑(n+1 : ℕ) : ZMod m)+b) 1 - F b 0) / ((n : ℝ)+1))
      atTop (𝓝 0) := by
  let M := ∑ j : ZMod m, |F j 1 - F b 0|
  have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
  rw [mul_zero] at hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
  rw [mul_one_div] at hn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hn
  exact single_le_sum (f := fun j => |F j 1 - F b 0|) (fun _ _ => abs_nonneg _) (mem_univ _)

theorem step_mesh (F : ZMod m → ℝ → ℝ) (hc : ∀ a, Continuous (F a)) (b : ZMod m) :
    Tendsto (fun n => markedGrid F (b+1) n - markedGrid F b n) atTop (𝓝 0) := by
  let g := fun n k => F (↑k + b) (mesh n k)
  let s := fun n => offsetMean (n+1) (fun k => g n (k+1))
  have he : Tendsto (fun n => s n - markedGrid F b n) atTop (𝓝 0) := by
    refine (grid_boundary F b).congr fun n => ?_
    change _ = offsetMean (n+1) (fun k => g n (k+1)) - offsetMean (n+1) (g n)
    rw [offset_step]
    have h1 : mesh n (n+1) = 1 := by
      rw [mesh,Nat.cast_succ,div_self (by positivity)]
    have h0 : mesh n 0 = 0 := by simp only [mesh,Nat.cast_zero,zero_div]
    simp only [g,h1,h0,Nat.cast_zero,zero_add,Nat.cast_succ]
  have ha : Tendsto (fun n => markedGrid F (b+1) n - s n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [common_mesh F hc (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt (offset_le _ (Nat.succ_pos _) _ _ ?_) (half_lt_self hε)
    intro k hk
    have hk' : (↑(k+1 : ℕ) : ZMod m) + b = k + (b + 1) := by
      rw [Nat.cast_succ,add_assoc,add_comm (1 : ZMod m)]
    simp only [g,hk']
    exact hn _ k hk
  simpa only [sub_add_sub_cancel,zero_add] using ha.add he

theorem translate_mesh (F : ZMod m → ℝ → ℝ) (hc : ∀ a, Continuous (F a)) (b : ZMod m) :
    Tendsto (fun n => markedGrid F b n - markedGrid F 0 n) atTop (𝓝 0) := by
  suffices h : ∀ k : ℕ, Tendsto (fun n => markedGrid F (k : ZMod m) n - markedGrid F 0 n)
      atTop (𝓝 0) by simpa only [ZMod.natCast_zmod_val] using h b.val
  intro k
  induction k with
  | zero => simp only [Nat.cast_zero,sub_self]; exact tendsto_const_nhds
  | succ k ih =>
    simpa only [Nat.cast_succ,sub_add_sub_cancel,zero_add] using
      (step_mesh F hc (k : ZMod m)).add ih

end
end FerayNonpower.Joint
