import Conjectures.NonpowerWordEditBounds

/-! Continuity and range bounds for the two ranked moves. Only distinct
ranks can be merged. A split uses a fraction in the closed unit interval. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {i j : ℕ} {a u : ℝ}

theorem insert_cube (h : x ∈ rankCube) (ha : a ≤ 1) : rankInsert a x ∈ rankCube := by
  intro k
  refine ⟨insert_nonneg (fun r => (h r).1) a k,?_⟩
  cases k with
  | zero => exact max_le (h 0).2 ha
  | succ k => exact max_le (h (k+1)).2 ((min_le_left _ _).trans ha)

theorem merge_cube (h : subPartition x) (hij : i ≠ j) : rankMerge i j x ∈ rankCube := by
  refine insert_cube (fun _ => subPartition_cube h _) ?_
  rw [← sum_pair hij]
  have hs := subPartition_sum h
  exact (hs.1.sum_le_tsum _ (fun k _ => h.1 k)).trans hs.2.1

theorem split_cube (h : subPartition x) (i : ℕ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    rankSplit i x u ∈ rankCube := by
  have hc := subPartition_cube h
  refine insert_cube (insert_cube (fun _ => hc _) ?_) ?_
  · exact (sub_le_self _ (mul_nonneg hu.1 (h.1 i))).trans (hc i).2
  · exact (mul_le_of_le_one_left (h.1 i) hu.2).trans (hc i).2

theorem split_close (x : ℕ → ℝ) (i : ℕ) (u v : ℝ) :
    ∀ k, |rankSplit i x u k - rankSplit i x v k| ≤ |u * x i - v * x i| := by
  have hb : |x i - u * x i - (x i - v * x i)| ≤ |u * x i - v * x i| := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact insert_close (insert_close (fun _ => by rw [sub_self,abs_zero]; exact abs_nonneg _) hb)
    le_rfl

variable {T : Type*} [TopologicalSpace T] {f : T → ℕ → ℝ} {g : T → ℝ}

theorem continuous_delete (hf : Continuous f) (i : ℕ) :
    Continuous (fun t => rankDelete i (f t)) :=
  continuous_pi fun _ => (continuous_apply _).comp hf

theorem continuous_insert (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => rankInsert (g t) (f t)) := by
  refine continuous_pi ?_
  rintro (_|k)
  · exact ((continuous_apply 0).comp hf).max hg
  exact ((continuous_apply (k+1)).comp hf).max (hg.min ((continuous_apply k).comp hf))

theorem continuous_merge (i j : ℕ) : Continuous (rankMerge i j) :=
  continuous_insert (continuous_delete (continuous_delete continuous_id (max i j)) (min i j))
    ((continuous_apply i).add (continuous_apply j))

theorem continuous_split (hf : Continuous f) (hg : Continuous g) (i : ℕ) :
    Continuous (fun t => rankSplit i (f t) (g t)) := by
  have hi := (continuous_apply i).comp hf
  exact continuous_insert (continuous_insert (continuous_delete hf i) (hi.sub (hg.mul hi)))
    (hg.mul hi)

end
end FerayNonpower
