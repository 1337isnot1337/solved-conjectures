-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeCKSMacdonald.Proof_all_rectangular_translates.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeCKSMacdonald

open Prove2MeCKSMacdonald

open scoped BigOperators

namespace Prove2MeCKSMacdonald.Proof_all_rectangular_translates

noncomputable def ms (a b c : ℕ) : Vars 3 → ℝ := fun x =>
  (x 0^a*x 1^b*x 2^c + x 0^a*x 2^b*x 1^c + x 1^a*x 0^b*x 2^c + x 1^a*x 2^b*x 0^c
    + x 2^a*x 0^b*x 1^c + x 2^a*x 1^b*x 0^c)/6

noncomputable def Lf (f : Vars 3 → ℝ) : ℝ :=
  (-619/1200)*f ![5,2,2] + (827/300)*f ![5,4,4] + (-20519/21504)*f ![4,4,2]
  + (-77737/6)*f ![1,1,1] + (49/6)*f ![4,2,2] + (-1059/350)*f ![5,3,3] + (1/3)*f ![5,4,2]

def halfL : Submodule NNReal (Vars 3 → ℝ) where
  carrier := {f | 0 ≤ Lf f}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Lf, Pi.add_apply] at *
    linarith
  zero_mem' := by simp [Lf]
  smul_mem' := by
    intro c f hf
    have : Lf (c • f) = c * Lf f := by simp only [Lf, Pi.smul_apply, NNReal.smul_def, smul_eq_mul]; ring
    simp only [Set.mem_setOf_eq] at *
    rw [this]; exact mul_nonneg c.2 hf

lemma cone_smul (S : Submodule NNReal (Vars 3 → ℝ)) {f : Vars 3 → ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : f ∈ S) :
    c • f ∈ S := S.smul_mem ⟨c, hc⟩ hf

def coneV : ℕ → Submodule NNReal (Vars 3 → ℝ)
  | 0 => Submodule.span NNReal {1}
  | 1 => Submodule.span NNReal {(ms 1 0 0)}
  | 2 => Submodule.span NNReal {(ms 2 0 0 - ms 1 1 0), (ms 1 1 0)}
  | 3 => Submodule.span NNReal {(ms 3 0 0 - ms 2 1 0), (ms 2 1 0 - ms 1 1 1), (ms 1 1 1)}
  | 4 => Submodule.span NNReal {(ms 3 1 0 - ms 2 2 0), (ms 2 2 0 - ms 2 1 1), (ms 2 1 1), ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0))}
  | 5 => Submodule.span NNReal {(ms 4 1 0 - ms 3 2 0), (ms 3 2 0 - ms 3 1 1), (ms 3 1 1 - ms 2 2 1), (ms 2 2 1), ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)), ((ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1))}
  | 6 => halfL
  | _ => ⊤

lemma cone_mul_aux (S T : Set (Vars 3 → ℝ)) (P : Submodule NNReal (Vars 3 → ℝ))
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ P) :
    ∀ a ∈ Submodule.span NNReal S, ∀ b ∈ Submodule.span NNReal T, a * b ∈ P := by
  rw [← Submodule.mul_le, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

lemma cone_1_1 : ∀ a ∈ coneV 1, ∀ b ∈ coneV 1, a * b ∈ coneV 2 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  subst ha; subst hb
  · exact (by
    have h : (ms 1 0 0) * (ms 1 0 0) = (1/3:ℝ) • (ms 2 0 0 - ms 1 1 0) + (1:ℝ) • (ms 1 1 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))

lemma cone_1_2 : ∀ a ∈ coneV 1, ∀ b ∈ coneV 2, a * b ∈ coneV 3 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl <;> rcases hb with rfl|rfl
  · exact (by
    have h : (ms 1 0 0) * (ms 2 0 0 - ms 1 1 0) = (1/3:ℝ) • (ms 3 0 0 - ms 2 1 0) + (1/3:ℝ) • (ms 2 1 0 - ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * (ms 1 1 0) = (2/3:ℝ) • (ms 2 1 0 - ms 1 1 1) + (1:ℝ) • (ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))

lemma cone_1_3 : ∀ a ∈ coneV 1, ∀ b ∈ coneV 3, a * b ∈ coneV 4 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl <;> rcases hb with rfl|rfl|rfl
  · exact (by
    have h : (ms 1 0 0) * (ms 3 0 0 - ms 2 1 0) = (5/3:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1/3:ℝ) • (ms 2 2 0 - ms 2 1 1) + (1:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * (ms 2 1 0 - ms 1 1 1) = (1/3:ℝ) • (ms 3 1 0 - ms 2 2 0) + (2/3:ℝ) • (ms 2 2 0 - ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * (ms 1 1 1) = (1:ℝ) • (ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))

lemma cone_1_4 : ∀ a ∈ coneV 1, ∀ b ∈ coneV 4, a * b ∈ coneV 5 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl <;> rcases hb with rfl|rfl|rfl|rfl
  · exact (by
    have h : (ms 1 0 0) * (ms 3 1 0 - ms 2 2 0) = (1/3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1/3:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * (ms 2 2 0 - ms 2 1 1) = (2/3:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1/3:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * (ms 2 1 1) = (1/3:ℝ) • (ms 3 1 1 - ms 2 2 1) + (1:ℝ) • (ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 0 0) * ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) = (1/3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) + (1/3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))

lemma cone_1_5 : ∀ a ∈ coneV 1, ∀ b ∈ coneV 5, a * b ∈ coneV 6 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num

lemma cone_2_2 : ∀ a ∈ coneV 2, ∀ b ∈ coneV 2, a * b ∈ coneV 4 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (by
    have h : (ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0) = (1:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
  · exact (by
    have h : (ms 2 0 0 - ms 1 1 0) * (ms 1 1 0) = (2/3:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1/3:ℝ) • (ms 2 2 0 - ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 1 0) * (ms 2 0 0 - ms 1 1 0) = (2/3:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1/3:ℝ) • (ms 2 2 0 - ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 1 0) * (ms 1 1 0) = (1/3:ℝ) • (ms 2 2 0 - ms 2 1 1) + (1:ℝ) • (ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))

lemma cone_2_3 : ∀ a ∈ coneV 2, ∀ b ∈ coneV 3, a * b ∈ coneV 5 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact (by
    have h : (ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0) = (1:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
  · exact (by
    have h : (ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1) = (1:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
  · exact (by
    have h : (ms 2 0 0 - ms 1 1 0) * (ms 1 1 1) = (1:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
  · exact (by
    have h : (ms 1 1 0) * (ms 3 0 0 - ms 2 1 0) = (2/3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1/3:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1/3:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 1 0) * (ms 2 1 0 - ms 1 1 1) = (1/3:ℝ) • (ms 3 2 0 - ms 3 1 1) + (2/3:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
  · exact (by
    have h : (ms 1 1 0) * (ms 1 1 1) = (1:ℝ) • (ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))

lemma cone_2_4 : ∀ a ∈ coneV 2, ∀ b ∈ coneV 4, a * b ∈ coneV 6 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num

lemma cone_3_3 : ∀ a ∈ coneV 3, ∀ b ∈ coneV 3, a * b ∈ coneV 6 := by
  apply cone_mul_aux
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num
  · show 0 ≤ Lf _
    simp [Lf, ms]; try norm_num

lemma coneM_100 : ms 1 0 0 ∈ coneV 1 := by
  exact (by
    have h : ms 1 0 0 = (1:ℝ) • (ms 1 0 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_200 : ms 2 0 0 ∈ coneV 2 := by
  exact (by
    have h : ms 2 0 0 = (1:ℝ) • (ms 2 0 0 - ms 1 1 0) + (1:ℝ) • (ms 1 1 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_200_110 : ms 2 0 0 - ms 1 1 0 ∈ coneV 2 := by
  exact (by
    have h : ms 2 0 0 - ms 1 1 0 = (1:ℝ) • (ms 2 0 0 - ms 1 1 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_110 : ms 1 1 0 ∈ coneV 2 := by
  exact (by
    have h : ms 1 1 0 = (1:ℝ) • (ms 1 1 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_300 : ms 3 0 0 ∈ coneV 3 := by
  exact (by
    have h : ms 3 0 0 = (1:ℝ) • (ms 3 0 0 - ms 2 1 0) + (1:ℝ) • (ms 2 1 0 - ms 1 1 1) + (1:ℝ) • (ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_300_210 : ms 3 0 0 - ms 2 1 0 ∈ coneV 3 := by
  exact (by
    have h : ms 3 0 0 - ms 2 1 0 = (1:ℝ) • (ms 3 0 0 - ms 2 1 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneD_300_111 : ms 3 0 0 - ms 1 1 1 ∈ coneV 3 := by
  exact (by
    have h : ms 3 0 0 - ms 1 1 1 = (1:ℝ) • (ms 3 0 0 - ms 2 1 0) + (1:ℝ) • (ms 2 1 0 - ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_210 : ms 2 1 0 ∈ coneV 3 := by
  exact (by
    have h : ms 2 1 0 = (1:ℝ) • (ms 2 1 0 - ms 1 1 1) + (1:ℝ) • (ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_210_111 : ms 2 1 0 - ms 1 1 1 ∈ coneV 3 := by
  exact (by
    have h : ms 2 1 0 - ms 1 1 1 = (1:ℝ) • (ms 2 1 0 - ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_111 : ms 1 1 1 ∈ coneV 3 := by
  exact (by
    have h : ms 1 1 1 = (1:ℝ) • (ms 1 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_400 : ms 4 0 0 ∈ coneV 4 := by
  exact (by
    have h : ms 4 0 0 = (4:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1:ℝ) • (ms 2 2 0 - ms 2 1 1) + (1:ℝ) • (ms 2 1 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_400_310 : ms 4 0 0 - ms 3 1 0 ∈ coneV 4 := by
  exact (by
    have h : ms 4 0 0 - ms 3 1 0 = (3:ℝ) • (ms 3 1 0 - ms 2 2 0) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_400_220 : ms 4 0 0 - ms 2 2 0 ∈ coneV 4 := by
  exact (by
    have h : ms 4 0 0 - ms 2 2 0 = (4:ℝ) • (ms 3 1 0 - ms 2 2 0) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_400_211 : ms 4 0 0 - ms 2 1 1 ∈ coneV 4 := by
  exact (by
    have h : ms 4 0 0 - ms 2 1 1 = (4:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1:ℝ) • (ms 2 2 0 - ms 2 1 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 0 0 - ms 1 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_310 : ms 3 1 0 ∈ coneV 4 := by
  exact (by
    have h : ms 3 1 0 = (1:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1:ℝ) • (ms 2 2 0 - ms 2 1 1) + (1:ℝ) • (ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_310_220 : ms 3 1 0 - ms 2 2 0 ∈ coneV 4 := by
  exact (by
    have h : ms 3 1 0 - ms 2 2 0 = (1:ℝ) • (ms 3 1 0 - ms 2 2 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneD_310_211 : ms 3 1 0 - ms 2 1 1 ∈ coneV 4 := by
  exact (by
    have h : ms 3 1 0 - ms 2 1 1 = (1:ℝ) • (ms 3 1 0 - ms 2 2 0) + (1:ℝ) • (ms 2 2 0 - ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_220 : ms 2 2 0 ∈ coneV 4 := by
  exact (by
    have h : ms 2 2 0 = (1:ℝ) • (ms 2 2 0 - ms 2 1 1) + (1:ℝ) • (ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_220_211 : ms 2 2 0 - ms 2 1 1 ∈ coneV 4 := by
  exact (by
    have h : ms 2 2 0 - ms 2 1 1 = (1:ℝ) • (ms 2 2 0 - ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_211 : ms 2 1 1 ∈ coneV 4 := by
  exact (by
    have h : ms 2 1 1 = (1:ℝ) • (ms 2 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_500 : ms 5 0 0 ∈ coneV 5 := by
  exact (by
    have h : ms 5 0 0 = (3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1:ℝ) • (ms 3 1 1 - ms 2 2 1) + (1:ℝ) • (ms 2 2 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_500_410 : ms 5 0 0 - ms 4 1 0 ∈ coneV 5 := by
  exact (by
    have h : ms 5 0 0 - ms 4 1 0 = (2:ℝ) • (ms 4 1 0 - ms 3 2 0) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_500_320 : ms 5 0 0 - ms 3 2 0 ∈ coneV 5 := by
  exact (by
    have h : ms 5 0 0 - ms 3 2 0 = (3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_500_311 : ms 5 0 0 - ms 3 1 1 ∈ coneV 5 := by
  exact (by
    have h : ms 5 0 0 - ms 3 1 1 = (3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1:ℝ) • (ms 3 2 0 - ms 3 1 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_500_221 : ms 5 0 0 - ms 2 2 1 ∈ coneV 5 := by
  exact (by
    have h : ms 5 0 0 - ms 2 2 1 = (3:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1:ℝ) • (ms 3 1 1 - ms 2 2 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 3 0 0 - ms 2 1 0)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_410 : ms 4 1 0 ∈ coneV 5 := by
  exact (by
    have h : ms 4 1 0 = (4:ℝ) • (ms 3 1 1 - ms 2 2 1) + (1:ℝ) • (ms 2 2 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_410_320 : ms 4 1 0 - ms 3 2 0 ∈ coneV 5 := by
  exact (by
    have h : ms 4 1 0 - ms 3 2 0 = (1:ℝ) • (ms 4 1 0 - ms 3 2 0) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneD_410_311 : ms 4 1 0 - ms 3 1 1 ∈ coneV 5 := by
  exact (by
    have h : ms 4 1 0 - ms 3 1 1 = (1:ℝ) • (ms 4 1 0 - ms 3 2 0) + (1:ℝ) • (ms 3 2 0 - ms 3 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_410_221 : ms 4 1 0 - ms 2 2 1 ∈ coneV 5 := by
  exact (by
    have h : ms 4 1 0 - ms 2 2 1 = (4:ℝ) • (ms 3 1 1 - ms 2 2 1) + (3:ℝ) • ((ms 2 0 0 - ms 1 1 0) * (ms 2 1 0 - ms 1 1 1)) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_320 : ms 3 2 0 ∈ coneV 5 := by
  exact (by
    have h : ms 3 2 0 = (1:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1:ℝ) • (ms 3 1 1 - ms 2 2 1) + (1:ℝ) • (ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_320_311 : ms 3 2 0 - ms 3 1 1 ∈ coneV 5 := by
  exact (by
    have h : ms 3 2 0 - ms 3 1 1 = (1:ℝ) • (ms 3 2 0 - ms 3 1 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneD_320_221 : ms 3 2 0 - ms 2 2 1 ∈ coneV 5 := by
  exact (by
    have h : ms 3 2 0 - ms 2 2 1 = (1:ℝ) • (ms 3 2 0 - ms 3 1 1) + (1:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneM_311 : ms 3 1 1 ∈ coneV 5 := by
  exact (by
    have h : ms 3 1 1 = (1:ℝ) • (ms 3 1 1 - ms 2 2 1) + (1:ℝ) • (ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact add_mem (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))) (cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp))))
lemma coneD_311_221 : ms 3 1 1 - ms 2 2 1 ∈ coneV 5 := by
  exact (by
    have h : ms 3 1 1 - ms 2 2 1 = (1:ℝ) • (ms 3 1 1 - ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_221 : ms 2 2 1 ∈ coneV 5 := by
  exact (by
    have h : ms 2 2 1 = (1:ℝ) • (ms 2 2 1) := by
      funext x; simp [ms]; try ring
    rw [h]; exact cone_smul _ _ (by norm_num) (Submodule.subset_span (by simp)))
lemma coneM_600 : ms 6 0 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_510 : ms 6 0 0 - ms 5 1 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_420 : ms 6 0 0 - ms 4 2 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_411 : ms 6 0 0 - ms 4 1 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_330 : ms 6 0 0 - ms 3 3 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_321 : ms 6 0 0 - ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_600_222 : ms 6 0 0 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_510 : ms 5 1 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_510_420 : ms 5 1 0 - ms 4 2 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_510_411 : ms 5 1 0 - ms 4 1 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_510_330 : ms 5 1 0 - ms 3 3 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_510_321 : ms 5 1 0 - ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_510_222 : ms 5 1 0 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_420 : ms 4 2 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_420_411 : ms 4 2 0 - ms 4 1 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_420_330 : ms 4 2 0 - ms 3 3 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_420_321 : ms 4 2 0 - ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_420_222 : ms 4 2 0 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_411 : ms 4 1 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_411_321 : ms 4 1 1 - ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_411_222 : ms 4 1 1 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_330 : ms 3 3 0 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_330_321 : ms 3 3 0 - ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_330_222 : ms 3 3 0 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_321 : ms 3 2 1 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneD_321_222 : ms 3 2 1 - ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num
lemma coneM_222 : ms 2 2 2 ∈ coneV 6 := by
  show 0 ≤ Lf _
  simp [Lf, ms]; try norm_num

lemma coneV_top (n : ℕ) (h : 7 ≤ n) : coneV n = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

lemma coneV_mul_le (a b : ℕ) (hab : a ≤ b) : ∀ f ∈ coneV a, ∀ g ∈ coneV b, f * g ∈ coneV (a+b) := by
  by_cases h7 : 7 ≤ a + b
  · intro f _ g _; rw [coneV_top _ h7]; trivial
  by_cases h0 : a = 0
  · subst h0
    intro f hf g hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [zero_add, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ hg
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> first | omega | (interval_cases b <;> first | omega | exact cone_1_1 | exact cone_1_2 | exact cone_1_3 | exact cone_1_4 | exact cone_1_5 | exact cone_2_2 | exact cone_2_3 | exact cone_2_4 | exact cone_3_3)

lemma coneV_mul (a b : ℕ) (f g : Vars 3 → ℝ) (hf : f ∈ coneV a) (hg : g ∈ coneV b) : f * g ∈ coneV (a+b) := by
  rcases le_total a b with h | h
  · exact coneV_mul_le a b h f hf g hg
  · rw [mul_comm, add_comm]; exact coneV_mul_le b a h g hg f hf

def e3 (x : Vars 3) : ℝ := x 0*x 1*x 2

def HH (e : ℕ) (f : Vars 3 → ℝ) : Prop :=
  Continuous f ∧ (∀ (u : ℝ) x, f (fun i => u * x i) = u^e * f x) ∧ (f = 0 ∨ 0 < f ![1,2,0]) ∧ f ∈ coneV e

lemma HH_zero (e : ℕ) : HH e 0 := ⟨continuous_const, by simp, Or.inl rfl, Submodule.zero_mem _⟩

lemma HH_add {e : ℕ} {f g : Vars 3 → ℝ} (hf : HH e f) (hg : HH e g) : HH e (f+g) := by
  obtain ⟨a1, a2, a3, a4⟩ := hf
  obtain ⟨b1, b2, b3, b4⟩ := hg
  refine ⟨a1.add b1, ?_, ?_, Submodule.add_mem _ a4 b4⟩
  · intro u x; simp only [Pi.add_apply, a2, b2]; ring
  · rcases a3 with rfl | a3
    · simpa using b3
    · rcases b3 with rfl | b3
      · right; simpa using a3
      · right; simp only [Pi.add_apply]; linarith

lemma HH_mul {d e : ℕ} {f g : Vars 3 → ℝ} (hf : HH d f) (hg : HH e g) : HH (d+e) (f*g) := by
  obtain ⟨a1, a2, a3, a4⟩ := hf
  obtain ⟨b1, b2, b3, b4⟩ := hg
  refine ⟨a1.mul b1, ?_, ?_, coneV_mul _ _ _ _ a4 b4⟩
  · intro u x; simp only [Pi.mul_apply, a2, b2]; ring
  · rcases a3 with rfl | a3
    · left; simp
    · rcases b3 with rfl | b3
      · left; simp
      · right; simp only [Pi.mul_apply]; positivity

lemma ms_cont (a b c : ℕ) : Continuous (ms a b c) := by unfold ms; fun_prop

lemma ms_hom (a b c : ℕ) (u : ℝ) (x : Vars 3) : ms a b c (fun i => u * x i) = u^(a+b+c) * ms a b c x := by
  simp only [ms, mul_pow]; ring

lemma ms_000 : ms 0 0 0 = 1 := by funext x; simp [ms]; norm_num

lemma coneM_all (a b : ℕ) (h : b ≤ a) : ms a b 0 ∈ coneV (a+b) := by
  by_cases h7 : 7 ≤ a + b
  · rw [coneV_top _ h7]; trivial
  have h1 : a ≤ 6 := by omega
  have h2 : b ≤ 3 := by omega
  interval_cases b <;> interval_cases a <;> first | omega | exact coneM_100 | exact coneM_200 | exact coneM_110 | exact coneM_300 | exact coneM_210 | exact coneM_400 | exact coneM_310 | exact coneM_220 | exact coneM_500 | exact coneM_410 | exact coneM_320 | exact coneM_600 | exact coneM_510 | exact coneM_420 | exact coneM_330 | (rw [ms_000]; exact Submodule.subset_span rfl)

lemma ms_pos0 (a b : ℕ) : 0 < ms a b 0 ![1,2,0] := by
  have h1 : (0:ℝ) ≤ 0^b := by positivity
  have h2 : (0:ℝ) ≤ 0^a := by positivity
  simp [ms]; positivity

lemma HH_ms (a b : ℕ) (h : b ≤ a) : HH (a+b) (ms a b 0) :=
  ⟨ms_cont _ _ _, fun u x => by rw [ms_hom, add_zero], Or.inr (ms_pos0 a b), coneM_all a b h⟩

lemma HH_D (a b a' b' c' : ℕ) (h : b ≤ a) (h' : b' ≤ a') (h'' : c' ≤ b') (hs : a+b = a'+b'+c') (ha : a' ≤ a) :
    HH (a+b) (ms a b 0 - ms a' b' c') := by
  by_cases he : a = a' ∧ c' = 0
  · obtain ⟨rfl, rfl⟩ := he
    obtain rfl : b = b' := by omega
    rw [sub_self]; exact HH_zero _
  refine ⟨(ms_cont _ _ _).sub (ms_cont _ _ _), ?_, Or.inr ?_, ?_⟩
  · intro u x; simp only [Pi.sub_apply, ms_hom, ← hs, add_zero]; ring
  · by_cases hc : c' = 0
    · subst hc
      have h1 : a' < a := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
      obtain ⟨j, rfl⟩ : ∃ j, b' = b + j + 1 := ⟨b' - b - 1, by omega⟩
      have hj : j = k := by omega
      subst hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h'
      have h2 : (0:ℝ) ≤ 0^b := by positivity
      have h3 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
      have h4 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      have h5 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have key : (2:ℝ)^(b+j+1) + 2^(b+j+1+i) < 2^(b+j+1+i+j+1) + 2^b := by
        have e : (2:ℝ)^(b+j+1+i+j+1) + 2^b - (2:ℝ)^(b+j+1) - 2^(b+j+1+i) = 2^b * ((2*2^j-1)*(2^i*2^j*2-1)) := by ring
        have : 0 < (2:ℝ)^b * ((2*2^j-1)*(2^i*2^j*2-1)) := by
          apply mul_pos (by positivity)
          apply mul_pos (by linarith)
          nlinarith [mul_le_mul h4 h5 (by norm_num) (by positivity)]
        linarith
      simp [ms]
      have h6 : (0:ℝ) ≤ 0^b * 2^(b+j+1+i+j+1) := by positivity
      nlinarith
    · have h1 : ms a' b' c' ![1,2,0] = 0 := by
        have hb : b' ≠ 0 := by omega
        have ha' : a' ≠ 0 := by omega
        simp [ms, hc, hb, ha']
      simp only [Pi.sub_apply, h1, sub_zero]
      exact ms_pos0 a b
  · by_cases h7 : 7 ≤ a + b
    · rw [coneV_top _ h7]; trivial
    have h1 : a ≤ 6 := by omega
    have h2 : b ≤ 3 := by omega
    have h3 : c' ≤ 2 := by omega
    have h4 : b' ≤ 3 := by omega
    interval_cases c' <;> interval_cases b' <;> first | omega | (interval_cases b <;> interval_cases a <;> first | omega | (
      first
      | (obtain rfl : a' = 1 := by omega
         first | exact coneD_200_110 | exact coneD_300_111 | exact coneD_210_111)
      | (obtain rfl : a' = 2 := by omega
         first | exact coneD_300_210 | exact coneD_400_220 | exact coneD_310_220 | exact coneD_400_211 | exact coneD_310_211 | exact coneD_220_211 | exact coneD_500_221 | exact coneD_410_221 | exact coneD_320_221 | exact coneD_600_222 | exact coneD_510_222 | exact coneD_420_222 | exact coneD_330_222)
      | (obtain rfl : a' = 3 := by omega
         first | exact coneD_400_310 | exact coneD_500_320 | exact coneD_410_320 | exact coneD_500_311 | exact coneD_410_311 | exact coneD_320_311 | exact coneD_600_330 | exact coneD_510_330 | exact coneD_420_330 | exact coneD_600_321 | exact coneD_510_321 | exact coneD_420_321 | exact coneD_330_321)
      | (obtain rfl : a' = 4 := by omega
         first | exact coneD_500_410 | exact coneD_600_420 | exact coneD_510_420 | exact coneD_600_411 | exact coneD_510_411 | exact coneD_420_411)
      | (obtain rfl : a' = 5 := by omega
         exact coneD_600_510)))

lemma ms_shift (a b c k : ℕ) (x : Vars 3) : ms (a+k) (b+k) (c+k) x = e3 x^k * ms a b c x := by
  simp only [ms, e3, mul_pow]; ring

lemma sum_orders {n : ℕ} (p : Part) : ∃ K : ℝ, 0 < K ∧ ∀ x : Vars n,
    ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i)^(p.getD (σ i).val 0) = K * monomial p x := by
  classical
  let g : Equiv.Perm (Fin n) → (Fin n → ℕ) := fun σ i => p.getD (σ i).val 0
  refine ⟨((Finset.univ.filter (fun σ => g σ = g 1)).card : ℝ), ?_, ?_⟩
  · have : 0 < (Finset.univ.filter (fun σ => g σ = g 1)).card := Finset.card_pos.2 ⟨1, by simp⟩
    exact_mod_cast this
  · intro x
    have h := Finset.sum_comp (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun a : Fin n → ℕ => ∏ i, (x i)^(a i)) g
    have h2 : ∀ b ∈ Finset.univ.image g, (Finset.univ.filter (fun σ => g σ = b)).card = (Finset.univ.filter (fun σ => g σ = g 1)).card := by
      intro b hb
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 hb
      apply Finset.card_bij (fun σ _ => σ * τ⁻¹)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        funext i
        have := congrFun hσ (τ⁻¹ i)
        simpa [g] using this
      · intro a _ b _ hab; exact mul_right_cancel hab
      · intro σ hσ
        refine ⟨σ * τ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        funext i
        have := congrFun hσ (τ i)
        simpa [g] using this
    change ∑ σ, ∏ i, (x i)^(g σ i) = _
    rw [h, Finset.sum_congr rfl (fun b hb => by rw [h2 b hb]), ← Finset.smul_sum, nsmul_eq_mul]
    unfold monomial
    congr 1

lemma mono_ms (p : Part) : ∃ K : ℝ, 0 < K ∧ ∀ x : Vars 3,
    6 * ms (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) x = K * monomial p x := by
  obtain ⟨K, hK, h⟩ := sum_orders (n := 3) p
  refine ⟨K, hK, fun x => ?_⟩
  rw [← h x]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have e : ∀ σ : Equiv.Perm (Fin 3), ∀ i, (σ i).val = (σ i).val := fun _ _ => rfl
  have a1 : (Equiv.swap (0:Fin 3) 1) 2 = 2 := by decide
  have a2 : (Equiv.swap (0:Fin 3) 2) 1 = 1 := by decide
  have a3 : (Equiv.swap (1:Fin 3) 2) 0 = 0 := by decide
  simp [a1, a2, a3, ms]
  ring

lemma norm_ms (p : Part) : normalized (@monomial 3 p) = ms (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) := by
  obtain ⟨K, hK, h⟩ := mono_ms p
  funext x
  have h1 := h (fun _ => 1)
  have h2 : ms (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (fun _ => 1) = 1 := by simp [ms]; norm_num
  rw [h2] at h1
  have h3 := h x
  unfold normalized
  have h4 : monomial p (fun _ : Fin 3 => (1:ℝ)) = 6 / K := by field_simp; linarith
  rw [h4]; field_simp; linarith

def SS : Submonoid (Vars 3 → ℝ) where
  carrier := {g | ∃ a e h, HH e h ∧ g = fun x => e3 x^a * h x}
  one_mem' := ⟨0, 0, 1, ⟨continuous_const, by simp, Or.inr (by simp), Submodule.subset_span rfl⟩, by funext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, e, h, hh, rfl⟩ ⟨a', e', h', hh', rfl⟩
    exact ⟨a+a', e+e', h*h', HH_mul hh hh', by funext x; simp only [Pi.mul_apply]; ring⟩

lemma part_data (p : Part) (hp : Partition p) (hl : p.length ≤ 3) :
    p.getD 1 0 ≤ p.getD 0 0 ∧ p.getD 2 0 ≤ p.getD 1 0 ∧ p.sum = p.getD 0 0 + p.getD 1 0 + p.getD 2 0 ∧
    (p.take 1).sum = p.getD 0 0 ∧ (p.take 2).sum = p.getD 0 0 + p.getD 1 0 := by
  obtain ⟨h1, _⟩ := hp
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp
  · simp
  · simp at h1; simp [h1]
  · simp at h1; simp [h1]; omega
  · simp at hl; omega

lemma gen_SS (g : Vars 3 → ℝ) (hg : g ∈ Generator (@monomial 3)) : g ∈ SS := by
  rcases hg with ⟨c, hc, rfl⟩ | ⟨p, hp, hl, rfl⟩ | ⟨p, q, hp, hq, hlp, hlq, hd, rfl⟩
  · refine ⟨0, 0, fun _ => c, ⟨continuous_const, by simp, ?_, ?_⟩, by funext x; simp⟩
    · rcases hc.eq_or_lt with h | h
      · left; subst h; rfl
      · right; exact h
    · have : (fun _ : Vars 3 => c) = c • (1 : Vars 3 → ℝ) := by funext x; simp
      rw [this]
      exact cone_smul _ c hc (Submodule.subset_span rfl)
  · rw [norm_ms]
    obtain ⟨h1, h2, _⟩ := part_data p hp hl
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (h2.trans h1)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' h2
    refine ⟨p.getD 2 0, a+b, ms a b 0, HH_ms a b (by omega), ?_⟩
    funext x
    rw [← ms_shift, ← ha, ← hb, zero_add]
  · rw [norm_ms, norm_ms]
    obtain ⟨h1, h2, h3, h4, h5⟩ := part_data p hp hlp
    obtain ⟨h1', h2', h3', h4', h5'⟩ := part_data q hq hlq
    obtain ⟨d1, d2⟩ := hd
    have d3 := d2 1
    have d4 := d2 2
    rw [h4, h4'] at d3
    rw [h5, h5'] at d4
    rw [h3, h3'] at d1
    have hc : p.getD 2 0 ≤ q.getD 2 0 := by omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (h2.trans h1)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' h2
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' (hc.trans (h2'.trans h1'))
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' (hc.trans h2')
    obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le' hc
    refine ⟨p.getD 2 0, a+b, ms a b 0 - ms a' b' c', HH_D a b a' b' c' (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
    funext x
    simp only [Pi.sub_apply]
    rw [mul_sub, ← ms_shift, ← ms_shift, ← ha, ← hb, ← ha', ← hb', ← hc', zero_add]

lemma rep (g : Vars 3 → ℝ) (hg : InSemiring (@monomial 3) g) :
    ∃ h : ℕ × ℕ →₀ (Vars 3 → ℝ), (∀ p, HH p.2 (h p)) ∧ g = h.sum fun p f => (fun x => e3 x^p.1) * f := by
  classical
  unfold InSemiring at hg
  rw [Subsemiring.mem_closure_iff] at hg
  have hle : Submonoid.closure (Generator (@monomial 3)) ≤ SS := Submonoid.closure_le.2 gen_SS
  induction hg using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, e, h, hh, rfl⟩ := hle hx
    refine ⟨Finsupp.single (a, e) h, ?_, ?_⟩
    · intro p
      by_cases hp : (a, e) = p
      · subst hp; simpa using hh
      · rw [Finsupp.single_eq_of_ne (Ne.symm hp)]; exact HH_zero _
    · rw [Finsupp.sum_single_index (by simp)]; rfl
  | zero => exact ⟨0, fun p => HH_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, a1, rfl⟩ := hx
    obtain ⟨h2, a2, rfl⟩ := hy
    refine ⟨h1 + h2, fun p => HH_add (a1 p) (a2 p), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intro a b c; rw [mul_add])]

lemma not_semi (r : ℕ) (D0 : Vars 3 → ℝ) (hc : Continuous D0) (hh : ∀ (u : ℝ) x, D0 (fun i => u * x i) = u^6 * D0 x)
    (hL : Lf D0 < 0) : ¬ InSemiring (@monomial 3) (fun x => e3 x^r * D0 x) := by
  classical
  intro hg
  obtain ⟨h, hH, he⟩ := rep _ hg
  let f : ℕ → Vars 3 → ℝ := fun a => h (a, 3*r+6-3*a)
  have star : ∀ x, ∑ a ∈ Finset.range (r+3), e3 x^a * f a x = e3 x^r * D0 x := by
    intro x
    have hpoly : (∑ p ∈ h.support, Polynomial.C (e3 x^p.1 * h p x) * Polynomial.X^(3*p.1+p.2) : Polynomial ℝ)
        = Polynomial.C (e3 x^r * D0 x) * Polynomial.X^(3*r+6) := by
      apply Polynomial.funext
      intro u
      have h1 := congrFun he (fun i => u * x i)
      have h2 : e3 (fun i => u * x i) = u^3 * e3 x := by simp only [e3]; ring
      simp only [Finsupp.sum, Finset.sum_apply, Pi.mul_apply, h2, hh, (hH _).2.1] at h1
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      calc _ = ∑ p ∈ h.support, (u^3 * e3 x)^p.1 * (u^p.2 * h p x) := by
            apply Finset.sum_congr rfl; intro p _; ring
        _ = _ := by rw [← h1]; ring
    have h3 := congrArg (fun P => Polynomial.coeff P (3*r+6)) hpoly
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one, mul_ite, mul_zero] at h3
    rw [← h3, ← Finset.sum_filter]
    symm
    have hinj : Set.InjOn (fun a : ℕ => (a, 3*r+6-3*a)) (Finset.range (r+3) : Set ℕ) := by
      intro a _ b _ hab; exact (Prod.mk.inj hab).1
    rw [← Finset.sum_image (s := Finset.range (r+3)) (g := fun a : ℕ => (a, 3*r+6-3*a)) (f := fun p => e3 x^p.1 * h p x) hinj]
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [Finset.mem_image, Finset.mem_range]
      refine ⟨p.1, by omega, ?_⟩
      ext <;> simp; omega
    · intro p hp hp'
      simp only [Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      simp only [Finset.mem_filter, not_and] at hp'
      by_cases hs : (a, 3*r+6-3*a) ∈ h.support
      · exact absurd (by first | omega | (simp; omega)) (hp' hs)
      · rw [Finsupp.notMem_support_iff.1 hs]; simp
  have hf : ∀ a, HH (3*r+6-3*a) (f a) := fun a => hH (a, 3*r+6-3*a)
  have hzero : ∀ a, a < r → f a = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro har
    have star2 : ∀ x, e3 x ≠ 0 → ∑ j ∈ Finset.range (r-a+3), e3 x^j * f (a+j) x = e3 x^(r-a) * D0 x := by
      intro x hx
      have h1 := star x
      rw [show r+3 = a+(r-a+3) by omega, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range a), zero_add] at h1
      · apply mul_left_cancel₀ (pow_ne_zero a hx)
        rw [Finset.mul_sum, ← mul_assoc, ← pow_add, show a + (r-a) = r by omega, ← h1]
        apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
      · intro i hi
        have hi' := Finset.mem_range.1 hi
        rw [ih i hi' (by omega)]; simp
    have hl : Continuous (fun s : ℝ => (![1,2,s] : Vars 3)) := by
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    have hce : Continuous e3 := by unfold e3; fun_prop
    have hcont1 : Continuous (fun s : ℝ => ∑ j ∈ Finset.range (r-a+3), (e3 ![1,2,s])^j * f (a+j) ![1,2,s]) := by
      apply continuous_finset_sum
      intro j _
      exact ((hce.comp hl).pow j).mul ((hf (a+j)).1.comp hl)
    have hcont2 : Continuous (fun s : ℝ => (e3 ![1,2,s])^(r-a) * D0 ![1,2,s]) :=
      ((hce.comp hl).pow _).mul (hc.comp hl)
    have hext := Continuous.ext_on (dense_compl_singleton (0:ℝ)) hcont1 hcont2 (by
      intro s hs
      apply star2
      simp [e3]; simpa using hs)
    have h0 := congrFun hext 0
    have e0 : e3 ![1,2,0] = 0 := by simp [e3]
    simp only [e0] at h0
    rw [zero_pow (by omega : r - a ≠ 0), zero_mul, Finset.sum_eq_single 0] at h0
    · rcases (hf a).2.2.1 with h | h
      · exact h
      · simp at h0; linarith
    · intro b _ hb; rw [zero_pow hb, zero_mul]
    · intro h; simp at h
  have h1 : ∀ x, e3 x ≠ 0 → D0 x = (f r + ms 1 1 1 * f (r+1) + ms 1 1 1 * (ms 1 1 1 * f (r+2))) x := by
    intro x hx
    have h1 := star x
    rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add] at h1
    · apply mul_left_cancel₀ (pow_ne_zero r hx)
      rw [← h1]
      have : ms 1 1 1 x = e3 x := by simp only [ms, e3]; ring
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.mul_apply, this]
      ring
    · intro i hi
      rw [hzero i (Finset.mem_range.1 hi)]; simp
  have h2 : f r + ms 1 1 1 * f (r+1) + ms 1 1 1 * (ms 1 1 1 * f (r+2)) ∈ coneV 6 := by
    have c0 := (hf r).2.2.2
    have c1 := (hf (r+1)).2.2.2
    have c2 := (hf (r+2)).2.2.2
    rw [show 3*r+6-3*r = 6 by omega] at c0
    rw [show 3*r+6-3*(r+1) = 3 by omega] at c1
    rw [show 3*r+6-3*(r+2) = 0 by omega] at c2
    exact Submodule.add_mem _ (Submodule.add_mem _ c0 (coneV_mul 3 3 _ _ coneM_111 c1))
      (coneV_mul 3 3 _ _ coneM_111 (coneV_mul 3 0 _ _ coneM_111 c2))
  have h3 : 0 ≤ Lf (f r + ms 1 1 1 * f (r+1) + ms 1 1 1 * (ms 1 1 1 * f (r+2))) := h2
  have h4 : Lf D0 = Lf (f r + ms 1 1 1 * f (r+1) + ms 1 1 1 * (ms 1 1 1 * f (r+2))) := by
    unfold Lf
    rw [h1 ![5,2,2] (by simp [e3]), h1 ![5,4,4] (by simp [e3]), h1 ![4,4,2] (by simp [e3]), h1 ![1,1,1] (by simp [e3]),
      h1 ![4,2,2] (by simp [e3]), h1 ![5,3,3] (by simp [e3]), h1 ![5,4,2] (by simp [e3])]
  linarith

noncomputable def qq : ℝ := 1/10
noncomputable def tt : ℝ := 9/10
abbrev Lam := MvPolynomial ℕ ℝ
noncomputable def al (k : ℕ) : ℝ := 1 - (tt⁻¹)^(k+1)
noncomputable def ww (k : ℕ) : ℝ := (k+1)*((1-qq^(k+1))/(1-tt^(k+1)))
noncomputable def WW (a : ℕ →₀ ℕ) : ℝ := a.prod fun k m => (m.factorial : ℝ) * ww k^m

noncomputable def gg : ℕ → Lam
  | 0 => 1
  | m+1 => MvPolynomial.C (((m:ℝ)+1)⁻¹) *
      ∑ i : Fin (m+1), MvPolynomial.C (al i) * MvPolynomial.X (i:ℕ) * gg (m - i)
decreasing_by omega

lemma gg_zero : gg 0 = 1 := by rw [gg]

lemma gg_succ (m : ℕ) : MvPolynomial.C ((m:ℝ)+1) * gg (m+1) =
    ∑ i ∈ Finset.range (m+1), MvPolynomial.C (al i) * MvPolynomial.X i * gg (m - i) := by
  rw [gg, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ (by positivity), MvPolynomial.C_1, one_mul,
    Finset.sum_range]

lemma gg_const (m : ℕ) : MvPolynomial.constantCoeff (gg (m+1)) = 0 := by
  have h := congrArg MvPolynomial.constantCoeff (gg_succ m)
  simp only [map_mul, map_sum, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, mul_zero, zero_mul,
    Finset.sum_const_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exfalso; have : (0:ℝ) < m+1 := by positivity
    linarith
  · exact h

lemma C_cancel (c : ℝ) (hc : c ≠ 0) {f g : Lam} (h : MvPolynomial.C c * f = MvPolynomial.C c * g) : f = g :=
  mul_left_cancel₀ (by simpa using hc) h

lemma gg_pderiv (k : ℕ) : ∀ m, MvPolynomial.pderiv k (gg m) =
    if k+1 ≤ m then MvPolynomial.C (al k/(k+1)) * gg (m-(k+1)) else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · simp [gg_zero]
  have hk : ((k:ℝ)+1) ≠ 0 := by positivity
  apply C_cancel ((m:ℝ)+1) (by positivity)
  have h := congrArg (MvPolynomial.pderiv k) (gg_succ m)
  rw [Derivation.leibniz] at h
  simp only [MvPolynomial.pderiv_C, smul_zero, mul_zero, add_zero, smul_eq_mul, map_sum] at h
  rw [h]
  have h1 : ∀ i ∈ Finset.range (m+1), MvPolynomial.pderiv k (MvPolynomial.C (al i) * MvPolynomial.X i * gg (m - i))
      = (if i = k then MvPolynomial.C (al k) * gg (m-k) else 0) + MvPolynomial.C (al i) * MvPolynomial.X i *
        (if k+1 ≤ m - i then MvPolynomial.C (al k/(k+1)) * gg (m-i-(k+1)) else 0) := by
    intro i hi
    rw [Derivation.leibniz, Derivation.leibniz, ih (m-i) (by omega)]
    simp only [MvPolynomial.pderiv_C, smul_zero, mul_zero, add_zero, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; simp; ring
    · rw [if_neg hik, if_neg hik]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hkm : k + 1 ≤ m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have h2 : ∑ i ∈ Finset.range (k+1+j+1), MvPolynomial.C (al i) * MvPolynomial.X i *
        (if k+1 ≤ k+1+j - i then MvPolynomial.C (al k/(k+1)) * gg (k+1+j-i-(k+1)) else 0)
        = ∑ i ∈ Finset.range (j+1), MvPolynomial.C (al k/(k+1)) * (MvPolynomial.C (al i) * MvPolynomial.X i * gg (j-i)) := by
      symm
      rw [Finset.sum_congr rfl (g := fun i => MvPolynomial.C (al i) * MvPolynomial.X i *
        (if k+1 ≤ k+1+j - i then MvPolynomial.C (al k/(k+1)) * gg (k+1+j-i-(k+1)) else 0))]
      · apply Finset.sum_subset
        · intro i; simp only [Finset.mem_range]; omega
        · intro i _ hi
          simp only [Finset.mem_range] at hi
          rw [if_neg (by omega), mul_zero]
      · intro i hi
        simp only [Finset.mem_range] at hi
        rw [if_pos (by omega), show k+1+j-i-(k+1) = j - i by omega]; ring
    rw [h2, ← Finset.mul_sum, ← gg_succ, if_pos (by simp; omega), if_pos (by omega),
      show k+1+j-k = j+1 by omega, show k+1+j+1-(k+1) = j+1 by omega]
    have : MvPolynomial.C (al k) = (MvPolynomial.C (al k/(k+1)) * MvPolynomial.C ((k:ℝ)+1) : Lam) := by
      rw [← MvPolynomial.C_mul]; congr 1; field_simp
    rw [this]
    push_cast
    simp only [map_add, MvPolynomial.C_1]
    ring
  · have h2 : ∑ i ∈ Finset.range (m+1), (MvPolynomial.C (al i) * MvPolynomial.X i *
        (if k+1 ≤ m - i then MvPolynomial.C (al k/(k+1)) * gg (m-i-(k+1)) else 0) : Lam) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega), mul_zero]
    rw [h2, add_zero]
    by_cases hk2 : k = m
    · subst hk2
      rw [if_pos (by simp), if_pos le_rfl, Nat.sub_self, Nat.sub_self, ← mul_assoc, ← MvPolynomial.C_mul]
      congr 2; field_simp
    · rw [if_neg (by simp; omega), if_neg (by omega), mul_zero]

noncomputable def form : Lam →ₗ[ℝ] Lam →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials ℕ ℝ).constr ℝ (fun a => WW a • MvPolynomial.lcoeff ℝ a)

lemma form_monomial (a : ℕ →₀ ℕ) (h : Lam) :
    form (MvPolynomial.monomial a 1) h = WW a * MvPolynomial.coeff a h := by
  have := (MvPolynomial.basisMonomials ℕ ℝ).constr_basis ℝ (fun a => WW a • MvPolynomial.lcoeff ℝ a) a
  rw [MvPolynomial.coe_basisMonomials] at this
  unfold form
  rw [this]; simp

lemma lam_ind {P : Lam → Prop} (h0 : ∀ a, P (MvPolynomial.monomial a 1)) (hadd : ∀ f g, P f → P g → P (f+g))
    (hs : ∀ (c : ℝ) f, P f → P (c • f)) : ∀ f, P f := by
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    have := hs a _ (h0 u)
    rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this
  | add p q hp hq => exact hadd _ _ hp hq

lemma form_symm (f h : Lam) : form f h = form h f := by
  revert h
  refine lam_ind (P := fun f => ∀ h, form f h = form h f) ?_ ?_ ?_ f
  · intro a
    apply lam_ind
    · intro b
      rw [form_monomial, form_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab)]; simp
    · intro f g hf hg; simp [hf, hg]
    · intro c f hf; simp [hf]
  · intro f g hf hg h; simp [hf, hg]
  · intro c f hf h; simp [hf]

lemma WW_step (a : ℕ →₀ ℕ) (k : ℕ) (hk : a k ≠ 0) :
    WW a = a k * ww k * WW (a - Finsupp.single k 1) := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b : ℕ →₀ ℕ, a = b + Finsupp.single k 1 := by
    refine ⟨a - Finsupp.single k 1, ?_⟩
    ext i
    by_cases h : i = k
    · subst h; simp; omega
    · simp [Finsupp.single_apply, Ne.symm h]
  rw [add_tsub_cancel_right]
  have key : ∀ c : ℕ →₀ ℕ, WW c = (((c k).factorial : ℝ) * ww k^(c k)) * WW (c.erase k) := by
    intro c
    unfold WW
    exact (Finsupp.mul_prod_erase' c k (fun k m => (m.factorial : ℝ) * ww k^m) (by intro i; simp)).symm
  rw [key (b + _), key b]
  have : (b + Finsupp.single k 1).erase k = b.erase k := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]
  rw [this]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
  push_cast; ring

lemma form_X (k : ℕ) (f h : Lam) :
    form f (h * MvPolynomial.X k) = ww k * form (MvPolynomial.pderiv k f) h := by
  revert f
  apply lam_ind
  · intro a
    rw [form_monomial, MvPolynomial.coeff_mul_X', MvPolynomial.pderiv_monomial, one_mul]
    have : (MvPolynomial.monomial (a - Finsupp.single k 1) ((a k : ℕ) : ℝ) : Lam)
        = (a k : ℝ) • MvPolynomial.monomial (a - Finsupp.single k 1) 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, LinearMap.smul_apply, form_monomial, smul_eq_mul]
    by_cases hk : a k = 0
    · rw [if_neg (by simp [hk]), hk]; simp
    · rw [if_pos (by simp [hk]), WW_step a k hk]; ring
  · intro f g hf hg; simp only [map_add, LinearMap.add_apply, hf, hg]; ring
  · intro c f hf
    rw [map_smul, LinearMap.smul_apply, hf, Derivation.map_smul, map_smul, LinearMap.smul_apply]
    simp only [smul_eq_mul]; ring

noncomputable def UU : Lam →ₐ[ℝ] Polynomial Lam :=
  MvPolynomial.aeval (fun k => Polynomial.C (MvPolynomial.X k) +
    Polynomial.C (MvPolynomial.C (qq^(k+1)-1)) * Polynomial.X^(k+1))

lemma UU_coeff_mul_X (p : Lam) (k m : ℕ) : (UU (p * MvPolynomial.X k)).coeff m =
    (UU p).coeff m * MvPolynomial.X k + if k+1 ≤ m then (qq^(k+1)-1) • (UU p).coeff (m-(k+1)) else 0 := by
  rw [map_mul]
  have : UU (MvPolynomial.X k) = Polynomial.C (MvPolynomial.X k) +
    Polynomial.C (MvPolynomial.C (qq^(k+1)-1)) * Polynomial.X^(k+1) := by simp [UU]
  rw [this, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
  congr 1
  rw [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  split_ifs
  · rw [MvPolynomial.smul_eq_C_mul]; ring
  · rfl

lemma tt_pow_ne (k : ℕ) : 1 - tt^(k+1) ≠ 0 := by
  have : tt^(k+1) < 1 := pow_lt_one₀ (by norm_num [tt]) (by norm_num [tt]) (by omega)
  linarith

lemma ww_al (k : ℕ) : ww k * (al k/(k+1)) = (tt⁻¹)^(k+1) * (qq^(k+1)-1) := by
  have h1 := tt_pow_ne k
  have h2 : tt^(k+1) ≠ 0 := pow_ne_zero _ (by norm_num [tt])
  have h3 : (k:ℝ)+1 ≠ 0 := by positivity
  unfold ww al
  rw [inv_pow]
  field_simp
  ring

lemma form_adj (h : Lam) : ∀ (m : ℕ) (f : Lam),
    form (gg m * f) h = (tt⁻¹)^m * form f ((UU h).coeff m) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    intro m f
    have e : UU (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simp [UU]
    rw [e, Polynomial.coeff_C]
    rcases m with _ | m
    · simp [gg_zero]
    · rw [if_neg (by omega), map_zero, mul_zero, form_symm]
      have : (MvPolynomial.C a : Lam) = a • MvPolynomial.monomial 0 1 := by
        rw [MvPolynomial.smul_monomial]; simp
      rw [this, map_smul, LinearMap.smul_apply, form_monomial, ← MvPolynomial.constantCoeff_eq, map_mul, gg_const]
      simp
  | add p q hp hq => intro m f; simp only [map_add, Polynomial.coeff_add, hp, hq]; ring
  | mul_X p k hp =>
    intro m f
    rw [form_X, Derivation.leibniz, map_add, LinearMap.add_apply, smul_eq_mul, smul_eq_mul, hp,
      gg_pderiv, UU_coeff_mul_X, map_add, form_X]
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, show f * (MvPolynomial.C (al k/(k+1)) * gg j) = (al k/(k+1)) • (gg j * f) by
        rw [MvPolynomial.smul_eq_C_mul]; ring, map_smul, LinearMap.smul_apply, hp, map_smul, smul_eq_mul, smul_eq_mul]
      have := ww_al k
      rw [pow_add]
      linear_combination (tt⁻¹^j * form f ((UU p).coeff j)) * this
    · simp; ring

noncomputable def EE (f : Lam) : Lam := (UU f).sum (fun m c => gg m * c)

lemma EE_range (f : Lam) (n : ℕ) (hn : (UU f).natDegree < n) :
    EE f = ∑ m ∈ Finset.range n, gg m * (UU f).coeff m :=
  Polynomial.sum_over_range' _ (by simp) n hn

lemma EE_symm (f h : Lam) : form (EE f) h = form f (EE h) := by
  rw [form_symm f, EE_range f ((UU f).natDegree + (UU h).natDegree + 1) (by omega),
    EE_range h ((UU f).natDegree + (UU h).natDegree + 1) (by omega)]
  simp only [map_sum, LinearMap.sum_apply, form_adj]
  apply Finset.sum_congr rfl
  intro m _; rw [form_symm]

lemma EE_add (f h : Lam) : EE (f+h) = EE f + EE h := by
  unfold EE
  rw [map_add, Polynomial.sum_add_index]
  · simp
  · intro m a b; ring

lemma EE_smul (c : ℝ) (f : Lam) : EE (c • f) = c • EE f := by
  rw [EE_range f _ (Nat.lt_succ_self _), EE_range (c•f) ((UU f).natDegree+1), Finset.smul_sum]
  · apply Finset.sum_congr rfl; intro m _; rw [map_smul, Polynomial.coeff_smul, mul_smul_comm]
  · rw [map_smul]; exact Nat.lt_succ_of_le (Polynomial.natDegree_smul_le _ _)

noncomputable def ev {n : ℕ} (x : Fin n → ℝ) : Lam →ₐ[ℝ] ℝ := MvPolynomial.aeval (fun k => ∑ i, x i^(k+1))

noncomputable def RR {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - tt⁻¹) * ∏ j ∈ Finset.univ.erase i, (x i - tt⁻¹ * x j)/(x i - x j)

lemma pf_poly {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    ∏ i, (1 - Polynomial.C (tt⁻¹ * x i) * Polynomial.X) =
    ∏ i, (1 - Polynomial.C (x i) * Polynomial.X) + ∑ i, Polynomial.C (RR x i) * (Polynomial.C (x i) * Polynomial.X *
      ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)) := by
  classical
  have hd1 : ∀ y : ℝ, (1 - Polynomial.C y * Polynomial.X).natDegree ≤ 1 := by
    intro y; compute_degree
  have hdp : ∀ (s : Finset (Fin n)) (y : Fin n → ℝ), (∏ i ∈ s, (1 - Polynomial.C (y i) * Polynomial.X)).natDegree ≤ s.card := by
    intro s y
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hd1 (y i))).trans ?_
    simp
  have hinv : Function.Injective (fun i => (x i)⁻¹) := fun a b h => hx (inv_injective h)
  have hnot : (0:ℝ) ∉ Finset.univ.image (fun i => (x i)⁻¹) := by
    simp [h0]
  have hcard : (insert (0:ℝ) (Finset.univ.image (fun i => (x i)⁻¹))).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinv]; simp
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (insert (0:ℝ) (Finset.univ.image (fun i => (x i)⁻¹)))
  · rw [hcard]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have : (∏ i, (1 - Polynomial.C (tt⁻¹ * x i) * Polynomial.X) - (
      ∏ i, (1 - Polynomial.C (x i) * Polynomial.X) + ∑ i, Polynomial.C (RR x i) * (Polynomial.C (x i) * Polynomial.X *
      ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)))).natDegree ≤ n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)))
      · simpa using hdp Finset.univ (fun i => tt⁻¹ * x i)
      · simpa using hdp Finset.univ x
      · apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 := hdp (Finset.univ.erase i) x
        have h2 : (Polynomial.C (x i) * Polynomial.X).natDegree ≤ 1 := by compute_degree
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
        have := i.pos
        omega
    exact_mod_cast Nat.lt_succ_of_le this
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simp [Polynomial.eval_prod, Polynomial.eval_finset_sum]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      simp only [Polynomial.eval_add, Polynomial.eval_prod, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      have hP : ∏ j, (1 - x j * (x i)⁻¹) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_inv_cancel₀ (h0 i), sub_self])
      rw [hP, zero_add,
        Finset.sum_eq_single i]
      · rw [mul_inv_cancel₀ (h0 i), one_mul, RR, mul_assoc, ← Finset.prod_mul_distrib,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, mul_inv_cancel₀ (h0 i), mul_one]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have h1 : x i - x j ≠ 0 := sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)
        have := h0 i
        field_simp
      · intro j _ hj
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ i⟩)
          (by rw [mul_inv_cancel₀ (h0 i), sub_self])]; simp
      · simp

noncomputable def geo (y : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun m => y^(m+1))

lemma geo_mul (y : ℝ) : (1 - PowerSeries.C y * PowerSeries.X) * geo y = PowerSeries.C y := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases m with _ | m
  · simp [geo]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    simp [geo]; ring

lemma dprod {n : ℕ} (y : Fin n → ℝ) (s : Finset (Fin n)) :
    PowerSeries.derivative ℝ (∏ i ∈ s, (1 - PowerSeries.C (y i) * PowerSeries.X)) =
    - ((∏ i ∈ s, (1 - PowerSeries.C (y i) * PowerSeries.X)) * ∑ i ∈ s, geo (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih]
    have : PowerSeries.derivative ℝ (1 - PowerSeries.C (y a) * PowerSeries.X) = - PowerSeries.C (y a) := by
      rw [map_sub, Derivation.leibniz]
      simp [PowerSeries.derivative_C, PowerSeries.derivative_X]
    rw [this]
    have hg := geo_mul (y a)
    simp only [smul_eq_mul]
    linear_combination (∏ i ∈ s, (1 - PowerSeries.C (y i) * PowerSeries.X)) * hg

noncomputable def cc {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else ∑ i, RR x i * x i^m

lemma cc_series {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    PowerSeries.mk (cc x) * ∏ i, (1 - PowerSeries.C (x i) * PowerSeries.X) =
      ∏ i, (1 - PowerSeries.C (tt⁻¹ * x i) * PowerSeries.X) := by
  classical
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) (pf_poly x hx h0)
  simp only [map_add, map_prod, map_sum, map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X] at h
  simp only [map_mul]
  rw [h]
  have e : PowerSeries.mk (cc x) = 1 + ∑ i, PowerSeries.C (RR x i) * (PowerSeries.X * geo (x i)) := by
    ext m
    rw [PowerSeries.coeff_mk, map_add, map_sum]
    simp only [PowerSeries.coeff_C_mul]
    rcases m with _ | m
    · simp [cc]
    · simp [cc, PowerSeries.coeff_succ_X_mul, geo, PowerSeries.coeff_one]
  rw [e, add_mul, one_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have := geo_mul (x i)
  linear_combination (PowerSeries.C (RR x i) * PowerSeries.X * ∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)) * this

lemma cc_deriv {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    PowerSeries.derivative ℝ (PowerSeries.mk (cc x)) =
      (∑ i, geo (x i) - ∑ i, geo (tt⁻¹ * x i)) * PowerSeries.mk (cc x) := by
  have h := cc_series x hx h0
  have h1 := congrArg (PowerSeries.derivative ℝ) h
  rw [Derivation.leibniz, dprod x, dprod (fun i => tt⁻¹ * x i), ← h] at h1
  have hne : ∏ i, (1 - PowerSeries.C (x i) * PowerSeries.X) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ hi
    have := congrArg PowerSeries.constantCoeff hi
    simp at this
  apply mul_left_cancel₀ hne
  simp only [smul_eq_mul] at h1
  linear_combination h1

lemma cc_succ {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (m : ℕ) :
    ((m:ℝ)+1) * cc x (m+1) = ∑ i ∈ Finset.range (m+1), al i * (∑ j, x j^(i+1)) * cc x (m-i) := by
  have h := congrArg (PowerSeries.coeff m) (cc_deriv x hx h0)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm, h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub, map_sum, geo, PowerSeries.coeff_mk, mul_pow, ← Finset.mul_sum, al]
  ring

lemma ev_gg {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (m : ℕ) :
    ev x (gg m) = cc x m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · simp [gg_zero, cc]
  have h := congrArg (ev x) (gg_succ m)
  have hp : (m:ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [cc_succ x hx h0]
  rw [map_mul, map_sum] at h
  have e1 : ∀ c : ℝ, ev x (MvPolynomial.C c) = c := by intro c; simp [ev]
  rw [e1] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, e1, ih (m-i) (by omega)]
  simp [ev]

lemma psi_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (f : Lam) :
    Polynomial.eval₂ (ev x : Lam →+* ℝ) (x i) (UU f) = ev (Function.update x i (qq * x i)) f := by
  have : ((Polynomial.eval₂RingHom (ev x : Lam →+* ℝ) (x i)).comp (UU : Lam →+* Polynomial Lam)) =
      (ev (Function.update x i (qq * x i)) : Lam →+* ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [UU, ev, Polynomial.algebraMap_apply]
    · intro k
      simp only [RingHom.comp_apply, RingHom.coe_coe, Polynomial.coe_eval₂RingHom, UU, MvPolynomial.aeval_X,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      simp only [ev, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self, Finset.sum_congr rfl (fun j hj => by
          rw [← Function.update_of_ne (Finset.ne_of_mem_erase hj) (qq * x i) x])]
      ring
  exact congrArg (fun g => g f) this

lemma psi_zero {n : ℕ} (x : Fin n → ℝ) (f : Lam) : ev x ((UU f).coeff 0) = ev x f := by
  have : ((Polynomial.eval₂RingHom (ev x : Lam →+* ℝ) 0).comp (UU : Lam →+* Polynomial Lam)) =
      (ev x : Lam →+* ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [UU, ev, Polynomial.algebraMap_apply]
    · intro k; simp [UU]
  have h := congrArg (fun g => g f) this
  simpa [Polynomial.eval₂_at_zero] using h

lemma ev_EE {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (f : Lam) :
    ev x (EE f) = ev x f + ∑ i, RR x i * (ev (Function.update x i (qq * x i)) f - ev x f) := by
  rw [EE_range f ((UU f).natDegree+1) (Nat.lt_succ_self _), map_sum, Finset.sum_range_succ']
  have h1 : ∀ i, ev (Function.update x i (qq * x i)) f - ev x f =
      ∑ m ∈ Finset.range (UU f).natDegree, ev x ((UU f).coeff (m+1)) * x i^(m+1) := by
    intro i
    rw [← psi_eq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ', ← psi_zero x f]
    simp
  simp only [h1, map_mul, ev_gg x hx h0, psi_zero]
  rw [add_comm]
  congr 1
  · simp [cc]
  · simp only [cc, if_neg (Nat.succ_ne_zero _), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro m _
    ring

def wt {n : ℕ} (w : Fin n → ℕ) (a : Fin n → ℕ) : ℕ := ∑ i, w i * a i
def ex (n : ℕ) (p : Part) : Fin n → ℕ := fun i => p.getD i.val 0

def Good {n : ℕ} (d : ℕ) (w : Fin n → ℕ) : Prop :=
  StrictAnti w ∧ ∀ a b : Fin n → ℕ, (∀ i, a i ≤ d) → (∀ i, b i ≤ d) → wt w a = wt w b → a = b

lemma shape_le {d : ℕ} {p : Part} (hp : Shape d p) (i : ℕ) : p.getD i 0 ≤ d := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi, ← hp.2]
    exact List.single_le_sum (by simp) _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma shape_anti {d : ℕ} {p : Part} (hp : Shape d p) {i j : ℕ} (hij : i ≤ j) : p.getD j 0 ≤ p.getD i 0 := by
  by_cases hj : j < p.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    rcases hij.eq_or_lt with h | h
    · subst h; rfl
    · exact List.pairwise_iff_getElem.1 hp.1.1 i j (by omega) hj h
  · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma mono_lim {n d : ℕ} {w : Fin n → ℕ} (hw : Good d w) {p : Part} (hp : Shape d p) (y : Fin n → ℝ) (W : ℕ)
    (hW : wt w (ex n p) ≤ W) :
    Filter.Tendsto (fun s : ℝ => monomial p (fun i => y i * s^(w i)) / s^W) Filter.atTop
      (nhds (if wt w (ex n p) = W then ∏ i, y i^(ex n p i) else 0)) := by
  classical
  have h1 : ∀ s : ℝ, monomial p (fun i => y i * s^(w i)) / s^W =
      ∑ a ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ => fun i : Fin n => p.getD (σ i).val 0),
        (∏ i, y i^(a i)) * (s^(wt w a) / s^W) := by
    intro s
    unfold monomial
    rw [Finset.sum_div]
    apply Finset.sum_congr
    · ext a; simp
    · intro a _
      simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
      ring
  simp only [h1]
  have h2 : ∀ a ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ => fun i : Fin n => p.getD (σ i).val 0),
      wt w a ≤ wt w (ex n p) ∧ ∀ i, a i ≤ d := by
    intro a ha
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨?_, fun i => shape_le hp _⟩
    have hm : Monovary w (ex n p) := by
      intro i j hij
      by_contra hc
      push Not at hc
      have : i < j := by
        by_contra h
        have := hw.1.antitone (not_lt.1 h)
        omega
      have h3 := shape_anti hp (show i.val ≤ j.val from this.le)
      simp only [ex] at hij
      omega
    exact Monovary.sum_mul_comp_perm_le_sum_mul (σ := σ) hm
  have h3 : (if wt w (ex n p) = W then ∏ i, y i^(ex n p i) else 0) =
      ∑ a ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ => fun i : Fin n => p.getD (σ i).val 0),
        (∏ i, y i^(a i)) * (if wt w a = W then 1 else 0) := by
    split_ifs with h
    · rw [Finset.sum_eq_single (ex n p)]
      · rw [if_pos h, mul_one]
      · intro a ha hne
        rw [if_neg, mul_zero]
        intro h4
        exact hne (hw.2 a (ex n p) (h2 a ha).2 (fun i => shape_le hp _) (h4.trans h.symm))
      · intro h5; exact absurd (Finset.mem_image.2 ⟨1, by simp, by funext i; simp [ex]⟩) h5
    · symm; apply Finset.sum_eq_zero
      intro a ha
      have := (h2 a ha).1
      rw [if_neg (by omega), mul_zero]
  rw [h3]
  apply tendsto_finset_sum
  intro a ha
  apply Filter.Tendsto.const_mul
  have h4 := (h2 a ha).1
  split_ifs with h
  · rw [h]
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    rw [div_self (by positivity)]
  · exact tendsto_pow_div_pow_atTop_zero (by omega)

lemma RR_lim {n : ℕ} {w : Fin n → ℕ} (hw : StrictAnti w) (i : Fin n) :
    Filter.Tendsto (fun s : ℝ => RR (fun j => s^(w j)) i) Filter.atTop (nhds ((1 - tt⁻¹) * tt⁻¹^(i.val))) := by
  classical
  unfold RR
  apply Filter.Tendsto.const_mul
  have h1 : tt⁻¹^(i.val) = ∏ j ∈ Finset.univ.erase i, (if j < i then tt⁻¹ else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have : (Finset.univ.erase i).filter (fun j => j < i) = Finset.Iio i := by
      ext j; simp; intro h; exact h.ne
    rw [this, Fin.card_Iio]
  rw [h1]
  apply tendsto_finset_prod
  intro j hj
  have hj := Finset.ne_of_mem_erase hj
  split_ifs with h
  · have hr := tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (hw h)
    have h2 : Filter.Tendsto (fun s : ℝ => (s^(w i)/s^(w j) - tt⁻¹)/(s^(w i)/s^(w j) - 1)) Filter.atTop (nhds ((0 - tt⁻¹)/(0-1))) :=
      (hr.sub_const _).div (hr.sub_const _) (by norm_num)
    rw [show (0 - tt⁻¹)/(0-1) = tt⁻¹ by ring] at h2
    apply h2.congr'
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    have h3 : s^(w j) ≠ 0 := by positivity
    rw [← mul_div_mul_right _ _ h3]
    congr 1 <;> rw [sub_mul, div_mul_cancel₀ _ h3]
    rw [one_mul]
  · have hr := tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (hw (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hj)))
    have h2 : Filter.Tendsto (fun s : ℝ => (1 - tt⁻¹ * (s^(w j)/s^(w i)))/(1 - s^(w j)/s^(w i))) Filter.atTop (nhds ((1 - tt⁻¹*0)/(1-0))) :=
      ((hr.const_mul _).const_sub _).div (hr.const_sub _) (by norm_num)
    rw [show (1 - tt⁻¹*0)/(1-0) = 1 by ring] at h2
    apply h2.congr'
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    have h3 : s^(w i) ≠ 0 := by positivity
    rw [← mul_div_mul_right _ _ h3]
    congr 1 <;> rw [sub_mul, one_mul]
    · rw [mul_assoc, div_mul_cancel₀ _ h3]
    · rw [div_mul_cancel₀ _ h3]

noncomputable def eps (n : ℕ) (p : Part) : ℝ := 1 + ∑ i : Fin n, ((1 - tt⁻¹) * tt⁻¹^(i.val)) * (qq^(p.getD i.val 0) - 1)

lemma EE_lim {n d : ℕ} {w : Fin n → ℕ} (hw : Good d w) {p : Part} (hp : Shape d p) (f : Lam)
    (hf : ∀ x : Fin n → ℝ, ev x f = monomial p x) :
    Filter.Tendsto (fun s : ℝ => ev (fun i => s^(w i)) (EE f) / s^(wt w (ex n p))) Filter.atTop (nhds (eps n p)) := by
  classical
  have h1 : Filter.Tendsto (fun s : ℝ => monomial p (fun i => (1:ℝ) * s^(w i)) / s^(wt w (ex n p))) Filter.atTop (nhds 1) := by
    simpa using mono_lim hw hp (fun _ => 1) _ le_rfl
  have h2 : ∀ i, Filter.Tendsto (fun s : ℝ => monomial p (fun j => (if j = i then qq else 1) * s^(w j)) / s^(wt w (ex n p)))
      Filter.atTop (nhds (qq^(p.getD i.val 0))) := by
    intro i
    have := mono_lim hw hp (fun j => if j = i then qq else 1) _ le_rfl
    rw [if_pos rfl] at this
    simpa [ite_pow, ex, Finset.prod_ite_eq'] using this
  have h3 := h1.add (tendsto_finset_sum Finset.univ (fun i _ => (RR_lim hw.1 i).mul ((h2 i).sub h1)))
  apply h3.congr'
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with s hs
  have hinj : Function.Injective (fun i => s^(w i)) := fun a b hab => hw.1.injective (pow_right_injective₀ (by linarith) hs.ne' hab)
  rw [ev_EE _ hinj (fun i => by positivity), add_div, Finset.sum_div, hf]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [hf]
    have : (Function.update (fun i => s^(w i)) i (qq * s^(w i))) = fun j => (if j = i then qq else 1) * s^(w j) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [this]
    simp only [one_mul]
    ring

lemma sum_lim {n d : ℕ} {w : Fin n → ℕ} (hw : Good d w) (hn : n = d) [Fintype {p // Shape d p}] (c : {p // Shape d p} → ℝ)
    (ν : {p // Shape d p}) (h : ∀ μ, c μ ≠ 0 → wt w (ex n μ.1) ≤ wt w (ex n ν.1)) :
    Filter.Tendsto (fun s : ℝ => (∑ μ, c μ * monomial μ.1 (fun i : Fin n => s^(w i))) / s^(wt w (ex n ν.1))) Filter.atTop
      (nhds (c ν)) := by
  classical
  have hinj : ∀ μ : {p // Shape d p}, wt w (ex n μ.1) = wt w (ex n ν.1) → μ = ν := by
    intro μ hμ
    have h1 := hw.2 _ _ (fun i => shape_le μ.2 _) (fun i => shape_le ν.2 _) hμ
    have hl : ∀ q : {p // Shape d p}, q.1.length ≤ d := by
      intro q
      have := List.length_le_sum_of_one_le q.1 (fun i hi => q.2.1.2 i hi)
      rw [q.2.2] at this; exact this
    have h2 : ∀ i, μ.1.getD i 0 = ν.1.getD i 0 := by
      intro i
      by_cases hi : i < n
      · exact congrFun h1 ⟨i, hi⟩
      · rw [List.getD_eq_default _ _ (by have := hl μ; omega), List.getD_eq_default _ _ (by have := hl ν; omega)]
    have hlen : ∀ a b : {p // Shape d p}, (∀ i, a.1.getD i 0 = b.1.getD i 0) → a.1.length ≤ b.1.length := by
      intro a b hab
      by_contra hc
      push Not at hc
      have := hab b.1.length
      rw [List.getD_eq_default b.1 _ le_rfl, List.getD_eq_getElem _ _ hc] at this
      have := a.2.1.2 _ (List.getElem_mem hc)
      omega
    apply Subtype.ext
    apply List.ext_getElem (le_antisymm (hlen _ _ h2) (hlen _ _ (fun i => (h2 i).symm)))
    intro i h3 h4
    have := h2 i
    rwa [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h4] at this
  have h1 : c ν = ∑ μ, (if c μ = 0 then 0 else c μ * (if wt w (ex n μ.1) = wt w (ex n ν.1) then 1 else 0)) := by
    rw [Finset.sum_eq_single ν]
    · by_cases h0 : c ν = 0 <;> simp [h0]
    · intro μ _ hne
      rw [if_neg (fun h => hne (hinj μ h))]; simp
    · simp
  rw [h1]
  simp only [Finset.sum_div]
  apply tendsto_finset_sum
  intro μ _
  by_cases h0 : c μ = 0
  · simp [h0]
  · rw [if_neg h0]
    have := (mono_lim hw μ.2 (fun _ => 1) _ (h μ h0)).const_mul (c μ)
    simpa [mul_div_assoc] using this

lemma good_exists (n d k : ℕ) : ∃ w : Fin n → ℕ, Good d w ∧ ∀ a b : Fin n → ℕ, (∀ i, a i ≤ d) → (∀ i, b i ≤ d) →
    wt w a ≤ wt w b → ∑ i, (if i.val < k then a i else 0) ≤ ∑ i, (if i.val < k then b i else 0) := by
  let w0 : Fin n → ℕ := fun i => (d+2)^((Fin.rev i).val)
  have hdig : ∀ a : Fin n → ℕ, ∀ ha : (∀ i, a i ≤ d), wt w0 a =
      (finFunctionFinEquiv (fun i : Fin n => (⟨a (Fin.rev i), by have := ha (Fin.rev i); omega⟩ : Fin (d+2)))).val := by
    intro a ha
    rw [finFunctionFinEquiv_apply]
    unfold wt
    rw [← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro i _
    simp [w0, mul_comm]
    left; omega
  have hlt : ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → wt w0 a < (d+2)^n := by
    intro a ha; rw [hdig a ha]; exact Fin.is_lt _
  let w : Fin n → ℕ := fun i => (d+2)^n * (if i.val < k then 1 else 0) + w0 i
  have hw : ∀ a, wt w a = (d+2)^n * (∑ i, (if i.val < k then a i else 0)) + wt w0 a := by
    intro a
    simp only [wt, w, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  have hpos : 0 < (d+2)^n := by positivity
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have h1 : w0 j < w0 i := by
      apply Nat.pow_lt_pow_right (by omega)
      exact Fin.rev_lt_rev.2 hij
    have h2 : (if j.val < k then 1 else 0) ≤ (if i.val < k then 1 else 0) := by
      have : i.val < j.val := hij
      split_ifs <;> omega
    have := Nat.mul_le_mul_left ((d+2)^n) h2
    simp only [w]; omega
  · intro a b ha hb hab
    rw [hw, hw] at hab
    have h1 := congrArg (· % (d+2)^n) hab
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at h1
    rw [hdig a ha, hdig b hb] at h1
    have h2 := finFunctionFinEquiv.injective (Fin.ext h1)
    funext i
    have := congrArg Fin.val (congrFun h2 (Fin.rev i))
    simpa using this
  · intro a b ha hb hab
    rw [hw, hw] at hab
    have h1 := hlt b hb
    by_contra hc
    push Not at hc
    have h2 := Nat.mul_le_mul_left ((d+2)^n) hc
    rw [Nat.mul_succ] at h2
    omega

lemma take_sum (n k : ℕ) (p : Part) (hl : p.length ≤ n) :
    (p.take k).sum = ∑ i : Fin n, (if i.val < k then ex n p i else 0) := by
  have h1 : ∑ i : Fin n, (if i.val < k then ex n p i else 0) = ∑ i ∈ Finset.range n, (if i < k then p.getD i 0 else 0) := by
    rw [Finset.sum_range]; rfl
  rw [h1]
  clear h1
  induction p generalizing n k with
  | nil => simp
  | cons a l ih =>
    rcases n with _ | n
    · simp at hl
    rw [Finset.sum_range_succ']
    rcases k with _ | k
    · simp
    · rw [List.take_succ_cons, List.sum_cons, ih n k (by simpa using hl)]
      simp [add_comm]

noncomputable def toF (p : Part) : ℕ →₀ ℕ := (p.map fun k => Finsupp.single (k-1) 1).sum

lemma toF_cons (a : ℕ) (p : Part) : toF (a :: p) = Finsupp.single (a-1) 1 + toF p := by simp [toF]

lemma toF_apply (p : Part) (hp : ∀ x ∈ p, 0 < x) (i : ℕ) : toF p i = p.count (i+1) := by
  induction p with
  | nil => simp [toF]
  | cons a l ih =>
    rw [toF_cons, Finsupp.add_apply, ih (fun x hx => hp x (by simp [hx])), List.count_cons, Finsupp.single_apply, add_comm]
    have := hp a (by simp)
    congr 1
    by_cases h : a = i + 1
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by simpa using h)]

def wg : ℕ → ℕ := fun k => k+1

lemma toF_weight (p : Part) (hp : ∀ x ∈ p, 0 < x) : Finsupp.weight wg (toF p) = p.sum := by
  induction p with
  | nil => simp [toF]
  | cons a l ih =>
    rw [toF_cons, map_add, ih (fun x hx => hp x (by simp [hx])), Finsupp.weight_single, List.sum_cons]
    have := hp a (by simp)
    simp [wg]; omega

lemma toF_inj {p q : Part} (hp : Partition p) (hq : Partition q) (h : toF p = toF q) : p = q := by
  have hperm : p.Perm q := by
    rw [List.perm_iff_count]
    intro a
    rcases a with _ | a
    · rw [List.count_eq_zero_of_not_mem (fun h => absurd (hp.2 _ h) (by omega)),
        List.count_eq_zero_of_not_mem (fun h => absurd (hq.2 _ h) (by omega))]
    · rw [← toF_apply p hp.2, ← toF_apply q hq.2, h]
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hp.1 hq.1

lemma toF_surj (d : ℕ) (a : ℕ →₀ ℕ) (ha : Finsupp.weight wg a = d) : ∃ p, Shape d p ∧ toF p = a := by
  classical
  let m : Multiset ℕ := (Finsupp.toMultiset a).map (fun k => k+1)
  let p : Part := m.sort (· ≥ ·)
  have hmem : ∀ x ∈ p, 0 < x := by
    intro x hx
    have : x ∈ m := (Multiset.mem_sort _).1 hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 this
    omega
  have e : toF p = a := by
    ext i
    have hc : Multiset.count (i+1) m = Multiset.count i (Finsupp.toMultiset a) :=
      Multiset.count_map_eq_count' (fun k => k+1) _ (fun x y h => by simpa using h) i
    rw [toF_apply p hmem, ← Multiset.coe_count, Multiset.sort_eq, hc, Finsupp.count_toMultiset]
  refine ⟨p, ⟨⟨Multiset.pairwise_sort _ _, hmem⟩, ?_⟩, e⟩
  rw [← toF_weight p hmem, e, ha]

noncomputable def PS (p : Part) : Lam := MvPolynomial.monomial (toF p) 1

lemma PS_cons (a : ℕ) (p : Part) : PS (a :: p) = PS p * MvPolynomial.X (a-1) := by
  unfold PS
  rw [toF_cons, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]

lemma ev_PS {n : ℕ} (x : Fin n → ℝ) (p : Part) (hp : ∀ y ∈ p, 0 < y) : ev x (PS p) = powerSum p x := by
  induction p with
  | nil => simp [PS, toF, powerSum]
  | cons a l ih =>
    rw [PS_cons, map_mul, ih (fun x hx => hp x (by simp [hx]))]
    have := hp a (by simp)
    simp only [powerSum, List.map_cons, List.prod_cons, ev, MvPolynomial.aeval_X, Nat.sub_add_cancel this]
    ring

lemma WW_toF (p : Part) (hp : ∀ y ∈ p, 0 < y) : WW (toF p) = macWeight (1/10) (9/10) p := by
  classical
  have hle : ∀ y ∈ p, y ≤ p.sum := fun y hy => List.single_le_sum (by simp) _ hy
  have h1 : WW (toF p) = ∏ k ∈ Finset.range p.sum, ((p.count (k+1)).factorial : ℝ) * ww k^(p.count (k+1)) := by
    unfold WW
    rw [Finsupp.prod_of_support_subset (s := Finset.range p.sum)]
    · apply Finset.prod_congr rfl; intro k _; rw [toF_apply p hp]
    · intro k hk
      rw [Finsupp.mem_support_iff, toF_apply p hp] at hk
      have := hle _ (List.count_pos_iff.1 (Nat.pos_of_ne_zero hk))
      simp; omega
    · intro i _; simp
  have h2 : (p.map fun j => (1-(1/10:ℝ)^j)/(1-(9/10:ℝ)^j)).prod =
      ∏ k ∈ Finset.range (p.sum+1), ((1-(1/10:ℝ)^k)/(1-(9/10:ℝ)^k))^(p.count k) := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset
    · intro k hk
      have := hle k (List.mem_toFinset.1 hk)
      simp; omega
    · intro k _ hk
      rw [List.count_eq_zero_of_not_mem (fun h => hk (List.mem_toFinset.2 h)), pow_zero]
  have h0 : p.count 0 = 0 := List.count_eq_zero_of_not_mem (fun h => absurd (hp _ h) (by omega))
  rw [h1, macWeight, h2, multiplicityFactor, Finset.prod_range_succ', Finset.prod_range_succ', h0]
  push_cast
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp only [ww, qq, tt, mul_pow]
  ring

/-- symmetric polynomials are polynomials in power sums -/
noncomputable def psA (n : ℕ) : Lam →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun k => MvPolynomial.psum (Fin n) ℝ (k+1))

lemma esymm_mem (n k : ℕ) : MvPolynomial.esymm (Fin n) ℝ k ∈ (psA n).range := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · rw [MvPolynomial.esymm_zero]; exact Subalgebra.one_mem _
  have h := MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ (k+1)
  have h2 : ((k+1 : ℕ) : MvPolynomial (Fin n) ℝ) * MvPolynomial.esymm (Fin n) ℝ (k+1) ∈ (psA n).range := by
    rw [h]
    apply Subalgebra.mul_mem
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · apply Subalgebra.sum_mem
      intro a ha
      have ha := Finset.mem_filter.1 ha
      have ha1 := Finset.HasAntidiagonal.mem_antidiagonal.1 ha.1
      have ha2 := ha.2
      apply Subalgebra.mul_mem
      · apply Subalgebra.mul_mem
        · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
        · exact ih _ ha.2
      · refine ⟨MvPolynomial.X (a.2-1), ?_⟩
        simp only [psA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [Nat.sub_add_cancel (show 1 ≤ a.2 by omega)]
  have h3 := Subalgebra.smul_mem _ h2 (((k:ℝ)+1)⁻¹)
  have h4 : (((k:ℝ)+1)⁻¹) • (((k+1 : ℕ) : MvPolynomial (Fin n) ℝ) * MvPolynomial.esymm (Fin n) ℝ (k+1)) = MvPolynomial.esymm (Fin n) ℝ (k+1) := by
    have : ((k+1 : ℕ) : MvPolynomial (Fin n) ℝ) = MvPolynomial.C ((k:ℝ)+1) := by simp
    rw [this, ← MvPolynomial.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rwa [h4] at h3

lemma symm_mem (n : ℕ) (φ : MvPolynomial (Fin n) ℝ) (h : φ.IsSymmetric) : ∃ Q, psA n Q = φ := by
  obtain ⟨g, hg⟩ := (MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).surjective ⟨φ, h⟩
  have h1 := congrArg Subtype.val hg
  rw [MvPolynomial.esymmAlgEquiv_apply] at h1
  have h2 : φ = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℝ (i+1)) g := by
    have h3 : (MvPolynomial.symmetricSubalgebra (Fin n) ℝ).val.comp (MvPolynomial.esymmAlgHom (Fin n) ℝ n) =
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℝ (i+1)) := by
      apply MvPolynomial.algHom_ext; intro i; simp [MvPolynomial.esymmAlgHom]
    exact h1.symm.trans (DFunLike.congr_fun h3 g)
  have : φ ∈ (psA n).range := by
    rw [h2]
    clear hg h1 h2
    induction g using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact Subalgebra.mul_mem _ hp (esymm_mem _ _)
  exact this

lemma ev_psA {n : ℕ} (x : Fin n → ℝ) (Q : Lam) : MvPolynomial.eval x (psA n Q) = ev x Q := by
  have : (MvPolynomial.eval x).comp (psA n : Lam →+* MvPolynomial (Fin n) ℝ) = (ev x : Lam →+* ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [psA, ev]
    · intro k; simp [psA, ev, MvPolynomial.psum]
  exact congrArg (fun g => g Q) this

lemma mono_Q (n : ℕ) (p : Part) : ∃ Q : Lam, ∀ x : Fin n → ℝ, ev x Q = monomial p x := by
  classical
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ => fun i : Fin n => p.getD (σ i).val 0)
  let φ : MvPolynomial (Fin n) ℝ := ∑ a ∈ S, ∏ i, MvPolynomial.X i^(a i)
  have hφ : φ.IsSymmetric := by
    intro τ
    simp only [φ, map_sum, map_prod, map_pow, MvPolynomial.rename_X]
    apply Finset.sum_bij (fun a _ => a ∘ τ.symm)
    · intro a ha
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_image.2 ⟨σ * τ⁻¹, by simp, by funext i; rfl⟩
    · intro a _ b _ hab
      funext i
      have := congrFun hab (τ i)
      simpa using this
    · intro a ha
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨_, Finset.mem_image.2 ⟨σ * τ, by simp, rfl⟩, by funext i; simp⟩
    · intro a _
      rw [← Equiv.prod_comp τ (fun i => MvPolynomial.X i ^ ((a ∘ τ.symm) i))]
      simp
  obtain ⟨Q, hQ⟩ := symm_mem n φ hφ
  refine ⟨Q, fun x => ?_⟩
  rw [← ev_psA, hQ]
  simp only [φ, map_sum, map_prod, map_pow, MvPolynomial.eval_X]
  unfold monomial
  apply Finset.sum_congr
  · ext a; simp [S]
  · intros; rfl

lemma ev_smul {n : ℕ} (u : ℝ) (x : Fin n → ℝ) (e : ℕ) (f : Lam) (hf : MvPolynomial.IsWeightedHomogeneous wg f e) :
    ev (fun i => u * x i) f = u^e * ev x f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h := hf (MvPolynomial.mem_support_iff.1 ha)
  obtain ⟨p, hp, hpa⟩ := toF_surj e a h
  have h1 : (MvPolynomial.monomial a (MvPolynomial.coeff a f) : Lam) = (MvPolynomial.coeff a f) • PS p := by
    unfold PS; rw [hpa, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, ev_PS _ _ hp.1.2, ev_PS _ _ hp.1.2, ← hp.2]
  have h2 : ∀ q : Part, powerSum q (fun i => u * x i) = u^q.sum * powerSum q x := by
    intro q
    induction q with
    | nil => simp [powerSum]
    | cons b l ih =>
      simp only [powerSum, List.map_cons, List.prod_cons, List.sum_cons] at *
      rw [ih]; simp only [mul_pow, ← Finset.mul_sum]; ring
  rw [h2]; simp only [smul_eq_mul]; ring

lemma mono_smul {n d : ℕ} (u : ℝ) (x : Fin n → ℝ) (p : Part) (hn : p.length ≤ n) (hp : p.sum = d) :
    monomial p (fun i => u * x i) = u^d * monomial p x := by
  classical
  unfold monomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 ha
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [Equiv.sum_comp σ (fun i : Fin n => p.getD i.val 0), ← hp]
  have := take_sum n n p hn
  rw [List.take_of_length_le hn] at this
  rw [this]
  apply Finset.sum_congr rfl; intro i _; simp [ex]

lemma shape_len {d : ℕ} {q : Part} (hq : Shape d q) : q.length ≤ d := by
  have := List.length_le_sum_of_one_le q (fun i hi => hq.1.2 i hi)
  rw [hq.2] at this; exact this

lemma mt_exists {d : ℕ} (p : Part) (hp : Shape d p) : ∃ f : Lam, MvPolynomial.IsWeightedHomogeneous wg f d ∧
    ∀ x : Fin d → ℝ, ev x f = monomial p x := by
  classical
  obtain ⟨Q, hQ⟩ := mono_Q d p
  refine ⟨MvPolynomial.weightedHomogeneousComponent wg d Q, MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro x
  have hfin := MvPolynomial.weightedHomogeneousComponent_finsupp (w := wg) Q
  have hs : Q = ∑ e ∈ hfin.toFinset, MvPolynomial.weightedHomogeneousComponent wg e Q := by
    conv_lhs => rw [← MvPolynomial.sum_weightedHomogeneousComponent wg Q]
    exact finsum_eq_sum _ hfin
  have hpoly : (∑ e ∈ hfin.toFinset, Polynomial.C (ev x (MvPolynomial.weightedHomogeneousComponent wg e Q)) * Polynomial.X^e : Polynomial ℝ)
      = Polynomial.C (monomial p x) * Polynomial.X^d := by
    apply Polynomial.funext
    intro u
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_comm, ← mono_smul u x p (shape_len hp) hp.2, ← hQ]
    conv_rhs => rw [hs, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [ev_smul u x e _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _), mul_comm]
  have h3 := congrArg (fun P => Polynomial.coeff P d) hpoly
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq] at h3
  rw [← h3]
  split_ifs with h
  · rfl
  · have : MvPolynomial.weightedHomogeneousComponent wg d Q = 0 := by
      by_contra hne; exact h (hfin.mem_toFinset.2 hne)
    rw [this, map_zero]

lemma gg_hom (m : ℕ) : MvPolynomial.IsWeightedHomogeneous wg (gg m) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · rw [gg_zero]; exact MvPolynomial.isWeightedHomogeneous_one _ _
  rw [gg]
  apply MvPolynomial.IsWeightedHomogeneous.C_mul
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro i _
  have h1 := (MvPolynomial.IsWeightedHomogeneous.C_mul (MvPolynomial.isWeightedHomogeneous_X ℝ wg i.val) (al i)).mul (ih (m-i) (by omega))
  have : wg i + (m - i) = m+1 := by simp [wg]; omega
  rwa [this] at h1

lemma UU_hom (p : Part) (hp : ∀ x ∈ p, 0 < x) : ∀ m, (∀ e, m + e = p.sum → MvPolynomial.IsWeightedHomogeneous wg ((UU (PS p)).coeff m) e) ∧
    (p.sum < m → (UU (PS p)).coeff m = 0) := by
  induction p with
  | nil =>
    intro m
    have : UU (PS []) = 1 := by simp [PS, toF]
    rw [this, Polynomial.coeff_one]
    constructor
    · intro e he
      simp at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using MvPolynomial.isWeightedHomogeneous_one ℝ wg
    · intro h; simp at h; rw [if_neg (by omega)]
  | cons a l ih =>
    have ih := ih (fun x hx => hp x (by simp [hx]))
    have ha := hp a (by simp)
    intro m
    rw [PS_cons, UU_coeff_mul_X, Nat.sub_add_cancel ha, List.sum_cons]
    constructor
    · intro e he
      apply MvPolynomial.IsWeightedHomogeneous.add
      · by_cases h : a ≤ e
        · have := ((ih m).1 (e-a) (by omega)).mul (MvPolynomial.isWeightedHomogeneous_X ℝ wg (a-1))
          have h2 : e - a + wg (a-1) = e := by simp [wg]; omega
          rwa [h2] at this
        · rw [(ih m).2 (by omega), zero_mul]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      · split_ifs with h
        · rw [MvPolynomial.smul_eq_C_mul]
          exact ((ih (m-a)).1 e (by omega)).C_mul _
        · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    · intro h
      rw [(ih m).2 (by omega), zero_mul, zero_add]
      split_ifs with h2
      · rw [(ih (m-a)).2 (by omega), smul_zero]
      · rfl

lemma EE_PS_hom {d : ℕ} (p : Part) (hp : Shape d p) : MvPolynomial.IsWeightedHomogeneous wg (EE (PS p)) d := by
  rw [EE_range _ _ (Nat.lt_succ_self _)]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro m _
  have h := UU_hom p hp.1.2 m
  rw [hp.2] at h
  by_cases hm : m ≤ d
  · have := (gg_hom m).mul (h.1 (d-m) (by omega))
    rwa [Nat.add_sub_cancel' hm] at this
  · rw [h.2 (by omega), mul_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

instance Sfin (d : ℕ) : Finite {p // Shape d p} := by
  let f : {p // Shape d p} → Nat.Partition d := fun p => ⟨(p.1 : Multiset ℕ), fun {i} hi => p.2.1.2 i (by simpa using hi), by simpa using p.2.2⟩
  apply Finite.of_injective f
  intro p q h
  have h1 : (p.1 : Multiset ℕ) = (q.1 : Multiset ℕ) := congrArg Nat.Partition.parts h
  apply Subtype.ext
  exact (Multiset.coe_eq_coe.1 h1).eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) p.2.1.1 q.2.1.1

noncomputable instance Sfint (d : ℕ) : Fintype {p // Shape d p} := Fintype.ofFinite _

noncomputable def mtt {d : ℕ} (p : {p // Shape d p}) : Lam := (mt_exists p.1 p.2).choose

lemma mt_hom {d : ℕ} (p : {p // Shape d p}) : MvPolynomial.IsWeightedHomogeneous wg (mtt p) d :=
  (mt_exists p.1 p.2).choose_spec.1

lemma mt_ev {d : ℕ} (p : {p // Shape d p}) (x : Fin d → ℝ) : ev x (mtt p) = monomial p.1 x :=
  (mt_exists p.1 p.2).choose_spec.2 x

lemma max_supp {d : ℕ} (w : Fin d → ℕ) (c : {p // Shape d p} → ℝ) (μ : {p // Shape d p}) (h : c μ ≠ 0) :
    ∃ ν, c ν ≠ 0 ∧ wt w (ex d μ.1) ≤ wt w (ex d ν.1) ∧ ∀ κ, c κ ≠ 0 → wt w (ex d κ.1) ≤ wt w (ex d ν.1) := by
  classical
  obtain ⟨ν, hν, hm⟩ := Finset.exists_max_image (Finset.univ.filter (fun κ => c κ ≠ 0)) (fun κ => wt w (ex d κ.1)) ⟨μ, by simp [h]⟩
  exact ⟨ν, (Finset.mem_filter.1 hν).2, hm μ (by simp [h]), fun κ hκ => hm κ (by simp [hκ])⟩

lemma ev_sum_mt {d : ℕ} (c : {p // Shape d p} → ℝ) (x : Fin d → ℝ) :
    ev x (∑ μ, c μ • mtt μ) = ∑ μ, c μ * monomial μ.1 x := by
  rw [map_sum]; apply Finset.sum_congr rfl; intro μ _; rw [map_smul, mt_ev, smul_eq_mul]

lemma mt_indep (d : ℕ) : LinearIndependent ℝ (mtt (d := d)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  by_contra h
  obtain ⟨w, hw, _⟩ := good_exists d d 0
  obtain ⟨ν, h1, _, h3⟩ := max_supp w c μ h
  have h4 := sum_lim hw rfl c ν h3
  simp only [← ev_sum_mt, hc, map_zero, zero_div] at h4
  exact h1 (tendsto_nhds_unique h4 tendsto_const_nhds)

lemma hom_PS {d : ℕ} (f : Lam) (hf : MvPolynomial.IsWeightedHomogeneous wg f d) :
    f = ∑ μ : {p // Shape d p}, MvPolynomial.coeff (toF μ.1) f • PS μ.1 := by
  classical
  ext a
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, PS, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : MvPolynomial.coeff a f = 0
  · rw [h]; symm; apply Finset.sum_eq_zero; intro μ _; split_ifs with h2
    · rw [h2, h]
    · rfl
  · obtain ⟨p, hp, rfl⟩ := toF_surj d a (hf h)
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro μ _ hne
      rw [if_neg]
      intro h2; exact hne (Subtype.ext (toF_inj μ.2.1 hp.1 h2))
    · simp

lemma hom_mt {d : ℕ} (f : Lam) (hf : MvPolynomial.IsWeightedHomogeneous wg f d) :
    ∃ c : {p // Shape d p} → ℝ, f = ∑ μ, c μ • mtt μ := by
  have h1 : Submodule.span ℝ (Set.range (mtt (d := d))) ≤ Submodule.span ℝ (Set.range (fun μ : {p // Shape d p} => PS μ.1)) := by
    rw [Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    rw [hom_PS _ (mt_hom μ)]
    exact Submodule.sum_mem _ (fun ν _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩))
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun μ : {p // Shape d p} => PS μ.1))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h2 := Submodule.eq_of_le_of_finrank_le h1 (by
    rw [finrank_span_eq_card (mt_indep d)]
    exact finrank_range_le_card _)
  have h3 : f ∈ Submodule.span ℝ (Set.range (mtt (d := d))) := by
    rw [h2, hom_PS f hf]
    exact Submodule.sum_mem _ (fun ν _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h3
  exact ⟨c, hc.symm⟩

noncomputable def EL : Lam →ₗ[ℝ] Lam where
  toFun := EE
  map_add' := EE_add
  map_smul' := EE_smul

lemma EE_hom {d : ℕ} (f : Lam) (hf : MvPolynomial.IsWeightedHomogeneous wg f d) :
    MvPolynomial.IsWeightedHomogeneous wg (EE f) d := by
  have : EE f = ∑ μ : {p // Shape d p}, MvPolynomial.coeff (toF μ.1) f • EE (PS μ.1) := by
    conv_lhs => rw [hom_PS f hf]
    change EL _ = _
    rw [map_sum]; apply Finset.sum_congr rfl; intro μ _; rw [map_smul]; rfl
  rw [this]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro μ _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (EE_PS_hom μ.1 μ.2).C_mul _

lemma tri {d : ℕ} (p : {p // Shape d p}) (c : {p // Shape d p} → ℝ) (hc : EE (mtt p) = ∑ μ, c μ • mtt μ)
    {w : Fin d → ℕ} (hw : Good d w) :
    (∀ μ, c μ ≠ 0 → wt w (ex d μ.1) ≤ wt w (ex d p.1)) ∧ c p = eps d p.1 := by
  have h1 := EE_lim hw p.2 (mtt p) (mt_ev p)
  simp only [hc, ev_sum_mt] at h1
  have h2 : ∀ μ, c μ ≠ 0 → wt w (ex d μ.1) ≤ wt w (ex d p.1) := by
    intro μ hμ
    by_contra hlt
    push Not at hlt
    obtain ⟨ν, a1, a2, a3⟩ := max_supp w c μ hμ
    have h4 := sum_lim hw rfl c ν a3
    have h5 := h1.mul (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (lt_of_lt_of_le hlt a2))
    rw [mul_zero] at h5
    apply a1
    refine tendsto_nhds_unique h4 (h5.congr' ?_)
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    have : s^(wt w (ex d p.1)) ≠ 0 := by positivity
    field_simp
  exact ⟨h2, tendsto_nhds_unique (sum_lim hw rfl c p h2) h1⟩

lemma odd_sum : ∀ (n : ℕ) (c e f : ℕ → ℕ), (∀ i, c i % 2 = 1) → StrictMono e → StrictMono f →
    ∑ i ∈ Finset.range n, c i * 10^(e i) = ∑ i ∈ Finset.range n, c i * 10^(f i) → ∀ i < n, e i = f i := by
  have key : ∀ (n : ℕ) (c e f : ℕ → ℕ), (∀ i, c i % 2 = 1) → StrictMono e → StrictMono f →
    ∑ i ∈ Finset.range (n+1), c i * 10^(e i) = ∑ i ∈ Finset.range (n+1), c i * 10^(f i) → ¬ e 0 < f 0 := by
    intro n c e f hc he hf h hlt
    have d1 : 2^(e 0+1) ∣ ∑ i ∈ Finset.range (n+1), c i * 10^(f i) := by
      apply Finset.dvd_sum
      intro i _
      have : e 0 + 1 ≤ f i := by have := hf.monotone (Nat.zero_le i); omega
      exact Dvd.dvd.mul_left ((pow_dvd_pow 2 this).trans (pow_dvd_pow_of_dvd (by norm_num) _)) _
    have d2 : 2^(e 0+1) ∣ ∑ i ∈ Finset.range n, c (i+1) * 10^(e (i+1)) := by
      apply Finset.dvd_sum
      intro i _
      have : e 0 + 1 ≤ e (i+1) := he (Nat.succ_pos i)
      exact Dvd.dvd.mul_left ((pow_dvd_pow 2 this).trans (pow_dvd_pow_of_dvd (by norm_num) _)) _
    rw [← h, Finset.sum_range_succ'] at d1
    have d3 := (Nat.dvd_add_right d2).1 d1
    rw [show (10:ℕ) = 2*5 by norm_num, mul_pow, pow_succ, mul_left_comm] at d3
    have d4 := Nat.dvd_of_mul_dvd_mul_left (by positivity) d3
    have o1 : Odd (c 0 * 5^(e 0)) := (Nat.odd_iff.2 (hc 0)).mul (Odd.pow (by decide))
    exact (Nat.not_even_iff_odd.2 o1) (even_iff_two_dvd.2 d4)
  intro n
  induction n with
  | zero => intro c e f _ _ _ _ i hi; omega
  | succ n ih =>
    intro c e f hc he hf h i hi
    have h0 : e 0 = f 0 := le_antisymm (not_lt.1 (key n c f e hc hf he h.symm)) (not_lt.1 (key n c e f hc he hf h))
    rcases i with _ | i
    · exact h0
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', h0] at h
      exact ih (fun i => c (i+1)) (fun i => e (i+1)) (fun i => f (i+1)) (fun i => hc _)
        (fun a b hab => he (by omega)) (fun a b hab => hf (by omega)) (Nat.add_right_cancel h) i (by omega)

lemma getD_ext {d : ℕ} (p q : {p // Shape d p}) (h : ∀ i < d, p.1.getD i 0 = q.1.getD i 0) : p = q := by
  have h2 : ∀ i, p.1.getD i 0 = q.1.getD i 0 := by
    intro i
    by_cases hi : i < d
    · exact h i hi
    · rw [List.getD_eq_default _ _ (by have := shape_len p.2; omega), List.getD_eq_default _ _ (by have := shape_len q.2; omega)]
  have hlen : ∀ a b : {p // Shape d p}, (∀ i, a.1.getD i 0 = b.1.getD i 0) → a.1.length ≤ b.1.length := by
    intro a b hab
    by_contra hc
    push Not at hc
    have := hab b.1.length
    rw [List.getD_eq_default b.1 _ le_rfl, List.getD_eq_getElem _ _ hc] at this
    have := a.2.1.2 _ (List.getElem_mem hc)
    omega
  apply Subtype.ext
  apply List.ext_getElem (le_antisymm (hlen _ _ h2) (hlen _ _ (fun i => (h2 i).symm)))
  intro i h3 h4
  have := h2 i
  rwa [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h4] at this

lemma eps_nat {d : ℕ} (p : {p // Shape d p}) :
    ((∑ i ∈ Finset.range d, 9^(d-i) * 10^(i + d - p.1.getD i 0) : ℕ) : ℝ) =
      9^d * 10^d * ((eps d p.1 - 1)/(1-tt⁻¹) + ∑ i ∈ Finset.range d, tt⁻¹^i) := by
  have ht : (1 - tt⁻¹) ≠ 0 := by norm_num [tt]
  unfold eps
  rw [add_sub_cancel_left, Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun i => tt⁻¹^i) d, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => 9^(d-i) * 10^(i + d - p.1.getD i 0)) d]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have h1 : p.1.getD i.val 0 ≤ d := shape_le p.2 _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le i.is_lt.le
  have e1 : i.val + d - p.1.getD i.val 0 = i.val + k := by omega
  have e2 : d - i.val = j := by omega
  have e3 : (1 - tt⁻¹) * tt⁻¹^i.val * (qq^(p.1.getD i.val 0) - 1)/(1-tt⁻¹) + tt⁻¹^i.val = tt⁻¹^i.val * qq^(p.1.getD i.val 0) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ ht]; ring
  rw [e1, e2, e3]
  have e4 : (9:ℝ)^d = 9^i.val * 9^j := by rw [← pow_add, ← hj]
  have e5 : (10:ℝ)^d = 10^(p.1.getD i.val 0) * 10^k := by rw [← pow_add, ← hk]
  rw [e4, e5, pow_add]
  have e6 : (9:ℝ)^i.val * tt⁻¹^i.val = 10^i.val := by rw [← mul_pow]; norm_num [tt]
  have e7 : (10:ℝ)^(p.1.getD i.val 0) * qq^(p.1.getD i.val 0) = 1 := by rw [← mul_pow]; norm_num [qq]
  rw [← e6]
  linear_combination (-(9:ℝ)^j * 9^i.val * tt⁻¹^i.val * 10^k) * e7

lemma eps_inj {d : ℕ} (p q : {p // Shape d p}) (h : eps d p.1 = eps d q.1) : p = q := by
  have h1 := eps_nat p
  rw [h, ← eps_nat q] at h1
  have h2 : ∑ i ∈ Finset.range d, 9^(d-i) * 10^(i + d - p.1.getD i 0) = ∑ i ∈ Finset.range d, 9^(d-i) * 10^(i + d - q.1.getD i 0) := by
    exact_mod_cast h1
  have hm : ∀ p : {p // Shape d p}, StrictMono (fun i => i + d - p.1.getD i 0) := by
    intro p a b hab
    have h3 := shape_anti p.2 hab.le
    have h4 := shape_le p.2 a
    simp only; omega
  have h3 := odd_sum d (fun i => 9^(d-i)) _ _ (fun i => Nat.odd_iff.1 (Odd.pow (by decide))) (hm p) (hm q) h2
  apply getD_ext
  intro i hi
  have h4 : i + d - p.1.getD i 0 = i + d - q.1.getD i 0 := h3 i hi
  have h5 := shape_le p.2 i
  have h6 := shape_le q.2 i
  omega

lemma eig {S V : Type} [Fintype S] [AddCommGroup V] [Module ℝ V] (E : V →ₗ[ℝ] V) (m : S → V) (ε : S → ℝ)
    (R : S → S → Prop) (hrefl : ∀ a, R a a) (htr : ∀ a b c, R a b → R b c → R a c) (ht : S → ℕ)
    (hR : ∀ a b, R a b → ht b ≤ ht a) (hR' : ∀ a b, R a b → b ≠ a → ht b < ht a) (hε : Function.Injective ε)
    (hT : ∀ a, ∃ c : S → ℝ, E (m a) = ε a • m a + ∑ b, c b • m b ∧ ∀ b, c b ≠ 0 → R a b ∧ b ≠ a) (a : S) :
    ∃ P, E P = ε a • P ∧ P - m a ∈ Submodule.span ℝ (m '' {b | R a b ∧ b ≠ a}) := by
  classical
  have key : ∀ N : ℕ, ∀ b, ht b = N → ht b < ht a → ∃ u, E u - ε a • u = m b ∧ u ∈ Submodule.span ℝ (m '' {c | R b c}) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro b hb hba
    obtain ⟨c, hc1, hc2⟩ := hT b
    have h1 : ∀ x, ∃ u, c x ≠ 0 → E u - ε a • u = m x ∧ u ∈ Submodule.span ℝ (m '' {y | R x y}) := by
      intro x
      by_cases hx : c x = 0
      · exact ⟨0, fun h => absurd hx h⟩
      · obtain ⟨r1, r2⟩ := hc2 x hx
        have := hR' _ _ r1 r2
        obtain ⟨u, hu⟩ := ih (ht x) (by omega) x rfl (by omega)
        exact ⟨u, fun _ => hu⟩
    choose u hu using h1
    have hne : ε b - ε a ≠ 0 := sub_ne_zero.2 (fun h => by have := hε h; subst this; omega)
    refine ⟨(ε b - ε a)⁻¹ • (m b - ∑ x, c x • u x), ?_, ?_⟩
    · have h2 : ∑ x, c x • m x = ∑ x, c x • (E (u x) - ε a • u x) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : c x = 0
        · simp [hx]
        · rw [(hu x hx).1]
      have h3 : E (m b - ∑ x, c x • u x) - ε a • (m b - ∑ x, c x • u x) = (ε b - ε a) • m b := by
        rw [map_sub, hc1, h2, map_sum]
        simp only [map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, sub_smul, smul_comm (ε a)]
        abel
      rw [map_smul, smul_comm (ε a), ← smul_sub, h3, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · apply Submodule.smul_mem
      refine Submodule.sub_mem _ (Submodule.subset_span (Set.mem_image_of_mem m (hrefl b))) ?_
      apply Submodule.sum_mem
      intro x _
      by_cases hx : c x = 0
      · rw [hx, zero_smul]; exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        refine Submodule.span_mono (Set.image_mono ?_) (hu x hx).2
        intro y hy; exact htr _ _ _ (hc2 x hx).1 hy
  obtain ⟨c, hc1, hc2⟩ := hT a
  have h1 : ∀ x, ∃ u, c x ≠ 0 → E u - ε a • u = m x ∧ u ∈ Submodule.span ℝ (m '' {y | R x y}) := by
    intro x
    by_cases hx : c x = 0
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨r1, r2⟩ := hc2 x hx
      obtain ⟨u, hu⟩ := key (ht x) x rfl (hR' _ _ r1 r2)
      exact ⟨u, fun _ => hu⟩
  choose u hu using h1
  refine ⟨m a - ∑ x, c x • u x, ?_, ?_⟩
  · have h2 : ∑ x, c x • m x = ∑ x, c x • (E (u x) - ε a • u x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : c x = 0
      · simp [hx]
      · rw [(hu x hx).1]
    rw [map_sub, hc1, h2, map_sum]
    simp only [map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm (ε a)]
    abel
  · rw [sub_sub_cancel_left]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro x _
    by_cases hx : c x = 0
    · rw [hx, zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      refine Submodule.span_mono (Set.image_mono ?_) (hu x hx).2
      intro y hy
      refine ⟨htr _ _ _ (hc2 x hx).1 hy, ?_⟩
      rintro rfl
      have := hR _ _ hy
      have := hR' _ _ (hc2 x hx).1 (hc2 x hx).2
      omega

lemma dom_trans {a b c : Part} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h1.1.trans h2.1, fun k => (h2.2 k).trans (h1.2 k)⟩

lemma mac_exists {d : ℕ} (p : {p // Shape d p}) : ∃ (P : Lam) (c : {p // Shape d p} → ℝ),
    EE P = eps d p.1 • P ∧ P = ∑ μ, c μ • mtt μ ∧ c p = 1 ∧ ∀ μ, c μ ≠ 0 → Dominates p.1 μ.1 := by
  classical
  obtain ⟨w, hw, _⟩ := good_exists d d 0
  have hT : ∀ a : {p // Shape d p}, ∃ c : {p // Shape d p} → ℝ, EL (mtt a) = eps d a.1 • mtt a + ∑ b, c b • mtt b ∧
      ∀ b, c b ≠ 0 → (Dominates a.1 b.1 ∧ wt w (ex d b.1) ≤ wt w (ex d a.1)) ∧ b ≠ a := by
    intro a
    obtain ⟨c, hc⟩ := hom_mt _ (EE_hom _ (mt_hom a))
    refine ⟨fun b => if b = a then 0 else c b, ?_, ?_⟩
    · change EE (mtt a) = _
      rw [hc, ← (tri a c hc hw).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun b => (if b = a then 0 else c b) • mtt b) (Finset.mem_univ a)]
      rw [if_pos rfl, zero_smul, zero_add]
      apply Finset.sum_congr rfl
      intro b hb; rw [if_neg (Finset.ne_of_mem_erase hb)]
    · intro b hb
      by_cases hba : b = a
      · simp [hba] at hb
      · replace hb : c b ≠ 0 := by simpa [hba] using hb
        refine ⟨⟨⟨a.2.2.trans b.2.2.symm, ?_⟩, (tri a c hc hw).1 b hb⟩, hba⟩
        intro k
        obtain ⟨w', hw', hk⟩ := good_exists d d k
        rw [take_sum d k _ (shape_len a.2), take_sum d k _ (shape_len b.2)]
        exact hk _ _ (fun i => shape_le b.2 _) (fun i => shape_le a.2 _) ((tri a c hc hw').1 b hb)
  obtain ⟨P, h1, h2⟩ := eig EL mtt (fun a => eps d a.1) (fun a b => Dominates a.1 b.1 ∧ wt w (ex d b.1) ≤ wt w (ex d a.1))
    (fun a => ⟨⟨rfl, fun _ => le_rfl⟩, le_rfl⟩) (fun a b c h1 h2 => ⟨dom_trans h1.1 h2.1, h2.2.trans h1.2⟩)
    (fun a => wt w (ex d a.1)) (fun a b h => h.2)
    (fun a b h hne => lt_of_le_of_ne h.2 (fun he => hne (getD_ext _ _ (fun i hi => congrFun (hw.2 _ _ (fun i => shape_le b.2 _) (fun i => shape_le a.2 _) he) ⟨i, hi⟩))))
    (fun a b h => eps_inj a b h) hT p
  obtain ⟨l, hl, hl2⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 h2
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl2
  have hl' : ∀ μ, l μ ≠ 0 → Dominates p.1 μ.1 ∧ μ ≠ p := by
    intro μ hμ
    have := (Finsupp.mem_supported ℝ l).1 hl (Finsupp.mem_support_iff.2 hμ)
    exact ⟨this.1.1, this.2⟩
  have hlp : l p = 0 := by by_contra h; exact (hl' p h).2 rfl
  refine ⟨P, fun μ => (if μ = p then 1 else 0) + l μ, h1, ?_, by simp [hlp], ?_⟩
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hl2]
    abel
  · intro μ hμ
    by_cases h : μ = p
    · subst h; exact ⟨rfl, fun _ => le_rfl⟩
    · replace hμ : l μ ≠ 0 := by simpa [h] using hμ
      exact (hl' μ hμ).1

lemma ord_mem {n : ℕ} (p : Part) (a : Fin n → ℕ) : (∃ σ : Equiv.Perm (Fin n), (fun i : Fin n => p.getD (σ i).val 0) = a) ↔
    ∀ c, ∑ i, (if a i = c then 1 else 0) = ∑ i : Fin n, (if p.getD i.val 0 = c then 1 else 0) := by
  classical
  constructor
  · rintro ⟨σ, rfl⟩ c
    exact Equiv.sum_comp σ (fun i : Fin n => if p.getD i.val 0 = c then 1 else 0)
  · intro h
    have e : ∀ c, Nonempty ({i : Fin n // a i = c} ≃ {i : Fin n // p.getD i.val 0 = c}) := by
      intro c
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
      exact h c
    refine ⟨Equiv.ofFiberEquiv (fun c => (e c).some), ?_⟩
    funext i
    exact Equiv.ofFiberEquiv_map (f := a) (g := fun i : Fin n => p.getD i.val 0) (fun c => (e c).some) i

lemma pad_cast {m : ℕ} (x : Vars 3) (i : Fin 3) : (pad x : Vars (3+m)) (Fin.castAdd m i) = x i := by
  simp [pad]

lemma pad_nat {m : ℕ} (x : Vars 3) (j : Fin m) : (pad x : Vars (3+m)) (Fin.natAdd 3 j) = 0 := by
  simp [pad]

lemma mono_eq {n : ℕ} (p : Part) (x : Vars n) (S : Finset (Fin n → ℕ))
    (hS : ∀ a, a ∈ S ↔ ∃ σ : Equiv.Perm (Fin n), (fun i : Fin n => p.getD (σ i).val 0) = a) :
    monomial p x = ∑ a ∈ S, ∏ i, x i^(a i) := by
  classical
  unfold monomial
  apply Finset.sum_congr
  · ext a; rw [hS]; simp
  · intros; rfl

lemma mono_pad {m : ℕ} (p : Part) (hp : ∀ y ∈ p, 0 < y) (hl : p.length ≤ 3+m) (x : Vars 3) :
    monomial p (pad x : Vars (3+m)) = if p.length ≤ 3 then monomial p x else 0 := by
  classical
  let S : ∀ n, Finset (Fin n → ℕ) := fun n => (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ => fun i : Fin n => p.getD (σ i).val 0)
  have hS : ∀ n a, a ∈ S n ↔ ∃ σ : Equiv.Perm (Fin n), (fun i : Fin n => p.getD (σ i).val 0) = a := by
    intro n a; simp [S]
  rw [mono_eq p _ (S _) (hS _)]
  have hz : ∀ a : Fin (3+m) → ℕ, (∏ i, (pad x : Vars (3+m)) i^(a i)) =
      if ∀ j : Fin m, a (Fin.natAdd 3 j) = 0 then ∏ i : Fin 3, x i^(a (Fin.castAdd m i)) else 0 := by
    intro a
    rw [Fin.prod_univ_add]
    simp only [pad_cast, pad_nat]
    split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj), mul_zero]
  simp only [hz]
  split_ifs with h3
  · have hp0 : ∀ j : Fin m, p.getD (Fin.natAdd 3 j).val 0 = 0 := by
      intro j; rw [List.getD_eq_default]; simp; omega
    rw [mono_eq p x (S 3) (hS 3), ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun b _ => (Fin.append b (fun _ : Fin m => 0) : Fin (3+m) → ℕ))
    · intro b hb
      rw [Finset.mem_filter, hS, ord_mem]
      rw [hS, ord_mem] at hb
      refine ⟨?_, by simp⟩
      intro c
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hp0]
      have := hb c
      simp only [Fin.val_castAdd]
      rw [this]
    · intro b _ b' _ hbb
      funext i
      have := congrFun hbb (Fin.castAdd m i)
      simpa using this
    · intro a ha
      rw [Finset.mem_filter, hS, ord_mem] at ha
      obtain ⟨h1, h2⟩ := ha
      refine ⟨fun i => a (Fin.castAdd m i), ?_, ?_⟩
      · rw [hS, ord_mem]
        intro c
        have := h1 c
        rw [Fin.sum_univ_add, Fin.sum_univ_add] at this
        simp only [h2, hp0, Fin.val_castAdd] at this
        exact Nat.add_right_cancel this
      · funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp
        · simp [h2]
    · intro b _; simp
  · apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro h
    obtain ⟨σ, rfl⟩ := (hS _ _).1 ha
    have h4 : ∀ k : Fin 4, (σ.symm ⟨k.val, by omega⟩).val < 3 := by
      intro k
      by_contra hc
      have hj := h ⟨(σ.symm ⟨k.val, by omega⟩).val - 3, by have := (σ.symm ⟨k.val, by omega⟩).is_lt; omega⟩
      have e : Fin.natAdd 3 (⟨(σ.symm ⟨k.val, by omega⟩).val - 3, by have := (σ.symm ⟨k.val, by omega⟩).is_lt; omega⟩ : Fin m) = σ.symm ⟨k.val, by omega⟩ := by
        ext; simp; omega
      simp only [e, Equiv.apply_symm_apply] at hj
      rw [List.getD_eq_getElem _ _ (by omega)] at hj
      have := hp _ (List.getElem_mem (show k.val < p.length by omega))
      omega
    have h5 : Function.Injective (fun k : Fin 4 => (⟨(σ.symm ⟨k.val, by omega⟩).val, h4 k⟩ : Fin 3)) := by
      intro k k' hk
      have h6 := congrArg Fin.val hk
      have h7 := σ.symm.injective (Fin.ext h6)
      have h8 := congrArg Fin.val h7
      exact Fin.ext h8
    have := Fintype.card_le_of_injective _ h5
    simp at this

lemma ev_pad {m : ℕ} (x : Vars 3) (f : Lam) : ev (pad x : Vars (3+m)) f = ev x f := by
  unfold ev
  congr 2
  funext k
  rw [Fin.sum_univ_add]
  simp [pad_cast, pad_nat]

lemma restr_gen {m : ℕ} (r : ℕ) (lam : {p // Shape (3+m) p}) (c : {p // Shape (3+m) p} → ℝ) (hc : c lam = 1)
    (t1 t2 t3 : ℕ) (hl : lam.1.length ≤ 3) (h0 : lam.1.getD 0 0 = t1 + r) (h1 : lam.1.getD 1 0 = t2 + r) (h2 : lam.1.getD 2 0 = t3 + r)
    (W : Submodule ℝ (Vars 3 → ℝ))
    (h : ∀ μ, μ ≠ lam → c μ ≠ 0 → μ.1.length ≤ 3 → ∃ a b e, μ.1.getD 0 0 = a + r ∧ μ.1.getD 1 0 = b + r ∧ μ.1.getD 2 0 = e + r ∧ ms a b e ∈ W) :
    ∃ k > 0, ∃ g ∈ W, ∀ x : Vars 3, ev x (∑ μ, c μ • mtt μ) = e3 x^r * (k * (ms t1 t2 t3 x + g x)) := by
  classical
  have hev : ∀ x : Vars 3, ev x (∑ μ, c μ • mtt μ) = ∑ μ, c μ * (if μ.1.length ≤ 3 then monomial μ.1 x else 0) := by
    intro x
    rw [← ev_pad (m := m), ev_sum_mt]
    apply Finset.sum_congr rfl
    intro μ _
    rw [mono_pad μ.1 μ.2.1.2 (shape_len μ.2)]
  have hterm : ∀ μ, ∃ g ∈ W, μ ≠ lam → ∀ x, c μ * (if μ.1.length ≤ 3 then monomial μ.1 x else 0) = e3 x^r * g x := by
    intro μ
    by_cases h3 : μ ≠ lam ∧ c μ ≠ 0 ∧ μ.1.length ≤ 3
    · obtain ⟨a, b, e, ha, hb, he, hW⟩ := h μ h3.1 h3.2.1 h3.2.2
      obtain ⟨K, hK, hm⟩ := mono_ms μ.1
      refine ⟨(c μ * (6/K)) • ms a b e, Submodule.smul_mem _ _ hW, fun _ x => ?_⟩
      have := hm x
      rw [ha, hb, he, ms_shift] at this
      rw [if_pos h3.2.2, Pi.smul_apply, smul_eq_mul]
      have h5 : monomial μ.1 x = 6 * (e3 x^r * ms a b e x)/K := by field_simp; linarith
      rw [h5]; ring
    · refine ⟨0, Submodule.zero_mem _, fun h4 x => ?_⟩
      by_cases h5 : c μ = 0
      · simp [h5]
      · have : ¬ μ.1.length ≤ 3 := fun h6 => h3 ⟨h4, h5, h6⟩
        simp [this]
  choose g hg1 hg2 using hterm
  obtain ⟨K, hK, hm⟩ := mono_ms lam.1
  refine ⟨6/K, by positivity, (K/6) • ∑ μ ∈ Finset.univ.erase lam, g μ, Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun μ _ => hg1 μ)), ?_⟩
  intro x
  rw [hev, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam), hc, one_mul, if_pos hl,
    Finset.sum_congr rfl (fun μ hμ => hg2 μ (Finset.ne_of_mem_erase hμ) x), ← Finset.mul_sum]
  have h4 := hm x
  rw [h0, h1, h2, ms_shift] at h4
  have h5 : monomial lam.1 x = 6 * (e3 x^r * ms t1 t2 t3 x)/K := by field_simp; linarith
  rw [h5, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  field_simp

lemma eps_three {m : ℕ} (p : Part) (hl : p.length ≤ 3) : eps (3+m) p = 1 + (1 - tt⁻¹) * ((qq^(p.getD 0 0) - 1) +
    tt⁻¹ * (qq^(p.getD 1 0) - 1) + tt⁻¹^2 * (qq^(p.getD 2 0) - 1)) := by
  unfold eps
  rw [Fin.sum_univ_add, Fin.sum_univ_three]
  have : ∑ j : Fin m, ((1 - tt⁻¹) * tt⁻¹^((Fin.natAdd 3 j).val)) * (qq^(p.getD (Fin.natAdd 3 j).val 0) - 1) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  rw [this]
  simp
  ring

lemma eigen3 {m : ℕ} (r : ℕ) (p : Part) (hl : p.length ≤ 3) (t1 t2 t3 : ℕ) (h0 : p.getD 0 0 = t1 + r) (h1 : p.getD 1 0 = t2 + r)
    (h2 : p.getD 2 0 = t3 + r) (P : Lam) (hP : EE P = eps (3+m) p • P) (k : ℝ) (hk : 0 < k) (G : Vars 3 → ℝ)
    (hG : ∀ x : Vars 3, ev x P = e3 x^r * (k * G x)) (x : Vars 3) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hs : ∑ i, RR x i = 1 - tt⁻¹^3) :
    (1 - tt⁻¹) * (qq^t1 + tt⁻¹ * qq^t2 + tt⁻¹^2 * qq^t3) * G x = ∑ i, RR x i * G (Function.update x i (qq * x i)) := by
  classical
  have h := ev_EE x hx hx0 P
  have he : ∀ i, e3 (Function.update x i (qq * x i)) = qq * e3 x := by
    intro i; fin_cases i <;> simp [e3, Function.update] <;> ring
  have h3 : ∑ i, RR x i * (ev (Function.update x i (qq * x i)) P - ev x P) =
      qq^r * e3 x^r * k * ∑ i, RR x i * G (Function.update x i (qq * x i)) - (∑ i, RR x i) * ev x P := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [hG (Function.update x i (qq * x i)), he, mul_pow]; ring
  rw [h3, hP, map_smul, smul_eq_mul, hs, eps_three p hl, h0, h1, h2, hG] at h
  have hne : qq^r * e3 x^r * k ≠ 0 := by
    have : e3 x ≠ 0 := mul_ne_zero (mul_ne_zero (hx0 0) (hx0 1)) (hx0 2)
    have : qq ≠ 0 := by norm_num [qq]
    positivity
  apply mul_left_cancel₀ hne
  simp only [pow_add] at h
  linear_combination h

lemma RR0 (a b c : ℝ) : RR ![a,b,c] 0 = (1 - tt⁻¹) * ((a - tt⁻¹*b)/(a-b) * ((a - tt⁻¹*c)/(a-c))) := by
  unfold RR
  rw [show (Finset.univ.erase (0:Fin 3)) = {1,2} by decide, Finset.prod_pair (by decide)]; simp
lemma RR1 (a b c : ℝ) : RR ![a,b,c] 1 = (1 - tt⁻¹) * ((b - tt⁻¹*a)/(b-a) * ((b - tt⁻¹*c)/(b-c))) := by
  unfold RR
  rw [show (Finset.univ.erase (1:Fin 3)) = {0,2} by decide, Finset.prod_pair (by decide)]; simp
lemma RR2 (a b c : ℝ) : RR ![a,b,c] 2 = (1 - tt⁻¹) * ((c - tt⁻¹*a)/(c-a) * ((c - tt⁻¹*b)/(c-b))) := by
  unfold RR
  rw [show (Finset.univ.erase (2:Fin 3)) = {0,1} by decide, Finset.prod_pair (by decide)]; simp

lemma eigen_pt (G : Vars 3 → ℝ) (κ : ℝ)
    (h : ∀ x : Vars 3, Function.Injective x → (∀ i, x i ≠ 0) → ∑ i, RR x i = 1 - tt⁻¹^3 →
      κ * G x = ∑ i, RR x i * G (Function.update x i (qq * x i))) (a b c : ℝ) (h1 : 0 < a) (h2 : a < b) (h3 : b < c) :
    κ * G ![a,b,c] = (1 - tt⁻¹) * ((a - tt⁻¹*b)/(a-b) * ((a - tt⁻¹*c)/(a-c))) * G ![qq*a,b,c]
      + (1 - tt⁻¹) * ((b - tt⁻¹*a)/(b-a) * ((b - tt⁻¹*c)/(b-c))) * G ![a,qq*b,c]
      + (1 - tt⁻¹) * ((c - tt⁻¹*a)/(c-a) * ((c - tt⁻¹*b)/(c-b))) * G ![a,b,qq*c] := by
  have e1 : a - b ≠ 0 := by intro h; linarith
  have e2 : a - c ≠ 0 := by intro h; linarith
  have e3 : b - c ≠ 0 := by intro h; linarith
  have e1' : b - a ≠ 0 := by intro h; linarith
  have e2' : c - a ≠ 0 := by intro h; linarith
  have e3' : c - b ≠ 0 := by intro h; linarith
  have := h ![a,b,c] ?_ ?_ ?_
  · rw [this, Fin.sum_univ_three, RR0, RR1, RR2]
    have u0 : Function.update (![a,b,c] : Vars 3) 0 (qq * (![a,b,c] : Vars 3) 0) = ![qq*a,b,c] := by
      funext i; fin_cases i <;> simp [Function.update]
    have u1 : Function.update (![a,b,c] : Vars 3) 1 (qq * (![a,b,c] : Vars 3) 1) = ![a,qq*b,c] := by
      funext i; fin_cases i <;> simp [Function.update]
    have u2 : Function.update (![a,b,c] : Vars 3) 2 (qq * (![a,b,c] : Vars 3) 2) = ![a,b,qq*c] := by
      funext i; fin_cases i <;> simp [Function.update]
    rw [u0, u1, u2]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · rw [Fin.sum_univ_three, RR0, RR1, RR2]
    have e4 : b - a = -(a-b) := by ring
    have e5 : c - a = -(a-c) := by ring
    have e6 : c - b = -(b-c) := by ring
    rw [e4, e5, e6]
    generalize tt⁻¹ = T
    field_simp
    ring

noncomputable def G420 (a b c d : ℝ) : Vars 3 → ℝ := fun x => ms 4 2 0 x + (a * ms 4 1 1 x + b * ms 3 3 0 x + c * ms 3 2 1 x + d * ms 2 2 2 x)
noncomputable def G411 (c d : ℝ) : Vars 3 → ℝ := fun x => ms 4 1 1 x + (c * ms 3 2 1 x + d * ms 2 2 2 x)

lemma coef420 (a b c d : ℝ) (h : ∀ x : Vars 3, Function.Injective x → (∀ i, x i ≠ 0) → ∑ i, RR x i = 1 - tt⁻¹^3 →
      ((1 - tt⁻¹) * (qq^4 + tt⁻¹ * qq^2 + tt⁻¹^2 * qq^0)) * G420 a b c d x = ∑ i, RR x i * G420 a b c d (Function.update x i (qq * x i))) :
    a = 11/182 ∧ b = 11/182 ∧ c = 1143098/9092629 ∧ d = 9017832011/180379574102 := by
  have p1 := eigen_pt _ _ h 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  have p2 := eigen_pt _ _ h 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  have p3 := eigen_pt _ _ h 1 3 4 (by norm_num) (by norm_num) (by norm_num)
  have p4 := eigen_pt _ _ h 1 2 5 (by norm_num) (by norm_num) (by norm_num)
  simp only [G420, ms, qq, tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3 p4
  norm_num at p1 p2 p3 p4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma coef411 (c d : ℝ) (h : ∀ x : Vars 3, Function.Injective x → (∀ i, x i ≠ 0) → ∑ i, RR x i = 1 - tt⁻¹^3 →
      ((1 - tt⁻¹) * (qq^4 + tt⁻¹ * qq^1 + tt⁻¹^2 * qq^1)) * G411 c d x = ∑ i, RR x i * G411 c d (Function.update x i (qq * x i))) :
    c = 222/991 ∧ d = 407/90181 := by
  have p1 := eigen_pt _ _ h 1 2 3 (by norm_num) (by norm_num) (by norm_num)
  have p2 := eigen_pt _ _ h 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  simp only [G411, ms, qq, tt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2
  norm_num at p1 p2
  refine ⟨?_, ?_⟩ <;> linarith

lemma lift_fin {d : ℕ} (c : {p // Shape d p} → ℝ) : ∃ M : Part →₀ ℝ, (∀ μ : {p // Shape d p}, M μ.1 = c μ) ∧
    (∀ q, M q ≠ 0 → Shape d q) ∧ ∀ g : Part → ℝ, ∑ q ∈ M.support, M q * g q = ∑ μ, c μ * g μ.1 := by
  classical
  let e : {p // Shape d p} ↪ Part := ⟨Subtype.val, Subtype.val_injective⟩
  let l : {p // Shape d p} →₀ ℝ := Finsupp.equivFunOnFinite.symm c
  have hl : ∀ μ, l μ = c μ := fun μ => rfl
  refine ⟨Finsupp.embDomain e l, ?_, ?_, ?_⟩
  · intro μ; exact (Finsupp.embDomain_apply_self e l μ).trans (hl μ)
  · intro q hq
    by_contra h
    apply hq
    apply Finsupp.embDomain_notin_range
    rintro ⟨μ, rfl⟩
    exact h μ.2
  · intro g
    change (Finsupp.embDomain e l).sum (fun q v => v * g q) = _
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    rfl

lemma P_hom {d : ℕ} (c : {p // Shape d p} → ℝ) : MvPolynomial.IsWeightedHomogeneous wg (∑ μ, c μ • mtt μ) d := by
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro μ _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (mt_hom μ).C_mul _

noncomputable def D0 : Vars 3 → ℝ := fun x =>
  G420 (11/182) (11/182) (1143098/9092629) (9017832011/180379574102) x / G420 (11/182) (11/182) (1143098/9092629) (9017832011/180379574102) (fun _ => 1)
  - G411 (222/991) (407/90181) x / G411 (222/991) (407/90181) (fun _ => 1)

lemma ms_one (a b c : ℕ) : ms a b c (fun _ => 1) = 1 := by simp [ms]; norm_num

lemma D0_neg : Lf D0 < 0 := by
  simp only [Lf, D0, G420, G411, ms_one]
  simp only [ms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

lemma D0_cont : Continuous D0 := by
  unfold D0 G420 G411
  have := ms_cont
  fun_prop (disch := assumption)

lemma D0_hom (u : ℝ) (x : Vars 3) : D0 (fun i => u * x i) = u^6 * D0 x := by
  simp only [D0, G420, G411, ms_hom]; ring

lemma getD_three (p : Part) (hl : p.length ≤ 3) : p.sum = p.getD 0 0 + p.getD 1 0 + p.getD 2 0 ∧
    (p.take 1).sum = p.getD 0 0 ∧ (p.take 2).sum = p.getD 0 0 + p.getD 1 0 := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp; omega
  · simp at hl; omega

lemma nat_cls1 (A B C r : ℕ) (hs : A + B + C = 6 + 3*r) (h1 : B ≤ A) (h2 : C ≤ B) (d1 : A ≤ 4 + r) (d2 : A + B ≤ 4 + r + (2 + r))
    (hne : ¬ (A = 4 + r ∧ B = 2 + r)) : (A = 4 + r ∧ B = 1 + r ∧ C = 1 + r) ∨ (A = 3 + r ∧ B = 3 + r ∧ C = 0 + r) ∨
      (A = 3 + r ∧ B = 2 + r ∧ C = 1 + r) ∨ (A = 2 + r ∧ B = 2 + r ∧ C = 2 + r) := by omega

lemma nat_cls2 (A B C r : ℕ) (hs : A + B + C = 6 + 3*r) (h1 : B ≤ A) (h2 : C ≤ B) (d1 : A ≤ 4 + r) (d2 : A + B ≤ 4 + r + (1 + r))
    (hne : ¬ (A = 4 + r ∧ B = 1 + r)) : (A = 3 + r ∧ B = 2 + r ∧ C = 1 + r) ∨ (A = 2 + r ∧ B = 2 + r ∧ C = 2 + r) := by omega

lemma cls_data {n r s t : ℕ} (hr : n = 6 + 3*r) (lam μ : {p // Shape n p}) (hl1 : lam.1.length ≤ 3) (hl : μ.1.length ≤ 3)
    (g0 : lam.1.getD 0 0 = s) (g1 : lam.1.getD 1 0 = t) (hd : Dominates lam.1 μ.1) (hne : μ ≠ lam) :
    μ.1.getD 0 0 + μ.1.getD 1 0 + μ.1.getD 2 0 = 6 + 3*r ∧ μ.1.getD 1 0 ≤ μ.1.getD 0 0 ∧ μ.1.getD 2 0 ≤ μ.1.getD 1 0 ∧
    μ.1.getD 0 0 ≤ s ∧ μ.1.getD 0 0 + μ.1.getD 1 0 ≤ s + t ∧ ¬ (μ.1.getD 0 0 = s ∧ μ.1.getD 1 0 = t) := by
  obtain ⟨s1, s2, s3⟩ := getD_three _ hl
  obtain ⟨t1, t2, t3⟩ := getD_three _ hl1
  have d1 := hd.2 1
  have d2 := hd.2 2
  have hsum : μ.1.sum = n := μ.2.2
  have hsum' : lam.1.sum = n := lam.2.2
  rw [s2, t2, g0] at d1
  rw [s3, t3, g0, g1] at d2
  rw [s1] at hsum
  rw [t1] at hsum'
  refine ⟨hsum.trans hr, shape_anti μ.2 (by omega), shape_anti μ.2 (by omega), d1, d2, ?_⟩
  rintro ⟨u1, u2⟩
  apply hne
  apply getD_ext
  intro i _
  have h2 : μ.1.getD 2 0 = lam.1.getD 2 0 := by
    rw [u1, u2] at hsum
    rw [g0, g1] at hsum'
    exact Nat.add_left_cancel (hsum.trans hsum'.symm)
  rcases i with _ | _ | _ | i
  · exact u1.trans g0.symm
  · exact u2.trans g1.symm
  · exact h2
  · rw [List.getD_eq_default _ _ (le_trans hl (by omega)), List.getD_eq_default _ _ (le_trans hl1 (by omega))]

lemma main' (r n m : ℕ) (hn : n = 3 + m) (hr : n = 6 + 3*r) : ∃ F : FunctionFamily n,
      HallFamily n n (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x))
        ([r+4,r+2,r].filter (0<·)) [r+4,r+1,r+1] := by
  classical
  subst hn
  choose PP cP h1 h2 h3 h4 using (fun p : {p // Shape (3+m) p} => mac_exists p)
  have hhom : ∀ p, MvPolynomial.IsWeightedHomogeneous wg (PP p) (3+m) := fun p => by
    rw [h2 p]; exact P_hom _
  let F : FunctionFamily (3+m) := fun p x => if h : Shape (3+m) p then ev x (PP ⟨p, h⟩) else 0
  have hF : ∀ (p : {p // Shape (3+m) p}) x, F p.1 x = ev x (PP p) := by
    intro p x; simp only [F]; rw [dif_pos p.2]
  refine ⟨F, ?_, ?_⟩
  · choose M hM1 hM2 hM3 using (fun p => lift_fin (cP p))
    choose B hB1 hB2 hB3 using (fun p : {p // Shape (3+m) p} => lift_fin (d := 3+m) (fun μ => MvPolynomial.coeff (toF μ.1) (PP p)))
    refine ⟨fun p => if h : Shape (3+m) p then M ⟨p, h⟩ else 0, fun p => if h : Shape (3+m) p then B ⟨p, h⟩ else 0, ?_, ?_⟩
    · intro p hp
      simp only [dif_pos hp]
      refine ⟨?_, ?_, hB2 _, ?_⟩
      · rw [hM1 ⟨p, hp⟩ ⟨p, hp⟩, h3]
      · intro q hq
        have hs := hM2 _ q hq
        refine ⟨hs, ?_⟩
        rw [hM1 ⟨p, hp⟩ ⟨q, hs⟩] at hq
        exact h4 ⟨p, hp⟩ ⟨q, hs⟩ hq
      · intro x
        rw [hF ⟨p, hp⟩ x]
        constructor
        · rw [hM3 _ (fun q => monomial q x), ← ev_sum_mt, ← h2]
        · rw [hB3 _ (fun q => powerSum q x)]
          conv_lhs => rw [hom_PS _ (hhom ⟨p, hp⟩), map_sum]
          apply Finset.sum_congr rfl
          intro μ _
          rw [map_smul, smul_eq_mul, ev_PS _ _ μ.2.1.2]
    · intro p q hp hq hpq
      simp only [dif_pos hp, dif_pos hq]
      simp only [mul_assoc]
      rw [hB3 ⟨p, hp⟩ (fun a => B ⟨q, hq⟩ a * macWeight (1/10) (9/10) a)]
      have hform : form (PP ⟨p, hp⟩) (PP ⟨q, hq⟩) = 0 := by
        have h5 := EE_symm (PP ⟨p, hp⟩) (PP ⟨q, hq⟩)
        rw [h1, h1, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h5
        have h6 : eps (3+m) p - eps (3+m) q ≠ 0 := by
          intro h
          exact hpq (congrArg Subtype.val (eps_inj ⟨p, hp⟩ ⟨q, hq⟩ (sub_eq_zero.1 h)))
        apply mul_left_cancel₀ h6
        linear_combination h5
      rw [← hform]
      conv_rhs => rw [hom_PS _ (hhom ⟨p, hp⟩), map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro μ _
      rw [map_smul, LinearMap.smul_apply, PS, form_monomial, hB1, WW_toF _ μ.2.1.2, smul_eq_mul]
      ring
  · -- the outside part
    have hs1 : Shape (3+m) ([r+4,r+2,r].filter (0<·)) := by
      rcases r with _ | r
      · refine ⟨⟨by simp, by simp⟩, by simp; omega⟩
      · refine ⟨⟨by simp, by simp⟩, by simp; omega⟩
    have hs2 : Shape (3+m) [r+4,r+1,r+1] := ⟨⟨by simp, by simp⟩, by simp; omega⟩
    have hl1 : ([r+4,r+2,r].filter (0<·)).length ≤ 3 := List.length_filter_le _ _
    have g0 : ([r+4,r+2,r].filter (0<·)).getD 0 0 = 4 + r := by rcases r with _ | r <;> simp <;> omega
    have g1 : ([r+4,r+2,r].filter (0<·)).getD 1 0 = 2 + r := by rcases r with _ | r <;> simp <;> omega
    have g2 : ([r+4,r+2,r].filter (0<·)).getD 2 0 = 0 + r := by rcases r with _ | r <;> simp
    have k0 : [r+4,r+1,r+1].getD 0 0 = 4 + r := by simp; omega
    have k1 : [r+4,r+1,r+1].getD 1 0 = 1 + r := by simp; omega
    have k2 : [r+4,r+1,r+1].getD 2 0 = 1 + r := by simp; omega
    have hl2 : [r+4,r+1,r+1].length ≤ 3 := by simp
    generalize hlam : ([r+4,r+2,r].filter (0<·)) = lam at *
    generalize hmu : [r+4,r+1,r+1] = mu at *
    have R1 := restr_gen r ⟨lam, hs1⟩ (cP ⟨lam, hs1⟩) (h3 _) 4 2 0 hl1 g0 g1 g2
      (Submodule.span ℝ {ms 4 1 1, ms 3 3 0, ms 3 2 1, ms 2 2 2}) (by
        intro μ hne hc hl
        obtain ⟨w1, w2, w3, w4, w5, w6⟩ := cls_data hr ⟨lam, hs1⟩ μ hl1 hl g0 g1 (h4 _ _ hc) hne
        have hcases := nat_cls1 _ _ _ r w1 w2 w3 w4 w5 w6
        rcases hcases with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
        · exact ⟨4, 1, 1, v1, v2, v3, Submodule.subset_span (by simp)⟩
        · exact ⟨3, 3, 0, v1, v2, v3, Submodule.subset_span (by simp)⟩
        · exact ⟨3, 2, 1, v1, v2, v3, Submodule.subset_span (by simp)⟩
        · exact ⟨2, 2, 2, v1, v2, v3, Submodule.subset_span (by simp)⟩)
    have R2 := restr_gen r ⟨mu, hs2⟩ (cP ⟨mu, hs2⟩) (h3 _) 4 1 1 hl2 k0 k1 k2
      (Submodule.span ℝ {ms 3 2 1, ms 2 2 2}) (by
        intro μ hne hc hl
        obtain ⟨w1, w2, w3, w4, w5, w6⟩ := cls_data hr ⟨mu, hs2⟩ μ hl2 hl k0 k1 (h4 _ _ hc) hne
        have hcases := nat_cls2 _ _ _ r w1 w2 w3 w4 w5 w6
        rcases hcases with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
        · exact ⟨3, 2, 1, v1, v2, v3, Submodule.subset_span (by simp)⟩
        · exact ⟨2, 2, 2, v1, v2, v3, Submodule.subset_span (by simp)⟩)
    obtain ⟨κ1, hκ1, g, hg, hev1⟩ := R1
    obtain ⟨κ2, hκ2, g', hg', hev2⟩ := R2
    rw [← h2] at hev1 hev2
    obtain ⟨a, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 hg
    obtain ⟨b, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hz2
    obtain ⟨c', d', rfl⟩ := Submodule.mem_span_pair.1 hg'
    have hG1 : ∀ x : Vars 3, ev x (PP ⟨lam, hs1⟩) = e3 x^r * (κ1 * G420 a b c d x) := by
      intro x; rw [hev1]; simp only [G420, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hG2 : ∀ x : Vars 3, ev x (PP ⟨mu, hs2⟩) = e3 x^r * (κ2 * G411 c' d' x) := by
      intro x; rw [hev2]; simp only [G411, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨rfl, rfl, rfl, rfl⟩ := coef420 a b c d (fun x hx hx0 hs =>
      eigen3 r lam hl1 4 2 0 g0 g1 g2 _ (h1 ⟨lam, hs1⟩) κ1 hκ1 _ hG1 x hx hx0 hs)
    obtain ⟨rfl, rfl⟩ := coef411 c' d' (fun x hx hx0 hs =>
      eigen3 r mu hl2 4 1 1 k0 k1 k2 _ (h1 ⟨mu, hs2⟩) κ2 hκ2 _ hG2 x hx hx0 hs)
    have hf1 : (fun x : Vars 3 => F lam (pad x)) = fun x => e3 x^r * (κ1 * G420 (11/182) (11/182) (1143098/9092629) (9017832011/180379574102) x) := by
      funext x; rw [hF ⟨lam, hs1⟩, ev_pad, hG1]
    have hf2 : (fun x : Vars 3 => F mu (pad x)) = fun x => e3 x^r * (κ2 * G411 (222/991) (407/90181) x) := by
      funext x; rw [hF ⟨mu, hs2⟩, ev_pad, hG2]
    have e1 : e3 (fun _ => 1) = 1 := by simp [e3]
    have q1 : 0 < G420 (11/182) (11/182) (1143098/9092629) (9017832011/180379574102) (fun _ => 1) := by
      simp only [G420, ms_one]; norm_num
    have q2 : 0 < G411 (222/991) (407/90181) (fun _ => 1) := by
      simp only [G411, ms_one]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun hf1 (fun _ => 1)
      simp only at this ⊢
      rw [this, e1]; positivity
    · have := congrFun hf2 (fun _ => 1)
      simp only at this ⊢
      rw [this, e1]; positivity
    · have hD : normalized (fun x : Vars 3 => F lam (pad x)) - normalized (fun x : Vars 3 => F mu (pad x)) = fun x => e3 x^r * D0 x := by
        rw [hf1, hf2]
        funext x
        simp only [normalized, Pi.sub_apply, e1, one_pow, one_mul, D0]
        field_simp
      change ¬ InSemiring (@monomial 3) (normalized (fun x : Vars 3 => F lam (pad x)) - normalized (fun x : Vars 3 => F mu (pad x)))
      rw [hD]
      exact not_semi r D0 D0_cont D0_hom D0_neg

end Prove2MeCKSMacdonald.Proof_all_rectangular_translates

open Prove2MeCKSMacdonald.Proof_all_rectangular_translates

theorem Prove2MeCKSMacdonald.all_rectangular_translates (r : ℕ) :
    ∃ F : FunctionFamily (6+3*r),
      HallFamily (6+3*r) (6+3*r) (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x))
        ([r+4,r+2,r].filter (0<·)) [r+4,r+1,r+1] := by
  exact main' r (6+3*r) (3+3*r) (by omega) rfl
