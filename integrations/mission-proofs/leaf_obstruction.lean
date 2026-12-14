-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_4d/hex_a1/Sol_Prove2MeSoukupMatchingComponents_leaf_obstruction.lean
-- Adapted to import the local mission definitions and use its theorem name.
-- Prove2me | solution 1 for Prove2MeSoukupMatchingComponents.leaf_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T11:59:14.227233+00:00
-- url     : https://prove2.me/submissions/e8f956d8-ef96-47ee-af69-390ebe4fafba

import Definitions.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

open scoped BigOperators

theorem Prove2MeSoukupMatchingComponents.leaf_obstruction {L U : Type*} (R : L → U → Prop) (x y : L) (hxy : x ≠ y)
    (hx : ∃ u, R x u) (hy : ∃ u, R y u) :
    ¬ Matchable R (.inl ⟨(x,y),hxy⟩) ↔
      ∃ u : U, R x u ∧ R y u ∧ ∀ v, R x v ∨ R y v → v=u := by
  have hM : Matchable R (.inl ⟨(x,y),hxy⟩) ↔ ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ R x u₁ ∧ R y u₂ := by
    constructor
    · rintro ⟨b, hb⟩
      rcases b with b | ⟨⟨u₁, u₂⟩, hu⟩
      · exact hb.elim
      · simp only [Step, FitsMatching] at hb
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨u₁, u₂, hu, h1, h2⟩
        · exact ⟨u₂, u₁, fun h => hu h.symm, h1, h2⟩
    · rintro ⟨u₁, u₂, hne, h1, h2⟩
      exact ⟨.inr ⟨(u₁, u₂), hne⟩, Or.inl ⟨h1, h2⟩⟩
  rw [hM]
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨u, hu⟩ := hx
    obtain ⟨w, hw⟩ := hy
    have hyu : ∀ v, R y v → v = u := by
      intro v hv
      by_contra h
      exact hn u v (Ne.symm h) hu hv
    have hRyu : R y u := by rw [← hyu w hw]; exact hw
    refine ⟨u, hu, hRyu, ?_⟩
    rintro v (hv | hv)
    · by_contra h
      exact hn v u h hv hRyu
    · exact hyu v hv
  · rintro ⟨u, -, -, hall⟩ ⟨u₁, u₂, hne, h1, h2⟩
    exact hne ((hall u₁ (Or.inl h1)).trans (hall u₂ (Or.inr h2)).symm)
