-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Obstruction.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularTestTransfer

open Finset BigOperators

namespace VincularIntegrality

noncomputable def representative (pat : OpenPattern 26) (s : Fin 8) : Option Nat := by
  classical
  exact if h : ∃ v : Fin 64, occurs (tester v) pat (sidePlacement s)
    then some (columnOf s h.choose) else none

theorem representative_spec (pat : OpenPattern 26) (s : Fin 8) (w : Fin 64) :
    (representative pat s).any (fun c => accepts c w) = true ↔
      occurs (tester w) pat (sidePlacement s) := by
  classical
  unfold representative
  split
  · rename_i h
    have hv := h.choose_spec
    have ht := cylinder_order s w h.choose
    change accepts (columnOf s h.choose) w = true ↔ _
    rw [← ht]
    constructor
    · intro he
      exact ⟨he.trans hv.1, hv.2⟩
    · intro he
      exact he.1.trans hv.1.symm
  · rename_i hn
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    exact fun hp => hn ⟨w, hp⟩

theorem representative_lt (pat : OpenPattern 26) (s : Fin 8) (c : Nat)
    (h : representative pat s = some c) : c < 64 := by
  classical
  unfold representative at h
  split at h
  · rename_i h'
    cases h
    exact side_column_bound _ _
  · contradiction

noncomputable def columnsFor (pat : OpenPattern 26) : List Nat :=
  (List.finRange 8).filterMap (representative pat)

theorem columnsFor_lt (pat : OpenPattern 26) : ∀ c ∈ columnsFor pat, c < 64 := by
  intro c hc
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp hc
  exact representative_lt pat s c hs

theorem count_on_tester (pat : OpenPattern 26)
    (restrict : ∀ w p, occurs (tester w) pat p → 0 < statistic 26 (tester w ∘ p.atPos))
    (w : Fin 64) :
    count (tester w) pat = ((columnsFor pat).filter (fun c => accepts c w)).length := by
  classical
  let hs := univ.filter (fun s : Fin 8 => occurs (tester w) pat (sidePlacement s))
  have he :
      univ.filter (occurs (tester w) pat) = hs.map ⟨sidePlacement, sidePlacement_injective⟩ := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_map, hs, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      obtain ⟨s, rfl⟩ := positive_selection w p (restrict w p h)
      exact ⟨s, h, rfl⟩
    · rintro ⟨s, h, rfl⟩
      exact h
  unfold count
  rw [he, card_map]
  unfold columnsFor
  simp only [List.filter_filterMap, List.length_filterMap_eq_countP, Option.isSome_filter,
    List.countP_eq_length_filter]
  have hl :
      ((List.finRange 8).filter (fun s => (representative pat s).any (fun c => accepts c w))).toFinset = hs := by
    ext s
    simp [hs, representative_spec]
  rw [← hl, List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]

theorem statistic_has_no_integer_expression :
    ¬ ∃ terms : List (Σ k, OpenPattern k), (∀ t ∈ terms, t.1 ≤ 26) ∧
      ∀ n (word : Fin n → Nat), Function.Injective word →
        statistic n word = (terms.map (fun t => count word t.2)).sum := by
  apply no_pattern_decomposition_of_tests statistic tester tester_injective statistic_on_tester
  rintro ⟨k, pat⟩ hk hp
  change k ≤ 26 at hk
  by_cases h : k = 26
  · subst k
    exact ⟨columnsFor pat, columnsFor_lt pat, count_on_tester pat hp⟩
  · have hlt : k < 26 := by omega
    refine ⟨[], by simp, ?_⟩
    intro w
    suffices ¬ 0 < count (tester w) pat by simp; omega
    rw [count_pos_iff]
    rintro ⟨p, hocc⟩
    have hfalse := hp w p hocc
    rw [statistic_zero_of_lt _ hlt] at hfalse
    omega

end VincularIntegrality
