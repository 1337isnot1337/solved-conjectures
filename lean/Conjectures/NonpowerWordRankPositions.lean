import Conjectures.NonpowerWordInfiniteRanks

/-! A marked positive piece occupies a rank. Two positive pieces with
distinct birth indices occupy distinct ranks, even if their sizes tie. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : RankSpace} {s : Finset ℕ} {i j : ℕ}

theorem last_rank (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (hi : 0 < x i)
    (hs : ∀ a, a ∈ s ↔ x i ≤ x a) :
    rankAt x (s.card-1) = x i := by
  have hmem := (hs i).mpr le_rfl
  have hp := card_pos.mpr (show s.Nonempty from ⟨i,hmem⟩)
  refine le_antisymm ?_ ((rankAt_level hx hn hi hs _).mpr (by omega))
  refine csSup_le (show (rankWitness x (s.card-1)).Nonempty from
    ⟨0,rankWitness_zero hn _⟩) ?_
  rintro a ⟨_,I,hc,h⟩
  by_contra! ha
  have hsub : I ⊆ s.erase i := by
    intro m hm
    have hlt := ha.trans_le (h m hm)
    exact mem_erase.mpr ⟨ne_of_apply_ne x hlt.ne',(hs m).mpr hlt.le⟩
  have hb := card_le_card hsub
  rw [card_erase_of_mem hmem] at hb
  omega

theorem rank_exists (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (hi : 0 < x i) :
    ∃ k, rankAt x k = x i := by
  obtain ⟨s,hs⟩ := finite_level hx hi
  exact ⟨_,last_rank hx hn hi hs⟩

theorem rank_pair_exists (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (hi : 0 < x i)
    (hj : 0 < x j) (hne : i ≠ j) :
    ∃ k l : ℕ, k ≠ l ∧ rankAt x k = x i ∧ rankAt x l = x j := by
  by_cases he : x i = x j
  · obtain ⟨s,hs⟩ := finite_level hx hi
    have hmi := (hs i).mpr le_rfl
    have hmj := mem_erase.mpr ⟨hne.symm,(hs j).mpr he.le⟩
    have hp := card_pos.mpr (show (s.erase i).Nonempty from ⟨j,hmj⟩)
    rw [card_erase_of_mem hmi] at hp
    refine ⟨s.card-1,s.card-2,by omega,last_rank hx hn hi hs,?_⟩
    rw [← he]
    refine le_antisymm ?_ ((rankAt_level hx hn hi hs _).mpr (by omega))
    refine csSup_le (show (rankWitness x (s.card-2)).Nonempty from
      ⟨0,rankWitness_zero hn _⟩) ?_
    rintro a ⟨_,I,hc,h⟩
    by_contra! ha
    have hsub : I ⊆ (s.erase i).erase j := by
      intro m hm
      have hlt := ha.trans_le (h m hm)
      have hlt' := he.symm.trans_lt hlt
      exact mem_erase.mpr ⟨ne_of_apply_ne x hlt'.ne',mem_erase.mpr
        ⟨ne_of_apply_ne x hlt.ne',(hs m).mpr hlt.le⟩⟩
    have hb := card_le_card hsub
    rw [card_erase_of_mem hmj,card_erase_of_mem hmi] at hb
    omega
  obtain ⟨k,hk⟩ := rank_exists hx hn hi
  obtain ⟨l,hl⟩ := rank_exists hx hn hj
  exact ⟨k,l,fun h => he (hk.symm.trans ((congrArg (rankAt x) h).trans hl)),hk,hl⟩

end
end FerayNonpower
