import Conjectures.PCFCompleteTotals

/-! Application to a family of tests without any small-set restrictions. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] {N S : V → Finset V}

theorem local_incidence (sn : Simple N) (sub : ∀ y, S y ⊆ N y)
    (U : Finset V) (x : V) :
    incidence (U.image S) x ⊆ ((N x) ∩ U).image S := by
  intro T h
  obtain ⟨hT,hx⟩ := mem_filter.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
  exact mem_image.mpr ⟨v,mem_inter.mpr ⟨sn.symm (sub v hx),hv⟩,rfl⟩

theorem local_count (sn : Simple N) (sub : ∀ y, S y ⊆ N y)
    (U : Finset V) (x : V) : (incidence (U.image S) x).card ≤ (N x).card :=
  (card_le_card (local_incidence sn sub U x)).trans
    (card_image_le.trans (card_le_card inter_subset_left))

variable [Fintype V] [Fintype C] [DecidableEq C] {A : V → Finset C}
  {γ ξ K : ℝ} {Q₀ Q : ℕ}

theorem tests_only (partialLists : Partial γ ξ K Q₀) (hξ : 0 < ξ)
    (sn : Simple N) (hn : ∀ x, (N x).card ≤ Q) (hq : Q₀ ≤ Q)
    (ha : ∀ x, Q < (A x).card) (T : Finset (Finset V))
    (tests : ∀ S ∈ T, K * Real.log Q ≤ (S.card:ℝ) ∧ S.card ≤ Q)
    (inc : ∀ x, (incidence T x).card ≤ Q) :
    ∃ c : V → C, Coloring N A c ∧ ∀ S ∈ T, γ*S.card ≤ ((witnesses c S).card:ℝ) := by
  obtain ⟨A',sub,size⟩ := reduce_lists Q (fun x => (ha x).le)
  have data : Data N A' T ∅ Q 0 0 K ξ :=
    ⟨sn,hn,size,tests,inc,by simp,by simp [incidence],Nat.zero_le _,Nat.zero_le _,
      by simp; positivity⟩
  obtain ⟨f,hf⟩ := partialLists N A' T ∅ Q 0 0 hq data
  have step : CanFill N A (fun _ => True) := by
    intro g _ x _
    exact ⟨∅, by simpa using (hn x).trans_lt (ha x),fun _ _ => trivial⟩
  obtain ⟨g,pg,_,keep,full⟩ := fill sn step univ (hf.proper.enlarge sub) trivial
  obtain ⟨c,hc,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨c,hc,fun S hs => keep.test (hf.tests S hs)⟩

end PCF
