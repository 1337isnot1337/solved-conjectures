import Conjectures.YanPengSparsePerfection.Basic

/-!
# A lopsided local lemma in counting form
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

/-- Outcomes of `Ω` avoiding all events indexed by `S`. -/
def avoid (Ω : Finset X) (A : ι → Finset X) (S : Finset ι) : Finset X :=
  Ω.filter (fun g => ∀ j ∈ S, g ∉ A j)

theorem avoid_empty (Ω : Finset X) (A : ι → Finset X) : avoid Ω A ∅ = Ω := by
  ext g; simp [avoid]

theorem avoid_anti (Ω : Finset X) (A : ι → Finset X) {S S' : Finset ι} (h : S' ⊆ S) :
    avoid Ω A S ⊆ avoid Ω A S' := by
  intro g hg
  simp only [avoid, mem_filter] at hg ⊢
  exact ⟨hg.1, fun j hj => hg.2 j (h hj)⟩

theorem avoid_subset (Ω : Finset X) (A : ι → Finset X) (S : Finset ι) : avoid Ω A S ⊆ Ω :=
  filter_subset _ _

/-- Removing the events of `S₁` from `avoid S₂` loses at most their mass. -/
theorem card_avoid_ge (Ω : Finset X) (A : ι → Finset X) (S₁ S₂ : Finset ι) :
    ((avoid Ω A S₂).card : ℝ) - ∑ j ∈ S₁, ((A j ∩ avoid Ω A S₂).card : ℝ) ≤
      (avoid Ω A (S₁ ∪ S₂)).card := by
  have hsub : avoid Ω A S₂ ⊆ avoid Ω A (S₁ ∪ S₂) ∪ S₁.biUnion (fun j => A j ∩ avoid Ω A S₂) := by
    intro g hg
    by_cases h : g ∈ avoid Ω A (S₁ ∪ S₂)
    · exact mem_union_left _ h
    · apply mem_union_right
      simp only [avoid, mem_filter, not_and, not_forall, not_not] at h hg
      obtain ⟨j, hj, hgj⟩ := h hg.1
      rcases mem_union.1 hj with hj1 | hj2
      · exact mem_biUnion.2 ⟨j, hj1, mem_inter.2 ⟨hgj, mem_filter.2 ⟨hg.1, hg.2⟩⟩⟩
      · exact absurd hgj (hg.2 j hj2)
  have h1 := card_le_card hsub
  have h2 := card_union_le (avoid Ω A (S₁ ∪ S₂)) (S₁.biUnion (fun j => A j ∩ avoid Ω A S₂))
  have h3 := card_biUnion_le (s := S₁) (t := fun j => A j ∩ avoid Ω A S₂)
  have : ((avoid Ω A S₂).card : ℝ) ≤ (avoid Ω A (S₁ ∪ S₂)).card +
      ∑ j ∈ S₁, ((A j ∩ avoid Ω A S₂).card : ℝ) := by
    have h4 : (avoid Ω A S₂).card ≤ (avoid Ω A (S₁ ∪ S₂)).card +
        ∑ j ∈ S₁, (A j ∩ avoid Ω A S₂).card := by omega
    exact_mod_cast h4
  linarith

/-- The lopsided local lemma (counting version). -/
theorem lll (Ω : Finset X) (I : Finset ι) (A : ι → Finset X) (nbr : ι → ι → Prop)
    [DecidableRel nbr] (p : ι → ℝ) (hΩ : 0 < Ω.card)
    (hA : ∀ i ∈ I, ((A i ∩ Ω).card : ℝ) ≤ p i * Ω.card)
    (hp1 : ∀ i ∈ I, p i ≤ 1 / 4)
    (hsum : ∀ i ∈ I, ∑ j ∈ I.filter (nbr i), p j ≤ 1 / 4)
    (hneg : ∀ i ∈ I, ∀ S ⊆ I, i ∉ S → (∀ j ∈ S, ¬ nbr i j) →
      ((A i ∩ avoid Ω A S).card : ℝ) * Ω.card ≤ (A i ∩ Ω).card * (avoid Ω A S).card) :
    (avoid Ω A I).Nonempty := by
  have hΩr : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ
  have key : ∀ k : ℕ, ∀ S ⊆ I, S.card = k → 0 < ((avoid Ω A S).card : ℝ) ∧
      ∀ i ∈ I, i ∉ S → ((A i ∩ avoid Ω A S).card : ℝ) ≤ 2 * p i * (avoid Ω A S).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro S hSI hSk
    -- the bound
    have hbound : ∀ i ∈ I, i ∉ S → ((A i ∩ avoid Ω A S).card : ℝ) ≤
        2 * p i * (avoid Ω A S).card := by
      intro i hi hiS
      set S₁ := S.filter (nbr i) with hS₁
      set S₂ := S.filter (fun j => ¬ nbr i j) with hS₂
      have hS₂I : S₂ ⊆ I := (filter_subset _ _).trans hSI
      have hneg2 := hneg i hi S₂ hS₂I (fun h => hiS (mem_filter.1 h).1)
        (fun j hj => (mem_filter.1 hj).2)
      have hA2 : ((A i ∩ avoid Ω A S₂).card : ℝ) ≤ p i * (avoid Ω A S₂).card := by
        have h1 := mul_le_mul_of_nonneg_right (hA i hi) (Nat.cast_nonneg (avoid Ω A S₂).card)
        have h2 : ((A i ∩ avoid Ω A S₂).card : ℝ) * Ω.card ≤ p i * (avoid Ω A S₂).card * Ω.card := by
          nlinarith
        exact le_of_mul_le_mul_right h2 hΩr
      have hsubS : avoid Ω A S ⊆ avoid Ω A S₂ := avoid_anti Ω A (filter_subset _ _)
      have hAS : ((A i ∩ avoid Ω A S).card : ℝ) ≤ (A i ∩ avoid Ω A S₂).card := by
        exact_mod_cast card_le_card (inter_subset_inter_left hsubS)
      have hp0 : 0 ≤ p i := by
        have := hA i hi
        by_contra h
        push Not at h
        have : p i * Ω.card < 0 := mul_neg_of_neg_of_pos h hΩr
        linarith [Nat.cast_nonneg (α := ℝ) (A i ∩ Ω).card]
      by_cases hS1 : S₁ = ∅
      · have hS2eq : S₂ = S := by
          ext j
          simp only [hS₂, mem_filter, and_iff_left_iff_imp]
          intro hj hn
          have : j ∈ S₁ := mem_filter.2 ⟨hj, hn⟩
          rw [hS1] at this; exact notMem_empty j this
        rw [hS2eq] at hA2
        have : 0 ≤ p i * (avoid Ω A S).card := mul_nonneg hp0 (Nat.cast_nonneg _)
        linarith
      · have hlt : S₂.card < k := by
          rw [← hSk]
          apply card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨filter_subset _ _, fun heq => hS1 ?_⟩
          ext j
          simp only [hS₁, mem_filter, notMem_empty, iff_false, not_and]
          intro hj hn
          have : j ∈ S₂ := heq ▸ hj
          exact absurd hn (mem_filter.1 this).2
        obtain ⟨_, ihb⟩ := ih S₂.card hlt S₂ hS₂I rfl
        have hunion : S₁ ∪ S₂ = S := filter_union_filter_not_eq _ _
        have hge := card_avoid_ge Ω A S₁ S₂
        rw [hunion] at hge
        have hsum1 : ∑ j ∈ S₁, ((A j ∩ avoid Ω A S₂).card : ℝ) ≤
            ∑ j ∈ S₁, 2 * p j * (avoid Ω A S₂).card := by
          refine sum_le_sum fun j hj => ?_
          have hjS := (mem_filter.1 hj)
          exact ihb j (hSI hjS.1) (fun h => (mem_filter.1 h).2 hjS.2)
        have hsum2 : ∑ j ∈ S₁, p j ≤ 1 / 4 := by
          calc ∑ j ∈ S₁, p j ≤ ∑ j ∈ I.filter (nbr i), p j := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro j hj
                  have := mem_filter.1 hj
                  exact mem_filter.2 ⟨hSI this.1, this.2⟩
                · intro j hj _
                  have hjI := (mem_filter.1 hj).1
                  have := hA j hjI
                  by_contra h
                  push Not at h
                  have : p j * Ω.card < 0 := mul_neg_of_neg_of_pos h hΩr
                  linarith [Nat.cast_nonneg (α := ℝ) (A j ∩ Ω).card]
            _ ≤ 1 / 4 := hsum i hi
        have hsum3 : ∑ j ∈ S₁, 2 * p j * ((avoid Ω A S₂).card : ℝ) =
            2 * (∑ j ∈ S₁, p j) * (avoid Ω A S₂).card := by
          rw [mul_sum, sum_mul]
        have hhalf : ((avoid Ω A S₂).card : ℝ) ≤ 2 * (avoid Ω A S).card := by
          have h0 : (0 : ℝ) ≤ (avoid Ω A S₂).card := Nat.cast_nonneg _
          nlinarith
        nlinarith
    refine ⟨?_, hbound⟩
    -- positivity
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · rw [hS, avoid_empty]; exact hΩr
    · have hlt : (S.erase j).card < k := by rw [← hSk]; exact card_erase_lt_of_mem hj
      obtain ⟨hpos, hb⟩ := ih _ hlt (S.erase j) ((erase_subset _ _).trans hSI) rfl
      have hjI := hSI hj
      have hb2 := hb j hjI (notMem_erase j S)
      have hge := card_avoid_ge Ω A {j} (S.erase j)
      rw [sum_singleton, singleton_union, insert_erase hj] at hge
      have := hp1 j hjI
      nlinarith
  exact card_pos.1 (by exact_mod_cast (key I.card I (subset_refl _) rfl).1)

end YanPengSparsePerfection
