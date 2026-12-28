import Conjectures.IntersectingFamilyDegree.Stability
import Conjectures.IntersectingFamilyDegree.Exceptions

/-!
# The linear range

There is no large counterexample with `n` at most a constant multiple of `k`: the exceptional sets
of a family that is close to a star contradict the count of `Exceptions`.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The exceptional sets at a point `z`: the members that avoid `z`, and the `(k-1)`-sets excluded
from the link of `z`. -/
lemma Counterexample.exists_exceptions {F : Finset (Finset α)} {T : Finset α} {k : ℕ}
    (h : Counterexample F T k) (hk : 3 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card α) (z : α) :
    ∃ A ℋ, Exceptions (univ.erase z) A (F.filter fun K => z ∉ K) ℋ k (Fintype.card α - 2 * k) := by
  obtain ⟨A, hAT, hA⟩ := exists_subset_card_eq (s := T.erase z) (n := k + 1) (by
    have := pred_card_le_card_erase (s := T) (a := z)
    rw [h.card_T] at this; omega)
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢, 𝒢 = F.filter fun K => z ∉ K := ⟨_, rfl⟩
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ, ℋ = (powersetCard (k - 1) (univ.erase z)).filter
    fun L => ∃ K ∈ 𝒢, Disjoint L K := ⟨_, rfl⟩
  have hV : #((univ : Finset α).erase z) = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  refine ⟨A, ℋ, ?_⟩
  rw [← h𝒢]
  refine
    { two_le := by omega
      three_le := hk
      card_V := by rw [hV]; omega
      A_sub := hAT.trans (erase_subset_erase _ (subset_univ _))
      card_A := hA
      sized := ?_
      sizedH := by rw [hℋ]; exact filter_subset _ _
      excluded := ?_
      degree_lt := ?_ }
  · intro K hK
    rw [h𝒢, mem_filter] at hK
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, hK.2⟩, h.mem_card hK.1⟩
  · intro K hK L hL hLk hd
    rw [hℋ, mem_filter, mem_powersetCard]
    exact ⟨⟨hL, hLk⟩, K, hK, hd⟩
  · intro j hj
    have hjT := mem_erase.1 (hAT hj)
    have h1 := h.large j hjT.2
    -- members through `j` and `z`
    have h2 : degree F j = degree 𝒢 j + #(F.filter fun K => j ∈ K ∧ z ∈ K) := by
      rw [degree, degree, h𝒢, filter_filter,
        ← card_filter_add_card_filter_not (s := F.filter fun K => j ∈ K) (fun K => z ∉ K),
        filter_filter, filter_filter]
      congr 2
      · ext K; simp only [mem_filter]; tauto
      · ext K; simp only [mem_filter, not_not]
    have h3 : #(F.filter fun K => j ∈ K ∧ z ∈ K) + degree ℋ j
        ≤ (Fintype.card α - 2).choose (k - 2) := by
      have e1 : #((F.filter fun K => j ∈ K ∧ z ∈ K).image fun K => K.erase z)
          = #(F.filter fun K => j ∈ K ∧ z ∈ K) := by
        refine card_image_of_injOn fun K hK K' hK' he => ?_
        have a1 := (mem_filter.1 (mem_coe.1 hK)).2.2
        have a2 := (mem_filter.1 (mem_coe.1 hK')).2.2
        have := congrArg (insert z) he
        simpa only [insert_erase a1, insert_erase a2] using this
      have hd : Disjoint ((F.filter fun K => j ∈ K ∧ z ∈ K).image fun K => K.erase z)
          (ℋ.filter fun L => j ∈ L) := by
        rw [disjoint_left]
        intro L hL hL'
        obtain ⟨K, hK, rfl⟩ := mem_image.1 hL
        rw [mem_filter] at hK
        rw [mem_filter, hℋ, mem_filter] at hL'
        obtain ⟨G, hG, hGd⟩ := hL'.1.2
        rw [h𝒢, mem_filter] at hG
        refine h.inter (mem_coe.2 hK.1) (mem_coe.2 hG.1) ?_
        rw [disjoint_left] at hGd ⊢
        intro x hx hxG
        exact hGd (mem_erase.2 ⟨fun hxz => hG.2 (hxz ▸ hxG), hx⟩) hxG
      rw [← e1, degree, ← card_union_of_disjoint hd]
      have hsub : ((F.filter fun K => j ∈ K ∧ z ∈ K).image fun K => K.erase z)
          ∪ (ℋ.filter fun L => j ∈ L)
          ⊆ (powersetCard (k - 1) (univ.erase z)).filter fun L => {j} ⊆ L := by
        intro L hL
        rw [mem_filter, singleton_subset_iff, mem_powersetCard]
        rcases mem_union.1 hL with hL | hL
        · obtain ⟨K, hK, rfl⟩ := mem_image.1 hL
          rw [mem_filter] at hK
          exact ⟨⟨erase_subset_erase _ (subset_univ _), by
            rw [card_erase_of_mem hK.2.2, h.mem_card hK.1]⟩, mem_erase.2 ⟨hjT.1, hK.2.1⟩⟩
        · rw [mem_filter, hℋ, mem_filter, mem_powersetCard] at hL
          exact ⟨hL.1.1, hL.2⟩
      refine (card_le_card hsub).trans (le_of_eq ?_)
      rw [card_supersets (singleton_subset_iff.2 (mem_erase.2 ⟨hjT.1, mem_univ _⟩)) _
        (by rw [card_singleton]; omega), hV, card_singleton]
      congr 1
    omega

/-- **The linear range.** For every constant `c` there is no counterexample with `k` large and
`2k + 2 ≤ n ≤ ck`. -/
theorem linear_range (c : ℕ) : ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, k₀ ≤ k → 2 * k + 2 ≤ Fintype.card α →
    Fintype.card α ≤ c * k → ¬ Counterexample F T k := by
  obtain ⟨ε, hε, k₁, h₁⟩ := exceptions_absurd c
  obtain ⟨k₂, h₂⟩ := stability c hε
  refine ⟨k₁ + k₂ + 3, ?_⟩
  intro α _ _ F T k hk hn hnc h
  obtain ⟨z, hz⟩ := h₂ (by omega) hn hnc h
  obtain ⟨A, ℋ, hE⟩ := h.exists_exceptions (by omega) hn z
  refine h₁ (by omega) (by omega) hE ?_
  rw [card_filter_notMem, Nat.cast_sub (degree_le_card F z)]
  have h1 : (#F : ℝ) ≤ (Fintype.card α - 1).choose (k - 1) := by
    exact_mod_cast h.card_le (by omega)
  have h2 : ((Fintype.card α - 1).choose (k - 1) : ℝ) ≤ (2 * k + (Fintype.card α - 2 * k) - 1).choose k := by
    rw [show 2 * k + (Fintype.card α - 2 * k) - 1 = Fintype.card α - 1 by omega]
    have h3 := Nat.choose_succ_right_eq (Fintype.card α - 1) (k - 1)
    rw [show k - 1 + 1 = k by omega] at h3
    have h4 : (Fintype.card α - 1).choose (k - 1) ≤ (Fintype.card α - 1).choose k := by
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k)
      rw [h3]; exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h4
  have := mul_le_mul_of_nonneg_left h2 hε.le
  linarith

end IntersectingFamilyDegree
