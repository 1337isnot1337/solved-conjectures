import BoyerForts

/-!
# Counting blocked sets by their intersection with the smaller side of a cut

For a fixed independent set on the smaller side, count the blue vertices on the
opposite side by choosing them outside a reserved set. Intersecting with the
smaller side recovers the independent set, so all these counts can be added.
-/

namespace Boyer

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With `S` fixed, every choice of `k - m` vertices in `Aᶜ ∖ R` gives a distinct
blocked set meeting `A` in exactly `S`. -/
private theorem count_fiber {A S R : Finset V} {k m : ℕ}
    (hS : S ⊆ A) (hs : S.card = m) (hm : m ≤ k)
    (hR : R ⊆ Aᶜ) (hr : R.card ≤ m) (hf : IsFort G ((A \ S) ∪ R)) :
    (Aᶜ.card - m).choose (k - m) ≤
      ((blockedSets G k).filter (fun Y => Y ∩ A = S)).card := by
  calc
    _ ≤ (powersetCard (k - m) (Aᶜ \ R)).card := by
      rw [card_powersetCard, card_sdiff_of_subset hR]
      exact Nat.choose_le_choose _ (Nat.sub_le_sub_left hr _)
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun U => S ∪ U)
      · intro U hU
        obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
        obtain ⟨hub, hur⟩ := subset_sdiff.mp hu
        have hua : Disjoint U A := subset_compl_iff_disjoint_right.mp hub
        have hsu : Disjoint S U := disjoint_of_subset_left hS hua.symm
        have hsr : Disjoint S R :=
          disjoint_of_subset_left hS (subset_compl_iff_disjoint_right.mp hR).symm
        refine mem_filter.mpr ⟨(mem_blockedSets G).mpr ⟨?_, _, hf, ?_⟩, ?_⟩
        · rw [card_union_of_disjoint hsu, hs, hc, Nat.add_sub_of_le hm]
        · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨disjoint_sdiff_self_right, hsr⟩,
            hua.disjoint_sdiff_right, hur⟩
        · rw [union_inter_distrib_right, inter_eq_left.mpr hS,
            disjoint_iff_inter_eq_empty.mp hua, union_empty]
      · have recover (U : Finset V) (hU : U ∈ powersetCard (k - m) (Aᶜ \ R)) :
            (S ∪ U) ∩ Aᶜ = U := by
          rw [union_inter_distrib_right,
            disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hS disjoint_compl_right),
            inter_eq_left.mpr (subset_sdiff.mp (mem_powersetCard.mp hU).1).1, empty_union]
        intro U hU U' hU' heq
        exact (recover U hU).symm.trans
          ((congrArg (fun Y : Finset V => Y ∩ Aᶜ) heq).trans (recover U' hU'))

/-- Count a single level of the variation construction. The auxiliary graph
may live on any subset `W` of `A`. -/
theorem count_variations (A W : Finset V) (hW : W ⊆ A)
    (H : SimpleGraph ↥W) [DecidableRel H.Adj]
    (hfort : ∀ S : Finset ↥W, H.IsIndepSet ↑S → S.card < A.card →
      ∃ R : Finset V, R ⊆ Aᶜ ∧ R.card ≤ S.card ∧ IsFort G ((A \ S.image Subtype.val) ∪ R))
    (k m : ℕ) (hm : m ≤ k) (hmA : m < A.card) :
    (H.indepSetFinset m).card * (Aᶜ.card - m).choose (k - m) ≤
      ((blockedSets G k).filter (fun Y => (Y ∩ A).card = m)).card := by
  let F := (H.indepSetFinset m).image (fun S => S.image Subtype.val)
  have hF : F.card = (H.indepSetFinset m).card :=
    card_image_of_injective _ (image_injective Subtype.val_injective)
  calc
    _ = ∑ _ ∈ F, (Aᶜ.card - m).choose (k - m) := by rw [sum_const, smul_eq_mul, hF]
    _ ≤ ∑ S ∈ F, ((blockedSets G k).filter (fun Y => Y ∩ A = S)).card := by
      apply sum_le_sum
      intro S hS
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      obtain ⟨hi, hc⟩ := mem_indepSetFinset_iff.mp hT
      obtain ⟨R, hR, hr, hf⟩ := hfort T hi (hc ▸ hmA)
      apply count_fiber G _ _ hm hR (hr.trans_eq hc) hf
      · intro v hv
        obtain ⟨w, _, rfl⟩ := mem_image.mp hv
        exact hW w.property
      · rw [card_image_of_injective _ Subtype.val_injective, hc]
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter (blockedSets G k) F (fun Y => Y ∩ A)]
      apply card_le_card
      intro Y hY
      obtain ⟨hy, hmem⟩ := mem_filter.mp hY
      obtain ⟨T, hT, he⟩ := mem_image.mp hmem
      exact mem_filter.mpr ⟨hy, by
        rw [← he, card_image_of_injective _ Subtype.val_injective,
          (mem_indepSetFinset_iff.mp hT).card_eq]⟩

/-- Different levels have different intersection sizes with `A`, so their
contributions are disjoint even when their forts overlap. -/
theorem sum_variations (A W : Finset V) (hW : W ⊆ A)
    (H : SimpleGraph ↥W) [DecidableRel H.Adj]
    (hfort : ∀ S : Finset ↥W, H.IsIndepSet ↑S → S.card < A.card →
      ∃ R : Finset V, R ⊆ Aᶜ ∧ R.card ≤ S.card ∧ IsFort G ((A \ S.image Subtype.val) ∪ R))
    (k : ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, m ≤ k ∧ m < A.card) :
    ∑ m ∈ I, (H.indepSetFinset m).card * (Aᶜ.card - m).choose (k - m) ≤
      (blockedSets G k).card := by
  calc
    _ ≤ ∑ m ∈ I, ((blockedSets G k).filter (fun Y => (Y ∩ A).card = m)).card :=
      sum_le_sum fun m hm => count_variations G A W hW H hfort k m (hI m hm).1 (hI m hm).2
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter (blockedSets G k) I (fun Y => (Y ∩ A).card)]
      exact card_filter_le _ _

/-- A fort of size at most `k` leaves at least `n - k` vertices available. -/
theorem count_small_fort {A : Finset V} {k t : ℕ} (hn : Fintype.card V = 2 * k + t)
    (ha : A.card ≤ k) (hf : IsFort G A) :
    (k + t).choose k ≤ (blockedSets G k).card := by
  calc
    _ ≤ (powersetCard k Aᶜ).card := by
      rw [card_powersetCard, card_compl]
      exact Nat.choose_le_choose _ (by omega)
    _ ≤ _ := by
      apply card_le_card
      intro Y hY
      obtain ⟨hy, hc⟩ := mem_powersetCard.mp hY
      exact (mem_blockedSets G).mpr ⟨hc, A, hf, subset_compl_iff_disjoint_right.mp hy⟩

end Boyer
