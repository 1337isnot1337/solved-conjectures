import GrekosDensityDefs

/-! Grow a single translated sum to an array with P positive positions.
All coordinates are present from the start. A negative position is added
by subtracting a coordinate which has not yet occurred in the entry. -/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform

private theorem positive_sub {H : Type*} [AddCommGroup H] {m n : ℕ}
    {I K : Finset (Fin n)} (h : Disjoint I K) :
    Positive I (fun (t : Row H n) (_ : Grid m) => (∑ i ∈ I, t i) - ∑ i ∈ K, t i) := by
  intro t _ i hi c
  dsimp only
  rw [Finset.sum_update_of_mem hi, Finset.sum_update_of_notMem (Finset.disjoint_left.mp h hi),
    Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hi), Finset.sum_singleton]
  abel

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
  {pool : Finset H} {T A : Set H} {S : Fin n → Finset H}

/-- When the entry does not depend on its label, one surviving label
at a tuple suffices to restore the whole grid there. -/
private theorem reset_labels {j loss : ℕ} {f : Row H n → H}
    (h : Active pool A m S j loss (fun t _ => f t)) :
    Active pool A m S j 0 (fun t _ => f t) := by
  obtain ⟨z, U, M, hU, hsize, hM, hv⟩ := h
  refine ⟨z, U, fun _ => Finset.univ, hU, hsize, ?_, ?_⟩
  · intro t ht
    obtain ⟨w, _⟩ := (hM t ht).1
    refine ⟨⟨w, Finset.mem_univ _⟩, ?_⟩
    rw [Finset.card_univ, card_grid, Nat.sub_self, Nat.mul_zero]
  · intro t ht _ _
    obtain ⟨w, hw⟩ := (hM t ht).1
    exact hv t ht w hw

/-- Start with m positive positions. Subtract each of the P remaining
coordinates in turn, then reflect and restore all labels. -/
theorem grow (hm : 2 ≤ m) (hn : n = P m + m)
    (hS : GoodSides T A m n (N m) S) (moves : Moves pool A m S) :
    ∃ (I : Finset (Fin n)) (f : Row H n → H), I.card = P m ∧
      Positive I (fun t (_ : Grid m) => f t) ∧
      Active pool A m S (P m + 1) 0 (fun t _ => f t) := by
  obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset (Fin n)).card by simp [hn])
  let L := Finset.univ \ I
  have hL : L.card = P m := by
    unfold L
    rw [Finset.card_sdiff_of_subset hI, Finset.card_univ, Fintype.card_fin, hc, hn,
      Nat.add_sub_cancel]
  have dis : Disjoint I L :=
    Finset.disjoint_left.mpr fun _ hi hl => (Finset.mem_sdiff.mp hl).2 hi
  have input : ∀ t ∈ Fintype.piFinset S, ∀ i, t i ∈ A :=
    fun t ht i => (hS.2.1 i _ (Fintype.mem_piFinset.mp ht i)).1
  -- Until the flip, only nonemptiness of the label set matters.
  have partials (K : Finset (Fin n)) (hK : K ⊆ L) :
      Active pool A m S K.card (P m * G m)
        (fun t _ => (∑ i ∈ I, t i) - ∑ i ∈ K, t i) := by
    induction K using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Finset.sum_empty, sub_zero]
      apply moves.start
      intro t ht _
      refine ⟨I.val.map t, by simpa using hc, fun x hx => ?_, rfl⟩
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact input t ht i
    | @insert a K ha ih =>
      have hsub : K ⊆ L := (Finset.subset_insert a K).trans hK
      have hj : K.card < J m := by
        have := Finset.card_le_card hsub
        unfold J
        omega
      have step := moves.step I (fun t _ => t a) hj hc.ge (hc.le.trans (sizes hm).1)
        (positive_sub (dis.mono_right hsub)) (fun t ht _ => input t ht a)
        (loss' := P m * G m) (Or.inl rfl) (ih hsub)
      rw [Finset.card_insert_of_notMem ha]
      convert step using 1
      funext t _
      rw [Finset.sum_insert ha]
      abel
  have done := partials L (Finset.Subset.refl L)
  rw [hL] at done
  have flipped := moves.flip (show P m < J m by unfold J; omega) done
  refine ⟨L, fun t => (∑ i ∈ L, t i) - ∑ i ∈ I, t i, hL, positive_sub dis.symm, ?_⟩
  apply reset_labels (loss := P m * G m)
  simpa only [neg_sub] using flipped

end GrekosDensity
