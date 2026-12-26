import GrekosDensityDefs

/-! Prepare an array with P positive and P negative positions.
All coordinates are present from the start. Each insertion subtracts
a coordinate that has not yet occurred in the entry. -/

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
private theorem reset_labels {j : ℕ} {f : Row H n → H}
    (h : Active pool A m S j (0, 1) (fun t _ => f t)) :
    Active pool A m S j (seed m 0) (fun t _ => f t) := by
  obtain ⟨z, U, M, hU, hsize, hM, hv⟩ := h
  refine ⟨z, U, fun _ => Finset.univ, hU, hsize, ?_, ?_⟩
  · intro t ht
    obtain ⟨w, _⟩ := (hM t ht).1
    refine ⟨⟨w, Finset.mem_univ _⟩, ?_⟩
    rw [Finset.card_univ, card_grid]
    simp [seed]
  · intro t ht _ _
    obtain ⟨w, hw⟩ := (hM t ht).1
    exact hv t ht w hw

/-- Subtract the coordinates indexed by R. Throughout this stage only
nonemptiness of the retained label sets matters. The last insertion
can also reverse signs without a separate density step. -/
private theorem subtract_positions (hS : GoodSides T A m n (N m) S)
    (moves : Moves pool A m S) {I R : Finset (Fin n)} {j : ℕ} {f : Entry H n m}
    (lo : m ≤ I.card) (hi : I.card ≤ P m) (dis : Disjoint I R)
    (budget : j + R.card ≤ J m) (pos : Positive I f) (init : Active pool A m S j (0, 1) f) :
    Active pool A m S (j + R.card) (0, 1) (fun t w => f t w - ∑ i ∈ R, t i) ∧
    (R.Nonempty → Active pool A m S (j + R.card) (0, 1) (fun t w => -(f t w - ∑ i ∈ R, t i))) := by
  induction R using Finset.induction_on with
  | empty => simpa using init
  | @insert a R ha ih =>
    rw [Finset.card_insert_of_notMem ha] at budget ⊢
    have hd := dis.mono_right (Finset.subset_insert a R)
    have hj : j + R.card < J m := by omega
    have hp : Positive I (fun t w => f t w - ∑ i ∈ R, t i) := by
      intro t w i hi' c
      dsimp only
      rw [Finset.sum_update_of_notMem (Finset.disjoint_left.mp hd hi'),
        sub_add_eq_add_sub, pos t w i hi', sub_add_eq_add_sub]
    have step := moves.step I (fun t _ => t a) hj lo hi hp
      (fun t ht _ => (hS.2.1 a _ (Fintype.mem_piFinset.mp ht a)).1)
      (loss' := (0, 1)) (Or.inl rfl) (relax (ih hd hj.le).1)
    rw [← Nat.add_assoc]
    have sum_eq (t : Row H n) : (∑ i ∈ insert a R, t i) = (∑ i ∈ R, t i) + t a := by
      rw [Finset.sum_insert ha, add_comm]
    simp only [sum_eq, ← sub_sub]
    exact ⟨step.1, fun _ => step.2⟩

/-- Choose I and K of size P. Start with m positive positions in K,
subtract I, reflect, and subtract the rest of K. Both orientations now
have P positive positions available for the grid construction. -/
theorem grow (hm : 2 ≤ m) (hn : n = 2 * P m)
    (hS : GoodSides T A m n (N m) S) (moves : Moves pool A m S) :
    ∃ (I K : Finset (Fin n)) (f : Row H n → H), I.card = P m ∧ K.card = P m ∧
      Positive I (fun t (_ : Grid m) => f t) ∧ Positive K (fun t (_ : Grid m) => -f t) ∧
      Active pool A m S (warm m) (seed m 0) (fun t _ => f t) := by
  obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq
    (show P m ≤ (Finset.univ : Finset (Fin n)).card by
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  let K := Finset.univ \ I
  have hK : K.card = P m := by
    unfold K
    rw [Finset.card_sdiff_of_subset hI, Finset.card_univ, Fintype.card_fin, hc]
    omega
  have dis : Disjoint I K :=
    Finset.disjoint_left.mpr fun _ hi hk => (Finset.mem_sdiff.mp hk).2 hi
  have hmP := (sizes hm).1
  obtain ⟨M, hM, hMc⟩ := Finset.exists_subset_card_eq (hmP.trans hK.ge)
  have start : Active pool A m S 0 (0, 1) (fun t _ => ∑ i ∈ M, t i) := by
    apply moves.start
    intro t ht _
    refine ⟨M.val.map t, by simpa using hMc, fun x hx => ?_, rfl⟩
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (hS.2.1 i _ (Fintype.mem_piFinset.mp ht i)).1
  have pos : Positive M (fun (t : Row H n) (_ : Grid m) => ∑ i ∈ M, t i) := by
    simpa only [Finset.sum_empty, sub_zero] using
      (positive_sub (H := H) (m := m) (I := M) (K := ∅) (by simp))
  have hj : P m ≤ J m := by unfold J warm; omega
  have first := subtract_positions hS moves hMc.ge (hMc.le.trans hmP)
    (dis.mono_right hM).symm (by omega) pos start
  rw [Nat.zero_add, hc] at first
  have flipped := first.2 (Finset.card_pos.mp (by omega))
  simp only [neg_sub] at flipped
  have rest : (K \ M).card = P m - m := by
    rw [Finset.card_sdiff_of_subset hM, hK, hMc]
  have last := (subtract_positions (j := P m) hS moves (hmP.trans hc.ge) hc.le
    (dis.mono_right (Finset.sdiff_subset (t := M))) (by unfold J warm; omega)
    (positive_sub (dis.mono_right hM)) flipped).1
  refine ⟨I, K, fun t => (∑ i ∈ I, t i) - ∑ i ∈ K, t i, hc, hK, positive_sub dis, ?_, ?_⟩
  · simpa only [neg_sub] using (positive_sub (H := H) (m := m) dis.symm)
  · apply reset_labels
    rw [rest] at last
    unfold warm
    convert last using 1
    funext t _
    rw [Finset.sum_sdiff_eq_sub hM]
    abel

end GrekosDensity
