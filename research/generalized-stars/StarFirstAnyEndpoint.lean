import StarFirstAnyLower
import StarNestedLower

/-!
# The endpoint suffixes

A sum modulo n gives the full last suffix, even when the final
branching degree does not divide n. At the first split use the
constant words on all complete blocks of symbols.
-/

namespace Stars.FirstAny
open Finset

variable {r n b q : ℕ} {d : ℕ → ℕ}

/-- Leave any one coordinate until last. The cyclic sum restriction
permits exactly the prescribed number of values for it. -/
theorem final_suffix (rank : r = b+1) (lo : 1 ≤ b) (split : 1 < d b)
    (fit : d b ≤ n) : n^b * d b ≤ relationMaximum r n d := by
  obtain ⟨R, card, _, cost⟩ := Nested.cyclic (le_refl n) (by omega) fit
    (C := (univ : Finset (Fin r))) ⟨⟨0,by omega⟩,mem_univ _⟩
  apply (relationMaximum_isGreatest r n d ⟨b,mem_Ico.mpr ⟨lo,by omega⟩,split⟩).2
  refine ⟨R, ?_, by simpa [rank] using card⟩
  intro l nd all
  have len : l.length = b+1 := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin, rank]
  let y := l[b]'(by omega)
  have cover : univ = insert y (l.take b).toFinset := by
    have h := List.take_succ_eq_append_getElem (l := l) (i := b) (by omega)
    rw [← len, List.take_length] at h
    simpa only [all, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, union_singleton, y] using congrArg List.toFinset h
  have known : univ.erase y ⊆ (l.take b).toFinset := by
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    rw [cover] at mem
    exact (mem_insert.mp mem).resolve_left ne
  refine ⟨b, b+1, lo, by omega, by rw [Fintype.card_fin,rank], split, y, ?_, ?_⟩
  · exact List.getElem?_eq_getElem (by omega)
  simpa [blockProduct] using Finset.sup_le_iff.mp
    ((peak_mono R known y).trans (cost y (mem_univ _)))

/-- A constant word is determined by any single coordinate. -/
theorem first_blocks (hi : 1 < r) (split : 1 < d 1)
    (fit : q * blockProduct d 1 r ≤ n) :
    q * blockProduct d 1 r ^ r ≤ relationMaximum r n d := by
  let f : Fin q → Fin r → Fin q := fun i _ => i
  have inj : Function.Injective f := fun _ _ e => congrFun e ⟨0,by omega⟩
  have code : Determines (univ.image f) 1 := by
    intro S size x hx y hy same
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact congrArg f (show i = j from same k hk)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin q × Fin (blockProduct d 1 r)) (β := Fin n) (by simpa using fit)
  have best := (relationMaximum_isGreatest r n d ⟨1,mem_Ico.mpr ⟨le_rfl,hi⟩,split⟩).2
    (lower_from_code d 1 le_rfl hi split _ code e)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using best

/-- At the last level the first suffix is the only term that may
exceed the relation maximum. Complete blocks attain its rounded value. -/
theorem endpoint_terms (rank : r = b+1)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    let D := d 1 * d b
    let M := relationMaximum r n d
    formula r n b 1 (d 1) (d b) ≤ max (n * D^b) M ∧
      (n / D * D) * D^b ≤ M ∧
      max (markedPair r n b (d 1) (d b)) (n^b * d b) ≤ M := by
  obtain ⟨_,hi,split⟩ := (active 1).mp (by simp)
  have eq := (FourTail.two_products pos ab active).1
  have pref := first_blocks hi split (Nat.div_mul_le_self n (blockProduct d 1 r))
  rw [eq,rank,pow_succ', ← mul_assoc] at pref
  have suffix := final_suffix rank (by omega) ((active b).mp (by simp)).2.2
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < d 1)).trans fit)
  have mark := pair_lower pos ab active fit
  refine ⟨?_, by rw [rank]; exact pref, max_le mark suffix⟩
  unfold formula
  refine max_le (max_le ?_ (mark.trans (le_max_right _ _)))
    ((max_le (by simpa only [pow_one] using suffix)
      (paired_lower rank pos ab active fit)).trans (le_max_right _ _))
  apply le_trans _ (le_max_left _ _)
  simp only [prefixValue, show r-1 = b by omega,
    show min (b+1) b = b by omega, show r-b = 1 by omega, pow_one, le_refl]

theorem endpoint_lower (rank : r = b+1)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    formula r n b 1 (d 1) (d b) ≤ 2 * relationMaximum r n d := by
  obtain ⟨upper,blocks,_⟩ := endpoint_terms rank pos ab active fit
  let D := d 1 * d b
  have positive : 0 < D := Nat.mul_pos (pos 1 (mem_Ico.mpr (by omega)))
    (pos b (mem_Ico.mpr (by omega)))
  have rem : n < (n / D + 1) * D :=
    (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at rem
  have full : D ≤ n / D * D := Nat.le_mul_of_pos_left _ (Nat.div_pos fit positive)
  refine upper.trans (max_le ?_ (by omega))
  have le := Nat.mul_le_mul_right (D^b) (show n ≤ 2 * (n/D * D) by omega)
  rw [mul_assoc] at le
  exact le.trans (Nat.mul_le_mul_left _ blocks)

end Stars.FirstAny
