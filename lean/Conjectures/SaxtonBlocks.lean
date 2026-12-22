import Conjectures.SaxtonSquarefree
import Conjectures.SaxtonCover

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- Saxton L7.2, for all finite row and column sets. -/
theorem permanent [CharZero K] (h : regular c R D) : FullPermanent c R D :=
  permanent_iff.mpr (Log.selection (fun _ _ => Nat.zero_lt_one) (regular_iff.mp h))

theorem essential_lower [Finite J] [CharZero K] {b : I → K} (h : Essential c b R D) :
    (D.card + 1) / 2 + 1 ≤ R.card := cover_lower h (fun _ _ _ _ => permanent)

def Matching (c : I → J → K) (R : Finset I) (D : Finset J) :=
  ∃ f : R → D, Function.Injective f ∧ ∀ i : R, c i (f i) ≠ 0

omit [DecidableEq I] [DecidableEq J] in
theorem Matching.size (h : Matching c R D) (hs : S ⊆ R) :
    S.card ≤ (hits c D S).card := by
  obtain ⟨f,hf,hn⟩ := h
  let e : S → R := fun i => ⟨i,hs i.property⟩
  let u : S → hits c D S := fun i =>
    ⟨f (e i),in_hits.mpr ⟨(f (e i)).property,i,i.property,hn (e i)⟩⟩
  apply card_le_card_of_injective (f:=u)
  intro i j he
  have he' : f (e i) = f (e j) := by
    apply Subtype.ext
    exact congrArg (fun t : hits c D S => t.val) he
  exact Subtype.ext (congrArg (fun k : R => k.val) (hf he'))

omit [DecidableEq J] in
theorem almost_size {T : Finset I} (ht : T ⊆ R) (hn : R.card ≤ T.card+1)
    (h : Matching c T D) (hs : S ⊆ R) : S.card ≤ (hits c D S).card+1 := by
  have hz := card_le_card (show S \ T ⊆ R \ T from sdiff_subset_sdiff hs subset_rfl)
  rw [card_sdiff_of_subset ht] at hz
  have hx : hits c D (S ∩ T) ⊆ hits c D S := by
    intro j hj
    obtain ⟨hj,i,hi,he⟩ := in_hits.mp hj
    exact in_hits.mpr ⟨hj,i,(mem_inter.mp hi).1,he⟩
  have he := (h.size (inter_subset_right (s₁:=S))).trans (card_le_card hx)
  have hl := card_sdiff_add_card_inter S T
  omega

variable {U : Type} [DecidableEq U] {d : I → U → K} {A : Finset U}

def join (c : I → J → K) (d : I → U → K) (i : I) := Sum.elim (c i) (d i)

omit [DecidableEq I] [DecidableEq J] [DecidableEq U] in
theorem join_hits (c : I → J → K) (d : I → U → K) (S : Finset I)
    (D : Finset J) (A : Finset U) :
    hits (join c d) (D.disjSum A) S = (hits c D S).disjSum (hits d A S) := by
  ext j
  cases j <;> simp [in_hits,join]

/-- Match the first block on every row and the second on all but at
most one row. This includes full term rank blocks of widths h and h-1. -/
theorem two_blocks [CharZero K] {T : Finset I} (hc : Matching c R D)
    (ht : T ⊆ R) (hn : R.card ≤ T.card+1) (hd : Matching d T A) :
    FullPermanent (join c d) R (D.disjSum A) := by
  apply permanent
  intro S hs _
  rw [join_hits,card_disjSum]
  have := hc.size hs
  have := almost_size ht hn hd hs
  omega

theorem doubled [CharZero K] (h : Matching c R D) :
    FullPermanent (join c c) R (D.disjSum D) :=
  two_blocks h subset_rfl (by omega) h

end
end Saxton
