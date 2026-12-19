import Conjectures.Erdos866Labels

/-!
A triangle of even halves extends to a five-set unless the terminal
labels leave too little room. Each absent odd label can forbid at most
three possible splitting distances.
-/
namespace E866
open Finset

variable {n : ℕ} {A : Finset ℕ}

def H (d : ℕ) := 6*d+3
private def lost (n : ℕ) (A : Finset ℕ) (r : ℕ) :=
  (holes n A).image fun p => (p-r)+(r-p)

private theorem split (n : ℕ) (A : Finset ℕ) (x y z u : ℕ) :
    ∃ w, 0 < w ∧ w < H (holes n A).card ∧ (x+u+w)%2 = 1 ∧
      w ∉ lost n A (x+u) ∧ w ∉ lost n A (y+u) ∧ w ∉ lost n A (z+u) := by
  let d := (holes n A).card
  let f := fun i : ℕ => 2*i + 1 + (x+u)%2
  let S := (range (3*d+1)).image f
  let T := lost n A (x+u) ∪ lost n A (y+u) ∪ lost n A (z+u)
  have hS : S.card = 3*d+1 := by
    unfold S
    rw [card_image_of_injective _ (by intro a b h; unfold f at h; omega), card_range]
  have hL (r : ℕ) : (lost n A r).card ≤ d := card_image_le
  have hT : T.card ≤ 3*d := by
    refine (card_union_le _ _).trans ?_
    have := (card_union_le (lost n A (x+u)) (lost n A (y+u))).trans
      (Nat.add_le_add (hL _) (hL _))
    have := hL (z+u)
    omega
  obtain ⟨w, hw, ht⟩ := not_subset.mp (show ¬S ⊆ T from fun h => by
    have := card_le_card h
    omega)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  have hi' := mem_range.mp hi
  simp only [T, mem_union, not_or] at ht
  refine ⟨_, ?_, ?_, ?_, ht.1.1, ht.1.2, ht.2⟩ <;> unfold f
  · omega
  · change 2*i + 1 + (x+u)%2 < 6*d+3
    omega
  omega

private theorem allowed {x u w : ℕ} (hx : 0 < x) (hw : w < u)
    (hodd : (x+u+w)%2 = 1) (hsize : x+u+w ≤ 2*n) (h : w ∉ lost n A (x+u)) :
    x+(u-w) ∈ A ∧ x+(u+w) ∈ A := by
  have mem (p : ℕ) (hl : 1 ≤ p) (hu : p ≤ 2*n) (hp : p%2 = 1)
      (he : (p-(x+u))+(x+u-p) = w) : p ∈ A := by
    by_contra hm
    exact h (mem_image.mpr ⟨p, mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,hp⟩,hm⟩,he⟩)
  constructor <;> apply mem <;> omega

theorem extension (ha : ¬ Witness A) {a b c u : ℕ}
    (ha' : a ∈ halves n A) (hb : b ∈ halves n A) (hc : c ∈ halves n A)
    (hu : u ∈ halves n A) (hab : a < b) (hbc : b < c) (ht : c < a+b)
    (hu0 : H (holes n A).card ≤ u) :
    2*n < b+c-a + u + H (holes n A).card := by
  by_contra! h
  let x := a+b-c
  let y := a+c-b
  let z := b+c-a
  have hx : 0 < x := by unfold x; omega
  have hy : x < y := by unfold x y; omega
  have hz : y < z := by unfold y z; omega
  have h1 : x+y = 2*a := by unfold x y; omega
  have h2 : x+z = 2*b := by unfold x z; omega
  have h3 : y+z = 2*c := by unfold y z; omega
  change z + u + _ ≤ _ at h
  obtain ⟨w, hw, hw', ho, hnx, hny, hnz⟩ := split n A x y z u
  have hw0 := hw'.trans_le hu0
  obtain ⟨axu,axv⟩ := allowed hx hw0 ho (by omega) hnx
  obtain ⟨ayu,ayv⟩ := allowed (hx.trans hy) hw0 (by omega) (by omega) hny
  obtain ⟨azu,azv⟩ := allowed (hx.trans (hy.trans hz)) hw0 (by omega) (by omega) hnz
  have h4 : (u-w)+(u+w) = 2*u := by omega
  have hxy := (mem_half.mp ha').2.2
  have hxz := (mem_half.mp hb).2.2
  have hyz := (mem_half.mp hc).2.2
  have huv := (mem_half.mp hu).2.2
  rw [← h1] at hxy
  rw [← h2] at hxz
  rw [← h3] at hyz
  rw [← h4] at huv
  apply ha
  refine make hx (hx.trans hy) (hx.trans (hy.trans hz)) ?_ ?_ hy.ne (hy.trans hz).ne ?_ ?_
    hz.ne ?_ ?_ ?_ ?_ ?_ hxy hxz axu axv hyz ayu ayv azu azv huv <;> omega

end E866
