import Conjectures.Erdos158TwoRepresentations.Boxes

/-!
# Exact multiplicity of a rectangle in B₂[2] and B₂[3] sets

This uses the reflection in boxes.md (#1909) and sharpens the
translate estimate in Farzan Ahmed Hossain's #2753.
The four sorted representations below follow the proof of
`AtMost.card_translates`. Distinct corners in the first copy can collide
as unordered representations only across a side of the rectangle.
-/

namespace Erdos158TwoRepresentations.Boxes
open Finset

def CopyAt (A : Set ℕ) (d e z : ℕ) : Prop :=
  z ∈ A ∧ z + d ∈ A ∧ z + e ∈ A ∧ z + d + e ∈ A

/-- The two-representation case of the reflection argument from boxes.md.
The first three reflected pairs have strictly increasing smaller entries. -/
theorem AtMost.unique_copy {A : Set ℕ} (hA : AtMost 2 A) {Z : Finset ℕ} {d e : ℕ}
    (hd : 0 < d) (hde : d < e) (hZ : ∀ z ∈ Z, CopyAt A d e z) : Z.card ≤ 1 := by
  suffices no_two : ∀ z ∈ Z, ∀ w ∈ Z, z < w → False by
    exact card_le_one.mpr fun z hz w hw =>
      le_antisymm (le_of_not_gt (no_two w hw z hz)) (le_of_not_gt (no_two z hz w hw))
  intro z hz w hw hzw
  obtain ⟨z1,z2,z3,_⟩ := hZ z hz
  obtain ⟨_,w2,w3,w4⟩ := hZ w hw
  let r := (min (z+e) (w+d), max (z+e) (w+d))
  have hr : r.1 ∈ A ∧ r.2 ∈ A := by
    unfold r
    rcases le_total (z+e) (w+d) with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨z3,w2⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨w2,z3⟩
  have h := hA.card_le {(z,w+d+e), (z+d,w+e), r} (z+w+d+e) (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨z1,w4,by dsimp; omega,by dsimp; omega⟩
    · exact ⟨z2,w3,by dsimp; omega,by dsimp; omega⟩
    · exact ⟨hr.1,hr.2,by dsimp [r]; omega,by dsimp [r]; omega⟩)
  rw [card_insert_of_notMem, card_pair] at h
  · omega
  · simp only [r, ne_eq, Prod.mk.injEq]; omega
  · simp only [r, mem_insert, mem_singleton, Prod.mk.injEq]; omega

theorem AtMost.copy_gap {A : Set ℕ} (hA : AtMost 3 A) {d e z w : ℕ}
    (hd : 0 < d) (hde : d < e) (hz : CopyAt A d e z) (hw : CopyAt A d e w)
    (hzw : z < w) : w = z + d ∨ w = z + e := by
  by_contra! hgap
  obtain ⟨z1, z2, z3, z4⟩ := hz
  obtain ⟨w1, w2, w3, w4⟩ := hw
  let s : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
  have hs : ∀ a b, a ∈ A → b ∈ A → a + b = z + w + d + e →
      (s a b).1 ∈ A ∧ (s a b).2 ∈ A ∧ (s a b).1 ≤ (s a b).2 ∧
        (s a b).1 + (s a b).2 = z + w + d + e := by
    intro a b ha hb hab
    simp only [s]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨ha, hb, h, hab⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hb, ha, h, by omega⟩
  have h4 := hA.card_le {s z (w + d + e), s (z + d) (w + e), s (z + e) (w + d),
    s (z + d + e) w} (z + w + d + e) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hs _ _ z1 w4 (by omega)
      · exact hs _ _ z2 w3 (by omega)
      · exact hs _ _ z3 w2 (by omega)
      · exact hs _ _ z4 w1 (by omega))
  have ne : ∀ a b a' b', a + b = a' + b' → a ≠ a' → a ≠ b' → s a b ≠ s a' b' := by
    intro a b a' b' h h1 h2 h3
    have := (Prod.mk.inj h3).1
    omega
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] at h4
  · omega
  · simp only [Finset.mem_singleton]
    exact ne _ _ _ _ (by omega) (by omega) (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (by omega) (by omega) (by omega),
      ne _ _ _ _ (by omega) (by omega) (by omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (by omega) (by omega) (by omega),
      ne _ _ _ _ (by omega) (by omega) (by omega),
      ne _ _ _ _ (by omega) (by omega) (by omega)⟩

/-- Every copy after the first starts at one of its two interior corners. -/
theorem AtMost.copy_bound {A : Set ℕ} (hA : AtMost 3 A) {Z : Finset ℕ} {d e : ℕ}
    (hd : 0 < d) (hde : d < e) (hZ : ∀ z ∈ Z, CopyAt A d e z) :
    Z.card ≤ if e = 2 * d then 3 else 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  let z := Z.min' hne
  have hz : z ∈ Z := min'_mem Z hne
  have step : ∀ w ∈ Z, w = z ∨ w = z + d ∨ w = z + e := by
    intro w hw
    rcases (show z ≤ w from min'_le Z _ hw).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hA.copy_gap hd hde (hZ z hz) (hZ w hw) h)
  by_cases hd' : z + d ∈ Z
  · by_cases he' : z + e ∈ Z
    · have h := hA.copy_gap hd hde (hZ _ hd') (hZ _ he') (by omega)
      rw [ite_eq_left (show e = 2 * d by omega)]
      have hsub : Z ⊆ {z, z + d, z + e} := by
        intro w hw
        simpa only [mem_insert, mem_singleton] using step w hw
      exact (card_le_card hsub).trans (by
        rw [card_insert_of_notMem, card_pair] <;> simp <;> omega)
    · have hsub : Z ⊆ {z, z + d} := by
        intro w hw
        simp only [mem_insert, mem_singleton]
        rcases step w hw with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (he' (h ▸ hw)).elim
      exact (card_le_card hsub).trans (by rw [card_pair (by omega)]; split <;> omega)
  · have hsub : Z ⊆ {z, z + e} := by
      intro w hw
      simp only [mem_insert, mem_singleton]
      rcases step w hw with h | h | h
      · exact Or.inl h
      · exact (hd' (h ▸ hw)).elim
      · exact Or.inr h
    exact (card_le_card hsub).trans (by rw [card_pair (by omega)]; split <;> omega)

theorem AtMost.card_translates_three {A : Set ℕ} (hA : AtMost 3 A)
    {Z : Finset ℕ} {d e : ℕ} (hd : 0 < d) (hde : d < e)
    (hZ : ∀ z ∈ Z, z ∈ A ∧ z + d ∈ A ∧ z + e ∈ A ∧ z + d + e ∈ A) :
    Z.card ≤ 3 :=
  (hA.copy_bound hd hde hZ).trans (by split <;> omega)

/-- At most 2g points give at most g unordered representations,
including a possible diagonal. -/
lemma atMost_of_card_le_twice {g : ℕ} (B : Finset ℕ) (hB : B.card ≤ 2*g) :
    AtMost g (B : Set ℕ) := by
  intro n
  let R := (B ×ˢ B).filter fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n
  have mem (p : ℕ × ℕ) : p ∈ R ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n := by
    simp only [R, mem_filter, mem_product, and_assoc]
  have hu : R.image Prod.fst ∪ R.image Prod.snd ⊆ B := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact ((mem p).mp hp).1
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact ((mem p).mp hp).2.1
  have diag (x) (hx : x ∈ R.image Prod.fst ∩ R.image Prod.snd) : x + x = n := by
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    obtain ⟨p, hp, h⟩ := mem_image.mp hx
    obtain ⟨q, hq, k⟩ := mem_image.mp hy
    have := ((mem p).mp hp).2.2
    have := ((mem q).mp hq).2.2
    omega
  have hi : (R.image Prod.fst ∩ R.image Prod.snd).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => by have := diag x hx; have := diag y hy; omega
  have h := card_union_add_card_inter (R.image Prod.fst) (R.image Prod.snd)
  have hfst : Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have := ((mem p).mp hp).2.2
    have := ((mem q).mp hq).2.2
    exact Prod.ext he (by omega)
  have hsnd : Set.InjOn Prod.snd (R : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have := ((mem p).mp hp).2.2
    have := ((mem q).mp hq).2.2
    exact Prod.ext (by omega) he
  rw [card_image_of_injOn hfst, card_image_of_injOn hsnd] at h
  have hR : R.card ≤ g := by have := card_le_card hu; omega
  have heq : {p : ℕ × ℕ | p.1 ∈ (B : Set ℕ) ∧ p.2 ∈ (B : Set ℕ) ∧
      p.1 ≤ p.2 ∧ p.1 + p.2 = n} = (R : Set _) := by
    ext p
    exact (mem p).symm
  rw [heq, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hR

/-- The sharp maximum is attained even using only positive integers. -/
theorem rectangle_maximum {d e : ℕ} (hd : 0 < d) (hde : d < e) :
    IsGreatest {k : ℕ | ∃ (A : Set ℕ) (Z : Finset ℕ), AtMost 3 A ∧
      (∀ a ∈ A, 0 < a) ∧ (∀ z ∈ Z, CopyAt A d e z) ∧ Z.card = k}
      (if e = 2 * d then 3 else 2) := by
  constructor
  · let B : Finset ℕ := {1, 1 + d, 1 + 2*d, 1 + d + e, 1 + 2*d + e,
      if e = 2*d then 1 + e + d + e else 1 + e}
    have hB : AtMost 3 (B : Set ℕ) := atMost_of_card_le_twice B card_le_six
    have hpos : ∀ a ∈ (B : Set ℕ), 0 < a := by
      simp only [B, mem_coe, mem_insert, mem_singleton]
      split_ifs <;> intros <;> omega
    have htwo : ∀ z ∈ ({1, 1+d} : Finset ℕ), CopyAt (B : Set ℕ) d e z := by
      simp only [CopyAt, B, mem_coe, mem_insert, mem_singleton]
      split_ifs <;> intros <;> omega
    split
    · next h =>
      refine ⟨_, {1+e, 1, 1+d}, hB, hpos, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · simp only [CopyAt, B, mem_coe, mem_insert, mem_singleton]
          rw [ite_eq_left h]
          omega
        exact htwo z hz
      · rw [card_insert_of_notMem, card_pair] <;> simp <;> omega
    · exact ⟨_, _, hB, hpos, htwo, card_pair (by omega)⟩
  · rintro _ ⟨A, Z, hA, _, hZ, rfl⟩
    exact hA.copy_bound hd hde hZ

/-- A chart forbids three starts of the same shape. If the offsets were
z, z+d, z+2d, the two horizontal steps would have to fit in a single
row of width at most 2d. The shared corner identifies the block. -/
theorem AtMost.chart_bound {A : Set ℕ} (hA : AtMost 3 A) {Z : Finset ℕ} {d e : ℕ}
    (hd : 0 < d) (hde : d < e) (u : ℕ → ℕ → ℤ)
    (hZ : ∀ z ∈ Z, CopyAt A d e z ∧ ∃ i, 1 ≤ i ∧ z ∈ blk A i ∧ z + d ∈ blk A i ∧
      0 ≤ u i z ∧ u i (z + d) = u i z + d ∧ u i (z + d) < e) :
    Z.card ≤ 2 := by
  by_cases he : e = 2*d
  · rcases Z.eq_empty_or_nonempty with rfl | hne
    · simp
    let z := Z.min' hne
    have hz := hZ z (min'_mem Z hne)
    have hsub : Z ⊆ {z, z + e} := by
      intro w hw
      simp only [mem_insert, mem_singleton]
      rcases (show z ≤ w from min'_le Z _ hw).eq_or_lt with h | h
      · exact Or.inl h.symm
      have hw' := hZ w hw
      rcases hA.copy_gap hd hde hz.1 hw'.1 h with rfl | he'
      · obtain ⟨i, hi, _, hi', hu, heq, _⟩ := hz.2
        obtain ⟨j, hj, hj', _, _, heq', hlt⟩ := hw'.2
        obtain rfl := blk_index hi hj hi' hj'
        omega
      exact Or.inr he'
    exact (card_le_card hsub).trans card_le_two
  · simpa [he] using hA.copy_bound hd hde (fun z hz => (hZ z hz).1)

end Erdos158TwoRepresentations.Boxes
