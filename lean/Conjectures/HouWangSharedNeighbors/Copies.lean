import Conjectures.HouWangSharedNeighbors.Defs
import Conjectures.HouWangSharedNeighbors.GraphBound
import Conjectures.KaulReinigerGraphPacking.Tools

/-!
# Counting along a copy of an expanded tree

If each of a set of edges of the expansion has at least two points in a set `S₁`, there are fewer
such edges than points of `S₁`. This is the forest bound behind the two lower-bound families.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}

/-- A copy of the expansion of `T`: `φ` places the vertices and `P x y` is the set of private
points of the edge `xy`, written with `x ∈ A`. -/
structure Copy (T : SimpleGraph (Fin m)) (A : Finset (Fin m)) (F : Family n)
    (φ : Fin m ↪ Fin n) (P : Fin m → Fin m → Finset (Fin n)) : Prop where
  bip : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)
  mem : ∀ x y, x ∈ A → T.Adj x y → insert (φ x) (insert (φ y) (P x y)) ∈ F
  off : ∀ x y, x ∈ A → T.Adj x y → ∀ w, φ w ∉ P x y
  dis : ∀ x y x' y', x ∈ A → T.Adj x y → x' ∈ A → T.Adj x' y' → (x, y) ≠ (x', y') →
    Disjoint (P x y) (P x' y')

/-- A family that is not free contains a copy. -/
lemma exists_copy (hr : ∀ E ∈ F, E.card = r) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hF : ¬ Free T r F) : ∃ φ P, Copy T A F φ P := by
  have : ∃ (f : Fin m ↪ Fin n) (g : Edge T × Fin (r - 2) ↪ Fin n),
      Disjoint (Set.range f) (Set.range g) ∧
      ∀ e : Edge T, insert (f e.val.1) (insert (f e.val.2)
        (Finset.univ.image fun i => g (e, i))) ∈ F := by
    by_contra h; exact hF ⟨hr, h⟩
  obtain ⟨f, g, hd, hE⟩ := this
  let ed : ∀ x y, T.Adj x y → Edge T := fun x y h =>
    if hlt : x < y then ⟨(x, y), hlt, h⟩ else ⟨(y, x), lt_of_le_of_ne (not_lt.mp hlt) h.ne', h.symm⟩
  have hed : ∀ x y (h : T.Adj x y), (ed x y h).1 = (x, y) ∨ (ed x y h).1 = (y, x) := by
    intro x y h; simp only [ed]; split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  let P : Fin m → Fin m → Finset (Fin n) := fun x y =>
    if h : T.Adj x y then univ.image fun i => g (ed x y h, i) else ∅
  have hP : ∀ x y (h : T.Adj x y), P x y = univ.image fun i => g (ed x y h, i) := fun x y h => by
    simp [P, h]
  refine ⟨f, P, hp, fun x y _ h => ?_, fun x y _ h w hw => ?_, fun x y x' y' hx h hx' h' hne => ?_⟩
  · have := hE (ed x y h)
    rw [hP x y h]
    rcases hed x y h with e | e <;> rw [e] at this
    · exact this
    · rwa [insert_comm] at this
  · rw [hP x y h] at hw
    obtain ⟨i, -, hi⟩ := mem_image.mp hw
    exact Set.disjoint_left.mp hd ⟨w, rfl⟩ ⟨_, hi⟩
  · rw [hP x y h, hP x' y' h', disjoint_left]
    intro z hz hz'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hz
    obtain ⟨i', -, hi⟩ := mem_image.mp hz'
    have he : ed x' y' h' = ed x y h := congrArg Prod.fst (g.injective hi)
    apply hne
    rcases hed x y h with e | e <;> rcases hed x' y' h' with e' | e' <;> rw [← he, e'] at e
    · exact e.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact absurd hx ((hp _ _ h').mp hx')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact absurd hx ((hp _ _ h').mp hx')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      rfl

/-- The edges of `T` inside `X`, written from `A` to its complement. -/
def orE (T : SimpleGraph (Fin m)) (A X : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (X ×ˢ X).filter fun p => p.1 ∈ A ∧ T.Adj p.1 p.2

/-- A forest has fewer edges than vertices on any nonempty vertex set. -/
lemma forest_pairs (hT : T.IsAcyclic) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) (X : Finset (Fin m))
    (hX : X.Nonempty) : (orE T A X).card + 1 ≤ X.card := by
  have hdeg := KaulReinigerGraphPacking.isDegenerate_one_of_isAcyclic hT
  induction hc : X.card using Nat.strong_induction_on generalizing X with
  | _ c ih =>
    obtain ⟨v, hv, h1⟩ := hdeg X hX
    have hsub : orE T A X ⊆ orE T A (X.erase v) ∪
        (X.filter (T.Adj v)).image (fun w => if v ∈ A then (v, w) else (w, v)) := by
      rintro ⟨x, y⟩ h
      obtain ⟨hxy, hxA, had⟩ := mem_filter.mp h
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      by_cases h3 : x = v
      · subst h3
        exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, had⟩, by simp [hxA]⟩)
      by_cases h4 : y = v
      · subst h4
        exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, had.symm⟩, by
          simp [(hp _ _ had).mp hxA]⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_erase.mpr ⟨h3, hx⟩, mem_erase.mpr ⟨h4, hy⟩⟩, hxA, had⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    have h4 := (card_image_le (s := X.filter (T.Adj v))
      (f := fun w => if v ∈ A then (v, w) else (w, v))).trans h1
    have h5 := card_erase_add_one hv
    rcases (X.erase v).eq_empty_or_nonempty with he | hne
    · have h6 : orE T A X = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ h
        obtain ⟨hxy, hxA, had⟩ := mem_filter.mp h
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        have aux : ∀ z ∈ X, z = v := fun z hz => by
          by_contra hzv
          have : z ∈ X.erase v := mem_erase.mpr ⟨hzv, hz⟩
          rw [he] at this; simp at this
        exact had.ne ((aux x hx).trans (aux y hy).symm)
      rw [h6, card_empty]; omega
    · have := ih _ (by omega) (X.erase v) hne rfl
      omega

/-- Two vertices of a forest have at most one common neighbour. -/
lemma common_unique (hT : T.IsAcyclic) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) {x₁ x₂ y : Fin m}
    (hx₁ : x₁ ∈ A) (hx : x₁ ≠ x₂) (hy₁ : T.Adj x₁ y) (hy₂ : T.Adj x₂ y) :
    ∀ z, T.Adj x₁ z → T.Adj x₂ z → z = y := by
  intro z h1 h2
  by_contra hne
  have hyA := (hp _ _ hy₁).mp hx₁
  have hx₂ := (hp _ _ hy₂).mpr hyA
  have hf := forest_pairs hT hp {x₁, x₂, y, z} ⟨x₁, by simp⟩
  have h4 : ({(x₁, y), (x₁, z), (x₂, y), (x₂, z)} : Finset (Fin m × Fin m)) ⊆
      orE T A {x₁, x₂, y, z} := by
    intro p hp'
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp [orE, hx₁, hx₂, hy₁, hy₂, h1, h2]
  have h5 := card_le_card h4
  have h6 : ({(x₁, y), (x₁, z), (x₂, y), (x₂, z)} : Finset (Fin m × Fin m)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;> simp [hx, Ne.symm hne]
  have h7 : ({x₁, x₂, y, z} : Finset (Fin m)).card ≤ 4 := card_le_four
  omega

/-- The member of the copy on the edge `xy`. -/
def He (φ : Fin m ↪ Fin n) (P : Fin m → Fin m → Finset (Fin n)) (x y : Fin m) : Finset (Fin n) :=
  insert (φ x) (insert (φ y) (P x y))

namespace Copy

variable {φ : Fin m ↪ Fin n} {P : Fin m → Fin m → Finset (Fin n)} (C : Copy T A F φ P)
include C

/-- Two members of the copy meet only in a common vertex. -/
lemma meet {x y x' y' : Fin m} (hx : x ∈ A) (h : T.Adj x y) (hx' : x' ∈ A) (h' : T.Adj x' y')
    (hne : (x, y) ≠ (x', y')) {z : Fin n} (hz : z ∈ He φ P x y) (hz' : z ∈ He φ P x' y') :
    (x = x' ∧ z = φ x) ∨ (y = y' ∧ z = φ y) := by
  have hy := (C.bip _ _ h).mp hx
  have hy' := (C.bip _ _ h').mp hx'
  simp only [He, mem_insert] at hz hz'
  rcases hz with rfl | rfl | hz <;> rcases hz' with e | e | hz'
  · exact Or.inl ⟨φ.injective e, rfl⟩
  · exact absurd (φ.injective e ▸ hx) hy'
  · exact absurd hz' (C.off _ _ hx' h' _)
  · exact absurd (φ.injective e ▸ hx') hy
  · exact Or.inr ⟨φ.injective e, rfl⟩
  · exact absurd hz' (C.off _ _ hx' h' _)
  · exact absurd (e ▸ hz) (C.off _ _ hx h _)
  · exact absurd (e ▸ hz) (C.off _ _ hx h _)
  · exact absurd hz' (disjoint_left.mp (C.dis _ _ _ _ hx h hx' h' hne) hz)

/-- **Forest bound.** Edges having two points in `S₁` are fewer than the points of `S₁`. -/
lemma forest_bound (hT : T.IsAcyclic) (E : Finset (Fin m × Fin m)) (S₁ : Finset (Fin n))
    (hE : ∀ p ∈ E, p.1 ∈ A ∧ T.Adj p.1 p.2 ∧ 2 ≤ (He φ P p.1 p.2 ∩ S₁).card) (hne : E.Nonempty) :
    E.card + 1 ≤ S₁.card := by
  set V₁ := univ.filter fun z => φ z ∈ S₁ with hV₁
  set Eb := E.filter fun p => ¬ (p.1 ∈ V₁ ∧ p.2 ∈ V₁) with hEb
  -- points supplied by private points
  have hpriv : ∀ E' ⊆ E, ∀ t, (∀ p ∈ E', t ≤ (P p.1 p.2 ∩ S₁).card) →
      V₁.card + E'.card * t ≤ S₁.card := by
    intro E' hE' t ht
    have h1 : E'.card * t ≤ (E'.biUnion fun p => P p.1 p.2 ∩ S₁).card := by
      rw [card_biUnion]
      · rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ ht
      · intro p hp q hq hpq
        have h1 := hE p (hE' hp)
        have h3 := hE q (hE' hq)
        exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
          (C.dis _ _ _ _ h1.1 h1.2.1 h3.1 h3.2.1 hpq))
    have h3 : (V₁.image φ).card = V₁.card := card_image_of_injective _ φ.injective
    have h4 : Disjoint (V₁.image φ) (E'.biUnion fun p => P p.1 p.2 ∩ S₁) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨w, -, rfl⟩ := mem_image.mp hz
      obtain ⟨p, hp, hw⟩ := mem_biUnion.mp hz'
      have h1 := hE p (hE' hp)
      exact C.off _ _ h1.1 h1.2.1 w (mem_inter.mp hw).1
    have h5 : V₁.image φ ∪ (E'.biUnion fun p => P p.1 p.2 ∩ S₁) ⊆ S₁ := by
      refine union_subset (fun z hz => ?_) (biUnion_subset.mpr fun p _ => inter_subset_right)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
    have := card_le_card h5
    rw [card_union_of_disjoint h4] at this; omega
  rcases V₁.eq_empty_or_nonempty with he | hVne
  · have h2 : ∀ p ∈ E, 2 ≤ (P p.1 p.2 ∩ S₁).card := by
      intro p hp
      refine (hE p hp).2.2.trans (card_le_card fun z hz => ?_)
      obtain ⟨hz, hzS⟩ := mem_inter.mp hz
      have aux : ∀ w, z ≠ φ w := fun w e => by
        have : w ∈ V₁ := mem_filter.mpr ⟨mem_univ _, e ▸ hzS⟩
        rw [he] at this; simp at this
      simp only [He, mem_insert] at hz
      exact mem_inter.mpr ⟨(hz.resolve_left (aux _)).resolve_left (aux _), hzS⟩
    have := hpriv E subset_rfl 2 h2
    have := card_pos.mpr hne
    omega
  · have h1 : ∀ p ∈ Eb, 1 ≤ (P p.1 p.2 ∩ S₁).card := by
      intro p hp
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      by_contra h0
      have h0 : P p.1 p.2 ∩ S₁ = ∅ := card_eq_zero.mp (by omega)
      apply hn
      have h2 := (hE p hp).2.2
      have hsub : He φ P p.1 p.2 ∩ S₁ ⊆ ({φ p.1, φ p.2} : Finset (Fin n)) := by
        intro z hz
        obtain ⟨hz, hzS⟩ := mem_inter.mp hz
        simp only [He, mem_insert] at hz
        rcases hz with e | e | hz
        · simp [e]
        · simp [e]
        · have : z ∈ P p.1 p.2 ∩ S₁ := mem_inter.mpr ⟨hz, hzS⟩
          rw [h0] at this; simp at this
      have heq := eq_of_subset_of_card_le hsub (card_le_two.trans h2)
      constructor
      · have : φ p.1 ∈ He φ P p.1 p.2 ∩ S₁ := by rw [heq]; simp
        exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp this).2⟩
      · have : φ p.2 ∈ He φ P p.1 p.2 ∩ S₁ := by rw [heq]; simp
        exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp this).2⟩
    have h2 := hpriv Eb (filter_subset _ _) 1 h1
    have h3 := forest_pairs hT C.bip V₁ hVne
    have h4 : (E.filter fun p => p.1 ∈ V₁ ∧ p.2 ∈ V₁).card ≤ (orE T A V₁).card := by
      refine card_le_card fun p hp => ?_
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr h, (hE p hp).1, (hE p hp).2.1⟩
    have h5 := card_filter_add_card_filter_not (s := E) (fun p => p.1 ∈ V₁ ∧ p.2 ∈ V₁)
    rw [← hEb] at h5
    omega

end Copy

end

end HouWangSharedNeighbors
