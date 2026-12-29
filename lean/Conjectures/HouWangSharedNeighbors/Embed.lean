import Conjectures.HouWangSharedNeighbors.Defs
import Conjectures.HouWangSharedNeighbors.Rich
import Conjectures.HouWangSharedNeighbors.GraphBound

/-!
# Placing an expanded tree

A placement of the vertices of a bipartite graph `T` extends to a copy of its expansion if every
edge is either rich or comes with a prescribed member of the family. This gives the two embeddings
used in the upper bound: one linear star, or two disjoint smaller stars with a shared neighbour.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}

/-- A copy of the expansion from one member per edge. -/
lemma not_free_of_members (φ : Fin m ↪ Fin n) (E : Edge T → Finset (Fin n))
    (hE : ∀ e, E e ∈ F ∧ φ e.1.1 ∈ E e ∧ φ e.1.2 ∈ E e)
    (h1 : ∀ e, Disjoint (E e \ {φ e.1.1, φ e.1.2}) (univ.image φ))
    (hd : ∀ e e', e ≠ e' → Disjoint (E e \ {φ e.1.1, φ e.1.2}) (E e' \ {φ e'.1.1, φ e'.1.2})) :
    ¬ Free T r F := by
  rintro ⟨hr, hno⟩
  have hc : ∀ e, (E e \ {φ e.1.1, φ e.1.2}).card = r - 2 := by
    intro e
    rw [card_sdiff_of_subset (insert_subset (hE e).2.1 (singleton_subset_iff.mpr (hE e).2.2)),
      hr _ (hE e).1, card_pair (fun h => e.2.1.ne (φ.injective h))]
  let g : Edge T × Fin (r - 2) → Fin n := fun p => (equivFinOfCardEq (hc p.1)).symm p.2
  have hg : ∀ p, g p ∈ E p.1 \ {φ p.1.1.1, φ p.1.1.2} := fun p =>
    ((equivFinOfCardEq (hc p.1)).symm p.2).2
  have hgi : Function.Injective g := by
    rintro ⟨e, i⟩ ⟨e', i'⟩ h
    by_cases he : e = e'
    · subst he
      have := (equivFinOfCardEq (hc e)).symm.injective (Subtype.ext h)
      exact Prod.ext rfl this
    · exact absurd (h ▸ hg (e', i') : g (e, i) ∈ _) (disjoint_left.mp (hd e e' he) (hg (e, i)))
  refine hno ⟨φ, ⟨g, hgi⟩, ?_, fun e => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
    refine disjoint_left.mp (h1 p.1) (hg p) ?_
    have : g p = φ x := hp
    rw [this]; exact mem_image_of_mem _ (mem_univ _)
  · have : insert (φ e.val.1) (insert (φ e.val.2)
        (univ.image fun i => (⟨g, hgi⟩ : Edge T × Fin (r - 2) ↪ Fin n) (e, i))) = E e := by
      have himg : (univ.image fun i => g (e, i)) = E e \ {φ e.1.1, φ e.1.2} := by
        ext z
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact hg (e, i)
        · intro hz
          exact ⟨equivFinOfCardEq (hc e) ⟨z, hz⟩, by simp [g]⟩
      show insert (φ e.val.1) (insert (φ e.val.2) (univ.image fun i => g (e, i))) = E e
      rw [himg]
      ext z
      simp only [mem_insert, mem_sdiff, mem_singleton]
      constructor
      · rintro (rfl | rfl | h)
        exacts [(hE e).2.1, (hE e).2.2, h.1]
      · intro hz; tauto
    rw [this]; exact (hE e).1

/-- A copy of the expansion from prescribed members on some edges and rich pairs elsewhere.
Edges are written from `A` to its complement. -/
lemma not_free_of_mixed (hr : ∀ E ∈ F, E.card = r)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) (φ : Fin m ↪ Fin n)
    (Pre : Fin m → Fin m → Prop) (D : Fin m → Fin m → Finset (Fin n))
    (hD : ∀ x y, x ∈ A → T.Adj x y → Pre x y → D x y ∈ F ∧ φ x ∈ D x y ∧ φ y ∈ D x y ∧
      ∀ z, φ z ∈ D x y → z = x ∨ z = y)
    (hDD : ∀ x y x' y', x ∈ A → T.Adj x y → Pre x y → x' ∈ A → T.Adj x' y' → Pre x' y' →
      (x, y) ≠ (x', y') → ∀ z ∈ D x y, z ∈ D x' y' → z ∈ univ.image φ)
    (hR : ∀ x y, x ∈ A → T.Adj x y → ¬ Pre x y → Rich F L {φ x, φ y})
    (hL : m + 2 * (m * m * r) ≤ L) : ¬ Free T r F := by
  -- orientation of an edge
  let o : Edge T → Fin m × Fin m := fun e => if e.1.1 ∈ A then e.1 else (e.1.2, e.1.1)
  have ho : ∀ e, (o e).1 ∈ A ∧ T.Adj (o e).1 (o e).2 ∧
      ({φ e.1.1, φ e.1.2} : Finset (Fin n)) = {φ (o e).1, φ (o e).2} ∧
      ((o e = e.1) ∨ o e = (e.1.2, e.1.1)) := by
    intro e
    simp only [o]
    split_ifs with h
    · exact ⟨h, e.2.2, rfl, Or.inl rfl⟩
    · refine ⟨?_, e.2.2.symm, pair_comm _ _, Or.inr rfl⟩
      by_contra h'; exact h ((hp _ _ e.2.2).mpr h')
  have hoi : ∀ e e', e ≠ e' → o e ≠ o e' := by
    intro e e' hne h
    apply hne
    rcases (ho e).2.2.2 with h1 | h1 <;> rcases (ho e').2.2.2 with h2 | h2 <;> rw [h1, h2] at h
    · exact Subtype.ext h
    · have a := e.2.1; have b := e'.2.1
      rw [h] at a; exact absurd a (lt_asymm b)
    · have a := e.2.1; have b := e'.2.1
      rw [← h] at b; exact absurd a (lt_asymm b)
    · have h3 := congrArg Prod.fst h
      have h4 := congrArg Prod.snd h
      exact Subtype.ext (Prod.ext h4 h3)
  let s : Finset (Edge T) := univ.filter fun e => ¬ Pre (o e).1 (o e).2
  let X := univ.image φ ∪ (univ.filter fun e : Edge T => Pre (o e).1 (o e).2).biUnion
    fun e => D (o e).1 (o e).2
  have hcE : Fintype.card (Edge T) ≤ m * m := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  have hX : X.card ≤ m + m * m * r := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine card_image_le.trans (by simp)
    · refine (card_biUnion_le_card_mul _ _ r fun e he => ?_).trans
        (Nat.mul_le_mul_right _ ((card_le_univ _).trans hcE))
      exact (hr _ (hD _ _ (ho e).1 (ho e).2.1 (mem_filter.mp he).2).1).le
  obtain ⟨E, h1, h3⟩ := exists_extensions (fun E hE => (hr E hE).le)
    (fun e : Edge T => {φ (o e).1, φ (o e).2}) X s
    (fun e he => hR _ _ (ho e).1 (ho e).2.1 (mem_filter.mp he).2)
    (by
      have : s.card * r ≤ m * m * r := Nat.mul_le_mul_right _ ((card_le_univ _).trans hcE)
      omega)
  let E' : Edge T → Finset (Fin n) := fun e =>
    if Pre (o e).1 (o e).2 then D (o e).1 (o e).2 else E e
  have hs : ∀ e, ¬ Pre (o e).1 (o e).2 → e ∈ s := fun e h => mem_filter.mpr ⟨mem_univ _, h⟩
  have mix : ∀ e e', Pre (o e).1 (o e).2 → ¬ Pre (o e').1 (o e').2 →
      Disjoint (D (o e).1 (o e).2 \ {φ (o e).1, φ (o e).2}) (E e' \ {φ (o e').1, φ (o e').2}) := by
    intro e e' he he'
    refine (disjoint_of_subset_right ?_ (h1 e' (hs e' he')).2.2).symm
    refine sdiff_subset.trans ((subset_biUnion_of_mem (fun e => D (o e).1 (o e).2) ?_).trans
      subset_union_right)
    exact mem_filter.mpr ⟨mem_univ _, he⟩
  refine not_free_of_members φ E' (fun e => ?_) (fun e => ?_) (fun e e' hne => ?_)
  · have hsub : ({φ e.1.1, φ e.1.2} : Finset (Fin n)) ⊆ E' e := by
      rw [(ho e).2.2.1]
      simp only [E']; split_ifs with h
      · have := hD _ _ (ho e).1 (ho e).2.1 h
        exact insert_subset this.2.1 (singleton_subset_iff.mpr this.2.2.1)
      · exact (h1 e (hs e h)).2.1
    refine ⟨?_, hsub (by simp), hsub (by simp)⟩
    simp only [E']; split_ifs with h
    · exact (hD _ _ (ho e).1 (ho e).2.1 h).1
    · exact (h1 e (hs e h)).1
  · rw [(ho e).2.2.1]
    simp only [E']; split_ifs with h
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨x, -, rfl⟩ := mem_image.mp hz'
      obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
      rcases (hD _ _ (ho e).1 (ho e).2.1 h).2.2.2 x hz with rfl | rfl <;> simp at hn
    · exact disjoint_of_subset_right subset_union_left (h1 e (hs e h)).2.2
  · rw [(ho e).2.2.1, (ho e').2.2.1]
    simp only [E']; split_ifs with h h' h'
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
      obtain ⟨x, -, rfl⟩ := mem_image.mp (hDD _ _ _ _ (ho e).1 (ho e).2.1 h (ho e').1 (ho e').2.1 h'
        (hoi e e' hne) z hz (mem_sdiff.mp hz').1)
      rcases (hD _ _ (ho e).1 (ho e).2.1 h).2.2.2 x hz with rfl | rfl <;> simp at hn
    · exact mix e e' h h'
    · exact (mix e' e h' h).symm
    · exact h3 e (hs e h) e' (hs e' h') hne

/-- Extending an injection into a prescribed target. -/
lemma extend_into {α β : Type*} [DecidableEq α] [DecidableEq β] (S₀ S₁ : Finset α) (f : α → β)
    (hf : Set.InjOn f S₀) (hS : Disjoint S₀ S₁) (W : Finset β) (hW : Disjoint W (S₀.image f))
    (hc : S₁.card ≤ W.card) : ∃ f' : α → β, (∀ x ∈ S₀, f' x = f x) ∧ (∀ x ∈ S₁, f' x ∈ W) ∧
      Set.InjOn f' (S₀ ∪ S₁ : Finset α) := by
  obtain ⟨e⟩ : Nonempty (S₁ ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have h1 : ∀ x ∈ S₀, x ∉ S₁ := fun x hx hx' => disjoint_left.mp hS hx hx'
  let f' : α → β := fun x => if h : x ∈ S₁ then e ⟨x, h⟩ else f x
  have a0 : ∀ x ∈ S₀, f' x = f x := fun x hx => by simp [f', h1 x hx]
  have a1 : ∀ x (hx : x ∈ S₁), f' x = e ⟨x, hx⟩ := fun x hx => by simp [f', hx]
  have a2 : ∀ x ∈ S₁, f' x ∈ W := fun x hx => by rw [a1 x hx]; exact (e _).2
  refine ⟨f', a0, a2, ?_⟩
  have cross : ∀ x ∈ S₀, ∀ y ∈ S₁, f' x ≠ f' y := fun x hx y hy h =>
    disjoint_left.mp hW (a2 y hy) (by rw [← h, a0 x hx]; exact mem_image_of_mem _ hx)
  intro x hx y hy h
  simp only [coe_union, Set.mem_union, mem_coe] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [a0 x hx, a0 y hy] at h; exact hf hx hy h
  · exact absurd h (cross x hx y hy)
  · exact absurd h.symm (cross y hy x hx)
  · rw [a1 x hx, a1 y hy] at h
    have := e.injective (Subtype.ext h)
    exact congrArg Subtype.val this

end

end HouWangSharedNeighbors
