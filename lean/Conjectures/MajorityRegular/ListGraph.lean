module

public import Conjectures.MajorityRegular.Graph
public import Conjectures.MajorityRegular.ListInduction

/-!
# List tests compare actual colors at common positions
-/

@[expose] public section

namespace RegularMajority.ListBound
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

section Graph
variable {α : Type*} {D : V → V → Prop}

/-- Retain a trial only if the prescription represents the actual color
of this test. This removes artificial agreements from the completed
permutations used in the graph reduction. -/
def listTests (f : V → Label ↪ α) (p : Scheme V) (F : V → Finset V) :
    Tests V (Event V) where
  center := Prod.fst
  word := target p
  trials := fun i => (F i.1).filter fun y => f y (target p i y) = f i.1 i.2

lemma graph_setup {s : ℕ} (f : V → Label ↪ α) (p : Scheme V) (F : V → Finset V)
    (hloop : ∀ x, ¬D x x) (hcol : ∀ y, (col D y).card ≤ 2*s+2)
    (hf : ∀ x, F x ⊆ row D x) (hn : ∀ x, (F x).card = 2*s+1) :
    Separated (listTests f p F) s (2*s+2) := by
  let t := listTests f p F
  have h := graph_limited (s := s) p F hloop hcol hf hn
  have sub (i : Event V) : t.trials i ⊆ (graphTests p F).trials i := filter_subset _ _
  have color (i : Event V) (x : V) (hx : x ∈ insert (t.center i) (t.trials i)) :
      f x (t.word i x) = f i.1 i.2 := by
    rcases mem_insert.mp hx with e|hm
    · rw [e]
      simp [t,listTests,target,pin]
    · exact (mem_filter.mp hm).2
  refine ⟨⟨fun i hi => h.loopless i (sub i hi),
    fun i => (card_le_card (sub i)).trans (h.width i),h.centers,?_⟩,?_⟩
  · intro v a
    obtain ⟨J,hj,htri⟩ := h.trials v a
    exact ⟨J,hj,fun i hi => htri i (sub i hi)⟩
  · intro i j v hi hj he x hx hx' eq
    apply he
    apply (f v).injective
    rw [color j v hj,color i v (mem_insert_of_mem hi),← color j x hx',
      ← color i x (mem_insert_of_mem hx)]
    exact congrArg (f x) eq

/-- Convert feasibility of separated tests at threshold s to a list
coloring in the full (2s+1, 2s+2) window. -/
theorem list_window_of_feasible {s : ℕ}
    (solve : ∀ t : Tests V (Event V), Separated t s (2*s+2) →
      ∃ c, ∀ i, ¬violation t s i (t.trials i) c)
    (hloop : ∀ x, ¬D x x)
    (hrow : ∀ x, 2*s+1 ≤ (row D x).card ∧ (row D x).card ≤ 2*s+2)
    (hcol : ∀ y, (col D y).card ≤ 2*s+2)
    (lists : V → Finset α) (hl : ∀ x, (lists x).card = 3) :
    ∃ c : V → α, (∀ x, c x ∈ lists x) ∧
      ∀ x, 2 * ((row D x).filter fun y => c y = c x).card ≤ (row D x).card := by
  let e : ∀ x, Label ≃ (lists x) := fun x =>
    Fintype.equivOfCardEq (by simp [Label,hl])
  let f : V → Label ↪ α := fun x => (e x).toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun x y => complete_matching (f x) (f y)
  choose F hf hn using fun x => exists_subset_card_eq (hrow x).1
  obtain ⟨c,hc⟩ := solve _ (graph_setup (s := s) f p F hloop hcol hf hn)
  refine ⟨fun x => f x (c x),fun x => (e x (c x)).2,fun x => ?_⟩
  let same := fun y => f y (c y) = f x (c x)
  have good : ((F x).filter same).card ≤ s := by
    by_contra! h
    apply hc (x,c x)
    refine ⟨by simp [listTests,target,pin],le_trans h (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have hne : x ≠ y := by
      rintro rfl
      exact hloop _ (mem_filter.mp (hf _ hy')).2
    have hhit : c y = target p (x,c x) y := by
      simpa only [target,pin,ite_eq_right hne] using hp x y _ _ he.symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy',by rw [← hhit]; exact he⟩,hhit⟩
  have sub : (row D x).filter same ⊆ (F x).filter same ∪ (row D x \ F x) := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    by_cases hm : y ∈ F x
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hy',hm⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (hf x),hn] at le
  have := hrow x
  change 2 * ((row D x).filter same).card ≤ _
  omega

/-- Either of the two consecutive pairs of degrees, with a common
indegree bound given by the upper end of the pair. -/
theorem list_window (θ : Window) (hloop : ∀ x, ¬D x x)
    (hrow : ∀ x, 2*θ.s+1 ≤ (row D x).card ∧ (row D x).card ≤ 2*θ.s+2)
    (hcol : ∀ y, (col D y).card ≤ 2*θ.s+2)
    (lists : V → Finset α) (hl : ∀ x, (lists x).card = 3) :
    ∃ c : V → α, (∀ x, c x ∈ lists x) ∧
      ∀ x, 2 * ((row D x).filter fun y => c y = c x).card ≤ (row D x).card :=
  list_window_of_feasible (s := θ.s) (fun _ ht => feasible ht) hloop hrow hcol lists hl

end Graph
end
end RegularMajority.ListBound
