import WildTeamsRepairs

/-!
# The reduction from the graphs to the two profile estimates

The hypotheses describe the distribution of the markings, the
marked edge counts, and an upper bound on the number of failures
in each matching. The latter is provided in the note by counting
closed sides. The conclusion uses the original graph and its
restriction off the root.
-/

namespace WildExchange.Teams
open Finset Cyclic WildFour

variable {C : Type*} [Fintype C] (F : Factorization Point C)

noncomputable def loss (L : Finset Line) (c : C) : Finset Line := by
  classical
  exact L.filter fun P => c ∈ bad F P

structure Indexing (C : Type*) where
  first : C
  second : C
  old : Fin 31 → C
  covers : ∀ c, c = first ∨ c = second ∨ ∃ i, c = old i

private theorem cover (L : Finset Line) (D : Indexing C) :
    L.card ≤ (wins F L).card + ((∑ i, (loss F L (D.old i)).card) +
      (loss F L D.first).card + (loss F L D.second).card) := by
  classical
  let U := univ.biUnion fun i => loss F L (D.old i)
  have incl : L ⊆ wins F L ∪ (U ∪ loss F L D.first ∪ loss F L D.second) := by
    intro P hp
    by_cases e : bad F P = ∅
    · exact mem_union_left _ ((mem_wins F L P).mpr ⟨hp,e⟩)
    obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr e
    have h : P ∈ loss F L c := mem_filter.mpr ⟨hp,hc⟩
    apply mem_union_right
    rcases D.covers c with rfl|rfl|⟨i,rfl⟩
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
  refine (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

variable {S : Type*} (G : Finset S) (L : S → Finset Line)

/-- Inputs from the marked-edge and closed-side arguments in the note.
Each of the last three bounds concerns just one colour at a time. -/
structure Allocation where
  ids : Indexing C
  R : S → Family
  a : Special
  b : Special
  p : S → Marking
  q : S → Marking
  many : 643 ≤ G.card
  balanced : ∀ s ∈ G, Balanced (R s) (p s) (q s)
  rare : Rare G R
  left : Distribution G a p
  right : Distribution G b q
  size : ∀ s ∈ G, (L s).card = fillings
  regular : ∀ s ∈ G, ∀ i, (loss F (L s) (ids.old i)).card ≤ (R s i).cost
  first : ∀ s ∈ G, (loss F (L s) ids.first).card ≤ cost a.model (p s)
  second : ∀ s ∈ G, (loss F (L s) ids.second).card ≤ cost b.model (q s)

theorem average (A : Allocation F G L) :
    35000000 * fillings ≤ unitCost * (∑ s ∈ G, (wins F (L s)).card) ∧
    ∃ s ∈ G, 54000 * (L s).card ≤ unitCost * (wins F (L s)).card := by
  have h : ∀ s ∈ G, fillings ≤ (wins F (L s)).card +
      chargeAt (A.R s) A.a.model A.b.model (A.p s) (A.q s) := by
    intro s hs
    rw [← A.size s hs]
    refine (cover F (L s) A.ids).trans (Nat.add_le_add_left ?_ _)
    exact Nat.add_le_add (Nat.add_le_add
      (sum_le_sum fun i _ => A.regular s hs i) (A.first s hs)) (A.second s hs)
  obtain ⟨t,s,hs,e⟩ := enough A.balanced A.rare A.left A.right A.many
    (fun s => (wins F (L s)).card) h
  exact ⟨t,s,hs,by rw [A.size s hs]; exact e⟩

theorem repairs (A : Allocation F G L) (nc : Fintype.card C = 33)
    (closed : ∀ s ∈ G, stable (L s))
    (root : ∀ s ∈ G, ∀ P ∈ L s, P none = none)
    (loc : ∀ s ∈ G, ∀ P ∈ L s, position F P) :
    Three F ∧ HasWildNumber F.colour 22 ∧
      HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  obtain ⟨_,s,hs,dense⟩ := average F G L A
  have pos : (L s).Nonempty := card_pos.mp (by rw [A.size s hs]; decide)
  have pos' : 0 < (L s).card := card_pos.mpr pos
  have yes : (wins F (L s)).Nonempty := card_pos.mp (by unfold unitCost at dense; omega)
  obtain ⟨P,hP⟩ := yes
  obtain ⟨inL,win⟩ := (mem_wins F _ _).mp hP
  exact ⟨three F (closed s hs) pos (root s hs) (loc s hs) dense,
    sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc P
      (root s hs P inL) win⟩
end WildExchange.Teams
