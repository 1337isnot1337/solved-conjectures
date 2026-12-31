import WildCirclePaths

/-!
# Creating a failure on purpose

If there are two wins one exchange away, we can precede either
exchange by the same move undoing a deliberately isolated triple.
We require six untouched triples whose first edges have distinct
colours. In particular the new starting point genuinely fails.
-/

namespace WildExchange.Cyclic
open WildFour Finset

variable {C : Type*} [Fintype C] (F : Factorization Point C) (P : Line)

def edgeAt (b : Block) := F.colour (P (some (b,0))) (P (some (b,1)))

omit [Fintype C] in
private theorem first_edge (b : Block) :
    F.mate (edgeAt F P b) (P (some (b,0))) = P (some (b,1)) :=
  (F.edge _ _ _ (P.injective.ne (by simp))).mp rfl

private theorem isolated (b : Block) (c : C)
    (edge : F.mate c (P (some (b,0))) = P (some (b,1)))
    (other : F.mate c (P none) = P (some (b,2))) :
    bad F P ≠ ∅ := by
  have e1 : F.mate c (P (some (b,1))) = P (some (b,0)) := by rw [← edge,F.invol]
  have e2 : F.mate c (P (some (b,2))) = P none := by rw [← other,F.invol]
  apply nonempty_iff_ne_empty.mp
  refine ⟨c,(mem_bad _ _ _).mpr ⟨{none,some b},⟨none,by simp⟩,?_,?_⟩⟩
  · intro eq
    have n : some (b+1) ∈ ({none,some b} : Finset (Option Block)) := by rw [eq]; simp
    have diff : ∀ b : Block, b+1 ≠ b := by decide +kernel
    simp [diff b] at n
  rintro (_|⟨i,j⟩) h
  · simp [other]
  have : i = b := by simpa using h
  subst i
  fin_cases j <;> simp [edge,e1,e2]

private theorem untouched {b : Block} {s : Move} (h : ordinary b s) (r : Layer) :
    change P s (some (b,r)) = P (some (b,r)) := by
  have h₁ : (b,r) ≠ s.1 := fun e => h.1 (congrArg Prod.fst e.symm)
  have h₂ : (b,r) ≠ s.2 := fun e => h.2 (congrArg Prod.fst e.symm)
  simp [change,Equiv.swap_apply_def,h₁,h₂]

private theorem outside {s : Move} (won : bad F (change P s) = ∅)
    (b : Block) (h : ordinary b s) (y : Port)
    (eq : F.mate (edgeAt F P b) (P none) = P (some y)) : y.1 ≠ b := by
  rintro e
  obtain ⟨i,r⟩ := y
  change i = b at e
  subst i
  have edge := first_edge F P b
  fin_cases r
  · have : P none = P (some (b,1)) := (F.invol _ _).symm.trans (by rw [eq]; exact edge)
    cases P.injective this
  · cases P.injective (F.mate_inj _ (eq.trans edge.symm))
  · exact isolated F (change P s) b (edgeAt F P b)
      (by rw [untouched P h,untouched P h,edge])
      (by rw [change_root,untouched P h]; exact eq) won

private def insertMove (b : Block) (y : Port) : Move :=
  if b < y.1 then ((b,2),y) else (y,(b,2))

private theorem separate_insert {b : Block} {y : Port} {s : Move}
    (kept : ordinary b s) (left : y ≠ s.1) (right : y ≠ s.2) :
    Separate (insertMove b y) s := by
  have a : s.1 ≠ (b,2) := fun e => kept.1 (congrArg Prod.fst e)
  have d : s.2 ≠ (b,2) := fun e => kept.2 (congrArg Prod.fst e)
  unfold insertMove
  split <;> simp [Separate,a,d,Ne.symm left,Ne.symm right,kept.1,kept.2]
private theorem isolate (b : Block) (y : Port) (ext : y.1 ≠ b)
    (eq : F.mate (edgeAt F P b) (P none) = P (some y)) :
    simple (insertMove b y) ∧ bad F (change P (insertMove b y)) ≠ ∅ := by
  have a : (b,0) ≠ y := fun h => ext (congrArg Prod.fst h.symm)
  have d : (b,1) ≠ y := fun h => ext (congrArg Prod.fst h.symm)
  have edge := first_edge F P b
  constructor
  · unfold simple insertMove
    split
    · exact ‹b < y.1›
    exact lt_of_le_of_ne (le_of_not_gt ‹¬b < y.1›) ext
  apply isolated F _ b (edgeAt F P b)
  · unfold insertMove
    split <;> simp [change,Equiv.swap_apply_def,a,d,edge]
  rw [change_root,eq]
  unfold insertMove
  split <;> simp [change]

/-- One winning move that leaves b untouched certifies that the
root mate for its first pair lies outside b. The same forcing exchange
then works for every move leaving the row and that mate untouched. -/
theorem force_row {s : Move} (won : bad F (change P s) = ∅) (b : Block) (y : Port)
    (kept : ordinary b s)
    (eq : F.mate (edgeAt F P b) (P none) = P (some y)) :
    ∃ u, simple u ∧ bad F (change P u) ≠ ∅ ∧
      ∀ t, ordinary b t → y ≠ t.1 → y ≠ t.2 → Separate u t := by
  obtain ⟨small,failed⟩ := isolate F P b y (outside F P won b kept y eq) eq
  exact ⟨insertMove b y,small,failed,fun _ o l r => separate_insert o l r⟩

theorem force {s t : Move} (won : bad F (change P s) = ∅)
    (free : ∀ b ∈ anchors, ordinary b s ∧ ordinary b t)
    (distinct : Set.InjOn (edgeAt F P) ↑anchors) :
    ∃ u, simple u ∧ Separate u s ∧ Separate u t ∧ bad F (change P u) ≠ ∅ := by
  classical
  let used : Finset Point := {some s.1,some s.2,some t.1,some t.2}
  let dest (b : Block) := P.symm (F.mate (edgeAt F P b) (P none))
  have inj : Set.InjOn dest ↑anchors := by
    intro b hb d hd eq
    apply distinct hb hd
    rw [← F.mate_colour (edgeAt F P b) (P none),P.symm.injective eq,F.mate_colour]
  have larger : ¬anchors.image dest ⊆ used := by
    intro h
    have le := card_le_card h
    rw [card_image_of_injOn inj,six_anchors] at le
    have small : used.card ≤ 4 := by
      unfold used
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by simp)) 1)) 1)
    omega
  obtain ⟨z,hz,out⟩ := not_subset.mp larger
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  have away : dest b ≠ none := fun e =>
    F.ne _ _ (P.symm_apply_eq.mp e)
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp away
  have eq := P.symm_apply_eq.mp hy
  rw [hy] at out
  simp [used] at out
  obtain ⟨hs,ht⟩ := free b hb
  have ready := isolate F P b y (outside F P won b hs y eq) eq
  exact ⟨_,ready.1,separate_insert hs out.1 out.2.1,
    separate_insert ht out.2.2.1 out.2.2.2,ready.2⟩
end WildExchange.Cyclic
