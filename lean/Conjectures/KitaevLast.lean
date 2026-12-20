import Conjectures.KitaevReduction

/-!
# Ordering a last-predecessor group

With no induced two-plus-two, strict predecessor sets of incomparable
letters are nested. Ordering by their sizes enforces every required
precedence, even when the corresponding neighborhoods intersect.
-/

namespace KitaevTours.Last
open Surplus Finset SemiTransitive
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {a b x y z i j : V}

def before (D : SemiTransitive G) (X : Finset V) (x : V) :=
  X.filter fun z => D.Reach z x ∧ z ≠ x

def number (D : SemiTransitive G) (X : Finset V) (x : V) : ℕ :=
  (before D X x).card * Fintype.card V + (Fintype.equivFin V x).val

theorem number_lt (h : before D X x ⊂ before D X y) : number D X x < number D X y := by
  have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt (card_lt_card h))
  rw [Nat.succ_mul] at e
  have := (Fintype.equivFin V x).isLt
  unfold number
  omega

theorem unique (D : SemiTransitive G) (X : Finset V) : Function.Injective (number D X) := by
  intro x y he
  have eq : (before D X x).card = (before D X y).card := by
    by_contra h
    have hx := (Fintype.equivFin V x).isLt
    have hy := (Fintype.equivFin V y).isLt
    unfold number at he
    rcases lt_or_gt_of_ne h with lt|gt
    · have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at e
      omega
    have e := Nat.mul_le_mul_right (Fintype.card V) (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at e
    omega
  unfold number at he
  rw [eq] at he
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel he))

theorem increasing (reach : D.Reach x y) (ne : x ≠ y) :
    number D univ x < number D univ y := by
  apply number_lt
  constructor
  · intro z hz
    obtain ⟨m,r,n⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,r.trans reach,fun e => ne (D.antisymm reach (e ▸ r))⟩
  intro bad
  exact (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ x,reach,ne⟩))).2.2 rfl

theorem weak (reach : D.Reach x y) : number D univ x ≤ number D univ y := by
  by_cases e : x = y
  · rw [e]
  exact (increasing reach e).le

omit [Fintype V] in
theorem mem_before : z ∈ before D X x ↔ z ∈ X ∧ D.Reach z x ∧ z ≠ x := mem_filter

variable [DecidableEq V] in

theorem nested (none : NoTwoTwo D X) (hx : x ∈ X) (hy : y ∈ X)
    (xy : ¬D.Reach x y) (yx : ¬D.Reach y x)
    (le : number D X x ≤ number D X y) : before D X x ⊆ before D X y := by
  intro a ha
  by_contra no
  have sub : ¬ before D X y ⊆ before D X x :=
    fun h => (not_lt.mpr le) (number_lt ⟨h,fun back => no (back ha)⟩)
  obtain ⟨b,hb,no'⟩ := not_subset.mp sub
  obtain ⟨ma,ax,nax⟩ := mem_before.mp ha
  obtain ⟨mb,by',nby⟩ := mem_before.mp hb
  have ay : ¬D.Reach a y := fun h => no (mem_before.mpr ⟨ma,h,fun e => yx (e ▸ ax)⟩)
  have bx : ¬D.Reach b x := fun h => no' (mem_before.mpr ⟨mb,h,fun e => xy (e ▸ by')⟩)
  have ab : a ≠ b := fun e => ay (e ▸ by')
  have nay : a ≠ y := fun e => ay (e ▸ Relation.ReflTransGen.refl)
  have nxb : x ≠ b := fun e => bx (e ▸ Relation.ReflTransGen.refl)
  have nxy : x ≠ y := fun e => xy (e ▸ Relation.ReflTransGen.refl)
  apply none a x b y
  · intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨by simp [nax,nby,ab,nay,nxb,nxy],ax,by',?_⟩
  intro u hu v hv
  simp at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact ⟨fun h => ay (h.trans by'),fun h => bx (h.trans ax)⟩
  · exact ⟨ay,fun h => yx (h.trans ax)⟩
  · exact ⟨fun h => xy (h.trans by'),bx⟩
  exact ⟨xy,yx⟩

def Source (D : SemiTransitive G) (x : V) := ∀ y, D.Reach y x → y = x

structure Group (D : SemiTransitive G) (X : Finset V) (i x : V) : Prop where
  mem : x ∈ X
  label : i ∈ neighbors G X
  reach : D.Reach i x
  last : ∀ j ∈ neighbors G X, D.Reach j x → number D univ j ≤ number D univ i

omit [Fintype V] in
theorem penultimate (h : D.Reach y x) (ne : y ≠ x) :
    ∃ j, D.Reach y j ∧ D.Reach j x ∧ G.Adj j x := by
  cases h with
  | refl => exact (ne rfl).elim
  | tail p e => exact ⟨_,p,.single e,D.adj.mpr (.inl e)⟩

theorem group_of (hx : x ∈ X) (h : ¬Source D x) : ∃ i, Group D X i x := by
  unfold Source at h
  push Not at h
  obtain ⟨y,hy,ne⟩ := h
  obtain ⟨j,_,r,e⟩ := penultimate hy ne
  let L := (neighbors G X).filter fun u => D.Reach u x
  have hj : j ∈ L := mem_filter.mpr ⟨mem_neighbors.mpr ⟨x,hx,e.symm⟩,r⟩
  obtain ⟨i,hi,max⟩ := L.exists_max_image (number D univ) ⟨j,hj⟩
  exact ⟨i,hx,(mem_filter.mp hi).1,(mem_filter.mp hi).2,
    fun v hv p => max v (mem_filter.mpr ⟨hv,p⟩)⟩

theorem Group.adj (h : Group D X i x) (disj : Disjoint X (neighbors G X)) : G.Adj i x := by
  have ne : i ≠ x := fun e => disjoint_left.mp disj h.mem (e ▸ h.label)
  obtain ⟨j,ij,jx,e⟩ := penultimate h.reach ne
  have le := h.last j (mem_neighbors.mpr ⟨x,h.mem,e.symm⟩) jx
  rwa [unique D univ (le.antisymm (weak ij))] at e

theorem Group.antichain (p : Group D X i x) (q : Group D X i y)
    (disj : Disjoint X (neighbors G X)) (ne : x ≠ y) : ¬D.Reach x y := by
  intro h
  obtain ⟨j,xj,jy,e⟩ := penultimate h ne
  have le := q.last j (mem_neighbors.mpr ⟨y,q.mem,e.symm⟩) jy
  have n : i ≠ x := fun he => disjoint_left.mp disj p.mem (he ▸ p.label)
  have := increasing p.reach n
  have := weak xj
  omega

end
end KitaevTours.Last
