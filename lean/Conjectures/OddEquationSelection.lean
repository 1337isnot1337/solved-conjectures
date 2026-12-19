import Conjectures.OddEquationTangent

/-! A nonconstant knot requires an entire block. If all active blocks have
at least as many centers as the test, it uses exactly one of them. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} {E : B → Law} {e : Law} {s : Choice E e} {c : B}

structure Selection {B : Type} {E : B → Law} {e : Law} (s : Choice E e) (c : B) where
  m : e.I
  j : (E c).Label → e.I
  inj : Function.Injective j
  image_eq : univ.image j = univ.erase m
  assign : ∀ l, s (j l) = .inr ⟨c,l⟩
  endpt : marked (s m) = false

theorem marks_lt (s : Choice E e) (he : Even (marks s).card) :
    (marks s).card < Fintype.card e.I := by
  have h := card_le_univ (marks s)
  obtain ⟨k,hk⟩ := he
  obtain ⟨l,hl⟩ := e.even
  have := e.size
  omega

theorem selection_of_occurs (he : Even (marks s).card) (hle : e.d ≤ (E c).d)
    (h : ∀ l, ∃ i, s i = .inr ⟨c,l⟩) : Nonempty (Selection (e:=e) s c) := by
  choose j hj using h
  have hinj : Function.Injective j := by
    intro l l' hll
    have heq := (hj l).symm.trans ((congrArg s hll).trans (hj l'))
    simpa using heq
  have hi : univ.image j ⊆ marks s := by
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    exact mem_marks.mpr (by rw [hj];rfl)
  have hh : (univ.image j).card = (E c).d := by
    rw [card_image_of_injective _ hinj,card_univ,(E c).label_card]
  have hc := marks_lt s he
  obtain ⟨m,_,hm⟩ := exists_mem_notMem_of_card_lt_card (show (marks s).card < (@univ e.I _).card
    by rw [card_univ];exact hc)
  have hx : univ.image j ⊆ univ.erase m :=
    hi.trans (subset_erase.mpr ⟨subset_univ _,hm⟩)
  refine ⟨⟨m,j,hinj,eq_of_subset_of_card_le hx ?_,hj,?_⟩⟩
  · rw [e.erase_card,hh];exact hle
  · simpa using hm

namespace Selection
variable (p : Selection (e:=e) s c)

theorem marks_eq : marks s = univ.erase p.m := by
  ext i
  constructor
  · intro hi
    have hn : i ≠ p.m := by
      intro he
      rw [he,mem_marks,p.endpt] at hi
      contradiction
    exact mem_erase.mpr ⟨hn,mem_univ i⟩
  · intro hi
    rw [← p.image_eq] at hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    exact mem_marks.mpr (by rw [p.assign];rfl)

include p in
theorem same_degree : e.d = (E c).d := by
  rw [← e.erase_card p.m,← p.image_eq,card_image_of_injective _ p.inj,
    card_univ,(E c).label_card]

include p in
theorem mark_inj : Set.InjOn s ↑(marks s) := by
  intro i hi i' hi' he
  change i ∈ marks s at hi
  change i' ∈ marks s at hi'
  rw [p.marks_eq,← p.image_eq] at hi hi'
  obtain ⟨l,_,rfl⟩ := mem_image.mp hi
  obtain ⟨l',_,rfl⟩ := mem_image.mp hi'
  rw [p.assign,p.assign] at he
  exact congrArg p.j (by simpa using he)

end Selection
end
end OddEquation
