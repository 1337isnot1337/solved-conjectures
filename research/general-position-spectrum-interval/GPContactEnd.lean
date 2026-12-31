import GPContactEndThree
import GPFour

/-! # Interpolation when a contact is a Hamilton endpoint

Combine the endpoint move with the spectrum theorem for Hamilton paths
and the split theorem for scores from four. On the side opposite the
chosen endpoint it suffices to have one contact.
-/

namespace GPInterval.Rank
open Finset Pair.Top

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex and two distinct neighbours form a transitively orientable
triple. It suffices to make the centre a source. -/
private theorem capacity_three {U D : Arcs V} {a f h : V}
    (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (o : Orients U D) (af : U a f) (ah : U a h) (ne : f ≠ h) : 3 ≤ cap U univ := by
  classical
  obtain ⟨E,e,_,src,_⟩ := Track.make_source U D sym o a {a}
    (by simp [General]) (mem_singleton_self _)
  have ef := ((e a f).2.2 af).resolve_right (src f)
  have eh := ((e a h).2.2 ah).resolve_right (src h)
  have tr : TransitiveOn E {a,f,h} := by
    intro x hx y hy z hz xy yz
    have ya : y ≠ a := fun eq => src x (eq ▸ xy)
    have za : z ≠ a := fun eq => src y (eq ▸ yz)
    have diff {i j} (ij : E i j) : i ≠ j := fun eq => loopless j (eq ▸ (e i j).1 ij)
    have nx := diff xy
    have ny := diff yz
    have nz : x ≠ z := fun eq => (e x y).2.1 xy (eq.symm ▸ yz)
    simp only [mem_insert,mem_singleton] at hx hy hz
    grind
  have size : 3 ≤ ({a,f,h} : Finset V).card := two_lt_card_iff.mpr
    ⟨a,f,h,by simp,by simp,by simp,fun eq => loopless f (eq ▸ af),
      fun eq => loopless h (eq ▸ ah),ne⟩
  exact size.trans (Pair.trans_bound e (subset_univ _) tr)

/-- One contact suffices on the opposite side from a Hamilton endpoint
with at least one further contact on its own side. -/
theorem split_contact_end_right_three (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (left : Z.Nonempty) (right : 2 ≤ C.card)
    (endpoint : ∃ s, PathOrder U B s ∧ ∃ h ∈ C, s h + 1 = B.card)
    (D : Arcs V) (o : Orients U D) (two : score D ≤ 2) :
    ∃ E, Orients U E ∧ score E = 3 := by
  obtain ⟨s,order,h,hh,sh⟩ := endpoint
  obtain ⟨a,ha⟩ := left
  obtain ⟨f,hf,ne⟩ : ∃ f ∈ C, f ≠ h := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp right
    by_cases uh : u = h
    · exact ⟨v,hv,fun vh => uv (uh.trans vh.symm)⟩
    exact ⟨u,hu,uh⟩
  have ah := (cross a (za ha) h (cb hh)).mpr ⟨ha,hh⟩
  have af := (cross a (za ha) f (cb hf)).mpr ⟨ha,hf⟩
  by_cases trace : HasPath U univ
  · exact (traceable_spectrum U sym loopless trace (right.trans (card_le_univ C)) 3).mpr
      ⟨by decide,capacity_three sym loopless o af ah ne⟩
  have cut : SplitCut U A B a h := by
    refine ⟨sym,loopless,cover,dis,za ha,cb hh,ah,?_⟩
    intro x hx y hy
    rw [cross x hx y hy,cross x hx h (cb hh),sym y a,cross a (za ha) y hy]
    simp [ha,hh]
  obtain ⟨_,_,_,_,ord⟩ := ContactEnd.choose_order cut path order sh (cb hf) af ne trace ⟨D,o,two⟩
  exact ContactEnd.contact_three ord

/-- A split with two contacts on each side, Hamilton paths on both
sides and a contact endpoint on one side realizes three if it realizes two. -/
theorem split_contact_end_three (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (endpoint : (∃ r, PathOrder U A r ∧ ∃ w ∈ Z, r w + 1 = A.card) ∨
      (∃ s, PathOrder U B s ∧ ∃ h ∈ C, s h + 1 = B.card))
    (D : Arcs V) (o : Orients U D) (two : score D = 2) :
    ∃ E, Orients U E ∧ score E = 3 := by
  rcases endpoint with l | r
  · exact split_contact_end_right_three U sym loopless B A C Z ((union_comm ..).trans cover)
      dis.symm cb za (fun y hy x hx => (sym y x).trans ((cross x hx y hy).trans and_comm))
      other (card_pos.mp (by omega)) left l D o two.le
  exact split_contact_end_right_three U sym loopless A B Z C cover dis za cb cross path
    (card_pos.mp (by omega)) right r D o two.le

/-- The orientation scores form an interval whenever one of the two
parts has a Hamilton path ending at a contact. -/
theorem split_contact_end_interval (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (endpoint : (∃ r, PathOrder U A r ∧ ∃ w ∈ Z, r w + 1 = A.card) ∨
      (∃ s, PathOrder U B s ∧ ∃ h ∈ C, s h + 1 = B.card)) : Interval U := by
  intro D E o e t lo hi
  have two : 2 ≤ score D := by
    obtain ⟨T,_,size⟩ := exists_subset_card_eq left
    have gen : General D T := by
      intro x hx y hy z hz xy yz xz
      exact (size.le.not_gt (two_lt_card_iff.mpr ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩)).elim
    exact size.symm.trans_le (score_bound D T gen)
  by_cases eq : score D = t
  · exact ⟨D,o,eq⟩
  by_cases big : 4 ≤ t
  · obtain ⟨S,g,size⟩ := score_max E
    exact split_multiple_band U sym loopless A B Z C cover dis za cb cross path other
      left right t big ((hi.trans_eq size.symm).trans (cap_upper U E e univ S (subset_univ _) g))
  rw [show t = 3 by omega]
  exact split_contact_end_three U sym loopless A B Z C cover dis za cb cross path other
    left right endpoint D o (by omega)

end GPInterval.Rank
