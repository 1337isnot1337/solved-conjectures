import WildProjectionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

namespace WildFour.Factorization
open Finset

/-- A six-point matching with two specified isolated points admits the
labels used in the exceptional-role calculation. -/
theorem six_pair_labels {X : Type*} [Fintype X] [DecidableEq X]
    (card : Fintype.card X = 6) (g : X → X) (inv : Function.Involutive g)
    (d e : X) (de : d ≠ e) (gd : g d = d) (ge : g e = e)
    (fixed : ∀ x, g x = x → x = d ∨ x = e) :
    ∃ f : Fin 6 ≃ X, f 4 = d ∧ f 5 = e ∧
      g (f 0) = f 1 ∧ g (f 2) = f 3 := by
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show ({d,e} : Finset X).card < (univ : Finset X).card by
      rw [card_univ, card]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert, mem_singleton, not_or] at ha
  have ad : a ≠ d := ha.1
  have ae : a ≠ e := ha.2
  have ba : g a ≠ a := fun h => (fixed a h).elim ad ae
  have bd : g a ≠ d := fun h => ad (by simpa only [inv a, gd] using congrArg g h)
  have be : g a ≠ e := fun h => ae (by simpa only [inv a, ge] using congrArg g h)
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({d,e,a,g a} : Finset X).card < (univ : Finset X).card by
      rw [card_univ, card]; exact lt_of_le_of_lt card_le_four (by decide))
  simp only [mem_insert, mem_singleton, not_or] at hc
  obtain ⟨cd, ce, ca, cb⟩ := hc
  have fc : g c ≠ c := fun h => (fixed c h).elim cd ce
  have fd : g c ≠ d := fun h => cd (by simpa only [inv c, gd] using congrArg g h)
  have fe : g c ≠ e := fun h => ce (by simpa only [inv c, ge] using congrArg g h)
  have fa : g c ≠ a := fun h => cb (by simpa only [inv c] using congrArg g h)
  have fb : g c ≠ g a := fun h => ca (inv.injective h)
  let f : Fin 6 → X := fun i => if i = 0 then a else if i = 1 then g a else
    if i = 2 then c else if i = 3 then g c else if i = 4 then d else e
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp only [f] at eq ⊢
    all_goals first
      | exact False.elim (ad eq)
      | exact False.elim (ad eq.symm)
      | exact False.elim (ae eq)
      | exact False.elim (ae eq.symm)
      | exact False.elim (ba eq)
      | exact False.elim (ba eq.symm)
      | exact False.elim (bd eq)
      | exact False.elim (bd eq.symm)
      | exact False.elim (be eq)
      | exact False.elim (be eq.symm)
      | exact False.elim (cd eq)
      | exact False.elim (cd eq.symm)
      | exact False.elim (ce eq)
      | exact False.elim (ce eq.symm)
      | exact False.elim (ca eq)
      | exact False.elim (ca eq.symm)
      | exact False.elim (cb eq)
      | exact False.elim (cb eq.symm)
      | exact False.elim (fc eq)
      | exact False.elim (fc eq.symm)
      | exact False.elim (fd eq)
      | exact False.elim (fd eq.symm)
      | exact False.elim (fe eq)
      | exact False.elim (fe eq.symm)
      | exact False.elim (fa eq)
      | exact False.elim (fa eq.symm)
      | exact False.elim (fb eq)
      | exact False.elim (fb eq.symm)
      | exact False.elim (de eq)
      | exact False.elim (de eq.symm)
  have surj : Function.Surjective f := by
    exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simpa using card.symm⟩).2
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩, rfl, rfl, rfl, rfl⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

/-- Delete a vertex of a matching, leaving its former partner isolated. -/
def projectionCut {X : Type*} [DecidableEq X] (g : X → X) (a : X)
    (x : {x : X // x ≠ a}) : {x : X // x ≠ a} :=
  if h : g x.val = a then x else ⟨g x.val,h⟩

theorem projectionCut_invol {X : Type*} [DecidableEq X] (g : X → X)
    (inv : Function.Involutive g) (a : X) :
    Function.Involutive (projectionCut g a) := by
  intro x
  by_cases h : g x.val = a
  · simp [projectionCut, h]
  · have h' : g (g x.val) ≠ a := by simpa only [inv x.val] using x.property
    simp only [projectionCut, dite_eq_right h, dite_eq_right h']
    exact Subtype.ext (inv x.val)

theorem projectionCut_fixed {X : Type*} [DecidableEq X] (g : X → X)
    (inv : Function.Involutive g) (a : X) (x : {x : X // x ≠ a}) :
    projectionCut g a x = x ↔ g x.val = x.val ∨ x.val = g a := by
  by_cases h : g x.val = a
  · have h' : x.val = g a := by simpa only [inv x.val] using congrArg g h
    rw [projectionCut, dite_eq_left h]
    exact iff_of_true rfl (Or.inr h')
  · have h' : x.val ≠ g a := fun he => h (by rw [he, inv a])
    simp [projectionCut, h, Subtype.ext_iff, h']

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

theorem projection_odd_invol {z x : V} (c : C) (xz : x ≠ z) :
    F.oddMate z c (F.oddMate z c x) = x := by
  by_cases h : F.mate c x = z
  · simp [oddMate,h]
  · simp [oddMate,h,F.invol,xz]

theorem projection_odd_fixed {z x : V} (c : C) :
    F.oddMate z c x = x ↔ x = F.mate c z := by
  by_cases h : F.mate c x = z
  · have h' : x = F.mate c z := by simpa only [F.invol] using congrArg (F.mate c) h
    rw [oddMate, ite_eq_left h]
    exact iff_of_true rfl h'
  · have h' : x ≠ F.mate c z := fun he => h (by rw [he,F.invol])
    simp [oddMate,h,F.ne,h']

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

/-- Normalize a seven-point involution after deleting a nonfixed point. -/
theorem seven_pair_labels {X : Type*} [Fintype X] [DecidableEq X]
    (card : Fintype.card X = 7) (g : X → X) (inv : Function.Involutive g)
    (d : X) (fix : ∀ x, g x = x ↔ x = d) (a : X) (ad : a ≠ d) :
    ∃ f : Fin 6 ≃ {x : X // x ≠ a},
      (f 4).val = d ∧ (f 5).val = g a ∧
      g (f 0).val = (f 1).val ∧ g (f 2).val = (f 3).val := by
  have ga : g a ≠ a := fun h => ad ((fix a).mp h)
  have gd : g d = d := (fix d).mpr rfl
  have dga : d ≠ g a := by
    intro h
    have : d = a := by simpa only [gd, inv a] using congrArg g h
    exact ad this.symm
  let d' : {x : X // x ≠ a} := ⟨d,ad.symm⟩
  let e' : {x : X // x ≠ a} := ⟨g a,ga⟩
  have sze : Fintype.card {x : X // x ≠ a} = 6 := by
    rw [Fintype.card_subtype_compl]
    simp [card]
  obtain ⟨f,fd,fe,f01,f23⟩ := six_pair_labels sze (projectionCut g a)
    (projectionCut_invol g inv a) d' e'
    (fun he => dga (congrArg Subtype.val he))
    ((projectionCut_fixed g inv a d').mpr (Or.inl gd))
    ((projectionCut_fixed g inv a e').mpr (Or.inr rfl))
    (by
      intro x hx
      rcases (projectionCut_fixed g inv a x).mp hx with h | h
      · exact Or.inl (Subtype.ext ((fix x.val).mp h))
      · exact Or.inr (Subtype.ext h))
  have pair (i j : Fin 6) (ij : i ≠ j) (eq : projectionCut g a (f i) = f j) :
      g (f i).val = (f j).val := by
    by_cases h : g (f i).val = a
    · have : f i = f j := by simpa only [projectionCut, dite_eq_left h] using eq
      exact False.elim (ij (f.injective this))
    · simpa only [projectionCut, dite_eq_right h] using congrArg Subtype.val eq
  exact ⟨f,congrArg Subtype.val fd,congrArg Subtype.val fe,
    pair 0 1 (by decide) f01,pair 2 3 (by decide) f23⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}

theorem projection_mate_of_odd {z x y : V} {c : C}
    (eq : F.oddMate z c x = y) (ne : x ≠ y) : F.mate c x = y := by
  unfold oddMate at eq
  split at eq
  · exact False.elim (ne eq)
  · exact eq

/-- Identifies deleting a point inside a finite subtype with finset erasure. -/
def projectionEraseEquiv (A : Finset V) (a : ↥A) :
    {x : ↥A // x ≠ a} ≃ ↥(A.erase a.val) where
  toFun x := ⟨x.val.val, mem_erase.mpr
    ⟨fun eq => x.property (Subtype.ext eq),x.val.property⟩⟩
  invFun x := ⟨⟨x.val,(mem_erase.mp x.property).2⟩,
    fun eq => (mem_erase.mp x.property).1 (congrArg Subtype.val eq)⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}

namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

noncomputable def projHue (x : ↥(M 0)) (t : Fin 3) : Fin 3 :=
  Classical.choose (h.target 0 x.val x.property t)

theorem projHue_mem (x : ↥(M 0)) (t : Fin 3) :
    F.oddMate z (E (h.projHue x t)) x.val ∈ M t :=
  (Classical.choose_spec (h.target 0 x.val x.property t)).1

theorem projHue_eq (x : ↥(M 0)) (t j : Fin 3)
    (hm : F.oddMate z (E j) x.val ∈ M t) : h.projHue x t = j :=
  ((Classical.choose_spec (h.target 0 x.val x.property t)).2 j hm).symm

noncomputable def projInternal (x : ↥(M 0)) : ↥(M 0) :=
  ⟨F.oddMate z (E (h.projHue x 0)) x.val,h.projHue_mem x 0⟩

theorem projInternal_invol : Function.Involutive h.projInternal := by
  intro x
  have inv : F.oddMate z (E (h.projHue x 0)) (h.projInternal x).val = x.val :=
    F.projection_odd_invol _ (fun eq => h.root 0 (eq ▸ x.property))
  have hue : h.projHue (h.projInternal x) 0 = h.projHue x 0 :=
    h.projHue_eq _ _ _ (inv.symm ▸ x.property)
  apply Subtype.ext
  change F.oddMate z (E (h.projHue (h.projInternal x) 0)) _ = _
  rw [hue]
  exact inv

theorem projInternal_fixed (x : ↥(M 0)) :
    h.projInternal x = x ↔ x.val = F.mate (E 0) z := by
  constructor
  · intro eq
    have eq' : x.val = F.mate (E (h.projHue x 0)) z :=
      (F.projection_odd_fixed _).mp (congrArg Subtype.val eq)
    have hue : h.projHue x 0 = 0 := h.unique (h.home _) (eq' ▸ x.property)
    simpa only [hue] using eq'
  · intro eq
    have odd : F.oddMate z (E 0) x.val = x.val := (F.projection_odd_fixed _).mpr eq
    have hue : h.projHue x 0 = 0 := h.projHue_eq _ _ _ (odd.symm ▸ x.property)
    apply Subtype.ext
    change F.oddMate z (E (h.projHue x 0)) x.val = x.val
    rw [hue]
    exact odd

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}

namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

theorem projHue_cross (x : ↥(M 0)) (t : Fin 3) (ne : t ≠ 0) :
    F.mate (E (h.projHue x t)) x.val ∈ M t := by
  have hm := h.projHue_mem x t
  unfold oddMate at hm
  split at hm
  · exact False.elim (ne (h.unique hm x.property))
  · exact hm

/-- Every actual exceptional matching has one of the labelled local
placements. The index equivalence is constructed from its internal pairs. -/
theorem roles {a : Fin 3 → V} {s : ProjSigs}
    (seed : F.ProjSeed z M E a s) :
    ∃ (ix : ↥(projErase M a 0) ≃ Fin 6) (q : ProjPlacement),
      F.ProjRoles z M E a ix q := by
  let a' : ↥(M 0) := ⟨a 0,seed.mem 0⟩
  let d' : ↥(M 0) := ⟨F.mate (E 0) z,h.home 0⟩
  have ad : a' ≠ d' := fun eq => seed.ordinary 0 0 (congrArg Subtype.val eq).symm
  obtain ⟨f,fd,fe,f01,f23⟩ := seven_pair_labels
    (by simpa using h.size 0) h.projInternal h.projInternal_invol d'
    (fun x => by
      rw [h.projInternal_fixed]
      exact ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)
    a' ad
  let w : Fin 6 ≃ ↥(projErase M a 0) := f.trans (projectionEraseEquiv (M 0) a')
  let ix := w.symm
  let point (k : Fin 6) : ↥(M 0) := (f k).val
  have label (k : Fin 6) : projLabel ix k = (point k).val := rfl
  have distinct (i j : Fin 6) (ne : i ≠ j) : (point i).val ≠ (point j).val := by
    intro eq
    exact ne (f.injective (Subtype.ext (Subtype.ext eq)))
  obtain ⟨jb,hjb⟩ := Finite.surjective_of_injective (seed.perms 1) 0
  obtain ⟨jd,hjd⟩ := Finite.surjective_of_injective (seed.perms 2) 0
  have bm : F.mate (E jb) (a 1) ∈ projErase M a 0 := by
    simpa only [hjb,projErase] using seed.partner 1 jb
  have dm : F.mate (E jd) (a 2) ∈ projErase M a 0 := by
    simpa only [hjd,projErase] using seed.partner 2 jd
  let x : Fin 6 := ix ⟨F.mate (E jb) (a 1),bm⟩
  let y : Fin 6 := ix ⟨F.mate (E jd) (a 2),dm⟩
  have lx : (point x).val = F.mate (E jb) (a 1) :=
    congrArg Subtype.val (ix.symm_apply_apply ⟨_,bm⟩)
  have ly : (point y).val = F.mate (E jd) (a 2) :=
    congrArg Subtype.val (ix.symm_apply_apply ⟨_,dm⟩)
  have bx : h.projHue (point x) 1 = jb := by
    apply h.projHue_eq
    rw [lx]
    simpa only [oddMate,F.invol,ite_eq_right
      (show a 1 ≠ z from fun eq => h.root 1 (eq ▸ seed.mem 1))] using seed.mem 1
  have dy : h.projHue (point y) 2 = jd := by
    apply h.projHue_eq
    rw [ly]
    simpa only [oddMate,F.invol,ite_eq_right
      (show a 2 ≠ z from fun eq => h.root 2 (eq ▸ seed.mem 2))] using seed.mem 2
  let q : ProjPlacement :=
    ⟨h.projHue (point 0) 0,h.projHue (point 2) 0,h.projHue a' 0,
      fun k => h.projHue (point k) 1,fun k => h.projHue (point k) 2,x,y⟩
  refine ⟨ix,q,?_⟩
  constructor
  · exact projection_mate_of_odd (congrArg Subtype.val f01) (distinct 0 1 (by decide))
  · exact projection_mate_of_odd (congrArg Subtype.val f23) (distinct 2 3 (by decide))
  · exact (congrArg Subtype.val fd).symm
  · have ne : a 0 ≠ (point 5).val := fun eq => (f 5).property (Subtype.ext eq.symm)
    exact projection_mate_of_odd (congrArg Subtype.val fe).symm ne
  · intro k
    exact h.projHue_cross (point k) 1 (by decide)
  · intro k
    exact h.projHue_cross (point k) 2 (by decide)
  · change F.mate (E (h.projHue (point x) 1)) (a 1) = _
    rw [bx,label,lx]
  · change F.mate (E (h.projHue (point y) 2)) (a 2) = _
    rw [dy,label,ly]

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset

namespace ProjPlacement

def relabel (q : ProjPlacement) (p : Equiv.Perm (Fin 6)) (l r : Fin 3) : ProjPlacement :=
  ⟨l,r,q.contact,q.toB ∘ p,q.toD ∘ p,p.symm q.x,p.symm q.y⟩

theorem key_relabel (q : ProjPlacement) (p : Equiv.Perm (Fin 6)) (l r : Fin 3) (i : Fin 6) :
    (q.relabel p l r).key i = q.key (p i) := by
  have eq (a : Fin 6) : i = p.symm a ↔ p i = a := by
    constructor
    · intro h
      rw [h, p.apply_symm_apply]
    · intro h
      exact (p.symm_apply_apply i).symm.trans (congrArg p.symm h)
  simp only [key, relabel, Function.comp_apply, eq]

end ProjPlacement

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V}
variable {ix : ↥(projErase M a 0) ≃ Fin 6} {q : ProjPlacement}

theorem projLabel_relabel (ix : ↥(projErase M a 0) ≃ Fin 6)
    (p : Equiv.Perm (Fin 6)) (i : Fin 6) :
    projLabel (ix.trans p.symm) i = projLabel ix (p i) := rfl

namespace ProjRoles

theorem relabel (r : F.ProjRoles z M E a ix q) (p : Equiv.Perm (Fin 6)) (l u : Fin 3)
    (four : p 4 = 4) (five : p 5 = 5)
    (pair01 : F.mate (E l) (projLabel ix (p 0)) = projLabel ix (p 1))
    (pair23 : F.mate (E u) (projLabel ix (p 2)) = projLabel ix (p 3)) :
    F.ProjRoles z M E a (ix.trans p.symm) (q.relabel p l u) := by
  refine ⟨pair01,pair23,?_,?_,?_,?_,?_,?_⟩
  · simpa only [projLabel_relabel,four] using r.special
  · simpa only [projLabel_relabel,five,ProjPlacement.relabel] using r.exposed
  · intro k
    exact r.crossB (p k)
  · intro k
    exact r.crossD (p k)
  · simpa only [ProjPlacement.relabel,Function.comp_apply,projLabel_relabel,
      p.apply_symm_apply] using r.exposedB
  · simpa only [ProjPlacement.relabel,Function.comp_apply,projLabel_relabel,
      p.apply_symm_apply] using r.exposedD

/-- Order the colours of the two retained pairs by swapping the pairs. -/
theorem order_pairs (r : F.ProjRoles z M E a ix q) :
    ∃ ix' q', F.ProjRoles z M E a ix' q' ∧ q'.left ≤ q'.right := by
  by_cases h : q.left ≤ q.right
  · exact ⟨ix,q,r,h⟩
  let p : Equiv.Perm (Fin 6) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have p0 : p 0 = 2 := by decide
  have p1 : p 1 = 3 := by decide
  have p2 : p 2 = 0 := by decide
  have p3 : p 3 = 1 := by decide
  have r' := r.relabel p q.right q.left (by decide) (by decide)
    (by simpa only [p0,p1] using r.pair23) (by simpa only [p2,p3] using r.pair01)
  exact ⟨_,_,r',le_of_lt (lt_of_not_ge h)⟩

/-- Order the two endpoints of the first retained pair. -/
theorem order_first (r : F.ProjRoles z M E a ix q) (h : q.left ≤ q.right) :
    ∃ ix' q', F.ProjRoles z M E a ix' q' ∧ q'.left ≤ q'.right ∧ q'.key 0 ≤ q'.key 1 := by
  by_cases hk : q.key 0 ≤ q.key 1
  · exact ⟨ix,q,r,h,hk⟩
  let p : Equiv.Perm (Fin 6) := Equiv.swap 0 1
  have p0 : p 0 = 1 := by decide
  have p1 : p 1 = 0 := by decide
  have p2 : p 2 = 2 := by decide
  have p3 : p 3 = 3 := by decide
  have reverse : F.mate (E q.left) (projLabel ix 1) = projLabel ix 0 := by
    rw [← r.pair01,F.invol]
  have r' := r.relabel p q.left q.right (by decide) (by decide)
    (by simpa only [p0,p1] using reverse) (by simpa only [p2,p3] using r.pair23)
  refine ⟨_,_,r',h,?_⟩
  simpa only [ProjPlacement.key_relabel,p0,p1] using (le_of_lt (lt_of_not_ge hk))

/-- Order the second pair without changing the first pair's order. -/
theorem order_second (r : F.ProjRoles z M E a ix q) (h : q.left ≤ q.right)
    (hk : q.key 0 ≤ q.key 1) :
    ∃ ix' q', F.ProjRoles z M E a ix' q' ∧ q'.sorted = true := by
  by_cases ht : q.key 2 ≤ q.key 3
  · exact ⟨ix,q,r,by simp only [ProjPlacement.sorted,decide_eq_true_eq]; exact ⟨h,hk,ht⟩⟩
  let p : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  have p0 : p 0 = 0 := by decide
  have p1 : p 1 = 1 := by decide
  have p2 : p 2 = 3 := by decide
  have p3 : p 3 = 2 := by decide
  have reverse : F.mate (E q.right) (projLabel ix 3) = projLabel ix 2 := by
    rw [← r.pair23,F.invol]
  have r' := r.relabel p q.left q.right (by decide) (by decide)
    (by simpa only [p0,p1] using r.pair01) (by simpa only [p2,p3] using reverse)
  refine ⟨_,_,r',?_⟩
  simp only [ProjPlacement.sorted,decide_eq_true_eq]
  refine ⟨h,?_,?_⟩
  · simpa only [ProjPlacement.key_relabel,p0,p1] using hk
  · simpa only [ProjPlacement.key_relabel,p2,p3] using (le_of_lt (lt_of_not_ge ht))

end ProjRoles

/-- Every actual exceptional-role assignment admits the sorted labels
used by the finite certificate search. -/
theorem ThreeHomes.sorted_roles (h : F.ThreeHomes z M E) {s : ProjSigs}
    (seed : F.ProjSeed z M E a s) :
    ∃ ix q, F.ProjRoles z M E a ix q ∧ q.sorted = true := by
  obtain ⟨ix,q,r⟩ := h.roles seed
  obtain ⟨ix,q,r,hp⟩ := r.order_pairs
  obtain ⟨ix,q,r,hp,hk⟩ := r.order_first hp
  exact r.order_second hp hk

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

/-- Binary words, with the first coordinate changing fastest. -/
def projBits : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (projBits n).flatMap fun b => [Fin.cons false b, Fin.cons true b]

theorem mem_projBits {n : ℕ} (b : Fin n → Bool) : b ∈ projBits n := by
  induction n with
  | zero =>
    have eq : b = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [projBits, eq]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨fun i => b i.succ, ih _, ?_⟩
    have eq : b = Fin.cons (b 0) (fun i => b i.succ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [eq]
    cases b 0 <;> simp

/-- The two ordered ways to fill the other colours at a point. -/
def projOther (h : Fin 3) (b : Bool) : Fin 3 × Fin 3 :=
  if b then (h+2,h+1) else (h+1,h+2)

theorem projOther_complete (h b d : Fin 3)
    (hb : h ≠ b) (hd : h ≠ d) (bd : b ≠ d) :
    ∃ bit, projOther h bit = (b,d) := by
  fin_cases h <;> fin_cases b <;> fin_cases d <;>
    simp_all [projOther]

/-- Six explicit summands avoid a finite-set traversal during evaluation. -/
def projCount (f : Fin 6 → Fin 3) (j : Fin 3) : ℕ :=
  (if f 0 = j then 1 else 0) + (if f 1 = j then 1 else 0) +
  (if f 2 = j then 1 else 0) + (if f 3 = j then 1 else 0) +
  (if f 4 = j then 1 else 0) + (if f 5 = j then 1 else 0)

theorem projCount_eq (f : Fin 6 → Fin 3) (j : Fin 3) :
    projCount f j = (univ.filter (fun k => f k = j)).card := by
  simp only [projCount, card_filter, Fin.sum_univ_succ]
  simp [Nat.add_assoc]

def projHome (l r a : Fin 3) (k : Fin 6) : Fin 3 :=
  if k < 2 then l else if k < 4 then r else if k = 4 then 0 else a

def projAssign (l r a : Fin 3) (bits : Fin 6 → Bool) : ProjPlacement :=
  ⟨l,r,a,(fun k => (projOther (projHome l r a k) (bits k)).1),
    (fun k => (projOther (projHome l r a k) (bits k)).2),0,0⟩

def projAA (T : ProjProfiles) (l r : Fin 3) : Bool :=
  decide ((T 0).aa = (if l = 0 then 1 else 0) + (if r = 0 then 1 else 0)) &&
  decide ((T 1).aa = (if l = 1 then 1 else 0) + (if r = 1 then 1 else 0)) &&
  decide ((T 2).aa = (if l = 2 then 1 else 0) + (if r = 2 then 1 else 0))

def projCross (T : ProjProfiles) (q : ProjPlacement) (b d : Fin 3) : Bool :=
  decide (projCount q.toB 0 = (T 0).ab + if b = 0 then 1 else 0) &&
  decide (projCount q.toB 1 = (T 1).ab + if b = 1 then 1 else 0) &&
  decide (projCount q.toB 2 = (T 2).ab + if b = 2 then 1 else 0) &&
  decide (projCount q.toD 0 = (T 0).ad + if d = 0 then 1 else 0) &&
  decide (projCount q.toD 1 = (T 1).ad + if d = 1 then 1 else 0) &&
  decide (projCount q.toD 2 = (T 2).ad + if d = 2 then 1 else 0)

def projPlacements (T : ProjProfiles) (s : ProjSigs) : List ProjPlacement := do
  let l ← List.finRange 3
  let r ← (List.finRange 3).filter (projAA T l)
  let a ← (List.finRange 3).filter (fun j => decide (s 0 j = 0))
  let b ← (List.finRange 3).filter (fun j => decide (s 1 j = 0))
  let d ← (List.finRange 3).filter (fun j => decide (s 2 j = 0))
  let bits ← projBits 6
  let q := projAssign l r a bits
  let _ ← if projCross T q b d then [()] else []
  let x ← (List.finRange 6).filter (fun k => decide (q.toB k = b))
  let y ← (List.finRange 6).filter (fun k => decide (q.toD k = d))
  pure {q with x := x, y := y}


theorem projCount_erase (f : Fin 6 → Fin 3) (j : Fin 3) (x : Fin 6) :
    projCount f j = (univ.filter (fun k => f k = j ∧ k ≠ x)).card +
      if f x = j then 1 else 0 := by
  rw [projCount_eq]
  have eq : univ.filter (fun k => f k = j ∧ k ≠ x) =
      (univ.filter (fun k => f k = j)).erase x := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [eq]
  by_cases hx : f x = j
  · rw [ite_eq_left hx]
    have memx : x ∈ (univ.filter (fun k => f k = j)) := by simp [hx]
    exact (card_erase_add_one memx).symm
  · rw [ite_eq_right hx, Nat.add_zero, erase_eq_of_notMem (by simpa using hx)]

namespace ProjPlacement

theorem Fits.mem {T : ProjProfiles} {s : ProjSigs} {q : ProjPlacement}
    (h : q.Fits T s) : q ∈ projPlacements T s := by
  classical
  choose bits hbits using fun k => projOther_complete (q.home k) (q.toB k) (q.toD k)
    (h.separate k).1 (h.separate k).2.1 (h.separate k).2.2
  let base := projAssign q.left q.right q.contact bits
  have hb : base.toB = q.toB := by
    funext k
    exact congrArg Prod.fst (hbits k)
  have hd : base.toD = q.toD := by
    funext k
    exact congrArg Prod.snd (hbits k)
  have haa : projAA T q.left q.right = true := by
    simp [projAA, h.aa]
  have hab (j : Fin 3) : projCount base.toB j = (T j).ab +
      if q.toB q.x = j then 1 else 0 := by
    rw [hb, projCount_erase _ _ q.x, h.ab]
    rfl
  have had (j : Fin 3) : projCount base.toD j = (T j).ad +
      if q.toD q.y = j then 1 else 0 := by
    rw [hd, projCount_erase _ _ q.y, h.ad]
    rfl
  have hc : projCross T base (q.toB q.x) (q.toD q.y) = true := by
    simp [projCross, hab, had]
  have result : {base with x := q.x, y := q.y} = q := by
    cases q
    simp_all [base, projAssign]
  unfold projPlacements
  simp only [List.bind_eq_flatMap, List.mem_flatMap]
  refine ⟨q.left, by simp, q.right, ?_, q.contact, ?_, q.toB q.x, ?_, q.toD q.y, ?_,
    bits, mem_projBits bits, ?_⟩
  · simp [haa]
  · simp [h.contactA]
  · simp [h.contactB]
  · simp [h.contactD]
  change q ∈ if projCross T base (q.toB q.x) (q.toD q.y) then _ else _
  rw [ite_eq_left hc]
  simp only [List.mem_flatMap]
  refine ⟨(), by simp, q.x, ?_, q.y, ?_, ?_⟩
  · simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using congrFun hb q.x
  · simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using congrFun hd q.y
  · simpa using result.symm

end ProjPlacement

end WildFour.Factorization
