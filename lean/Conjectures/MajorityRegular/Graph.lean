module

public import Conjectures.MajorityRegular.Induction
public import Conjectures.MajorityRegular.Marks
public import Conjectures.MajorityRegular.Advance
public import Conjectures.MajorityRegular.Factor
public import Conjectures.MajorityRegular.Incident
public import Conjectures.MajorityRegular.Marked

/-!
# Majority correspondence coloring

Each arc has its own permutation of three symbols. Choosing a symbol at
its tail forbids a prescribed symbol at its head. The bound here allows a
match on at most half of each vertex's outgoing arcs. Identity permutations
give the ordinary coloring question.

This proves a range of Question 4 in §5 of Kreutzer, Oum, Seymour,
van der Zypen and Wood, *Majority Colourings of Digraphs*. Digons
are allowed. No balance of the three color classes is required.
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

abbrev Scheme (V : Type*) := V → V → Equiv.Perm Label
abbrev Event (V : Type*) := V × Label

variable {V : Type*} [Fintype V] {G : V → V → Prop} {s k : ℕ}

def Corresponds (G : V → V → Prop) (p : Scheme V) (c : Draw V) : Prop :=
  ∀ x, 2 * ((row G x).filter fun y => c y = p x y (c x)).card ≤ (row G x).card

/-- The test at the center prescribes the center color itself. -/
def pin (p : Scheme V) (x y : V) : Equiv.Perm Label :=
  if x = y then Equiv.refl _ else p x y

def target (p : Scheme V) (e : Event V) : Draw V := fun y => pin p e.1 y e.2

def graphTests (p : Scheme V) (F : V → Finset V) : Tests V (Event V) where
  center := Prod.fst
  word := target p
  trials := fun e => F e.1

/-- At a shared position only two prescriptions per tail can disagree. -/
def opposing (p : Scheme V) (y : V) (a : Label) (x : V) : Finset (Event V) :=
  (univ.erase ((pin p x y).symm a)).image (fun j => (x,j))

lemma graph_limited (p : Scheme V) (F : V → Finset V)
    (hloop : ∀ x, ¬G x x) (hcol : ∀ y, (col G y).card ≤ 2*s+2)
    (hf : ∀ x, F x ⊆ row G x) (hn : ∀ x, (F x).card = 2*s+1) :
    Limited (graphTests p F) s (2*s+2) := by
  have bound (y a x) : (opposing p y a x).card ≤ 2 := by
    refine card_image_le.trans ?_
    rw [card_erase_of_mem (mem_univ _), card_univ]
    decide
  have opp (i : Event V) (y a) (h : target p i y ≠ a) : i ∈ opposing p y a i.1 := by
    refine mem_image.mpr ⟨i.2, mem_erase.mpr ⟨?_,mem_univ _⟩,rfl⟩
    intro he
    exact h ((pin p i.1 y).eq_symm_apply.mp he)
  refine ⟨?_,fun i => (hn i.1).le,?_,?_⟩
  · intro i hi
    exact hloop i.1 (mem_filter.mp (hf i.1 hi)).2
  · intro y a
    refine ⟨_,bound y a y,?_⟩
    intro i he hi
    change i.1 = y at he
    rw [← he] at hi ⊢
    exact opp _ _ _ hi
  · intro y a
    refine ⟨(col G y).biUnion (opposing p y a),?_,?_⟩
    · refine card_biUnion_le.trans ((sum_le_sum (fun x _ => bound y a x)).trans ?_)
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (hcol y)
    · intro i hi h
      have hi' : i.1 ∈ col G y := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hf i.1 hi)).2⟩
      exact mem_biUnion.mpr ⟨_,hi',opp _ _ _ h⟩

namespace Smooth

lemma graph_setup (p : Scheme V) (F : V → Finset V)
    (hloop : ∀ x, ¬G x x) (hcol : ∀ y, (col G y).card ≤ 84)
    (hf : ∀ x, F x ⊆ row G x) (hn : ∀ x, (F x).card = 83) :
    Setup (graphTests p F) := by
  have h := graph_limited (s := 41) p F hloop hcol hf hn
  let allAt := fun x : V => (univ : Finset Label).image fun a => (x,a)
  have small (x) : (allAt x).card ≤ 3 := by
    refine card_image_le.trans ?_
    simp [Label]
  have mem (i : Event V) : i ∈ allAt i.1 := mem_image.mpr ⟨i.2,mem_univ _,rfl⟩
  refine ⟨h,?_,?_⟩
  · intro x
    refine ⟨_,small x,?_⟩
    intro i hi
    change i.1 = x at hi
    rw [← hi]
    exact mem i
  · intro v
    refine ⟨(col G v).biUnion allAt,?_,?_⟩
    · refine card_biUnion_le.trans ((sum_le_sum (fun x _ => small x)).trans ?_)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right 3 (hcol v)
    · intro i hi
      have hi' : i.1 ∈ col G v := mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (hf i.1 hi)).2⟩
      exact mem_biUnion.mpr ⟨_,hi',mem i⟩

end Smooth

/-- No balance assumption is needed within these adjacent outdegrees. -/
theorem correspondence_window (hs : 41 ≤ s) (hloop : ∀ x, ¬G x x)
    (hrow : ∀ x, 2*s+1 ≤ (row G x).card ∧ (row G x).card ≤ 2*s+2)
    (hcol : ∀ y, (col G y).card ≤ 2*s+2) (p : Scheme V) :
    ∃ c, Corresponds G p c := by
  choose F hf hn using fun x => exists_subset_card_eq (hrow x).1
  have avoid : ∃ c, ∀ i, ¬violation (graphTests p F) s i (F i.1) c := by
    by_cases h : 42 ≤ s
    · obtain ⟨w,hw⟩ := all_budgets h
      exact feasible (graph_limited p F hloop hcol hf hn) hw
    have e : s = 41 := by omega
    subst s
    exact Smooth.feasible (Smooth.graph_setup p F hloop hcol hf hn)
  obtain ⟨c,hc⟩ := avoid
  refine ⟨c, fun x => ?_⟩
  let f := fun y => c y = p x y (c x)
  have good : ((F x).filter f).card ≤ s := by
    by_contra! h
    apply hc (x,c x)
    refine ⟨by simp [graphTests,target,pin],?_⟩
    refine le_trans h (card_le_card ?_)
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    have hne : x ≠ i := by
      rintro rfl
      exact hloop _ (mem_filter.mp (hf _ hi')).2
    exact mem_filter.mpr ⟨hi',by simpa only [graphTests,target,pin,ite_eq_right hne] using he⟩
  have sub : (row G x).filter f ⊆ (F x).filter f ∪ (row G x \ F x) := by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    by_cases hm : i ∈ F x
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi',hm⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (hf x),hn] at le
  have := hrow x
  change 2 * ((row G x).filter f).card ≤ _
  omega

theorem correspondence (hg : Regular G k) (hk : 83 ≤ k) (p : Scheme V) :
    ∃ c, Corresponds G p c := by
  let s := (k-1)/2
  apply correspondence_window (s := s) (by unfold s; omega) hg.loopless _ _ p
  · intro x; rw [hg.outdeg]; unfold s; omega
  · intro y; rw [hg.indeg]; unfold s; omega

end
end RegularMajority

/-!
# Arbitrary lists of three colors

A matching between two lists can be completed to a permutation of their
local labels. Any newly forbidden pairs only strengthen the requirement.
-/

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V α : Type*} [Fintype V] {G : V → V → Prop} {k : ℕ}

theorem complete_matching (f g : Label ↪ α) :
    ∃ p : Equiv.Perm Label, ∀ i j, f i = g j → j = p i := by
  let M := {i : Label // ∃ j : Label, f i = g j}
  let second : M → Label := fun i => i.2.choose
  have equal (i : M) : f i = g (second i) := i.2.choose_spec
  have hs : Function.Injective second := by
    intro i j he
    exact Subtype.ext (f.injective ((equal i).trans
      ((congrArg g he).trans (equal j).symm)))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (fun i : M => (i : Label)) second Subtype.val_injective hs
  refine ⟨p,?_⟩
  intro i j he
  let x : M := ⟨i,j,he⟩
  change j = p x
  rw [hp]
  exact g.injective (he.symm.trans (equal x))

end
end RegularMajority
