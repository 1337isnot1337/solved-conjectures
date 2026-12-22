import Conjectures.SquareBracketOrders

/-! Closure points of cofinality the smaller cardinal, with explicit bounds. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

def Tall (I : Type) (δ : K) : Prop :=
  ∀ s : Set K, #s < #I → (∀ x ∈ s, x < δ) → ∃ g < δ, ∀ x ∈ s, x < g

def ClosedAt (f : K → K) (δ : K) : Prop := ∀ x < δ, f x < δ

variable (d : Frame I K)

lemma Tall.start {δ : K} (hδ : Tall I δ) (d : Frame I K) : ∃ x, x < δ := by
  obtain ⟨x,hx,_⟩ := hδ ∅ (by simpa using aleph0_pos.trans_le d.inf) (by simp)
  exact ⟨x,hx⟩

lemma Tall.raise {δ : K} (hδ : Tall I δ) (d : Frame I K) {x : K} (hx : x < δ) :
    ∃ y < δ, x < y := by
  obtain ⟨y,hy,hh⟩ := hδ {x} (by simpa using one_lt_aleph0.trans_le d.inf) (by simpa using hx)
  exact ⟨y,hy,hh x rfl⟩

namespace Frame

def cap {X : Type} (h : #X ≤ #I) (f : X → K) : K := (d.dominate h f).choose

theorem lt_cap {X : Type} (h : #X ≤ #I) (f : X → K) (i : X) : f i < d.cap h f :=
  (d.dominate h f).choose_spec i

def jumpBound (f : K → K) (z : K) :=
  max z (d.cap (d.right z) fun x => f x.val)

include d in
theorem lower (i : I) : #(Iio i) ≤ #I :=
  (mk_le_mk_of_subset Iio_subset_Iic_self).trans (d.left i).le

variable [WellFoundedLT I]
def tower (f : K → K) : I → K :=
  wellFounded_lt.fix fun i w =>
    d.cap (d.lower i) (fun x : Iio i => d.jumpBound f (w x.val x.property))

theorem below_tower (f : K → K) {i j : I} (h : i < j) :
    d.jumpBound f (d.tower f i) < d.tower f j := by
  conv_rhs => unfold tower;rw [WellFounded.fix_eq]
  exact d.lt_cap (d.lower j) (fun x : Iio j => d.jumpBound f (d.tower f x.val)) ⟨i,h⟩

variable [WellFoundedLT K]
include d

theorem exists_closed (f : K → K) : ∃ δ, Tall I δ ∧ ClosedAt f δ := by
  let w := d.tower f
  obtain ⟨δ,hδ,hmin⟩ := wellFounded_lt.has_min {y | ∀ i, w i < y}
    ⟨d.cap le_rfl w,d.lt_cap le_rfl w⟩
  change ∀ i, w i < δ at hδ
  have hi : ∀ x < δ, ∃ i, x ≤ w i := by
    intro x hx
    by_contra! he
    exact hmin x he hx
  refine ⟨δ,?_,?_⟩
  · intro s hs h
    choose g hg using fun x : s => hi x.val (h _ x.property)
    obtain ⟨j,hj⟩ := d.boundI (range g) (mk_range_le.trans_lt hs)
    refine ⟨w j,hδ j,fun x hx => ?_⟩
    let y : s := ⟨x,hx⟩
    exact (hg y).trans_lt ((le_max_left _ _).trans_lt
      (d.below_tower f (hj _ (mem_range_self y))))
  · intro x hx
    obtain ⟨i,hx'⟩ := hi x hx
    obtain ⟨j,hj⟩ := d.moreI i
    have hu : f x < d.jumpBound f (w i) := (d.lt_cap (d.right (w i))
      (fun z => f z.val) ⟨x,hx'⟩).trans_le (le_max_right _ _)
    exact hu.trans ((d.below_tower f hj).trans (hδ j))

end Frame

end
end SquareBracket
