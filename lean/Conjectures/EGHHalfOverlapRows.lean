import Conjectures.SquareBracketStrong
import Mathlib.Data.Finset.Prod

/-! A single rectangle instruction per row pair, simultaneously for all widths. -/

namespace EGHHalfOverlap
noncomputable section
open Cardinal Set
open scoped Classical

variable {I K : Type} [LinearOrder I] [LinearOrder K]
variable (d : SquareBracket.Frame I K)
include d

theorem on_rows {X : Type} (hx : #X ≤ #I) {T : Set K} (ht : #T = #K) (f : K → X) :
    ∃ x, #({r ∈ T | f r = x} : Set K) = #K := by
  let e : K ≃ T := (Cardinal.eq.mp ht.symm).some
  obtain ⟨x,h⟩ := d.big_fiber hx (fun r => f (e r).val)
  refine ⟨x,le_antisymm (mk_set_le _) (h.ge.trans ?_)⟩
  refine mk_le_of_injective
    (f := fun i : {r | f (e r).val = x} => (⟨(e i.val).val,(e i.val).property,i.property⟩ :
      {r ∈ T | f r = x})) ?_
  exact fun _ _ he => Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : {r ∈ T | f r = x} => z.val) he)))

theorem after {T : Set K} (ht : #T = #K) (q : K) : #↥(T ∩ Ioi q) = #K := by
  by_contra h
  have hc := lt_of_le_of_ne (mk_set_le _) h
  rw [d.suc,Order.lt_succ_iff] at hc
  obtain ⟨z,hz⟩ := d.boundK _ hc
  obtain ⟨x,hx,hm⟩ := d.unbounded ht (max z q)
  exact (max_lt_iff.mp hm).1.not_ge (hz x ⟨hx,(max_lt_iff.mp hm).2⟩).le

def Covers (F : K → K → Finset I) : Prop :=
  ∀ T : Set K, #T = #K → ∀ cols : Finset I, ∃ x ∈ T, ∃ y ∈ T, x < y ∧ F x y = cols

theorem instructions (h : ∃ c : K → K → K, ∀ T : Set K, #T = #K → ∀ i,
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ c x y = i) : ∃ F : K → K → Finset I, Covers F := by
  obtain ⟨c,hc⟩ := h
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  have hl : #(Finset I) ≤ #K := by
    rw [mk_finset_of_infinite, d.suc]
    exact Order.le_succ _
  obtain ⟨e⟩ := (le_def _ _).mp hl
  refine ⟨fun x y => Function.invFun e (c x y),fun T ht S => ?_⟩
  obtain ⟨x,hx,y,hy,he,hs⟩ := hc T ht (e S)
  exact ⟨x,hx,y,hy,he,(congrArg (Function.invFun e) hs).trans (Function.leftInverse_invFun e.injective S)⟩

theorem common_color {C : Type} (hc : #C < #I) {F : K → K → Finset I}
    (hF : Covers F) (f : K × I → C) :
    ∃ c, ∀ n : ℕ, ∀ q : K, ∃ x y, q < x ∧ x < y ∧ (F x y).card = n ∧
      ∀ j ∈ F x y, f (x,j) = c ∧ f (y,j) = c := by
  have : Infinite I := aleph0_le_mk_iff.mp d.inf
  have h : ∀ x : K, ∃ c, {j : I | f (x,j) = c}.Infinite := by
    intro x
    obtain ⟨c,hc'⟩ := Cardinal.exists_infinite_fiber (fun j => f (x,j)) hc
    exact ⟨c,Set.infinite_coe_iff.mp hc'⟩
  choose g hg using h
  obtain ⟨c,he⟩ := d.big_fiber hc.le g
  refine ⟨c,fun n q => ?_⟩
  choose S hS hcard using fun x => (hg x).exists_subset_card_eq n
  obtain ⟨s,hs⟩ := on_rows d (mk_finset_of_infinite I).le he S
  obtain ⟨x,⟨⟨hx,hx'⟩,hq⟩,y,⟨⟨hy,hy'⟩,_⟩,hxy,hs'⟩ := hF _ (after d hs q) s
  refine ⟨x,y,hq,hxy,by rw [hs',← hx',hcard],?_⟩
  intro j hj
  rw [hs'] at hj
  exact ⟨(show f (x,j) = g x from hS x (hx'.symm ▸ hj)).trans hx,
    (show f (y,j) = g y from hS y (hy'.symm ▸ hj)).trans hy⟩

end
end EGHHalfOverlap
