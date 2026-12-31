import WildSwitchWalks
import WildExchangeTickets
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge prices for a family of two exchanges

Give a nonnegative integer price to each ordered pair. Suppose that
for each possible matching the weight of the layouts it spoils is at
most the price of its directed edges after a fixed rebate. A one-factorization uses
each ordered pair at most once, so we can pay for all the spoiled
layouts from a single budget.
-/

namespace WildExchange.Bundle
open Finset WildFour

abbrev Price := Vertex × Vertex → ℕ

def charge (p : Price) (m : Partner) :=
  ((List.finRange 34).map fun x => p (x,m x)).sum

def total (p : Price) :=
  ((List.finRange 34).map fun x => ((List.finRange 34).map fun y => p (x,y)).sum).sum

variable {n : ℕ} (board : Vertex → ℕ) (wt : Fin n → ℕ) (p : Price) (rebate : ℕ)

/-- A finite test for the pair of old matchings f and g. -/
def checkPair (f g : Partner) : Bool :=
  let ss := pieces f g
  if ∀ x, f x = g x then decide (damage board wt f + rebate ≤ charge p f)
  else covers ss && (unions ss).all fun t =>
    let m := splice f g t
    decide (damage board wt m + rebate ≤ charge p m)

theorem pay {m f g : Partner} (inv : Function.Involutive m)
    (fi : Function.Involutive f) (gi : Function.Involutive g)
    (uses : within m f g) (test : checkPair board wt p rebate f g = true) :
    damage board wt m + rebate ≤ charge p m := by
  unfold checkPair at test
  by_cases eq : ∀ x, f x = g x
  · rw [ite_eq_left eq,decide_eq_true_eq] at test
    have same : m = f := funext fun x => (uses x).elim id (fun h => h.trans (eq x).symm)
    rwa [same]
  simp only [ite_eq_right eq,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  obtain ⟨t,ht,rfl⟩ := represented inv fi gi uses test.1
  exact test.2 t ht

def twoFrom {C D : Type*} (old : Factorization Vertex C)
    (B : Factorization Vertex D) :=
  ∀ d : D, ∃ a b : C, within (B.mate d) (old.mate a) (old.mate b)

variable {D : Type*} (B : Factorization Vertex D)

private def bill (d : D) := univ.image fun x => (x,B.mate d x)

private theorem bill_sum (d : D) :
    ∑ e ∈ bill B d, p e = charge p (B.mate d) := by
  unfold bill
  rw [sum_image,Fin.sum_univ_def]
  · rfl
  intro x _ y _ eq
  exact congrArg Prod.fst eq

private theorem distinct_bills [Fintype D] :
    ((univ : Finset D) : Set D).PairwiseDisjoint (bill B) := by
  intro c _ d _ ne
  apply disjoint_left.mpr
  intro z hc hd
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  obtain ⟨y,_,eq⟩ := mem_image.mp hd
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  apply ne
  rw [← B.mate_colour c y,← B.mate_colour d y,h]

variable [Fintype D] (A : Fin n → Layout Vertex)

/-- Every recolouring covered by the test has many winning indices.
The prices can be supported on just one orientation of each edge. -/
theorem enough {C : Type*} [LinearOrder C] (old : Factorization Vertex C)
    (uses : twoFrom old B)
    (tests : ∀ a b, a ≤ b → checkPair (panels (labels A)) wt p rebate (old.mate a) (old.mate b) = true)
    (cap k : ℕ) (top : ∀ i, wt i ≤ cap)
    (margin : total p + k*cap < ((List.finRange n).map wt).sum + Fintype.card D * rebate) :
    ∃ U : Finset (Fin n), k < U.card ∧ ∀ i ∈ U, bad B (A i) = ∅ := by
  classical
  let miss := fun d i => safe A (B.mate d) i = false
  let win := fun i => bad B (A i) = ∅
  have price (d : D) (_ : d ∈ univ) :
      (∑ i ∈ univ.filter (miss d),wt i) + rebate ≤ ∑ e ∈ bill B d,p e := by
    unfold miss
    rw [damage_bound,bill_sum]
    obtain ⟨a,b,h⟩ := uses d
    rcases le_total a b with le|le
    · exact pay (panels (labels A)) wt p rebate (B.invol d) (old.invol a) (old.invol b) h (tests a b le)
    exact pay (panels (labels A)) wt p rebate (B.invol d) (old.invol b) (old.invol a)
      (fun x => (h x).symm) (tests b a le)
  have cover (i : Fin n) (_ : i ∈ univ) (loss : ¬win i) :
      ∃ d ∈ univ, miss d i := by
    obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr loss
    exact ⟨d,mem_univ _,Bool.eq_false_iff.mpr fun h =>
      safe_ok A B d i h ((mem_bad _ _ _).mp hd)⟩
  refine ⟨univ.filter win,?_,fun i hi => (mem_filter.mp hi).2⟩
  refine winning_count univ univ p rebate wt (bill B) miss win cap k (distinct_bills B)
    price cover (fun i _ => top i) ?_
  rw [card_univ,Fintype.sum_prod_type,Fin.sum_univ_def,Fin.sum_univ_def wt]
  simp_rw [Fin.sum_univ_def]
  exact margin

end WildExchange.Bundle
