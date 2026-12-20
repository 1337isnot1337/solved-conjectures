import Conjectures.KitaevTwoTrees

/-!
# Four letters in the surplus reduction

Two disjoint strict comparisons with no cross comparisons determine a
cost-two tour. Each of their four triples forbids simultaneous source
potentials. Hall's alternatives therefore give a drop of two, three or
four. Each conclusion records what is needed for restoration.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {a b c d : V}

/-- An induced two-plus-two in the strict reachability order. -/
structure TwoTwo (D : SemiTransitive G) (a b c d : V) : Prop where
  unique : [a,b,c,d].Nodup
  first : D.Reach a b
  second : D.Reach c d
  cross : ∀ x ∈ [a,b], ∀ y ∈ [c,d], ¬D.Reach x y ∧ ¬D.Reach y x

namespace TwoTwo

private theorem sides (h : TwoTwo D a b c d) :
    D.costs.c b a = 0 ∧ D.costs.c d c = 0 ∧
    ∀ x ∈ [a,b], ∀ y ∈ [c,d], D.costs.c x y = 1 ∧ D.costs.c y x = 1 := by
  refine ⟨ite_eq_left h.first,ite_eq_left h.second,?_⟩
  intro x hx y hy
  obtain ⟨xy,yx⟩ := h.cross x hx y hy
  simp [SemiTransitive.costs,SemiTransitive.entry,xy,yx]

theorem cost (h : TwoTwo D a b c d) :
    D.costs.c b a + D.costs.c c b + D.costs.c d c + D.costs.c a d = 2 := by
  obtain ⟨ab,cd,side⟩ := h.sides
  rw [ab,cd,(side b (by simp) c (by simp)).2,(side a (by simp) d (by simp)).1]

variable [DecidableEq V] {J : Finset V}

theorem balanced (h : TwoTwo D a b c d) : D.Balanced [a,b,c,d].toFinset := by
  refine ⟨a,[b,c,d],2,fun _ => List.mem_toFinset,?_,rfl,?_⟩
  · rw [List.toFinset_card_of_nodup h.unique]
    rfl
  change D.costs.c b a + (D.costs.c c b + (D.costs.c d c + D.costs.c a d)) ≤ 2
  have := h.cost
  omega

/-- Exactly one of the two strict comparisons remains in each triple. -/
theorem triple (h : TwoTwo D a b c d) (sub : J ⊆ [a,b,c,d].toFinset)
    (three : J.card = 3) : ¬Admissible D.costs J := by
  rintro ⟨g,pot⟩
  obtain ⟨ab,cd,side⟩ := h.sides
  have unique := h.unique
  simp at unique
  have in4 (v) (hv : v ∈ J) : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa using sub hv
  have fill (x y z : V) (cover : ∀ v ∈ J, v = x ∨ v = y ∨ v = z) :
      x ∈ J ∧ y ∈ J ∧ z ∈ J := by
    have le : J ⊆ {x,y,z} := fun v hv => by simpa using cover v hv
    have eq := eq_of_subset_of_card_le le (by rw [three]; exact card_le_three)
    rw [eq]
    simp
  have ac := side a (by simp) c (by simp)
  have ad := side a (by simp) d (by simp)
  have bc := side b (by simp) c (by simp)
  have bd := side b (by simp) d (by simp)
  have impossible (x y z : V) (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
      (ne : x ≠ y) (xy : D.costs.c y x = 0) (xz : D.costs.c z x = 1)
      (yz : D.costs.c z y = 1) : False := by
    have nx : x ≠ z := by rintro rfl; rw [D.costs.diag] at xz; omega
    have ny : y ≠ z := by rintro rfl; rw [D.costs.diag] at yz; omega
    have := pot _ hx _ hy ne
    have := pot _ hx _ hz nx
    have := pot _ hy _ hz ny
    omega
  by_cases ha : a ∈ J
  · by_cases hb : b ∈ J
    · by_cases hc : c ∈ J
      · exact impossible a b c ha hb hc (by tauto) ab ac.2 bc.2
      obtain ⟨_,_,hd⟩ := fill a b d (by intro v hv; have := in4 v hv; grind)
      exact impossible a b d ha hb hd (by tauto) ab ad.2 bd.2
    obtain ⟨_,hc,hd⟩ := fill a c d (by intro v hv; have := in4 v hv; grind)
    exact impossible c d a hc hd ha (by tauto) cd ac.1 ad.1
  obtain ⟨hb,hc,hd⟩ := fill b c d (by intro v hv; have := in4 v hv; grind)
  exact impossible c d b hc hd hb (by tauto) cd bc.1 bd.1

end TwoTwo

variable [DecidableEq V] {X S Y U : Finset V}

/-- In addition to the partition into affordable tours, the two even
cases keep the original data for restoration in reverse order. -/
inductive Drop (D : SemiTransitive G) (Y U : Finset V) : Prop
  | two (size : Y.card = U.card + 2) (bad : ¬Admissible D.costs Y)
      (trees : ∃ R, R.card = 2 ∧ Grown G R Y U) (cover : EvenCovered D (Y ∪ U))
  | three (size : Y.card = U.card + 3) (cover : Covered (crossing G Y) D.costs (Y ∪ U))
  | four (empty : U = ∅) (letters : ∃ a b c d, TwoTwo D a b c d ∧ Y = [a,b,c,d].toFinset)
      (balanced : D.Balanced Y)

theorem Drop.bounds (h : Drop D Y U) :
    U.card + 2 ≤ Y.card ∧ Y.card ≤ U.card + 4 := by
  cases h with
  | two => omega
  | three => omega
  | four empty letters _ =>
    obtain ⟨a,b,c,d,order,eq⟩ := letters
    rw [eq,empty,List.toFinset_card_of_nodup order.unique]
    simp

theorem Drop.cover (h : Drop D Y U) :
    EvenCovered D (Y ∪ U) ∨ Covered G D.costs (Y ∪ U) := by
  cases h with
  | two _ _ _ even => exact .inl even
  | three _ odd => exact .inr (odd.mono crossing_le)
  | four empty _ balanced =>
    rw [empty,union_empty]
    exact .inl ⟨Y,Subset.rfl,balanced,id,by simp [MatchingOn]⟩

theorem Removal.remaining_size (h : Removal G X S Y U) :
    (S \ U).card ≤ (X \ Y).card := by
  obtain ⟨f,inj,edges⟩ := h.residual
  have sub : univ.image f ⊆ X \ Y := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    exact (edges s).1
  have := card_le_card sub
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at this

theorem Removal.decrease (h : Removal G X S Y U) (step : Drop D Y U) :
    (X \ Y).card - (S \ U).card + 2 ≤ X.card - S.card ∧
    X.card - S.card ≤ (X \ Y).card - (S \ U).card + 4 := by
  have := card_le_card h.labels
  have := card_le_card h.letters
  have := h.remaining_size
  have := step.bounds
  rw [card_sdiff_of_subset h.labels,card_sdiff_of_subset h.letters] at *
  omega

/-- The four-letter reduction. The new label set is S minus U, by
Removal.neighborhood when S is the neighborhood of X. -/
theorem TwoTwo.reduce (h : TwoTwo D a b c d) (sub : [a,b,c,d].toFinset ⊆ X)
    (apart : Disjoint X S) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (surplus : S.card + 2 ≤ X.card) :
    ∃ Y U, Removal G X S Y U ∧ Drop D Y U := by
  let K := [a,b,c,d].toFinset
  by_cases all : Exposes G X S K
  · refine ⟨K,∅,⟨sub,empty_subset _,?_,by simpa using all⟩,.four rfl ⟨a,b,c,d,h,rfl⟩ h.balanced⟩
    intro z hz
    obtain ⟨_,v,hv,_⟩ := mem_within.mp hz
    exact (notMem_empty v hv).elim
  by_cases every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J
  · obtain ⟨Y,U,_,rem,size,cover⟩ := three_drop D apart ind sub h.unique rfl h.cost every all
    exact ⟨Y,U,rem,.three size cover⟩
  push Not at every
  obtain ⟨J,hj,size,no⟩ := every
  obtain ⟨Y,U,R,jy,rem,n,roots,tree⟩ := Exposure.two hall surplus (hj.trans sub) size no
  have bad : ¬Admissible D.costs Y := by
    rintro ⟨g,eq⟩
    exact h.triple hj size ⟨g,fun x hx y hy => eq x (jy hx) y (jy hy)⟩
  have cover := tree.two_trees D roots (apart.mono rem.letters rem.labels)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) bad
  exact ⟨Y,U,rem,.two n bad ⟨R,roots,tree⟩ cover⟩

end
end KitaevTours.Surplus
