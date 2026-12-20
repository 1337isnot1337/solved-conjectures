import Conjectures.KitaevTwoTrees

/-!
# Restoring two trees attached to an odd tour

Fix one attachment in each tree and two cheap crossing steps. Use a path
from each tree, in either order, between the two fixed letters. If every
insertion fails, summing both inequalities over the tour contradicts its
odd length. This also handles tours below their cost allowance.
-/

namespace KitaevTours.Surplus.TwoTrees
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V} {F : Costs V} {D : SemiTransitive G}
    {P Q A B C E : Finset V} {a b x y r s w z : V} {d e : ℤ} {t : ℕ}

private theorem append_cost (F : Costs V) (u z v : V) (xs ys : List V) :
    F.cost u z (xs ++ v :: ys) = F.cost u v xs + F.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- A list of 2k+2 vertices formed by joining two routes. -/
private def Joint (G : SimpleGraph V) (F : Costs V) (P : Finset V) (a b : V) (d : ℤ) :=
  ∃ (xs : List V) (k : ℕ), (a :: xs).Nodup ∧ (a :: xs).toFinset ⊆ P ∧
    xs.length = 2*k+1 ∧ (∀ z, (F.cost a z xs : ℤ) = k + d + F.c z b) ∧
      ∃ f, MatchingOn G (P \ (a :: xs).toFinset) f

private theorem join (sep : Disjoint P Q)
    (left : CrossRoute G F P a x d) (right : CrossRoute G F Q y b e) :
    Joint G F (P ∪ Q) a b (d + F.c y x + e) := by
  obtain ⟨xs,k,hn,hp,_,_,lx,cx,mp⟩ := left
  obtain ⟨ys,l,hm,hq,_,_,ly,cy,mq⟩ := right
  have eq : (a :: (xs ++ y :: ys)).toFinset =
      (a :: xs).toFinset ∪ (y :: ys).toFinset := by
    change ((a :: xs) ++ y :: ys).toFinset = _
    rw [List.toFinset_append]
  refine ⟨xs ++ y :: ys,k+l,?_,by rw [eq]; exact union_subset_union hp hq,?_,?_,?_⟩
  · change ((a :: xs) ++ y :: ys).Nodup
    apply List.nodup_append'.mpr
    refine ⟨hn,hm,?_⟩
    intro v hv hw
    exact disjoint_left.mp sep (hp (List.mem_toFinset.mpr hv)) (hq (List.mem_toFinset.mpr hw))
  · rw [List.length_append,List.length_cons]
    omega
  · intro v
    rw [append_cost]
    have := cx y
    have := cy v
    omega
  rw [eq]
  exact glue sep hp hq mp mq

private def Splice (G : SimpleGraph V) (F : Costs V) (P : Finset V)
    (t : ℕ) (u z : V) (vs : List V) :=
  ∃ (ys xs : List V) (k : ℕ), ys.Perm (vs ++ xs) ∧ xs.Nodup ∧ xs.toFinset ⊆ P ∧
    xs.length = 2*k+2 ∧ F.cost u z ys ≤ F.cost u z vs + k + 1 + t ∧
      ∃ f, MatchingOn G (P \ xs.toFinset) f

private theorem first_step {u v : V} {vs : List V}
    (pair : Joint G F P a b d)
    (low : (F.c a u : ℤ) + d + F.c v b ≤ (F.c v u : ℤ) + 1 + t) :
    Splice G F P t u v [] ∧ Splice G F P t u z (v :: vs) := by
  obtain ⟨xs,k,hn,hp,len,cost,rest⟩ := pair
  have size : (a :: xs).length = 2*k+2 := by rw [List.length_cons]; omega
  have := cost v
  constructor
  · refine ⟨a :: xs,a :: xs,k,List.Perm.refl _,hn,hp,size,?_,rest⟩
    simp only [Costs.cost]
    omega
  refine ⟨(a :: xs) ++ v :: vs,a :: xs,k,List.perm_append_comm,hn,hp,size,?_,rest⟩
  simp only [List.cons_append,Costs.cost,append_cost]
  omega

private theorem count_pair (D : SemiTransitive G) (hit : G.Adj w a) (v : V) :
    D.costs.c a v + D.costs.c v a + [v].count w ≤ 2 := by
  by_cases h : v = w
  · subst v
    rw [add_comm (D.costs.c a w), (D.pair_iff w a hit.ne).mpr hit]
    simp
  rw [List.count_cons_of_ne h]
  by_cases e : a = v
  · subst a
    simp [D.costs.diag]
  have := D.costs.pair a v e
  simp only [List.count_nil]
  omega

private theorem failed_step {u v i j : V}
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1)
    (left : (D.costs.c v u : ℤ) + 1 + t < (D.costs.c a u : ℤ) + d + D.costs.c v b)
    (right : (D.costs.c v u : ℤ) + 1 + t < (D.costs.c b u : ℤ) + e + D.costs.c v a) :
    2*D.costs.c v u + 2*t + [v].count i + [v].count j + D.costs.c a v + D.costs.c b v ≤
      1 + D.costs.c a u + D.costs.c b u := by
  have := count_pair D hit v
  have := count_pair D hit' v
  omega

private theorem failed {i j : V} (u z : V) (vs : List V)
    (left : Joint H D.costs P a b d) (right : Joint H D.costs P b a e)
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1)
    (bad : ¬Splice H D.costs P t u z vs) :
    2*D.costs.cost u z vs + 2*t + (vs ++ [z]).count i + (vs ++ [z]).count j +
      D.costs.c a z + D.costs.c b z ≤ vs.length + 1 + D.costs.c a u + D.costs.c b u := by
  induction vs generalizing u with
  | nil =>
    exact failed_step hit hit' cheap
      (lt_of_not_ge fun h => bad (first_step (z := z) (vs := []) left h).1)
      (lt_of_not_ge fun h => bad (first_step (z := z) (vs := []) right h).1)
  | cons v vs ih =>
    have step := failed_step (D := D) (u := u) (v := v) (t := t) hit hit' cheap
      (lt_of_not_ge fun h => bad (first_step left h).2)
      (lt_of_not_ge fun h => bad (first_step right h).2)
    have tail := ih v (by
      rintro ⟨ys,xs,k,perm,hn,hp,len,cost,rest⟩
      exact bad ⟨v :: ys,xs,k,perm.cons _,hn,hp,len,by simp only [Costs.cost]; omega,rest⟩)
    rw [Costs.cost,List.length_cons,List.cons_append,
      show v :: (vs ++ [z]) = [v] ++ (vs ++ [z]) from rfl]
    simp only [List.count_append] at tail ⊢
    omega

variable {T : Tour V} {p : ℕ}

/-- Telescoping leaves two units from the attachments, whereas an odd
tour has just one extra vertex beyond twice its allowance. -/
private theorem restore {i j : V} (good : Tour.Good D.costs T p)
    (sep : Disjoint T.nodes.toFinset P) (hi : i ∈ T.nodes) (hj : j ∈ T.nodes)
    (left : Joint H D.costs P a b d) (right : Joint H D.costs P b a e)
    (hit : G.Adj i a) (hit' : G.Adj j b) (cheap : d + e ≤ 1) :
    Covered H D.costs (T.nodes.toFinset ∪ P) := by
  let t := p - T.price D.costs
  have size := good.size
  have cost := good.cheap
  have can : Splice H D.costs P t T.root T.root T.tail := by
    by_contra bad
    have le := failed T.root T.root T.tail left right hit hit' cheap bad
    have rotate (v) (hv : v ∈ T.nodes) : 0 < (T.tail ++ [T.root]).count v :=
      List.count_pos_iff.mpr (List.perm_append_comm.mem_iff.mpr hv)
    have := rotate i hi
    have := rotate j hj
    unfold t Tour.price at le
    unfold Tour.price at cost
    rw [Tour.nodes,List.length_cons] at size
    omega
  obtain ⟨ys,xs,k,perm,hn,hp,len,price,rest⟩ := can
  let W : Tour V := ⟨T.root,ys⟩
  have hw : W.nodes.Perm (T.nodes ++ xs) := perm.cons _
  have unique : W.nodes.Nodup := by
    apply hw.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨good.unique,hn,?_⟩
    intro v hv hx
    exact disjoint_left.mp sep (List.mem_toFinset.mpr hv) (hp (List.mem_toFinset.mpr hx))
  have count : W.nodes.length = 2*(p+k+1)+1 := by
    rw [hw.length_eq,List.length_append,size,len]
    omega
  have bound : W.price D.costs ≤ p+k+1 := by
    change W.price D.costs ≤ T.price D.costs + k + 1 + t at price
    unfold t at price
    omega
  have union : W.nodes.toFinset = T.nodes.toFinset ∪ xs.toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hw,List.toFinset_append]
  refine ⟨W,p+k+1,⟨unique,count,by omega,bound⟩,?_,?_⟩
  · rw [union]
    exact union_subset_union Subset.rfl hp
  rw [union]
  exact glue sep Subset.rfl hp (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) rest

/-- Two disjoint trees of independent letters with incompatible source
potentials can be restored on one good tour when both have attachments
and neither tree already supplies a good tour and matching. -/
theorem attached (D : SemiTransitive G)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ab : Disjoint A B) (ce : Disjoint C E) (sep : Disjoint (A ∪ B) (C ∪ E))
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C))
    (bad : ¬Covered (crossing G (A ∪ C)) D.costs (A ∪ B)) (bad' : ¬Covered (crossing G (A ∪ C)) D.costs (C ∪ E))
    (good : Tour.Good D.costs T p)
    (outside : Disjoint T.nodes.toFinset ((A ∪ B) ∪ (C ∪ E)))
    (hit : ∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a)
    (hit' : ∃ j ∈ T.nodes, ∃ b ∈ C, G.Adj j b) :
    Covered (crossing G (A ∪ C)) D.costs (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E))) := by
  obtain ⟨i,hi,a,ha,edge⟩ := hit
  obtain ⟨j,hj,b,hb,edge'⟩ := hit'
  obtain ⟨g,one⟩ := first.cross_routes D ab ind (.inl subset_union_left)
  obtain ⟨h,two⟩ := last.cross_routes D ce ind (.inl subset_union_right)
  obtain ⟨x,hx,y,hy,u,hu,v,hv,cheap⟩ :=
    cross_pair (g := g) (h := h) D one two subset_union_left subset_union_left sep ha hb
      ind fail bad bad'
  have left := join sep (one a ha u hu) (two v hv b hb)
  have right := join sep.symm (two b hb y hy) (one x hx a ha)
  rw [union_comm (C ∪ E)] at right
  exact restore good outside hi hj left right edge edge' (by omega)

end
end KitaevTours.Surplus.TwoTrees
