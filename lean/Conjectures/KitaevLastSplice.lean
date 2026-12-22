import Conjectures.KitaevTourAverage

/-!
# Exchange between two tours

A tour of odd order within its ceiling budget can absorb any balanced
even tour. Two even tours can either merge within their budget or
every pair of unit cuts fits in at least one direction.
-/

namespace KitaevTours.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {F : Costs V} {T U : Tour V} {a b c d : V}

private theorem split_cost (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

theorem Cut.join (ab : Cut F T a b) (cd : Cut F U c d) :
    ∃ W : Tour V, W.nodes.Perm (T.nodes ++ U.nodes) ∧
      W.price F + F.c a b + F.c c d = T.price F + U.price F + F.c c b + F.c a d := by
  obtain ⟨xs,p,e⟩ := ab
  obtain ⟨ys,q,f⟩ := cd
  refine ⟨⟨a,xs ++ b :: c :: (ys ++ [d])⟩,?_,?_⟩
  · simpa only [Tour.nodes,List.cons_append,List.append_assoc,List.nil_append] using p.append q
  change F.cost a a (xs ++ b :: c :: (ys ++ [d])) + _ + _ = _
  rw [split_cost,Costs.cost,split_cost F c d a ys [],Costs.cost]
  omega

def Merge (F : Costs V) (T U : Tour V) (r : ℕ) : Prop :=
  ∃ W : Tour V, W.nodes.Perm (T.nodes ++ U.nodes) ∧ W.price F ≤ r

theorem Merge.symm {r : ℕ} (h : Merge F T U r) : Merge F U T r := by
  obtain ⟨W,p,bd⟩ := h
  exact ⟨W,p.trans List.perm_append_comm,bd⟩

private theorem rule (h : ¬Merge F T U (T.price F + U.price F)) (a b : V) (ab : Cut F T a b)
    (c d : V) (cd : Cut F U c d) :
    F.c a b + F.c c d + 1 ≤ F.c c b + F.c a d := by
  obtain ⟨W,p,eq⟩ := ab.join cd
  by_contra! bad
  exact h ⟨W,p,by omega⟩

theorem merge_odd (hs : 2 ≤ T.nodes.length) (ht : 2 ≤ U.nodes.length)
    (un : U.nodes.Nodup) {m n : ℕ} (ls : T.nodes.length = 2*m+1) (lt : U.nodes.length = 2*n)
    (ps : T.price F ≤ m+1) (pt : U.price F ≤ n) : Merge F T U (m+1+n) := by
  by_cases slack : T.price F + U.price F < m+1+n
  · obtain ⟨W,p,cost⟩ := Tour.pair_rule F T U hs ht un
    exact ⟨W,p,by omega⟩
  have s : T.price F = m+1 := by omega
  have t : U.price F = n := by omega
  rw [← s,← t]
  by_contra no
  let f (x : V) := total U.nodes (F.c x)
  let g (x : V) := total U.nodes (fun y => F.c y x)
  have step (a b : V) (p : Cut F T a b) :
      U.nodes.length + U.price F + U.nodes.length * F.c a b ≤ f a + g b := by
    have h := average (F:=F) (T:=U) (fun u => F.c u b) (F.c a) (F.c a b + 1) 1
      (fun c d q => by have := rule no a b p c d q; omega) ht
    rw [Nat.mul_add,mul_one,one_mul] at h
    unfold f g
    omega
  have ub : total T.nodes f + total T.nodes g ≤ 2*T.nodes.length*U.nodes.length :=
    cross_bound F _ _
  have lower := (average f g _ _ step hs).trans ub
  rw [ls,lt,s,t] at lower
  have pos : 0 < n := by omega
  nlinarith only [lower,pos]

theorem unit_cross (hs : 2 ≤ T.nodes.length) (ht : 2 ≤ U.nodes.length)
    (un : U.nodes.Nodup) {m n : ℕ} (ls : T.nodes.length = 2*m) (lt : U.nodes.length = 2*n)
    (ps : T.price F ≤ m) (pt : U.price F ≤ n) (fail : ¬Merge F T U (m+n))
    (ab : Cut F T a b) (cd : Cut F U c d) (one : F.c a b = 1) (one' : F.c c d = 1) :
    F.c c b ≤ 1 ∨ F.c a d ≤ 1 := by
  have tight : m+n ≤ T.price F + U.price F := by
    obtain ⟨W,p,cost⟩ := Tour.pair_rule F T U hs ht un
    by_contra! bad
    exact fail ⟨W,p,by omega⟩
  have s : T.price F = m := by omega
  have t : U.price F = n := by omega
  rw [← s,← t] at fail
  have e := exact_cross (by omega) (by omega) (rule fail) ab cd
  omega

end
end KitaevTours.Last
