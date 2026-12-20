import Conjectures.KitaevEvenPartition
import Conjectures.KitaevLastSplice

/-! Choose an even tour decomposition with the fewest pieces. -/

namespace KitaevTours.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {R : Finset V} {T U : Tour V} {ts us : List (Tour V)}

structure Half (F : Costs V) (T : Tour V) : Prop where
  large : 2 ≤ T.nodes.length
  even : T.nodes.length = 2 * (T.nodes.length / 2)
  cheap : T.price F ≤ T.nodes.length / 2

def Separate (F : Costs V) (T U : Tour V) :=
  ¬Merge F T U (T.nodes.length / 2 + U.nodes.length / 2)

structure Family (F : Costs V) (R : Finset V) (ts : List (Tour V)) : Prop where
  tours : ∀ T ∈ ts, Half F T
  unique : (ts.flatMap Tour.nodes).Nodup
  cover : ∀ x, x ∈ ts.flatMap Tour.nodes ↔ x ∈ R

theorem Family.perm (h : Family F R ts) (p : us.Perm ts) : Family F R us := by
  have q := p.flatMap_right Tour.nodes
  exact ⟨fun t ht => h.tours t (p.mem_iff.mp ht),q.nodup_iff.mpr h.unique,
    fun x => q.mem_iff.trans (h.cover x)⟩

theorem Family.nodup (h : Family F R ts) (ht : T ∈ ts) : T.nodes.Nodup := by
  have h' := h.perm (List.perm_cons_erase ht).symm
  have u := h'.unique
  rw [List.flatMap_cons] at u
  exact (List.nodup_append'.mp u).1

theorem Family.card [DecidableEq V] (h : Family F R ts) :
    (ts.flatMap Tour.nodes).length = R.card := by
  have eq : (ts.flatMap Tour.nodes).toFinset = R := by ext x; rw [List.mem_toFinset,h.cover]
  rw [← eq,List.toFinset_card_of_nodup h.unique]

theorem family_of_even [DecidableEq V] (even : D.EvenCover R) :
    ∃ ts, Family D.costs R ts := by
  induction even with
  | empty => exact ⟨[],by constructor <;> simp⟩
  | @balanced R h =>
    obtain ⟨T,m,un,mem,len,_,cheap⟩ := h.tour
    have pos : 0 < T.nodes.length := by simp [Tour.nodes]
    refine ⟨[T],?_,by simpa using un,fun x => by simpa using mem x⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    constructor <;> omega
  | @join P Q dj _ _ ih jh =>
    obtain ⟨ts,t⟩ := ih
    obtain ⟨us,u⟩ := jh
    refine ⟨ts ++ us,?_,?_,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (t.tours a) (u.tours a)
    · rw [List.flatMap_append]
      exact List.nodup_append'.mpr ⟨t.unique,u.unique,
        fun x hx hy => disjoint_left.mp dj ((t.cover x).mp hx) ((u.cover x).mp hy)⟩
    intro x
    rw [List.flatMap_append,List.mem_append,t.cover,u.cover,mem_union]

theorem Family.combine (h : Family F R (T::U::ts)) (merge : ¬Separate F T U) :
    ∃ W, Family F R (W::ts) := by
  obtain ⟨W,p,cost⟩ := not_not.mp merge
  have ht := h.tours T (by simp)
  have hu := h.tours U (by simp)
  have len := p.length_eq
  rw [List.length_append] at len
  have even₁ := ht.even
  have even₂ := hu.even
  have large := ht.large
  have hw : Half F W := by constructor <;> omega
  have q : ((W::ts).flatMap Tour.nodes).Perm ((T::U::ts).flatMap Tour.nodes) := by
    simp only [List.flatMap_cons,← List.append_assoc]
    exact p.append_right _
  refine ⟨W,?_,q.nodup_iff.mpr h.unique,fun x => q.mem_iff.trans (h.cover x)⟩
  intro t a
  rcases List.mem_cons.mp a with rfl|a
  · exact hw
  exact h.tours t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a))

private theorem all_pairs {α : Type*} {P : α → α → Prop} {l : List α}
    (h : ∀ a b r, (a :: b :: r).Perm l → P a b) : l.Pairwise P := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy => h x y _
      ((List.perm_cons_erase hy).symm.cons x),ih ?_⟩
    intro a b r p
    apply h a b (x::r)
    exact ((List.Perm.swap _ _ _).cons a).trans ((List.Perm.swap _ _ _).trans (p.cons x))

theorem Family.reduce (h : Family F R ts) :
    ∃ us, Family F R us ∧ us.Pairwise (Separate F) := by
  suffices ∀ n, ∀ vs : List (Tour V), vs.length = n → Family F R vs →
      ∃ us, Family F R us ∧ us.Pairwise (Separate F) from this _ ts rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro vs len fam
    by_cases ok : vs.Pairwise (Separate F)
    · exact ⟨vs,fam,ok⟩
    have bad : ¬∀ a b r, (a::b::r).Perm vs → Separate F a b := fun h => ok (all_pairs h)
    push Not at bad
    obtain ⟨a,b,r,p,no⟩ := bad
    obtain ⟨W,w⟩ := (fam.perm p).combine no
    have := p.length_eq
    simp only [List.length_cons] at this
    exact ih (r.length+1) (by omega) (W::r) rfl w

end
end KitaevTours.Last
