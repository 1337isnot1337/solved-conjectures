import Conjectures.UlamMomentProper

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {r : ℕ} {p : Pattern r} {j : Fin r}

def firstTag (p : Pattern r) (j : Fin r) := (p j).1.getD j
def lastTag (p : Pattern r) (j : Fin r) := (p j).2.getD j
def used (p : Pattern r) (j : Fin r) : Finset (Fin r) := {firstTag p j,lastTag p j}

theorem tags (h : crossed p j) : firstTag p j ≠ lastTag p j ∧
    p j = (some (firstTag p j),some (lastTag p j)) := by
  obtain ⟨i,k,ne,e⟩ := h
  simp [firstTag,lastTag,e,ne]

theorem blocked_le (h : Proper p) (hj : crossed p j) {T : Finset (Fin r)}
    (t : ∀ i ∈ T, crossed p i) :
    (T.filter (fun i => ¬Disjoint (used p j) (used p i))).card ≤ 3 := by
  let A := T.filter (fun i => (p i).1 = some (lastTag p j))
  let B := T.filter (fun i => (p i).2 = some (firstTag p j))
  have a : A.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    h.1 _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have b : B.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    h.2 _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have sub : T.filter (fun i => ¬Disjoint (used p j) (used p i)) ⊆ insert j (A ∪ B) := by
    intro i hi
    obtain ⟨m,nd⟩ := mem_filter.mp hi
    have e := (tags (t i m)).2
    have f := (tags hj).2
    obtain ⟨x,u,v⟩ := not_disjoint_iff.mp nd
    simp only [used,mem_insert,mem_singleton] at u v
    rw [mem_insert,mem_union]
    rcases u with rfl|rfl <;> rcases v with g|g
    · exact Or.inl (h.1 _ _ _ (congrArg Prod.fst e)
        ((congrArg Prod.fst f).trans (congrArg some g)))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨m,by rw [e]; exact congrArg some g.symm⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨m,by rw [e]; exact congrArg some g.symm⟩))
    exact Or.inl (h.2 _ _ _ (congrArg Prod.snd e)
      ((congrArg Prod.snd f).trans (congrArg some g)))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have := card_union_le A B
  omega

theorem crossed_subset (h : Proper p) (T : Finset (Fin r)) (t : ∀ i ∈ T, crossed p i) :
    ∃ J ⊆ T, Set.PairwiseDisjoint ↑J (used p) ∧ T.card ≤ 3*J.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with rfl|⟨j,m⟩
    · exact ⟨∅,by simp⟩
    let D (i) := Disjoint (used p j) (used p i)
    let B := T.filter D
    have sub : B ⊆ T := filter_subset _ _
    have out : j ∉ B := by
      intro a
      have e : firstTag p j ∈ used p j := by simp [used]
      exact disjoint_left.mp (mem_filter.mp a).2 e e
    obtain ⟨J,ss,d,size⟩ := ih B ⟨sub,fun u => out (u m)⟩ (fun _ a => t _ (sub a))
    refine ⟨insert j J,insert_subset m (ss.trans sub),?_,?_⟩
    · intro a ha b hb ne
      rcases mem_insert.mp ha with ea|u <;> rcases mem_insert.mp hb with eb|v
      · exact False.elim (ne (ea.trans eb.symm))
      · subst a; exact (mem_filter.mp (ss v)).2
      · subst b; exact Disjoint.symm (mem_filter.mp (ss u)).2
      exact d u v ne
    have k : (T.filter fun i => ¬D i).card ≤ 3 := blocked_le h (t _ m) t
    have c : B.card + (T.filter fun i => ¬D i).card = T.card :=
      card_filter_add_card_filter_not D
    rw [card_insert_of_notMem (fun a => out (ss a))]
    omega

end
end Ulam.Moment
