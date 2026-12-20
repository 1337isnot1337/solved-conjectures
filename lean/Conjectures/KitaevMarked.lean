import Conjectures.KitaevPortions

/-! Maintain a matching in the prescribed graph together with disjoint
good tours. Only the matching is restricted when the graph changes. -/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G H J : SimpleGraph V} {D : SemiTransitive G}
    {P Q R S : Finset V} {T U W : Tour V} {m n k : ℕ} {F : Costs V}

inductive Remainder (H : SimpleGraph V) (F : Costs V) : Finset V → Prop
  | matched {R : Finset V} (pairs : ∃ f, MatchingOn H R f) : Remainder H F R
  | add {T : Tour V} {m : ℕ} {R : Finset V} (good : Tour.Good F T m)
      (apart : Disjoint T.nodes.toFinset R) (rest : Remainder H F R) :
      Remainder H F (T.nodes.toFinset ∪ R)

theorem Remainder.of_covered (h : Covered H F R) : Remainder H F R := by
  obtain ⟨T,m,g,sub,matched⟩ := h
  have r := Remainder.add g (show Disjoint T.nodes.toFinset (R \ T.nodes.toFinset)
    from disjoint_left.mpr fun _ ht hr => (mem_sdiff.mp hr).2 ht) (.matched matched)
  rwa [union_sdiff_of_subset sub] at r

theorem Remainder.extend (h : Remainder H F P) (dj : Disjoint P Q)
    (pairs : ∃ f, MatchingOn H Q f) : Remainder H F (P ∪ Q) := by
  induction h with
  | matched p => exact .matched (MatchingOn.join dj p pairs)
  | add g sep _ ih =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .add g (disjoint_union_right.mpr ⟨sep,a⟩) (ih b)

theorem Remainder.join (h : Remainder H F P) (dj : Disjoint P Q)
    (other : Remainder H F Q) : Remainder H F (P ∪ Q) := by
  induction h with
  | matched pairs =>
    rw [union_comm]
    exact other.extend dj.symm pairs
  | add g sep _ ih =>
    obtain ⟨a,b⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .add g (disjoint_union_right.mpr ⟨sep,a⟩) (ih b)

theorem Remainder.restrict (h : Remainder H F R)
    (edges : ∀ x ∈ R, ∀ y ∈ R, H.Adj x y → J.Adj x y) : Remainder J F R := by
  induction h with
  | matched p =>
    obtain ⟨f,hf⟩ := p
    refine .matched ⟨f,fun x hx => ?_⟩
    obtain ⟨m,e,a⟩ := hf x hx
    exact ⟨m,e,edges x hx _ m a⟩
  | add g sep _ ih =>
    exact .add g sep (ih fun x hx y hy => edges x (mem_union_right _ hx) y (mem_union_right _ hy))

theorem Remainder.portions (h : Remainder H D.costs R) (sub : H ≤ G) : Portions D R := by
  induction h with
  | matched p =>
    obtain ⟨_,m⟩ := p
    exact .even (.matching D (matching_mono sub m))
  | @add T m R good dj _ ih =>
    have one : Portions D T.nodes.toFinset := by
      rw [← union_empty T.nodes.toFinset]
      exact .odd good (by simp) .empty
    exact one.join dj ih

theorem Remainder.cycles (D : SemiTransitive G) (H : SimpleGraph V) (ts : List (Tour V))
    (all : ∀ t ∈ ts, t.OddCycle G) (un : (ts.flatMap Tour.nodes).Nodup) :
    Remainder H D.costs (ts.flatMap Tour.nodes).toFinset := by
  induction ts with
  | nil =>
    rw [List.flatMap_nil,List.toFinset_nil]
    exact .matched ⟨id,by simp [MatchingOn]⟩
  | cons t ts ih =>
    obtain ⟨U,n,good,p⟩ := (all t List.mem_cons_self).orient D
    rw [List.flatMap_cons] at un ⊢
    obtain ⟨_,uniq,dj⟩ := List.nodup_append'.mp un
    have eq : t.nodes.toFinset = U.nodes.toFinset := by
      ext x
      rw [List.mem_toFinset,List.mem_toFinset,p.mem_iff]
    rw [List.toFinset_append,eq]
    refine .add good ?_ (ih (fun a h => all a (List.mem_cons_of_mem _ h)) uniq)
    exact disjoint_left.mpr fun x hx hy =>
      dj (p.mem_iff.mp (List.mem_toFinset.mp hx)) (List.mem_toFinset.mp hy)

private theorem close_one (g : Tour.Good F T m) (dj : Disjoint T.nodes.toFinset R)
    (p : ∃ f, MatchingOn H R f) : Covered H F (T.nodes.toFinset ∪ R) := by
  refine ⟨T,m,g,subset_union_left,?_⟩
  rwa [union_sdiff_cancel_left dj]

private theorem close_three (g : Tour.Good F T m) (a : Tour.Good F U n)
    (dj : Disjoint T.nodes.toFinset (U.nodes.toFinset ∪ R)) (sep : Disjoint U.nodes.toFinset R)
    (tail : Covered H F R) : Covered H F (T.nodes.toFinset ∪ (U.nodes.toFinset ∪ R)) := by
  obtain ⟨W,k,gW,sub,p⟩ := tail
  obtain ⟨tu,tr⟩ := disjoint_union_right.mp dj
  have first : (T.nodes ++ U.nodes).Nodup := List.nodup_append'.mpr
    ⟨g.unique,a.unique,fun x hx hy => disjoint_left.mp tu
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)⟩
  have apart := disjoint_union_left.mpr ⟨tr,sep⟩
  have all : (T.nodes ++ U.nodes ++ W.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨first,gW.unique,?_⟩
    intro x hx hy
    apply disjoint_left.mp apart _ (sub (List.mem_toFinset.mpr hy))
    rw [← List.toFinset_append,List.mem_toFinset]
    exact hx
  obtain ⟨Z,perm,gz⟩ := Tour.triple_good g a gW all
  have eq : Z.nodes.toFinset = T.nodes.toFinset ∪ U.nodes.toFinset ∪ W.nodes.toFinset := by
    ext x
    simp only [List.mem_toFinset,perm.mem_iff,List.mem_append,mem_union]
  rw [← union_assoc]
  refine ⟨Z,_,gz,?_,?_⟩
  · rw [eq]
    exact union_subset_union Subset.rfl sub
  have rest : (T.nodes.toFinset ∪ U.nodes.toFinset ∪ R) \ Z.nodes.toFinset = R \ W.nodes.toFinset := by
    rw [eq]
    ext x
    have z : x ∈ T.nodes.toFinset ∪ U.nodes.toFinset → x ∉ R := fun h => disjoint_left.mp apart h
    simp only [mem_sdiff,mem_union] at z ⊢
    tauto
  rwa [rest]

theorem Remainder.reduce (h : Remainder H F R) :
    Covered H F R ∨ (∃ f, MatchingOn H R f) ∨
      ∃ (T : Tour V) (m : ℕ) (P : Finset V), Tour.Good F T m ∧
        Disjoint T.nodes.toFinset P ∧ R = T.nodes.toFinset ∪ P ∧ Covered H F P := by
  induction h with
  | matched p => exact .inr (.inl p)
  | @add T m R g dj _ ih =>
    rcases ih with one|pairs|⟨U,n,P,a,sep,rfl,tail⟩
    · exact .inr (.inr ⟨T,m,R,g,dj,rfl,one⟩)
    · exact .inl (close_one g dj pairs)
    exact .inl (close_three g a dj sep tail)

theorem Remainder.odd (h : Remainder H F R) (odd : R.card % 2 = 1) : Covered H F R := by
  rcases h.reduce with one|⟨f,m⟩|⟨T,n,P,g,dj,rfl,U,k,a,sub,f,p⟩
  · exact one
  · obtain ⟨_,e⟩ := m.even
    omega
  obtain ⟨_,e⟩ := p.even
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup a.unique,a.size] at le
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup a.unique,a.size] at e
  rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup g.unique,g.size] at odd
  omega

end
end KitaevTours.Surplus
