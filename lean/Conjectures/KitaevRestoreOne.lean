import Conjectures.KitaevRestoreFour
import Conjectures.KitaevSplice
import Conjectures.KitaevOmission

/-!
# One tree left between two good tours

Grow through the remaining matched pairs. A successful path gives a
third tour. Otherwise try the two-tour insertion. Its only obstruction
leaves zero or one contact with the tree, so the omission bound applies.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {A B X Y P K R : Finset V} {T U : Tour V} {p q : ℕ} {v r : V}

private theorem shorten (F : Costs V) (u z : V) (vs : List V) :
    F.cost u v vs ≤ F.cost u z vs + F.c v z := by
  induction vs generalizing u with
  | nil => rw [Costs.cost,Costs.cost,add_comm]; exact F.tri _ _ _
  | cons a vs ih =>
    have := ih a
    simp only [Costs.cost]
    omega

private theorem delete_step (F : Costs V) (u z : V) (vs : List V) (hv : v ∈ vs) :
    ∃ ws, (v :: ws).Perm vs ∧ F.cost u z ws ≤ F.cost u z vs := by
  induction vs generalizing u with
  | nil => exact (List.not_mem_nil hv).elim
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with eq|h
    · subst v
      refine ⟨vs,List.Perm.refl _,?_⟩
      cases vs with
      | nil =>
        simp only [Costs.cost]
        rw [add_comm]
        exact F.tri _ _ _
      | cons b bs =>
        have := F.tri b a u
        simp only [Costs.cost]
        omega
    obtain ⟨ws,p,hp⟩ := ih a h
    exact ⟨a :: ws,(List.Perm.swap _ _ _).trans (p.cons _),by simp only [Costs.cost]; omega⟩

variable [DecidableEq V]

private theorem delete_vertex (good : Tour.Good D.costs T p) (hv : v ∈ T.nodes.toFinset) :
    D.Balanced (T.nodes.toFinset.erase v) := by
  have hp := good.positive
  have cut : ∃ (a : V) (xs : List V), (v :: a :: xs).Perm T.nodes ∧
      D.costs.cost a a xs ≤ T.price D.costs := by
    obtain ⟨u,vs⟩ := T
    change v ∈ (u :: vs).toFinset at hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with eq|h
    · subst v
      cases vs with
      | nil =>
        have := good.size
        simp only [Tour.nodes,List.length_cons,List.length_nil] at this
        omega
      | cons x xs =>
        refine ⟨x,xs,List.Perm.refl _,?_⟩
        have := shorten (v := x) D.costs x u xs
        change D.costs.cost x x xs ≤ D.costs.c x u + D.costs.cost x u xs
        omega
    obtain ⟨xs,perm,price⟩ := delete_step D.costs u u vs h
    exact ⟨u,xs,(List.Perm.swap _ _ _).trans (perm.cons _),price⟩
  obtain ⟨a,xs,perm,price⟩ := cut
  refine ⟨a,xs,p,?_,?_,?_,price.trans good.cheap⟩
  · intro x
    have ne := (List.nodup_cons.mp (perm.nodup_iff.mpr good.unique)).1
    rw [mem_erase,List.mem_toFinset,← perm.mem_iff,List.mem_cons]
    exact ⟨fun h => h.2.resolve_left h.1,fun h => ⟨fun e => ne (e ▸ h),.inr h⟩⟩
  · rw [card_erase_of_mem hv,List.toFinset_card_of_nodup good.unique,good.size]
    omega
  have := perm.length_eq
  rw [List.length_cons,List.length_cons,good.size] at this
  omega

theorem extend_cover {f : V → V} (h : Covered H F P) (sub : P ⊆ Y)
    (rest : MatchingOn H (Y \ P) f) : Covered H F Y := by
  obtain ⟨T,p,good,inside,m,paired⟩ := h
  have eq : Y \ T.nodes.toFinset = (P \ T.nodes.toFinset) ∪ (Y \ P) := by
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∈ P := fun hx => inside hx
    have h₂ : x ∈ P → x ∈ Y := fun hx => sub hx
    simp only [mem_sdiff,mem_union]
    tauto
  refine ⟨T,p,good,inside.trans sub,?_⟩
  rw [eq]
  exact MatchingOn.join (disjoint_left.mpr fun _ hp hy =>
    (mem_sdiff.mp hy).2 (mem_sdiff.mp hp).1) ⟨m,paired⟩ ⟨f,rest⟩

theorem Active.close (zone : Region G H X Y) (h : Active G H X Y K R A B) (ky : K ⊆ Y)
    (cover : Covered (crossing G X) D.costs (K ∪ (A ∪ B))) :
    Covered H D.costs Y := by
  obtain ⟨f,rest⟩ := h.paired
  exact extend_cover (cover.mono zone.cross)
    (union_subset ky h.inside) rest

private theorem triple (good : Tour.Good F T p) (other : Tour.Good F U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (out : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) P)
    (cover : Covered H F P) :
    Covered H F ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ P) := by
  obtain ⟨S,k,hs,sub,m⟩ := cover
  have first : (T.nodes ++ U.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨good.unique,other.unique,?_⟩
    exact fun x hx hy => disjoint_left.mp dj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have second : (T.nodes ++ U.nodes ++ S.nodes).Nodup := by
    refine List.nodup_append'.mpr ⟨first,hs.unique,?_⟩
    intro x hx hy
    have := List.mem_toFinset.mpr hx
    rw [List.toFinset_append] at this
    exact disjoint_left.mp out this (sub (List.mem_toFinset.mpr hy))
  obtain ⟨W,perm,hw⟩ := Tour.triple_good good other hs second
  refine ⟨W,_,hw,?_,?_⟩
  · rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,List.toFinset_append]
    exact union_subset_union Subset.rfl sub
  rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append,List.toFinset_append]
  exact TwoTrees.glue out Subset.rfl sub (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) m

variable [Fintype V]

def WithinBound (G : SimpleGraph V) : Prop :=
  ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out

theorem Active.even_rest (zone : Region G H X Y) (h : Active G H X Y K R A B) (ky : K ⊆ Y)
    (earlier : D.EvenCover (univ \ Y)) :
    D.EvenCover (univ \ (K ∪ (A ∪ B))) := by
  obtain ⟨f,rest⟩ := h.paired
  have sub := union_subset ky h.inside
  have eq : univ \ (K ∪ (A ∪ B)) = (univ \ Y) ∪ (Y \ (K ∪ (A ∪ B))) := by
    ext x
    have a : x ∈ K ∪ (A ∪ B) → x ∈ Y := fun hx => sub hx
    simp only [mem_sdiff,mem_union,mem_univ] at a ⊢
    tauto
  rw [eq]
  exact .join (disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).1)
    earlier (.matching D (matching_mono (zone.safe.trans available_le) rest))

theorem omit_partition {e : ℕ} (admissible : Admissible D.costs A)
    (ne : A.Nonempty) (hs : 2 ≤ (neighbors G A).card)
    (wide : 3 ≤ (neighbors G A).card + e) (paid : (neighbors G A).card + e ≤ A.card)
    (un : T.nodes.Nodup) (size : 2 ≤ T.nodes.length)
    (cheap : T.price D.costs ≤ (T.nodes.length + e)/2)
    (dj : Disjoint T.nodes.toFinset (A ∪ neighbors G A))
    (rest : D.EvenCover (univ \ (T.nodes.toFinset ∪ (A ∪ neighbors G A)))) :
    WithinBound G := by
  obtain ⟨g,pot⟩ := admissible
  obtain ⟨_,matrix⟩ := source_shift D ne g pot
  obtain ⟨_,normalized⟩ := matrix.normalize (card_pos.mp (by omega))
  refine OpenList.omit_even normalized hs wide paid T un size ?_ cheap ?_
  · exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dj hx⟩
  have eq : (univ \ (A ∪ neighbors G A)) \ T.nodes.toFinset =
      univ \ (T.nodes.toFinset ∪ (A ∪ neighbors G A)) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  rwa [eq]

omit [DecidableEq V] in
theorem degree_bound (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (ax : A ⊆ X) (ne : A.Nonempty) : 2 ≤ (neighbors G A).card := by
  obtain ⟨a,ha⟩ := ne
  refine (degree a (ax ha)).trans (card_le_card ?_)
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
  exact mem_neighbors.mpr ⟨x,(singleton_subset_iff.mpr ha) hx,e⟩

private theorem many (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (ax : A ⊆ X) (ne : A.Nonempty) (eq : A.card = (neighbors G A).card) :
    3 ≤ (neighbors G A).card := by
  by_contra! small
  have := degree_bound degree ax ne
  have same (a) (ha : a ∈ A) : neighbors G {a} = neighbors G A := by
    have := degree a (ax ha)
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hy
    exact mem_neighbors.mpr ⟨x,(singleton_subset_iff.mpr ha) hx,e⟩
  obtain ⟨a,b,ab,key⟩ := card_eq_two.mp (show A.card = 2 by omega)
  have ha : a ∈ A := by simp [key]
  have hb : b ∈ A := by simp [key]
  exact twins _ (ax ha) _ (ax hb) ab ((same a ha).trans (same b hb).symm)

private theorem one_contact (admissible : Admissible D.costs A) (ne : A.Nonempty)
    (hs : 3 ≤ (neighbors G A).card) (eq : A.card = (neighbors G A).card)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (free : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ B))
    (rest : D.EvenCover (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))))
    (hv : v ∈ T.nodes.toFinset) (label : neighbors G A = insert v B) : WithinBound G := by
  have size := other.size
  have := other.positive
  have := other.cheap
  refine omit_partition (e := 0) admissible ne (by omega) (by omega) (by omega)
    other.unique (by omega) (by omega) ?_ ?_
  · rw [label]
    refine disjoint_left.mpr fun x hx hy => ?_
    have no := disjoint_left.mp free (mem_union_right _ hx)
    exact no ((mem_union.mp hy).elim (mem_union_left _) fun h =>
      mem_union_right _ ((mem_insert.mp h).resolve_left (fun e =>
        disjoint_right.mp dj hx (e.symm ▸ hv))))
  have parts : univ \ (U.nodes.toFinset ∪ (A ∪ neighbors G A)) =
      T.nodes.toFinset.erase v ∪ (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))) := by
    rw [label]
    ext x
    have h₁ : x ∈ T.nodes.toFinset → x ∉ U.nodes.toFinset := fun hx => disjoint_left.mp dj hx
    have h₂ : x ∈ T.nodes.toFinset → x ∉ A ∪ B :=
      fun hx => disjoint_left.mp free (mem_union_left _ hx)
    have h₃ : x = v → x ∈ T.nodes.toFinset := fun e => e.symm ▸ hv
    simp only [mem_sdiff,mem_union,mem_insert,mem_erase,mem_univ] at h₂ ⊢
    tauto
  rw [parts]
  refine .join ?_ (.balanced (delete_vertex good hv)) rest
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2
    (mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2))

private theorem no_contact (admissible : Admissible D.costs A) (ne : A.Nonempty)
    (hs : 2 ≤ (neighbors G A).card) (eq : A.card = (neighbors G A).card + 1)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (free : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ neighbors G A))
    (rest : D.EvenCover (univ \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ neighbors G A)))) :
    WithinBound G := by
  have lt := good.size
  have lu := other.size
  have := good.positive
  have := other.positive
  obtain ⟨W,perm,cost⟩ := Tour.pair_rule D.costs T U (by omega) (by omega) other.unique
  have unique : W.nodes.Nodup := by
    refine perm.nodup_iff.mpr (List.nodup_append'.mpr ⟨good.unique,other.unique,?_⟩)
    exact fun x hx hy => disjoint_left.mp dj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have len := perm.length_eq
  rw [List.length_append] at len
  have := good.cheap
  have := other.cheap
  refine omit_partition (e := 1) admissible ne hs (by omega) (by omega) unique
    (by omega) (by omega) ?_ ?_
  · rwa [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append]
  rwa [List.toFinset_eq_of_perm _ _ perm,List.toFinset_append]

/-- Restore a single rooted tree with two tours. Either restoration
succeeds or omission settles the representation bound on the spot. -/
theorem Double.restore (h : Double D H X Y) (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y)) :
    Covered H D.costs Y ∨ WithinBound G := by
  obtain ⟨T,U,p,q,r,_,_,good,other,dj,ky,initial⟩ := h
  obtain ⟨A,B,_,_,active,closed⟩ := initial.regrow zone
  have ab := (active.tree.apart zone.independent active.marked).mono_left active.marked
  rcases active.tree.cross_outcomes D ab active.marked zone.independent with third|admissible
  · exact .inl (active.close zone ky (triple good other dj active.free third))
  rcases Contact.two_tours D active.tree ab active.marked zone.independent good other dj
      active.free with cover|unique
  · exact .inl (active.close zone ky cover)
  right
  have rest := active.even_rest zone ky earlier
  have ne : A.Nonempty := ⟨r,active.tree.roots_subset (mem_singleton_self r)⟩
  have size := active.tree.size
  rw [card_singleton,add_comm] at size
  have low : B ⊆ neighbors G A := fun _ hb => mem_neighbors.mpr (active.tree.label hb)
  have high (x) (hx : x ∈ neighbors G A) (out : x ∉ B) :
      x ∈ T.nodes ++ U.nodes ∧ ∃ a ∈ A, G.Adj x a := by
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    have hit := (mem_union.mp (closed a ha x e)).resolve_right out
    rw [← List.toFinset_append] at hit
    exact ⟨List.mem_toFinset.mp hit,a,ha,e.symm⟩
  by_cases equal : neighbors G A = B
  · rw [← equal] at rest
    have free := active.free
    rw [← equal] at free size
    exact no_contact admissible ne (degree_bound degree active.marked ne)
      size good other dj free rest
  obtain ⟨v,hv,nv⟩ := not_subset.mp (show ¬neighbors G A ⊆ B from
    fun sub => equal (Subset.antisymm sub low))
  obtain ⟨hit,contact⟩ := high v hv nv
  have label : neighbors G A = insert v B := by
    refine Subset.antisymm ?_ (insert_subset hv low)
    intro x hx
    by_cases inB : x ∈ B
    · exact mem_insert_of_mem inB
    obtain ⟨h₁,h₂⟩ := high x hx inB
    exact mem_insert.mpr (.inl (unique x h₁ v hit h₂ contact))
  have count : A.card = (neighbors G A).card := by rw [label,card_insert_of_notMem nv,size]
  have hs := many degree twins active.marked ne count
  rcases List.mem_append.mp hit with ht|hu
  · exact one_contact admissible ne hs count good other dj active.free rest
      (List.mem_toFinset.mpr ht) label
  have free := active.free
  rw [union_comm T.nodes.toFinset] at free rest
  exact one_contact admissible ne hs count other good dj.symm free rest
    (List.mem_toFinset.mpr hu) label

end
end KitaevTours.Surplus
