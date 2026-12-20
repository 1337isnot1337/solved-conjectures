import Conjectures.KitaevContact
import Conjectures.KitaevTwoTrees
import Conjectures.KitaevTreeTour

/-!
# Two odd tours and one labeled tree

Change the origin of the ambient costs to make a connection through a
tree path affordable from every vertex. Test a single cut, a direct
exchange and an exchange through such a path. A failure leaves at most
one vertex on the two tours with a neighbor in the tree.
-/

namespace KitaevTours.Surplus.Contact
open Finset Exposure Obstruction
open scoped Classical
noncomputable section

variable {V I J : Type*} {F : Costs V} {H G : SimpleGraph V} {D : SemiTransitive G}
  {P A B X : Finset V} {T U W : Tour V} {p q : ℕ} {w : V → ℕ} {r : V}

private theorem append_cost (F : Costs V) (u z v : V) (xs ys : List V) :
    F.cost u z (xs ++ v :: ys) = F.cost u v xs + F.cost v z ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

variable [DecidableEq V]

/-- For every pair of exterior endpoints, a connecting path of 2k+1
vertices costs at most k plus the entrance charge. -/
private def Paths (H : SimpleGraph V) (F : Costs V) (P : Finset V) (w : V → ℕ) :=
  ∀ u v, ∃ (a : V) (xs : List V) (k : ℕ), (a :: xs).Nodup ∧
    (a :: xs).toFinset ⊆ P ∧ xs.length = 2*k ∧ F.c a u + F.cost a v xs ≤ k + w u ∧
      ∃ f, MatchingOn H (P \ (a :: xs).toFinset) f

private structure Trial (H : SimpleGraph V) (F : Costs V) (P : Finset V) (w : V → ℕ)
    (T U : Tour V) (p q : ℕ) : Prop where
  good : Tour.Good F T p
  other : Tour.Good F U q
  disjoint : Disjoint T.nodes.toFinset U.nodes.toFinset
  outside : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) P
  single : ∃ a ∈ P, ∃ f, MatchingOn H (P \ {a}) f
  paths : Paths H F P w
  cap : ∀ v, w v ≤ 2
  bad : ¬Covered H F ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ P)

namespace Trial

variable (h : Trial H F P w T U p q)

private theorem flip (h : Trial H F P w T U p q) : Trial H F P w U T q p := by
  refine ⟨h.other,h.good,h.disjoint.symm,?_,h.single,h.paths,h.cap,?_⟩
  · rw [union_comm]; exact h.outside
  rw [union_comm U.nodes.toFinset]
  exact h.bad

include h

private theorem large : 2 ≤ T.nodes.length := by
  have := h.good.size
  have := h.good.positive
  omega

private theorem cardinal :
    (T.nodes.toFinset ∪ U.nodes.toFinset).card = 2*(p+q+1) := by
  rw [card_union_of_disjoint h.disjoint,List.toFinset_card_of_nodup h.good.unique,
    List.toFinset_card_of_nodup h.other.unique,h.good.size,h.other.size]
  omega

private theorem finish {R : Finset V} {k : ℕ}
    (sub : R ⊆ P) (len : R.card = 2*k+1) (rest : ∃ f, MatchingOn H (P \ R) f)
    (eq : W.nodes.toFinset = (T.nodes.toFinset ∪ U.nodes.toFinset) ∪ R)
    (size : W.nodes.length = 2*(p+q+k+1)+1) (price : W.price F ≤ p+q+k+1) : False := by
  have unique : W.nodes.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (W.nodes : Multiset V))).mp
    change W.nodes.toFinset.card = W.nodes.length
    rw [eq,card_union_of_disjoint (h.outside.mono_right sub),h.cardinal,len,size]
    omega
  apply h.bad
  refine ⟨W,p+q+k+1,⟨unique,size,by omega,price⟩,?_,?_⟩
  · rw [eq]; exact union_subset_union Subset.rfl sub
  rw [eq]
  exact TwoTrees.glue h.outside Subset.rfl sub
    (by rw [sdiff_self]; exact ⟨id,by simp [MatchingOn]⟩) rest

private theorem extra (perm : W.nodes.Perm (T.nodes ++ U.nodes)) (price : W.price F ≤ p+q) :
    False := by
  obtain ⟨a,ha,rest⟩ := h.single
  have unique : W.nodes.Nodup := by
    apply perm.nodup_iff.mpr
    refine List.nodup_append'.mpr ⟨h.good.unique,h.other.unique,?_⟩
    intro x hx hy
    exact disjoint_left.mp h.disjoint (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  have len := perm.length_eq
  rw [List.length_append,h.good.size,h.other.size] at len
  obtain ⟨L,size,mem,cheap⟩ := insert_single F W (Tour.price_pos _ W (by omega) unique) a
  refine h.finish (W := L) (k := 0) (singleton_subset_iff.mpr ha) (card_singleton a) rest
    ?_ (by omega) (by omega)
  ext x
  rw [List.mem_toFinset,mem,perm.mem_iff,List.mem_append,mem_union,mem_union,
    List.mem_toFinset,List.mem_toFinset,mem_singleton,or_comm]

private theorem full : T.price F = p := by
  have := h.good.cheap
  by_contra bad
  obtain ⟨W,perm,price⟩ := Tour.pair_rule F T U h.large h.flip.large h.other.unique
  have := h.other.cheap
  exact h.extra perm (by omega)

variable [Fintype I] [Fintype J] {C : Frame F I p} {E : Frame F J q}

private theorem high (ct : Indexed T C) (i : I) : step C i < w (C.u i) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨a,xs,k,hn,sub,len,cheap,rest⟩ := h.paths u v
  let L : Tour V := ⟨u,a :: (xs ++ v :: vs)⟩
  have pl : L.nodes.Perm (T.nodes ++ (a :: xs)) :=
    ((List.perm_append_comm (l₁ := a :: xs) (l₂ := v :: vs)).cons u).trans
      (perm.append (List.Perm.refl _))
  have lenL := pl.length_eq
  rw [List.length_append,h.good.size,List.length_cons,len] at lenL
  have bound : L.price F ≤ p + k := by
    change F.c a u + F.cost a u (xs ++ v :: vs) ≤ p+k
    rw [append_cost]
    change F.c v u + F.cost v u vs = p at price
    change w u ≤ F.c v u at low
    omega
  obtain ⟨W,pw,b⟩ := Tour.pair_rule F L U (by omega) h.flip.large h.other.unique
  have := h.other.cheap
  refine h.finish (W := W) (k := k) sub ?_ rest ?_ ?_ (by omega)
  · rw [List.toFinset_card_of_nodup hn,List.length_cons,len]
  · rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,
      List.toFinset_eq_of_perm _ _ pl,List.toFinset_append]
    exact union_right_comm _ _ _
  rw [pw.length_eq,List.length_append,h.other.size]
  omega

private theorem exchange (ct : Indexed T C) (eu : Indexed U E) (i : I) (j : J) :
    step C i + step E j <
      F.c (C.u (C.next i)) (E.u j) + F.c (E.u (E.next j)) (C.u i) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  let a := E.u j
  let b := E.u (E.next j)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨ws,perm',price'⟩ := eu.cut j
  let W : Tour V := ⟨u,b :: (ws ++ a :: v :: vs)⟩
  apply h.extra (W := W)
  · refine List.Perm.trans ?_ (perm.append perm')
    apply List.perm_iff_count.mpr
    intro x
    simp only [W,Tour.nodes,u,v,a,b,List.count_append,List.count_cons]
    omega
  change F.c b u + F.cost b u (ws ++ a :: v :: vs) ≤ p+q
  rw [append_cost,Costs.cost]
  change F.c v u + F.cost v u vs = p at price
  change F.c b a + F.cost b a ws = q at price'
  change F.c v a + F.c b u ≤ F.c v u + F.c b a at low
  omega

private theorem first (ct : Indexed T C) (eu : Indexed U E) (i : I) (j : J) :
    step C i + step E j + 2 ≤ w (C.u i) + F.c (C.u (C.next i)) (E.u j) := by
  by_contra! low
  let u := C.u i
  let v := C.u (C.next i)
  let a := E.u j
  let b := E.u (E.next j)
  obtain ⟨vs,perm,price⟩ := ct.cut i
  obtain ⟨ws,perm',price'⟩ := eu.cut j
  obtain ⟨x,xs,k,hn,sub,len,cheap,rest⟩ := h.paths u b
  let W : Tour V := ⟨u,x :: (xs ++ b :: (ws ++ a :: v :: vs))⟩
  have pw : W.nodes.Perm ((T.nodes ++ U.nodes) ++ (x :: xs)) := by
    refine List.Perm.trans ?_ ((perm.append perm').append (List.Perm.refl _))
    apply List.perm_iff_count.mpr
    intro z
    simp only [W,Tour.nodes,u,v,a,b,List.count_append,List.count_cons]
    omega
  refine h.finish (W := W) (k := k) sub ?_ rest ?_ ?_ ?_
  · rw [List.toFinset_card_of_nodup hn,List.length_cons,len]
  · rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,List.toFinset_append]
  · rw [pw.length_eq,List.length_append,List.length_append,h.good.size,h.other.size,
      List.length_cons,len]
    omega
  change F.c x u + F.cost x u (xs ++ b :: (ws ++ a :: v :: vs)) ≤ p+q+k+1
  rw [append_cost,append_cost,Costs.cost]
  change F.c v u + F.cost v u vs = p at price
  change F.c b a + F.cost b a ws = q at price'
  change w u + F.c v a < F.c v u + F.c b a + 2 at low
  omega

omit [Fintype I] [Fintype J] in
private theorem unique {x y : V} (hx : x ∈ T.nodes ∨ x ∈ U.nodes)
    (hy : y ∈ T.nodes ∨ y ∈ U.nodes) (lx : w x ≤ 1) (ly : w y ≤ 1) : x = y := by
  obtain ⟨I,inst,C,ct⟩ := indexed_tour h.good h.full
  obtain ⟨J,inst',E,eu⟩ := indexed_tour h.other h.flip.full
  have no : Refusal C E w := by
    refine ⟨h.good.positive,h.other.positive,h.cap,h.high ct,h.flip.high eu,
      h.first ct eu,?_,h.exchange ct eu⟩
    intro i j
    have := h.flip.first eu ct j i
    omega
  have locate (v) (hv : v ∈ T.nodes ∨ v ∈ U.nodes) :
      (∃ i, C.u i = v) ∨ (∃ j, E.u j = v) := by
    rcases hv with hv|hv
    · have hv' := List.mem_toFinset.mpr hv
      rw [← ct.vertices] at hv'
      obtain ⟨i,_,eq⟩ := mem_image.mp hv'
      exact .inl ⟨i,eq⟩
    have hv' := List.mem_toFinset.mpr hv
    rw [← eu.vertices] at hv'
    obtain ⟨j,_,eq⟩ := mem_image.mp hv'
    exact .inr ⟨j,eq⟩
  rcases locate x hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases locate y hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrArg C.u (no.same lx ly)
  · exact (no.apart lx ly).elim
  · exact (no.apart ly lx).elim
  exact congrArg E.u (no.flip.same lx ly)

end Trial

omit [DecidableEq V] in
private theorem shifted_walk (F E : Costs V) (h : V → ℤ)
    (cost : ∀ x y, (E.c x y : ℤ) = (F.c x y : ℤ) - h y + h x)
    (a v : V) (xs : List V) :
    (E.cost a v xs : ℤ) + h a = (F.cost a v xs : ℤ) + h v := by
  induction xs generalizing a with
  | nil =>
    simp only [Costs.cost,cost]
    omega
  | cons b xs ih =>
    have := cost b a
    have := ih b
    simp only [Costs.cost]
    omega

def charge (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  if ∃ a ∈ A, G.Adj v a then 1 else 2

private theorem normalize {g : V → ℤ} (D : SemiTransitive G)
    (paths : TwoTrees.Routes H D.costs A P g) (ne : A.Nonempty) :
    ∃ F : Costs V, (∀ T : Tour V, T.price F = T.price D.costs) ∧
      Paths H F P (charge G A) := by
  choose b hb high using fun v =>
    A.exists_max_image (fun a => g a - (D.costs.c v a : ℤ)) ne
  let h (v) := g (b v) - (D.costs.c v (b v) : ℤ)
  have lower (v a) (ha : a ∈ A) : g a - (D.costs.c v a : ℤ) ≤ h v := high v a ha
  have legal (x y) : 0 ≤ (D.costs.c x y : ℤ) - h y + h x := by
    have hy := lower x _ (hb y)
    have tr := D.costs.tri x y (b y)
    unfold h at hy ⊢
    omega
  obtain ⟨F,cost,_,tours⟩ := shift_matrix D.costs h legal
  refine ⟨F,tours,?_⟩
  intro u v
  have entrance : ∃ a ∈ A, D.costs.c a u + D.costs.c u a ≤ charge G A u := by
    unfold charge
    split
    · next hit =>
        obtain ⟨a,ha,e⟩ := hit
        exact ⟨a,ha,((D.pair_iff a u e.symm.ne).mpr e.symm).le⟩
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,?_⟩
    by_cases eq : a = u
    · simp [eq,D.costs.diag]
    have := D.costs.pair a u eq
    omega
  obtain ⟨a,ha,bound⟩ := entrance
  obtain ⟨xs,k,hn,sub,_,_,len,price,rest⟩ := paths a ha (b v) (hb v)
  refine ⟨a,xs,k,hn,sub,len,?_,rest⟩
  have := cost a u
  have := shifted_walk D.costs F h cost a v xs
  have := price v
  have := lower u a ha
  have eq : h v = g (b v) - (D.costs.c v (b v) : ℤ) := rfl
  omega

/-- Either a path of the tree and the two tours combine into a good
tour with a matching of the rest, or all contacts with the independent
letters are concentrated at one vertex of the two tours. -/
theorem two_tours (D : SemiTransitive G)
    (tree : Grown G {r} A B) (ab : Disjoint A B)
    (ax : A ⊆ X) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (good : Tour.Good D.costs T p) (other : Tour.Good D.costs U q)
    (disjoint : Disjoint T.nodes.toFinset U.nodes.toFinset)
    (outside : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (A ∪ B)) :
    Covered (crossing G X) D.costs ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B)) ∨
    ∀ x ∈ T.nodes ++ U.nodes, ∀ y ∈ T.nodes ++ U.nodes,
      (∃ a ∈ A, G.Adj x a) → (∃ a ∈ A, G.Adj y a) → x = y := by
  obtain ⟨g,paths⟩ := tree.cross_routes D ab ind (.inl ax)
  have hr := tree.roots_subset (mem_singleton_self r)
  obtain ⟨F,tours,gate⟩ := normalize (g := g) D paths ⟨r,hr⟩
  by_cases done : Covered (crossing G X) D.costs
      ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ (A ∪ B))
  · exact .inl done
  have trial : Trial (crossing G X) F (A ∪ B) (charge G A) T U p q := by
    refine ⟨⟨good.unique,good.size,good.positive,by rw [tours]; exact good.cheap⟩,
      ⟨other.unique,other.size,other.positive,by rw [tours]; exact other.cheap⟩,
      disjoint,outside,⟨r,mem_union_left _ hr,TwoTrees.singleton_rest (g := g) paths hr⟩,
      gate,?_,?_⟩
    · intro v
      unfold charge
      split <;> omega
    rintro ⟨W,k,hw,sub,rest⟩
    exact done ⟨W,k,⟨hw.unique,hw.size,hw.positive,by rw [← tours]; exact hw.cheap⟩,sub,rest⟩
  right
  intro x hx y hy hit hit'
  exact trial.unique (List.mem_append.mp hx) (List.mem_append.mp hy)
    (by rw [charge,ite_eq_left hit]) (by rw [charge,ite_eq_left hit'])

end
end KitaevTours.Surplus.Contact
