import Conjectures.KitaevReverseTree
import Conjectures.KitaevLeaves

/-!
# Two incompatible trees

A successful path in either tree supplies a good odd tour. Insert a
single letter of the other tree and match away from both paths.
Otherwise the potential equations hold within both trees. Unequal
adjusted costs across them give two steps to join a pair of paths.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {D : SemiTransitive G}
    {A B C E P Q R S X Y : Finset V} {g h : V → ℤ} {r s x y : V}

/-- Two roots give disjoint trees whose labels also partition the old
label set. -/
theorem Grown.split (tree : Grown G {r,s} X S) (ne : r ≠ s) :
    ∃ A B C E : Finset V, Grown G {r} A B ∧ Grown G {s} C E ∧
      Disjoint A C ∧ Disjoint B E ∧ X = A ∪ C ∧ S = B ∪ E := by
  induction tree with
  | roots => exact ⟨{r},∅,{s},∅,.roots,.roots,by simp [ne],by simp,by simp,by simp⟩
  | @branch X S a b t _ ha hb ht left right ih =>
    obtain ⟨A,B,C,E,first,last,ac,be,rfl,rfl⟩ := ih
    have nb : b ∉ A ∧ b ∉ C := by simpa using hb
    have nt : t ∉ B ∧ t ∉ E := by simpa using ht
    rcases mem_union.mp ha with h|h
    · refine ⟨insert b A,insert t B,C,E,first.branch h nb.1 nt.1 left right,last,
        disjoint_insert_left.mpr ⟨nb.2,ac⟩,disjoint_insert_left.mpr ⟨nt.2,be⟩,?_,?_⟩
      · rw [insert_union]
      rw [insert_union]
    refine ⟨A,B,insert b C,insert t E,first,last.branch h nb.2 nt.2 left right,
      disjoint_insert_right.mpr ⟨nb.1,ac⟩,disjoint_insert_right.mpr ⟨nt.1,be⟩,?_,?_⟩
    · rw [← insert_union_comm,insert_union]
    rw [← insert_union_comm,insert_union]

theorem Grown.roots_subset (tree : Grown G R X S) : R ⊆ X := by
  induction tree with
  | roots => exact Subset.rfl
  | branch _ _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

def Admissible (F : Costs V) (A : Finset V) : Prop :=
  ∃ g : V → ℤ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (F.c y x : ℤ) = 1 + g x - g y

/-- One balanced even tour and a matching cover the region. -/
def EvenCovered (D : SemiTransitive G) (R : Finset V) : Prop :=
  ∃ P ⊆ R, D.Balanced P ∧ ∃ f, MatchingOn G (R \ P) f

namespace TwoTrees

def Routes (G : SimpleGraph V) (F : Costs V) (A P : Finset V) (g : V → ℤ) :=
  ∀ x ∈ A, ∀ y ∈ A, CrossRoute G F P x y (g x - g y)

theorem glue {L W : Finset V} (hd : Disjoint P Q) (lp : L ⊆ P) (wq : W ⊆ Q)
    (first : ∃ f, MatchingOn G (P \ L) f) (last : ∃ f, MatchingOn G (Q \ W) f) :
    ∃ f, MatchingOn G ((P ∪ Q) \ (L ∪ W)) f := by
  have eq : (P ∪ Q) \ (L ∪ W) = (P \ L) ∪ (Q \ W) := by
    ext z
    have h₁ : z ∈ P → z ∉ W := fun hz hw => disjoint_left.mp hd hz (wq hw)
    have h₂ : z ∈ Q → z ∉ L := fun hz hl => disjoint_right.mp hd hz (lp hl)
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact MatchingOn.join (hd.mono sdiff_subset sdiff_subset) first last

theorem singleton_rest {F : Costs V} (paths : Routes G F A P g) (hx : x ∈ A) :
    ∃ f, MatchingOn G (P \ {x}) f := by
  obtain ⟨vs,_,_,_,_,hx',_,_,rest⟩ := paths x hx x hx
  simpa only [hx' rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq] using rest

private theorem with_single (hd : Disjoint P Q) (good : Covered G D.costs P)
    (hx : x ∈ Q) (rest : ∃ f, MatchingOn G (Q \ {x}) f) :
    EvenCovered D (P ∪ Q) := by
  obtain ⟨T,k,ht,hp,matchP⟩ := good
  have hq := singleton_subset_iff.mpr hx
  refine ⟨T.nodes.toFinset ∪ {x},union_subset_union hp hq,?_,glue hd hp hq matchP rest⟩
  have large : 2 ≤ T.nodes.length := by rw [ht.size]; have := ht.positive; omega
  obtain ⟨U,size,mem,price⟩ := insert_single D.costs T (Tour.price_pos _ T large ht.unique) x
  refine ⟨U.root,U.tail,k+1,?_,?_,?_,?_⟩
  · intro v
    change _ ↔ v ∈ U.nodes
    rw [mem_union,List.mem_toFinset,mem_singleton,mem,or_comm]
  · rw [card_union_of_disjoint (hd.mono hp hq),List.toFinset_card_of_nodup ht.unique,
      ht.size,card_singleton]
    omega
  · change U.nodes.length = _
    rw [size,ht.size]
    omega
  change U.price D.costs ≤ _
  have := ht.cheap
  omega

/-- If no path closes cheaply, these particular route potentials
satisfy the admissibility identity. -/
theorem internal (paths : Routes H D.costs A P g)
    (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) (bad : ¬Covered H D.costs P) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  have high (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : x ≠ y) :
      g y - g x < (D.costs.c x y : ℤ) := by
    by_contra! low
    obtain ⟨vs,k,hn,sub,last,_,len,price,rest⟩ := paths x hx y hy
    have hp : 0 < k := by
      by_contra! hk
      have he := List.length_eq_zero_iff.mp (show vs.length = 0 by omega)
      rw [he] at last
      exact ne (List.mem_singleton.mp last).symm
    apply bad
    refine ⟨⟨x,vs⟩,k,⟨hn,?_,hp,?_⟩,sub,rest⟩
    · change (x :: vs).length = _
      rw [List.length_cons,len]
    change D.costs.cost x x vs ≤ k
    have := price x
    omega
  intro x hx y hy ne
  have := high x hx y hy ne
  have := high y hy x hx ne.symm
  have := (D.costs.pair x y ne).resolve_left (fun eq => ind x hx y hy ((D.pair_iff x y ne).mp eq))
  omega

omit [DecidableEq V] in
private theorem concat_cost (F : Costs V) (x y : V) (vs ws : List V) :
    F.cost x x (vs ++ y :: ws) = F.cost x y vs + F.cost y x ws := by
  suffices aux : ∀ z, F.cost z x (vs ++ y :: ws) = F.cost z y vs + F.cost y x ws from aux x
  intro z
  induction vs generalizing z with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem join_paths {u v : V} (hd : Disjoint P Q)
    (left : CrossRoute G D.costs P x y (g x - g y)) (right : CrossRoute G D.costs Q u v (h u - h v))
    (cross : (D.costs.c u y : ℤ) + h u - g y + ((D.costs.c x v : ℤ) + g x - h v) ≤ 1) :
    EvenCovered D (P ∪ Q) := by
  obtain ⟨vs,k,hn,sub,_,_,len,price,rest⟩ := left
  obtain ⟨ws,l,hn',sub',_,_,len',price',rest'⟩ := right
  refine ⟨(x :: vs).toFinset ∪ (u :: ws).toFinset,union_subset_union sub sub',?_,
    glue hd sub sub' rest rest'⟩
  refine ⟨x,vs ++ u :: ws,k+l+1,?_,?_,?_,?_⟩
  · intro z
    rw [mem_union,List.mem_toFinset,List.mem_toFinset]
    exact List.mem_append.symm
  · rw [card_union_of_disjoint (hd.mono sub sub'),List.toFinset_card_of_nodup hn,
      List.toFinset_card_of_nodup hn',List.length_cons,List.length_cons]
    omega
  · rw [List.length_append,List.length_cons]
    omega
  rw [concat_cost]
  have := price u
  have := price' x
  omega

/-- The two adjusted crossing costs can be made to sum to at most
one, unless the two components share a potential function. -/
theorem cross_pair (D : SemiTransitive G)
    (one : Routes H D.costs A P g) (two : Routes H D.costs C Q h)
    (ap : A ⊆ P) (cq : C ⊆ Q) (hd : Disjoint P Q)
    (ar : r ∈ A) (cs : s ∈ C)
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C))
    (first : ¬Covered H D.costs P) (last : ¬Covered H D.costs Q) :
    ∃ x ∈ A, ∃ y ∈ C, ∃ u ∈ A, ∃ v ∈ C,
      (D.costs.c v u : ℤ) + h v - g u + ((D.costs.c x y : ℤ) + g x - h y) ≤ 1 := by
  have left := internal one (fun x hx y hy => ind x (mem_union_left _ hx) y (mem_union_left _ hy)) first
  have right := internal two (fun x hx y hy => ind x (mem_union_right _ hx) y (mem_union_right _ hy)) last
  have ac := hd.mono ap cq
  have pair (x) (hx : x ∈ A) (y) (hy : y ∈ C) :
      D.costs.c x y + D.costs.c y x = 2 := by
    have ne : x ≠ y := fun e => disjoint_left.mp ac hx (e.symm ▸ hy)
    exact (D.costs.pair x y ne).resolve_left (fun eq =>
      ind x (mem_union_left _ hx) y (mem_union_right _ hy) ((D.pair_iff x y ne).mp eq))
  let cross (x y : V) := (D.costs.c y x : ℤ) + h y - g x
  by_contra bad
  -- A strict comparison gives a pair of crossing steps. Thus, in the
  -- absence of such a pair, the adjusted costs must all agree.
  have compare (x) (hx : x ∈ A) (y) (hy : y ∈ C) (u) (hu : u ∈ A) (v) (hv : v ∈ C) :
      cross x y ≤ cross u v := by
    by_contra! lower
    apply bad
    refine ⟨x,hx,y,hy,u,hu,v,hv,?_⟩
    have := pair x hx y hy
    unfold cross at lower
    omega
  have constant (x) (hx : x ∈ A) (y) (hy : y ∈ C) :
      (D.costs.c y x : ℤ) + h y - g x = cross r s :=
    (compare x hx y hy r ar s cs).antisymm (compare r ar s cs x hx y hy)
  let t (x : V) := if x ∈ A then g x else h x + 1 - cross r s
  have onA (x) (hx : x ∈ A) : t x = g x := ite_eq_left hx
  have onC (x) (hx : x ∈ C) : t x = h x + 1 - cross r s :=
    ite_eq_right (disjoint_right.mp ac hx)
  apply fail
  refine ⟨t,?_⟩
  intro x hx y hy ne
  rcases mem_union.mp hx with ax|cx <;> rcases mem_union.mp hy with ay|cy
  · rw [onA _ ax,onA _ ay]
    exact left _ ax _ ay ne
  · rw [onA _ ax,onC _ cy]
    have := constant _ ax _ cy
    omega
  · rw [onC _ cx,onA _ ay]
    have := constant _ ay _ cx
    have := pair _ ay _ cx
    omega
  rw [onC _ cx,onC _ cy]
  have := right _ cx _ cy ne
  omega

private theorem incompatible (D : SemiTransitive G)
    (one : Routes G D.costs A P g) (two : Routes G D.costs C Q h)
    (ap : A ⊆ P) (cq : C ⊆ Q) (hd : Disjoint P Q)
    (ar : r ∈ A) (cs : s ∈ C)
    (ind : ∀ x ∈ A ∪ C, ∀ y ∈ A ∪ C, ¬G.Adj x y)
    (fail : ¬Admissible D.costs (A ∪ C)) : EvenCovered D (P ∪ Q) := by
  by_cases first : Covered G D.costs P
  · exact with_single hd first (cq cs) (singleton_rest two cs)
  by_cases last : Covered G D.costs Q
  · rw [union_comm]
    exact with_single hd.symm last (ap ar) (singleton_rest one ar)
  obtain ⟨x,hx,y,hy,u,hu,v,hv,cheap⟩ :=
    cross_pair D one two ap cq hd ar cs ind fail first last
  exact join_paths (g := g) (h := h) hd (one _ hx _ hu) (two _ hv _ hy) cheap

end TwoTrees

/-- Keep the matching incident to the designated independent side even
when only one of several trees yields the good tour. -/
theorem Grown.cross_outcomes (D : SemiTransitive G) (tree : Grown G {r} A B)
    (ab : Disjoint A B) (ax : A ⊆ X)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) :
    Covered (crossing G X) D.costs (A ∪ B) ∨ Admissible D.costs A := by
  obtain ⟨g,paths⟩ := tree.cross_routes D ab ind (.inl ax)
  by_cases can : Covered (crossing G X) D.costs (A ∪ B)
  · exact .inl can
  exact .inr ⟨g,TwoTrees.internal (g := g) paths
    (fun x hx y hy => ind _ (ax hx) _ (ax hy)) can⟩


/-- If the two components cannot share one system of source potentials,
the whole forest splits into a balanced even tour and a matching. -/
theorem Grown.two_trees (D : SemiTransitive G) (tree : Grown G R X S)
    (two : R.card = 2) (apart : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (fail : ¬Admissible D.costs X) : EvenCovered D (X ∪ S) := by
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  obtain ⟨A,B,C,E,first,last,ac,be,rfl,rfl⟩ := tree.split ne
  have ab : Disjoint A B := apart.mono subset_union_left subset_union_left
  have ce : Disjoint C E := apart.mono subset_union_right subset_union_right
  have disj : Disjoint (A ∪ B) (C ∪ E) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ac,?_⟩,
      disjoint_union_right.mpr ⟨?_,be⟩⟩
    · exact apart.mono subset_union_left subset_union_right
    exact apart.symm.mono subset_union_left subset_union_right
  obtain ⟨g,paths⟩ := first.routes D ab
  obtain ⟨h,paths'⟩ := last.routes D ce
  have ar := first.roots_subset (mem_singleton_self _)
  have cs := last.roots_subset (mem_singleton_self _)
  have eq : A ∪ C ∪ (B ∪ E) = A ∪ B ∪ (C ∪ E) := by
    ext v
    simp only [mem_union]
    tauto
  rw [eq]
  exact TwoTrees.incompatible (g := g) (h := h) D
    (fun x hx y hy => (paths x hx y hy).forget_chain)
    (fun x hx y hy => (paths' x hx y hy).forget_chain) subset_union_left
    subset_union_left disj ar cs ind fail

/-- The two-unit reduction retains a matching outside the region and
pays at most half the size of the region in tours. -/
theorem Exposure.two_drop {J : Finset V} (D : SemiTransitive G)
    (apart : Disjoint X S) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : J ⊆ X) (three : J.card = 3)
    (no : ¬Exposes G X S J) (fail : ¬Admissible D.costs J) :
    ∃ Y U : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧ Y.card = U.card + 2 ∧
      EvenCovered D (Y ∪ U) := by
  obtain ⟨Y,U,R,jy,rem,size,n,tree⟩ := Exposure.two hall d sub three no
  refine ⟨Y,U,jy,rem,size,tree.two_trees D n (apart.mono rem.letters rem.labels)
    (fun x hx y hy => ind x (rem.letters hx) y (rem.letters hy)) ?_⟩
  rintro ⟨g,h⟩
  exact fail ⟨g,fun x hx y hy => h x (jy hx) y (jy hy)⟩

end
end KitaevTours.Surplus
