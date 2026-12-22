import Conjectures.KitaevSurplus

/-!
# Growing an alternating forest in the surplus reduction

The roots are the unmatched vertices on the independent side. A growth
step uses one new label to connect an old vertex to the label's partner.
Strict Hall guarantees a step until all labels have been used.
-/

namespace KitaevTours.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {R A B X S : Finset V} {x y s : V}

/-- A forest on A grown from roots R using the labels in B. -/
inductive Grown (G : SimpleGraph V) (R : Finset V) : Finset V → Finset V → Prop
  | roots : Grown G R R ∅
  | branch {A B : Finset V} {x y s : V} (prev : Grown G R A B)
      (old : x ∈ A) (fresh : y ∉ A) (unused : s ∉ B)
      (left : G.Adj x s) (right : G.Adj s y) :
      Grown G R (insert y A) (insert s B)

theorem Grown.size (h : Grown G R A B) : A.card = R.card + B.card := by
  induction h with
  | roots => simp
  | branch _ _ hy hs _ _ ih =>
    rw [card_insert_of_notMem hy,card_insert_of_notMem hs,ih,Nat.add_assoc]

/-- A nonempty set of unused labels must have a neighbor already reached. -/
private theorem bridge
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    (a : A ⊆ X) (b : B ⊆ S) (size : X.card + B.card = A.card + S.card)
    (ne : (S \ B).Nonempty) :
    ∃ s ∈ S \ B, ∃ x ∈ A, G.Adj x s := by
  by_contra fail
  have sub : neighborsIn G X (S \ B) ⊆ X \ A := by
    intro x hx
    obtain ⟨hx,s,hs,e⟩ := mem_within.mp hx
    exact mem_sdiff.mpr ⟨hx,fun xa => fail ⟨s,hs,x,xa,e.symm⟩⟩
  have h := (strict _ sdiff_subset ne).trans_le (card_le_card sub)
  rw [card_sdiff_of_subset b,card_sdiff_of_subset a] at h
  omega

private theorem grow {A B : Finset V}
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    {f : S → V} (inj : Function.Injective f) (edges : ∀ t, f t ∈ X ∧ G.Adj t.val (f t))
    (start : Grown G R A B) (a : A ⊆ X) (b : B ⊆ S)
    (size : X.card + B.card = A.card + S.card)
    (fresh : ∀ t : S, t.val ∉ B → f t ∉ A) :
    Grown G R X S := by
  by_cases ne : (S \ B).Nonempty
  · obtain ⟨s,hs,x,hx,e⟩ := bridge strict a b size ne
    obtain ⟨inS,outB⟩ := mem_sdiff.mp hs
    let t : S := ⟨s,inS⟩
    have outA := fresh t outB
    have step := start.branch hx outA outB e (edges t).2
    refine grow strict inj edges step (insert_subset (edges t).1 a)
      (insert_subset inS b) ?_ ?_
    · rw [card_insert_of_notMem outA,card_insert_of_notMem outB]
      omega
    intro u hu hy
    rcases mem_insert.mp hy with h|h
    · exact hu (mem_insert.mpr (.inl (congrArg Subtype.val (inj h))))
    exact fresh u (fun h' => hu (mem_insert_of_mem h')) h
  have eq : B = S := Subset.antisymm b fun u hu => by
    by_contra hn
    exact ne ⟨u,mem_sdiff.mpr ⟨hu,hn⟩⟩
  subst B
  have eq' : A = X := eq_of_subset_of_card_le a (by omega)
  rwa [eq'] at start
termination_by S.card - B.card
decreasing_by
  rw [card_insert_of_notMem outB]
  have hcard := card_le_card (insert_subset inS b)
  rw [card_insert_of_notMem outB] at hcard
  omega

/-- The forest exists for every matching that saturates S. Its roots
are exactly the vertices omitted by that matching. -/
theorem forest_of_matching
    (strict : ∀ U ⊆ S, U.Nonempty → U.card < (neighborsIn G X U).card)
    {f : S → V} (inj : Function.Injective f) (edges : ∀ t, f t ∈ X ∧ G.Adj t.val (f t)) :
    Grown G (X \ univ.image f) X S := by
  have sub : univ.image f ⊆ X := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact (edges t).1
  refine grow strict inj edges .roots sdiff_subset (empty_subset _) ?_ ?_
  · have h := card_le_card sub
    rw [card_sdiff_of_subset sub,card_empty,card_image_of_injective _ inj,
      card_univ,Fintype.card_coe]
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
    omega
  exact fun t _ h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ t))

variable [Fintype V]

theorem Optimum.forest (h : Optimum G X) :
    ∃ R, Grown G R X (neighbors G X) ∧ X.card = R.card + (neighbors G X).card := by
  obtain ⟨_,inj,edges⟩ := h.matching
  have h' := forest_of_matching h.strict_hall inj edges
  exact ⟨_,h',h'.size⟩

theorem Optimum.tree (h : Optimum G X) (one : X.card = (neighbors G X).card + 1) :
    ∃ r, Grown G {r} X (neighbors G X) := by
  obtain ⟨R,t,size⟩ := h.forest
  obtain ⟨r,hr⟩ := card_eq_one.mp (show R.card = 1 by omega)
  exact ⟨r,hr ▸ t⟩

omit [Fintype V]

variable {D : Costs V} {a : V} {d : ℤ}

/-- A path with 2k+1 vertices and cost k+d before the closing step.
The remaining vertices can be paired along graph edges. -/
def Route (G : SimpleGraph V) (D : Costs V) (A : Finset V) (x y : V) (d : ℤ) : Prop :=
  ∃ (vs : List V) (k : ℕ), (x :: vs).Nodup ∧ (x :: vs).toFinset ⊆ A ∧
    y ∈ x :: vs ∧ (x = y → vs = []) ∧ vs.length = 2*k ∧
    (∀ z, G.Adj y z → List.IsChain G.Adj ((x :: vs) ++ [z])) ∧
    (∀ z, (D.cost x z vs : ℤ) = k + d + D.c z y) ∧
    ∃ f, MatchingOn G (A \ (x :: vs).toFinset) f

namespace Route

private theorem single (hx : x ∈ A) (rest : ∃ f, MatchingOn G (A \ {x}) f) :
    Route G D A x x 0 := by
  refine ⟨[],0,by simp,by simp [hx],by simp,fun _ => rfl,rfl,?_,?_,by simpa using rest⟩
  · intro z e
    exact List.isChain_cons_cons.mpr ⟨e,.singleton _⟩
  intro z
  simp [Costs.cost]

private theorem off_path (h : Route G D A x a d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj s y) :
    Route G D (insert y (insert s A)) x a d := by
  obtain ⟨vs,k,hn,sub,ha,hx,len,path,price,rest⟩ := h
  refine ⟨vs,k,hn,sub.trans ((subset_insert _ _).trans (subset_insert _ _)),ha,hx,
    len,path,price,?_⟩
  have hd : Disjoint ({s,y} : Finset V) (A \ (x :: vs).toFinset) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hvA := (mem_sdiff.mp hv').1
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hs hvA
    exact hy hvA
  have eq : insert y (insert s A) \ (x :: vs).toFinset =
      {s,y} ∪ (A \ (x :: vs).toFinset) := by
    ext v
    have h := @sub v
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    grind
  rw [eq]
  exact MatchingOn.join hd (MatchingOn.pair e) rest

private theorem new_single (h : Route G D A a a d) (ha : a ∈ A)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) y y 0 := by
  obtain ⟨vs,_,_,_,_,hx,_,_,_,rest⟩ := h
  simp only [hx rfl,List.toFinset_cons,List.toFinset_nil,LawfulSingleton.insert_empty_eq] at rest
  have hd : Disjoint ({a,s} : Finset V) (A \ {a}) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact (mem_sdiff.mp hv').2 (mem_singleton_self _)
    exact hs (mem_sdiff.mp hv').1
  have eq : insert y (insert s A) \ {y} = {a,s} ∪ (A \ {a}) := by
    have ne := e'.ne
    ext v
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    grind
  apply single (mem_insert_self _ _)
  rw [eq]
  exact MatchingOn.join hd (MatchingOn.pair e) rest

private theorem remainder (A P : Finset V) (hs : s ∉ A) (hy : y ∉ A) :
    insert y (insert s A) \ insert y (insert s P) = A \ P := by
  ext v
  simp only [mem_sdiff,mem_insert]
  grind

omit [DecidableEq V] in
private theorem cost_append (D : Costs V) (x s y z : V) (vs : List V) :
    D.cost x z (vs ++ [s,y]) = D.cost x s vs + D.c y s + D.c z y := by
  induction vs generalizing x with
  | nil => simp [Costs.cost,add_assoc]
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem extend (h : Route G D A x a d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) x y (d + D.c s a + D.c y s - 1) := by
  obtain ⟨vs,k,hn,sub,_,_,len,path,price,rest⟩ := h
  have fresh (v) (hv : v ∉ A) : v ∉ x :: vs :=
    fun he => hv (sub (List.mem_toFinset.mpr he))
  have eq : (x :: (vs ++ [s,y])).toFinset = insert y (insert s (x :: vs).toFinset) := by
    ext v
    simp [or_left_comm]
  refine ⟨vs ++ [s,y],k+1,?_,?_,by simp,?_,?_,?_,?_,?_⟩
  · change ((x :: vs) ++ [s,y]).Nodup
    refine List.nodup_append'.mpr ⟨hn,by simp [e'.ne],?_⟩
    intro v hv hv'
    rcases List.mem_cons.mp hv' with rfl|hv'
    · exact fresh _ hs hv
    exact fresh _ hy ((List.mem_singleton.mp hv') ▸ hv)
  · rw [eq]
    exact insert_subset_insert _ (insert_subset_insert _ sub)
  · intro he
    exact (hy (he ▸ sub (List.mem_toFinset.mpr List.mem_cons_self))).elim
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · intro z ez
    change List.IsChain G.Adj (((x :: vs) ++ [s,y]) ++ [z])
    rw [List.append_assoc]
    exact List.isChain_append_cons_cons.mpr
      ⟨path _ e,e',List.isChain_cons_cons.mpr ⟨ez,.singleton _⟩⟩
  · intro z
    rw [cost_append]
    have h := price s
    omega
  rw [eq]
  rw [remainder _ _ hs hy]
  exact rest

private theorem prepend (h : Route G D A a x d)
    (hs : s ∉ A) (hy : y ∉ A) (e : G.Adj a s) (e' : G.Adj s y) :
    Route G D (insert y (insert s A)) y x (d + D.c s y + D.c a s - 1) := by
  obtain ⟨vs,k,hn,sub,hx,_,len,path,price,rest⟩ := h
  have fresh (v) (hv : v ∉ A) : v ∉ a :: vs :=
    fun he => hv (sub (List.mem_toFinset.mpr he))
  refine ⟨s :: a :: vs,k+1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun he => (List.mem_cons.mp he).elim e'.ne.symm (fresh _ hy),
      List.nodup_cons.mpr ⟨fresh _ hs,hn⟩⟩
  · rw [List.toFinset_cons,List.toFinset_cons]
    exact insert_subset_insert _ (insert_subset_insert _ sub)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  · exact fun he => (hy (he.symm ▸ sub (List.mem_toFinset.mpr hx))).elim
  · simp only [List.length_cons]
    omega
  · intro z ez
    exact List.isChain_cons_cons.mpr
      ⟨e'.symm,List.isChain_cons_cons.mpr ⟨e.symm,path _ ez⟩⟩
  · intro z
    simp only [Costs.cost]
    have h := price z
    omega
  rw [List.toFinset_cons,List.toFinset_cons]
  rw [remainder _ _ hs hy]
  exact rest

end Route

/-- Give the root potential zero and determine each new potential from
the two graph edges of the branch. This simultaneously constructs the
path and a matching off it for every ordered pair of tree vertices. -/
theorem Grown.routes {r : V} (D : SemiTransitive G)
    (h : Grown G {r} X S) (disj : Disjoint X S) :
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, Route G D.costs (X ∪ S) x y (g x - g y) := by
  induction h with
  | roots =>
    refine ⟨fun _ => 0,?_⟩
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy,sub_self,union_empty]
    exact Route.single (mem_singleton_self _) ⟨id,by simp [MatchingOn]⟩
  | @branch A B a y s _ ha hy hs left right ih =>
    have sep : Disjoint A B := disj.mono (subset_insert _ _) (subset_insert _ _)
    have sy : y ∉ A ∪ B := fun h => (mem_union.mp h).elim hy
      (fun h' => disjoint_left.mp disj (mem_insert_self _ _) (mem_insert_of_mem h'))
    have ss : s ∉ A ∪ B := fun h => (mem_union.mp h).elim
      (fun h' => disjoint_right.mp disj (mem_insert_self _ _) (mem_insert_of_mem h')) hs
    obtain ⟨g,paths⟩ := ih sep
    let g' (v) := if v = y then g a + 1 - D.costs.c s a - D.costs.c y s else g v
    have old (x) (h : x ∈ A) : g' x = g x :=
      ite_eq_right (show x ≠ y from fun e => hy (e ▸ h))
    have new : g' y = g a + 1 - D.costs.c s a - D.costs.c y s := ite_eq_left rfl
    have seteq : insert y A ∪ insert s B = insert y (insert s (A ∪ B)) := by
      ext v
      simp only [mem_union,mem_insert]
      tauto
    rw [seteq]
    refine ⟨g',?_⟩
    intro u hu0 v hv0
    rcases mem_insert.mp hu0 with rfl|hu
    · rcases mem_insert.mp hv0 with rfl|hv
      · rw [sub_self]
        exact (paths a ha a ha).new_single (mem_union_left _ ha) ss sy left right
      have he := (D.pair_iff a s left.ne).mpr left
      have he' := (D.pair_iff s _ right.ne).mpr right
      rw [new,old _ hv]
      have step := (paths a ha v hv).prepend ss sy left right
      convert step using 1
      omega
    rcases mem_insert.mp hv0 with rfl|hv
    · rw [old _ hu,new]
      have step := (paths u hu a ha).extend ss sy left right
      convert step using 1
      omega
    rw [old _ hu,old _ hv]
    exact (paths u hu v hv).off_path ss sy right

/-- Either a path closes to a good odd tour, leaving a matching, or
the potentials normalize all mutual costs on X to one. -/
theorem Grown.outcomes {r : V} (D : SemiTransitive G)
    (h : Grown G {r} X S) (disj : Disjoint X S)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) :
    (∃ (T : Tour V) (k : ℕ), Tour.Good D.costs T k ∧ T.nodes.toFinset ⊆ X ∪ S ∧
      ∃ f, MatchingOn G ((X ∪ S) \ T.nodes.toFinset) f) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  obtain ⟨g,paths⟩ := h.routes D disj
  by_cases cheap : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (D.costs.c x y : ℤ) ≤ g y - g x
  · obtain ⟨x,hx,y,hy,ne,low⟩ := cheap
    obtain ⟨vs,k,hn,sub,last,_,len,_,price,rest⟩ := paths x hx y hy
    have hp : 0 < k := by
      by_contra! hk
      have he := List.length_eq_zero_iff.mp (show vs.length = 0 by omega)
      rw [he] at last
      exact ne (List.mem_singleton.mp last).symm
    refine .inl ⟨⟨x,vs⟩,k,⟨hn,?_,hp,?_⟩,sub,rest⟩
    · change (x :: vs).length = 2*k+1
      rw [List.length_cons,len]
    change D.costs.cost x x vs ≤ k
    have p := price x
    omega
  refine .inr ⟨g,?_⟩
  intro x hx y hy ne
  have hxy : g y - g x < (D.costs.c x y : ℤ) :=
    lt_of_not_ge fun he => cheap ⟨x,hx,y,hy,ne,he⟩
  have hyx : g x - g y < (D.costs.c y x : ℤ) :=
    lt_of_not_ge fun he => cheap ⟨y,hy,x,hx,ne.symm,he⟩
  have eq : D.costs.c x y + D.costs.c y x = 2 :=
    (D.costs.pair x y ne).resolve_left (fun he => ind x hx y hy ((D.pair_iff x y ne).mp he))
  omega

theorem Optimum.one [Fintype V] (D : SemiTransitive G)
    (h : Optimum G X) (one : X.card = (neighbors G X).card + 1) :
    (∃ (T : Tour V) (k : ℕ), Tour.Good D.costs T k ∧ T.nodes.toFinset ⊆ X ∪ neighbors G X ∧
      ∃ f, MatchingOn G ((X ∪ neighbors G X) \ T.nodes.toFinset) f) ∨
    ∃ g : V → ℤ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y := by
  obtain ⟨_,tree⟩ := h.tree one
  exact tree.outcomes D h.disjoint h.independent

end
end KitaevTours.Surplus
