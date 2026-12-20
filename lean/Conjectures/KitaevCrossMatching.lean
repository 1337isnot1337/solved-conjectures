import Conjectures.KitaevForest

/-!
# The residual matching of a tree path

Pair the vertices in the even tail of the path. The resulting matching,
together with the one outside the path, covers the tree except for its
starting letter. The two sides now have equal size, so if either side
is independent every matching edge meets that side.
-/

namespace KitaevTours.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {F : Costs V}
    {A B X S P Q R : Finset V} {f g : V → V} {r x y : V}

/-- Keep the edges incident to the designated independent letters. -/
def crossing (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ X ∨ y ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem crossing_le : crossing G X ≤ G := fun _ _ h => h.1

theorem crossing_mono (sub : X ⊆ S) : crossing G X ≤ crossing G S :=
  fun _ _ h => ⟨h.1,h.2.imp (fun hx => sub hx) (fun hx => sub hx)⟩

variable [DecidableEq V]

omit [DecidableEq V] in
theorem matching_mono {H : SimpleGraph V} (sub : G ≤ H) (m : MatchingOn G P f) :
    MatchingOn H P f := by
  intro v hv
  obtain ⟨a,b,c⟩ := m v hv
  exact ⟨a,b,sub c⟩

/-- An independent half of a matched set meets every matched pair. -/
theorem balanced_matching (m : MatchingOn G R f)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) (ax : A ⊆ X) (ar : A ⊆ R)
    (size : R.card ≤ 2*A.card) : MatchingOn (crossing G X) R f := by
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    exact (m x (ar hx)).2.1.symm.trans ((congrArg f eq).trans (m y (ar hy)).2.1)
  have sep : Disjoint A (A.image f) := by
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ind _ (ax hx) _ (ax hy) (m x (ar hx)).2.2
  have eq : A ∪ A.image f = R := by
    refine eq_of_subset_of_card_le (union_subset ar ?_) ?_
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (m x (ar hx)).1
    rw [card_union_of_disjoint sep,card_image_of_injOn inj]
    omega
  intro y hy
  obtain ⟨fy,inv,edge⟩ := m y hy
  refine ⟨fy,inv,edge,?_⟩
  rw [← eq] at hy
  rcases mem_union.mp hy with h|h
  · exact .inl (ax h)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [(m x (ar hx)).2.1]
  exact .inr (ax hx)

private theorem balanced_part (m : MatchingOn G P f) (n : MatchingOn G Q g)
    (hd : Disjoint P Q) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (ax : A ⊆ X) (ar : A ⊆ P ∪ Q) (size : (P ∪ Q).card ≤ 2*A.card) :
    MatchingOn (crossing G X) P f := by
  let h (v : V) := if v ∈ P then f v else g v
  have onP (v) (hv : v ∈ P) : h v = f v := ite_eq_left hv
  have onQ (v) (hv : v ∈ Q) : h v = g v := ite_eq_right (disjoint_right.mp hd hv)
  have both : MatchingOn G (P ∪ Q) h := by
    intro v hv
    rcases mem_union.mp hv with hp|hq
    · obtain ⟨a,b,c⟩ := m v hp
      rw [onP _ hp,onP _ a]
      exact ⟨mem_union_left _ a,b,c⟩
    obtain ⟨a,b,c⟩ := n v hq
    rw [onQ _ hq,onQ _ a]
    exact ⟨mem_union_right _ a,b,c⟩
  intro v hv
  refine ⟨(m v hv).1,(m v hv).2.1,?_⟩
  rw [← onP _ hv]
  exact (balanced_matching both ind ax ar size v (mem_union_left _ hv)).2.2

private theorem Grown.incident (tree : Grown G {r} A B) (hy : y ∈ A) :
    A = {y} ∨ ∃ z, G.Adj y z := by
  induction tree with
  | roots => exact .inl (by rw [mem_singleton.mp hy])
  | @branch A B a b t _ ha _ _ e f ih =>
    rcases mem_insert.mp hy with rfl|h
    · exact .inr ⟨t,f.symm⟩
    rcases ih h with eq|hit
    · rw [eq] at ha
      exact .inr ⟨t,mem_singleton.mp ha ▸ e⟩
    exact .inr hit

/-- The path data needed after growth, with a prescribed graph for
the residual matching and separate ambient costs. -/
def CrossRoute (H : SimpleGraph V) (F : Costs V) (P : Finset V) (x y : V) (d : ℤ) :=
  ∃ (vs : List V) (k : ℕ), (x :: vs).Nodup ∧ (x :: vs).toFinset ⊆ P ∧
    y ∈ x :: vs ∧ (x = y → vs = []) ∧ vs.length = 2*k ∧
    (∀ z, (F.cost x z vs : ℤ) = k + d + F.c z y) ∧
    ∃ f, MatchingOn H (P \ (x :: vs).toFinset) f

theorem Route.forget_chain {d : ℤ} (h : Route G F P x y d) : CrossRoute G F P x y d := by
  obtain ⟨vs,k,hn,sub,last,single,len,_,price,rest⟩ := h
  exact ⟨vs,k,hn,sub,last,single,len,price,rest⟩

theorem Grown.cross_routes (D : SemiTransitive G) (tree : Grown G {r} A B)
    (ab : Disjoint A B) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (side : A ⊆ X ∨ B ⊆ X) :
    ∃ g : V → ℤ, ∀ x ∈ A, ∀ y ∈ A,
      CrossRoute (crossing G X) D.costs (A ∪ B) x y (g x - g y) := by
  obtain ⟨g,paths⟩ := tree.routes D ab
  refine ⟨g,?_⟩
  intro x hx y hy
  obtain ⟨vs,k,hn,sub,last,single,len,path,price,f,rest⟩ := paths x hx y hy
  refine ⟨vs,k,hn,sub,last,single,len,price,f,?_⟩
  have chain : List.IsChain G.Adj vs := by
    rcases tree.incident hy with eq|⟨z,edge⟩
    · rw [eq] at hx
      rw [single (mem_singleton.mp hx)]
      exact .nil
    exact (path z edge).left_of_append.tail
  obtain ⟨m,tail⟩ := even_chain _ (List.nodup_cons.mp hn).2 chain ⟨k,by omega⟩
  let P := (A ∪ B) \ (x :: vs).toFinset
  have hd : Disjoint P vs.toFinset :=
    disjoint_left.mpr fun v hv h => (mem_sdiff.mp hv).2
      (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
  have eq : P ∪ vs.toFinset = A.erase x ∪ B := by
    have no : x ∉ vs.toFinset := fun h => (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp h)
    have xb : x ∉ B := disjoint_left.mp ab hx
    ext v
    by_cases e : v = x
    · simp [e,P,no,xb]
    have inside : v ∈ vs.toFinset → v ∈ A ∪ B := by
      intro h
      apply sub
      rw [List.toFinset_cons]
      exact mem_insert_of_mem h
    simp only [P,mem_union,mem_sdiff,List.toFinset_cons,mem_insert,mem_erase] at inside ⊢
    tauto
  have count : (A.erase x).card = B.card := by
    have := tree.size
    rw [card_singleton] at this
    rw [card_erase_of_mem hx]
    omega
  have size : (P ∪ vs.toFinset).card = 2*B.card := by
    rw [eq,card_union_of_disjoint (ab.mono_left (erase_subset _ _)),count]
    omega
  rcases side with ax|bx
  · exact balanced_part rest tail hd ind ((erase_subset _ _).trans ax)
      (by rw [eq]; exact subset_union_left) (by rw [size,count])
  exact balanced_part rest tail hd ind bx (by rw [eq]; exact subset_union_right) size.le

end
end KitaevTours.Surplus
