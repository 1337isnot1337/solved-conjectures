import Conjectures.KitaevTwoTrees

/-!
# Switching the endpoints of a tree label

Cut an edge whose label also meets the other tree. Either side of the
cut can be grafted onto that tree, using the same label. If both joins
and the original tree admitted potentials, normalizing them on neighbors
of the label would give potentials for the whole union.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {A B C E X S Y U : Finset V} {a b c r s t : V}

namespace Grown

private theorem cut (tree : Grown G {r} X S) (ht : t ∈ S) :
    ∃ u A B C E, Grown G {r} A B ∧ Grown G {u} C E ∧
      Disjoint A C ∧ Disjoint B E ∧ t ∉ B ∪ E ∧ X = A ∪ C ∧ S = insert t (B ∪ E) ∧
      (∃ a ∈ A, G.Adj a t) ∧ (∃ b ∈ C, G.Adj b t) := by
  induction tree with
  | roots => simp at ht
  | @branch X S x y l prev hx hy hl left right ih =>
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨y,X,S,{y},∅,prev,.roots,by simp [hy],by simp,by simpa,by simp,by simp,
        ⟨x,hx,left⟩,⟨y,mem_singleton_self _,right.symm⟩⟩
    obtain ⟨u,A,B,C,E,f,g,ac,be,nt,rfl,rfl,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := ih ht
    have fresh : y ∉ A ∧ y ∉ C := by simpa using hy
    have unused : l ≠ t ∧ l ∉ B ∧ l ∉ E := by simpa using hl
    rcases mem_union.mp hx with ax|cx
    · refine ⟨u,insert y A,insert l B,C,E,
        f.branch ax fresh.1 unused.2.1 left right,g,
        disjoint_insert_left.mpr ⟨fresh.2,ac⟩,disjoint_insert_left.mpr ⟨unused.2.2,be⟩,
        ?_,by rw [insert_union],?_,⟨a,mem_insert_of_mem ha,ea⟩,⟨b,hb,eb⟩⟩
      · rw [insert_union]
        exact fun h => (mem_insert.mp h).elim unused.1.symm nt
      rw [insert_union,insert_comm]
    refine ⟨u,A,B,insert y C,insert l E,f,
      g.branch cx fresh.2 unused.2.2 left right,
      disjoint_insert_right.mpr ⟨fresh.1,ac⟩,disjoint_insert_right.mpr ⟨unused.2.1,be⟩,
      ?_,?_,?_,⟨a,ha,ea⟩,⟨b,mem_insert_of_mem hb,eb⟩⟩
    · rw [← insert_union_comm,insert_union]
      exact fun h => (mem_insert.mp h).elim unused.1.symm nt
    · rw [← insert_union_comm,insert_union]
    rw [← insert_union_comm,insert_union,insert_comm]

private theorem graft (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ac : Disjoint A C) (be : Disjoint B E) (fresh : t ∉ B ∪ E)
    (ha : a ∈ A) (hc : c ∈ C) (left : G.Adj a t) (right : G.Adj c t) :
    Grown G {s} (A ∪ C) (insert t (B ∪ E)) := by
  induction first generalizing C E t a c with
  | roots =>
    rw [mem_singleton.mp ha] at left
    rw [singleton_union,empty_union]
    exact last.branch hc (disjoint_left.mp ac (mem_singleton_self _))
      (fun h => fresh (mem_union_right _ h)) right left.symm
  | @branch A B x y l _ hx hy hl e f ih =>
    obtain ⟨yc,ac'⟩ := disjoint_insert_left.mp ac
    obtain ⟨le,be'⟩ := disjoint_insert_left.mp be
    have nt : t ≠ l ∧ t ∉ B ∧ t ∉ E := by simpa using fresh
    rw [insert_union,insert_union,insert_comm]
    rcases mem_insert.mp ha with rfl|ha
    · have next := last.branch hc yc nt.2.2 right left.symm
      rw [← insert_union,insert_union_comm,← insert_union,insert_union_comm]
      exact ih next (disjoint_insert_right.mpr ⟨hy,ac'⟩)
        (disjoint_insert_right.mpr ⟨nt.2.1,be'⟩) (by simp [hl,nt.1.symm,le])
        hx (mem_insert_self _ _) e f.symm
    have joined := ih last ac' be' (by simp [nt]) ha hc left right
    exact joined.branch (mem_union_left _ hx) (by simp [hy,yc]) (by simp [nt.1.symm,hl,le]) e f

end Grown

namespace TwoTrees

private structure Anchored (D : SemiTransitive G) (t : V) (A : Finset V) (g : V → ℤ) : Prop where
  pot : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (D.costs.c y x : ℤ) = 1 + g x - g y
  fixed : ∀ x ∈ A, G.Adj x t → g x = D.costs.c t x

omit [DecidableEq V] in
private theorem anchored (pot : Admissible D.costs A) (ha : a ∈ A) (ea : G.Adj a t) :
    ∃ g, Anchored D t A g := by
  obtain ⟨f,hf⟩ := pot
  refine ⟨fun x => f x - f a + D.costs.c t a,?_,?_⟩
  · intro x hx y hy ne
    have := hf _ hx _ hy ne
    omega
  intro x hx ex
  by_cases ne : x = a
  · subst x
    omega
  have := (D.pair_iff x t ex.ne).mpr ex
  have := (D.pair_iff a t ea.ne).mpr ea
  have := D.costs.tri x t a
  have := D.costs.tri a t x
  have := hf x hx a ha ne
  have := hf a ha x hx (Ne.symm ne)
  omega

omit [DecidableEq V] in
private theorem Anchored.agree {f g : V → ℤ} (hf : Anchored D t A f)
    (hg : Anchored D t C g) (ha : a ∈ A) (hc : a ∈ C) (edge : G.Adj a t)
    (x : V) (hx : x ∈ A) (hy : x ∈ C) : f x = g x := by
  have := hf.fixed _ ha edge
  have := hg.fixed _ hc edge
  by_cases ne : x = a
  · subst x
    omega
  have := hf.pot _ hx _ ha ne
  have := hg.pot _ hy _ hc ne
  omega

private theorem combine (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (ea : G.Adj a t) (eb : G.Adj b t) (ec : G.Adj c t)
    (ab : Admissible D.costs (A ∪ B))
    (ac : Admissible D.costs (A ∪ C))
    (bc : Admissible D.costs (B ∪ C)) :
    Admissible D.costs (A ∪ B ∪ C) := by
  obtain ⟨f,hf⟩ := anchored ab (mem_union_left _ ha) ea
  obtain ⟨g,hg⟩ := anchored ac (mem_union_left _ ha) ea
  obtain ⟨h,hh⟩ := anchored bc (mem_union_left _ hb) eb
  let m (v : V) := if v ∈ A ∪ B then f v else g v
  have onAB (v) (hv : v ∈ A ∪ B) : m v = f v := ite_eq_left hv
  have onAC (v) (hv : v ∈ A ∪ C) : m v = g v := by
    by_cases h : v ∈ A ∪ B
    · rw [onAB _ h]
      exact hf.agree hg (mem_union_left _ ha) (mem_union_left _ ha) ea v h hv
    exact ite_eq_right h
  have onBC (v) (hv : v ∈ B ∪ C) : m v = h v := by
    by_cases he : v ∈ A ∪ B
    · rw [onAB _ he]
      exact hf.agree hh (mem_union_right _ hb) (mem_union_left _ hb) eb v he hv
    have sub : v ∈ A ∪ C := mem_union_right _ ((mem_union.mp hv).resolve_left
      (fun h => he (mem_union_right _ h)))
    rw [onAC _ sub]
    exact hg.agree hh (mem_union_right _ hc) (mem_union_right _ hc) ec v sub hv
  refine ⟨m,?_⟩
  intro x hx y hy ne
  have both : (x ∈ A ∪ B ∧ y ∈ A ∪ B) ∨ (x ∈ A ∪ C ∧ y ∈ A ∪ C) ∨
      (x ∈ B ∪ C ∧ y ∈ B ∪ C) := by
    simp only [mem_union] at hx hy ⊢
    tauto
  rcases both with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [onAB x h₁,onAB y h₂]
    exact hf.pot _ h₁ _ h₂ ne
  · rw [onAC x h₁,onAC y h₂]
    exact hg.pot _ h₁ _ h₂ ne
  rw [onBC x h₁,onBC y h₂]
  exact hh.pot _ h₁ _ h₂ ne


/-- One piece already has a good odd tour and a matching. The other
tree can be matched away from any one of its letters. -/
def Ready (D : SemiTransitive G) (X S : Finset V) : Prop :=
  ∃ r A B C E, Disjoint A C ∧ Disjoint B E ∧ X = A ∪ C ∧ S = B ∪ E ∧
    Covered (crossing G X) D.costs (A ∪ B) ∧ Grown G {r} C E

private theorem choose_left {J K : Finset V} {u : V}
    (first : Grown G {r} A B) (spare : Grown G {u} J K) (last : Grown G {s} C E)
    (apart : Disjoint (A ∪ J ∪ C) (insert t (B ∪ K) ∪ E))
    (ind : ∀ x ∈ A ∪ J ∪ C, ∀ y ∈ A ∪ J ∪ C, ¬G.Adj x y)
    (aj : Disjoint A J) (bk : Disjoint B K) (nt : t ∉ B ∪ K)
    (ac : Disjoint (A ∪ J) C) (be : Disjoint (insert t (B ∪ K)) E)
    (ha : a ∈ A) (hc : c ∈ C) (ea : G.Adj a t) (ec : G.Adj c t)
    (fail : ¬Admissible D.costs (A ∪ C)) :
    Ready D (A ∪ J ∪ C) (insert t (B ∪ K) ∪ E) := by
  obtain ⟨te,be'⟩ := disjoint_insert_left.mp be
  have tree := first.graft last (ac.mono_left subset_union_left)
    (be'.mono_left subset_union_left) (fun h => (mem_union.mp h).elim
      (fun hb => nt (mem_union_left _ hb)) te) ha hc ea ec
  have eq : A ∪ J ∪ C = A ∪ C ∪ J := by
    ext x
    simp only [mem_union]
    tauto
  have lab : insert t (B ∪ K) ∪ E = insert t (B ∪ E) ∪ K := by
    ext x
    simp only [mem_union,mem_insert]
    tauto
  rw [eq,lab] at apart
  rw [eq] at ind
  refine ⟨u,A ∪ C,insert t (B ∪ E),J,K,?_,?_,eq,lab,?_,spare⟩
  · exact disjoint_union_left.mpr ⟨aj,(ac.mono_left subset_union_right).symm⟩
  · exact disjoint_insert_left.mpr ⟨fun h => nt (mem_union_right _ h),
      disjoint_union_left.mpr ⟨bk,(be'.mono_left subset_union_right).symm⟩⟩
  rw [eq]
  exact (tree.cross_outcomes D (apart.mono subset_union_left subset_union_left)
    subset_union_left ind).resolve_right fail

/-- A label of the first tree meeting the second gives one good tour
with a matching in one component, possibly after switching a branch. -/
theorem switch (D : SemiTransitive G)
    (first : Grown G {r} X S) (last : Grown G {s} C E)
    (apart : Disjoint (X ∪ C) (S ∪ E))
    (ind : ∀ x ∈ X ∪ C, ∀ y ∈ X ∪ C, ¬G.Adj x y)
    (ac : Disjoint X C) (be : Disjoint S E)
    (fail : ¬Admissible D.costs (X ∪ C))
    (ht : t ∈ S) (hc : c ∈ C) (ec : G.Adj c t) :
    Ready D (X ∪ C) (S ∪ E) := by
  rcases first.cross_outcomes D (apart.mono subset_union_left subset_union_left)
      subset_union_left ind with good|pot
  · exact ⟨s,X,S,C,E,ac,be,rfl,rfl,good,last⟩
  obtain ⟨u,A,B,J,K,f,g,aj,bk,nt,rfl,rfl,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := first.cut ht
  by_cases h : Admissible D.costs (A ∪ C)
  · have bad : ¬Admissible D.costs (J ∪ C) := fun q =>
      fail (combine ha hb hc ea eb ec pot h q)
    rw [union_comm A J] at apart ind ac ⊢
    rw [union_comm B K] at apart be nt ⊢
    exact choose_left g f last apart ind aj.symm bk.symm nt ac be hb hc eb ec bad
  exact choose_left f g last apart ind aj bk nt ac be ha hc ea ec h

end TwoTrees
end
end KitaevTours.Surplus
