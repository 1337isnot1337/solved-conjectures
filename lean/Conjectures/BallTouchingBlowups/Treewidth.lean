import Conjectures.BallTouchingBlowups.Class
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Treewidth

* `ApexForest.treewidthLE_two`: an apex-forest has treewidth at most two.
* `exists_bag_of_tree`: if every bag of a tree-decomposition is avoided by a connected set, then two of
  these sets are disjoint.
-/

namespace BallTouchingBlowups

open scoped Classical

/-- The sets `β t` are the bags of a tree-decomposition of `H` with the tree `T`. -/
structure IsTreeDecomposition {V ι : Type*} (H : SimpleGraph V) (T : SimpleGraph ι)
    (β : ι → Finset V) : Prop where
  isTree : T.IsTree
  cover : ∀ v, ∃ t, v ∈ β t
  edge : ∀ u v, H.Adj u v → ∃ t, u ∈ β t ∧ v ∈ β t
  conn : ∀ v, (T.induce {t | v ∈ β t}).Preconnected

/-- The treewidth of `H` is at most `w`: there is a tree-decomposition of `H` with a finite tree and with
bags of at most `w + 1` vertices. -/
def TreewidthLE {V : Type*} (H : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (β : ι → Finset V),
    IsTreeDecomposition H T β ∧ ∀ t, (β t).card ≤ w + 1

section Tree

variable {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
include hT

lemma path_eq {x y : ι} {p q : T.Walk x y} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)

omit hT in
lemma dist_add_le {x y z : ι} (p : T.Walk x y) (hz : z ∈ p.support) :
    T.dist x z + T.dist z y ≤ p.length := by
  have h := congrArg SimpleGraph.Walk.length (p.take_spec hz)
  rw [SimpleGraph.Walk.length_append] at h
  have h1 := SimpleGraph.dist_le (p.takeUntil z hz)
  have h2 := SimpleGraph.dist_le (p.dropUntil z hz)
  omega

/-- The distances of adjacent nodes from a node differ by one. -/
lemma dist_cases {t t' : ι} (h : T.Adj t t') (s : ι) :
    T.dist t s = T.dist t' s + 1 ∨ T.dist t' s = T.dist t s + 1 := by
  have h1 := hT.connected.dist_triangle (u := t) (v := t') (w := s)
  have h2 := hT.connected.dist_triangle (u := t') (v := t) (w := s)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h2
  by_contra hne
  have he : T.dist t s = T.dist t' s := by omega
  obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist t s
  obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist t' s
  have h3 : t' ∉ p.support := fun h3 => by
    have h4 := dist_add_le p h3
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h4
    omega
  have h4 := congrArg SimpleGraph.Walk.length (path_eq hT hq (hp.cons (h := h.symm) h3))
  rw [SimpleGraph.Walk.length_cons] at h4
  omega

/-- The next node on the way from `t` to `s`. -/
lemma exists_next {t s : ι} (h : t ≠ s) : ∃ t', T.Adj t t' ∧ T.dist t s = T.dist t' s + 1 := by
  obtain ⟨p, -, hp⟩ := hT.connected.exists_path_of_dist t s
  cases p with
  | nil => exact absurd rfl h
  | cons h1 q =>
    refine ⟨_, h1, (dist_cases hT h1 s).resolve_right fun h2 => ?_⟩
    have h3 := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

lemma next_unique {t u v s : ι} (hu : T.Adj t u) (hv : T.Adj t v)
    (hu2 : T.dist t s = T.dist u s + 1) (hv2 : T.dist t s = T.dist v s + 1) : u = v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u s
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist v s
  have h1 := path_eq hT
    ((SimpleGraph.Walk.cons hu p).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_cons]; omega))
    ((SimpleGraph.Walk.cons hv q).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_cons]; omega))
  injection h1

/-- If a walk does not visit `t`, then it stays on one side of every edge at `t`. -/
lemma side_step {t t' s s' : ι} (h : T.Adj t t') (hs : T.Adj s s') (hne : s' ≠ t)
    (h1 : T.dist t s = T.dist t' s + 1) : T.dist t s' = T.dist t' s' + 1 := by
  refine (dist_cases hT h s').resolve_right fun h2 => ?_
  have h3 := dist_cases hT hs t
  have h4 := dist_cases hT hs t'
  rw [T.dist_comm (u := s), T.dist_comm (u := s')] at h3 h4
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist t' s
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist t s'
  have h5 := path_eq hT ((p.concat hs).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_concat]; omega))
    ((SimpleGraph.Walk.cons h.symm q).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_cons]; omega))
  have h6 : t ∈ (p.concat hs).support := by
    rw [h5, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ q.start_mem_support
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at h6
  have h7 := dist_add_le p (h6.resolve_right hne.symm)
  omega

/-- Let `T` be a finite tree and let the nodes `S v` form a connected subgraph for every vertex `v`, so
that `S u` and `S v` have a common node for adjacent `u` and `v`. If the vertex `p t` is not in the bag
of `t`, for every node `t`, then there are nodes `t` and `t'` such that no vertex can be reached
both from `p t` without the bag of `t` and from `p t'` without the bag of `t'`. -/
lemma exists_bag_of_tree [Finite ι] {V : Type*} {G : SimpleGraph V} {S : V → Set ι}
    (hS : ∀ v, (S v).Nonempty) (hc : ∀ v, (T.induce (S v)).Preconnected)
    (hG : ∀ u v, G.Adj u v → (S u ∩ S v).Nonempty) (p : ι → V) (hp : ∀ t, t ∉ S (p t)) :
    ∃ t t', ∀ v, ¬ (Relation.ReflTransGen (fun a b => G.Adj a b ∧ t ∉ S b) (p t) v ∧
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ t' ∉ S b) (p t') v) := by
  -- every node points to the side of its connected set
  have key : ∀ t, ∃ t', T.Adj t t' ∧ ∀ v,
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ t ∉ S b) (p t) v →
      ∀ s ∈ S v, T.dist t s = T.dist t' s + 1 := by
    intro t
    obtain ⟨s₀, hs₀⟩ := hS (p t)
    obtain ⟨t', ht, ht'⟩ := exists_next hT (t := t) (s := s₀) fun h => hp t (h ▸ hs₀)
    have hside : ∀ v, t ∉ S v → ∀ s ∈ S v, T.dist t s = T.dist t' s + 1 →
        ∀ s' ∈ S v, T.dist t s' = T.dist t' s' + 1 := by
      intro v hv s hs h1 s' hs'
      obtain ⟨W⟩ := hc v ⟨s, hs⟩ ⟨s', hs'⟩
      have : ∀ (x y : S v) (_ : (T.induce (S v)).Walk x y),
          T.dist t x = T.dist t' x + 1 → T.dist t y = T.dist t' y + 1 := by
        intro x y W
        induction W with
        | nil => exact id
        | @cons x y _ h _ ih =>
          exact fun h2 => ih (side_step hT ht h (fun h3 => hv (h3 ▸ y.2)) h2)
      exact this _ _ W h1
    refine ⟨t', ht, fun v hv => ?_⟩
    induction hv with
    | refl => exact hside _ (hp t) s₀ hs₀ ht'
    | tail _ h ih =>
      obtain ⟨s, hs, hs'⟩ := hG _ _ h.1
      exact hside _ h.2 s hs' (ih s hs)
  choose g hg hg2 using key
  have : ∃ t t', t ≠ t' ∧ s(t, g t) = s(t', g t') := by
    by_contra hinj
    have hinj : ∀ t t', s(t, g t) = s(t', g t') → t = t' := fun t t' h => by
      by_contra h2
      exact hinj ⟨t, t', h2, h⟩
    have h1 := Nat.card_le_card_of_injective (fun t => (⟨s(t, g t), hg t⟩ : T.edgeSet))
      fun t t' h => hinj t t' (congrArg Subtype.val h)
    have h2 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
    exact absurd (h2.trans_le h1) (Nat.not_succ_le_self _)
  obtain ⟨t, t', hne, h⟩ := this
  refine ⟨t, t', fun v hv => ?_⟩
  rcases Sym2.eq_iff.1 h with h1 | ⟨h1, h2⟩
  · exact hne h1.1
  · obtain ⟨s, hs⟩ := hS v
    have h3 := hg2 t v hv.1 s hs
    have h4 := hg2 t' v hv.2 s hs
    rw [h2] at h3
    rw [← h1] at h4
    omega

end Tree

lemma preconnected_of_forall {ι : Type*} {T : SimpleGraph ι} (hT : T.Preconnected) {S : Set ι}
    (hS : ∀ t, t ∈ S) : (T.induce S).Preconnected := by
  have h1 : ∀ x y (_ : T.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
      (T.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y W
    induction W with
    | nil => exact fun _ _ => .rfl
    | @cons x y _ h _ ih =>
      intro hx hy
      have h2 : (T.induce S).Adj ⟨x, hx⟩ ⟨y, hS y⟩ := h
      exact h2.reachable.trans (ih _ hy)
  intro x y
  obtain ⟨W⟩ := hT x.1 y.1
  exact h1 _ _ W x.2 y.2

lemma preconnected_of_star {ι : Type*} {T : SimpleGraph ι} {S : Set ι} {c : ι} (hc : c ∈ S)
    (hS : ∀ t ∈ S, t = c ∨ T.Adj t c) : (T.induce S).Preconnected := by
  have h1 : ∀ x : S, (T.induce S).Reachable x ⟨c, hc⟩ := by
    rintro ⟨x, hx⟩
    rcases hS x hx with rfl | h
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (G := T.induce S) h
  exact fun x y => (h1 x).trans (h1 y).symm

/-- An apex-forest has treewidth at most two. -/
theorem ApexForest.treewidthLE_two {q : ℕ} {H : SimpleGraph (Fin q)} (h : ApexForest H) :
    TreewidthLE H 2 := by
  obtain ⟨a, ha⟩ := h
  rcases isEmpty_or_nonempty {i : Fin q | i ≠ a} with he | hne
  · have h1 : ∀ i, i = a := fun i => by
      by_contra h
      exact he.false ⟨i, h⟩
    refine ⟨Unit, inferInstance, ⊥, fun _ => {a}, ⟨⟨?_, SimpleGraph.isAcyclic_bot⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact { preconnected := fun x y => .rfl, nonempty := ⟨()⟩ }
    · exact fun v => ⟨(), Finset.mem_singleton.2 (h1 v)⟩
    · exact fun u v _ => ⟨(), Finset.mem_singleton.2 (h1 u), Finset.mem_singleton.2 (h1 v)⟩
    · exact fun v x y => by rw [Subsingleton.elim x y]
    · simp
  obtain ⟨T, hle, hT⟩ := SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic le_top ha
  have hT : T.IsTree := (SimpleGraph.connected_top.maximal_le_isAcyclic_iff_isTree le_top).1 hT
  obtain ⟨r⟩ := hne
  have hg : ∀ t, ∃ t', (t = r → t' = r) ∧
      (t ≠ r → T.Adj t t' ∧ T.dist t r = T.dist t' r + 1) := by
    intro t
    by_cases h : t = r
    · exact ⟨r, fun _ => rfl, fun h2 => absurd h h2⟩
    · obtain ⟨t', h1⟩ := exists_next hT h
      exact ⟨t', fun h2 => absurd h2 h, fun _ => h1⟩
  choose g hg1 hg2 using hg
  have hmem : ∀ (t : {i : Fin q | i ≠ a}) (v : Fin q),
      v ∈ ({a, t.1, (g t).1} : Finset (Fin q)) ↔ v = a ∨ v = t.1 ∨ v = (g t).1 := by simp
  have hadj : ∀ u v, T.Adj u v → T.dist u r = T.dist v r + 1 → g u = v := by
    intro u v huv h
    have hu : u ≠ r := fun h2 => by
      rw [h2, SimpleGraph.dist_self] at h; omega
    exact next_unique hT (hg2 u hu).1 huv (hg2 u hu).2 h
  refine ⟨_, inferInstance, T, fun t => {a, t.1, (g t).1}, ⟨hT, fun v => ?_, fun u v huv => ?_,
    fun v => ?_⟩, fun t => Finset.card_le_three⟩
  · by_cases hv : v = a
    · exact ⟨r, (hmem _ _).2 (.inl hv)⟩
    · exact ⟨⟨v, hv⟩, (hmem _ _).2 (.inr (.inl rfl))⟩
  · by_cases hu : u = a
    · by_cases hv : v = a
      · exact absurd (hu.trans hv.symm) huv.ne
      · exact ⟨⟨v, hv⟩, (hmem _ _).2 (.inl hu), (hmem _ _).2 (.inr (.inl rfl))⟩
    by_cases hv : v = a
    · exact ⟨⟨u, hu⟩, (hmem _ _).2 (.inr (.inl rfl)), (hmem _ _).2 (.inl hv)⟩
    have h1 : T.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hle huv
    rcases dist_cases hT h1 r with h2 | h2
    · refine ⟨⟨u, hu⟩, (hmem _ _).2 (.inr (.inl rfl)), (hmem _ _).2 (.inr (.inr ?_))⟩
      rw [hadj _ _ h1 h2]
    · refine ⟨⟨v, hv⟩, (hmem _ _).2 (.inr (.inr ?_)), (hmem _ _).2 (.inr (.inl rfl))⟩
      rw [hadj _ _ h1.symm h2]
  · by_cases hv : v = a
    · exact preconnected_of_forall hT.connected.preconnected fun t => (hmem _ _).2 (.inl hv)
    · refine preconnected_of_star (c := ⟨v, hv⟩) ((hmem _ _).2 (.inr (.inl rfl))) fun x hx => ?_
      rcases ((hmem _ _).1 hx).resolve_left hv with h | h
      · exact .inl (Subtype.ext h.symm)
      · have h2 : g x = ⟨v, hv⟩ := Subtype.ext h.symm
        by_cases hr : x = r
        · exact .inl ((hr.trans (hg1 x hr).symm).trans h2)
        · exact .inr (h2 ▸ (hg2 x hr).1)

end BallTouchingBlowups
