import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The main lemma on tree-decompositions

* `Rooted`: a tree-decomposition with a root, given by the parents of the nodes.
* `Rooted.exists_indep`: Lemma 1 of the written proof.
* `Rooted.main_lemma`: Lemma 2 of the written proof.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph NearestNeighbourProducts
open scoped Classical

universe u

/-- A rooted tree-decomposition. The tree is given by the parent and the depth of every node, and
`top u` is the node closest to the root among the nodes whose bags contain `u`. -/
structure Rooted {V : Type u} (H : SimpleGraph V) (ι : Type*) where
  /-- The root. -/
  root : ι
  /-- The parent of a node. The value at the root is irrelevant. -/
  par : ι → ι
  /-- The distance from the root. -/
  depth : ι → ℕ
  /-- The bags. -/
  bag : ι → Finset V
  /-- The highest node whose bag contains a given vertex. -/
  top : V → ι
  depth_par : ∀ b, b ≠ root → depth b = depth (par b) + 1
  top_mem : ∀ u, u ∈ bag (top u)
  up : ∀ u b, u ∈ bag b → b ≠ top u → b ≠ root ∧ u ∈ bag (par b)
  edge : ∀ u v, H.Adj u v → ∃ b, u ∈ bag b ∧ v ∈ bag b

/-- Every tree-decomposition can be rooted. -/
lemma exists_rooted {V : Type u} {H : SimpleGraph V} {ι : Type*} (D : TreeDecomposition H ι) :
    ∃ R : Rooted H ι, R.bag = D.bag := by
  obtain ⟨r⟩ := D.isTree.connected.nonempty
  have hT := D.isTree
  have hpar : ∀ b, ∃ c, b ≠ r → D.tree.dist r b = D.tree.dist r c + 1 ∧ D.tree.dist c b = 1 := by
    intro b
    by_cases hb : b = r
    · exact ⟨b, fun h => absurd hb h⟩
    · obtain ⟨p, -, hp⟩ := hT.connected.exists_path_of_dist b r
      cases p with
      | nil => exact absurd rfl hb
      | @cons _ c _ h q =>
        refine ⟨c, fun _ => ?_⟩
        have h1 := dist_le q
        have h2 : D.tree.dist c b = 1 := dist_eq_one_iff_adj.2 h.symm
        have h3 := hT.connected.dist_triangle (u := r) (v := c) (w := b)
        rw [Walk.length_cons] at hp
        have h4 : D.tree.dist b r = D.tree.dist r b := dist_comm
        have h5 : D.tree.dist c r = D.tree.dist r c := dist_comm
        exact ⟨by omega, h2⟩
  choose par hpar using hpar
  choose top htop htop' using fun u => exists_highest hT r (D.connected u)
  refine ⟨⟨r, par, D.tree.dist r, D.bag, top, fun b hb => (hpar b hb).1, htop, ?_, D.edge⟩, rfl⟩
  intro u b hu hb
  have h1 : D.tree.dist r (top u) + D.tree.dist (top u) b = D.tree.dist r b := htop' u b hu
  have h0 : D.tree.dist (top u) b ≠ 0 := fun h => hb (hT.connected.dist_eq_zero_iff.1 h).symm
  have hbr : b ≠ r := by
    rintro rfl
    rw [dist_self] at h1; omega
  obtain ⟨h2, h3⟩ := hpar b hbr
  refine ⟨hbr, mem_of_between hT (D.connected u) (htop u) hu ?_⟩
  -- the parent lies between the root and `b`, so it is comparable with `top u`
  have h4 : Above D.tree r (par b) b := by unfold Above; omega
  have h5 := above_chain hT h4 (htop' u b hu)
  have h6 := hT.connected.dist_triangle (u := top u) (v := par b) (w := b)
  rcases h5 with h5 | h5 <;> unfold Above at h5
  · have h7 : D.tree.dist (par b) (top u) = 0 := by omega
    rw [← hT.connected.dist_eq_zero_iff.1 h7, dist_self]; omega
  · omega

namespace Rooted

variable {V : Type u} {H : SimpleGraph V} {ι : Type*} (R : Rooted H ι)

/-- `a` is an ancestor of `b`, or `a = b`. -/
inductive Anc : ι → ι → Prop
  | refl (b) : Anc b b
  | step (a b) : b ≠ R.root → Anc a (R.par b) → Anc a b

variable {R}

lemma Anc.depth_le {a b : ι} (h : R.Anc a b) : R.depth a ≤ R.depth b := by
  induction h with
  | refl => exact le_rfl
  | step b hb _ ih => have := R.depth_par b hb; omega

lemma Anc.eq_of_depth {a b : ι} (h : R.Anc a b) (hd : R.depth b ≤ R.depth a) : a = b := by
  cases h with
  | refl => rfl
  | step _ hb h => have := h.depth_le; have := R.depth_par b hb; omega

lemma Anc.trans {a b c : ι} (h : R.Anc a b) (h' : R.Anc b c) : R.Anc a c := by
  induction h' with
  | refl => exact h
  | step c hc _ ih => exact .step _ _ hc ih

lemma Anc.to_par {a b : ι} (h : R.Anc a b) (hne : a ≠ b) : b ≠ R.root ∧ R.Anc a (R.par b) := by
  cases h with
  | refl => exact absurd rfl hne
  | step _ hb h => exact ⟨hb, h⟩

lemma Anc.chain {a b c : ι} (h : R.Anc a c) (h' : R.Anc b c) : R.Anc a b ∨ R.Anc b a := by
  induction h with
  | refl => exact Or.inr h'
  | step c hc h ih =>
    by_cases hb : b = c
    · subst hb; exact Or.inl (.step _ _ hc h)
    · exact ih (h'.to_par hb).2

lemma anc_of_mem {u : V} : ∀ {b : ι}, u ∈ R.bag b → R.Anc (R.top u) b := by
  suffices ∀ n b, R.depth b = n → u ∈ R.bag b → R.Anc (R.top u) b from fun {b} h => this _ b rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hn hb
    by_cases h : b = R.top u
    · subst h; exact .refl _
    · obtain ⟨h1, h2⟩ := R.up u b hb h
      have := R.depth_par b h1
      exact .step _ _ h1 (ih _ (by omega) _ rfl h2)

/-- The nodes whose bags contain `u` include the path from `top u` to each of them. -/
lemma mem_of_anc {u : V} {b c : ι} (hb : u ∈ R.bag b) (h1 : R.Anc (R.top u) c) (h2 : R.Anc c b) :
    u ∈ R.bag c := by
  induction h2 with
  | refl => exact hb
  | step b hbr h ih =>
    by_cases ht : b = R.top u
    · subst ht
      have := h.depth_le; have := h1.depth_le; have := R.depth_par _ hbr
      omega
    · exact ih (R.up u b hb ht).2

/-- Of two adjacent vertices, the one with the lower top node has this node in both subtrees. -/
lemma adj_cases {u v : V} (h : H.Adj u v) :
    (v ∈ R.bag (R.top u) ∧ R.Anc (R.top v) (R.top u)) ∨
      (u ∈ R.bag (R.top v) ∧ R.Anc (R.top u) (R.top v)) := by
  obtain ⟨b, hu, hv⟩ := R.edge u v h
  rcases (anc_of_mem hu).chain (anc_of_mem hv) with h | h
  · exact Or.inr ⟨mem_of_anc hu h (anc_of_mem hv), h⟩
  · exact Or.inl ⟨mem_of_anc hv h (anc_of_mem hu), h⟩

lemma Anc.exists_child {a b : ι} (h : R.Anc a b) (hne : a ≠ b) :
    ∃ c, c ≠ R.root ∧ R.par c = a ∧ R.Anc c b := by
  induction h with
  | refl => exact absurd rfl hne
  | step b hb _ ih =>
    by_cases h : a = R.par b
    · exact ⟨b, hb, h.symm, .refl _⟩
    · obtain ⟨c, h1, h2, h3⟩ := ih h
      exact ⟨c, h1, h2, .step _ _ hb h3⟩

lemma anc_par {b : ι} (hb : b ≠ R.root) : R.Anc (R.par b) b := .step _ _ hb (.refl _)

lemma root_anc : ∀ b : ι, R.Anc R.root b := by
  suffices ∀ n b, R.depth b = n → R.Anc R.root b from fun b => this _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hn
    by_cases h : b = R.root
    · subst h; exact .refl _
    · have := R.depth_par b h
      exact .step _ _ h (ih _ (by omega) _ rfl)

variable (R)

/-- Lemma 1, for the weight of a finite set `X` of vertices and nonnegative weights in an ordered
semiring such as `ℕ` or `ℝ`: if every bag has weight at most `c`, then `X` contains an independent set `K`
with `w(X) ≤ c |K|`. -/
theorem exists_indep {M : Type*} [CommSemiring M] [PartialOrder M] [IsOrderedRing M] (w : V → M)
    (hw : ∀ u, 0 ≤ w u) (c : M) (X : Finset V) (hc : ∀ b, ∑ u ∈ R.bag b ∩ X, w u ≤ c) :
    ∃ K ⊆ X, H.IsIndepSet (K : Set V) ∧ ∑ u ∈ X, w u ≤ c * K.card := by
  induction X using Finset.strongInduction with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · exact ⟨∅, le_rfl, by simp, by simp⟩
    obtain ⟨u, hu, hmax⟩ := X.exists_max_image (fun u => R.depth (R.top u)) hX
    have hY : X \ R.bag (R.top u) ⊂ X :=
      (Finset.sdiff_subset).ssubset_of_mem_notMem hu (by simp [R.top_mem u])
    obtain ⟨K, hK, hKi, hwK⟩ := ih _ hY fun b =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_left Finset.sdiff_subset)
        fun u _ _ => hw u).trans (hc b)
    have huK : u ∉ K := fun h => (Finset.mem_sdiff.1 (hK h)).2 (R.top_mem u)
    refine ⟨insert u K, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hu (hK.trans Finset.sdiff_subset)
    · rw [Finset.coe_insert]
      have key : ∀ v ∈ K, ¬ H.Adj u v := by
        intro v hv hadj
        have hv' := Finset.mem_sdiff.1 (hK hv)
        rcases adj_cases (R := R) hadj with h | h
        · exact hv'.2 h.1
        · have := h.2.eq_of_depth (hmax v hv'.1)
          exact hv'.2 (this ▸ R.top_mem v)
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact key b hb
      · exact fun h => key a ha h.symm
      · exact hKi ha hb hab
    · rw [Finset.card_insert_of_notMem huK, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        ← Finset.sum_sdiff (Finset.inter_subset_right : R.bag (R.top u) ∩ X ⊆ X)]
      refine add_le_add ?_ (hc _)
      rwa [Finset.inter_comm, Finset.sdiff_inter_self_left]

/-- An exit of `v`: a node outside the subtree of `v` whose parent lies in the subtree. -/
def IsExit (v : V) (c : ι) : Prop := c ≠ R.root ∧ v ∉ R.bag c ∧ v ∈ R.bag (R.par c)

/-- On the way down from the subtree of `v` to a node outside of it there is an exit. -/
lemma exists_exit {v : V} {a b : ι} (h : R.Anc a b) (ha : v ∈ R.bag a) (hb : v ∉ R.bag b) :
    ∃ c, R.IsExit v c ∧ R.Anc a (R.par c) ∧ R.Anc c b := by
  induction h with
  | refl => exact absurd ha hb
  | step b hbr h ih =>
    by_cases hp : v ∈ R.bag (R.par b)
    · exact ⟨b, ⟨hbr, hb, hp⟩, h, .refl _⟩
    · obtain ⟨c, h1, h2, h3⟩ := ih hp
      exact ⟨c, h1, h2, .step _ _ hbr h3⟩

section Main

variable [Fintype ι]

/-- The nodes that have the top node of some member of `I` as a descendant. -/
noncomputable def above (I : Finset V) : Finset ι :=
  Finset.univ.filter fun c => ∃ v ∈ I, R.Anc c (R.top v)

/-- The number of children of `p` in `above I`. -/
noncomputable def children (I : Finset V) (p : ι) : ℕ :=
  ((R.above I).filter fun c => c ≠ R.root ∧ R.par c = p).card

/-- The number of exits of `v` in `above I`. -/
noncomputable def exits (I : Finset V) (v : V) : ℕ := ((R.above I).filter (R.IsExit v)).card

variable {R} in
lemma mem_above {I : Finset V} {c : ι} : c ∈ R.above I ↔ ∃ v ∈ I, R.Anc c (R.top v) := by
  simp [above]

variable {R} in
lemma par_mem_above {I : Finset V} {c : ι} (h : c ∈ R.above I) (hc : c ≠ R.root) :
    R.par c ∈ R.above I := by
  obtain ⟨v, hv, h⟩ := mem_above.1 h
  exact mem_above.2 ⟨v, hv, (anc_par hc).trans h⟩

/-- The number of nodes of `above I` whose parent lies in `S`. -/
lemma sum_children (I : Finset V) (S : Finset ι) :
    ((R.above I).filter fun c => c ≠ R.root ∧ R.par c ∈ S).card = ∑ p ∈ S, R.children I p := by
  rw [Finset.card_eq_sum_card_fiberwise (f := R.par) (t := S)
    (fun c hc => (Finset.mem_filter.1 hc).2.2)]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold children
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨⟨h1, h2, hp⟩, rfl⟩

/-- Inequality (2) of the written proof. -/
lemma sum_excess {I : Finset V} (hI : I.Nonempty) :
    ∑ p ∈ R.above I, (R.children I p - 1) + 1 ≤ I.card := by
  have hroot : R.root ∈ R.above I := by
    obtain ⟨v, hv⟩ := hI
    exact mem_above.2 ⟨v, hv, root_anc _⟩
  have h1 : ∑ p ∈ R.above I, R.children I p + 1 = (R.above I).card := by
    rw [← R.sum_children, ← Finset.card_erase_add_one hroot]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, par_mem_above h.2 h.1⟩⟩
  have h2 : ((R.above I).filter fun p => R.children I p = 0).card ≤ I.card := by
    refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_image_le (f := R.top))
    obtain ⟨hp, h0⟩ := Finset.mem_filter.1 hp
    obtain ⟨v, hv, h⟩ := mem_above.1 hp
    by_cases hpv : p = R.top v
    · exact Finset.mem_image.2 ⟨v, hv, hpv.symm⟩
    · obtain ⟨c, h3, h4, h5⟩ := h.exists_child hpv
      refine absurd h0 (Finset.card_pos.2 ⟨c, ?_⟩).ne'
      exact Finset.mem_filter.2 ⟨mem_above.2 ⟨v, hv, h5⟩, h3, h4⟩
  have h3 : ∑ p ∈ R.above I, (R.children I p - 1) + (R.above I).card =
      ∑ p ∈ R.above I, R.children I p + ((R.above I).filter fun p => R.children I p = 0).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> omega
  omega

lemma exits_le {I : Finset V} {v : V} (hv : v ∈ I) :
    R.exits I v ≤ 1 + ∑ p ∈ (R.above I).filter (v ∈ R.bag ·), (R.children I p - 1) := by
  set S := (R.above I).filter (v ∈ R.bag ·) with hS
  have ht : R.top v ∈ S :=
    Finset.mem_filter.2 ⟨mem_above.2 ⟨v, hv, .refl _⟩, R.top_mem v⟩
  have h1 : (S.erase (R.top v)).card + R.exits I v ≤ ∑ p ∈ S, R.children I p := by
    rw [← R.sum_children, exits, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun c hc => ?_
      rw [Finset.mem_union, Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_filter] at hc
      rw [Finset.mem_filter, Finset.mem_filter]
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · obtain ⟨h4, h5⟩ := R.up v c h3 h1
        exact ⟨h2, h4, par_mem_above h2 h4, h5⟩
      · exact ⟨h1, h2, par_mem_above h1 h2, h4⟩
    · rw [Finset.disjoint_left]
      intro c hc hc'
      exact (Finset.mem_filter.1 hc').2.2.1
        (Finset.mem_filter.1 (Finset.mem_of_mem_erase hc)).2
  have h2 : ∑ p ∈ S, R.children I p ≤ ∑ p ∈ S, (R.children I p - 1) + S.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => by omega
  have h3 := Finset.card_erase_add_one ht
  omega

variable {k : ℕ} (hk : ∀ b, ∀ J ⊆ R.bag b, H.IsIndepSet (J : Set V) → J.card ≤ k)
include hk

/-- Inequality (1) of the written proof. -/
lemma sum_exits_le {I : Finset V} (hI : I.Nonempty) (hIi : H.IsIndepSet (I : Set V)) :
    ∑ v ∈ I, R.exits I v ≤ (k + 1) * I.card := by
  have h1 : ∑ v ∈ I, ∑ p ∈ (R.above I).filter (v ∈ R.bag ·), (R.children I p - 1) ≤
      k * ∑ p ∈ R.above I, (R.children I p - 1) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (hk p _ (fun v hv => (Finset.mem_filter.1 hv).2) ?_)
    exact hIi.mono fun v hv => (Finset.mem_filter.1 hv).1
  have h2 := Finset.sum_le_sum fun v (hv : v ∈ I) => R.exits_le hv
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at h2
  have h3 := Nat.mul_le_mul_left k ((Nat.le_succ _).trans (R.sum_excess hI))
  calc _ ≤ _ := h2
    _ ≤ I.card + k * I.card := by omega
    _ = _ := by ring

/-- Lemma 2 of the written proof. The independent set `K` lies in the union of the sets `N v`. -/
theorem main_lemma {I : Finset V} (hI : I.Nonempty) (hIi : H.IsIndepSet (I : Set V))
    (N : V → Finset V) (hN : ∀ v ∈ I, H.IsIndepSet (N v : Set V))
    (hadj : ∀ v ∈ I, ∀ u ∈ N v, H.Adj v u) :
    ∃ K : Finset V, (∀ u ∈ K, ∃ v ∈ I, u ∈ N v) ∧ H.IsIndepSet (K : Set V) ∧
      ∑ v ∈ I, (N v).card ≤ k ^ 2 * K.card + (k ^ 2 + 2 * k) * I.card := by
  -- the neighbours below `v` that use no exit of `v` in `above I`
  let S : V → Finset V := fun v => (N v).filter fun u => u ∉ R.bag (R.top v) ∧
    ∀ c ∈ R.above I, R.IsExit v c → u ∈ R.bag c → u ∉ R.bag (R.par c)
  have hSN : ∀ v, S v ⊆ N v := fun v => Finset.filter_subset _ _
  have hsub : ∀ v ∈ I, ∀ b, ∀ J ⊆ N v, J ⊆ R.bag b → J.card ≤ k := fun v hv b J h1 h2 =>
    hk b J h2 ((hN v hv).mono (by exact_mod_cast h1))
  -- Step 1: lower neighbours
  have step1 : ∀ v ∈ I, ∀ u ∈ S v, v ∈ R.bag (R.top u) := by
    intro v hv u hu
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hu
    rcases adj_cases (R := R) (hadj v hv u h1) with h | h
    · exact absurd h.1 h2
    · exact h.1
  -- Step 2: every exit is used by at most `k` neighbours
  have step2 : ∀ v ∈ I, (N v).card ≤ (S v).card + k + k * R.exits I v := by
    intro v hv
    have h1 : N v ⊆ (S v ∪ (N v ∩ R.bag (R.top v))) ∪
        ((R.above I).filter (R.IsExit v)).biUnion fun c => N v ∩ R.bag c := by
      intro u hu
      by_contra h
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, S,
        not_or, not_exists, not_and] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact h1 hu (h2 hu) fun c hc hc' hu' => absurd hu' (h3 c ⟨hc, hc'⟩ hu)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add le_rfl ?_)) ?_))
    · exact hsub v hv _ _ Finset.inter_subset_left Finset.inter_subset_right
    · rw [mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun c _ =>
        hsub v hv _ _ Finset.inter_subset_left Finset.inter_subset_right
  -- Step 3: weights
  have hcount : ∀ X : Finset V, ∑ u ∈ X, (I.filter fun v => u ∈ S v).card =
      ∑ v ∈ I, (X ∩ S v).card := by
    intro X
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hbag : ∀ b, ∑ u ∈ R.bag b ∩ I.biUnion N, (I.filter fun v => u ∈ S v).card ≤ k ^ 2 := by
    intro b
    rw [hcount]
    set P := I.filter fun v => (R.bag b ∩ S v).Nonempty with hP
    have hPq : ∃ q, P ⊆ R.bag q := by
      by_cases hall : ∀ v ∈ P, v ∈ R.bag b
      · exact ⟨b, hall⟩
      push Not at hall
      have hex : ∀ v ∈ P, v ∉ R.bag b → ∃ c, R.IsExit v c ∧ R.Anc c b ∧ c ∉ R.above I := by
        intro v hv hvb
        obtain ⟨hvI, u, hu⟩ := Finset.mem_filter.1 hv
        obtain ⟨hub, huS⟩ := Finset.mem_inter.1 hu
        obtain ⟨c, h1, h2, h3⟩ := R.exists_exit (anc_of_mem hub) (step1 v hvI u huS) hvb
        refine ⟨c, h1, h3, fun hc => (Finset.mem_filter.1 huS).2.2 c hc h1 ?_ ?_⟩
        · exact mem_of_anc hub (h2.trans (anc_par h1.1)) h3
        · exact mem_of_anc hub h2 ((anc_par h1.1).trans h3)
      -- the exit closest to the root
      obtain ⟨c, hc, hmin⟩ := (Finset.univ.filter fun c =>
        ∃ v ∈ P, R.IsExit v c ∧ R.Anc c b ∧ c ∉ R.above I).exists_min_image R.depth (by
          obtain ⟨v, hv, hvb⟩ := hall
          obtain ⟨c, hc⟩ := hex v hv hvb
          exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hc⟩⟩)
      obtain ⟨-, v₀, -, hc1, hc2, hc3⟩ := Finset.mem_filter.1 hc
      refine ⟨R.par c, fun v hv => ?_⟩
      -- the subtree of `v` contains a node at or below `c`, or the parent of `c`
      have hq : v ∈ R.bag (R.par c) ∨ ∃ q, v ∈ R.bag q ∧ R.Anc c q := by
        by_cases hvb : v ∈ R.bag b
        · exact Or.inr ⟨b, hvb, hc2⟩
        · obtain ⟨c', h1, h2, h3⟩ := hex v hv hvb
          have hd := hmin c' (Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, h1, h2, h3⟩)
          by_cases hcc : c = c'
          · subst hcc; exact Or.inl h1.2.2
          · have h4 : R.Anc c c' := by
              rcases hc2.chain h2 with h | h
              · exact h
              · exact absurd (h.eq_of_depth hd).symm hcc
            exact Or.inr ⟨_, h1.2.2, (h4.to_par hcc).2⟩
      rcases hq with hq | ⟨q, hq, hcq⟩
      · exact hq
      · have hvI := (Finset.mem_filter.1 hv).1
        rcases (anc_of_mem hq).chain hcq with h | h
        · by_cases hct : R.top v = c
          · exact absurd (mem_above.2 ⟨v, hvI, hct ▸ .refl _⟩) hc3
          · exact mem_of_anc hq (h.to_par hct).2 ((anc_par hc1.1).trans hcq)
        · exact absurd (mem_above.2 ⟨v, hvI, h⟩) hc3
    obtain ⟨q, hq⟩ := hPq
    have hPk : P.card ≤ k := hk q P hq (hIi.mono fun v hv => (Finset.mem_filter.1 hv).1)
    calc ∑ v ∈ I, ((R.bag b ∩ I.biUnion N) ∩ S v).card
        ≤ ∑ v ∈ I, if v ∈ P then k else 0 := by
          refine Finset.sum_le_sum fun v hv => ?_
          split_ifs with h
          · exact hsub v hv b _ (Finset.inter_subset_right.trans (hSN v))
              (Finset.inter_subset_left.trans Finset.inter_subset_left)
          · rw [Nat.le_zero, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
            rintro ⟨u, hu⟩
            simp only [Finset.mem_inter] at hu
            exact h (Finset.mem_filter.2 ⟨hv, u, Finset.mem_inter.2 ⟨hu.1.1, hu.2⟩⟩)
      _ ≤ P.card * k := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _
            (Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2)
      _ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hPk
  obtain ⟨K, hK, hKi, hw⟩ := R.exists_indep _ (fun _ => Nat.zero_le _) _ _ hbag
  refine ⟨K, fun u hu => Finset.mem_biUnion.1 (hK hu), hKi, ?_⟩
  rw [hcount, Nat.cast_id] at hw
  have h1 : ∑ v ∈ I, (S v).card ≤ k ^ 2 * K.card := by
    refine le_trans (Finset.sum_le_sum fun v hv => Finset.card_le_card fun u hu => ?_) hw
    exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨v, hv, hSN v hu⟩, hu⟩
  have h2 := Finset.sum_le_sum step2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_left k (R.sum_exits_le hk hI hIi)
  nlinarith [h1, h2, h3]

end Main

end Rooted

end TreeAlphaFragileIndependenceDegeneracy
