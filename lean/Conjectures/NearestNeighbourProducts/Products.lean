import Conjectures.NearestNeighbourProducts.Treewidth
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Int

/-!
# Strong products, joins and clique-sums

Definitions of the graph operations in the two theorems, and the general bounds behind them:

* `exists_treeDecomposition_of_product`: a graph contained in `(H ⊠ Q) + K_a` whose other vertices
  use few vertices of `Q` has small bags;
* `CliqueSumClosure.hasWidthAtMost`: a clique-sum in which vertices in the same cluster are close
  to each other, also after deleting a few vertices, has small treewidth if all parts with this
  property have small treewidth.
-/

namespace NearestNeighbourProducts

open SimpleGraph
open scoped Classical

/-! ## Products -/

/-- The strong product `G ⊠ H`: two different pairs are adjacent if in each coordinate the entries
are equal or adjacent. -/
def strongProduct {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.imp Eq.symm Adj.symm, h.2.2.imp Eq.symm Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The strong product of copies of `G` that are indexed by `κ`: two different tuples are adjacent
if in each coordinate the entries are equal or adjacent. -/
def strongPower {V : Type*} (G : SimpleGraph V) (κ : Type*) : SimpleGraph (κ → V) where
  Adj x y := x ≠ y ∧ ∀ a, x a = y a ∨ G.Adj (x a) (y a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a => (h.2 a).imp Eq.symm Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The strong product `ℤ^m` of `m` two-way infinite paths. -/
def gridPower (m : ℕ) : SimpleGraph (Fin m → ℤ) := strongPower (hasse ℤ) (Fin m)

/-- Two different points of `ℤ^m` are adjacent if all their coordinates differ by at most one. -/
lemma gridPower_adj {m : ℕ} {x y : Fin m → ℤ} :
    (gridPower m).Adj x y ↔ x ≠ y ∧ ∀ a, |x a - y a| ≤ 1 := by
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq, abs_le]
  omega

/-- The graph `G + K_a`: `a` new vertices are added, which are adjacent to each other and to all
vertices of `G`. -/
def addComplete {V : Type*} (G : SimpleGraph V) (a : ℕ) : SimpleGraph (V ⊕ Fin a) :=
  (G ⊕g ⊤) ⊔ completeBipartiteGraph V (Fin a)

lemma addComplete_adj_inl {V : Type*} {G : SimpleGraph V} {a : ℕ} {x y : V} :
    (addComplete G a).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  simp [addComplete]

/-- Every ball of radius `r` in `Q` has at most `g r` vertices. -/
def BallBound {X : Type*} (Q : SimpleGraph X) (g : ℕ → ℕ) : Prop :=
  ∀ (q : X) (r : ℕ), {q' | Q.edist q q' ≤ r}.encard ≤ g r

lemma BallBound.exists_finset {X : Type*} {Q : SimpleGraph X} {g : ℕ → ℕ} (h : BallBound Q g)
    (q : X) (r : ℕ) : ∃ B : Finset X, B.card ≤ g r ∧ ∀ q', Q.edist q q' ≤ r → q' ∈ B := by
  have hfin : {q' | Q.edist q q' ≤ r}.Finite :=
    Set.finite_of_encard_le_coe (h q r)
  refine ⟨hfin.toFinset, ?_, fun q' hq' => hfin.mem_toFinset.2 hq'⟩
  have := h q r
  rw [hfin.encard_eq_coe_toFinset_card] at this
  exact_mod_cast this

/-- A ball of radius `r` in `ℤ^m` has at most `(2r+1)^m` vertices. -/
lemma ballBound_gridPower (m : ℕ) : BallBound (gridPower m) fun r => (2 * r + 1) ^ m := by
  intro q r
  have hwalk : ∀ {x y : Fin m → ℤ} (p : (gridPower m).Walk x y) (a : Fin m),
      |x a - y a| ≤ p.length := by
    intro x y p a
    induction p with
    | nil => simp
    | @cons x u y h p ih =>
      have h1 := (gridPower_adj.1 h).2 a
      rw [Walk.length_cons]
      have h2 := abs_sub_le (x a) (u a) (y a)
      push_cast; omega
  have hsub : {q' | (gridPower m).edist q q' ≤ r} ⊆
      (Fintype.piFinset fun a => Finset.Icc (q a - r) (q a + r) : Finset (Fin m → ℤ)) := by
    intro q' hq'
    have hq'' : (gridPower m).edist q q' ≤ r := hq'
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hq'')
    rw [← hp] at hq''
    have hp' : p.length ≤ r := by exact_mod_cast hq''
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a
    have := abs_le.1 (hwalk p a)
    omega
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
  have : ∀ a, (Finset.Icc (q a - r) (q a + r)).card = 2 * r + 1 := by
    intro a; rw [Int.card_Icc]; omega
  simp [this]

/-! ## Walks that avoid a set -/

/-- There is a walk of length at most `n` from `x` to `y` that avoids `A`. -/
def AvoidWalk {V : Type*} (G : SimpleGraph V) (A : Finset V) (n : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ n ∧ ∀ v ∈ p.support, v ∉ A

lemma AvoidWalk.symm {V : Type*} {G : SimpleGraph V} {A : Finset V} {n : ℕ} {x y : V}
    (h : AvoidWalk G A n x y) : AvoidWalk G A n y x := by
  obtain ⟨p, hp, hA⟩ := h
  exact ⟨p.reverse, by rwa [Walk.length_reverse], by simpa using hA⟩

lemma AvoidWalk.trans {V : Type*} {G : SimpleGraph V} {A : Finset V} {n n' : ℕ} {x y z : V}
    (h : AvoidWalk G A n x y) (h' : AvoidWalk G A n' y z) : AvoidWalk G A (n + n') x z := by
  obtain ⟨p, hp, hA⟩ := h
  obtain ⟨p', hp', hA'⟩ := h'
  refine ⟨p.append p', by rw [Walk.length_append]; omega, fun v hv => ?_⟩
  exact ((Walk.mem_support_append_iff _ _).1 hv).elim (hA v) (hA' v)

lemma AvoidWalk.cons {V : Type*} {G : SimpleGraph V} {A : Finset V} {n : ℕ} {x y z : V}
    (hxy : G.Adj x y) (hx : x ∉ A) (h : AvoidWalk G A n y z) : AvoidWalk G A (n + 1) x z := by
  obtain ⟨p, hp, hA⟩ := h
  refine ⟨p.cons hxy, by rw [Walk.length_cons]; omega, fun v hv => ?_⟩
  rw [Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact hx
  · exact hA v hv

lemma AvoidWalk.mono {V : Type*} {G : SimpleGraph V} {A : Finset V} {n n' : ℕ} {x y : V}
    (h : AvoidWalk G A n x y) (hn : n ≤ n') : AvoidWalk G A n' x y := by
  obtain ⟨p, hp, hA⟩ := h
  exact ⟨p, hp.trans hn, hA⟩

/-! ## Graphs that are contained in a product -/

section Product

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {Q : SimpleGraph X} {a : ℕ}

/-- The projection of a walk to the second factor. -/
lemma edist_le_of_walk (f : V → (W × X) ⊕ Fin a)
    (hf : ∀ x y, G.Adj x y → (addComplete (strongProduct H Q) a).Adj (f x) (f y))
    {x y : V} (p : G.Walk x y) (hp : ∀ v ∈ p.support, ∃ z, f v = .inl z) {z z' : W × X}
    (hx : f x = .inl z) (hy : f y = .inl z') : Q.edist z.2 z'.2 ≤ p.length := by
  induction p generalizing z with
  | nil =>
    obtain rfl := Sum.inl.inj (hx.symm.trans hy)
    simp
  | @cons x u y h p ih =>
    obtain ⟨w, hw⟩ := hp u (by simp)
    have h1 := ih (fun v hv => hp v (by simp [hv])) hw hy
    have h2 := hf _ _ h
    rw [hx, hw, addComplete_adj_inl] at h2
    have h3 : Q.edist z.2 w.2 ≤ 1 := by
      rcases h2.2.2 with h3 | h3
      · rw [h3, edist_self]; exact zero_le
      · exact (edist_le h3.toWalk).trans (by simp)
    refine (SimpleGraph.edist_triangle (v := w.2)).trans ?_
    rw [Walk.length_cons, add_comm p.length]
    push_cast
    exact add_le_add h3 h1

/-- Let `G` be contained in `(H ⊠ Q) + K_a`, and let the vertices of `G` that are not mapped to
`K_a` be divided into `s` classes, each of which uses at most `N` vertices of `Q`. Then each
tree-decomposition of `H` with bags of size at most `w` gives a tree-decomposition of `G` with bags
of size at most `w * (s * N) + a`. -/
lemma exists_treeDecomposition_of_product [Finite V] {ι : Type*} (D : TreeDecomposition H ι)
    {w s N : ℕ} (hD : ∀ i, (D.bag i).card ≤ w) (f : V → (W × X) ⊕ Fin a)
    (hinj : Function.Injective f)
    (hf : ∀ x y, G.Adj x y → (addComplete (strongProduct H Q) a).Adj (f x) (f y))
    (c : V → Fin s) (B : Fin s → Finset X) (hB : ∀ j, (B j).card ≤ N)
    (hc : ∀ x z, f x = .inl z → z.2 ∈ B (c x)) :
    ∃ D' : TreeDecomposition G ι, ∀ i, (D'.bag i).card ≤ w * (s * N) + a := by
  have := Fintype.ofFinite V
  let bag : ι → Finset V := fun i => Finset.univ.filter fun x => ∀ z, f x = .inl z → z.1 ∈ D.bag i
  have hbag : ∀ i x, x ∈ bag i ↔ ∀ z, f x = .inl z → z.1 ∈ D.bag i := by simp [bag]
  have hinl : ∀ x z, f x = .inl z → {i | x ∈ bag i} = {i | z.1 ∈ D.bag i} := by
    intro x z h
    ext i
    change x ∈ bag i ↔ _
    rw [hbag]
    exact ⟨fun h' => h' z h, fun h' z' hz' => Sum.inl.inj (h.symm.trans hz') ▸ h'⟩
  have hinr : ∀ x j, f x = .inr j → ∀ i, x ∈ bag i := by
    intro x j h i
    rw [hbag]
    intro z hz
    rw [h] at hz; cases hz
  refine ⟨⟨D.tree, D.isTree, bag, fun x => ?_, fun x y hxy => ?_⟩, fun i => ?_⟩
  · rcases h : f x with z | j
    · rw [hinl x z h]; exact D.connected z.1
    · have : {i | x ∈ bag i} = Set.univ := Set.eq_univ_of_forall (hinr x j h)
      rw [this]
      exact (Iso.connected_iff (induceUnivIso D.tree)).2 D.isTree.connected
  · have key : ∀ x z, f x = .inl z → ∃ i, x ∈ bag i := by
      intro x z h
      obtain ⟨⟨i, hi⟩⟩ := (D.connected z.1).nonempty
      exact ⟨i, by have := (hinl x z h).ge hi; exact this⟩
    have mem : ∀ x z i, f x = .inl z → z.1 ∈ D.bag i → x ∈ bag i := by
      intro x z i h hi
      have : i ∈ {i | x ∈ bag i} := by rw [hinl x z h]; exact hi
      exact this
    rcases hx : f x with z | j <;> rcases hy : f y with z' | j'
    · have h := hf _ _ hxy
      rw [hx, hy, addComplete_adj_inl] at h
      rcases h.2.1 with h1 | h1
      · obtain ⟨⟨i, hi⟩⟩ := (D.connected z.1).nonempty
        exact ⟨i, mem x z i hx hi, mem y z' i hy (h1 ▸ hi)⟩
      · obtain ⟨i, hi, hi'⟩ := D.edge _ _ h1
        exact ⟨i, mem x z i hx hi, mem y z' i hy hi'⟩
    · obtain ⟨i, hi⟩ := key x z hx
      exact ⟨i, hi, hinr y j' hy i⟩
    · obtain ⟨i, hi⟩ := key y z' hy
      exact ⟨i, hinr x j hx i, hi⟩
    · obtain ⟨i⟩ := D.isTree.connected.nonempty
      exact ⟨i, hinr x j hx i, hinr y j' hy i⟩
  · have hsub : (bag i).map ⟨f, hinj⟩ ⊆
        (D.bag i ×ˢ Finset.univ.biUnion B).disjSum (Finset.univ : Finset (Fin a)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      change f x ∈ _
      rcases h : f x with z | j
      · rw [Finset.inl_mem_disjSum, Finset.mem_product]
        exact ⟨(hbag i x).1 hx z h, Finset.mem_biUnion.2 ⟨c x, Finset.mem_univ _, hc x z h⟩⟩
      · simp
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
      Fintype.card_fin] at h1
    have h2 : (Finset.univ.biUnion B).card ≤ s * N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ N fun j _ => hB j).trans ?_
      simp
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul (hD i) h2) a)

end Product

/-! ## Clique-sums -/

/-- `G` is a clique-sum of `G₁` and `G₂`: disjoint copies of the two graphs are glued along cliques
of the same size, and then edges of the glued clique may be deleted. The maps `f₁` and `f₂` say
which vertices of `G` come from the two graphs. The glued clique is the set of the vertices that
come from both; it may be empty. -/
structure IsCliqueSum {V₁ V₂ V : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G : SimpleGraph V) (f₁ : V₁ ↪ V) (f₂ : V₂ ↪ V) : Prop where
  cover : ∀ v, v ∈ Set.range f₁ ∨ v ∈ Set.range f₂
  clique₁ : ∀ a b, a ≠ b → f₁ a ∈ Set.range f₂ → f₁ b ∈ Set.range f₂ → G₁.Adj a b
  clique₂ : ∀ a b, a ≠ b → f₂ a ∈ Set.range f₁ → f₂ b ∈ Set.range f₁ → G₂.Adj a b
  /-- Every edge comes from one of the two graphs. -/
  le : G ≤ G₁.map f₁ ⊔ G₂.map f₂
  /-- Only edges of the glued clique are deleted. -/
  keep : ∀ x y, (G₁.map f₁ ⊔ G₂.map f₂).Adj x y →
    ¬ ((x ∈ Set.range f₁ ∧ x ∈ Set.range f₂) ∧ (y ∈ Set.range f₁ ∧ y ∈ Set.range f₂)) → G.Adj x y

/-- The graphs that are obtained by clique-sums from graphs with the property `P`. -/
inductive CliqueSumClosure (P : ∀ ⦃V : Type⦄, SimpleGraph V → Prop) :
    ∀ {V : Type}, SimpleGraph V → Prop
  | base {V : Type} {G : SimpleGraph V} (h : P G) : CliqueSumClosure P G
  | glue {V₁ V₂ V : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G : SimpleGraph V}
      (f₁ : V₁ ↪ V) (f₂ : V₂ ↪ V) (h : IsCliqueSum G₁ G₂ G f₁ f₂)
      (h₁ : CliqueSumClosure P G₁) (h₂ : CliqueSumClosure P G₂) : CliqueSumClosure P G

lemma CliqueSumClosure.mono {P P' : ∀ ⦃V : Type⦄, SimpleGraph V → Prop} {V : Type}
    {G : SimpleGraph V} (h : CliqueSumClosure P G)
    (hP : ∀ ⦃V : Type⦄ (G : SimpleGraph V), P G → P' G) : CliqueSumClosure P' G := by
  induction h with
  | base h => exact .base (hP _ h)
  | glue f₁ f₂ h _ _ ih₁ ih₂ => exact .glue f₁ f₂ h ih₁ ih₂

section CliqueSum

variable {V₁ V₂ V : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G : SimpleGraph V}
  {f₁ : V₁ ↪ V} {f₂ : V₂ ↪ V}

lemma IsCliqueSum.symm (h : IsCliqueSum G₁ G₂ G f₁ f₂) : IsCliqueSum G₂ G₁ G f₂ f₁ where
  cover v := (h.cover v).symm
  clique₁ := h.clique₂
  clique₂ := h.clique₁
  le := by rw [sup_comm]; exact h.le
  keep x y hxy hn := h.keep x y (by rwa [sup_comm]) fun h' => hn ⟨h'.1.symm, h'.2.symm⟩

/-- Edges of `G` between two vertices of the first part are edges of this part. -/
lemma IsCliqueSum.adj_of_adj (h : IsCliqueSum G₁ G₂ G f₁ f₂) {a b : V₁}
    (hab : G.Adj (f₁ a) (f₁ b)) : G₁.Adj a b := by
  rcases h.le hab with ⟨-, a', b', h', ha, hb⟩ | ⟨-, a', b', h', ha, hb⟩
  · rwa [f₁.injective ha, f₁.injective hb] at h'
  · exact h.clique₁ a b (fun e => hab.ne (congrArg f₁ e)) ⟨a', ha⟩ ⟨b', hb⟩

/-- An edge of `G` that leaves the first part starts in the glued clique. -/
lemma IsCliqueSum.mem_of_adj (h : IsCliqueSum G₁ G₂ G f₁ f₂) {x y : V} (hxy : G.Adj x y)
    (hy : y ∉ Set.range f₁) : x ∈ Set.range f₂ := by
  rcases h.le hxy with ⟨-, a', b', h', ha, hb⟩ | ⟨-, a', b', h', ha, hb⟩
  · exact absurd ⟨b', hb⟩ hy
  · exact ⟨a', ha⟩

/-- A walk between two vertices of a part can be replaced by a walk in this part that is not
longer: each excursion is replaced by an edge of the glued clique. -/
lemma IsCliqueSum.avoidWalk (h : IsCliqueSum G₁ G₂ G f₁ f₂) {A : Finset V₁} {n : ℕ} {a b : V₁}
    (hab : AvoidWalk G (A.map f₁) n (f₁ a) (f₁ b)) : AvoidWalk G₁ A n a b := by
  have key : ∀ {x y : V} (p : G.Walk x y), (∀ v ∈ p.support, v ∉ A.map f₁) → y = f₁ b →
      ∃ a, (x = f₁ a ∨ (x ∉ Set.range f₁ ∧ f₁ a ∈ Set.range f₂)) ∧ AvoidWalk G₁ A p.length a b := by
    intro x y p
    induction p with
    | nil =>
      intro hA hy
      refine ⟨b, Or.inl hy, .nil, le_rfl, fun v hv => ?_⟩
      have := hA _ (Walk.start_mem_support _)
      rw [hy, Finset.mem_map'] at this
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ this
    | @cons x u y hxu p ih =>
      intro hA hy
      obtain ⟨a', ha', hw⟩ := ih (fun v hv => hA v (by simp [hv])) hy
      rw [Walk.length_cons]
      by_cases hx : x ∈ Set.range f₁
      · obtain ⟨a, rfl⟩ := hx
        have haA : a ∉ A := by
          have := hA _ (Walk.start_mem_support _)
          rwa [Finset.mem_map'] at this
        refine ⟨a, Or.inl rfl, ?_⟩
        rcases ha' with rfl | ⟨hu, ha'⟩
        · exact hw.cons (h.adj_of_adj hxu) haA
        · by_cases haa : a = a'
          · subst haa; exact hw.mono (Nat.le_succ _)
          · exact hw.cons (h.clique₁ a a' haa (h.mem_of_adj hxu hu) ha') haA
      · rcases ha' with rfl | ⟨hu, ha'⟩
        · exact ⟨a', Or.inr ⟨hx, h.mem_of_adj hxu.symm hx⟩, hw.mono (Nat.le_succ _)⟩
        · exact ⟨a', Or.inr ⟨hx, ha'⟩, hw.mono (Nat.le_succ _)⟩
  obtain ⟨p, hp, hA⟩ := hab
  obtain ⟨a', ha' | ha', hw⟩ := key p hA rfl
  · rw [f₁.injective ha']; exact hw.mono hp
  · exact absurd ⟨a, rfl⟩ ha'.1

end CliqueSum

/-- After the deletion of at most `a` vertices, the other vertices of `G` can be divided into `s`
classes such that any two vertices of the same class are joined by a walk of length at most `D` that
avoids the deleted vertices. -/
def Clustered {V : Type*} (G : SimpleGraph V) (a s D : ℕ) : Prop :=
  ∀ A : Finset V, A.card ≤ a → ∃ c : V → Fin s,
    ∀ x y, x ∉ A → y ∉ A → c x = c y → AvoidWalk G A D x y

lemma IsCliqueSum.clustered {V₁ V₂ V : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G : SimpleGraph V} {f₁ : V₁ ↪ V} {f₂ : V₂ ↪ V} (h : IsCliqueSum G₁ G₂ G f₁ f₂) {a s D : ℕ}
    (hG : Clustered G a s D) : Clustered G₁ a s D := by
  intro A hA
  obtain ⟨c, hc⟩ := hG (A.map f₁) (by rwa [Finset.card_map])
  exact ⟨c ∘ f₁, fun x y hx hy hxy =>
    h.avoidWalk (hc _ _ (by rwa [Finset.mem_map']) (by rwa [Finset.mem_map']) hxy)⟩

/-- If a clustered graph is obtained by clique-sums, then its treewidth is at most `k` provided that
this holds for all clustered graphs with the property `P`. -/
lemma CliqueSumClosure.hasWidthAtMost {P : ∀ ⦃V : Type⦄, SimpleGraph V → Prop} {V : Type}
    {G : SimpleGraph V} (h : CliqueSumClosure P G) {a s D k : ℕ}
    (hP : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), P G → Clustered G a s D →
      HasWidthAtMost G k) [Finite V] (hG : Clustered G a s D) : HasWidthAtMost G k := by
  rename_i hfin
  revert hfin
  induction h with
  | base h => intro _; exact hP _ h hG
  | glue f₁ f₂ h _ _ ih₁ ih₂ =>
    intro _
    have : Finite _ := Finite.of_injective f₁ f₁.injective
    have : Finite _ := Finite.of_injective f₂ f₂.injective
    exact HasWidthAtMost.glue f₁ f₂ h.cover (fun x y hxy => h.le hxy) h.clique₁ h.clique₂
      (ih₁ (h.clustered hG)) (ih₂ (h.symm.clustered hG))

end NearestNeighbourProducts
