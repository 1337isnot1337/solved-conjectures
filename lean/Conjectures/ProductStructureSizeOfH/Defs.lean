import Conjectures.NearestNeighbourProducts.Products
import Conjectures.ProductStructureSizeOfH.Planar

/-!
# Path-partitions, products and trees

* `ppw`: the path-partition-width.
* `InProduct G H l c`: the graph `G` is contained in `H ⊠ P ⊠ K_c`, where `P` is the path with `l`
  vertices. The strong product is `NearestNeighbourProducts.strongProduct`.
* `parentGraph`: a graph given by a parent function. It is a tree of treewidth at most one.
* `scaleGraph`: the tree in the written proof.
-/

namespace ProductStructureSizeOfH

open SimpleGraph NearestNeighbourProducts
open scoped Classical

universe u v

variable {V : Type u} {G : SimpleGraph V}

/-- The sets `L⁻¹(0), …, L⁻¹(l-1)` form a path-partition of `G`: the ends of every edge are in the same
set or in two consecutive sets. -/
def IsPathPartition (G : SimpleGraph V) {l : ℕ} (L : V → Fin l) : Prop :=
  ∀ u v, G.Adj u v → L u = L v ∨ (pathGraph l).Adj (L u) (L v)

/-- `G` has a path-partition in which every set has at most `w` vertices. -/
def HasPathPartition (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (l : ℕ) (L : V → Fin l), IsPathPartition G L ∧ ∀ i, Nat.card {v // L v = i} ≤ w

/-- The path-partition-width of a finite graph. -/
noncomputable def ppw (G : SimpleGraph V) : ℕ := sInf {w | HasPathPartition G w}

lemma HasPathPartition.mono {w w' : ℕ} (h : HasPathPartition G w) (hw : w ≤ w') :
    HasPathPartition G w' := by
  obtain ⟨l, L, h1, h2⟩ := h
  exact ⟨l, L, h1, fun i => (h2 i).trans hw⟩

/-- For finite graphs the minimum in the definition of the path-partition-width is attained. -/
lemma ppw_le_iff [Finite V] {w : ℕ} : ppw G ≤ w ↔ HasPathPartition G w := by
  have hne : {w | HasPathPartition G w}.Nonempty :=
    ⟨Nat.card V, 1, fun _ => 0, fun _ _ _ => .inl rfl, fun _ =>
      Nat.card_le_card_of_injective _ Subtype.val_injective⟩
  exact ⟨fun h => (Nat.sInf_mem hne : HasPathPartition G (ppw G)).mono h, fun h => Nat.sInf_le h⟩

/-- `G` is contained in `H ⊠ P ⊠ K_c`, where `P` is the path with `l` vertices. -/
def InProduct (G : SimpleGraph V) {W : Type v} (H : SimpleGraph W) (l c : ℕ) : Prop :=
  G ⊑ strongProduct (strongProduct H (pathGraph l)) (⊤ : SimpleGraph (Fin c))

/-- The vertices of a path that are equal or adjacent to `a`. -/
noncomputable def near {l : ℕ} (a : Fin l) : Finset (Fin l) :=
  {b | a = b ∨ (pathGraph l).Adj a b}

lemma card_near_le {l : ℕ} (a : Fin l) : (near a).card ≤ 3 := by
  have h := Finset.card_le_card_of_injOn (s := near a) (t := Finset.Icc (a.val - 1) (a.val + 1))
    (fun b : Fin l => b.val) (fun b hb => by
      simp only [near, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        pathGraph_adj] at hb
      simp only [Finset.coe_Icc, Set.mem_Icc]
      rcases hb with rfl | hb | hb <;> omega) (fun _ _ _ _ h => Fin.ext h)
  rw [Nat.card_Icc] at h
  omega

/-- If `G` has a path-partition of width `w`, then a vertex and its neighbours are at most `3 w` vertices,
because they lie in at most three sets of the path-partition. -/
lemma HasPathPartition.card_star_le [Finite V] {w : ℕ} (h : HasPathPartition G w) {x : V}
    {S : Finset V} (hS : ∀ y ∈ S, x = y ∨ G.Adj x y) : S.card ≤ 3 * w := by
  have := Fintype.ofFinite V
  obtain ⟨l, L, h1, h2⟩ := h
  have h3 : ∀ y ∈ S, L y ∈ near (L x) := fun y hy => by
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hS y hy with rfl | hy
    · exact .inl rfl
    · exact h1 _ _ hy
  rw [Finset.card_eq_sum_card_fiberwise h3]
  calc ∑ b ∈ near (L x), (S.filter fun y => L y = b).card
      ≤ ∑ b ∈ near (L x), w := Finset.sum_le_sum fun b _ => by
        refine le_trans ?_ (h2 b)
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ ≤ 3 * w := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_near_le _)

/-- The trivial lower bound for the size of `H`: `ppw(G) ≤ c |V(H)|`. -/
theorem InProduct.ppw_le [Finite V] {W : Type v} [Finite W] {H : SimpleGraph W} {l c : ℕ}
    (h : InProduct G H l c) : ppw G ≤ c * Nat.card W := by
  obtain ⟨f⟩ := h
  refine ppw_le_iff.2 ⟨l, fun x => (f x).1.2, fun x y hxy => ?_, fun i => ?_⟩
  · have h1 := f.toHom.map_adj hxy
    rcases h1.2.1 with h2 | h2
    · exact .inl (congrArg Prod.snd h2)
    · exact h2.2.2
  · have h1 := Nat.card_le_card_of_injective
      (fun v : {v // (f v).1.2 = i} => ((f v).2, (f v).1.1)) (fun v w hvw => by
        apply Subtype.ext
        apply f.injective
        have h2 := Prod.ext_iff.1 hvw
        exact Prod.ext (Prod.ext h2.2 (v.2.trans w.2.symm)) h2.1)
    simpa using h1

lemma HasPathPartition.of_isContained {V' : Type v} {G' : SimpleGraph V'} [Finite V'] {w : ℕ}
    (h : HasPathPartition G' w) (hG : G ⊑ G') : HasPathPartition G w := by
  obtain ⟨l, L, h1, h2⟩ := h
  obtain ⟨f⟩ := hG
  exact ⟨l, fun x => L (f x), fun x y hxy => h1 _ _ (f.toHom.map_adj hxy), fun i =>
    (Nat.card_le_card_of_injective (fun x : {x // L (f x) = i} => (⟨f x, x.2⟩ : {v // L v = i}))
      fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy))).trans (h2 i)⟩

/-! ## Trees given by a parent function -/

/-- The graph in which every vertex is joined to its parent. The root is its own parent. -/
def parentGraph (parent : V → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (parent u = v ∨ parent v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section ParentGraph

variable {parent : V → V} {r : V} {rank : V → ℕ} (hrank : ∀ v, v ≠ r → rank (parent v) < rank v)
include hrank

lemma parentGraph_adj_parent {v : V} (hv : v ≠ r) : (parentGraph parent).Adj (parent v) v :=
  ⟨fun h => by have := hrank v hv; rw [h] at this; exact lt_irrefl _ this, .inr rfl⟩

lemma parentGraph_connected : (parentGraph parent).Connected := by
  have h : ∀ n v, rank v = n → (parentGraph parent).Reachable r v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h : v = r
      · rw [h]
      · exact (ih _ (hv ▸ hrank v h) _ rfl).trans (parentGraph_adj_parent hrank h).reachable
  have : Nonempty V := ⟨r⟩
  exact ⟨fun u v => (h _ u rfl).symm.trans (h _ v rfl)⟩

variable (hr : parent r = r)
include hr

theorem parentGraph_isTree [Finite V] : (parentGraph parent).IsTree := by
  have := Fintype.ofFinite V
  have hc := parentGraph_connected hrank
  refine isTree_iff_connected_and_card.2 ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have h1 : (parentGraph parent).edgeFinset ⊆
      (Finset.univ.erase r).image fun v => s(parent v, v) := by
    intro e
    induction e using Sym2.ind with | _ u v
    rw [mem_edgeFinset, mem_edgeSet]
    rintro ⟨hne, h | h⟩
    · refine Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, by
        rw [h]; exact Sym2.eq_swap⟩
      rintro rfl
      exact hne (hr.symm.trans h)
    · refine Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, by rw [h]⟩
      rintro rfl
      exact hne (h.symm.trans hr)
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h2
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  omega

end ParentGraph

/-- A tree given by a parent function has treewidth at most one. -/
theorem parentGraph_hasWidthAtMost {V : Type} [Finite V] {parent : V → V} {r : V} {rank : V → ℕ}
    (hrank : ∀ v, v ≠ r → rank (parent v) < rank v) (hr : parent r = r) :
    HasWidthAtMost (parentGraph parent) 1 := by
  refine ⟨V, inferInstance, ⟨parentGraph parent, parentGraph_isTree hrank hr,
    fun v => {v, parent v}, fun v => ?_, fun u v h => ?_⟩, fun v => Finset.card_le_two⟩
  · have hv : v ∈ {i | v ∈ ({i, parent i} : Finset V)} := by simp
    have h : ∀ i : {i | v ∈ ({i, parent i} : Finset V)},
        ((parentGraph parent).induce {i | v ∈ ({i, parent i} : Finset V)}).Reachable ⟨v, hv⟩ i := by
      rintro ⟨i, hi⟩
      by_cases h : v = i
      · subst h; rfl
      · have h1 : v = parent i := by simpa [h] using hi
        exact Adj.reachable (show (parentGraph parent).Adj v i from ⟨h, .inr h1.symm⟩)
    have : Nonempty {i | v ∈ ({i, parent i} : Finset V)} := ⟨⟨v, hv⟩⟩
    exact ⟨fun i j => (h i).symm.trans (h j)⟩
  · rcases h.2 with h | h
    · exact ⟨u, by simp, by simp [h]⟩
    · exact ⟨v, by simp [h], by simp⟩

/-! ## The tree -/

/-- The number of leaves at a hub of the `i`-th small tree, `⌊(b-1)/2^i⌋ - 1`. -/
def leaves (b i : ℕ) : ℕ := (b - 1) / 2 ^ i - 1

/-- The vertices of the tree. The small trees are numbered from `0`, so the `i`-th one here is `T_(i+1)`
in the written proof. In it `none` is the root, `some (x, none)` is a hub, and `some (x, some y)` is a
leaf at this hub. -/
abbrev ScaleVertex (m : ℕ) : Type :=
  Σ i : Fin m, Option (Fin (2 ^ (i.val + 1)) × Option (Fin (leaves (4 ^ m) (i.val + 1))))

/-- The parent of a leaf is its hub, the parent of a hub is the root of its small tree, and the roots of
the small trees form a path. -/
def scaleParent (m : ℕ) : ScaleVertex m → ScaleVertex m
  | ⟨i, none⟩ => ⟨⟨i.val - 1, by omega⟩, none⟩
  | ⟨i, some (_, none)⟩ => ⟨i, none⟩
  | ⟨i, some (x, some _)⟩ => ⟨i, some (x, none)⟩

/-- A number that is smaller at the parent than at the vertex, except at the first root. -/
def scaleRank (m : ℕ) : ScaleVertex m → ℕ
  | ⟨i, none⟩ => i.val
  | ⟨_, some (_, none)⟩ => m
  | ⟨_, some (_, some _)⟩ => m + 1

/-- The tree in the written proof. -/
def scaleGraph (m : ℕ) : SimpleGraph (ScaleVertex m) := parentGraph (scaleParent m)

lemma scaleRank_lt {m : ℕ} (hm : 0 < m) (v : ScaleVertex m) (hv : v ≠ ⟨⟨0, hm⟩, none⟩) :
    scaleRank m (scaleParent m v) < scaleRank m v := by
  obtain ⟨⟨i, hi⟩, _ | ⟨x, _ | y⟩⟩ := v
  · have : i ≠ 0 := by rintro rfl; exact hv rfl
    simp only [scaleParent, scaleRank]
    omega
  · exact hi
  · exact Nat.lt_succ_self m

theorem scaleGraph_isTree {m : ℕ} (hm : 0 < m) : (scaleGraph m).IsTree :=
  parentGraph_isTree (scaleRank_lt hm) rfl

theorem scaleGraph_hasWidthAtMost {m : ℕ} (hm : 0 < m) : HasWidthAtMost (scaleGraph m) 1 :=
  parentGraph_hasWidthAtMost (scaleRank_lt hm) rfl

lemma one_le_div {m i : ℕ} (hi : i < m) : 1 ≤ (4 ^ m - 1) / 2 ^ (i + 1) := by
  rw [Nat.one_le_div_iff (by positivity)]
  have h1 : 2 ^ (i + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : 2 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

/-- A small tree has at most `b = 4^m` vertices. -/
lemma card_small_le {m : ℕ} (i : Fin m) :
    Fintype.card (Option (Fin (2 ^ (i.val + 1)) × Option (Fin (leaves (4 ^ m) (i.val + 1))))) ≤
      4 ^ m := by
  have h1 := one_le_div i.2
  have h2 := Nat.mul_div_le (4 ^ m - 1) (2 ^ (i.val + 1))
  have h3 : 0 < 4 ^ m := by positivity
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    leaves, Nat.sub_add_cancel h1]
  omega

lemma card_scaleVertex_le (m : ℕ) : Fintype.card (ScaleVertex m) ≤ m * 4 ^ m := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum fun i _ => card_small_le i).trans ?_
  simp

/-- The small trees form a path-partition of width at most `b = 4^m`. -/
theorem scaleGraph_hasPathPartition (m : ℕ) : HasPathPartition (scaleGraph m) (4 ^ m) := by
  refine ⟨m, fun v => v.1, ?_, fun i => ?_⟩
  · have h : ∀ v, (scaleParent m v).1 = v.1 ∨ (scaleParent m v).1.val + 1 = v.1.val := by
      rintro ⟨⟨i, hi⟩, _ | ⟨x, _ | y⟩⟩
      · rcases Nat.eq_zero_or_pos i with rfl | h
        · exact .inl rfl
        · exact .inr (Nat.sub_add_cancel h)
      · exact .inl rfl
      · exact .inl rfl
    rintro u v ⟨-, h1 | h1⟩
    · rw [pathGraph_adj, ← h1]
      rcases h u with h | h
      · exact .inl h.symm
      · exact .inr (.inr h)
    · rw [pathGraph_adj, ← h1]
      rcases h v with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · refine le_trans (le_of_eq ?_) (card_small_le i)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.sigmaSubtype i)

/-- Inequality (1) in the written proof, multiplied by `2^(i+1)`. -/
lemma scale_ineq {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    4 ^ m ≤ 2 ^ (i + 2) * (leaves (4 ^ m) (i + 1) + 1) := by
  rw [leaves, Nat.sub_add_cancel (one_le_div hi)]
  have h1 := Nat.lt_mul_div_succ (4 ^ m - 1) (b := 2 ^ (i + 1)) (by positivity)
  have h2 : 2 * 2 ^ (i + 1) ≤ 4 ^ m := by
    have h3 : 2 ^ (i + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hi
    have h4 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [h5]
    exact Nat.mul_le_mul (by omega) h3
  have h6 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  rw [h6]
  generalize (4 ^ m - 1) / 2 ^ (i + 1) = q at *
  generalize 2 ^ (i + 1) = p at *
  rw [mul_add, mul_one] at h1
  have : 2 * p * q = 2 * (p * q) := mul_assoc _ _ _
  omega

end ProductStructureSizeOfH
