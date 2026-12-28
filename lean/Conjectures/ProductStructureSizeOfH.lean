import Conjectures.ProductStructureSizeOfH.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The first factor in the planar graph product structure theorem can be forced to be large

This module formalizes the results in `results/product-structure-size-of-h/PROOF.md`.

`exists_tree` is the theorem there. For `m ≥ 2` and `b = 4^m` there is a tree `G` with at most `m b`
vertices and path-partition-width at most `b` such that `|V(H)| + 2 |E(H)| ≥ b log₂ b / (72 c²)` whenever
`G` is contained in `H ⊠ P ⊠ K_c` for a path `P`, and `|V(H)| ≥ b log₂ b / (504 c²)` if `H` is planar.
`not_conjecture27` disproves Conjecture 27 of Hendrey and Wood, and `not_conjecture27_trees` is the
stronger form for trees. `trivial_bound_not_tight` and `exists_tree_of_edge_bound` compare `|V(H)|`
with the path-partition-width of `G`.

Planarity is defined by rotation systems of genus zero, and the edge bound for planar graphs is proved
in `Conjectures.ProductStructureSizeOfH.Planar`. No published theorem is assumed.
-/

namespace ProductStructureSizeOfH

open SimpleGraph NearestNeighbourProducts
open scoped Classical

universe u v

/-! ## Counting in the product -/

section Count

variable {V : Type u} {G : SimpleGraph V} {W : Type v} [Fintype W] {H : SimpleGraph W} {l c : ℕ}
  (f : Copy G (strongProduct (strongProduct H (pathGraph l)) (⊤ : SimpleGraph (Fin c))))

/-- A vertex `x` and its neighbours use the vertices of `H` that are equal or adjacent to the first
coordinate of `x`, at most three vertices of the path and `c` vertices of `K_c`. -/
lemma card_star_le (x : V) (S : Finset V) (hS : ∀ y ∈ S, x = y ∨ G.Adj x y) :
    S.card ≤ 3 * c * (H.degree (f x).1.1 + 1) := by
  have h1 := Finset.card_le_card_of_injOn (s := S)
    (t := ((insert (f x).1.1 (H.neighborFinset (f x).1.1)) ×ˢ near (f x).1.2) ×ˢ
      (Finset.univ : Finset (Fin c))) f (fun y hy => by
      have h2 : ((f x).1.1 = (f y).1.1 ∨ H.Adj (f x).1.1 (f y).1.1) ∧
          ((f x).1.2 = (f y).1.2 ∨ (pathGraph l).Adj (f x).1.2 (f y).1.2) := by
        rcases hS y hy with rfl | h
        · exact ⟨.inl rfl, .inl rfl⟩
        · rcases (f.toHom.map_adj h).2.1 with h3 | h3
          · exact ⟨.inl (congrArg Prod.fst h3), .inl (congrArg Prod.snd h3)⟩
          · exact h3.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
        mem_neighborFinset, near, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨h2.1.imp_left Eq.symm, h2.2⟩) f.injective.injOn
  rw [Finset.card_product, Finset.card_product, Finset.card_insert_of_notMem (by simp),
    card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at h1
  calc S.card ≤ _ := h1
    _ ≤ (H.degree (f x).1.1 + 1) * 3 * c := by gcongr; exact card_near_le _
    _ = _ := by ring

omit [Fintype W] in
/-- At most `3 c` neighbours of a vertex `s` have the same first coordinate. -/
lemma card_fibre_le (s : V) (S : Finset V) (hS : ∀ y ∈ S, G.Adj s y) (v : W) :
    (S.filter fun y => (f y).1.1 = v).card ≤ 3 * c := by
  have h1 := Finset.card_le_card_of_injOn (s := S.filter fun y => (f y).1.1 = v)
    (t := (({v} : Finset W) ×ˢ near (f s).1.2) ×ˢ (Finset.univ : Finset (Fin c))) f (fun y hy => by
      obtain ⟨hy, hv⟩ := Finset.mem_filter.1 hy
      have h2 : (f s).1.2 = (f y).1.2 ∨ (pathGraph l).Adj (f s).1.2 (f y).1.2 := by
        rcases (f.toHom.map_adj (hS y hy)).2.1 with h3 | h3
        · exact .inl (congrArg Prod.snd h3)
        · exact h3.2.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_singleton,
        near, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨hv, h2⟩) f.injective.injOn
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    Fintype.card_fin] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (card_near_le _))

end Count

/-- The sum over the dyadic scales: the numbers `A / 2^i ≤ d` with `1 ≤ i ≤ m` have sum at most `2 d`. -/
lemma sum_scales_le {A d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (m : ℕ) :
    ∑ i ∈ Finset.range m, (if A / 2 ^ (i + 1) ≤ d then A / 2 ^ (i + 1) / 2 else 0) ≤ d := by
  suffices h : (A / 2 ^ m ≤ d → ∑ i ∈ Finset.range m,
      (if A / 2 ^ (i + 1) ≤ d then A / 2 ^ (i + 1) / 2 else 0) ≤ d - A / 2 ^ m / 2) ∧
      (d < A / 2 ^ m → ∑ i ∈ Finset.range m,
      (if A / 2 ^ (i + 1) ≤ d then A / 2 ^ (i + 1) / 2 else 0) = 0) by
    rcases le_or_gt (A / 2 ^ m) d with h1 | h1
    · have : 0 ≤ A / 2 ^ m := by positivity
      linarith [h.1 h1]
    · rw [h.2 h1]; exact hd
  induction m with
  | zero => simp only [pow_zero, div_one, Finset.range_zero, Finset.sum_empty]
            exact ⟨fun h => by linarith, fun _ => trivial⟩
  | succ m ih =>
    have h1 : A / 2 ^ m = 2 * (A / 2 ^ (m + 1)) := by rw [pow_succ]; field_simp
    have h2 : 0 ≤ A / 2 ^ (m + 1) := by positivity
    rw [h1] at ih
    rw [Finset.sum_range_succ]
    generalize A / 2 ^ (m + 1) = D at *
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left h]
      rcases le_or_gt (2 * D) d with h3 | h3
      · linarith [ih.1 h3]
      · rw [ih.2 h3]; linarith
    · rw [ite_eq_right (not_le.2 h), ih.2 (by linarith), add_zero]

/-! ## The lower bound for the tree -/

section Lower

variable {m : ℕ} {W : Type v} [Fintype W] {H : SimpleGraph W} {l c : ℕ}

/-- The root of a small tree. -/
def root (i : Fin m) : ScaleVertex m := ⟨i, none⟩

/-- A hub of a small tree. -/
def hub (i : Fin m) (x : Fin (2 ^ (i.val + 1))) : ScaleVertex m := ⟨i, some (x, none)⟩

lemma hub_injective (i : Fin m) : Function.Injective (hub i) := fun x y h => by
  simpa [hub] using h

/-- A hub and its leaves. -/
noncomputable def star (i : Fin m) (x : Fin (2 ^ (i.val + 1))) : Finset (ScaleVertex m) :=
  Finset.univ.image fun y : Option (Fin (leaves (4 ^ m) (i.val + 1))) => ⟨i, some (x, y)⟩

lemma card_star (i : Fin m) (x : Fin (2 ^ (i.val + 1))) :
    (star i x).card = leaves (4 ^ m) (i.val + 1) + 1 := by
  rw [star, Finset.card_image_of_injective _ fun y z h => by simpa using h, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]

lemma star_spec (i : Fin m) (x : Fin (2 ^ (i.val + 1))) :
    ∀ y ∈ star i x, hub i x = y ∨ (scaleGraph m).Adj (hub i x) y := by
  intro y hy
  obtain ⟨_ | y, -, rfl⟩ := Finset.mem_image.1 hy
  · exact .inl rfl
  · exact .inr ⟨by simp [hub], .inr rfl⟩

lemma adj_root_hub (i : Fin m) (x : Fin (2 ^ (i.val + 1))) :
    (scaleGraph m).Adj (root i) (hub i x) := ⟨by simp [root, hub], .inr rfl⟩

/-- The degree of the first coordinate of a hub is large. -/
lemma hub_degree (hm : 2 ≤ m) (hc : 1 ≤ c)
    (f : Copy (scaleGraph m) (strongProduct (strongProduct H (pathGraph l)) (⊤ : SimpleGraph (Fin c))))
    (i : Fin m) (x : Fin (2 ^ (i.val + 1))) :
    (4 : ℝ) ^ m / (6 * c) / 2 ^ (i.val + 1) ≤ H.degree (f (hub i x)).1.1 + 1 := by
  have h1 := card_star_le f (hub i x) (star i x) (star_spec i x)
  rw [card_star] at h1
  have h2 : ((4 ^ m : ℕ) : ℝ) ≤ ((2 ^ (i.val + 2) * (3 * c * (H.degree (f (hub i x)).1.1 + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((scale_ineq hm i.2).trans (Nat.mul_le_mul_left _ h1))
  push_cast at h2
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_div, div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  ring

/-- **The claim in the written proof.** At least `2^i / (3 c)` vertices of `H` have large degree. -/
lemma card_large_ge (hm : 2 ≤ m) (hc : 1 ≤ c)
    (f : Copy (scaleGraph m) (strongProduct (strongProduct H (pathGraph l)) (⊤ : SimpleGraph (Fin c))))
    (i : Fin m) : 2 ^ (i.val + 1) ≤ 3 * c *
      (Finset.univ.filter fun v : W => (4 : ℝ) ^ m / (6 * c) / 2 ^ (i.val + 1) ≤ H.degree v + 1).card := by
  let S : Finset (ScaleVertex m) := Finset.univ.image (hub i)
  have h1 : S.card = 2 ^ (i.val + 1) := by
    rw [Finset.card_image_of_injective _ (hub_injective i), Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun y => (f y).1.1) (fun y hy => ?_) _
    fun v _ => card_fibre_le f (root i) S (fun y hy => ?_) v
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hub_degree hm hc f i x⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact adj_root_hub i x

/-- The lower bound for the sum of the degrees in `H`. -/
theorem scaleGraph_lower (hm : 2 ≤ m) (hc : 1 ≤ c) (h : InProduct (scaleGraph m) H l c) :
    (m : ℝ) * 4 ^ m / (36 * c ^ 2) ≤ Fintype.card W + 2 * Nat.card H.edgeSet := by
  obtain ⟨f⟩ := h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  let A : ℝ := 4 ^ m / (6 * c)
  have hA : 0 ≤ A := by positivity
  calc (m : ℝ) * 4 ^ m / (36 * c ^ 2)
      = ∑ i ∈ Finset.range m, A / (6 * c) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [A]
        field_simp
        norm_num
    _ ≤ ∑ i ∈ Finset.range m, ∑ v : W,
          (if A / 2 ^ (i + 1) ≤ H.degree v + 1 then A / 2 ^ (i + 1) / 2 else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := card_large_ge hm hc f ⟨i, Finset.mem_range.1 hi⟩
        have h2 : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h1
        push_cast at h2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change _ ≤ 3 * (c : ℝ) * ((Finset.univ.filter fun v : W =>
          A / 2 ^ (i + 1) ≤ H.degree v + 1).card : ℝ) at h2
        generalize ((Finset.univ.filter fun v : W =>
          A / 2 ^ (i + 1) ≤ H.degree v + 1).card : ℝ) = N at *
        have hp : (0 : ℝ) < 2 ^ (i + 1) := by positivity
        calc A / (6 * c) = A / (6 * c * 2 ^ (i + 1)) * 2 ^ (i + 1) := by field_simp
          _ ≤ A / (6 * c * 2 ^ (i + 1)) * (3 * c * N) := by gcongr
          _ = N * (A / 2 ^ (i + 1) / 2) := by field_simp; ring
    _ = ∑ v : W, ∑ i ∈ Finset.range m,
          (if A / 2 ^ (i + 1) ≤ H.degree v + 1 then A / 2 ^ (i + 1) / 2 else 0) := Finset.sum_comm
    _ ≤ ∑ v : W, ((H.degree v : ℝ) + 1) :=
        Finset.sum_le_sum fun v _ => sum_scales_le hA (by positivity) m
    _ = Fintype.card W + 2 * Nat.card H.edgeSet := by
        rw [Finset.sum_add_distrib, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges,
          Nat.card_eq_fintype_card, ← edgeFinset_card]
        simp [add_comm]

/-- The path-partition-width of the tree is at least `b / 12`. -/
lemma le_of_hasPathPartition (hm : 2 ≤ m) {w : ℕ} (h : HasPathPartition (scaleGraph m) w) :
    4 ^ m ≤ 12 * w := by
  let i : Fin m := ⟨0, by omega⟩
  have h1 := h.card_star_le (star_spec i ⟨0, by positivity⟩)
  rw [card_star] at h1
  have h2 := scale_ineq hm i.2
  simp only [i] at h1 h2
  omega

end Lower

/-! ## The theorems -/

/-- The tree in the written proof, with the vertices renamed to `0, …, n - 1`. -/
noncomputable def scaleTree (m : ℕ) : SimpleGraph (Fin (Fintype.card (ScaleVertex m))) :=
  (scaleGraph m).overFin rfl

/-- The renaming of the vertices. -/
noncomputable def scaleIso (m : ℕ) : scaleGraph m ≃g scaleTree m := (scaleGraph m).overFinIso rfl

lemma scaleTree_isTree {m : ℕ} (hm : 2 ≤ m) : (scaleTree m).IsTree :=
  (scaleIso m).isTree_iff.1 (scaleGraph_isTree (by omega))

lemma ppw_scaleTree_le (m : ℕ) : ppw (scaleTree m) ≤ 4 ^ m :=
  ppw_le_iff.2 ((scaleGraph_hasPathPartition m).of_isContained ⟨(scaleIso m).symm.toCopy⟩)

lemma le_ppw_scaleTree {m : ℕ} (hm : 2 ≤ m) : 4 ^ m ≤ 12 * ppw (scaleTree m) :=
  le_of_hasPathPartition hm ((ppw_le_iff.1 le_rfl).of_isContained ⟨(scaleIso m).toCopy⟩)

lemma scaleTree_lower {m : ℕ} (hm : 2 ≤ m) {c l : ℕ} (hc : 1 ≤ c) {W : Type v} [Fintype W]
    {H : SimpleGraph W} (h : InProduct (scaleTree m) H l c) :
    (m : ℝ) * 4 ^ m / (36 * c ^ 2) ≤ Fintype.card W + 2 * Nat.card H.edgeSet :=
  scaleGraph_lower hm hc (IsContained.trans ⟨(scaleIso m).toCopy⟩ h)

lemma logb_four_pow (m : ℕ) : Real.logb 2 (4 ^ m) = 2 * m := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- **The theorem.** Let `m ≥ 2` and `b = 4^m`. There is a tree `G` with at most `m b` vertices and
path-partition-width at most `b` such that, if `G` is contained in `H ⊠ P ⊠ K_c` for a path `P`, then
`|V(H)| + 2 |E(H)| ≥ m b / (36 c²) = b log₂ b / (72 c²)`, and if `H` is also planar, then
`|V(H)| ≥ b log₂ b / (504 c²)`. The same tree works for all `c`, `P` and `H`. The tree is planar and has
treewidth at most one, and its path-partition-width is at least `b / 12`. -/
theorem exists_tree (m : ℕ) (hm : 2 ≤ m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ m * 4 ^ m ∧ G.IsTree ∧ IsPlanar G ∧ treewidth G ≤ 1 ∧
      ppw G ≤ 4 ^ m ∧ 4 ^ m ≤ 12 * ppw G ∧
      ∀ (c l : ℕ), 1 ≤ c → ∀ (W : Type v) [Fintype W] (H : SimpleGraph W), InProduct G H l c →
        (m : ℝ) * 4 ^ m / (36 * c ^ 2) ≤ Fintype.card W + 2 * Nat.card H.edgeSet ∧
        (m : ℝ) * 4 ^ m / (36 * c ^ 2) = 4 ^ m * Real.logb 2 (4 ^ m) / (72 * c ^ 2) ∧
        (IsPlanar H → 4 ^ m * Real.logb 2 (4 ^ m) / (504 * c ^ 2) ≤ Fintype.card W) := by
  have hT := scaleTree_isTree hm
  refine ⟨_, scaleTree m, card_scaleVertex_le m, hT, isPlanar_of_isTree hT, ?_, ppw_scaleTree_le m,
    le_ppw_scaleTree hm, fun c l hc W _ H h => ?_⟩
  · exact treewidth_le_iff.2 ((scaleGraph_hasWidthAtMost (by omega)).of_embedding (scaleIso m).symm
      (scaleIso m).symm.injective fun x y hxy => (scaleIso m).symm.map_adj_iff.2 hxy)
  have h1 := scaleTree_lower hm hc h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [logb_four_pow]
  refine ⟨h1, by field_simp; norm_num, fun hH => ?_⟩
  have h2 : (Nat.card H.edgeSet : ℝ) ≤ 3 * Fintype.card W := by
    have := hH.card_edges_le
    rw [Nat.card_eq_fintype_card (α := W)] at this
    exact_mod_cast this
  have h3 : (4 : ℝ) ^ m * (2 * m) / (504 * c ^ 2) = m * 4 ^ m / (36 * c ^ 2) / 7 := by
    field_simp
    norm_num
  rw [h3]
  linarith

/-- The bound in terms of the path-partition-width, for graphs `H` with at most `D |V(H)|` edges. The
graphs `G` are trees of arbitrarily large path-partition-width. For planar `H` one can take `D = 3`. -/
theorem exists_tree_of_edge_bound (w : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧ w ≤ ppw G ∧
      ∀ (D : ℝ), 0 ≤ D → ∀ (c l : ℕ), 1 ≤ c → ∀ (W : Type v) [Fintype W] (H : SimpleGraph W),
        (Nat.card H.edgeSet : ℝ) ≤ D * Fintype.card W → InProduct G H l c →
        ppw G * Real.logb 2 (ppw G) / (72 * (1 + 2 * D) * c ^ 2) ≤ Fintype.card W := by
  obtain ⟨m, hm, hw⟩ : ∃ m, 2 ≤ m ∧ 12 * w ≤ 4 ^ m :=
    ⟨12 * w + 2, by omega, (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have h1 := ppw_scaleTree_le m
  have h2 := le_ppw_scaleTree hm
  refine ⟨_, scaleTree m, scaleTree_isTree hm, by omega, fun D hD c l hc W _ H hH h => ?_⟩
  have h3 := scaleTree_lower hm hc h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h4 : 0 < ppw (scaleTree m) := by
    have : 0 < 4 ^ m := by positivity
    omega
  have h5 : (0 : ℝ) < ppw (scaleTree m) := by exact_mod_cast h4
  have h6 : (ppw (scaleTree m) : ℝ) ≤ 4 ^ m := by exact_mod_cast h1
  have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) h5 h6
  have h8 : 0 ≤ Real.logb 2 (ppw (scaleTree m)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast h4)
  rw [logb_four_pow] at h7
  have h9 : (ppw (scaleTree m) : ℝ) * Real.logb 2 (ppw (scaleTree m)) ≤ 4 ^ m * (2 * m) := by gcongr
  rw [div_le_iff₀ (by positivity)] at h3 ⊢
  have h10 : ((Fintype.card W : ℝ) + 2 * Nat.card H.edgeSet) * (36 * c ^ 2) ≤
      (Fintype.card W + 2 * (D * Fintype.card W)) * (36 * c ^ 2) := by gcongr
  calc _ ≤ _ := h9
    _ = 2 * (m * 4 ^ m) := by ring
    _ ≤ 2 * ((Fintype.card W + 2 * (D * Fintype.card W)) * (36 * c ^ 2)) := by linarith
    _ = _ := by ring

/-- **The trivial lower bound is not tight.** If `G` is contained in `H ⊠ P ⊠ K_c`, then
`|V(H)| ≥ ppw(G) / c` by `InProduct.ppw_le`. For planar `H` and fixed `c` this is not tight up to a constant
factor, even for trees `G`. -/
theorem trivial_bound_not_tight (c K : ℕ) (hc : 1 ≤ c) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
      ∀ (l : ℕ) (W : Type v) [Fintype W] (H : SimpleGraph W), IsPlanar H → InProduct G H l c →
        K * ppw G < Fintype.card W := by
  have h0 : 0 < c ^ 2 := by positivity
  obtain ⟨n, G, -, hT, -, -, h1, -, h2⟩ := exists_tree.{v} (252 * c ^ 2 * (K + 1)) (by nlinarith)
  refine ⟨n, G, hT, fun l W _ H hH h => ?_⟩
  have h3 := (h2 c l hc W H h).2.2 hH
  rw [logb_four_pow] at h3
  generalize hb : 4 ^ (252 * c ^ 2 * (K + 1)) = b at h1
  have hb' : (4 : ℝ) ^ (252 * c ^ 2 * (K + 1)) = b := by rw [← hb]; push_cast; rfl
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h4 : (b : ℝ) * (2 * (252 * c ^ 2 * (K + 1) : ℕ)) / (504 * c ^ 2) = b * (K + 1) := by
    push_cast
    field_simp
    ring
  rw [hb', h4] at h3
  have h5 : b * (K + 1) ≤ Fintype.card W := by exact_mod_cast h3
  have h6 : 0 < b := by rw [← hb]; positivity
  nlinarith

/-- **Conjecture 27** of Hendrey and Wood, *Short paths in the planar graph product structure theorem*,
arXiv 2502.01927. There is an integer `c ≥ 1` such that for all integers `n, k, b ≥ 1` with `n ≤ k b`,
every planar graph `G` with `n` vertices, treewidth at most `k` and path-partition-width at most `b` is
contained in `H ⊠ P ⊠ K_c` for some planar graph `H` with treewidth at most `3` and at most `b` vertices
and some path `P` with at most `k` vertices. -/
def Conjecture27 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n k b : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ b → n ≤ k * b →
    ∀ G : SimpleGraph (Fin n), IsPlanar G → treewidth G ≤ k → ppw G ≤ b →
      ∃ (h : ℕ) (H : SimpleGraph (Fin h)) (l : ℕ),
        IsPlanar H ∧ treewidth H ≤ 3 ∧ h ≤ b ∧ l ≤ k ∧ InProduct G H l c

/-- Conjecture 27 fails for trees `G`, for paths `P` of any length and for all planar graphs `H` with at
most `b` vertices: for every `c` there are such `n`, `k`, `b` and one tree `G` that is in no such
product. -/
theorem not_conjecture27_trees (c : ℕ) (hc : 1 ≤ c) :
    ∃ (n k b : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ b ∧ n ≤ k * b ∧ G.IsTree ∧
      IsPlanar G ∧ treewidth G ≤ 1 ∧ ppw G ≤ b ∧
      ∀ (h : ℕ) (H : SimpleGraph (Fin h)) (l : ℕ), IsPlanar H → h ≤ b → ¬ InProduct G H l c := by
  have h0 : 0 < c ^ 2 := by positivity
  obtain ⟨n, G, hn, hT, hP, ht, h1, -, h2⟩ := exists_tree.{0} (252 * c ^ 2 + 1) (by omega)
  have hn0 : 1 ≤ n := by
    obtain ⟨x⟩ := hT.connected.nonempty
    exact (Nat.zero_le _).trans_lt x.2
  refine ⟨n, 252 * c ^ 2 + 1, 4 ^ (252 * c ^ 2 + 1), G, hn0, by omega, Nat.one_le_pow _ _ (by norm_num),
    hn, hT, hP, ht, h1, fun h H l hH hh hG => ?_⟩
  have h3 := (h2 c l hc _ H hG).2.2 hH
  rw [logb_four_pow, Fintype.card_fin] at h3
  have h4 : (h : ℝ) ≤ 4 ^ (252 * c ^ 2 + 1) := by exact_mod_cast hh
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_le_iff₀ (by positivity)] at h3
  have hb : (0 : ℝ) < 4 ^ (252 * c ^ 2 + 1) := by positivity
  push_cast at h3
  generalize (4 : ℝ) ^ (252 * c ^ 2 + 1) = b at *
  have h5 : (h : ℝ) * (504 * c ^ 2) ≤ b * (504 * c ^ 2) := by gcongr
  linarith

/-- **Conjecture 27 is false.** -/
theorem not_conjecture27 : ¬ Conjecture27 := by
  rintro ⟨c, hc, hC⟩
  obtain ⟨n, k, b, G, hn, hk, hb, hnk, -, hP, ht, hw, hG⟩ := not_conjecture27_trees c hc
  obtain ⟨h, H, l, hH, -, hh, -, hGH⟩ := hC n k b hn hk hb hnk G hP (ht.trans hk) hw
  exact hG h H l hH hh hGH

open SimpleGraph Equiv

/-- The next neighbour of `v` after `w` in a drawing of `K₄` in the plane. -/
def k4Turn : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

/-- The rotation of the darts of `K₄`. -/
def k4Next (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(d.fst, k4Turn d.fst d.snd), by
    have h : ∀ v w : Fin 4, v ≠ w → v ≠ k4Turn v w := by decide
    exact h _ _ d.adj⟩

lemma k4Next_iterate : ∀ d, k4Next (k4Next (k4Next d)) = d := by
  have h : ∀ v w : Fin 4, v ≠ w → k4Turn v (k4Turn v (k4Turn v w)) = w := by decide
  exact fun d => Dart.ext _ _ (Prod.ext rfl (h _ _ d.adj))

/-- A planar rotation system of `K₄`. -/
def k4Rotation : RotationSystem (⊤ : SimpleGraph (Fin 4)) where
  next := ⟨k4Next, fun d => k4Next (k4Next d), k4Next_iterate, k4Next_iterate⟩
  sameCycle_iff d e := by
    set σ : Perm (⊤ : SimpleGraph (Fin 4)).Dart :=
      ⟨k4Next, fun d => k4Next (k4Next d), k4Next_iterate, k4Next_iterate⟩ with hσ
    constructor
    · rintro ⟨i, rfl⟩
      have h1 : ∀ d, (σ d).fst = d.fst := fun d => rfl
      have h2 : ∀ d, (σ⁻¹ d).fst = d.fst := fun d => rfl
      induction i using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, h1]; exact ih
      | pred i ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, h2]; exact ih
    · intro h
      have key : ∀ v w x : Fin 4, v ≠ w → v ≠ x →
          x = w ∨ x = k4Turn v w ∨ x = k4Turn v (k4Turn v w) := by decide
      obtain ⟨⟨v, w⟩, hd⟩ := d
      obtain ⟨⟨v', x⟩, he⟩ := e
      obtain rfl : v = v' := h
      rcases key v w x hd he with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

/-- The definition of planarity also accepts graphs with cycles: `K₄` is planar. -/
theorem isPlanar_K4 : IsPlanar (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨k4Rotation, ?_⟩
  have hE : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    classical
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
    decide
  have := (connected_top (V := Fin 4)).preconnected.subsingleton_connectedComponent
  have hC : Nat.card (⊤ : SimpleGraph (Fin 4)).ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨connectedComponentMk _ 0⟩⟩
  have hI : IsEmpty {v : Fin 4 // ∀ w, ¬ (⊤ : SimpleGraph (Fin 4)).Adj v w} :=
    ⟨fun ⟨v, hv⟩ => by
      have h : ∀ v : Fin 4, ∃ w, v ≠ w := by decide
      obtain ⟨w, hw⟩ := h v
      exact hv w hw⟩
  -- a face is a triangle, and it is determined by the vertex that is not on it
  have hstep : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      k4Turn (k4Rotation.face d).fst (k4Rotation.face d).snd = k4Turn d.fst d.snd := by
    have h : ∀ v w : Fin 4, v ≠ w → k4Turn w (k4Turn w v) = k4Turn v w := by decide
    exact fun d => h _ _ d.adj
  have hface : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart,
      k4Rotation.face.SameCycle d e ↔ k4Turn d.fst d.snd = k4Turn e.fst e.snd := by
    refine fun d e => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
      clear h
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Perm.mul_apply, hstep]; exact ih
    · have key : ∀ v w x y : Fin 4, v ≠ w → x ≠ y → k4Turn v w = k4Turn x y →
          (x = v ∧ y = w) ∨ (x = w ∧ y = k4Turn w v) ∨
            (x = k4Turn w v ∧ y = k4Turn (k4Turn w v) w) := by decide
      rcases key _ _ _ _ d.adj e.adj h with h | h | h
      · exact ⟨0, Dart.ext _ _ (Prod.ext h.1.symm h.2.symm)⟩
      · exact ⟨1, Dart.ext _ _ (Prod.ext h.1.symm h.2.symm)⟩
      · exact ⟨2, Dart.ext _ _ (Prod.ext h.1.symm h.2.symm)⟩
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid k4Rotation.face)) = 4 := by
    refine Eq.trans ?_ (Nat.card_fin 4)
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun d => k4Turn d.fst d.snd) fun d e h => (hface d e).1 h) ⟨?_, ?_⟩)
    · intro a b
      induction a, b using Quotient.inductionOn₂ with | _ d e
      exact fun h => Quotient.sound ((hface d e).2 h)
    · have h : ∀ x : Fin 4, ∃ v w : Fin 4, v ≠ w ∧ k4Turn v w = x := by decide
      intro x
      obtain ⟨v, w, hvw, hx⟩ := h x
      exact ⟨Quotient.mk _ ⟨(v, w), hvw⟩, hx⟩
  rw [RotationSystem.numFaces, hF, hE, hC, Nat.card_of_isEmpty (α := {v // _}), Nat.card_fin]

end ProductStructureSizeOfH
