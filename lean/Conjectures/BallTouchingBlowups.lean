import Conjectures.BallTouchingBlowups.Grid

/-!
# Touching graphs of balls in blowups of apex-forests

The main results of `results/ball-touching-graph-blowups`.

* `fat_body_blowup` is Theorem 1. The intersection graph of `n` fat convex bodies of bounded ply in
  dimension `d ≥ 2` is contained in the strong product of an apex-forest and a complete graph with at
  most `C * n ^ (1 - 1/d)` vertices.
* `ball_blowup` is the case of the touching graphs of balls with disjoint interiors.
* `nearest_neighbour_blowup` is Remark 1, on the graphs of `k` nearest neighbours.

Theorem 2 is `HasCuts.exists_treePartition`, and Lemma 1 is `hasCuts_fatGraph`. The order is best
possible by `grid_le`, and `ApexForest.treewidthLE_two` bounds the treewidth of an apex-forest.
`isContained_strongProduct_iff` relates the maps `f` in the theorems to strong products.
-/

namespace BallTouchingBlowups

open Real Metric
open scoped Classical

/-- **Theorem 1** of the written proof. The constant `C` depends only on the dimension `d`, the bound
`k` for the ply and the shape bound `α`. The map `f` puts at most `b` bodies on every vertex of the
apex-forest `H`, and bodies with a common point go to equal or adjacent vertices. -/
theorem fat_body_blowup (d k : ℕ) (α : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) (ha : 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Fin n → Set (Space d)),
      (∀ i, Fat α (A i)) →
      (∀ x : Space d, (Finset.univ.filter fun i => x ∈ interior (A i)).card ≤ k) →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin n → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) ∧
        (∀ i j, (A i ∩ A j).Nonempty → f i = f j ∨ H.Adj (f i) (f j)) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := (hasCuts_fatGraph.{0} d k α hd hk ha).exists_blowup (by exact_mod_cast hd)
  refine ⟨C, hC, fun n A hA hply => ?_⟩
  let G : SimpleGraph (Fin n) :=
    { Adj i j := i ≠ j ∧ (A i ∩ A j).Nonempty
      symm := ⟨fun i j h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  obtain ⟨q, b, H, f, h1, h2, h3, h4⟩ := h (Fin n) G ⟨inferInstance, A, hA, fun x => by
    rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hply x, fun _ _ => Iff.rfl⟩
  refine ⟨q, b, H, f, h1, h2, fun i j hij => ?_, by rwa [Fintype.card_fin] at h4⟩
  by_cases h5 : i = j
  · exact .inl (h5 ▸ rfl)
  · exact h3 i j ⟨h5, hij⟩

lemma fat_closedBall {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 < r) : Fat 2 (closedBall x r) := by
  refine ⟨isCompact_closedBall x r, convex_closedBall x r,
    ⟨x, ball_subset_interior_closedBall (mem_ball_self hr)⟩, x, closedBall_subset_closedBall ?_⟩
  linarith [diam_closedBall (x := x) hr.le]

lemma interior_closedBall_space {d : ℕ} (hd : 1 ≤ d) (x : Space d) (r : ℝ) :
    interior (closedBall x r) = ball x r := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact interior_closedBall' x r

/-- The touching graphs of `n` balls of any radii with disjoint interiors, in every dimension
`d ≥ 2`. The case `d = 3` is the question of Dvořák and Wood. -/
theorem ball_blowup (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Space d) (r : Fin n → ℝ), (∀ i, 0 < r i) →
      (Pairwise fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin n → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) ∧
        (∀ i j, (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty →
          f i = f j ∨ H.Adj (f i) (f j)) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := fat_body_blowup d 1 2 hd le_rfl le_rfl
  refine ⟨C, hC, fun n x r hr hdis => h n _ (fun i => fat_closedBall (x i) (hr i)) fun y => ?_⟩
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  have hi := (Finset.mem_filter.1 hi).2
  have hj := (Finset.mem_filter.1 hj).2
  rw [interior_closedBall_space (by omega)] at hi hj
  by_contra hij
  exact Set.disjoint_left.1 (hdis hij) hi hj

/-! ## Nearest neighbours -/

/-- `N` gives for every point `x i` a set of `k` nearest other points. Ties are broken in any way. -/
def IsNearest {d n : ℕ} (k : ℕ) (x : Fin n → Space d) (N : Fin n → Finset (Fin n)) : Prop :=
  ∀ i, (N i).card = k ∧ i ∉ N i ∧ ∀ j ∈ N i, ∀ l ∉ N i, l ≠ i → dist (x i) (x j) ≤ dist (x i) (x l)

/-- Two points in a narrow cone: the farther one is closer to the other point than to the apex. -/
lemma dist_lt_of_cone {d : ℕ} {u v e : Space d} (hv : v ≠ 0) (huv : ‖v‖ ≤ ‖u‖)
    (h1 : ‖‖u‖⁻¹ • u - e‖ < 1 / 2) (h2 : ‖‖v‖⁻¹ • v - e‖ < 1 / 2) : ‖u - v‖ < ‖u‖ := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu0 : 0 < ‖u‖ := hv0.trans_le huv
  set u' := ‖u‖⁻¹ • u with hu'
  set v' := ‖v‖⁻¹ • v with hv'
  have hu1 : ‖u‖ • u' = u := by rw [hu', smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
  have hv1 : ‖v‖ • v' = v := by rw [hv', smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
  have hun : ‖u'‖ = 1 := by rw [hu', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
  have h3 : ‖u' - v'‖ < 1 := by
    have : u' - v' = (u' - e) - (v' - e) := by abel
    rw [this]; linarith [norm_sub_le (u' - e) (v' - e)]
  have h4 : u - v = (‖u‖ - ‖v‖) • u' + ‖v‖ • (u' - v') := by
    nth_rewrite 1 [← hu1, ← hv1]
    rw [sub_smul, smul_sub]; abel
  rw [h4]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul (‖u‖ - ‖v‖), norm_smul ‖v‖, hun, Real.norm_of_nonneg (sub_nonneg.2 huv), norm_norm]
  nlinarith

/-- **Remark 1** of the written proof. The graph that joins every one of `n` distinct points to `k`
nearest points is contained in the strong product of an apex-forest and a complete graph with at
most `C * n ^ (1 - 1/d)` vertices, where `C` depends only on `d` and `k`. -/
theorem nearest_neighbour_blowup (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Space d) (N : Fin n → Finset (Fin n)),
      Function.Injective x → IsNearest k x N →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin n → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) ∧
        (∀ i, ∀ j ∈ N i, f i = f j ∨ H.Adj (f i) (f j)) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨t, -, ht, ht2⟩ := (isCompact_sphere (0 : Space d) 1).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 2)
  lift t to Finset (Space d) using ht
  obtain ⟨C, hC, h⟩ := fat_body_blowup d (t.card * k + 1) 2 hd (by omega) le_rfl
  refine ⟨C, hC, fun n x N hx hN => ?_⟩
  -- the distance to the farthest one of the nearest points
  have hr : ∀ i, ∃ j ∈ N i, ∀ l ∈ N i, dist (x i) (x l) ≤ dist (x i) (x j) := fun i =>
    (N i).exists_max_image _ (Finset.card_pos.1 (by rw [(hN i).1]; omega))
  choose g hg hg2 using hr
  have hpos : ∀ i, 0 < dist (x i) (x (g i)) := fun i =>
    dist_pos.2 fun h => (hN i).2.1 (by
      have h1 := hg i
      rwa [← hx h] at h1)
  -- the interior of a ball contains fewer than `k` other points
  have hfew : ∀ i, ∀ S : Finset (Fin n), i ∉ S →
      (∀ j ∈ S, dist (x i) (x j) < dist (x i) (x (g i))) → S.card < k := by
    intro i S hi hS
    rw [← (hN i).1]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, ?_⟩)
    · by_contra h1
      exact absurd (hS j hj) (not_lt.2 ((hN i).2.2 _ (hg i) j h1 fun h => hi (h ▸ hj)))
    · rintro rfl
      exact lt_irrefl _ (hS _ (hg i))
  obtain ⟨q, b, H, f, h1, h2, h3, h4⟩ := h n (fun i => closedBall (x i) (dist (x i) (x (g i))))
    (fun i => fat_closedBall _ (hpos i)) fun z => by
      set S := Finset.univ.filter fun i =>
        z ∈ interior (closedBall (x i) (dist (x i) (x (g i)))) with hS
      have hSz : ∀ i ∈ S, dist (x i) z < dist (x i) (x (g i)) := fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        rw [interior_closedBall_space (by omega), mem_ball'] at this
        exact this
      let cone : Space d → Finset (Fin n) := fun e =>
        S.filter fun i => x i ≠ z ∧ ‖‖x i - z‖⁻¹ • (x i - z) - e‖ < 1 / 2
      have hcone : ∀ e, (cone e).card ≤ k := by
        intro e
        rcases (cone e).eq_empty_or_nonempty with h0 | h0
        · rw [h0]; simp
        obtain ⟨i, hi, hi2⟩ := (cone e).exists_max_image (fun i => ‖x i - z‖) h0
        have h5 := hfew i ((cone e).erase i) (Finset.notMem_erase _ _) fun j hj => by
          obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
          obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
          obtain ⟨hi1, -, hi3⟩ := Finset.mem_filter.1 hi
          have h6 := dist_lt_of_cone (sub_ne_zero.2 hj2) (hi2 j hj) hi3 hj3
          rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm] at h6
          exact h6.trans (hSz i hi1)
        rw [Finset.card_erase_of_mem hi] at h5
        omega
      have hcov : S ⊆ (t.biUnion cone) ∪ Finset.univ.filter fun i => x i = z := by
        intro i hi
        by_cases hz : x i = z
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hz⟩)
        have h6 : ‖x i - z‖⁻¹ • (x i - z) ∈ sphere (0 : Space d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))]
        obtain ⟨e, he, h7⟩ := Set.mem_iUnion₂.1 (ht2 h6)
        rw [mem_ball, dist_eq_norm] at h7
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨e, he, Finset.mem_filter.2 ⟨hi, hz, h7⟩⟩)
      refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
      refine Nat.add_le_add (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => hcone e) ?_
      refine Finset.card_le_one.2 fun i hi j hj => hx ?_
      rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
  refine ⟨q, b, H, f, h1, h2, fun i j hij => h3 i j ⟨x j, ?_, ?_⟩, h4⟩
  · rw [mem_closedBall']; exact hg2 i j hij
  · exact mem_closedBall_self (hpos j).le

/-- The answer to the question of Dvořák and Wood in the form in which they ask it, in every dimension
`d ≥ 2`. The touching graph `G` of `n` balls with disjoint interiors is contained in the strong product
of a graph `H` of treewidth at most two and a complete graph with `b ≤ C * n ^ (1 - 1/d)` vertices. -/
theorem touchingGraph_isContained (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Space d) (r : Fin n → ℝ) (G : SimpleGraph (Fin n)),
      (∀ i, 0 < r i) →
      (Pairwise fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) →
      (∀ i j, G.Adj i j ↔ i ≠ j ∧ (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)), TreewidthLE H 2 ∧
        G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin b))) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := ball_blowup d hd
  refine ⟨C, hC, fun n x r G hr hdis hG => ?_⟩
  obtain ⟨q, b, H, f, h1, h2, h3, h4⟩ := h n x r hr hdis
  exact ⟨q, b, H, h1.treewidthLE_two, (isContained_strongProduct_iff G H b).2
    ⟨f, fun j => by convert h2 j, fun i j hij => h3 i j ((hG i j).1 hij).2⟩, h4⟩

end BallTouchingBlowups
