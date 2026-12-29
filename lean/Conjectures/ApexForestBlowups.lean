import Conjectures.ApexForestBlowups.LemmaOne
import Conjectures.ApexForestBlowups.Host
import Conjectures.PlanarFanBlowups.Minors

/-!
# Minor-closed classes in blowups of apex-forests

Formalization of the results in `results/apex-forest-blowups/PROOF.md`.

* `exists_treePartition`: Theorem 2. For every proper minor-closed class there is a constant `c` such that
  every `n`-vertex graph in the class has a set `X` of at most `c √n` vertices for which `G - X` has a
  tree-partition of width at most `c √n`.
* `apex_forest_blowups`: Theorem 1. Such a graph is contained in the strong product of an apex-forest and a
  complete graph with at most `c √n` vertices.
* `blowupTreewidth_le_two`, `blowupTreewidth_eq_two_iff`: the corollary. The number `f(𝒢)` is at most two,
  and it is two exactly if the class has unbounded treewidth.
* `blowupTreewidth_le_one_iff`: `f(𝒢) ≤ 1` exactly if the class has bounded treewidth.
* `blowupTreewidth_noMinor_eq_two`: `f(𝒢) = 2` for the graphs without a `K_t` minor, if `t ≥ 5`.
* `forest_blowup_lower`: the first part of Remark 2. An apex is needed, even for planar graphs. The
  second part is `PlanarFanBlowups.planar_fan_blowups`.

Lemma 1 is in `Conjectures.ApexForestBlowups.LemmaOne`. The rounds of cuts and the tree-partition are in
`Conjectures.BallTouchingBlowups`, where they are done for all classes that have cuts of an exponent `p ≥ 2`.
No published theorem is assumed. The excluded grid theorem, which is behind the statement about bounded
treewidth, is proved in `Conjectures.ApexForestBlowups.GridTheorem`.
-/

namespace ApexForestBlowups

open Finset
open scoped Classical

open PathwidthFourBlowups KrillMinorClass
open BallTouchingBlowups (ApexForest strongProduct isContained_strongProduct_iff)
open NearestNeighbourProducts (HasWidthAtMost treewidth treewidth_le_iff)

/-! ## Theorems 1 and 2 -/

/-- **Theorem 2.** For every proper minor-closed class `𝒢` there is a constant `c` such that every
`n`-vertex graph `G` in `𝒢` has a set `X` of at most `c √n` vertices for which `G - X` has a tree-partition
of width at most `c √n`. The tree-partition is given by a map `f` to the nodes of a tree `T`. -/
theorem exists_treePartition {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (X : Finset (Fin n)) (q : ℕ) (T : SimpleGraph (Fin q)) (f : {v // v ∉ X} → Fin q),
        (X.card : ℝ) ≤ c * √n ∧ T.IsTree ∧
        (∀ u v : {v // v ∉ X}, G.Adj u v → f u = f v ∨ T.Adj (f u) (f v)) ∧
        ∀ t, ((univ.filter fun v => f v = t).card : ℝ) ≤ c * √n := by
  obtain ⟨h, hh⟩ := h𝒢.exists_noMinor
  obtain ⟨c, hc, H⟩ := (hasCuts_noMinor.{0} h).exists_treePartition le_rfl
  refine ⟨c, hc, fun n G hG => ?_⟩
  have h1 : ((Fintype.card (Fin n) : ℕ) : ℝ) ^ (1 - 1 / 2 : ℝ) = √n := by
    rw [Fintype.card_fin, Real.sqrt_eq_rpow]; norm_num
  have h2 := H (Fin n) G (hh n G hG)
  rw [h1] at h2
  obtain ⟨X, q, T, f, h3, h4, h5, h6⟩ := h2
  exact ⟨X, q, T, f, h3, h4, h5, fun t => by convert h6 t⟩

/-- **Theorem 1.** For every proper minor-closed class `𝒢` there is a constant `c` such that every
`n`-vertex graph in `𝒢` is contained in `H ⊠ K_m` for some apex-forest `H` and some `m ≤ c √n`. -/
theorem apex_forest_blowups {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ), ApexForest H ∧ (m : ℝ) ≤ c * √n ∧
        G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin m))) := by
  obtain ⟨h, hh⟩ := h𝒢.exists_noMinor
  obtain ⟨c, hc, H⟩ := (hasCuts_noMinor.{0} h).exists_blowup le_rfl
  refine ⟨c, hc, fun n G hG => ?_⟩
  have h1 : ((Fintype.card (Fin n) : ℕ) : ℝ) ^ (1 - 1 / 2 : ℝ) = √n := by
    rw [Fintype.card_fin, Real.sqrt_eq_rpow]; norm_num
  obtain ⟨q, m, H, f, h2, h3, h4, h5⟩ := H (Fin n) G (hh n G hG)
  exact ⟨q, H, m, h2, h1 ▸ h5, (isContained_strongProduct_iff G H m).2 ⟨f, fun j => by convert h3 j, h4⟩⟩

/-! ## The number `f(𝒢)` -/

/-- There is a constant `c` such that every `n`-vertex graph in `𝒢` is contained in `H ⊠ K_m` for some graph
`H` of treewidth at most `k` and some `m ≤ c √n`. -/
def HasSqrtBlowups (𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (k : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ), treewidth H ≤ k ∧ (m : ℝ) ≤ c * √n ∧
      G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin m)))

/-- The number `f(𝒢)` of the written proof: the least `k` for which `HasSqrtBlowups 𝒢 k` holds. -/
noncomputable def blowupTreewidth (𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : ℕ :=
  sInf {k | HasSqrtBlowups 𝒢 k}

/-- The treewidth of the graphs in `𝒢` is bounded. -/
def HasBoundedTreewidth (𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∃ w : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G → treewidth G ≤ w

/-- An apex-forest has treewidth at most two. -/
lemma treewidth_le_two {q : ℕ} {H : SimpleGraph (Fin q)} (hH : ApexForest H) : treewidth H ≤ 2 := by
  obtain ⟨ι, hι, T, β, h, hβ⟩ := hH.treewidthLE_two
  refine treewidth_le_iff.2 ⟨ι, hι, ⟨T, h.isTree, β, fun v => ?_, h.edge⟩, hβ⟩
  obtain ⟨t, ht⟩ := h.cover v
  exact { preconnected := h.conn v, nonempty := ⟨⟨t, ht⟩⟩ }

/-- `HasSqrtBlowups 𝒢 2` holds for every proper minor-closed class. -/
theorem hasSqrtBlowups_two {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) :
    HasSqrtBlowups 𝒢 2 := by
  obtain ⟨c, -, H⟩ := apex_forest_blowups h𝒢
  refine ⟨c, fun n G hG => ?_⟩
  obtain ⟨q, H, m, h1, h2⟩ := H n G hG
  exact ⟨q, H, m, treewidth_le_two h1, h2⟩

/-- **Corollary, first part.** `f(𝒢) ≤ 2` for every proper minor-closed class `𝒢`. -/
theorem blowupTreewidth_le_two {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) : blowupTreewidth 𝒢 ≤ 2 := Nat.sInf_le (hasSqrtBlowups_two h𝒢)

/-- The minimum in the definition of `f(𝒢)` is attained. -/
theorem blowupTreewidth_le_iff {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) {k : ℕ} : blowupTreewidth 𝒢 ≤ k ↔ HasSqrtBlowups 𝒢 k := by
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨c, hc⟩ : HasSqrtBlowups 𝒢 (blowupTreewidth 𝒢) :=
    Nat.sInf_mem (s := {k | HasSqrtBlowups 𝒢 k}) ⟨2, hasSqrtBlowups_two h𝒢⟩
  refine ⟨c, fun n G hG => ?_⟩
  obtain ⟨q, H, m, h1, h2⟩ := hc n G hG
  exact ⟨q, H, m, h1.trans h, h2⟩

/-! ## Bounded treewidth -/

/-- Bounded treewidth gives `f(𝒢) ≤ 1`. Here `𝒢` is any class of graphs. -/
theorem HasBoundedTreewidth.hasSqrtBlowups_one {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : HasBoundedTreewidth 𝒢) : HasSqrtBlowups 𝒢 1 := by
  obtain ⟨w, hw⟩ := h𝒢
  refine ⟨24 * (w + 1), fun n G hG => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⊥, 0, treewidth_le_iff.2 (NearestNeighbourProducts.hasWidthAtMost_of_card _ (by simp)),
      by simp, (isContained_strongProduct_iff G _ 0).2 ⟨id, fun j => j.elim0, fun u => u.elim0⟩⟩
  have hr : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 hn
  have hn2 : n ≤ 4 * (Nat.sqrt n * Nat.sqrt n) := by
    have h1 := Nat.sqrt_lt'.1 (Nat.lt_succ_self (Nat.sqrt n))
    nlinarith
  obtain ⟨f, h1, h2⟩ := exists_star_host (treewidth_le_iff.1 (hw n G hG))
    (r := Nat.sqrt n) (b := 24 * (w + 1) * Nat.sqrt n) hr (Nat.le_mul_of_pos_left _ (by omega)) (by
      rw [Fintype.card_fin]
      calc 6 * (w + 1) * n ≤ 6 * (w + 1) * (4 * (Nat.sqrt n * Nat.sqrt n)) :=
            Nat.mul_le_mul_left _ hn2
        _ = _ := by ring)
  let e := Fintype.equivFin (Option (Finset (Fin n)))
  refine ⟨_, (star (Finset (Fin n))).comap e.symm, 24 * (w + 1) * Nat.sqrt n,
    treewidth_le_iff.2 ((star_width _).of_embedding e.symm e.symm.injective fun _ _ h => h), ?_,
    (isContained_strongProduct_iff G _ _).2
      ⟨fun v => e (f v), fun j => ?_, fun u v huv => ?_⟩⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)
  · refine le_trans (le_of_eq ?_) (h1 (e.symm j))
    congr 1
    ext v
    simp [e.eq_symm_apply]
  · refine (h2 u v huv).imp (congrArg e) fun h => ?_
    change (star _).Adj (e.symm (e _)) (e.symm (e _))
    rwa [e.symm_apply_apply, e.symm_apply_apply]

/-- A minor-closed class of unbounded treewidth contains all minors of grids. This is a form of the excluded
grid theorem. -/
theorem mem_of_isMinor_grid {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢)
    (hw : ¬ HasBoundedTreewidth 𝒢) {m g : ℕ} {F : SimpleGraph (Fin m)} (hF : IsMinor F (grid g)) :
    𝒢 m F := by
  obtain ⟨w, hgrid⟩ := excluded_grid.{0} g
  by_contra hmF
  refine hw ⟨w, fun n G hG => treewidth_le_iff.2 (hgrid fun h => hmF ?_)⟩
  exact h𝒢.minor m n F G hG (isMinor_trans hF h)

/-- The graph `wall k` on the vertex set `{0, …, 2 k ^ 3}`. -/
noncomputable def wallFin (k : ℕ) : SimpleGraph (Fin (2 * k ^ 3 + 1)) :=
  (wall k).comap (Fintype.equivFinOfCardEq (card_wall k)).symm

lemma isMinor_wallFin (k : ℕ) : IsMinor (wallFin k) (grid (k ^ 3 + k + 2)) :=
  isMinor_trans (isMinor_of_injective _ (Fintype.equivFinOfCardEq (card_wall k)).symm.injective
    fun _ _ h => h) (isMinor_wall k)

lemma wallFin_lower {k q m : ℕ} {H : SimpleGraph (Fin q)}
    (hH : ∀ x a b, H.Adj x a → H.Adj x b → Reach H {v | v ≠ x} a b → a = b)
    (h : (wallFin k).IsContained (strongProduct H (⊤ : SimpleGraph (Fin m)))) : k ^ 2 ≤ 2 * m := by
  obtain ⟨f, h1, h2⟩ := (isContained_strongProduct_iff _ H m).1 h
  let e := Fintype.equivFinOfCardEq (card_wall k)
  refine wall_lower hH (fun v => f (e v)) (fun x => ?_) fun u v huv => h2 _ _ ?_
  · refine (card_le_card_of_injOn e (fun v hv => ?_) e.injective.injOn).trans (h1 x)
    simpa using hv
  · change (wall k).Adj (e.symm (e u)) (e.symm (e v))
    rwa [e.symm_apply_apply, e.symm_apply_apply]

/-- `f(𝒢) ≤ 1` gives bounded treewidth. -/
theorem HasSqrtBlowups.hasBoundedTreewidth {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) (h : HasSqrtBlowups 𝒢 1) : HasBoundedTreewidth 𝒢 := by
  by_contra hw
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt (12 * c ^ 2)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast hk0 : 0 < k)
  obtain ⟨q, H, m, h1, h2, h3⟩ := hc _ _ (mem_of_isMinor_grid h𝒢 hw (isMinor_wallFin k))
  have h4 : ((k : ℝ)) ^ 2 ≤ 2 * m := by
    exact_mod_cast wallFin_lower (fun _ _ _ => eq_of_reach (treewidth_le_iff.1 h1)) h3
  have h5 : ((k : ℝ) ^ 2) ^ 2 ≤ (2 * (c * √((2 * k ^ 3 + 1 : ℕ) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h5
  push_cast at h5
  have h6 : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hk1
  have h7 : c ^ 2 * (2 * (k : ℝ) ^ 3 + 1) ≤ c ^ 2 * (3 * k ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have h8 : 12 * c ^ 2 * (k : ℝ) ^ 3 < k * k ^ 3 := mul_lt_mul_of_pos_right hk (by positivity)
  nlinarith

/-- `f(𝒢) ≤ 1` if and only if `𝒢` has bounded treewidth. The written proof cites this. -/
theorem blowupTreewidth_le_one_iff {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) : blowupTreewidth 𝒢 ≤ 1 ↔ HasBoundedTreewidth 𝒢 :=
  (blowupTreewidth_le_iff h𝒢).trans
    ⟨fun h => h.hasBoundedTreewidth h𝒢, fun h => h.hasSqrtBlowups_one⟩

/-- **Corollary, second part.** `f(𝒢) = 2` if and only if `𝒢` has unbounded treewidth. -/
theorem blowupTreewidth_eq_two_iff {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) : blowupTreewidth 𝒢 = 2 ↔ ¬ HasBoundedTreewidth 𝒢 := by
  rw [← blowupTreewidth_le_one_iff h𝒢]
  have := blowupTreewidth_le_two h𝒢
  omega

/-- The case of the graphs without a `K_t` minor. -/
theorem blowupTreewidth_noMinor_le_two (t : ℕ) :
    blowupTreewidth (fun _ G => NoMinor t G) ≤ 2 :=
  blowupTreewidth_le_two (isProperMinorClosed_noMinor t)

/-! ## An apex is needed -/

/-- A grid is contained in a finite subgraph of the square lattice. -/
lemma isMinor_pendantGrid (g : ℕ) : ∃ B : Finset (ℤ × ℤ),
    IsMinor (grid g) (PlanarFanBlowups.pendantGrid B (Empty.elim : Empty → ℤ × ℤ)) := by
  let p : Fin g × Fin g → ℤ × ℤ := fun x => ((x.1 : ℕ), (x.2 : ℕ))
  refine ⟨univ.image p, isMinor_of_injective
    (fun x => .inl ⟨p x, mem_image_of_mem _ (mem_univ _)⟩) (fun x y h => ?_) fun x y h => ?_⟩
  · have h1 : p x = p y := congrArg Subtype.val (Sum.inl_injective h)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Prod.ext (Fin.ext (Nat.cast_injective h2)) (Fin.ext (Nat.cast_injective h3))
  · have key : ∀ i j : Fin g, (SimpleGraph.pathGraph g).Adj i j →
        |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| = 1 := fun i j hij => by
      rcases SimpleGraph.pathGraph_adj.1 hij with h | h
      · rw [abs_sub_comm, abs_eq one_pos.le]; left; omega
      · rw [abs_eq one_pos.le]; left; omega
    change PlanarFanBlowups.GridAdj (p x) (p y)
    rcases SimpleGraph.boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := key _ _ h1
      simp only [PlanarFanBlowups.GridAdj, p, h2]
      tauto
    · have := key _ _ h1
      simp only [PlanarFanBlowups.GridAdj, p, h2]
      tauto

/-- **Remark 2, first part.** For every `k ≥ 1` there is a planar graph with `n = 2 k ^ 3 + 1` vertices such
that `n ^ (2 / 3) ≤ 8 m` whenever the graph is contained in `H ⊠ K_m` for a forest `H`. Planarity is stated
by the excluded minors `K₅` and `K₃,₃`. -/
theorem forest_blowup_lower (k : ℕ) (hk : 1 ≤ k) : ∃ G : SimpleGraph (Fin (2 * k ^ 3 + 1)),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
    ∀ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ), H.IsAcyclic →
      G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin m))) →
        ((2 * k ^ 3 + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 8 * m := by
  obtain ⟨B, hB⟩ := isMinor_pendantGrid (k ^ 3 + k + 2)
  have hG := isMinor_trans (isMinor_wallFin k) hB
  refine ⟨wallFin k, fun h => PlanarFanBlowups.not_isMinor_completeGraph (isMinor_trans h hG),
    fun h => PlanarFanBlowups.not_isMinor_completeBipartiteGraph (isMinor_trans h hG),
    fun q H m hH h => ?_⟩
  have h1 : ((k : ℝ)) ^ 2 ≤ 2 * m := by
    exact_mod_cast wallFin_lower (fun _ _ _ => eq_of_reach_of_isAcyclic hH) h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hk1
  calc ((2 * k ^ 3 + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ ((2 * k : ℝ) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
        push_cast
        rw [mul_pow]
        linarith
    _ = (2 * k) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        norm_num
    _ ≤ 8 * m := by rw [mul_pow]; linarith

open PathwidthFourBlowups KrillMinorClass
open NearestNeighbourProducts (treewidth_le_iff)

/-- The planar graphs of the lower bound have no `K_t` minor for `t ≥ 5`. -/
lemma noMinor_wallFin {t : ℕ} (ht : 5 ≤ t) (k : ℕ) : NoMinor t (wallFin k) := fun h => by
  obtain ⟨B, hB⟩ := isMinor_pendantGrid (k ^ 3 + k + 2)
  exact PlanarFanBlowups.not_isMinor_completeGraph
    (isMinor_trans (isMinor_trans (isMinor_of_injective _ (Fin.castLE_injective ht)
      fun _ _ hab => fun e => hab (Fin.castLE_injective ht e)) h)
      (isMinor_trans (isMinor_wallFin k) hB))

/-- For `t ≥ 5` the graphs without a `K_t` minor have `f(𝒢) = 2`. So treewidth two is best possible
in `blowupTreewidth_noMinor_le_two`. -/
theorem blowupTreewidth_noMinor_eq_two {t : ℕ} (ht : 5 ≤ t) :
    blowupTreewidth (fun _ G => NoMinor t G) = 2 := by
  refine (blowupTreewidth_eq_two_iff (isProperMinorClosed_noMinor t)).2 fun hw => ?_
  obtain ⟨c, hc⟩ := hw.hasSqrtBlowups_one
  obtain ⟨k, hk⟩ := exists_nat_gt (12 * c ^ 2)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast hk0 : 0 < k)
  obtain ⟨q, H, m, h1, h2, h3⟩ := hc _ _ (noMinor_wallFin ht k)
  have h4 : ((k : ℝ)) ^ 2 ≤ 2 * m := by
    exact_mod_cast wallFin_lower (fun _ _ _ => eq_of_reach (treewidth_le_iff.1 h1)) h3
  have h5 : ((k : ℝ) ^ 2) ^ 2 ≤ (2 * (c * √((2 * k ^ 3 + 1 : ℕ) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h5
  push_cast at h5
  have h6 : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hk1
  have h7 : c ^ 2 * (2 * (k : ℝ) ^ 3 + 1) ≤ c ^ 2 * (3 * k ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have h8 : 12 * c ^ 2 * (k : ℝ) ^ 3 < k * k ^ 3 := mul_lt_mul_of_pos_right hk (by positivity)
  nlinarith

end ApexForestBlowups
