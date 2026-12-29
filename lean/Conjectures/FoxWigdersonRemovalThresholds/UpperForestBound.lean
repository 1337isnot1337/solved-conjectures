import Conjectures.FoxWigdersonRemovalThresholds.UpperForest

/-!
# The chromatic threshold when the decomposition family contains a forest

If deleting `p + 1` independent sets from `H` leaves a forest, then the chromatic threshold of `H`
is at most `(2 p + 1) / (2 p + 3)`. Every edge of an `H`-free graph with large minimum degree is
heavy (it has many common neighbours in all clusters of a clique with `p + 1` vertices) or light, and
the two lemmas of the previous file bound the chromatic number of both parts.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

section Common

variable {V κ : Type} [Fintype V] [Fintype κ] {G : SimpleGraph V} {Q : κ → Finset V}
  {R : SimpleGraph κ} {d η : ℝ}

open Classical in
/-- The clusters with many common neighbours of `x` and `y`. -/
noncomputable def commonClusters (G : SimpleGraph V) (Q : κ → Finset V) (d : ℝ) (x y : V) :
    Finset κ :=
  univ.filter fun i => d * ‖Q i‖ ≤ ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖

omit [Fintype V] in
theorem commonClusters_comm (x y : V) : commonClusters G Q d x y = commonClusters G Q d y x := by
  classical
  simp only [commonClusters, and_comm]

omit [Fintype V] in
open Classical in
theorem mem_commonClusters {x y : V} {i : κ} : i ∈ commonClusters G Q d x y ↔
    d * ‖Q i‖ ≤ ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖ := by
  simp [commonClusters]

open Classical in
theorem commonClusters_weight (hd : 0 ≤ d) (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hc : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖) (x y : V) :
    (G.degree x : ℝ) + G.degree y - (1 + η + d) * Fintype.card V ≤
      ∑ i ∈ commonClusters G Q d x y, ‖Q i‖ := by
  have hdeg : ∀ x, ‖univ.filter (G.Adj x)‖ = G.degree x := fun x => by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have h1 := le_sum_card hQ hc fun v => G.Adj x v ∧ G.Adj y v
  have h2 : (G.degree x : ℝ) + G.degree y ≤ Fintype.card V +
      ‖univ.filter fun v => G.Adj x v ∧ G.Adj y v‖ := by
    rw [← hdeg, ← hdeg, filter_and]
    have := card_union_add_card_inter (univ.filter (G.Adj x)) (univ.filter (G.Adj y))
    have h' := card_le_univ (univ.filter (G.Adj x) ∪ univ.filter (G.Adj y))
    exact_mod_cast (by omega : _ ≤ _)
  have h3 : ∀ i, ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖ ≤
      d * ‖Q i‖ + if i ∈ commonClusters G Q d x y then ‖Q i‖ else 0 := by
    intro i
    split_ifs with h
    · have h4 : ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖ ≤ ‖Q i‖ := by
        exact_mod_cast card_filter_le _ _
      have : 0 ≤ d * ‖Q i‖ := by positivity
      linarith
    · rw [mem_commonClusters, not_le] at h
      linarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter] at h4
  have htot : ∑ i, ‖Q i‖ ≤ Fintype.card V := by
    have := sum_card_le hQ fun _ => True
    simpa using this
  have h5 : d * ∑ i, ‖Q i‖ ≤ d * Fintype.card V := by gcongr
  have h6 : ‖univ.filter fun v => G.Adj x v ∧ G.Adj y v‖ - η * Fintype.card V ≤
      ∑ i, ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖ := by convert h1
  linarith

/-- Edges with many common neighbours in the clusters `q k`. -/
def heavyGraph (G : SimpleGraph V) (Q : κ → Finset V) (R : SimpleGraph κ) (d : ℝ) {m : ℕ}
    (q : Fin m → κ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (∀ a b, a ≠ b → R.Adj (q a) (q b)) ∧ ∀ k, q k ∈ commonClusters G Q d x y
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.1, fun k => by rw [commonClusters_comm]; exact h.2.2 k⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- Edges with many common neighbours in the clusters `q k`, but in no common neighbour of these
clusters. -/
def lightGraph (G : SimpleGraph V) (Q : κ → Finset V) (R : SimpleGraph κ) (d : ℝ) {m : ℕ}
    (q : Fin m → κ) : SimpleGraph V where
  Adj x y := (heavyGraph G Q R d q).Adj x y ∧
    ∀ i, (∀ k, R.Adj (q k) i) → i ∉ commonClusters G Q d x y
  symm := ⟨fun x y h => ⟨h.1.symm, fun i hi => by rw [commonClusters_comm]; exact h.2 i hi⟩⟩
  loopless := ⟨fun x h => (heavyGraph G Q R d q).loopless.irrefl x h.1⟩

open Classical in
/-- Every edge is heavy or light. -/
theorem heavy_or_light {m : ℕ} {u α : ℝ} (hu : u * (2 * m + 3) = 1) (hα : 0 < α)
    (hη : η * (m + 1) = α / 4) (hd : 0 ≤ d) (hdη : d ≤ η) (hV : 0 < Fintype.card V)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hR : ∀ i, (1 - 2 * u + α - η) * Fintype.card V ≤ ∑ j with R.Adj i j, ‖Q j‖)
    (hc : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖)
    (hdeg : ∀ v, (1 - 2 * u + α) * Fintype.card V ≤ G.degree v) (x y : V) (hxy : G.Adj x y) :
    (∃ q : Fin (m + 1) → κ, (heavyGraph G Q R d q).Adj x y) ∨
      ∃ q : Fin m → κ, (lightGraph G Q R d q).Adj x y := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hV
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hu0 : 0 < u := by
    by_contra! h
    nlinarith
  have hη0 : 0 < η := by
    by_contra! h
    nlinarith
  have hηα : η ≤ α / 4 := by nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_clique (R := R) (w := fun i => ‖Q i‖) (fun _ => Nat.cast_nonneg _)
    (nonadj_weight hQ hR) m (fun _ => commonClusters G Q d x y) (fun a => by
      refine lt_of_lt_of_le ?_ (commonClusters_weight hd hQ hc x y)
      have h1 := hdeg x
      have h2 := hdeg y
      have h3 : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.2
      have h4 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      have h5 : ((a : ℕ) : ℝ) * (1 - (1 - 2 * u + α - η)) <
          2 * (1 - 2 * u + α) - (1 + η + d) := by
        have h6 : ((a : ℕ) : ℝ) * (1 - (1 - 2 * u + α - η)) ≤ ((a : ℕ) : ℝ) * (2 * u) := by
          gcongr
          linarith
        have h7 : ((a : ℕ) : ℝ) * (2 * u) ≤ (m - 1) * (2 * u) := by gcongr; linarith
        nlinarith
      rw [← hndef, ← mul_assoc]
      have := mul_lt_mul_of_pos_right h5 hn
      linarith)
  by_cases h : ∃ i, (∀ k, R.Adj (q k) i) ∧ i ∈ commonClusters G Q d x y
  · obtain ⟨i, h1, h2⟩ := h
    refine .inl ⟨Fin.snoc q i, hxy, fun a b => ?_, fun k => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · exact fun h => absurd rfl h
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact (h1 b).symm
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact h1 a
      · intro h; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hq2 a b fun h' => h (congrArg _ h')
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact h2
      · rw [Fin.snoc_castSucc]; exact hq1 k
  · push Not at h
    exact .inr ⟨q, ⟨hxy, hq2, hq1⟩, h⟩

open Classical in
/-- The common neighbourhood of a clique with `m` vertices is large, and every vertex of `G` is
adjacent to more than a third of it. -/
theorem common_nbhd {m : ℕ} {u α : ℝ} (hu : u * (2 * m + 3) = 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hη : η * (m + 1) = α / 4) (hV : 0 < Fintype.card V)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hR : ∀ i, (1 - 2 * u + α - η) * Fintype.card V ≤ ∑ j with R.Adj i j, ‖Q j‖)
    (hc : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖)
    (hdeg : ∀ v, (1 - 2 * u + α) * Fintype.card V ≤ G.degree v) (q : Fin m → κ) :
    (univ.filter fun i => ∀ k, R.Adj (q k) i).Nonempty ∧ ∀ x, (1 / 3 + α / 4) *
      ‖(univ.filter fun i => ∀ k, R.Adj (q k) i).biUnion Q‖ ≤
        ‖((univ.filter fun i => ∀ k, R.Adj (q k) i).biUnion Q).filter (G.Adj x)‖ := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hV
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hu0 : 0 < u := by
    by_contra! h
    nlinarith
  have hu1 : u ≤ 1 / 3 := by nlinarith
  set J := univ.filter fun i => ∀ k, R.Adj (q k) i with hJ
  have h1 : ∑ i, ‖Q i‖ ≤ ∑ i ∈ J, ‖Q i‖ + ∑ k : Fin m, ∑ i with ¬ R.Adj (q k) i, ‖Q i‖ := by
    have h2 : ∑ k : Fin m, ∑ i with ¬ R.Adj (q k) i, ‖Q i‖ =
        ∑ i, ∑ k : Fin m, if ¬ R.Adj (q k) i then ‖Q i‖ else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_filter _ _
    rw [h2, hJ, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h3 : ∀ k ∈ (univ : Finset (Fin m)), (0 : ℝ) ≤ if ¬ R.Adj (q k) i then ‖Q i‖ else 0 :=
      fun k _ => by split_ifs <;> positivity
    split_ifs with h
    · linarith [sum_nonneg h3]
    · push Not at h
      obtain ⟨k, hk⟩ := h
      have := single_le_sum h3 (mem_univ k)
      rw [ite_eq_left hk] at this
      linarith
  have h2 : ∑ k : Fin m, ∑ i with ¬ R.Adj (q k) i, ‖Q i‖ ≤ m * ((2 * u - α + η) * n) := by
    have := sum_le_card_nsmul univ (fun k : Fin m => ∑ i with ¬ R.Adj (q k) i, ‖Q i‖) _
      fun k _ => nonadj_weight hQ hR (q k)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖J.biUnion Q‖ = ∑ i ∈ J, ‖Q i‖ := by
    rw [card_biUnion fun i _ j _ hij => hQ i j hij]
    push_cast
    rfl
  have h4 : (3 * u - α / 4 + m * α) * n ≤ ‖J.biUnion Q‖ := by
    rw [h3]
    have : (3 * u - α / 4 + m * α) * n = (1 - η) * n - m * ((2 * u - α + η) * n) := by
      linear_combination n * hη + n * hu
    linarith
  have h5 : 0 < 3 * u - α / 4 + m * α := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      push_cast at *
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  refine ⟨?_, fun x => ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, biUnion_empty, card_empty, Nat.cast_zero] at h4
    nlinarith
  · have h6 : ‖(J.biUnion Q).filter fun v => ¬ G.Adj x v‖ ≤ (2 * u - α) * n := by
      have h7 : ‖(J.biUnion Q).filter fun v => ¬ G.Adj x v‖ ≤
          ‖univ.filter fun v => ¬ G.Adj x v‖ := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      have h8 := card_filter_add_card_filter_not (s := (univ : Finset V)) (G.Adj x)
      rw [card_univ, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at h8
      have h9 : (G.degree x : ℝ) + ‖univ.filter fun v => ¬ G.Adj x v‖ = n := by
        rw [hndef]; exact_mod_cast h8
      linarith [hdeg x]
    have h7 : ‖(J.biUnion Q).filter (G.Adj x)‖ + ‖(J.biUnion Q).filter fun v => ¬ G.Adj x v‖ =
        ‖J.biUnion Q‖ := by
      exact_mod_cast card_filter_add_card_filter_not (s := J.biUnion Q) (G.Adj x)
    have h8 : (2 * u - α) * n ≤ (2 / 3 - α / 4) * ‖J.biUnion Q‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith))
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hn.le
      have h9 : 0 ≤ (2 / 3 - α / 4) * (m * α) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    linarith

end Common

open Classical in
/-- The upper bound for the chromatic threshold of graphs whose decomposition family contains a
forest. -/
theorem chromBounded_of_forest {W : Type} [Fintype W] (H : SimpleGraph W) (p : ℕ) (F : Set W)
    (τ : W → Fin (p + 1)) (hF : (H.induce F).IsAcyclic)
    (hτ : ∀ u ∉ F, ∀ v ∉ F, H.Adj u v → τ u ≠ τ v) {α : ℝ} (hα : 0 < α) :
    ChromBounded H ((2 * p + 1 : ℝ) / (2 * p + 3) + α) := by
  wlog hα1 : α ≤ 1 generalizing α
  · exact (this one_pos le_rfl).mono (by linarith [not_le.1 hα1])
  set u : ℝ := 1 / (2 * p + 3) with hu
  have hu' : u * (2 * p + 3) = 1 := by rw [hu]; field_simp
  have hγ : (2 * p + 1 : ℝ) / (2 * p + 3) + α = 1 - 2 * u + α := by rw [hu]; field_simp; ring
  rw [hγ]
  set η : ℝ := α / 4 / (p + 1) with hη
  have hη' : η * (p + 1) = α / 4 := by rw [hη]; field_simp
  have hη0 : 0 < η := by positivity
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hηα : η ≤ α / 4 := by nlinarith
  set d : ℝ := η / 8 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨C₁, ε₁, hε₁, hheavy⟩ := heavy_colorable H F τ hF hτ hd0 (by linarith)
  obtain ⟨C₂, ε₂, hε₂, hlight⟩ := light_colorable H F τ hF hτ (β := α / 4) hd0 (by linarith)
    (by positivity) (by linarith)
  obtain ⟨M, n₀, hM, hcl⟩ := exists_clusters (η := η) (d := d) hη0 (lt_min hε₁ hε₂) hd0 le_rfl
  obtain ⟨n₁, hheavy⟩ := hheavy M hM
  obtain ⟨n₂, hlight⟩ := hlight M hM
  refine ⟨max (max n₀ (max n₁ n₂)) ((max (max C₁ C₂) 1) ^ (M ^ (p + 1) + M ^ p)),
    fun V _ G inst hG hdeg => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  by_contra hcol
  have hVn : max n₀ (max n₁ n₂) < Fintype.card V := by
    by_contra! h
    exact hcol (G.colorable_of_fintype.mono (h.trans (le_max_left _ _)))
  have hV : 0 < Fintype.card V := (Nat.zero_le _).trans_lt hVn
  have hdeg' : ∀ v, (1 - 2 * u + α) * Fintype.card V ≤ G.degree v := fun v =>
    hdeg.trans (by exact_mod_cast G.minDegree_le_degree v)
  obtain ⟨κ, _, Q, R, hκ, hQ, hQn, hreg, hR, hc⟩ := hcl V G (1 - 2 * u + α)
    ((le_max_left _ _).trans hVn.le) hV (fun v => by convert hdeg' v)
  let X : (Fin (p + 1) → κ) ⊕ (Fin p → κ) → SimpleGraph V :=
    Sum.elim (heavyGraph G Q R d) (lightGraph G Q R d)
  have hpow : max (max C₁ C₂) 1 ^ Fintype.card ((Fin (p + 1) → κ) ⊕ (Fin p → κ)) ≤
      max (max C₁ C₂) 1 ^ (M ^ (p + 1) + M ^ p) := by
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (lt_max_of_lt_right one_pos) (by gcongr)
  obtain ⟨i, hi⟩ := exists_not_colorable_of_edge_cover (G := G) X (fun x y hxy => by
      rcases heavy_or_light hu' hα hη' hd0.le (by linarith) hV hQ hR hc hdeg' x y hxy with
        ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨.inl q, hq⟩
      · exact ⟨.inr q, hq⟩) (n := max (max C₁ C₂) 1) (fun h => hcol (h.mono (hpow.trans (le_max_right _ _))))
  have hmono : ∀ {A B : Finset V} {a b : ℝ}, a ≤ b → LowerReg G a d A B → LowerReg G b d A B :=
    fun hab h B' hB' hB => (h B' hB' (le_trans (by gcongr) hB)).trans (by gcongr)
  have hn₁ : n₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hVn.le)
  have hn₂ : n₂ ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_right _ _).trans hVn.le)
  rcases i with q | q
  · obtain ⟨x, y, hxy⟩ : ∃ x y, (heavyGraph G Q R d q).Adj x y := by
      by_contra! h
      exact hi ⟨Coloring.mk (fun _ => ⟨0, by positivity⟩) fun {x y} hxy => absurd hxy (h x y)⟩
    refine hi ((hheavy V G (heavyGraph G Q R d q) (fun k => Q (q k)) hn₁ hV
      (fun i j hij => hmono (min_le_left _ _) (hreg _ _ (hxy.2.1 i j hij))) (fun i => hQn _)
      (fun x y h => h.1) (fun x y h k => ?_) hG).mono ((le_max_left _ _).trans (le_max_left _ _)))
    convert mem_commonClusters.1 (h.2.2 k)
  · obtain ⟨x, y, hxy⟩ : ∃ x y, (lightGraph G Q R d q).Adj x y := by
      by_contra! h
      exact hi ⟨Coloring.mk (fun _ => ⟨0, by positivity⟩) fun {x y} hxy => absurd hxy (h x y)⟩
    obtain ⟨hJ, hΩ⟩ := common_nbhd (G := G) hu' hα hα1 hη' hV hQ hR hc hdeg' q
    refine hi ((hlight V κ G (lightGraph G Q R d q) Q q _ hn₂ hV hQ
      (fun i j hij => hmono (min_le_right _ _) (hreg _ _ (hxy.1.2.1 i j hij))) hJ
      (fun i hi k => ⟨hmono (min_le_right _ _) (hreg _ _ ((mem_filter.1 hi).2 k).symm),
        hmono (min_le_right _ _) (hreg _ _ ((mem_filter.1 hi).2 k))⟩) hQn (fun x => by
        convert hΩ x) (fun x y h => h.1.1) (fun x y h k => ?_) (fun x y h i hi => ?_) hG).mono
      ((le_max_right _ _).trans (le_max_left _ _)))
    · convert mem_commonClusters.1 (h.1.2.2 k)
    · have := h.2 i (mem_filter.1 hi).2
      rw [mem_commonClusters, not_le] at this
      convert this.le

end FoxWigdersonRemovalThresholds
