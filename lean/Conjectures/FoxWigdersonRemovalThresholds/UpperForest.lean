import Conjectures.FoxWigdersonRemovalThresholds.Halves
import Conjectures.FoxWigdersonRemovalThresholds.UpperNear

/-!
# The chromatic threshold of graphs with a forest in the decomposition family: the upper bound

If a graph `H` has `p + 1` independent sets whose deletion leaves a forest, then the chromatic
threshold of `H` is at most `(2 p + 1) / (2 p + 3)`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

open Classical in
/-- The common neighbours of two vertices in a product of clusters. -/
theorem card_pi_common {V : Type} {G : SimpleGraph V} {p : ℕ} (Q : Fin p → Finset V) {d : ℝ}
    (hd : 0 ≤ d) (x y : V) (h : ∀ k, d * ‖Q k‖ ≤ ‖(Q k).filter fun v => G.Adj x v ∧ G.Adj y v‖) :
    d ^ p * Fintype.card (∀ k, Q k) ≤
      ‖(univ.filter fun t : ∀ k, Q k => ∀ k, G.Adj x (t k) ∧ G.Adj y (t k))‖ := by
  have e1 : (univ.filter fun t : ∀ k, Q k => ∀ k, G.Adj x (t k) ∧ G.Adj y (t k)) =
      Fintype.piFinset fun k => (univ.filter fun v => G.Adj x v ∧ G.Adj y v : Finset (Q k)) := by
    ext t
    simp
  rw [e1, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  calc _ = ∏ k : Fin p, d * ‖Q k‖ := by simp [prod_mul_distrib]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
        rw [card_filter_coe (Q k) fun v => G.Adj x v ∧ G.Adj y v]
        exact h k

theorem density_proj_fst {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω']
    {R : Finset (Ω × Ω')} {c : ℝ} (hR : c * Fintype.card (Ω × Ω') ≤ R.card) (A : Finset Ω)
    (hA : ∀ p ∈ R, p.1 ∈ A) : c * Fintype.card Ω ≤ A.card := by
  have h1 : R ⊆ A ×ˢ univ := fun p hp => by simpa using hA p hp
  have h2 : (R.card : ℝ) ≤ A.card * Fintype.card Ω' := by
    have := card_le_card h1
    rw [card_product, card_univ] at this
    exact_mod_cast this
  rw [Fintype.card_prod] at hR
  push_cast at hR
  have h4 : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ h4
  linarith

variable {W : Type} [Fintype W] (H : SimpleGraph W) {p : ℕ} (F : Set W) (τ : W → Fin (p + 1))

open Classical in
/-- Edges whose ends have many common neighbours in all clusters of a clique with `p + 1` vertices. -/
theorem heavy_colorable (hF : (H.induce F).IsAcyclic)
    (hτ : ∀ u ∉ F, ∀ v ∉ F, H.Adj u v → τ u ≠ τ v) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ C : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ M : ℕ, 0 < M → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V]
      (G X : SimpleGraph V) (Q : Fin (p + 1) → Finset V), n₀ ≤ Fintype.card V →
      0 < Fintype.card V → (∀ i j, i ≠ j → LowerReg G ε₀ d (Q i) (Q j)) →
      (∀ i, (Fintype.card V : ℝ) ≤ 2 * M * ‖Q i‖) → X ≤ G →
      (∀ x y, X.Adj x y → ∀ k, d * ‖Q k‖ ≤ ‖(Q k).filter fun v => G.Adj x v ∧ G.Adj y v‖) →
      H.Free G → X.Colorable C := by
  obtain ⟨T, s, hT, hs, hFT⟩ := exists_tree_extension hF
  obtain ⟨C, c, hc, htree⟩ := exists_tree hT hs (c := d ^ (p + 1)) (by positivity)
  obtain ⟨ε₀, hε₀, hembed⟩ := embed_clusters (Fin (p + 1)) (Fintype.card W) hc hd hd1
  refine ⟨C, ε₀, hε₀, fun M hM => ?_⟩
  obtain ⟨n₀, hembed⟩ := hembed M hM
  refine ⟨n₀, fun V _ G X Q hn hV hreg hQn hXG hX hG => ?_⟩
  by_contra hcol
  have hQ0 : ∀ i, (Q i).Nonempty := fun i => by
    have h1 := hQn i
    have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    rw [← card_pos]
    by_contra! h3
    rw [Nat.le_zero.1 h3] at h1
    simp only [Nat.cast_zero, mul_zero] at h1
    linarith
  have : ∀ k, Nonempty (Q k) := fun k => (hQ0 k).to_subtype
  obtain ⟨x₀⟩ : Nonempty V := Fintype.card_pos_iff.1 hV
  obtain ⟨φ, hφ, -, R, hR, h1⟩ := htree V (∀ k, Q k) X Set.univ
    (fun x y => univ.filter fun t : ∀ k, Q k => ∀ k, G.Adj x (t k) ∧ G.Adj y (t k))
    (fun x _ y _ hxy => card_pi_common Q hd.le x y (hX x y hxy)) (not_colorable_induce_univ hcol)
  have hall : ∀ t ∈ R, ∀ k w, G.Adj (φ w) (t k) := by
    intro t ht k w
    obtain ⟨w', hw⟩ := hT.1.preconnected.exists_adj_of_nontrivial w
    cases hsw : s w with
    | false => exact ((mem_filter.1 ((h1 w w' hw hsw).2 ht)).2 k).1
    | true =>
      have : s w' = false := by
        have := hs w w' hw
        rw [hsw] at this
        simpa using this.symm
      exact ((mem_filter.1 ((h1 w' w hw.symm this).2 ht)).2 k).2
  have hφT : ∀ u v, T.Adj u v → G.Adj (φ u) (φ v) := by
    intro u v huv
    cases hsu : s u with
    | false => exact hXG (h1 u v huv hsu).1
    | true =>
      have : s v = false := by
        have := hs u v huv
        rw [hsu] at this
        simpa using this.symm
      exact (hXG (h1 v u huv.symm this).1).symm
  let φ' : W → V := fun w => if h : w ∈ F then φ (.inl ⟨w, h⟩) else x₀
  have hφ' : ∀ w (h : w ∈ F), φ' w = φ (.inl ⟨w, h⟩) := fun w h => dite_eq_left h
  refine hG (hembed W V H G F φ' τ Q (fun k => (Q k).filter fun v => ∀ w, G.Adj (φ w) v) ⊤ ε₀ rfl
    hn hV le_rfl (fun i j hij => hreg i j hij) (fun i => filter_subset _ _)
    (fun k => density_pi Q hQ0 R hR k _ fun t ht w => hall t ht k w) hQn
    (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)
    (fun u hu v hv huv a ha => ?_) (fun u hu v hv huv => hτ u hu v hv huv))
  · rw [hφ' u hu, hφ' v hv] at huv
    exact congrArg Subtype.val (Sum.inl_injective (hφ huv))
  · rw [hφ' u hu, hφ' v hv]
    exact hφT _ _ (hFT _ _ huv)
  · rw [hφ' u hu]
    exact (mem_filter.1 ha).2 _

/-- A bipartite part of `H` maps to a complete bipartite pattern. -/
theorem exists_bipartite_map {V : Type} [Nonempty V] {G : SimpleGraph V}
    (hF : (H.induce F).Colorable 2) (x z : Fin (Fintype.card W) → V) (hx : Function.Injective x)
    (hz : Function.Injective z) (hcross : ∀ i j, G.Adj (x i) (z j)) :
    ∃ φ : W → V, Set.InjOn φ F ∧ (∀ u ∈ F, ∀ v ∈ F, H.Adj u v → G.Adj (φ u) (φ v)) ∧
      ∀ w ∈ F, ∃ i, φ w = x i ∨ φ w = z i := by
  classical
  obtain ⟨c⟩ := hF
  let e := Fintype.equivFin W
  let φ : W → V := fun w => if h : w ∈ F then
    (if c ⟨w, h⟩ = 0 then x (e w) else z (e w)) else Classical.arbitrary V
  have hφ0 : ∀ w (h : w ∈ F), c ⟨w, h⟩ = 0 → φ w = x (e w) := fun w h h' => by
    simp only [φ, h, dite_true, h', ite_true]
  have hφ1 : ∀ w (h : w ∈ F), c ⟨w, h⟩ ≠ 0 → φ w = z (e w) := fun w h h' => by
    simp only [φ, h, dite_true, h', ite_false]
  refine ⟨φ, fun v hv w hw hvw => ?_, fun v hv w hw hvw => ?_, fun w hw => ⟨e w, ?_⟩⟩
  · by_cases h : c ⟨v, hv⟩ = 0 <;> by_cases h' : c ⟨w, hw⟩ = 0
    · rw [hφ0 v hv h, hφ0 w hw h'] at hvw
      exact e.injective (hx hvw)
    · rw [hφ0 v hv h, hφ1 w hw h'] at hvw
      exact absurd hvw (hcross _ _).ne
    · rw [hφ1 v hv h, hφ0 w hw h'] at hvw
      exact absurd hvw.symm (hcross _ _).ne
    · rw [hφ1 v hv h, hφ1 w hw h'] at hvw
      exact e.injective (hz hvw)
  · have h0 := c.valid (show (H.induce F).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
    by_cases h : c ⟨v, hv⟩ = 0 <;> by_cases h' : c ⟨w, hw⟩ = 0
    · exact absurd (h.trans h'.symm) h0
    · rw [hφ0 v hv h, hφ1 w hw h']; exact hcross _ _
    · rw [hφ1 v hv h, hφ0 w hw h']; exact (hcross _ _).symm
    · exact absurd (by omega) h0
  · by_cases h : c ⟨w, hw⟩ = 0
    · exact .inl (hφ0 w hw h)
    · exact .inr (hφ1 w hw h)

theorem isTree_top_bool : (⊤ : SimpleGraph Bool).IsTree :=
  ⟨connected_top, .of_card_le_two (by simp [ENat.card_eq_coe_fintype_card])⟩

open Classical in
/-- Edges whose ends have many common neighbours in the clusters of a clique with `p` vertices, but
few common neighbours in the common neighbourhood `J` of this clique. -/
theorem light_colorable (hF : (H.induce F).IsAcyclic)
    (hτ : ∀ u ∉ F, ∀ v ∉ F, H.Adj u v → τ u ≠ τ v) {d β : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 3)
    (hβ : 0 < β) (hdβ : d ≤ β) :
    ∃ C : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ M : ℕ, 0 < M → ∃ n₀ : ℕ, ∀ (V κ : Type) [Fintype V]
      (G X : SimpleGraph V) (Q : κ → Finset V) (q : Fin p → κ) (J : Finset κ),
      n₀ ≤ Fintype.card V → 0 < Fintype.card V → (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ i j, i ≠ j → LowerReg G ε₀ d (Q (q i)) (Q (q j))) → J.Nonempty →
      (∀ i ∈ J, ∀ k, LowerReg G ε₀ d (Q i) (Q (q k)) ∧ LowerReg G ε₀ d (Q (q k)) (Q i)) →
      (∀ i, (Fintype.card V : ℝ) ≤ 2 * M * ‖Q i‖) →
      (∀ x, (1 / 3 + β) * ‖J.biUnion Q‖ ≤ ‖(J.biUnion Q).filter (G.Adj x)‖) → X ≤ G →
      (∀ x y, X.Adj x y →
        ∀ k, d * ‖Q (q k)‖ ≤ ‖(Q (q k)).filter fun v => G.Adj x v ∧ G.Adj y v‖) →
      (∀ x y, X.Adj x y → ∀ i ∈ J, ‖(Q i).filter fun v => G.Adj x v ∧ G.Adj y v‖ ≤ d * ‖Q i‖) →
      H.Free G → X.Colorable C := by
  have hd1' : d ≤ 1 := by linarith
  obtain ⟨l, c₂, hc₂, hside⟩ := exists_side hβ (Fintype.card W)
  obtain ⟨C, c₁, hc₁, hshatter⟩ := shatter isTree_top_bool (s := id) (fun u v h => h) l
    (d := d ^ (p + 1)) (by positivity)
  obtain ⟨N', c₄, hc₄, hinter⟩ := exists_dense_inter (Fintype.card W)
    (c := β / 2 * c₁ * (d * c₁) ^ p) (by positivity)
  obtain ⟨ε₁, hε₁, hembed⟩ := embed_clusters (Fin (p + 1)) (Fintype.card W) hc₄ hd hd1'
  refine ⟨C, min ε₁ (min c₁ (c₂ / (2 * (p + 1)))), by positivity, fun M hM => ?_⟩
  set ε₀ := min ε₁ (min c₁ (c₂ / (2 * (p + 1)))) with hε₀
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨n₀, hembed⟩ := hembed M hM
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (4 * M * (N' : ℝ) / c₂)
  rw [div_lt_iff₀ hc₂] at hn₁
  refine ⟨max n₀ n₁, fun V κ _ G X Q q J hn hV hQ hreg hJ hregJ hQn hΩ hXG hX hXJ hG => ?_⟩
  have : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hG ⟨⟨⟨fun w => isEmptyElim w, fun {w} => isEmptyElim w⟩, fun w => isEmptyElim w⟩⟩
  let j₀ : Fin (Fintype.card W) := Fintype.equivFin W (Classical.arbitrary W)
  by_contra hcol
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hQ0 : ∀ i, (Q i).Nonempty := fun i => by
    have h1 := hQn i
    rw [← card_pos]
    by_contra! h3
    rw [Nat.le_zero.1 h3] at h1
    simp only [Nat.cast_zero, mul_zero] at h1
    linarith
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  set Ω : Finset V := J.biUnion Q with hΩdef
  have hsum : ∀ (P : V → Prop) [DecidablePred P], ‖Ω.filter P‖ = ∑ i ∈ J, ‖(Q i).filter P‖ := by
    intro P _
    rw [hΩdef, filter_biUnion, card_biUnion fun i _ j _ hij => disjoint_filter_filter (hQ i j hij)]
    push_cast
    rfl
  have hsum' : ‖Ω‖ = ∑ i ∈ J, ‖Q i‖ := by
    rw [hΩdef, card_biUnion fun i _ j _ hij => hQ i j hij]
    push_cast
    rfl
  obtain ⟨i₁, hi₁⟩ := hJ
  have hΩ1 : (Fintype.card V : ℝ) ≤ 2 * M * ‖Ω‖ := by
    refine (hQn i₁).trans ?_
    have : ‖Q i₁‖ ≤ ‖Ω‖ := by exact_mod_cast card_le_card (subset_biUnion_of_mem Q hi₁)
    gcongr
  have hΩ0 : (0 : ℝ) < ‖Ω‖ := by
    by_contra! h
    have : 2 * M * ‖Ω‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have : Nonempty Ω := (card_pos.1 (by exact_mod_cast hΩ0)).to_subtype
  have : ∀ k, Nonempty (Q (q k)) := fun k => (hQ0 _).to_subtype
  have hcΩ : (Fintype.card Ω : ℝ) = ‖Ω‖ := by rw [Fintype.card_coe]
  let N : V → Finset Ω := fun x => univ.filter fun ω => G.Adj x ω
  have hN : ∀ x, (1 / 3 + β) * ‖Ω‖ ≤ ‖N x‖ := fun x => by
    simp only [N]
    rw [card_filter_coe Ω (G.Adj x)]
    exact hΩ x
  let K : V → Finset (∀ k, Q (q k)) := fun x => univ.filter fun t => ∀ k, G.Adj x (t k)
  obtain ⟨φ, hφ, -, hφX, hφN, R', hR', hφK⟩ := hshatter V Ω (∀ k, Q (q k)) N K X Set.univ
    (fun x _ => by
      rw [hcΩ]
      refine le_trans ?_ (hN x)
      gcongr
      have := pow_le_of_le_one hd.le hd1' p.add_one_ne_zero
      linarith)
    (fun x _ y _ hxy => by
      have e1 : K x ∩ K y =
          univ.filter fun t : ∀ k, Q (q k) => ∀ k, G.Adj x (t k) ∧ G.Adj y (t k) := by
        ext t
        simp [K, forall_and]
      rw [e1]
      refine le_trans ?_ (card_pi_common (fun k => Q (q k)) hd.le x y (hX x y hxy))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd1' (Nat.le_succ p))
        (Nat.cast_nonneg _)) (not_colorable_induce_univ hcol)
  choose Λ hΛ hΛN using hφN
  rw [hcΩ] at hΛ
  obtain ⟨u, g, hg, Z, hZ, hZu⟩ := hside Ω (fun i b => N (φ i b)) Λ (fun x y => G.Adj x y)
    (fun x y h => h.symm) (fun u => card_pos.1 (by
      have : (0 : ℝ) < ‖Λ u‖ := lt_of_lt_of_le (by positivity) (hΛ u)
      exact_mod_cast this)) (fun ω => by rw [hcΩ]; exact hN ω) (fun i => by
      have e1 := card_union_add_card_inter (N (φ i false)) (N (φ i true))
      have e2 : ‖N (φ i false) ∩ N (φ i true)‖ ≤ d * ‖Ω‖ := by
        have e3 : N (φ i false) ∩ N (φ i true) =
            univ.filter fun ω : Ω => G.Adj (φ i false) ω ∧ G.Adj (φ i true) ω := by
          ext; simp [N]
        rw [e3, card_filter_coe Ω fun v => G.Adj (φ i false) v ∧ G.Adj (φ i true) v, hsum, hsum',
          mul_sum]
        exact sum_le_sum fun j hj => hXJ _ _ (hφX i false true (by simp)) j hj
      have e4 : ‖N (φ i false) ∪ N (φ i true)‖ + ‖N (φ i false) ∩ N (φ i true)‖ =
          ‖N (φ i false)‖ + ‖N (φ i true)‖ := by exact_mod_cast e1
      have e5 := hN (φ i false)
      have e6 := hN (φ i true)
      have e7 : d * ‖Ω‖ ≤ β * ‖Ω‖ := by gcongr
      rw [hcΩ]
      have key : (2 / 3 + β) * ‖Ω‖ ≤ ‖N (φ i false) ∪ N (φ i true)‖ := by linarith
      convert key)
  rw [hcΩ] at hZ
  -- the common neighbourhood of the paths in the clusters of the clique
  let A : Fin p → Finset V := fun k => (Q (q k)).filter fun v => ∀ i b, G.Adj (φ i b) v
  have hA : ∀ k, c₁ * ‖Q (q k)‖ ≤ ‖A k‖ := fun k =>
    density_pi (fun k => Q (q k)) (fun k => hQ0 _) R' hR' k _
      fun t ht i b => (mem_filter.1 (hφK i b ht)).2 k
  have hε1 : ε₀ ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε₀ ≤ c₂ / (2 * (p + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let bad : Fin p → Finset Ω := fun k =>
    univ.filter fun z => ‖(A k).filter fun v => G.Adj z v‖ < d * ‖A k‖
  have hbad : ∀ k, ‖bad k‖ ≤ ε₀ * ‖Ω‖ := by
    intro k
    simp only [bad]
    rw [card_filter_coe Ω fun z => ‖(A k).filter fun v => G.Adj z v‖ < d * ‖A k‖, hsum, hsum',
      mul_sum]
    refine sum_le_sum fun i hi => (hregJ i hi k).1 (A k) (filter_subset _ _) ?_
    exact le_trans (by gcongr) (hA k)
  let Z₁ := Z \ univ.biUnion bad
  have hZ₁ : c₂ / 2 * ‖Ω‖ ≤ ‖Z₁‖ := by
    have h1 : ‖univ.biUnion bad‖ ≤ c₂ / 2 * ‖Ω‖ := by
      have h2 : ‖univ.biUnion bad‖ ≤ ∑ k, ‖bad k‖ := by exact_mod_cast card_biUnion_le
      refine h2.trans ((sum_le_card_nsmul _ _ _ fun k _ => hbad k).trans ?_)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have h3 : (p : ℝ) * (c₂ / (2 * (p + 1))) ≤ c₂ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h4 : (p : ℝ) * ε₀ ≤ p * (c₂ / (2 * (p + 1))) := by gcongr
      have h5 := h4.trans h3
      gcongr
    have h2 : ‖Z‖ ≤ ‖Z₁‖ + ‖univ.biUnion bad‖ := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith
  have hZN : N' ≤ Z₁.card := by
    have h1 : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
    have h2 : (N' : ℝ) ≤ ‖Z₁‖ := by
      refine le_trans ?_ hZ₁
      have h3 : 4 * M * (N' : ℝ) ≤ 4 * M * (c₂ / 2 * ‖Ω‖) := by
        have : (n₁ : ℝ) * c₂ ≤ 2 * M * ‖Ω‖ * c₂ := by gcongr; exact h1.trans hΩ1
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    exact_mod_cast h2
  -- many points `z` with a joint region
  obtain ⟨z, hz, hzZ, S, hS, hSz⟩ := hinter Ω (Ω × ∀ k, Q (q k)) Z₁
    (fun z => ((Λ u).filter fun ω : Ω => G.Adj z ω) ×ˢ Fintype.piFinset fun k =>
      (univ.filter fun v => (v : V) ∈ A k ∧ G.Adj z v : Finset (Q (q k)))) hZN (fun z hz => by
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      rw [card_product, Fintype.card_piFinset, Fintype.card_prod, Fintype.card_pi]
      push_cast
      have h1 : β / 2 * c₁ * ‖Ω‖ ≤ ‖(Λ u).filter fun ω : Ω => G.Adj z ω‖ := by
        refine le_trans ?_ (hZu z hz1).1
        rw [mul_assoc]
        gcongr
        exact hΛ u
      have h2 : ∀ k : Fin p, d * c₁ * ‖Q (q k)‖ ≤
          ‖(univ.filter fun v => (v : V) ∈ A k ∧ G.Adj z v : Finset (Q (q k)))‖ := by
        intro k
        have h3 : z ∉ bad k := fun h => hz2 (mem_biUnion.2 ⟨k, mem_univ _, h⟩)
        have h4 : d * ‖A k‖ ≤ ‖(A k).filter fun v => G.Adj z v‖ := by
          by_contra! h
          exact h3 (mem_filter.2 ⟨mem_univ _, h⟩)
        rw [card_filter_coe (Q (q k)) fun v => v ∈ A k ∧ G.Adj z v]
        have h5 : ((Q (q k)).filter fun v => v ∈ A k ∧ G.Adj z v) =
            (A k).filter fun v => G.Adj z v := by
          ext v
          simp only [mem_filter, A]
          tauto
        rw [h5]
        refine le_trans ?_ h4
        rw [mul_assoc]
        gcongr
        exact hA k
      calc _ = β / 2 * c₁ * ‖Ω‖ * ∏ k : Fin p, d * c₁ * ‖Q (q k)‖ := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
            simp only [Fintype.card_coe]
            ring
        _ ≤ _ := mul_le_mul h1 (prod_le_prod₀ (fun _ _ => by positivity) fun k _ => h2 k)
            (prod_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
  let PΩ : V → Prop := fun v => (∀ j, G.Adj (φ (g j) (u (g j))) v) ∧ ∀ j, G.Adj (z j) v
  have hPΩ : c₄ * ‖Ω‖ ≤ ‖Ω.filter PΩ‖ := by
    have h1 := density_proj_fst hS (univ.filter fun ω : Ω => PΩ ω) (fun t ht =>
      mem_filter.2 ⟨mem_univ _, fun j => ?_, fun j => ?_⟩)
    · rwa [card_filter_coe Ω PΩ, hcΩ] at h1
    · have h2 := mem_filter.1 (mem_product.1 (hSz j ht)).1
      exact (mem_filter.1 (hΛN u (g j) (u (g j)) rfl h2.1)).2
    · exact (mem_filter.1 (mem_product.1 (hSz j ht)).1).2
  obtain ⟨i₀, hi₀, hPi₀⟩ : ∃ i ∈ J, c₄ * ‖Q i‖ ≤ ‖(Q i).filter PΩ‖ := by
    by_contra! h
    have h1 := sum_lt_sum_of_nonempty ⟨i₁, hi₁⟩ h
    rw [← hsum, ← mul_sum, ← hsum'] at h1
    linarith
  let PQ : V → Prop := fun v => (∀ i b, G.Adj (φ i b) v) ∧ ∀ j, G.Adj (z j) v
  have hPQ : ∀ k, c₄ * ‖Q (q k)‖ ≤ ‖(Q (q k)).filter PQ‖ := by
    intro k
    have h1 := density_proj_snd hS (Fintype.piFinset fun k =>
      (univ.filter fun v => PQ v : Finset (Q (q k)))) (fun t ht => ?_)
    · exact density_pi (fun k => Q (q k)) (fun k => hQ0 _) _ h1 k PQ
        fun t ht => (mem_filter.1 (Fintype.mem_piFinset.1 ht k)).2
    · refine Fintype.mem_piFinset.2 fun k => mem_filter.2 ⟨mem_univ _, ?_, fun j => ?_⟩
      · have h2 := (mem_filter.1 (Fintype.mem_piFinset.1 (mem_product.1 (hSz j₀ ht)).2 k)).2.1
        exact (mem_filter.1 h2).2
      · exact (mem_filter.1 (Fintype.mem_piFinset.1 (mem_product.1 (hSz j ht)).2 k)).2.2
  -- the embedding
  obtain ⟨φ', hinj, hhom, hφ'⟩ := exists_bipartite_map H F hF.colorable_two
    (fun i => φ (g i) (u (g i))) (fun j => (z j : V)) (fun i j h => hg (hφ _ _ _ _ h).1)
    (fun i j h => hz (Subtype.ext h))
    fun i j => (mem_filter.1 ((hZu (z j) (mem_sdiff.1 (hzZ j)).1).2 i)).2
  have hφΩ : ∀ w ∈ F, ∀ v, PΩ v → G.Adj (φ' w) v := by
    intro w hw v hv
    obtain ⟨i, h | h⟩ := hφ' w hw <;> rw [h]
    exacts [hv.1 _, hv.2 _]
  have hφQ : ∀ w ∈ F, ∀ v, PQ v → G.Adj (φ' w) v := by
    intro w hw v hv
    obtain ⟨i, h | h⟩ := hφ' w hw <;> rw [h]
    exacts [hv.1 _ _, hv.2 _]
  let Q' : Fin (p + 1) → Finset V := Fin.snoc (fun k => Q (q k)) (Q i₀)
  let A' : Fin (p + 1) → Finset V :=
    Fin.snoc (fun k => (Q (q k)).filter PQ) ((Q i₀).filter PΩ)
  have hQ'c : ∀ k : Fin p, Q' k.castSucc = Q (q k) := fun k => Fin.snoc_castSucc _ _ _
  have hQ'l : Q' (Fin.last p) = Q i₀ := Fin.snoc_last _ _
  have hA'c : ∀ k : Fin p, A' k.castSucc = (Q (q k)).filter PQ := fun k => Fin.snoc_castSucc _ _ _
  have hA'l : A' (Fin.last p) = (Q i₀).filter PΩ := Fin.snoc_last _ _
  refine hG (hembed W V H G F φ' τ Q' A' ⊤ ε₀ rfl ((le_max_left _ _).trans hn) hV (min_le_left _ _)
    (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    hinj hhom (fun v hv w hw hvw a ha => ?_) (fun v hv w hw hvw => hτ v hv w hw hvw))
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => absurd rfl h.ne
    · intro _; rw [hQ'c, hQ'l]; exact (hregJ i₀ hi₀ j).1
    · intro _; rw [hQ'c, hQ'l]; exact (hregJ i₀ hi₀ i).2
    · intro h; rw [hQ'c, hQ'c]; exact hreg i j fun h' => h.ne (congrArg _ h')
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hA'l, hQ'l]; exact filter_subset _ _
    · rw [hA'c, hQ'c]; exact filter_subset _ _
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hA'l, hQ'l]; exact hPi₀
    · rw [hA'c, hQ'c]; exact hPQ i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hQ'l]; exact hQn _
    · rw [hQ'c]; exact hQn _
  · have h1 : ∀ i, a ∈ A' i → PΩ a ∨ PQ a := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hA'l]; exact fun h => .inl (mem_filter.1 h).2
      · rw [hA'c]; exact fun h => .inr (mem_filter.1 h).2
    exact (h1 _ ha).elim (hφΩ v hv a) (hφQ v hv a)

end FoxWigdersonRemovalThresholds
