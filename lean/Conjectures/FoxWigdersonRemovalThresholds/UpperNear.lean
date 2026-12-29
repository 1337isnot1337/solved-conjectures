import Conjectures.FoxWigdersonRemovalThresholds.Defs
import Conjectures.FoxWigdersonRemovalThresholds.Tools

/-!
# The chromatic threshold of near-acyclic graphs: the upper bound

If a graph `H` has `m` independent sets whose deletion leaves a graph with a partition into an
independent set and a forest such that every vertex of the independent set sees at most one side of
each tree of the forest, then the chromatic threshold of `H` is at most `m / (m + 1)`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

theorem ChromBounded.mono {W : Type} {H : SimpleGraph W} {γ γ' : ℝ} (h : ChromBounded H γ)
    (hγ : γ ≤ γ') : ChromBounded H γ' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ G _ hG hd => hC V G hG (le_trans (by gcongr) hd)⟩

/-- Adding two isolated vertices to a forest. -/
theorem isAcyclic_sum_bool {A : Type} {F : SimpleGraph A} (hF : F.IsAcyclic) :
    (F ⊕g (⊥ : SimpleGraph Bool)).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph] at hF ⊢
  rintro n hn ⟨f⟩
  refine hF n hn ?_
  have h1 : ∀ v : Fin n, ∃ a, f v = Sum.inl a := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w, (cycleGraph n).Adj v w := by
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact ⟨v + 1, by rw [cycleGraph_adj]; right; simp⟩
    have h2 := f.toHom.map_adj hw
    change (F ⊕g (⊥ : SimpleGraph Bool)).Adj (f v) (f w) at h2
    rcases h : f v with a | b
    · exact ⟨a, rfl⟩
    · rw [h] at h2
      rcases h' : f w with a' | b' <;> rw [h'] at h2 <;> simp at h2
  choose g hg using h1
  refine ⟨⟨⟨g, fun {v w} hvw => ?_⟩, fun v w hvw => f.injective ?_⟩⟩
  · have h2 := f.toHom.map_adj hvw
    change (F ⊕g (⊥ : SimpleGraph Bool)).Adj (f v) (f w) at h2
    rw [hg, hg] at h2
    simpa using h2
  · change f v = f w
    rw [hg, hg]
    exact congrArg _ hvw

/-- Every finite forest is part of a tree with at least two vertices. -/
theorem exists_tree_extension {A : Type} [Fintype A] {F : SimpleGraph A} (hF : F.IsAcyclic) :
    ∃ (T : SimpleGraph (A ⊕ Bool)) (s : A ⊕ Bool → Bool), T.IsTree ∧
      (∀ u v, T.Adj u v → s u ≠ s v) ∧ ∀ a b, F.Adj a b → T.Adj (.inl a) (.inl b) := by
  obtain ⟨T, h1, -, hT⟩ := (connected_top (V := A ⊕ Bool)).exists_isTree_le_of_le_of_isAcyclic
    le_top (isAcyclic_sum_bool hF)
  obtain ⟨c⟩ := hT.2.colorable_two
  refine ⟨T, fun u => decide (c u = 0), hT, fun u v huv => ?_, fun a b hab => h1 (by simpa using hab)⟩
  have h2 := c.valid huv
  intro h
  have h3 : c u = 0 ↔ c v = 0 := decide_eq_decide.1 h
  omega

section Weights

variable {V κ : Type} [Fintype V] [Fintype κ] {G : SimpleGraph V} {Q : κ → Finset V}
  {R : SimpleGraph κ} {l η d : ℝ}

open Classical in
theorem sum_card_le (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (P : V → Prop) :
    ∑ i, ‖(Q i).filter P‖ ≤ ‖univ.filter P‖ := by
  have h1 : (univ.biUnion fun i => (Q i).filter P).card = ∑ i, ((Q i).filter P).card :=
    card_biUnion fun i _ j _ hij => disjoint_filter_filter (hQ i j hij)
  have h2 : (univ.biUnion fun i => (Q i).filter P) ⊆ univ.filter P := fun v hv => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hv
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
  have h3 := card_le_card h2
  rw [h1] at h3
  exact_mod_cast h3

open Classical in
theorem le_sum_card (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hc : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖) (P : V → Prop) :
    ‖univ.filter P‖ - η * Fintype.card V ≤ ∑ i, ‖(Q i).filter P‖ := by
  have h1 : ∑ i, ‖(Q i).filter fun v => ¬ P v‖ ≤ ‖univ.filter fun v => ¬ P v‖ := by
    convert sum_card_le hQ fun v => ¬ P v
  have h2 : ∀ i, ‖(Q i).filter P‖ + ‖(Q i).filter fun v => ¬ P v‖ = ‖Q i‖ := fun i => by
    exact_mod_cast card_filter_add_card_filter_not (s := Q i) P
  have h3 : ‖univ.filter P‖ + ‖univ.filter fun v => ¬ P v‖ = Fintype.card V := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) P
    rw [card_univ] at this
    exact_mod_cast this
  have h4 : ∑ i, ‖(Q i).filter P‖ + ∑ i, ‖(Q i).filter fun v => ¬ P v‖ = ∑ i, ‖Q i‖ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => h2 i
  linarith [sub_mul 1 η (Fintype.card V : ℝ)]

open Classical in
/-- The weight of the non-neighbours of a cluster. -/
theorem nonadj_weight (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hR : ∀ i, l * Fintype.card V ≤ ∑ j with R.Adj i j, ‖Q j‖) (i : κ) :
    ∑ j with ¬ R.Adj i j, ‖Q j‖ ≤ (1 - l) * Fintype.card V := by
  have h1 := sum_filter_add_sum_filter_not univ (fun j => R.Adj i j) fun j => ‖Q j‖
  have h2 := sum_card_le hQ fun _ => True
  simp only [filter_true, card_univ] at h2
  linarith [hR i, sub_mul 1 l (Fintype.card V : ℝ)]

end Weights

section Near

variable {V κ : Type} [Fintype V] [Fintype κ] {G : SimpleGraph V} {Q : κ → Finset V}
  {R : SimpleGraph κ}

open Classical in
/-- The vertices `x` for which the first `m` clusters of a clique contain many more than half, and
the last cluster contains a positive proportion, of the neighbours of `x`. -/
def nearClass (G : SimpleGraph V) (Q : κ → Finset V) (R : SimpleGraph κ) (d : ℝ) {m : ℕ}
    (q : Fin (m + 1) → κ) : Set V :=
  {x | (∀ a b, a ≠ b → R.Adj (q a) (q b)) ∧
    (∀ k : Fin m, (1 / 2 + d) * ‖Q (q k.castSucc)‖ ≤ ‖(Q (q k.castSucc)).filter (G.Adj x)‖) ∧
    d * ‖Q (q (Fin.last m))‖ ≤ ‖(Q (q (Fin.last m))).filter (G.Adj x)‖}

open Classical in
theorem exists_mem_nearClass {m : ℕ} {α : ℝ} (hα : 0 < α) (hV : 0 < Fintype.card V)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hR : ∀ i, ((m : ℝ) / (m + 1) + α - α / 2) * Fintype.card V ≤ ∑ j with R.Adj i j, ‖Q j‖)
    (hc : (1 - α / 2) * Fintype.card V ≤ ∑ j, ‖Q j‖) (x : V)
    (hx : ((m : ℝ) / (m + 1) + α) * Fintype.card V ≤ G.degree x) :
    ∃ q : Fin (m + 1) → κ, x ∈ nearClass G Q R (α / 16) q := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hV
  let J₁ : Finset κ := univ.filter fun i => α / 16 * ‖Q i‖ ≤ ‖(Q i).filter (G.Adj x)‖
  let J₂ : Finset κ := univ.filter fun i => (1 / 2 + α / 16) * ‖Q i‖ ≤ ‖(Q i).filter (G.Adj x)‖
  have hdeg : ‖univ.filter (G.Adj x)‖ = G.degree x := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have h1 := le_sum_card hQ hc (G.Adj x)
  rw [hdeg] at h1
  have h2 : ∀ i, ‖(Q i).filter (G.Adj x)‖ ≤ α / 16 * ‖Q i‖ +
      (1 / 2 * (if i ∈ J₁ then ‖Q i‖ else 0) + 1 / 2 * (if i ∈ J₂ then ‖Q i‖ else 0)) := by
    intro i
    have hq : (0 : ℝ) ≤ ‖Q i‖ := Nat.cast_nonneg _
    have hle : ‖(Q i).filter (G.Adj x)‖ ≤ ‖Q i‖ := by exact_mod_cast card_filter_le _ _
    have h0 : 0 ≤ α / 16 * ‖Q i‖ := by positivity
    by_cases c2 : i ∈ J₂
    · have c1 : i ∈ J₁ := by
        have := (mem_filter.1 c2).2
        refine mem_filter.2 ⟨mem_univ _, le_trans ?_ this⟩
        gcongr
        linarith
      rw [ite_eq_left c1, ite_eq_left c2]
      linarith
    · have c3 : ‖(Q i).filter (G.Adj x)‖ < (1 / 2 + α / 16) * ‖Q i‖ := by
        by_contra! h
        exact c2 (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [ite_eq_right c2]
      by_cases c1 : i ∈ J₁
      · rw [ite_eq_left c1]
        linarith
      · have c4 : ‖(Q i).filter (G.Adj x)‖ < α / 16 * ‖Q i‖ := by
          by_contra! h
          exact c1 (mem_filter.2 ⟨mem_univ _, h⟩)
        rw [ite_eq_right c1]
        linarith
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_ite_mem, sum_ite_mem,
    univ_inter, univ_inter] at h3
  have htot : ∑ i, ‖Q i‖ ≤ n := by
    have := sum_card_le hQ fun _ => True
    simpa using this
  have hJ1 : ∑ i ∈ J₁, ‖Q i‖ ≤ n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _).trans htot
  have hJ2 : ∑ i ∈ J₂, ‖Q i‖ ≤ ∑ i ∈ J₁, ‖Q i‖ := by
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => Nat.cast_nonneg _
    refine mem_filter.2 ⟨mem_univ _, le_trans ?_ (mem_filter.1 hi).2⟩
    gcongr
    linarith
  set l : ℝ := (m : ℝ) / (m + 1) with hl
  have hl1 : (1 - l) * (m + 1) = 1 := by rw [hl]; field_simp; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl0 : 0 ≤ l := by positivity
  have h4 : α / 16 * ∑ i, ‖Q i‖ ≤ α / 16 * n := by gcongr
  have h5 : (l + α / 2 - α / 16) * n ≤
      1 / 2 * ∑ i ∈ J₁, ‖Q i‖ + 1 / 2 * ∑ i ∈ J₂, ‖Q i‖ := by
    have : (l + α / 2 - α / 16) * n = (l + α) * n - α / 2 * n - α / 16 * n := by ring
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_clique (R := R) (w := fun i => ‖Q i‖) (fun _ => Nat.cast_nonneg _)
    (nonadj_weight hQ hR) (m + 1) (Fin.snoc (fun _ => J₂) J₁) (fun a => by
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last, Fin.val_last]
        have h6 : (l + α / 2 - α / 16) * n ≤ ∑ i ∈ J₁, ‖Q i‖ := by linarith
        refine lt_of_lt_of_le ?_ h6
        rw [← mul_assoc]
        refine mul_lt_mul_of_pos_right ?_ hn
        nlinarith
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        have h6 : (2 * (l + α / 2 - α / 16) - 1) * n ≤ ∑ i ∈ J₂, ‖Q i‖ := by
          have : (2 * (l + α / 2 - α / 16) - 1) * n = 2 * ((l + α / 2 - α / 16) * n) - n := by ring
          linarith
        refine lt_of_lt_of_le ?_ h6
        rw [← mul_assoc]
        refine mul_lt_mul_of_pos_right ?_ hn
        have h7 : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.2
        have h8 : 0 < 1 - l := by
          by_contra! h
          nlinarith
        have h9 : ((a : ℕ) : ℝ) * (1 - l) ≤ (m - 1) * (1 - l) := by gcongr; linarith
        have h10 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith)
  refine ⟨q, hq2, fun k => ?_, ?_⟩
  · have := hq1 k.castSucc
    rw [Fin.snoc_castSucc] at this
    exact (mem_filter.1 this).2
  · have := hq1 (Fin.last m)
    rw [Fin.snoc_last] at this
    exact (mem_filter.1 this).2

/-- The index of a vertex class: one of the `m` independent sets, or a choice of a side in every tree
of the forest. -/
def clusterGraph (m l : ℕ) : SimpleGraph (Fin m ⊕ (Fin l → Bool)) :=
  (⊤ : SimpleGraph (Option (Fin m))).comap (Sum.elim some fun _ => none)

/-- The cluster of a vertex class. -/
def clusterIndex (m l : ℕ) : Fin m ⊕ (Fin l → Bool) → Fin (m + 1) :=
  Sum.elim Fin.castSucc fun _ => Fin.last m

theorem clusterIndex_ne {m l : ℕ} {i j : Fin m ⊕ (Fin l → Bool)} (h : (clusterGraph m l).Adj i j) :
    clusterIndex m l i ≠ clusterIndex m l j := by
  have h' : Sum.elim some (fun _ => none) i ≠ (Sum.elim some (fun _ => none) j : Option (Fin m)) := h
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h'
  · exact fun e => h' (congrArg some (Fin.castSucc_injective _ e))
  · exact fun e => (Fin.castSucc_lt_last i).ne e
  · exact fun e => (Fin.castSucc_lt_last j).ne' e
  · exact absurd rfl h'

end Near

open Classical in
/-- The upper bound for the chromatic threshold of near-acyclic graphs. The set `F` induces a
forest; `τ` gives one of the `m` independent sets, or `none` for the set `S`. -/
theorem chromBounded_of_near {W : Type} [Fintype W] (H : SimpleGraph W) (m : ℕ) (F : Set W)
    (τ : W → Option (Fin m)) (hF : (H.induce F).IsAcyclic)
    (hτ : ∀ u ∉ F, ∀ v ∉ F, H.Adj u v → τ u ≠ τ v)
    (hS : ∀ s : F → Bool, (∀ a b, (H.induce F).Adj a b → s a ≠ s b) → ∀ v ∉ F, τ v = none →
      ∀ a b : F, H.Adj v a → H.Adj v b → (H.induce F).Reachable a b → s a = s b)
    {α : ℝ} (hα : 0 < α) : ChromBounded H ((m : ℝ) / (m + 1) + α) := by
  wlog hα1 : α ≤ 1 generalizing α
  · exact (this one_pos le_rfl).mono (by linarith [not_le.1 hα1])
  obtain ⟨T, s, hT, hs, hFT⟩ := exists_tree_extension hF
  let CC := (H.induce F).ConnectedComponent
  have : Finite CC := Quot.finite _
  have : Fintype CC := Fintype.ofFinite CC
  let l := Fintype.card CC
  let eC : CC ≃ Fin l := Fintype.equivFin CC
  let comp : F → Fin l := fun a => eC ((H.induce F).connectedComponentMk a)
  set d := α / 16 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  obtain ⟨C₁, c, hc, hshatter⟩ := shatter hT hs l (d := d ^ (m + 1)) (by positivity)
  obtain ⟨ε₀, hε₀, hembed⟩ := embed_clusters (Fin m ⊕ (Fin l → Bool)) (Fintype.card W) hc hd0 hd1
  obtain ⟨M, n₀, hM, hcl⟩ := exists_clusters (η := α / 2) (d := d) (by positivity) hε₀ hd0
    (by rw [hd]; linarith)
  obtain ⟨n₁, hembed⟩ := hembed M hM
  refine ⟨max (max n₀ n₁) (M ^ (m + 1) * C₁), fun V _ G inst hG hdeg => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  by_contra hcol
  have hVn : max n₀ n₁ < Fintype.card V := by
    by_contra! h
    exact hcol (G.colorable_of_fintype.mono (h.trans (le_max_left _ _)))
  have hV : 0 < Fintype.card V := (Nat.zero_le _).trans_lt hVn
  have hdeg' : ∀ v, ((m : ℝ) / (m + 1) + α) * Fintype.card V ≤ G.degree v := fun v =>
    hdeg.trans (by exact_mod_cast G.minDegree_le_degree v)
  obtain ⟨κ, _, Q, R, hκ, hQ, hQn, hreg, hR, hc'⟩ := hcl V G ((m : ℝ) / (m + 1) + α)
    ((le_max_left _ _).trans hVn.le) hV (fun v => by convert hdeg' v)
  have hQ0 : ∀ i, (Q i).Nonempty := fun i => by
    have h1 := hQn i
    have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    rw [← card_pos]
    by_contra! h3
    rw [Nat.le_zero.1 h3] at h1
    simp only [Nat.cast_zero, mul_zero] at h1
    linarith
  -- a class of large chromatic number
  obtain ⟨q, hq⟩ := exists_not_colorable_of_cover (X := G) (S := Set.univ) (n := C₁)
    (fun q : Fin (m + 1) → κ => nearClass G Q R d q)
    (fun x _ => exists_mem_nearClass hα hV hQ hR hc' x (by convert hdeg' x)) (by
      refine fun h => hcol ((not_imp_not.1 not_colorable_induce_univ h).mono
        (le_trans ?_ (le_max_right _ _)))
      rw [Fintype.card_fun, Fintype.card_fin]
      gcongr)
  obtain ⟨x₀, hx₀⟩ : (nearClass G Q R d q).Nonempty := by
    by_contra! h
    rw [h] at hq
    exact hq (.of_isEmpty _)
  have hqR := hx₀.1
  -- shattered trees
  have : Nonempty (Q (q (Fin.last m))) := (hQ0 _).to_subtype
  have : ∀ k : Fin m, Nonempty (Q (q k.castSucc)) := fun k => (hQ0 _).to_subtype
  let N : V → Finset (Q (q (Fin.last m))) := fun x => univ.filter fun ω => G.Adj x ω
  let K : V → Finset (∀ k : Fin m, Q (q k.castSucc)) := fun x =>
    univ.filter fun p => ∀ k, G.Adj x (p k)
  obtain ⟨φ, hφ, -, hφT, hφN, R', hR', hφK⟩ := hshatter V (Q (q (Fin.last m)))
    (∀ k : Fin m, Q (q k.castSucc)) N K G (nearClass G Q R d q) (fun x hx => by
      simp only [N]
      rw [card_filter_coe (Q (q (Fin.last m))) (G.Adj x), Fintype.card_coe]
      refine le_trans ?_ hx.2.2
      gcongr
      exact pow_le_of_le_one hd0.le hd1 (Nat.succ_ne_zero m)) (fun x hx y hy _ => by
      have e1 : K x ∩ K y = Fintype.piFinset fun k =>
          (univ.filter fun v => G.Adj x v ∧ G.Adj y v : Finset (Q (q (Fin.castSucc k)))) := by
        ext p
        simp [K, forall_and]
      rw [e1, Fintype.card_piFinset, Fintype.card_pi]
      push_cast
      have e2 : ∀ k : Fin m, d * ‖Q (q k.castSucc)‖ ≤
          ‖univ.filter fun v : Q (q k.castSucc) => G.Adj x v ∧ G.Adj y v‖ := by
        intro k
        rw [card_filter_coe (Q (q k.castSucc)) fun v => G.Adj x v ∧ G.Adj y v, filter_and]
        have e3 : ‖(Q (q k.castSucc)).filter (G.Adj x)‖ + ‖(Q (q k.castSucc)).filter (G.Adj y)‖ ≤
            ‖Q (q k.castSucc)‖ +
              ‖(Q (q k.castSucc)).filter (G.Adj x) ∩ (Q (q k.castSucc)).filter (G.Adj y)‖ := by
          have := card_union_add_card_inter ((Q (q k.castSucc)).filter (G.Adj x))
            ((Q (q k.castSucc)).filter (G.Adj y))
          have h' := card_le_card (union_subset (filter_subset (G.Adj x) (Q (q k.castSucc)))
            (filter_subset (G.Adj y) (Q (q k.castSucc))))
          exact_mod_cast (by omega : _ ≤ _)
        have e4 := hx.2.1 k
        have e5 := hy.2.1 k
        have e6 : 0 ≤ d * ‖Q (q k.castSucc)‖ := by positivity
        linarith
      calc _ ≤ d ^ m * ∏ k : Fin m, (Fintype.card (Q (q k.castSucc)) : ℝ) := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd0.le hd1 (Nat.le_succ m))
              (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = ∏ k : Fin m, d * ‖Q (q k.castSucc)‖ := by simp [prod_mul_distrib]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun k _ => e2 k) hq
  -- the embedding
  let side : W → Fin l → Bool := fun v i =>
    if h : ∃ a : F, H.Adj v a ∧ comp a = i then s (.inl h.choose) else false
  have hside : ∀ v ∉ F, τ v = none → ∀ a : F, H.Adj v a → side v (comp a) = s (.inl a) := by
    intro v hv hτv a ha
    have h : ∃ b : F, H.Adj v b ∧ comp b = comp a := ⟨a, ha, rfl⟩
    simp only [side, h, dite_true]
    refine hS (fun a => s (.inl a)) (fun a b hab => hs _ _ (hFT a b hab)) v hv hτv _ _
      h.choose_spec.1 ha ?_
    exact ConnectedComponent.exact (eC.injective h.choose_spec.2)
  let f : W → Fin m ⊕ (Fin l → Bool) := fun v => match τ v with
    | some k => .inl k
    | none => .inr (side v)
  let A : Fin m ⊕ (Fin l → Bool) → Finset V := fun i => match i with
    | .inl k => (Q (q k.castSucc)).filter fun v => ∀ i w, G.Adj (φ i w) v
    | .inr u => (Q (q (Fin.last m))).filter fun v => ∀ i w, s w = u i → G.Adj (φ i w) v
  let φ' : W → V := fun w => if h : w ∈ F then φ (comp ⟨w, h⟩) (.inl ⟨w, h⟩) else x₀
  have hφ' : ∀ w (h : w ∈ F), φ' w = φ (comp ⟨w, h⟩) (.inl ⟨w, h⟩) := fun w h => dite_eq_left h
  refine hG (hembed W V H G F φ' f (fun i => Q (q (clusterIndex m l i))) A (clusterGraph m l) ε₀
    rfl ((le_max_right _ _).trans hVn.le) hV le_rfl
    (fun i j hij => hreg _ _ (hqR _ _ (clusterIndex_ne hij))) (fun i => ?_) (fun i => ?_)
    (fun i => hQn _) (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)
    (fun u hu v hv huv a ha => ?_) (fun u hu v hv huv => ?_))
  · rcases i with k | u
    · exact filter_subset _ _
    · exact filter_subset _ _
  · rcases i with k | u
    · refine density_pi (fun k : Fin m => Q (q k.castSucc)) (fun k => hQ0 _) R' hR' k _ ?_
      intro p hp i w
      exact (mem_filter.1 (hφK i w hp)).2 k
    · obtain ⟨R₁, h1, h2⟩ := hφN u
      rw [Fintype.card_coe] at h1
      refine h1.trans ?_
      have h3 : R₁ ⊆ univ.filter fun v : Q (q (Fin.last m)) => ∀ i w, s w = u i →
          G.Adj (φ i w) v := fun v hv =>
        mem_filter.2 ⟨mem_univ _, fun i w hw => (mem_filter.1 (h2 i w hw hv)).2⟩
      have h4 := card_le_card h3
      rw [card_filter_coe (Q (q (Fin.last m))) fun v => ∀ i w, s w = u i → G.Adj (φ i w) v] at h4
      exact_mod_cast h4
  · rw [hφ' u hu, hφ' v hv] at huv
    exact congrArg Subtype.val (Sum.inl_injective (hφ _ _ _ _ huv).2)
  · rw [hφ' u hu, hφ' v hv]
    have h1 : (H.induce F).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    have h2 : comp ⟨u, hu⟩ = comp ⟨v, hv⟩ := congrArg eC (ConnectedComponent.sound h1.reachable)
    rw [h2]
    exact hφT _ _ _ (hFT _ _ h1)
  · rw [hφ' u hu]
    rcases hτv : τ v with - | k
    · have h1 : f v = .inr (side v) := by simp only [f, hτv]
      rw [h1] at ha
      exact (mem_filter.1 ha).2 _ _ (hside v hv hτv ⟨u, hu⟩ huv.symm).symm
    · have h1 : f v = .inl k := by simp only [f, hτv]
      rw [h1] at ha
      exact (mem_filter.1 ha).2 _ _
  · have h1 : ∀ w, Sum.elim some (fun _ => none) (f w) = τ w := by
      intro w
      rcases hτw : τ w with - | k <;> simp only [f, hτw, Sum.elim_inl, Sum.elim_inr]
    change Sum.elim some (fun _ => none) (f u) ≠ Sum.elim some (fun _ => none) (f v)
    rw [h1, h1]
    exact hτ u hu v hv huv

end FoxWigdersonRemovalThresholds
