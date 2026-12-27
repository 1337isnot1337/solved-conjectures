import Mathlib.Combinatorics.SimpleGraph.Circulant
import Conjectures.ErdosMoserBilevelSubgraphs.Sharp
import Conjectures.ErdosMoserBilevelSubgraphs.Upper

/-!
# Theorem 1: the largest guaranteed bilevel subgraph

The three extremal quantities `sMinus ≤ sCommon ≤ sPlus` and their bounds, the deficit form
`sharp_bilevel_bounds`, and the four-cycle example.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical

/-! ### Elementary facts about packing sizes -/

/-- A packing has no more edges than the graph. -/
theorem HasBilevelSize.le_card_edges {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : HasBilevelSize G k) : k ≤ Nat.card G.edgeSet := by
  have := Fintype.ofFinite V
  obtain ⟨r, P, hd, ha, hs⟩ := hk
  let E : Fin r → Finset (Sym2 V) := fun i =>
    (P (i, false) ×ˢ P (i, true)).image fun x => s(x.1, x.2)
  have huniq : ∀ (p q : Fin r × Bool) (v : V), v ∈ P p → v ∈ P q → p = q := by
    intro p q v hp hq
    by_contra h
    exact Finset.disjoint_left.1 (hd p q h) hp hq
  have hE : ∀ i, (E i).card = (P (i, false)).card * (P (i, true)).card := by
    intro i
    rw [card_image_of_injOn, card_product]
    rintro ⟨a, b⟩ hx ⟨c, d⟩ hy hxy
    rw [mem_coe, mem_product] at hx hy
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp at h1 h2; rw [h1, h2]
    · dsimp at h1
      have := huniq (i, false) (i, true) a hx.1 (h1 ▸ hy.2)
      simp at this
  have hdisj : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint E := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun e he he' => hij ?_
    obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.1 he
    obtain ⟨⟨c, d⟩, hy, hcd⟩ := mem_image.1 he'
    rw [mem_product] at hx hy
    rcases Sym2.eq_iff.1 hcd with ⟨h1, -⟩ | ⟨h1, -⟩
    · dsimp at h1
      exact (Prod.mk.inj (huniq (i, false) (j, false) a hx.1 (h1 ▸ hy.1))).1
    · dsimp at h1
      exact (Prod.mk.inj (huniq (i, true) (j, false) b hx.2 (h1 ▸ hy.1))).1
  have hsub : univ.biUnion E ⊆ G.edgeFinset := by
    refine biUnion_subset.2 fun i _ e he => ?_
    obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.1 he
    rw [mem_product] at hx
    rw [SimpleGraph.mem_edgeFinset]
    exact ha i a hx.1 b hx.2
  have := card_le_card hsub
  rw [card_biUnion hdisj, sum_congr rfl fun i _ => hE i, hs, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] at this
  exact this

/-- `a(G)`: the end of the initial interval of attainable sizes. -/
noncomputable def initialInterval {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∀ j ≤ k, HasBilevelSize G j}

/-- `b(G)`: the largest attainable size. -/
noncomputable def maxSize {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | HasBilevelSize G k}

section Finite

variable {V : Type*} [Finite V] (G : SimpleGraph V)

theorem bddAbove_sizes : BddAbove {k | HasBilevelSize G k} :=
  ⟨Nat.card G.edgeSet, fun _ hk => hk.le_card_edges⟩

theorem bddAbove_initial : BddAbove {k | ∀ j ≤ k, HasBilevelSize G j} :=
  (bddAbove_sizes G).mono fun _ hk => hk _ le_rfl

omit [Finite V] in
theorem nonempty_initial : {k | ∀ j ≤ k, HasBilevelSize G j}.Nonempty :=
  ⟨0, fun j hj => by rw [Nat.le_zero.1 hj]; exact hasBilevelSize_zero G⟩

theorem hasBilevelSize_of_le_initialInterval {j : ℕ} (hj : j ≤ initialInterval G) :
    HasBilevelSize G j :=
  Nat.sSup_mem (nonempty_initial G) (bddAbove_initial G) j hj

theorem le_initialInterval {k : ℕ} (h : ∀ j ≤ k, HasBilevelSize G j) :
    k ≤ initialInterval G :=
  le_csSup (bddAbove_initial G) h

theorem le_maxSize {k : ℕ} (h : HasBilevelSize G k) : k ≤ maxSize G :=
  le_csSup (bddAbove_sizes G) h

theorem hasBilevelSize_maxSize : HasBilevelSize G (maxSize G) :=
  Nat.sSup_mem ⟨0, hasBilevelSize_zero G⟩ (bddAbove_sizes G)

theorem initialInterval_le_maxSize : initialInterval G ≤ maxSize G :=
  le_maxSize G (hasBilevelSize_of_le_initialInterval G le_rfl)

end Finite

/-- There is a graph with exactly `m` edges on any number `n` of vertices with
`m ≤ n.choose 2`. -/
theorem exists_graph_card_edges {n m : ℕ} (h : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m := by
  have hc : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hc ▸ h)
  refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))), ?_⟩
  have : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet = (S : Set _) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he hd
    have h1 := hS he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] at h1
    exact h1 hd
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, hSc]

theorem exists_graph (m : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m := by
  refine ⟨m + 1, exists_graph_card_edges ?_⟩
  rw [Nat.choose_succ_succ', Nat.choose_one_right]
  exact Nat.le_add_right _ _

/-! ### The extremal quantities -/

/-- `s₋(m)`: the least `a(G)` over graphs with `m` edges. -/
noncomputable def sMinus (m : ℕ) : ℕ :=
  sInf {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m ∧ initialInterval G = x}

/-- `s(m)`, the Erdős–Moser quantity: the largest size attainable in every graph with `m`
edges. -/
noncomputable def sCommon (m : ℕ) : ℕ :=
  sSup {k | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m → HasBilevelSize G k}

/-- `s₊(m)`: the least `b(G)` over graphs with `m` edges. -/
noncomputable def sPlus (m : ℕ) : ℕ :=
  sInf {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m ∧ maxSize G = x}

theorem bddAbove_common (m : ℕ) : BddAbove
    {k | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m → HasBilevelSize G k} := by
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨n, G, hG⟩ := exists_graph m
  exact hG ▸ (hk n G hG).le_card_edges

theorem sMinus_le_sCommon (m : ℕ) : sMinus m ≤ sCommon m := by
  refine le_csSup (bddAbove_common m) fun n G hG => ?_
  exact hasBilevelSize_of_le_initialInterval G (Nat.sInf_le ⟨n, G, hG, rfl⟩)

theorem sCommon_le_sPlus (m : ℕ) : sCommon m ≤ sPlus m := by
  obtain ⟨n, G, hG⟩ := exists_graph m
  have hne : {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nat.card G.edgeSet = m ∧ maxSize G = x}.Nonempty := ⟨_, n, G, hG, rfl⟩
  obtain ⟨n', G', hG', hb⟩ := Nat.sInf_mem hne
  refine csSup_le ⟨0, fun _ G _ => hasBilevelSize_zero G⟩ fun k hk => ?_
  unfold sPlus
  rw [← hb]
  exact le_maxSize G' (hk n' G' hG')

/-! ### Theorem 1 -/

theorem tendsto_sqrt_nat : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_sqrt_nat : Tendsto (fun m : ℕ => log (√(m : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp tendsto_sqrt_nat

/-- **Theorem 1, lower bound.** Every graph with `m` edges realizes every size up to
`cX(h - 2 log h - C)`, where `c = e/√2`, `X = √m` and `h = log X`. -/
theorem lower_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → Nat.card G.edgeSet = m →
      ∀ k : ℕ, (k : ℝ) ≤ cst * √m * (log √m - 2 * log (log √m) - C) →
        HasBilevelSize G k := by
  have hE0 : 0 ≤ E0 := by
    have := Klam_nonneg
    unfold E0; positivity
  refine ⟨7 + E0, by linarith, ?_⟩
  filter_upwards [tendsto_log_sqrt_nat.eventually eventually_large,
    eventually_ge_atTop 1] with m hl hm1 V G hV hG k hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hX : exp (log √(m : ℝ)) = √(m : ℝ) := exp_log (sqrt_pos.2 hm0)
  refine lower_of_large G hl ?_ ?_
  · rw [hX, sq_sqrt hm0.le, hG]
  · rw [hX]
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg cst_pos.le (sqrt_nonneg _)))
    have h1 := hl.log_L
    unfold Dp
    linarith [h1.2.1, h1.2.2]

theorem eventually_cst_sqrt : ∀ᶠ m : ℕ in atTop, 1 ≤ cst * √(m : ℝ) := by
  filter_upwards [tendsto_sqrt_nat.eventually_ge_atTop 1] with m hm
  have := mul_le_mul cst_bounds.1 hm zero_le_one cst_pos.le
  simpa using this

/-- **Theorem 1.** For all large `m`,
`cX(h - 2 log h - C₁) ≤ s₋(m) ≤ s(m) ≤ s₊(m) ≤ cX(h - log h + C₂)`. -/
theorem theorem_one : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ m : ℕ in atTop,
    cst * √m * (log √m - 2 * log (log √m) - C₁) ≤ sMinus m ∧
    sMinus m ≤ sCommon m ∧ sCommon m ≤ sPlus m ∧
    (sPlus m : ℝ) ≤ cst * √m * (log √m - log (log √m) + C₂) := by
  obtain ⟨C₁, hC₁, hlow⟩ := lower_bound.{0}
  obtain ⟨C₂, hC₂, hup⟩ := upper_bound
  refine ⟨C₁ + 1, C₂, by linarith, hC₂, ?_⟩
  filter_upwards [hlow, hup, eventually_cst_sqrt] with m h1 h2 h3
  refine ⟨?_, sMinus_le_sCommon m, sCommon_le_sPlus m, ?_⟩
  · set v := cst * √m * (log √m - 2 * log (log √m) - C₁) with hv
    have e : cst * √m * (log √m - 2 * log (log √m) - (C₁ + 1)) = v - cst * √m := by
      rw [hv]; ring
    rw [e]
    obtain ⟨n, G, hG⟩ := exists_graph m
    have hne : {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        Nat.card G.edgeSet = m ∧ initialInterval G = x}.Nonempty := ⟨_, n, G, hG, rfl⟩
    obtain ⟨n', G', hG', ha⟩ := Nat.sInf_mem hne
    have hfl : ⌊v⌋₊ ≤ sMinus m := by
      unfold sMinus
      rw [← ha]
      refine le_initialInterval G' fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hasBilevelSize_zero G'
      refine h1 _ G' inferInstance hG' j ?_
      exact (Nat.le_floor_iff' hj0.ne').1 hj
    have h4 : (⌊v⌋₊ : ℝ) ≤ sMinus m := by exact_mod_cast hfl
    have h5 := Nat.lt_floor_add_one v
    linarith
  · obtain ⟨n, G, hG, hb⟩ := h2
    have h4 : sPlus m ≤ maxSize G := Nat.sInf_le ⟨n, G, hG, rfl⟩
    exact le_trans (by exact_mod_cast h4) (hb _ (hasBilevelSize_maxSize G))

/-- The main term `(e / (2√2)) √m log m`. -/
noncomputable def leadingTerm (m : ℕ) : ℝ :=
  exp 1 / (2 * √2) * √m * log m

/-- The scale `√m log log m` of the deficit. -/
noncomputable def deficitScale (m : ℕ) : ℝ :=
  √m * log (log m)

/-- **The deficit from the main term has order `√m log log m`**: every graph with `m` edges
realizes every size up to some `t ≥ M - C D_m`, and some graph with `m` edges has no packing
larger than `M - c D_m`. -/
theorem sharp_bilevel_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        (∃ t : ℕ, leadingTerm m - C * deficitScale m ≤ (t : ℝ) ∧
          ∀ (V : Type*) (G : SimpleGraph V), Finite V → Nat.card G.edgeSet = m →
            ∀ k : ℕ, k ≤ t → HasBilevelSize G k) ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m ∧
          ∀ k : ℕ, HasBilevelSize G k → (k : ℝ) ≤ leadingTerm m - c * deficitScale m := by
  obtain ⟨C₁, hC₁, hlow⟩ := lower_bound
  obtain ⟨C₂, hC₂, hup⟩ := upper_bound
  have hc := cst_pos
  have hll : Tendsto (fun m : ℕ => log (log (m : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨cst / 2, cst * (C₁ + 3), by positivity, by nlinarith, ?_⟩
  rw [← eventually_atTop]
  filter_upwards [hlow, hup, eventually_cst_sqrt, eventually_ge_atTop 3,
    hll.eventually_ge_atTop (2 * (log 2 + C₂) + 1),
    tendsto_log_sqrt_nat.eventually_ge_atTop 1] with m h1 h2 h3 h4 h5 h6
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hlogm : log √(m : ℝ) = log m / 2 := log_sqrt hm0.le
  have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
  have hll1 : 1 ≤ log (log (m : ℝ)) := by linarith
  have hlm : 0 < log (m : ℝ) := by linarith
  have hhh : log (log √(m : ℝ)) = log (log m) - log 2 := by
    rw [hlogm, log_div hlm.ne' two_ne_zero]
  have hlead : leadingTerm m = cst * √m * log √m := by
    unfold leadingTerm cst
    rw [hlogm]
    ring
  have hX0 : 0 ≤ cst * √(m : ℝ) := mul_nonneg hc.le (sqrt_nonneg _)
  have hD : cst * deficitScale m = cst * √m * log (log m) := by
    unfold deficitScale; ring
  constructor
  · set v := cst * √m * (log √m - 2 * log (log √m) - C₁) with hv
    refine ⟨⌊v⌋₊, ?_, fun V G hV hG k hk => ?_⟩
    · have h7 : leadingTerm m - cst * (C₁ + 3) * deficitScale m ≤ v - 1 := by
        have h8 : 0 ≤ log (log √(m : ℝ)) := log_nonneg h6
        have e : v = cst * √m * log √m
            - cst * √m * (2 * log (log √m) + C₁) := by rw [hv]; ring
        have e2 : cst * (C₁ + 3) * deficitScale m
            = cst * √m * ((C₁ + 3) * log (log m)) := by unfold deficitScale; ring
        have h9 : 2 * log (log √(m : ℝ)) + C₁ + 1 ≤ (C₁ + 3) * log (log m) := by
          have := le_mul_of_one_le_right hC₁.le hll1
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9 hX0
        rw [hlead, e, e2]
        linarith
      have := Nat.lt_floor_add_one v
      linarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact hasBilevelSize_zero G
      exact h1 V G hV hG k ((Nat.le_floor_iff' hk0.ne').1 hk)
  · obtain ⟨n, G, hG, hb⟩ := h2
    refine ⟨n, G, hG, fun k hk => (hb k hk).trans ?_⟩
    have h7 : C₂ + log (log m) / 2 ≤ log (log √(m : ℝ)) := by rw [hhh]; linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hX0
    have e : cst / 2 * deficitScale m = cst * √m * (log (log m) / 2) := by
      unfold deficitScale; ring
    rw [hlead, e]
    linarith

/-- The four-cycle of Section 1 has a packing with four edges and none with three, so the
attainable sizes need not form an interval. -/
theorem four_cycle : HasBilevelSize (SimpleGraph.cycleGraph 4) 4 ∧
    ¬ HasBilevelSize (SimpleGraph.cycleGraph 4) 3 := by
  constructor
  · refine ⟨1, fun q => if q.2 then {1, 3} else {0, 2}, ?_, ?_, ?_⟩
    · rintro ⟨i, b⟩ ⟨j, c⟩ hne
      obtain rfl : i = j := Subsingleton.elim i j
      cases b <;> cases c <;> simp_all
    · intro i u hu v hv
      simp only [Bool.false_eq_true, ite_false, ite_true, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    · simp
  · rintro ⟨r, P, hdisj, hadj, hsum⟩
    set a : Fin r → ℕ := fun i => (P (i, false)).card with ha
    set b : Fin r → ℕ := fun i => (P (i, true)).card with hb
    have hsum' : ∑ i, a i * b i = 3 := hsum
    have hverts : ∑ i, (a i + b i) ≤ 4 := by
      have h1 : ∑ q : Fin r × Bool, (P q).card ≤ 4 := by
        rw [← card_biUnion fun x _ y _ h => hdisj x y h]
        exact (card_le_univ _).trans_eq (Fintype.card_fin 4)
      rw [Fintype.sum_prod_type] at h1
      simpa only [Fintype.sum_bool, Nat.add_comm, a, b] using h1
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin r)), a i * b i ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (by rw [hsum']; norm_num)
    have hi3 : a i * b i ≤ 3 :=
      hsum' ▸ single_le_sum (f := fun i => a i * b i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hai : 1 ≤ a i := Nat.pos_of_ne_zero fun h => hi (by rw [h, zero_mul])
    have hbi : 1 ≤ b i := Nat.pos_of_ne_zero fun h => hi (by rw [h, mul_zero])
    have hab : a i + b i ≤ 4 :=
      (single_le_sum (f := fun i => a i + b i) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        hverts
    -- this component cannot be all of the three edges
    have hne3 : a i * b i ≠ 3 := by
      intro h3
      have hcases : a i = 1 ∧ b i = 3 ∨ a i = 3 ∧ b i = 1 := by
        have h1 : a i ≤ 3 := by omega
        have h2 : b i ≤ 3 := by omega
        interval_cases h : a i <;> omega
      have hdeg : ∀ u : Fin 4, ∀ S : Finset (Fin 4), S.card = 3 →
          ¬ ∀ v ∈ S, (SimpleGraph.cycleGraph 4).Adj u v := by decide
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨u, hu⟩ := card_pos.1 (show 0 < (P (i, false)).card by change 0 < a i; omega)
        exact hdeg u _ h2 fun v hv => hadj i u hu v hv
      · obtain ⟨u, hu⟩ := card_pos.1 (show 0 < (P (i, true)).card by change 0 < b i; omega)
        exact hdeg u _ h1 fun v hv => (hadj i v hv u hu).symm
    -- so a second component is needed, and four vertices do not suffice
    have hsplit := add_sum_erase univ (fun i => a i * b i) (mem_univ i)
    have hsplit' := add_sum_erase univ (fun i => a i + b i) (mem_univ i)
    obtain ⟨j, hj, hj0⟩ : ∃ j ∈ univ.erase i, a j * b j ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (by omega)
    have haj : 1 ≤ a j := Nat.pos_of_ne_zero fun h => hj0 (by rw [h, zero_mul])
    have hbj : 1 ≤ b j := Nat.pos_of_ne_zero fun h => hj0 (by rw [h, mul_zero])
    have h2 : a j + b j ≤ ∑ k ∈ univ.erase i, (a k + b k) :=
      single_le_sum (f := fun i => a i + b i) (fun _ _ => Nat.zero_le _) hj
    have h3 : a j * b j ≤ ∑ k ∈ univ.erase i, a k * b k :=
      single_le_sum (f := fun i => a i * b i) (fun _ _ => Nat.zero_le _) hj
    have hi1 : a i = 1 ∧ b i = 1 := by
      have h1 : a i ≤ 3 := by omega
      have h2 : b i ≤ 3 := by omega
      have h3 : a j + b j ≤ 2 := by omega
      constructor <;> omega
    have hj1 : a j = 1 ∧ b j = 1 := by constructor <;> omega
    have hsum2 : ∑ k ∈ univ.erase i, a k * b k = 2 := by
      rw [hi1.1, hi1.2] at hsplit; omega
    have h5 := add_sum_erase (univ.erase i) (fun i => a i * b i) hj
    have h6 := add_sum_erase (univ.erase i) (fun i => a i + b i) hj
    obtain ⟨k, hk, hk0⟩ : ∃ k ∈ (univ.erase i).erase j, a k * b k ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (by rw [hj1.1, hj1.2] at h5; omega)
    have hak : 1 ≤ a k := Nat.pos_of_ne_zero fun h => hk0 (by rw [h, zero_mul])
    have hbk : 1 ≤ b k := Nat.pos_of_ne_zero fun h => hk0 (by rw [h, mul_zero])
    have h7 : a k + b k ≤ ∑ k ∈ (univ.erase i).erase j, (a k + b k) :=
      single_le_sum (f := fun i => a i + b i) (fun _ _ => Nat.zero_le _) hk
    omega

end ErdosMoserBilevelSubgraphs
