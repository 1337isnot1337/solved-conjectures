import Conjectures.GemHomThreshold.VC
import Conjectures.GemHomThreshold.Colour

/-!
# The homomorphism threshold of the gem is `2/5`

Gishboliner, Huang and Liu (arXiv 2608.24623, Section 8) expected that the homomorphism threshold
of the gem `P₄⁺` is `1/3`. This file proves that it is `2/5`, also when only graphs of bounded
VC-dimension count.

* `gem`, `homThreshold`, `vcHomThreshold`: the gem and the two thresholds, as infima of sets of
  real numbers (`GemHomThreshold.Basic`).
* `lemma_one_components`, `lemma_one_edges`, `lemma_one_odd_walk`: Lemma 1 on `P₄`-free graphs
  (`GemHomThreshold.Basic`).
* `host`, `proposition_two`: the graphs `G_{k,N}` of the lower bound and their properties
  (`GemHomThreshold.Host` and `GemHomThreshold.VC`).
* `large_gem_free_colorable`: large gem-free graphs with minimum degree at least `(2/5 + ε)n` are
  4-colourable (`GemHomThreshold.Upper` and `GemHomThreshold.Colour`).
* `homThreshold_gem`: the Theorem.
-/

namespace GemHomThreshold

open Finset

/-! ## The upper bound -/

/-- The disjoint union of all gem-free graphs on the vertex sets `Fin m` with `m < M`. -/
def unionGraph (M : ℕ) :
    SimpleGraph (Σ i : (Σ m : Fin M, {G : SimpleGraph (Fin m) // gem.Free G}), Fin i.1) where
  Adj x y := ∃ h : x.1 = y.1, y.1.2.1.Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hadj⟩
    obtain rfl : i = j := h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by rintro ⟨i, x⟩ ⟨_, hadj⟩; exact hadj.ne rfl⟩

theorem unionGraph_free (M : ℕ) : gem.Free (unionGraph M) := by
  rw [gem_free_iff]
  rintro ⟨⟨i, w⟩, ⟨ia, a⟩, ⟨ib, b⟩, ⟨ic, c⟩, ⟨id, d⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨hd, hd'⟩,
    ⟨_, hab⟩, ⟨_, hbc⟩, ⟨_, hcd⟩, hac, hbd, had⟩
  obtain rfl : i = ia := ha
  obtain rfl : i = ib := hb
  obtain rfl : i = ic := hc
  obtain rfl : i = id := hd
  exact (gem_free_iff _).1 i.2.2 ⟨w, a, b, c, d, ha', hb', hc', hd', hab, hbc, hcd,
    fun e => hac (by rw [e]), fun e => hbd (by rw [e]), fun e => had (by rw [e])⟩

/-- Every gem-free graph on fewer than `M` vertices has a homomorphism to `unionGraph M`. -/
theorem hom_unionGraph {M : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : gem.Free G)
    (hV : Fintype.card V < M) : Nonempty (G →g unionGraph M) := by
  let e := Fintype.equivFin V
  let ψ : G ≃g G.map e.toEmbedding := SimpleGraph.Iso.map e G
  have hfree : gem.Free (G.map e.toEmbedding) := fun h =>
    hG (h.trans ⟨ψ.symm.toCopy⟩)
  exact ⟨⟨fun v => ⟨⟨⟨_, hV⟩, ⟨_, hfree⟩⟩, ψ v⟩, fun h => ⟨rfl, ψ.map_rel_iff.2 h⟩⟩⟩

/-- A graph on at most four vertices is gem-free. -/
theorem free_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (h : Fintype.card V < 5) :
    gem.Free G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at this
  omega

/-- Every `α > 2/5` has the property in the definition of `δ_hom(P₄⁺)`. -/
theorem mem_homSet {α : ℝ} (hα : 2 / 5 < α) : α ∈ homSet gem := by
  obtain ⟨n₀, h⟩ := large_gem_free_colorable (ε := α - 2 / 5) (by linarith)
  refine ⟨by linarith, _, Fintype.ofFinite _, unionGraph (max n₀ 5), unionGraph_free _, ?_⟩
  intro V _ G _ hG hdeg
  by_cases hV : n₀ ≤ Fintype.card V
  · obtain ⟨col⟩ := h V G hG hV (by rwa [add_sub_cancel])
    obtain ⟨ψ⟩ := hom_unionGraph (M := max n₀ 5)
      (free_of_card_lt (⊤ : SimpleGraph (Fin 4)) (by simp)) (by simp)
    exact ⟨ψ.comp col⟩
  · exact hom_unionGraph hG (lt_max_of_lt_left (not_le.1 hV))

/-! ## The lower bound -/

/-- Proposition 2. The graph `G_{k,N}` is gem-free and has `5kN + 180k` vertices, minimum degree at
least `2kN` and VC-dimension at most 10, and it has no homomorphism to a gem-free graph on fewer
than `3k` vertices. -/
theorem proposition_two {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj), gem.Free G ∧
      Fintype.card V = 5 * k * N + 180 * k ∧ 2 * k * N ≤ G.minDegree ∧ graphVCDim G ≤ 10 ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), gem.Free F → Fintype.card X < 3 * k →
        IsEmpty (G →g F) := by
  classical
  exact ⟨HV k N, inferInstance, host k N, inferInstance, host_free, HV.card_eq, host_minDegree hk,
    host_vcDim k N, fun X _ F hF hX => host_no_small_image hN hF hX⟩

/-- Remark 1: for `k ≥ 2` the graph `G_{k,N}` is not 4-colourable. -/
theorem host_not_colorable {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N) : ¬ (host k N).Colorable 4 := by
  rintro ⟨col⟩
  exact (host_no_small_image hN (free_of_card_lt (⊤ : SimpleGraph (Fin 4)) (by simp))
    (by simp only [Fintype.card_fin]; omega)).false col

/-- No `α < 2/5` has the property in the definition of the VC-bounded threshold of the gem. -/
theorem le_of_mem_vcHomSet {α : ℝ} (hα : α ∈ vcHomSet gem) : 2 / 5 ≤ α := by
  obtain ⟨h0, h⟩ := hα
  by_contra! hlt
  obtain ⟨X, _, F, hF, h⟩ := h 10
  obtain ⟨N, hN⟩ := exists_nat_gt (180 * α / (2 - 5 * α))
  have hpos : 0 < 2 - 5 * α := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ hpos] at hN
  obtain ⟨V, _, G, _, hG, hcard, hdeg, hvc, hno⟩ :=
    proposition_two (Nat.succ_pos (Fintype.card X)) (Nat.cast_pos.1 hN0)
  obtain ⟨φ⟩ := h V G hG hvc (by
    have h1 : ((2 * (Fintype.card X).succ * N : ℕ) : ℝ) ≤ G.minDegree := by exact_mod_cast hdeg
    refine le_trans ?_ h1
    rw [hcard]
    have hk : (0 : ℝ) < (Fintype.card X).succ := by positivity
    generalize (Fintype.card X).succ = k at hk
    push_cast
    have := mul_lt_mul_of_pos_left hN hk
    linarith)
  exact (hno X F hF (by omega)).false φ

/-! ## The Theorem -/

/-- The VC-bounded threshold of the gem is at most its homomorphism threshold. -/
theorem vcHomThreshold_le : vcHomThreshold gem ≤ homThreshold gem :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ ⟨1, mem_homSet (by norm_num)⟩ (homSet_subset_vcHomSet gem)

/-- **Theorem.** The homomorphism threshold and the VC-bounded homomorphism threshold of the gem
are both `2/5`. -/
theorem homThreshold_gem : homThreshold gem = 2 / 5 ∧ vcHomThreshold gem = 2 / 5 := by
  have h1 : homThreshold gem ≤ 2 / 5 := le_of_forall_gt_imp_ge_of_dense fun α hα =>
    csInf_le ⟨0, fun _ h => h.1⟩ (mem_homSet hα)
  have h2 : 2 / 5 ≤ vcHomThreshold gem := le_csInf
    ⟨1, homSet_subset_vcHomSet gem (mem_homSet (by norm_num))⟩ fun _ h => le_of_mem_vcHomSet h
  have h3 := vcHomThreshold_le
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h3.trans h1) h2⟩

/-- The value `1/3` expected by Gishboliner, Huang and Liu is not correct. -/
theorem homThreshold_gem_ne : homThreshold gem ≠ 1 / 3 := by
  rw [homThreshold_gem.1]; norm_num


/-- The converse of `graphVCDim_le`: a shattered set has at most `graphVCDim G` elements. -/
theorem Shat.card_le {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset V} (h : Shat G T) :
    T.card ≤ graphVCDim G := by
  classical
  unfold graphVCDim
  refine Finset.Shatters.card_le_vcDim fun S hS => ?_
  obtain ⟨u, hu⟩ := h S hS
  refine ⟨_, mem_image_of_mem _ (mem_univ u), ?_⟩
  ext z
  simp only [mem_inter, mem_filter, mem_univ, true_and]
  exact ⟨fun hz => (hu z hz.1).1 hz.2, fun hz => ⟨hS hz, (hu z (hS hz)).2 hz⟩⟩

/-- `graphVCDim G ≤ d` says that every set shattered by neighbourhoods has at most `d` elements. -/
theorem graphVCDim_le_iff {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    graphVCDim G ≤ d ↔ ∀ T, Shat G T → T.card ≤ d :=
  ⟨fun h _ hT => hT.card_le.trans h, graphVCDim_le⟩

/-- No `α < 2/5` has the property in the definition of `δ_hom(P₄⁺)`. -/
theorem le_of_mem_homSet {α : ℝ} (hα : α ∈ homSet gem) : 2 / 5 ≤ α :=
  le_of_mem_vcHomSet (homSet_subset_vcHomSet gem hα)

end GemHomThreshold
