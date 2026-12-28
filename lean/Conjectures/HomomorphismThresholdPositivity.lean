import Conjectures.HomomorphismThresholdPositivity.Dense
import Conjectures.HomomorphismThresholdPositivity.Sparse
import Conjectures.HomomorphismThresholdPositivity.Upper

/-!
# The homomorphism threshold is positive for every non-bipartite graph

For a finite graph `H` with chromatic number at least `3` the homomorphism threshold `δ_hom(H)` is
positive (`theorem_one`). This answers Problem 8.1 of Gishboliner, Huang and Liu. If `H` has odd
girth `g` and `ℓ ≥ 3` is odd, then `δ_hom({C₃, C₅, …, C_ℓ}; {H})` is positive if and only if
`ℓ ≤ g + 2` (`theorem_two`). The dense graphs behind the first statement can be taken with
VC-dimension at most `4` (`theorem_three`).

The proof uses a template (`lemma_four`): a graph `T` with the odd girth of `H` all of whose
homomorphic images contain `H`. It is turned into dense graphs in `proposition_five` and
`exists_sparse`. The constructions differ from those of the written proof in three places. The
template is a window graph and not a sparse random hypergraph, shift graphs take the place of
Kneser graphs, and a point-line incidence graph takes the place of a sparse random graph.
The theorem of Gishboliner, Hurley and Wigderson that the written proof cites for `ℓ ≥ g + 4` is
proved here as well (`exists_target`).
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

variable {W : Type} {H : SimpleGraph W}

/-! ## The thresholds as infima -/

/-- If `H` has an edge, every `α > 1` belongs to the set that defines the threshold. -/
theorem famHomSet_nonempty {𝓕₁ 𝓕₂ : Family} (h : ∀ K ∈ 𝓕₂, Nonempty K.1) :
    (famHomSet 𝓕₁ 𝓕₂).Nonempty := by
  refine ⟨2, by norm_num, Empty, inferInstance, ⊥, ?_, ?_⟩
  · rintro K hK ⟨f⟩
    exact (f (h K hK).some).elim
  · intro V _ G _ _ hd
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨⟨hV.elim, fun {v} => hV.elim v⟩⟩
    · have h1 : (G.minDegree : ℝ) < Fintype.card V := by
        exact_mod_cast (G.minDegree_le_degree hV.some).trans_lt (G.degree_lt_card_verts _)
      have h2 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
      linarith

/-- A lower bound for the threshold from graphs without bounded images. -/
theorem le_famHomThreshold {𝓕₁ 𝓕₂ : Family} (h : ∀ K ∈ 𝓕₂, Nonempty K.1) {γ : ℝ}
    (hγ : ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      FreeOf 𝓕₁ G ∧ γ * Fintype.card V ≤ G.minDegree ∧ ∀ (X : Type) [Fintype X]
        (F : SimpleGraph X), Fintype.card X ≤ M → FreeOf 𝓕₂ F → IsEmpty (G →g F)) :
    γ ≤ famHomThreshold 𝓕₁ 𝓕₂ := by
  refine le_csInf (famHomSet_nonempty h) ?_
  rintro α ⟨-, X, _, F, hF, hα⟩
  by_contra hlt
  obtain ⟨V, _, G, _, h1, h2, h3⟩ := hγ (Fintype.card X)
  have h4 : α * Fintype.card V ≤ G.minDegree :=
    (mul_le_mul_of_nonneg_right (not_le.1 hlt).le (Nat.cast_nonneg _)).trans h2
  obtain ⟨f⟩ := hα V G h1 h4
  exact (h3 X F le_rfl hF).false f

theorem single_nonempty {g : ℕ} (hH : IsOddGirth H g) : ∀ K ∈ single H, Nonempty K.1 := by
  rintro _ rfl
  exact ⟨hH.1.2.choose⟩

/-! ## Theorem 2 -/

/-- The lower bound of Theorem 2: for some `n ≥ 1`, the order of a template, the threshold is at
least `1 / (12 n)` for all `ℓ ≤ g + 2`. -/
theorem lower_bound [Finite W] {g : ℕ} (hH : IsOddGirth H g) :
    ∃ n : ℕ, 0 < n ∧ ∀ ℓ ≤ g + 2, 1 / (12 * n : ℝ) ≤ famHomThreshold (oddCycles ℓ) (single H) := by
  classical
  obtain ⟨V, _, T, hT, hTH⟩ := lemma_four hH
  have : Nonempty V := ⟨hT.1.2.choose⟩
  refine ⟨Fintype.card V, Fintype.card_pos, fun ℓ hℓ => ?_⟩
  refine le_famHomThreshold (single_nonempty hH) fun M => ?_
  obtain ⟨U, _, -, G, h1, h2, h3⟩ := proposition_five hT M
  refine ⟨U, inferInstance, G, inferInstance, ?_, h2, fun X _ F hX hF => ⟨fun φ => ?_⟩⟩
  · rw [freeOf_oddCycles, noOdd_iff_cycle]
    intro a w hc hw
    have := h1 a w hc hw
    omega
  · exact freeOf_single.1 hF (hTH X F (h3 X F hX ⟨φ⟩))

/-- The upper bound of Theorem 2: the threshold is `0` for `ℓ ≥ g + 4`. -/
theorem threshold_eq_zero {g ℓ : ℕ} (hH : IsOddGirth H g) (hℓ : g + 4 ≤ ℓ) :
    famHomThreshold (oddCycles ℓ) (single H) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (Real.sInf_nonneg fun α hα => hα.1)
  rw [zero_add]
  refine csInf_le ⟨0, fun α hα => hα.1⟩ ⟨hε.le, ?_⟩
  obtain ⟨X, _, F, h1, h2⟩ := exists_target hH.odd hε
  exact ⟨X, inferInstance, F, freeOf_single.2 (free_of_noOdd hH h1), fun V _ G _ hG hd =>
    h2 V G ((freeOf_oddCycles.1 hG).mono hℓ) hd⟩

/-- **Theorem 2.** Let `H` be a finite graph of odd girth `g` and let `ℓ` be odd. Then
`δ_hom(𝒞_ℓ; {H}) > 0` if and only if `ℓ ≤ g + 2`. -/
theorem theorem_two [Finite W] {g ℓ : ℕ} (hH : IsOddGirth H g) (hℓ : Odd ℓ) :
    0 < famHomThreshold (oddCycles ℓ) (single H) ↔ ℓ ≤ g + 2 := by
  constructor
  · intro h
    by_contra hlt
    refine h.ne' (threshold_eq_zero hH ?_)
    have := hH.odd
    grind
  · intro h
    obtain ⟨n, hn, h1⟩ := lower_bound hH
    exact lt_of_lt_of_le (by positivity) (h1 ℓ h)

/-! ## Theorem 3 -/

/-- A graph with chromatic number at least `3` is not bipartite. -/
theorem not_colorable_two (h : 3 ≤ H.chromaticNumber) : ¬ H.Colorable 2 := fun hc => by
  have h1 := h.trans hc.chromaticNumber_le
  exact absurd h1 (by decide)

open Classical in
/-- **Theorem 3.** For every finite non-bipartite graph `H` there is `γ > 0` such that for every
`M` there is an `H`-free graph `G` of VC-dimension at most `4` and minimum degree at least `γ |G|`
that has no homomorphism to an `H`-free graph on at most `M` vertices. -/
theorem theorem_three [Finite W] (hH : ¬ H.Colorable 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), H.Free G ∧
      graphVCDim G ≤ 4 ∧ γ * Fintype.card V ≤ G.minDegree ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), Fintype.card X ≤ M → H.Free F →
        IsEmpty (G →g F) := by
  obtain ⟨g, hg⟩ := exists_isOddGirth hH
  obtain ⟨V, _, T, hT, hTH⟩ := lemma_four hg
  have : Nonempty V := ⟨hT.1.2.choose⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨1 / (2 * Fintype.card V), by positivity, fun M => ?_⟩
  obtain ⟨U, _, -, G, h1, h2, h3, h4⟩ := exists_sparse hT M
  exact ⟨U, inferInstance, G, free_of_noOdd hg h1, h2, h3, fun X _ F hX hF =>
    ⟨fun φ => hF (hTH X F (h4 X F hX ⟨φ⟩))⟩⟩

/-- The VC-bounded homomorphism threshold of every finite non-bipartite graph is positive. -/
theorem vcHomThreshold_pos [Finite W] (hH : ¬ H.Colorable 2) : 0 < vcHomThreshold H := by
  classical
  obtain ⟨γ, hγ, h⟩ := theorem_three hH
  refine hγ.trans_le (le_csInf ?_ ?_)
  · obtain ⟨g, hg⟩ := exists_isOddGirth hH
    obtain ⟨α, hα⟩ := famHomSet_nonempty (𝓕₁ := single H) (single_nonempty hg)
    simp only [famHomSet, freeOf_single] at hα
    exact ⟨α, GemHomThreshold.homSet_subset_vcHomSet H hα⟩
  · rintro α ⟨-, hα⟩
    by_contra hlt
    obtain ⟨X, _, F, hF, hα⟩ := hα 4
    obtain ⟨V, _, G, h1, h2, h3, h4⟩ := h (Fintype.card X)
    obtain ⟨f⟩ := hα V G h1 h2
      ((mul_le_mul_of_nonneg_right (not_le.1 hlt).le (Nat.cast_nonneg _)).trans h3)
    exact (h4 X F le_rfl hF).false f

/-! ## Families and Theorem 1 -/

/-- The statement for families: if `𝓕` is a nonempty family of finite non-bipartite graphs whose
odd girths are at most `b`, then `δ_hom(𝓕; 𝓕)` is positive. -/
theorem family_pos {𝓕 : Family} (h𝓕 : ∀ K ∈ 𝓕, Finite K.1 ∧ ¬ K.2.Colorable 2)
    (hne : 𝓕.Nonempty) {b : ℕ} (hb : ∀ K ∈ 𝓕, ∀ g, IsOddGirth K.2 g → g ≤ b) :
    0 < famHomThreshold 𝓕 𝓕 := by
  classical
  -- a member of maximum odd girth
  obtain ⟨g, ⟨K, hK, hg⟩, hmax⟩ : ∃ g, (∃ K ∈ 𝓕, IsOddGirth K.2 g) ∧
      ∀ K ∈ 𝓕, ∀ g', IsOddGirth K.2 g' → g' ≤ g := by
    obtain ⟨K₀, hK₀⟩ := hne
    obtain ⟨g₀, hg₀⟩ := exists_isOddGirth (h𝓕 K₀ hK₀).2
    let P : ℕ → Prop := fun g => ∃ K ∈ 𝓕, IsOddGirth K.2 g
    have h1 : P (Nat.findGreatest P b) :=
      Nat.findGreatest_spec (hb K₀ hK₀ g₀ hg₀) ⟨K₀, hK₀, hg₀⟩
    exact ⟨_, h1, fun K hK g' hg' => Nat.le_findGreatest (hb K hK g' hg') ⟨K, hK, hg'⟩⟩
  have := (h𝓕 K hK).1
  obtain ⟨V, _, T, hT, hTH⟩ := lemma_four hg
  have : Nonempty V := ⟨hT.1.2.choose⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos
  refine lt_of_lt_of_le (show (0 : ℝ) < 1 / (12 * Fintype.card V) by positivity)
    (le_famHomThreshold (fun K hK => ?_) fun M => ?_)
  · obtain ⟨g', hg'⟩ := exists_isOddGirth (h𝓕 K hK).2
    exact ⟨hg'.1.2.choose⟩
  · obtain ⟨U, _, -, G, h1, h2, h3⟩ := proposition_five hT M
    refine ⟨U, inferInstance, G, inferInstance, fun K' hK' => ?_, h2, fun X _ F hX hF =>
      ⟨fun φ => hF K hK (hTH X F (h3 X F hX ⟨φ⟩))⟩⟩
    obtain ⟨g', hg'⟩ := exists_isOddGirth (h𝓕 K' hK').2
    refine free_of_noOdd hg' (noOdd_iff_cycle.2 fun a w hc hw => ?_)
    have := h1 a w hc hw
    have := hmax K' hK' g' hg'
    omega

/-- The bound on the odd girths cannot be dropped: for the family of all odd cycles the threshold
is `0`. -/
theorem all_odd_cycles_eq_zero :
    famHomThreshold (⋃ ℓ, oddCycles ℓ) (⋃ ℓ, oddCycles ℓ) = 0 := by
  have hfree : ∀ {V : Type} {G : SimpleGraph V}, FreeOf (⋃ ℓ, oddCycles ℓ) G ↔ G.Colorable 2 := by
    intro V G
    have h1 : FreeOf (⋃ ℓ, oddCycles ℓ) G ↔ ∀ ℓ, FreeOf (oddCycles ℓ) G := by
      simp only [FreeOf, Set.mem_iUnion]
      exact ⟨fun h ℓ K hK => h K ⟨ℓ, hK⟩, fun h K ⟨ℓ, hK⟩ => h ℓ K hK⟩
    simp only [h1, freeOf_oddCycles, two_colorable_iff_forall_loop_even]
    constructor
    · intro h a w
      by_contra hw
      exact lt_irrefl _ (h w.length a w (Nat.not_even_iff_odd.1 hw))
    · intro h ℓ a w hw
      exact absurd (h a w) (Nat.not_even_iff_odd.2 hw)
  refine le_antisymm (csInf_le ⟨0, fun α hα => hα.1⟩ ⟨le_rfl, ?_⟩)
    (Real.sInf_nonneg fun α hα => hα.1)
  exact ⟨Fin 2, inferInstance, ⊤, hfree.2 ⟨Hom.id⟩, fun V _ G _ hG _ => hfree.1 hG⟩

/-- **Theorem 1.** The homomorphism threshold of every finite graph with chromatic number at least
`3` is positive. -/
theorem theorem_one [Finite W] (hH : 3 ≤ H.chromaticNumber) : 0 < homThreshold H := by
  obtain ⟨g, hg⟩ := exists_isOddGirth (not_colorable_two hH)
  rw [← famHomThreshold_single]
  refine family_pos (b := g) ?_ ⟨_, rfl⟩ ?_
  · rintro _ rfl
    exact ⟨inferInstance, not_colorable_two hH⟩
  · rintro _ rfl g' hg'
    exact hg'.2 hg.1

/-- Forbidding more graphs in `G` does not increase the threshold. -/
theorem famHomThreshold_anti_left {𝓕₁ 𝓕₁' 𝓕₂ : Family} (hne : ∀ K ∈ 𝓕₂, Nonempty K.1)
    (h : ∀ {V : Type} {G : SimpleGraph V}, FreeOf 𝓕₁' G → FreeOf 𝓕₁ G) :
    famHomThreshold 𝓕₁' 𝓕₂ ≤ famHomThreshold 𝓕₁ 𝓕₂ := by
  refine csInf_le_csInf ⟨0, fun α hα => hα.1⟩ (famHomSet_nonempty hne) ?_
  rintro α ⟨h0, X, iX, F, hF, hα⟩
  exact ⟨h0, X, iX, F, hF, fun V _ G _ hG hd => hα V G (h hG) hd⟩

/-- The step from Theorem 2 to Theorem 1 in the written proof:
`δ_hom(𝒞_g; {H}) ≤ δ_hom(H)` if `H` has odd girth `g`. -/
theorem oddCycles_le_homThreshold {g : ℕ} (hH : IsOddGirth H g) :
    famHomThreshold (oddCycles g) (single H) ≤ homThreshold H := by
  rw [← famHomThreshold_single]
  exact famHomThreshold_anti_left (single_nonempty hH) fun hG =>
    freeOf_single.2 (free_of_noOdd hH (freeOf_oddCycles.1 hG))

/-- The VC-bounded threshold is at most the threshold, so Theorem 3 also implies Theorem 1. -/
theorem vcHomThreshold_le [Finite W] (hH : ¬ H.Colorable 2) :
    vcHomThreshold H ≤ homThreshold H := by
  obtain ⟨g, hg⟩ := exists_isOddGirth hH
  refine csInf_le_csInf ⟨0, fun α hα => hα.1⟩ ?_ (GemHomThreshold.homSet_subset_vcHomSet H)
  obtain ⟨α, hα⟩ := famHomSet_nonempty (𝓕₁ := single H) (single_nonempty hg)
  simp only [famHomSet, freeOf_single] at hα
  exact ⟨α, hα⟩

/-- A small case: the triangle has odd girth `3`. -/
theorem isOddGirth_triangle : IsOddGirth (⊤ : SimpleGraph (Fin 3)) 3 := by
  obtain ⟨a, w, hw, hl⟩ : ∃ (a : Fin 3) (w : (⊤ : SimpleGraph (Fin 3)).Walk a a),
      w.IsCycle ∧ w.length = 3 :=
    ⟨0, .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil)),
      by rw [Walk.isCycle_def]; simp [Walk.isTrail_def], rfl⟩
  exact ⟨⟨by decide, a, w, hw, hl⟩, by
    rintro n ⟨-, b, c, hc, rfl⟩
    exact hc.three_le_length⟩

/-- Theorem 1 for odd cycles (first proved by Sankar). -/
theorem homThreshold_oddCycle_pos {k : ℕ} (hk : Odd k) (h3 : 3 ≤ k) :
    0 < homThreshold (cycleGraph k) :=
  theorem_one (by rw [chromaticNumber_cycleGraph_of_odd k (by omega) hk])

end HomomorphismThresholdPositivity
