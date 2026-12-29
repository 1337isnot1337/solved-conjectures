import Conjectures.FoxWigdersonRemovalThresholds.PropEight
import Conjectures.FoxWigdersonRemovalThresholds.PropSix
import Mathlib.Topology.DiscreteSubset

/-!
# The linear removal threshold for chromatic number at least four

Theorems 1 and 9 of the second text.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph Filter Topology

/-- Proposition 8 in terms of `r = m + 4`. -/
theorem prop_8' (m : ℕ) {α : ℝ} (hα : 0 < α) : ∃ M : ℕ, ∀ (W : Type) [Fintype W]
    (H : SimpleGraph W), H.chromaticNumber = (m + 4 : ℕ) → (∀ u, ∃ v, H.Adj u v) →
      (∃ x y, IsCriticalEdge H x y) →
      (∀ (T : Type) [Fintype T] (Q : SimpleGraph T), Fintype.card T ≤ M → Q.CliqueFree 3 →
        IsEmpty (H →g joinClique (m + 1) Q)) →
      linRemovalThreshold H ≤ (2 * (m + 4 : ℕ) - 5) / (2 * (m + 4 : ℕ) - 3) + α := by
  obtain ⟨M, hM⟩ := prop_8 (m + 1) hα
  refine ⟨M, fun W _ H h1 h2 h3 h4 => (hM W H h1 h2 h3 h4).trans (le_of_eq ?_)⟩
  push_cast
  congr 2 <;> ring

/-- The graphs `H_i` have no isolated vertices. -/
theorem specGraph_exists_adj (m i : ℕ) (u : SpecVertex m i) : ∃ v, (specGraph m i).Adj u v := by
  have h3 : ∀ a : Fin 3, ∃ k, a ≠ k := by decide
  rcases u with j | w | _ | k
  · exact ⟨.inr (.inr none), trivial⟩
  · obtain ⟨k, hk⟩ := h3 w.1.2
    exact ⟨.inr (.inr (some k)), hk⟩
  · exact ⟨.inr (.inl ((.inr (.inr true), 0), 0)), .inl rfl⟩
  · obtain ⟨l, hl⟩ := h3 k
    exact ⟨.inr (.inl ((.inr (.inr true), l), 0)), hl.symm⟩

/-- **Theorem 1** of the second text. For `r ≥ 4` the graphs `H_i` with `i ≥ 2` have chromatic number
`r`, a critical edge and a linear removal threshold greater than `(2 r - 5)/(2 r - 3)`, and these
thresholds tend to `(2 r - 5)/(2 r - 3)`. -/
theorem spectrum_theorem_1 {r : ℕ} (hr : 4 ≤ r) :
    (∀ i, 2 ≤ i → (specGraph (r - 4) i).chromaticNumber = r ∧
      (∃ x y, IsCriticalEdge (specGraph (r - 4) i) x y) ∧
        ((2 * r - 5) / (2 * r - 3) : ℝ) < linRemovalThreshold (specGraph (r - 4) i)) ∧
    Tendsto (fun i => linRemovalThreshold (specGraph (r - 4) i)) atTop
      (𝓝 ((2 * r - 5) / (2 * r - 3))) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : ∀ i, 2 ≤ i → ((2 * (m + 4 : ℕ) - 5) / (2 * (m + 4 : ℕ) - 3) : ℝ) <
      linRemovalThreshold (specGraph m i) := fun i hi =>
    (lt_specRatio (by omega) hi).trans_le (prop_6 m hi)
  refine ⟨fun i hi => ⟨chromaticNumber_specGraph m hi, specGraph_critical m hi, h1 i hi⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := prop_8' m (half_pos hε)
  refine ⟨M + 2, fun i hi => ?_⟩
  have hi2 : 2 ≤ i := by omega
  have h2 := hM _ (specGraph m i) (chromaticNumber_specGraph m hi2) (specGraph_exists_adj m i)
    (specGraph_critical m hi2) fun T _ Q hT hQ => ⟨fun f => by
      obtain ⟨φ, -⟩ := exists_restrict hi2 hQ f
      have := card_of_vega_hom hi2 hQ (restrictCopy 0 φ)
      omega⟩
  have h3 := h1 i hi2
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

/-- The values of the linear removal threshold on graphs with chromatic number `r`. -/
def linSpectrum (r : ℕ) : Set ℝ :=
  {x | ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    H.chromaticNumber = r ∧ linRemovalThreshold H = x}

/-- For `r ≥ 4` the number `(2 r - 5)/(2 r - 3)` is an accumulation point of the values of the linear
removal threshold on graphs with chromatic number `r`. -/
theorem accPt_linSpectrum {r : ℕ} (hr : 4 ≤ r) :
    AccPt ((2 * r - 5) / (2 * r - 3) : ℝ) (𝓟 (linSpectrum r)) := by
  obtain ⟨h1, h2⟩ := spectrum_theorem_1 hr
  rw [accPt_iff_frequently]
  exact h2.frequently (Eventually.frequently (eventually_atTop.2 ⟨2, fun i hi =>
    ⟨(h1 i hi).2.2.ne', _, _, _, (h1 i hi).1, rfl⟩⟩))

/-- **Theorem 1** of the second text, last claim: for `r ≥ 4` the linear removal threshold takes
infinitely many values on graphs with chromatic number `r`. -/
theorem infinite_linSpectrum {r : ℕ} (hr : 4 ≤ r) : (linSpectrum r).Infinite :=
  .of_accPt (accPt_linSpectrum hr)

/-! ### Theorem 9 -/

/-- The graph `A` with `k` new vertices that are adjacent to each other, to `x` and to `y`. -/
def addClique {U : Type*} (A : SimpleGraph U) (x y : U) (k : ℕ) : SimpleGraph (U ⊕ Fin k) where
  Adj
    | .inl u, .inl v => A.Adj u v
    | .inl u, .inr _ => u = x ∨ u = y
    | .inr _, .inl u => u = x ∨ u = y
    | .inr i, .inr j => i ≠ j
  symm := ⟨by
    rintro (i | s) (j | t) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (i | s) h
    exacts [h.ne rfl, h rfl]⟩

/-- `A` is a subgraph of `addClique A x y k`, on the old vertices. -/
def addCliqueEmbedding {U : Type*} (A : SimpleGraph U) (x y : U) (k : ℕ) :
    A ↪g addClique A x y k := ⟨Function.Embedding.inl, Iff.rfl⟩

section

variable {U : Type*} {A : SimpleGraph U} {x y : U} {p : ℕ}

theorem addClique_delete_colorable (hχ : A.chromaticNumber = (p + 3 : ℕ))
    (hxy : IsCriticalEdge A x y) :
    ((addClique A x y (p + 1)).deleteEdges {s(.inl x, .inl y)}).Colorable (p + 2) := by
  obtain ⟨C, hx, hy, hC⟩ := exists_critical_coloring hχ hxy
  refine ⟨Coloring.mk (Sum.elim C Fin.succ) ?_⟩
  rintro (u | i) (v | j) huv <;> rw [deleteEdges_adj] at huv <;> obtain ⟨h1, h2⟩ := huv
  · refine hC u v h1 fun h3 => h2 ?_
    simpa using congrArg (Sym2.map (Sum.inl : _ → U ⊕ Fin (p + 1))) h3
  · have h3 : C u = 0 := by
      rcases h1 with rfl | rfl
      exacts [hx, hy]
    exact fun h4 => Fin.succ_ne_zero j (h4.symm.trans h3)
  · have h3 : C v = 0 := by
      rcases h1 with rfl | rfl
      exacts [hx, hy]
    exact fun h4 => Fin.succ_ne_zero i (h4.trans h3)
  · exact fun h4 => h1 (Fin.succ_injective _ h4)

theorem chromaticNumber_addClique (hχ : A.chromaticNumber = (p + 3 : ℕ))
    (hxy : IsCriticalEdge A x y) : (addClique A x y (p + 1)).chromaticNumber = (p + 3 : ℕ) := by
  refine le_antisymm
    (colorable_succ_of_delete (addClique_delete_colorable hχ hxy)).chromaticNumber_le ?_
  rw [← hχ]
  exact chromaticNumber_mono_of_hom (addCliqueEmbedding A x y (p + 1)).toHom

theorem addClique_critical (hχ : A.chromaticNumber = (p + 3 : ℕ)) (hxy : IsCriticalEdge A x y) :
    IsCriticalEdge (addClique A x y (p + 1)) (.inl x) (.inl y) := by
  refine ⟨hxy.1, ?_⟩
  rw [chromaticNumber_addClique hχ hxy]
  refine (addClique_delete_colorable hχ hxy).chromaticNumber_le.trans_lt ?_
  rw [Nat.cast_lt]
  omega

/-- The join of `K_p` and a triangle-free graph contains no `K_{p+3}`. -/
theorem joinClique_cliqueFree {T : Type*} {Q : SimpleGraph T} (hQ : Q.CliqueFree 3) :
    (joinClique p Q).CliqueFree (p + 3) := by
  intro s hs
  have h1 := card_toLeft_add_card_toRight (u := s)
  have h2 : s.toLeft.card ≤ p := by simpa using card_le_univ s.toLeft
  rw [hs.card_eq] at h1
  refine hQ.mono (show 3 ≤ s.toRight.card by omega) s.toRight ⟨fun a ha b hb hab => ?_, rfl⟩
  exact hs.isClique (mem_toRight.1 ha) (mem_toRight.1 hb) fun h => hab (Sum.inr_injective h)

theorem addClique_no_hom (hxy : A.Adj x y) {T : Type*} {Q : SimpleGraph T} (hQ : Q.CliqueFree 3) :
    IsEmpty (addClique A x y (p + 1) →g joinClique p Q) := by
  refine ⟨fun f => ?_⟩
  let g : Fin 2 ⊕ Fin (p + 1) → U ⊕ Fin (p + 1) := Sum.map ![x, y] id
  have hg : ∀ a b, a ≠ b → (addClique A x y (p + 1)).Adj (g a) (g b) := by
    rintro (a | i) (b | j) hab
    · fin_cases a <;> fin_cases b
      exacts [absurd rfl hab, hxy, hxy.symm, absurd rfl hab]
    · fin_cases a
      exacts [.inl rfl, .inr rfl]
    · fin_cases b
      exacts [.inl rfl, .inr rfl]
    · exact fun h => hab (congrArg Sum.inr h)
  have hinj : Function.Injective fun a => f (g a) := fun a b h => by
    by_contra hab
    exact (f.map_adj (hg a b hab)).ne h
  refine joinClique_cliqueFree hQ (univ.map ⟨_, hinj⟩) ⟨?_, by simp; omega⟩
  intro a ha b hb hab
  obtain ⟨a, -, rfl⟩ := mem_map.1 (mem_coe.1 ha)
  obtain ⟨b, -, rfl⟩ := mem_map.1 (mem_coe.1 hb)
  exact f.map_adj (hg a b fun h => hab (by rw [h]))

end

/-- **Theorem 9.** The linear removal threshold can increase when passing to a subgraph: for `r ≥ 4`
there are graphs `H'` and `H` with chromatic number `r` such that `H'` is an induced subgraph of `H`
and `δ_lin(H) ≤ (2 r - 5)/(2 r - 3) < δ_lin(H')`. -/
theorem spectrum_theorem_9 {r : ℕ} (hr : 4 ≤ r) :
    ∃ (W' W : Type) (_ : Fintype W') (_ : Fintype W) (H' : SimpleGraph W') (H : SimpleGraph W),
      Nonempty (H' ↪g H) ∧ H'.chromaticNumber = r ∧ H.chromaticNumber = r ∧
        linRemovalThreshold H ≤ (2 * r - 5) / (2 * r - 3) ∧
          (2 * r - 5) / (2 * r - 3) < linRemovalThreshold H' := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  have hχ : (specGraph m 2).chromaticNumber = (m + 1 + 3 : ℕ) := chromaticNumber_specGraph m le_rfl
  obtain ⟨x, y, hxy⟩ := specGraph_critical m le_rfl
  refine ⟨_, _, inferInstance, inferInstance, specGraph m 2,
    addClique (specGraph m 2) x y (m + 1 + 1), ⟨addCliqueEmbedding _ _ _ _⟩, hχ,
      chromaticNumber_addClique hχ hxy, le_of_forall_pos_le_add fun α hα => ?_,
        (lt_specRatio (by omega) le_rfl).trans_le (prop_6 m le_rfl)⟩
  obtain ⟨M, hM⟩ := prop_8' m hα
  refine hM _ _ (chromaticNumber_addClique hχ hxy) ?_ ⟨_, _, addClique_critical hχ hxy⟩
    fun T _ Q _ hQ => addClique_no_hom hxy.1 hQ
  rintro (u | i)
  · obtain ⟨v, hv⟩ := specGraph_exists_adj m 2 u
    exact ⟨.inl v, hv⟩
  · exact ⟨.inl x, .inl rfl⟩

/-- For `r = 4` the lower bound for `H_2` is `38/63`. -/
theorem specRatio_four_two : specRatio 4 2 = 38 / 63 := by
  norm_num [specRatio, vegaRatio]

end FoxWigdersonRemovalThresholds
