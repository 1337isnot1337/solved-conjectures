import Conjectures.ErdosNesetrilStrongEdge.Component

/-!
# The three applications of the component theorem

`PROOF.md`, "The resulting bounds", the three bullet points, and the corresponding `README.md`
section "A bound for components of limited size". All of them assume `PengWuTheorem4`.

* Even `Δ`, `D = 2Δ`: the target `B(Δ)` through `5Δ²/2 + 2` edges per component
  (`even_componentTheorem`), in particular for components on at most `5Δ` vertices
  (`even_componentTheorem_vertices`); and without a size bound if deleting one induced matching
  per component leaves no induced matching of size three among the remaining edges of the
  component (`even_inducedMatching`, `even_inducedMatching_components`).
* Odd `Δ` with no two adjacent vertices of degree `Δ`, `D = 2Δ - 1`: `R = ⌊3Δ/2 + 15/8⌋`
  (`odd_componentTheorem_noAdjacentMax`).
* Unrestricted odd `Δ`, `D = 2Δ`, palette `k = ⌊5Δ²/4⌋`: `k` colours through `2k + 1` edges per
  component (`odd_componentTheorem_unrestricted`); `k - B(Δ) = (Δ - 1)/2`
  (`odd_palette_loss`).
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

lemma B_even (t : ℕ) : B (2 * t) = 5 * t ^ 2 := by
  unfold B
  rw [show 2 * t / 2 = t by omega]; ring

lemma B_odd (t : ℕ) : B (2 * t + 1) = 5 * t ^ 2 + 4 * t + 1 := by
  unfold B
  rw [show (2 * t + 1) / 2 = t by omega]; ring

lemma floor_eq_of_eq {x : ℝ} {n : ℤ} (h : x = n) : ⌊x⌋ = n := by
  rw [h, Int.floor_intCast]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A set of edges is an induced matching iff it is independent in the conflict graph. -/
lemma isInducedMatching_iff_indep {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsInducedMatching G (M : Set (Sym2 V)) ↔ Indep (conflictGraph G) M := by
  constructor
  · rintro ⟨_, h⟩ x hx y hy hxy
    exact h x hx y hy hxy.1 hxy.2.2.2
  · intro h
    refine ⟨fun e he => mem_edgeFinset.mp (hM he), fun e he f hf hef hc => ?_⟩
    exact h e he f hf ⟨hef, mem_edgeFinset.mp (hM he), mem_edgeFinset.mp (hM hf), hc⟩

lemma exists_edge_pos_degree {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) {S : Finset V} (h : (edgesIn G S).Nonempty) : 1 ≤ Δ := by
  obtain ⟨e, he⟩ := h
  have he' := mem_edgeFinset.mp (mem_filter.mp he).1
  have : 0 < G.degree (Quot.out e).1 := by
    rw [← card_star]
    exact card_pos.mpr ⟨e, mem_star.mpr ⟨he', Sym2.out_fst_mem e⟩⟩
  have := hdeg (Quot.out e).1
  omega

/-- **Even maximum degree, size form.** Assume `PengWuTheorem4`. If `Δ` is even, every vertex
has degree at most `Δ` and every component has at most `5Δ²/2 + 2` edges, then `G` has a
strong edge colouring with `B(Δ) = 5Δ²/4` colours. -/
theorem even_componentTheorem (hPW : PengWuTheorem4) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : Even Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent, (edgesIn G (compSet G c)).card ≤ 5 * Δ ^ 2 / 2 + 2) :
    HasStrongEdgeColoring G (B Δ) := by
  obtain ⟨t, rfl⟩ := hΔ
  rw [← two_mul] at hdeg hcomp ⊢
  apply componentTheorem hPW G (2 * t) hdeg
  intro c hc
  have h1 := exists_edge_pos_degree hdeg hc
  have hfl : ⌊(2 * (B (2 * t)) + 2 : ℝ) - 5 * ((2 * (2 * t) : ℕ) : ℝ) ^ 2 / 8⌋ = 2 := by
    apply floor_eq_of_eq
    rw [B_even]; push_cast; ring
  refine ⟨2 * (2 * t), by omega, fun u v h _ => ?_, by rw [hfl]; omega, ?_⟩
  · have := hdeg u; have := hdeg v; omega
  · rw [hfl, B_even]
    have := hcomp c
    have e : 5 * (2 * t) ^ 2 / 2 = 10 * t ^ 2 := by
      rw [show 5 * (2 * t) ^ 2 = 2 * (10 * t ^ 2) by ring]; omega
    rw [e] at this
    push_cast
    zify at this
    linarith

/-- **Even maximum degree, vertex form.** Components on at most `5Δ` vertices have at most
`5Δ²/2` edges, so the even-degree size form applies. -/
theorem even_componentTheorem_vertices (hPW : PengWuTheorem4) (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : Even Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent, (compSet G c).card ≤ 5 * Δ) :
    HasStrongEdgeColoring G (B Δ) := by
  apply even_componentTheorem hPW G Δ hΔ hdeg
  intro c
  have h2 := two_mul_card_edgesIn (compSet_closed (G := G) c)
  have h3 : ∑ x ∈ compSet G c, G.degree x ≤ (compSet G c).card * Δ := by
    calc ∑ x ∈ compSet G c, G.degree x ≤ ∑ _x ∈ compSet G c, Δ := sum_le_sum fun x _ => hdeg x
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h4 : (compSet G c).card * Δ ≤ 5 * Δ * Δ := Nat.mul_le_mul_right _ (hcomp c)
  have h5 : 5 * Δ * Δ = 5 * Δ ^ 2 := by ring
  omega

/-- **Even maximum degree, induced-matching form** for a single graph. Assume
`PengWuTheorem4`. If `Δ ≥ 1` is even, all degrees are at most `Δ`, and some induced matching `M`
leaves no induced matching of size three among the other edges, then `G` has a strong edge
colouring with `B(Δ)` colours, whatever its number of edges. -/
theorem even_inducedMatching (hPW : PengWuTheorem4) (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : Even Δ) (hΔ1 : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (M : Finset (Sym2 V)) (hME : M ⊆ G.edgeFinset) (hM : IsInducedMatching G (M : Set (Sym2 V)))
    (htri : ∀ T ⊆ G.edgeFinset \ M, T.card = 3 → ¬ IsInducedMatching G (T : Set (Sym2 V))) :
    HasStrongEdgeColoring G (B Δ) := by
  obtain ⟨t, rfl⟩ := hΔ
  rw [← two_mul] at hdeg hΔ1 ⊢
  have hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 2 * (2 * t) := by
    intro u v _; have := hdeg u; have := hdeg v; omega
  have hc : (5 * ((2 * (2 * t) : ℕ) : ℝ) ^ 2 / 8) = 2 * (B (2 * t) : ℝ) := by
    rw [B_even]; push_cast; ring
  have hfit : ∀ Q ⊆ G.edgeFinset, Q.Nonempty → (conflictGraph G).IsClique (Q : Set (Sym2 V)) →
      cliqueSum G (5 * ((2 * (2 * t) : ℕ) : ℝ) ^ 2 / 8) Q = 1 → Q.card ≤ B (2 * t) := by
    intro Q hQE hQ hQcl hQeq
    have := two_mul_card_le_of_eq hQE hQ hQcl (hPW V G _ (by omega) hsum).1 hQeq
    rw [hc] at this
    have : (Q.card : ℝ) ≤ B (2 * t) := by linarith
    exact_mod_cast this
  obtain ⟨E1, E2, hU, h1, h2, hno⟩ := pengWu_split hPW G _ _ (by omega) hsum hfit
  rw [hasStrongEdgeColoring_iff, ← hU]
  refine chiOn_union_le_of_noAdj h1 ?_ hno
  have hE2 : E2 ⊆ G.edgeFinset := hU ▸ subset_union_right
  have hMi : Indep (conflictGraph G) M := (isInducedMatching_iff_indep hME).mp hM
  obtain ⟨T, hST, hTC, hTi, hTmax⟩ := exists_maximal_indep (J := conflictGraph G)
    (inter_subset_right : M ∩ E2 ⊆ E2) (fun x hx y hy => hMi x (mem_inter.mp hx).1 y
      (mem_inter.mp hy).1)
  have ht1 : 1 ≤ t := by omega
  have hK : 1 ≤ B (2 * t) := by rw [B_even]; nlinarith
  have hrest := chiOn_le_of_strict_of_noIndepTriple (h2.sdiff hTC 1 hTmax) (p := B (2 * t) - 1)
    (by
      intro S hS hS3 hSi
      have hSsub : S ⊆ G.edgeFinset \ M := by
        intro x hx
        obtain ⟨hx2, hxT⟩ := mem_sdiff.mp (hS hx)
        exact mem_sdiff.mpr ⟨hE2 hx2, fun hxM => hxT (hST (mem_inter.mpr ⟨hxM, hx2⟩))⟩
      exact htri S hSsub hS3 ((isInducedMatching_iff_indep (hSsub.trans sdiff_subset)).mpr hSi))
    (by rw [hc, Nat.cast_sub hK]; push_cast; linarith)
  have := chiOn_union_le (J := conflictGraph G) (E2 \ T) T
  rw [sdiff_union_of_subset hTC] at this
  have := chiOn_le_one_of_indep hTi
  omega

/-- **Even maximum degree, induced-matching form, componentwise** (`README.md`): if in every
component one induced matching can be removed so that no three of the remaining edges of that
component form an induced matching of `G`, then `B(Δ)` colours suffice. -/
theorem even_inducedMatching_components (hPW : PengWuTheorem4) (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : Even Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent, ∃ M ⊆ edgesIn G (compSet G c),
      IsInducedMatching G (M : Set (Sym2 V)) ∧
      ∀ T ⊆ edgesIn G (compSet G c) \ M, T.card = 3 → ¬ IsInducedMatching G (T : Set (Sym2 V))) :
    HasStrongEdgeColoring G (B Δ) := by
  apply hasStrongEdgeColoring_of_components
  intro c
  rcases (edgesIn G (compSet G c)).eq_empty_or_nonempty with h | h
  · exact hasStrongEdgeColoring_of_edgesIn_empty h _
  have hΔ1 := exists_edge_pos_degree hdeg h
  obtain ⟨M, hMS, hM, htri⟩ := hcomp c
  set S := compSet G c
  have hin : ∀ {e}, e ∈ edgesIn G S → ∀ x ∈ e, x ∈ S := fun he => (mem_filter.mp he).2
  -- induced matchings inside `S` are the same in `G` and `G[S]`
  have htrans : ∀ T ⊆ edgesIn G S, IsInducedMatching (restrict G S) (T : Set (Sym2 V)) ↔
      IsInducedMatching G (T : Set (Sym2 V)) := by
    intro T hT
    rw [← edgeFinset_restrict] at hT
    rw [isInducedMatching_iff_indep hT]
    rw [edgeFinset_restrict] at hT
    have hT' : T ⊆ G.edgeFinset := hT.trans (filter_subset _ _)
    rw [isInducedMatching_iff_indep hT']
    unfold Indep
    exact forall₂_congr fun x hx => forall₂_congr fun y hy =>
      not_congr (conflictGraph_restrict_adj (hT hx) (hT hy))
  have hdeg' : ∀ v, (restrict G S).degree v ≤ Δ := fun v => (degree_restrict_le _ v).trans (hdeg v)
  refine even_inducedMatching hPW (restrict G S) Δ hΔ hΔ1 hdeg' M
    (by rw [edgeFinset_restrict]; exact hMS) ((htrans M hMS).mpr hM) ?_
  intro T hT hT3 hTi
  rw [edgeFinset_restrict] at hT
  exact htri T hT hT3 ((htrans T (hT.trans sdiff_subset)).mp hTi)

/-- **Odd maximum degree without adjacent vertices of degree `Δ`.** Assume `PengWuTheorem4`.
If `Δ` is odd, all degrees are at most `Δ`, no two adjacent vertices both have degree `Δ`, and
every component has at most `2B(Δ) + ⌊3Δ/2 + 15/8⌋` edges, then `B(Δ)` colours suffice. -/
theorem odd_componentTheorem_noAdjacentMax (hPW : PengWuTheorem4) (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : Odd Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hmax : ∀ u v, G.Adj u v → G.degree u = Δ → G.degree v = Δ → False)
    (hcomp : ∀ c : G.ConnectedComponent,
      ((edgesIn G (compSet G c)).card : ℤ) ≤ 2 * (B Δ) + ⌊(3 * Δ : ℝ) / 2 + 15 / 8⌋) :
    HasStrongEdgeColoring G (B Δ) := by
  apply componentTheorem hPW G Δ hdeg
  intro c _
  obtain ⟨t, rfl⟩ := hΔ
  have hfl : ⌊(2 * (B (2 * t + 1)) + 2 : ℝ) - 5 * ((2 * (2 * t + 1) - 1 : ℕ) : ℝ) ^ 2 / 8⌋ =
      ⌊(3 * ((2 * t + 1 : ℕ) : ℝ)) / 2 + 15 / 8⌋ := by
    congr 1
    rw [B_odd, show 2 * (2 * t + 1) - 1 = 4 * t + 1 by omega]; push_cast; ring
  refine ⟨2 * (2 * t + 1) - 1, by omega, fun u v h _ => ?_, ?_, ?_⟩
  · have := hdeg u; have := hdeg v
    by_contra hlt
    exact hmax u v h (by omega) (by omega)
  · rw [hfl]; apply Int.floor_nonneg.mpr; positivity
  · rw [hfl]; exact hcomp c

/-- `⌊5Δ²/4⌋ - B(Δ) = (Δ - 1)/2` for odd `Δ`. -/
theorem odd_palette_loss (Δ : ℕ) (hΔ : Odd Δ) : 5 * Δ ^ 2 / 4 - B Δ = (Δ - 1) / 2 := by
  obtain ⟨t, rfl⟩ := hΔ
  rw [B_odd, show 5 * (2 * t + 1) ^ 2 = 4 * (5 * t ^ 2 + 5 * t + 1) + 1 by ring]
  omega

/-- **Unrestricted odd maximum degree.** Assume `PengWuTheorem4`. If `Δ` is odd, all degrees are
at most `Δ` and every component has at most `2k + 1` edges, where `k = ⌊5Δ²/4⌋`, then `G` has a
strong edge colouring with `k` colours. -/
theorem odd_componentTheorem_unrestricted (hPW : PengWuTheorem4) (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : Odd Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent,
      (edgesIn G (compSet G c)).card ≤ 2 * (5 * Δ ^ 2 / 4) + 1) :
    HasStrongEdgeColoring G (5 * Δ ^ 2 / 4) := by
  obtain ⟨t, rfl⟩ := hΔ
  have hk : 5 * (2 * t + 1) ^ 2 / 4 = 5 * t ^ 2 + 5 * t + 1 := by
    rw [show 5 * (2 * t + 1) ^ 2 = 4 * (5 * t ^ 2 + 5 * t + 1) + 1 by ring]; omega
  rw [hk] at hcomp ⊢
  set k := 5 * t ^ 2 + 5 * t + 1 with hk_def
  have hc : 5 * ((2 * (2 * t + 1) : ℕ) : ℝ) ^ 2 / 8 = 2 * (k : ℝ) + 1 / 2 := by
    rw [hk_def]; push_cast; ring
  have hfl : ⌊(2 * k + 2 : ℝ) - 5 * ((2 * (2 * t + 1) : ℕ) : ℝ) ^ 2 / 8⌋ = 1 := by
    rw [hc, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  apply hasStrongEdgeColoring_of_components
  intro c
  rcases (edgesIn G (compSet G c)).eq_empty_or_nonempty with h | h
  · exact hasStrongEdgeColoring_of_edgesIn_empty h _
  obtain ⟨hdeg', hsum'⟩ := restrict_comp_facts c hdeg (D := 2 * (2 * t + 1)) (fun u v _ _ => by
    have := hdeg u; have := hdeg v; omega)
  refine hasStrongEdgeColoring_of_obstructions hPW _ (2 * (2 * t + 1)) k (by omega) hsum'
    (by rw [hfl]; omega) ?_ ?_
  · intro Q hQE hQ hQcl hQeq
    have := two_mul_card_le_of_eq hQE hQ hQcl (hPW V _ _ (by omega) hsum').1 hQeq
    rw [hc] at this
    have : (Q.card : ℝ) < k + 1 := by linarith
    have : Q.card < k + 1 := by exact_mod_cast this
    omega
  · intro T hT _
    rw [hfl]
    have := card_le_card hT
    rw [edgeFinset_restrict] at this
    have := hcomp c
    omega

end

end ErdosNesetrilStrongEdge
