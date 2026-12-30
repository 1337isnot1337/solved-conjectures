import Conjectures.ErdosRogersStarNumber.Weighted
import Mathlib.Order.Preorder.Finite

/-!
# Faces and facets of polytopes

Faces of exposed faces are exposed, and a proper exposed face is separated from any other point by
a facet.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_eq_of_mem_face {Q : Set E} {n q q' : E} (h : q ∈ face Q n) (h' : q' ∈ face Q n) :
    inner ℝ n q = inner ℝ n q' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem mem_face_of_eq {Q : Set E} {n q q' : E} (h : q ∈ face Q n) (h' : q' ∈ Q)
    (he : inner ℝ n q' = inner ℝ n q) : q' ∈ face Q n :=
  ⟨h', fun p hp => he ▸ h.2 p hp⟩

theorem face_zero (Q : Set E) : face Q 0 = Q := by
  refine Subset.antisymm (face_subset _ _) fun q hq => ⟨hq, fun q' _ => ?_⟩
  rw [inner_zero_left, inner_zero_left]

/-- A face of an exposed face of a polytope is an exposed face. -/
theorem IsPolytope.face_face {K : Set E} (hK : IsPolytope K) (φ n : E) :
    ∃ φ', ErdosRogersStarNumber.face (ErdosRogersStarNumber.face K φ) n =
      ErdosRogersStarNumber.face K φ' := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, ?_⟩
    rw [face_zero]
    exact Subset.antisymm ((face_subset _ _).trans (face_subset _ _)) (empty_subset _)
  obtain ⟨g, hg⟩ := exists_mem_face (hK.face φ).isCompact (exists_mem_face hK.isCompact hne φ) n
  obtain ⟨s, hs, hKs⟩ := id hK
  have hsK : s ⊆ K := hKs ▸ subset_convexHull ℝ s
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ s, inner ℝ φ v < inner ℝ φ g →
      inner ℝ φ v + ε * inner ℝ n v < inner ℝ φ g + ε * inner ℝ n g := by
    refine (hs.eventually_all).2 fun v _ => ?_
    by_cases h : inner ℝ φ v < inner ℝ φ g
    · have h2 : Continuous fun ε : ℝ =>
          inner ℝ φ g + ε * inner ℝ n g - (inner ℝ φ v + ε * inner ℝ n v) := by fun_prop
      have h3 := h2.tendsto' 0 (inner ℝ φ g - inner ℝ φ v) (by simp)
      filter_upwards [h3.eventually (lt_mem_nhds (sub_pos.2 h))] with ε hε _
      linarith
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have key : ∀ ε, 0 < ε → ε < δ → ∀ q ∈ K, inner ℝ (φ + ε • n) q ≤ inner ℝ (φ + ε • n) g := by
    intro ε hε0 hεδ q hq
    have h2 : ∀ v ∈ s, inner ℝ (φ + ε • n) v ≤ inner ℝ (φ + ε • n) g := by
      intro v hv
      simp only [inner_add_left, real_inner_smul_left]
      rcases (hg.1.2 v (hsK hv)).lt_or_eq with h | h
      · exact (hball (by rwa [Real.dist_0_eq_abs, abs_of_pos hε0]) v hv h).le
      · have h3 := hg.2 v (mem_face_of_eq hg.1 (hsK hv) h)
        rw [h]
        gcongr
    have hconv : Convex ℝ {z : E | inner ℝ (φ + ε • n) z ≤ inner ℝ (φ + ε • n) g} :=
      convex_halfSpace_le (innerₛₗ ℝ (φ + ε • n)).isLinear _
    exact convexHull_min h2 hconv (hKs ▸ hq)
  set ε := δ / 3
  have hε : 0 < ε := by positivity
  have hgK := hg.1.1
  refine ⟨φ + ε • n, Subset.antisymm (fun q hq => ⟨hq.1.1, fun q' hq' => ?_⟩) fun q hq => ?_⟩
  · refine (key ε hε (by simp only [ε]; linarith) q' hq').trans (le_of_eq ?_)
    simp only [inner_add_left, real_inner_smul_left]
    rw [inner_eq_of_mem_face hg.1 hq.1, inner_eq_of_mem_face hg hq]
  · have h2 := hq.2 g hgK
    have h3 := key (2 * ε) (by positivity) (by simp only [ε]; linarith) q hq.1
    simp only [inner_add_left, real_inner_smul_left] at h2 h3
    have h4 := hg.1.2 q hq.1
    have h5 : inner ℝ φ q = inner ℝ φ g := by nlinarith
    have h6 : q ∈ ErdosRogersStarNumber.face K φ := mem_face_of_eq hg.1 hq.1 h5
    refine mem_face_of_eq hg h6 (le_antisymm (hg.2 q h6) ?_)
    rw [h5] at h2
    exact le_of_mul_le_mul_left (by linarith) hε

/-- A point of `G` with a neighborhood in the translate of `W` contained in `G`. -/
def InnerPt (W : Submodule ℝ E) (G : Set E) (r : E) : Prop :=
  ∃ ε > 0, ∀ w ∈ W, ‖w‖ < ε → r + w ∈ G

theorem InnerPt.mem {W : Submodule ℝ E} {G : Set E} {r : E} (h : InnerPt W G r) : r ∈ G := by
  obtain ⟨ε, hε, h⟩ := h
  simpa using h 0 W.zero_mem (by simpa using hε)

theorem InnerPt.exists_smul {W : Submodule ℝ E} {G : Set E} {r : E} (h : InnerPt W G r) {w : E}
    (hw : w ∈ W) : ∃ δ : ℝ, 0 < δ ∧ r + δ • w ∈ G ∧ r - δ • w ∈ G := by
  obtain ⟨ε, hε, h⟩ := h
  set δ := ε / (2 * (‖w‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hsmall : ‖δ • w‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, hδ, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  exact ⟨δ, hδ0, h _ (W.smul_mem _ hw) hsmall, by
    rw [sub_eq_add_neg]; exact h _ (W.neg_mem (W.smul_mem _ hw)) (by rwa [norm_neg])⟩

/-- A linear form that is maximal at an inner point vanishes on the subspace. -/
theorem InnerPt.inner_eq_zero {W : Submodule ℝ E} {G : Set E} {r : E} (h : InnerPt W G r) {ψ : E}
    (hψ : ∀ g ∈ G, inner ℝ ψ g ≤ inner ℝ ψ r) {w : E} (hw : w ∈ W) : inner ℝ ψ w = 0 := by
  obtain ⟨δ, hδ, h1, h2⟩ := h.exists_smul hw
  have h1 := hψ _ h1
  have h2 := hψ _ h2
  rw [inner_add_right, real_inner_smul_right] at h1
  rw [inner_sub_right, real_inner_smul_right] at h2
  have : δ * inner ℝ ψ w = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hδ.ne'

theorem InnerPt.vectorSpan_eq {W : Submodule ℝ E} {G : Set E} {r : E} (h : InnerPt W G r)
    (hG : InFlat G W) : vectorSpan ℝ G = W := by
  refine le_antisymm ?_ fun w hw => ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hG a ha b hb
  · obtain ⟨δ, hδ, h1, -⟩ := h.exists_smul hw
    have h2 := vsub_mem_vectorSpan ℝ h1 h.mem
    rw [vsub_eq_sub, add_sub_cancel_left] at h2
    have h3 := Submodule.smul_mem _ δ⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at h3

theorem InnerPt.of_smul {W : Submodule ℝ E} {G : Set E} {r : E} {m : ℝ} (hm : 0 < m)
    (h : InnerPt W (m • G) r) : InnerPt W G (m⁻¹ • r) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε / m, by positivity, fun w hw hws => ?_⟩
  have h1 := h (m • w) (W.smul_mem _ hw) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    rwa [lt_div_iff₀' hm] at hws)
  rw [mem_smul_set_iff_inv_smul_mem₀ hm.ne', smul_add, inv_smul_smul₀ hm.ne'] at h1
  exact h1

/-- The face with outer normal `β` has codimension one. -/
def IsFacet (K : Set E) (β : E) : Prop := ∃ r, InnerPt (ℝ ∙ β)ᗮ (face K β) r

theorem face_inFlat (K : Set E) (n : E) : InFlat (face K n) (ℝ ∙ n)ᗮ := fun q hq q' hq' => by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    inner_eq_of_mem_face hq hq', sub_self]

variable [FiniteDimensional ℝ E]

/-- A polytope with an inner point in a translate of `V` is cut out there by normals of
facets. -/
theorem IsPolytope.facet_normals {K : Set E} (hK : IsPolytope K) {V : Submodule ℝ E}
    (hV : InFlat K V) {a : E} (ha : InnerPt V K a) :
    ∃ N : Finset E, (∀ n ∈ N, n ∈ V ∧ n ≠ 0 ∧
      ∃ r, InnerPt (V ⊓ (ℝ ∙ n)ᗮ) (ErdosRogersStarNumber.face K n) r) ∧
      ∀ z, z - a ∈ V → (∀ n ∈ N, ∃ q ∈ K, inner ℝ n z ≤ inner ℝ n q) → z ∈ K := by
  classical
  have haK := ha.mem
  obtain ⟨N₀, hN₀, hcrit₀⟩ := hK.normals hV
  -- choose an irredundant subfamily
  let P : Finset E → Prop := fun N => N ⊆ N₀ ∧
    ∀ z, z - a ∈ V → (∀ n ∈ N, ∃ q ∈ K, inner ℝ n z ≤ inner ℝ n q) → z ∈ K
  have hP₀ : P N₀ := ⟨subset_rfl, hcrit₀ a haK⟩
  have hfin : {N | P N}.Finite :=
    (Finset.finite_toSet N₀.powerset).subset fun N hN => by simpa using hN.1
  obtain ⟨N, hN, hmin⟩ := hfin.exists_minimal ⟨N₀, hP₀⟩
  have hNP : P N := hN
  refine ⟨N, fun n hn => ⟨(hN₀ n (hNP.1 hn)).1, (hN₀ n (hNP.1 hn)).2, ?_⟩, hNP.2⟩
  have hnV := (hN₀ n (hNP.1 hn)).1
  have hn0 := (hN₀ n (hNP.1 hn)).2
  have h1 : ¬ P (N.erase n) := fun h =>
    absurd (hmin (y := N.erase n) h (Finset.erase_subset _ _) hn) (Finset.notMem_erase n N)
  obtain ⟨z, hzV, hz, hzK⟩ : ∃ z, z - a ∈ V ∧
      (∀ n' ∈ N.erase n, ∃ q ∈ K, inner ℝ n' z ≤ inner ℝ n' q) ∧ z ∉ K := by
    by_contra hcon
    push Not at hcon
    exact h1 ⟨(Finset.erase_subset _ _).trans hNP.1, hcon⟩
  -- the interior point is strictly inside every half-space
  have hstrict : ∀ n' : E, n' ∈ V → n' ≠ 0 → ∃ q ∈ K, inner ℝ n' a < inner ℝ n' q := by
    intro n' hn'V hn'
    obtain ⟨t, ht0, ht, -⟩ := ha.exists_smul hn'V
    refine ⟨_, ht, ?_⟩
    rw [inner_add_right, real_inner_smul_right]
    have := mul_pos ht0 (real_inner_self_pos.2 hn')
    linarith
  obtain ⟨qm, hqm⟩ := exists_mem_face hK.isCompact ⟨a, haK⟩ n
  have hzn : inner ℝ n qm < inner ℝ n z := by
    by_contra hle
    refine hzK (hNP.2 z hzV fun n' hn' => ?_)
    by_cases h : n' = n
    · exact ⟨qm, hqm.1, h ▸ not_lt.1 hle⟩
    · exact hz n' (Finset.mem_erase.2 ⟨h, hn'⟩)
  have han : inner ℝ n a < inner ℝ n qm := by
    obtain ⟨q, hq, h2⟩ := hstrict n hnV hn0
    exact h2.trans_le (hqm.2 q hq)
  set θ := (inner ℝ n qm - inner ℝ n a) / (inner ℝ n z - inner ℝ n a) with hθ
  have hden : 0 < inner ℝ n z - inner ℝ n a := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hden
  have hθ1 : θ < 1 := (div_lt_one hden).2 (by linarith)
  set b := a + θ • (z - a) with hb
  have hbn : ∀ n' : E, inner ℝ n' b = (1 - θ) * inner ℝ n' a + θ * inner ℝ n' z := fun n' => by
    rw [hb, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  have hbeq : inner ℝ n b = inner ℝ n qm := by
    have : θ * (inner ℝ n z - inner ℝ n a) = inner ℝ n qm - inner ℝ n a :=
      div_mul_cancel₀ _ hden.ne'
    rw [hbn]; linarith
  have hbs : ∀ n' ∈ N.erase n, ∃ q ∈ K, inner ℝ n' b < inner ℝ n' q := by
    intro n' hn'
    obtain ⟨q₁, hq₁, h2⟩ := hstrict n'
      (hN₀ n' (hNP.1 (Finset.mem_of_mem_erase hn'))).1 (hN₀ n' (hNP.1 (Finset.mem_of_mem_erase hn'))).2
    obtain ⟨q₂, hq₂, h3⟩ := hz n' hn'
    obtain ⟨q, hq⟩ := exists_mem_face hK.isCompact ⟨a, haK⟩ n'
    refine ⟨q, hq.1, ?_⟩
    rw [hbn]
    have h4 := hq.2 q₁ hq₁
    have h5 := hq.2 q₂ hq₂
    have h6 : (1 - θ) * inner ℝ n' a < (1 - θ) * inner ℝ n' q :=
      mul_lt_mul_of_pos_left (h2.trans_le h4) (by linarith)
    have h7 : θ * inner ℝ n' z ≤ θ * inner ℝ n' q := by gcongr; exact h3.trans h5
    linarith
  have hev : ∀ᶠ w in 𝓝 (0 : E), ∀ n' ∈ N.erase n, ∃ q ∈ K, inner ℝ n' (b + w) ≤ inner ℝ n' q := by
    refine (Finset.eventually_all _).2 fun n' hn' => ?_
    obtain ⟨q, hq, h2⟩ := hbs n' hn'
    have h3 : Tendsto (fun w : E => inner ℝ n' (b + w)) (𝓝 0) (𝓝 (inner ℝ n' b)) :=
      (by fun_prop : Continuous fun w : E => inner ℝ n' (b + w)).tendsto' _ _ (by simp)
    filter_upwards [h3.eventually (gt_mem_nhds h2)] with w hw using ⟨q, hq, hw.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨b, ε, hε, fun w hw hws => ?_⟩
  have h2 : inner ℝ n (b + w) = inner ℝ n qm := by
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw.2, add_zero, hbeq]
  have hbV : b + w - a ∈ V := by
    rw [hb, show a + θ • (z - a) + w - a = θ • (z - a) + w by abel]
    exact V.add_mem (V.smul_mem _ hzV) hw.1
  refine mem_face_of_eq hqm (hNP.2 _ hbV fun n' hn' => ?_) h2
  by_cases h : n' = n
  · exact ⟨qm, hqm.1, by rw [h, h2]⟩
  · exact hball (by rwa [dist_zero_right]) n' (Finset.mem_erase.2 ⟨h, hn'⟩)

/-- A point of the polytope outside an exposed face is missed by some facet that contains the
face. -/
theorem IsPolytope.exists_facet_in {K : Set E} (hK : IsPolytope K) {V : Submodule ℝ E}
    (hV : InFlat K V) {a : E} (ha : InnerPt V K a) {ψ q : E} (hq : q ∈ K)
    (hqψ : q ∉ ErdosRogersStarNumber.face K ψ) :
    ∃ β ∈ V, β ≠ 0 ∧ (∃ r, InnerPt (V ⊓ (ℝ ∙ β)ᗮ) (ErdosRogersStarNumber.face K β) r) ∧
      ErdosRogersStarNumber.face K ψ ⊆ ErdosRogersStarNumber.face K β ∧
      q ∉ ErdosRogersStarNumber.face K β := by
  classical
  obtain ⟨N, hN, hcrit⟩ := hK.facet_normals hV ha
  by_contra hcon
  push Not at hcon
  set F := ErdosRogersStarNumber.face K ψ with hF
  have hFne : F.Nonempty := exists_mem_face hK.isCompact ⟨q, hq⟩ ψ
  have hFc : Convex ℝ F := (hK.face ψ).convex
  -- a point of the face off all facets that do not contain it
  have h1 : ∀ M : Finset E, (∀ n ∈ M, ¬ F ⊆ ErdosRogersStarNumber.face K n) →
      ∃ f ∈ F, ∀ n ∈ M, ∃ p ∈ K, inner ℝ n f < inner ℝ n p := by
    intro M
    induction M using Finset.induction_on with
    | empty => exact fun _ => ⟨hFne.some, hFne.some_mem, by simp⟩
    | insert n M _ ih =>
      intro hM
      obtain ⟨f, hf, h1⟩ := ih fun n hn => hM n (Finset.mem_insert_of_mem hn)
      obtain ⟨g, hg, hgn⟩ := not_subset.1 (hM n (Finset.mem_insert_self _ _))
      refine ⟨(1 / 2 : ℝ) • f + (1 / 2 : ℝ) • g, hFc hf hg (by norm_num) (by norm_num)
        (by norm_num), fun n' hn' => ?_⟩
      obtain ⟨p, hp⟩ := exists_mem_face hK.isCompact ⟨q, hq⟩ n'
      have hfK := hp.2 f hf.1
      have hgK := hp.2 g hg.1
      refine ⟨p, hp.1, ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases Finset.mem_insert.1 hn' with rfl | hn'
      · have : inner ℝ n' g ≠ inner ℝ n' p := fun h => hgn (mem_face_of_eq hp hg.1 h)
        have := lt_of_le_of_ne hgK this
        linarith
      · obtain ⟨p', hp', h2⟩ := h1 n' hn'
        have := h2.trans_le (hp.2 p' hp')
        linarith
  obtain ⟨f, hf, h2⟩ := h1 (N.filter fun n => ¬ F ⊆ ErdosRogersStarNumber.face K n)
    fun n hn => (Finset.mem_filter.1 hn).2
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ n ∈ N.filter fun n => ¬ F ⊆ ErdosRogersStarNumber.face K n,
      ∃ p ∈ K, inner ℝ n (f + t • (f - q)) ≤ inner ℝ n p := by
    refine (Finset.eventually_all _).2 fun n hn => ?_
    obtain ⟨p, hp, h4⟩ := h2 n hn
    have h5 : Tendsto (fun t : ℝ => inner ℝ n (f + t • (f - q))) (𝓝 0) (𝓝 (inner ℝ n f)) :=
      (by fun_prop : Continuous fun t : ℝ => inner ℝ n (f + t • (f - q))).tendsto' _ _ (by simp)
    filter_upwards [h5.eventually (gt_mem_nhds h4)] with t ht using ⟨p, hp, ht.le⟩
  obtain ⟨t, ht, ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht0
  have h4 : f + t • (f - q) ∈ K := by
    refine hcrit _ ?_ fun n hn => ?_
    · rw [add_sub_right_comm]
      exact V.add_mem (hV f hf.1 a ha.mem) (V.smul_mem _ (hV f hf.1 q hq))
    by_cases h : F ⊆ ErdosRogersStarNumber.face K n
    · have h5 := hcon n (hN n hn).1 (hN n hn).2.1 (hN n hn).2.2 h
      refine ⟨f, hf.1, le_of_eq ?_⟩
      rw [inner_add_right, real_inner_smul_right, inner_sub_right,
        inner_eq_of_mem_face (h hf) h5, sub_self, mul_zero, add_zero]
    · exact ht n (Finset.mem_filter.2 ⟨hn, h⟩)
  have h5 := hf.2 _ h4
  rw [inner_add_right, real_inner_smul_right, inner_sub_right] at h5
  refine hqψ (mem_face_of_eq hf hq (le_antisymm (hf.2 q hq) ?_))
  nlinarith

omit [FiniteDimensional ℝ E] in
theorem innerPt_top {K : Set E} {a : E} (ha : a ∈ interior K) : InnerPt ⊤ K a := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  exact ⟨ε, hε, fun w _ hw => h (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])⟩

/-- The case of a full-dimensional polytope. -/
theorem IsPolytope.exists_facet {K : Set E} (hK : IsPolytope K) (hne : (interior K).Nonempty)
    {ψ q : E} (hq : q ∈ K) (hqψ : q ∉ ErdosRogersStarNumber.face K ψ) :
    ∃ β, β ≠ 0 ∧ IsFacet K β ∧
      ErdosRogersStarNumber.face K ψ ⊆ ErdosRogersStarNumber.face K β ∧
      q ∉ ErdosRogersStarNumber.face K β := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨β, -, hβ, ⟨r, hr⟩, h⟩ := hK.exists_facet_in (V := ⊤) (fun _ _ _ _ => trivial)
    (innerPt_top ha) hq hqψ
  rw [top_inf_eq] at hr
  exact ⟨β, hβ, ⟨r, hr⟩, h⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Almost every point of a translate of `W` that lies in a translate of `G` is an inner point. -/
theorem ae_innerPt {W : Submodule ℝ E} {G : Set E} (hG : IsPolytope G) (hW : InFlat G W)
    {η : E → ℝ} (hη : LocallyFiniteWeight η) (z : E) :
    ∀ᵐ w : W, ∀ x, η x ≠ 0 → z + w - x ∈ G → InnerPt W G (z + w - x) := by
  obtain ⟨N, hN, hcrit⟩ := hG.normals hW
  have hgen : ∀ᵐ w : W, ∀ x ∈ {x | η x ≠ 0}, ∀ n ∈ N, z + w - x ∉ face G n := by
    rw [ae_ball_iff hη.countable]
    intro x _
    rw [Finset.eventually_all]
    intro n hn
    rcases (face G n).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact Eventually.of_forall fun _ => by rw [he]; exact notMem_empty _
    filter_upwards [ae_inner_ne ⟨n, (hN n hn).1, inner_self_ne_zero.2 (hN n hn).2⟩
      (inner ℝ n q - inner ℝ n (z - x))] with w hw hmem
    refine hw ?_
    rw [eq_sub_iff_add_eq, ← inner_add_right, show (w : E) + (z - x) = z + w - x by abel]
    exact inner_eq_of_mem_face hmem hq
  filter_upwards [hgen] with w hw x hx hmem
  have h1 := ind_near_good hG.isCompact.isClosed hcrit (hw x hx)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun u hu hus => ?_⟩
  have h2 := hball (by rwa [dist_zero_right]) hu
  rw [ind_of_mem hmem] at h2
  by_contra h3
  rw [ind_of_notMem h3] at h2
  exact zero_ne_one h2

end ErdosRogersStarNumber
