import Conjectures.WeakSelectionsMetrizable.Dimension
import Conjectures.MetricCompletionsInd.Cuts
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The embedding theorem of Menger and Nöbeling

A separable metrizable space of covering dimension at most `d` embeds in the cube `I^(2d+1)`
[Engelking, Theory of Dimensions, Theorem 1.11.4].
-/

open Set Topology WeakSelectionsMetrizable
open scoped BoundedContinuousFunction

namespace MetricCompletionsInd

universe u

/-- Finitely many points of `ℝ^N` can be moved a little into general position. -/
theorem exists_general_position {N : ℕ} {ι : Type*} [Finite ι] (p : ι → Fin N → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : ι → Fin N → ℝ, (∀ i, dist (q i) (p i) < ε) ∧
      ∀ s : Finset ι, s.card ≤ N + 1 → AffineIndependent ℝ fun i : s => q i := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ T : Finset ι, ∃ q : ι → Fin N → ℝ, (∀ i, dist (q i) (p i) < ε) ∧
      ∀ s ⊆ T, s.card ≤ N + 1 → AffineIndependent ℝ fun i : s => q i by
    obtain ⟨q, h1, h2⟩ := h Finset.univ
    exact ⟨q, h1, fun s => h2 s (Finset.subset_univ s)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨p, fun i => by simpa using hε, fun s hs _ => ?_⟩
    obtain rfl := Finset.subset_empty.1 hs
    exact affineIndependent_of_subsingleton ℝ _
  | insert i T hi ih =>
    obtain ⟨q, h1, h2⟩ := ih
    -- a point outside the affine spans of the small subsets of `T`
    have hnull : MeasureTheory.volume (⋃ s ∈ T.powerset.filter fun s => s.card ≤ N,
        (affineSpan ℝ (q '' s) : Set (Fin N → ℝ))) = 0 := by
      refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun s hs => ?_
      have hsN : s.card ≤ N := (Finset.mem_filter.1 hs).2
      refine MeasureTheory.Measure.addHaar_affineSubspace _ _ fun htop => ?_
      rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · rw [Finset.card_eq_zero.1 h0] at htop
        simp only [Finset.coe_empty, image_empty, AffineSubspace.span_empty] at htop
        exact AffineSubspace.bot_ne_top ℝ (Fin N → ℝ) (Fin N → ℝ) htop
      · have h3 := finrank_vectorSpan_image_finset_le ℝ q s (n := s.card - 1) (by omega)
        have h4 : vectorSpan ℝ ((s.image q : Finset (Fin N → ℝ)) : Set (Fin N → ℝ)) = ⊤ := by
          rw [← direction_affineSpan, Finset.coe_image, htop, AffineSubspace.direction_top]
        rw [h4, finrank_top, Module.finrank_fin_fun] at h3
        omega
    obtain ⟨z, hz, hzn⟩ : ∃ z ∈ Metric.ball (p i) ε, z ∉ ⋃ s ∈ T.powerset.filter fun s =>
        s.card ≤ N, (affineSpan ℝ (q '' s) : Set (Fin N → ℝ)) := by
      by_contra! hn
      have := (MeasureTheory.measure_mono_null hn hnull)
      exact (Metric.measure_ball_pos MeasureTheory.volume (p i) hε).ne' this
    refine ⟨Function.update q i z, fun j => ?_, fun s hs hc => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hz
      · rw [Function.update_of_ne hj]; exact h1 j
    · by_cases his : i ∈ s
      · have hs' : s.erase i ⊆ T := fun j hj =>
          (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hj))).resolve_left
            (Finset.ne_of_mem_erase hj)
        have hcard := Finset.card_erase_of_mem his
        refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨i, his⟩) ?_ ?_
        · have h3 := h2 (s.erase i) hs' (by omega)
          let e : {y : s // y ≠ ⟨i, his⟩} ↪ (s.erase i) :=
            ⟨fun y => ⟨y.1.1, Finset.mem_erase.2 ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩,
              fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))⟩
          convert h3.comp_embedding e using 1
          funext y
          exact Function.update_of_ne (fun h => y.2 (Subtype.ext h)) _ _
        · intro hmem
          refine hzn (mem_iUnion₂.2 ⟨s.erase i, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs',
            by omega⟩, ?_⟩)
          simp only [Function.update_self] at hmem
          refine affineSpan_mono ℝ ?_ hmem
          rintro _ ⟨y, hy, rfl⟩
          have hne : y.1 ≠ i := fun h => hy (Subtype.ext h)
          exact ⟨y.1, Finset.mem_erase.2 ⟨hne, y.2⟩, (Function.update_of_ne hne _ _).symm⟩
      · have hs' : s ⊆ T := fun j hj =>
          (Finset.mem_insert.1 (hs hj)).resolve_left fun h => his (h ▸ hj)
        convert h2 s hs' hc using 1
        funext j
        exact Function.update_of_ne (fun h : j.1 = i => his (h ▸ j.2)) _ _

/-- Disjoint small sets of vertices in general position span simplices with positive distance. -/
theorem exists_simplex_dist {N d : ℕ} (hN : 2 * d + 1 ≤ N) {ι : Type*} [Finite ι]
    {q : ι → Fin N → ℝ}
    (hq : ∀ s : Finset ι, s.card ≤ N + 1 → AffineIndependent ℝ fun i : s => q i) :
    ∃ δ > 0, ∀ I J : Finset ι, I.card ≤ d + 1 → J.card ≤ d + 1 → Disjoint I J →
      ∀ x ∈ convexHull ℝ (q '' I), ∀ y ∈ convexHull ℝ (q '' J), δ ≤ dist x y := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ P : Finset ι × Finset ι, ∃ δ : ℝ, 0 < δ ∧ (P.1.card ≤ d + 1 → P.2.card ≤ d + 1 →
      Disjoint P.1 P.2 → ∀ x ∈ convexHull ℝ (q '' P.1), ∀ y ∈ convexHull ℝ (q '' P.2),
        δ ≤ dist x y) := by
    rintro ⟨I, J⟩
    by_cases h : I.card ≤ d + 1 ∧ J.card ≤ d + 1 ∧ Disjoint I J
    swap
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    obtain ⟨hI, hJ, hIJ⟩ := h
    have ha := hq (I ∪ J) ((Finset.card_union_le I J).trans (by omega))
    have hinj : InjOn q (I ∪ J : Finset ι) := fun a ha' b hb e =>
      congrArg Subtype.val (ha.injective (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb⟩) e)
    have ha' : AffineIndependent ℝ ((↑) : ((I ∪ J).image q : Finset (Fin N → ℝ)) → Fin N → ℝ) := by
      have hr := ha.range
      have e : range (fun i : (I ∪ J : Finset ι) => q i) = ((I ∪ J).image q : Finset _) := by
        ext z; simp
      rw [e] at hr
      exact hr
    have h1 := ha'.convexHull_inter (t₁ := I.image q) (t₂ := J.image q)
      (Finset.image_subset_image Finset.subset_union_left)
      (Finset.image_subset_image Finset.subset_union_right)
    have h2 : ((I.image q : Finset _) ∩ (J.image q : Finset _) : Set (Fin N → ℝ)) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro z ⟨hz1, hz2⟩
      obtain ⟨a, haI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz1)
      obtain ⟨b, hbJ, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz2)
      have := hinj (Finset.mem_union_right _ hbJ) (Finset.mem_union_left _ haI) e
      exact Finset.disjoint_left.1 hIJ haI (this ▸ hbJ)
    rw [h2, convexHull_empty, Finset.coe_image, Finset.coe_image] at h1
    have hcomp : ∀ K : Finset ι, IsCompact (convexHull ℝ (q '' K)) := fun K =>
      (K.finite_toSet.image q).isCompact_convexHull ℝ
    obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hcomp I) (hcomp J).isClosed
      (disjoint_iff_inter_eq_empty.2 h1.symm)
    refine ⟨r, by exact_mod_cast hr, fun _ _ _ x hx y hy => ?_⟩
    have := h x hx y hy
    rw [edist_nndist] at this
    have := ENNReal.coe_lt_coe.1 this
    exact_mod_cast this.le
  choose δ h1 h2 using key
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun P _ => h1 P,
    fun I J hI hJ hIJ x hx y hy => ?_⟩
  exact (Finset.inf'_le δ (Finset.mem_univ (I, J))).trans (h2 (I, J) hI hJ hIJ x hx y hy)

section
variable {X : Type u} [TopologicalSpace X]

/-- The bounded maps to `ℝ^N` that send `A` and `B` to sets with positive distance. -/
def Sep (N : ℕ) (A B : Set X) : Set (X →ᵇ (Fin N → ℝ)) :=
  {f | ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist (f x) (f y)}

theorem isOpen_sep (N : ℕ) (A B : Set X) : IsOpen (Sep N A B) := by
  refine Metric.isOpen_iff.2 ?_
  rintro f ⟨δ, hδ, h⟩
  refine ⟨δ / 3, by positivity, fun g hg => ⟨δ / 3, by positivity, fun x hx y hy => ?_⟩⟩
  have hg' : dist g f < δ / 3 := hg
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x).trans_lt hg'
  have h2 := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) y).trans_lt hg'
  have h3 := h x hx y hy
  have h4 := dist_triangle4 (f x) (g x) (g y) (f y)
  rw [dist_comm (f x) (g x)] at h4
  linarith

/-- For disjoint closed sets `A`, `B` and `dim X ≤ d` the maps to `ℝ^N`, `N ≥ 2d+1`, that separate
`A` and `B` are dense. -/
theorem dense_sep [NormalSpace X] {N d : ℕ} (hN : 2 * d + 1 ≤ N) (hd : DimLE X d) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) : Dense (Sep N A B) := by
  classical
  refine Metric.dense_iff.2 fun f ε hε => ?_
  let η := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨t, ht, htc⟩ := Metric.totallyBounded_iff.1
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
      f.isBounded_range.closure).totallyBounded.subset subset_closure) η hη
  have := ht.to_subtype
  let U : t × Bool → Set X := fun i => f ⁻¹' Metric.ball i.1 η ∩ if i.2 then Aᶜ else Bᶜ
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    refine (Metric.isOpen_ball.preimage f.continuous).inter ?_
    split_ifs
    exacts [hA.isOpen_compl, hB.isOpen_compl]
  have hUc : ⋃ i, U i = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (htc (mem_range_self x))
    by_cases hx : x ∈ A
    · exact ⟨(⟨c, hc⟩, false), hxc, by simpa using fun h => hAB.le_bot ⟨hx, h⟩⟩
    · exact ⟨(⟨c, hc⟩, true), hxc, by simpa using hx⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := hd.shrink U hU hUc
  have := Fintype.ofFinite (t × Bool)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (s := univ)
    isClosed_univ W w1 (locallyFinite_of_finite W) (by rw [w3])
  have hρW : ∀ i x, ρ i x ≠ 0 → x ∈ W i := fun i x h =>
    hρ i (subset_closure h)
  have hρ1 : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
  obtain ⟨q, q1, q2⟩ := exists_general_position (N := N) (fun i : t × Bool => (i.1 : Fin N → ℝ)) hη
  obtain ⟨δ, hδ, hδ'⟩ := exists_simplex_dist hN q2
  let g : X → Fin N → ℝ := fun x => ∑ i, ρ i x • q i
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (ρ i).continuous.smul continuous_const
  have hgf : ∀ x, dist (g x) (f x) ≤ 2 * η := by
    intro x
    have e : g x - f x = ∑ i, ρ i x • (q i - f x) := by
      simp only [g, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hρ1, one_smul]
    rw [dist_eq_norm, e]
    calc _ ≤ ∑ i, ρ i x * (2 * η) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
          by_cases h : ρ i x = 0
          · simp [h]
          · refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i x)
            have h1 : dist (f x) i.1 < η := (w2 i (hρW i x h)).1
            have h2 := q1 i
            have h3 := dist_triangle_right (q i) (f x) i.1
            rw [← dist_eq_norm]
            linarith
      _ = 2 * η := by rw [← Finset.sum_mul, hρ1, one_mul]
  have hbd : ∀ x y, dist (g x) (g y) ≤ 2 * η + dist f 0 + (dist f 0 + 2 * η) := by
    intro x y
    have h1 := hgf x
    have h2 := hgf y
    have h3 := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) x
    have h4 := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) y
    have h5 := dist_triangle4 (g x) (f x) (f y) (g y)
    have h6 := dist_triangle_right (f x) (f y) 0
    rw [dist_comm (f y) (g y)] at h5
    simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply] at h3 h4
    linarith
  let g' : X →ᵇ (Fin N → ℝ) := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ _ hbd
  refine ⟨g', ?_, δ, hδ, fun x hx y hy => ?_⟩
  · rw [Metric.mem_ball]
    refine ((BoundedContinuousFunction.dist_le (by positivity)).2 hgf).trans_lt ?_
    simp only [η]; linarith
  · let I : X → Finset (t × Bool) := fun x => Finset.univ.filter fun i => ρ i x ≠ 0
    have hI : ∀ x, (I x).card ≤ d + 1 := by
      intro x
      have h1 : ((I x : Set (t × Bool))).encard ≤ d + 1 :=
        (encard_le_encard fun i hi => hρW i x (Finset.mem_filter.1 hi).2).trans (w4 x)
      rw [encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    have hmem : ∀ x, g x ∈ convexHull ℝ (q '' I x) := by
      intro x
      have e : g x = ∑ i ∈ I x, ρ i x • q i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have : ρ i x = 0 := by
          by_contra h
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        rw [this, zero_smul]
      rw [e]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => ρ.nonneg i x) ?_ fun i hi =>
        subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      rw [← hρ1 x]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine hδ' (I x) (I y) (hI x) (hI y) (Finset.disjoint_left.2 fun i hi hj => ?_) _ (hmem x) _
      (hmem y)
    have h1 := (w2 i (hρW i x (Finset.mem_filter.1 hi).2)).2
    have h2 := (w2 i (hρW i y (Finset.mem_filter.1 hj).2)).2
    split_ifs at h1 h2
    exacts [h1 hx, h2 hy]

/-- **The theorem of Menger and Nöbeling.** A separable metrizable space of covering dimension at
most `d` embeds in the cube `I^(2d+1)`. -/
theorem menger_nobeling [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] {d : ℕ}
    (hd : DimLE X d) : ∃ f : X → Cube (2 * d + 1), IsEmbedding f := by
  classical
  let N := 2 * d + 1
  obtain ⟨v, hvc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  have := hvc.to_subtype
  let O : v × v → Set (X →ᵇ (Fin N → ℝ)) := fun P =>
    if closure P.1.1 ⊆ P.2.1 then Sep N (closure P.1.1) P.2.1ᶜ else univ
  have hO : ∀ P, IsOpen (O P) := by
    intro P
    simp only [O]
    split_ifs
    exacts [isOpen_sep _ _ _, isOpen_univ]
  have hOd : ∀ P, Dense (O P) := by
    intro P
    simp only [O]
    split_ifs with h
    · exact dense_sep le_rfl hd isClosed_closure (hb.isOpen P.2.2).isClosed_compl
        (disjoint_compl_right_iff_subset.2 h)
    · exact dense_univ
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen hO hOd).nonempty
  have key : ∀ x, ∀ V : Set X, IsOpen V → x ∈ V → ∃ δ > 0, ∀ y ∉ V, δ ≤ dist (f x) (f y) := by
    intro x V hV hx
    obtain ⟨V₂, h2, hx2, h2V⟩ := hb.exists_subset_of_mem_open hx hV
    obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset ((hb.isOpen h2).mem_nhds hx2)
    obtain ⟨V₁, h1, hx1, h1K⟩ := hb.mem_nhds_iff.1 hK
    have hcl : closure V₁ ⊆ V₂ := (closure_minimal h1K hKc).trans hKV
    have h3 := mem_iInter.1 hf (⟨V₁, h1⟩, ⟨V₂, h2⟩)
    simp only [O, hcl, ite_true] at h3
    obtain ⟨δ, hδ, h4⟩ := h3
    exact ⟨δ, hδ, fun y hy => h4 x (subset_closure hx1) y fun h => hy (h2V h)⟩
  have hemb : IsEmbedding f := by
    refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (f.continuous.tendsto x).le_comap
      fun s hs => ?_, fun x y e => ?_⟩
    · obtain ⟨V, hVs, hV, hx⟩ := mem_nhds_iff.1 hs
      obtain ⟨δ, hδ, h⟩ := key x V hV hx
      refine ⟨Metric.ball (f x) δ, Metric.ball_mem_nhds _ hδ, fun y hy => hVs ?_⟩
      by_contra hn
      exact absurd (h y hn) (not_le.2 (by rw [dist_comm]; exact hy))
    · by_contra hne
      obtain ⟨δ, hδ, h⟩ := key x {y}ᶜ isOpen_compl_singleton hne
      have := h y fun h => h rfl
      rw [e, dist_self] at this
      exact absurd this (not_le.2 hδ)
  -- the bounded image fits into the cube
  let R := ‖f‖ + 1
  have hR : 0 < R := by positivity
  have hfR : ∀ x l, |f x l| ≤ R := fun x l =>
    ((norm_le_pi_norm (f x) l).trans (f.norm_coe_le_norm x)).trans (by simp only [R]; linarith)
  let h : X → Cube N := fun x l => ⟨(f x l + R) / (2 * R), by
    have := abs_le.1 (hfR x l)
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith⟩
  have hh : Continuous h := continuous_pi fun l =>
    (((((continuous_apply l).comp f.continuous).add continuous_const).div_const _).subtype_mk _)
  let k : Cube N → Fin N → ℝ := fun z l => 2 * R * z l - R
  have hk : Continuous k := continuous_pi fun l => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply l))).sub continuous_const
  refine ⟨h, IsEmbedding.of_comp hh hk ?_⟩
  have : k ∘ h = f := by
    funext x l
    change 2 * R * ((f x l + R) / (2 * R)) - R = f x l
    field_simp
    ring
  rw [this]
  exact hemb

end

end MetricCompletionsInd
