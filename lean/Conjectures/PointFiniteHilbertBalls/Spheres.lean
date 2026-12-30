import Conjectures.PointFiniteHilbertBalls.Slices
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Balls that meet a sphere

`balls_miss_sphere` is Lemma 3 of `results/point-finite-hilbert-balls/PROOF.md`.

A ball is given by the pair `B = (c, ρ)` of its centre and radius, so `x` lies in `B` if
`‖x - B.1‖ ≤ B.2` and in its interior if `‖x - B.1‖ < B.2`. A set of balls is a set of pairs.
-/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace PointFiniteHilbertBalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set of the balls of `𝓑` that contain `x`. -/
def ballsAt (𝓑 : Set (H × ℝ)) (x : H) : Set (H × ℝ) := {B ∈ 𝓑 | ‖x - B.1‖ ≤ B.2}

/-- Every point lies in only finitely many balls of `𝓑`. -/
def PointFinite (𝓑 : Set (H × ℝ)) : Prop := ∀ x, (ballsAt 𝓑 x).Finite

/-- The orthogonal complement of a finite-dimensional subspace of an infinite-dimensional space is
infinite-dimensional. -/
lemma not_finiteDimensional_orthogonal (hH : ¬ FiniteDimensional ℝ H) (N : Submodule ℝ H)
    [FiniteDimensional ℝ N] : ¬ FiniteDimensional ℝ Nᗮ := by
  intro h
  apply hH
  have h1 : N ⊔ Nᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have h2 : FiniteDimensional ℝ (N ⊔ Nᗮ : Submodule ℝ H) := inferInstance
  rw [h1] at h2
  exact Module.finite_def.2 (Module.Finite.iff_fg.1 h2)

/-- An infinite-dimensional subspace contains vectors of every positive length. -/
lemma exists_norm_eq {M : Submodule ℝ H} (hM : ¬ FiniteDimensional ℝ M) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ M, ‖v‖ = r := by
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hM inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hv' : 0 < ‖(v : H)‖ := norm_pos_iff.2 (by simpa using hv)
  refine ⟨(r / ‖(v : H)‖) • (v : H), M.smul_mem _ v.2, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- A closed infinite-dimensional subspace contains a closed separable infinite-dimensional subspace
through a given vector. -/
lemma exists_separable_subspace {M : Submodule ℝ H} (hMc : IsClosed (M : Set H))
    (hM : ¬ FiniteDimensional ℝ M) {v : H} (hv : v ∈ M) :
    ∃ K ≤ M, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℝ K ∧ v ∈ K ∧
      TopologicalSpace.IsSeparable (K : Set H) := by
  let b := Module.Basis.ofVectorSpace ℝ M
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℝ M) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hM (Module.Finite.of_basis b)
  let e : ℕ → H := fun n => (b (Infinite.natEmbedding _ n) : H)
  have he : LinearIndependent ℝ e :=
    (b.linearIndependent.comp _ (Infinite.natEmbedding _).injective).map' M.subtype
      (Submodule.ker_subtype M)
  let T : Set H := insert v (range e)
  let K := (Submodule.span ℝ T).topologicalClosure
  have hTK : T ⊆ K := Submodule.subset_span.trans (Submodule.le_topologicalClosure _)
  refine ⟨K, ?_, Submodule.isClosed_topologicalClosure _, ?_, hTK (mem_insert _ _), ?_⟩
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hMc
    refine insert_subset hv ?_
    rintro _ ⟨n, rfl⟩
    exact (b _).2
  · intro hK
    have h' : LinearIndependent ℝ fun n => (⟨e n, hTK (mem_insert_of_mem _ ⟨n, rfl⟩)⟩ : K) :=
      LinearIndependent.of_comp K.subtype he
    have := h'.finite
    exact not_finite ℕ
  · have hT : T.Countable := (countable_range e).insert v
    exact hT.isSeparable.span.closure

omit [InnerProductSpace ℝ H] in
/-- Condition (i) of Lemma 3 holds for a ball that does not contain the centre `q`. -/
lemma power_pos {q : H} {B : H × ℝ} (hB : 0 < B.2) (hq : ¬ ‖q - B.1‖ ≤ B.2) (r : ℝ) :
    0 < r ^ 2 + ‖q - B.1‖ ^ 2 - B.2 ^ 2 := by
  have := not_le.1 hq
  nlinarith [sq_nonneg r]

/-- **Lemma 3.** The affine subspace is `A = q + M`, and the sphere in `A` consists of the points
`q + v` with `v ∈ M` and `‖v‖ = r`. -/
theorem balls_miss_sphere [CompleteSpace H] {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑)
    (hpos : ∀ B ∈ 𝓑, 0 < B.2)
    {M : Submodule ℝ H} (hMc : IsClosed (M : Set H)) (hM : ¬ FiniteDimensional ℝ M)
    (q : H) {r : ℝ} (hr : 0 < r) {𝓒 : Set (H × ℝ)} (h𝓒 : 𝓒 ⊆ 𝓑)
    (h1 : ∀ B ∈ 𝓒, (∃ v ∈ M, ‖v‖ = r ∧ ‖q + v - B.1‖ ≤ B.2) →
      0 < r ^ 2 + ‖q - B.1‖ ^ 2 - B.2 ^ 2)
    (h2 : ∀ v ∈ M, ‖v‖ = r → (∃ B ∈ 𝓒, ‖q + v - B.1‖ ≤ B.2) → ∃ B ∈ 𝓒, ‖q + v - B.1‖ < B.2) :
    ∀ B ∈ 𝓒, ∀ v ∈ M, ‖v‖ = r → ¬ ‖q + v - B.1‖ ≤ B.2 := by
  intro B₀ hB₀ v₀ hv₀ hv₀r hB₀v
  obtain ⟨K, hKM, hKc, hK, hv₀K, hKs⟩ := exists_separable_subspace hMc hM hv₀
  have : CompleteSpace K := hKc.completeSpace_coe
  have : TopologicalSpace.SeparableSpace K := hKs.separableSpace
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  -- the countable set of caps
  let 𝓨 : Set (H × ℝ) := {B ∈ 𝓒 | ∃ v ∈ K, ‖v‖ = r ∧ ‖q + v - B.1‖ < B.2}
  have hY : 𝓨.Countable := by
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense {v : K // ‖(v : H)‖ = r}
    refine (hDc.biUnion (t := fun d _ => ballsAt 𝓑 (q + d.1.1)) fun d _ =>
      (hpf _).countable).mono ?_
    rintro B ⟨hB, v, hvK, hvr, hvB⟩
    have ho : IsOpen {x : {v : K // ‖(v : H)‖ = r} | ‖q + x.1.1 - B.1‖ < B.2} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty _ ho ⟨⟨⟨v, hvK⟩, hvr⟩, hvB⟩
    exact mem_biUnion hdD ⟨h𝓒 hB, le_of_lt hd⟩
  let κ : H × ℝ → ℝ := fun B => r ^ 2 + ‖q - B.1‖ ^ 2 - B.2 ^ 2
  have hκ : ∀ B ∈ 𝓨, 0 < κ B := by
    rintro B ⟨hB, v, hvK, hvr, hvB⟩
    exact h1 B hB ⟨v, hKM hvK, hvr, hvB.le⟩
  let f : H × ℝ → (K →L[ℝ] ℝ) := fun B => (2 / κ B) • (innerSL ℝ (B.1 - q)).comp K.subtypeL
  have hf : ∀ B (v : K), f B v = 2 * ⟪B.1 - q, (v : H)⟫_ℝ / κ B := by
    intro B v; simp [f, div_mul_eq_mul_div, inner_sub_left]
  have hex : ∀ (B : H × ℝ) (v : K), ‖v‖ = r →
      ‖q + v - B.1‖ ^ 2 - B.2 ^ 2 = κ B - 2 * ⟪B.1 - q, (v : H)⟫_ℝ := by
    intro B v hv
    have e : q + v - B.1 = v - (B.1 - q) := by abel
    have hv' : ‖(v : H)‖ = r := hv
    rw [e, norm_sub_sq_real, hv', real_inner_comm, norm_sub_rev B.1 q]
    ring
  have hle : ∀ B ∈ 𝓨, ∀ v : K, ‖v‖ = r → (1 ≤ f B v ↔ ‖q + v - B.1‖ ≤ B.2) := by
    intro B hB v hv
    have hρ := hpos B (h𝓒 hB.1)
    rw [hf, one_le_div (hκ B hB), ← sq_le_sq₀ (norm_nonneg _) hρ.le]
    have := hex B v hv
    constructor <;> intro h <;> linarith
  have hlt : ∀ B ∈ 𝓨, ∀ v : K, ‖v‖ = r → (1 < f B v ↔ ‖q + v - B.1‖ < B.2) := by
    intro B hB v hv
    have hρ := hpos B (h𝓒 hB.1)
    rw [hf, one_lt_div (hκ B hB), ← sq_lt_sq₀ (norm_nonneg _) hρ.le]
    have := hex B v hv
    constructor <;> intro h <;> linarith
  have cover : ∀ v : K, ‖v‖ = r → (∃ B ∈ 𝓒, ‖q + v - B.1‖ ≤ B.2) → ∃ g ∈ f '' 𝓨, 1 < g v := by
    intro v hv hB
    obtain ⟨B', hB', hB'v⟩ := h2 v (hKM v.2) hv hB
    have hY' : B' ∈ 𝓨 := ⟨hB', v, v.2, hv, hB'v⟩
    exact ⟨_, ⟨B', hY', rfl⟩, (hlt B' hY' v hv).2 hB'v⟩
  have key := slices_miss_sphere hK hr (F := f '' 𝓨) (hY.image f)
    (fun v hv => by
      refine ((hpf (q + v)).image f).subset ?_
      rintro _ ⟨⟨B, hB, rfl⟩, hBv⟩
      exact ⟨B, ⟨h𝓒 hB.1, (hle B hB v hv).1 hBv⟩, rfl⟩)
    (fun v hv => by
      rintro ⟨_, ⟨B, hB, rfl⟩, hBv⟩
      exact cover v hv ⟨B, hB.1, (hle B hB v hv).1 hBv⟩)
  obtain ⟨g, hg, hgv⟩ := cover ⟨v₀, hv₀K⟩ hv₀r ⟨B₀, hB₀, hB₀v⟩
  exact absurd hgv (not_lt.2 (key g hg ⟨v₀, hv₀K⟩ hv₀r).le)

end PointFiniteHilbertBalls
