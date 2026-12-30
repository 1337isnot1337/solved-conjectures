import Conjectures.MinimalUpmd.CoverDimension
import Conjectures.MinimalUpmd.Covering
import Conjectures.MinimalUpmd.Cubes
import Mathlib.Dynamics.Minimal
import Mathlib.Topology.Metrizable.Basic

/-!
# Minimal actions with uniformly positive mean dimension

F. García-Ramos and H. Li ask in *Local entropy theory and applications* (Question 4.48) whether an
amenable group has a non-trivial minimal action with uniformly positive mean dimension. The answer is
yes for every countably infinite amenable group.

* `exists_minimal_independent` (in `Cubes`): Theorem 1, for every countably infinite group.
* `le_coverDim_joinCover`: the inequality `D(𝒰^F) ≥ |J|` in the proof of Corollary 2.
* `exists_minimal_uniformlyPositiveMeanDimension`: Corollary 2.
* `not_uniformlyPositiveMeanDimension_of_finite`: finite groups have to be excluded.

Mean dimension is defined in `CoverDimension` by finite open covers and Følner sequences as in the
source. That the defining limit exists and does not depend on the Følner sequence is proved there
(`exists_hasMeanDimension`), and Lebesgue's covering theorem is proved in `Covering`.
-/

namespace MinimalUpmd

open Set Filter Topology
open scoped Pointwise unitInterval

universe u

/-- If a cube `[0,1]^J` maps continuously to `X` such that for `h ∈ J` the point `h⁻¹Φ(t)` is not in `U₀`
for `t_h = 0` and not in `U₁` for `t_h = 1`, and `J⁻¹ ⊆ F`, then `D(𝒰^F) ≥ |J|` for the cover
`𝒰 = {U₀, U₁}`. -/
lemma le_coverDim_joinCover {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {U₀ U₁ : Set X} (hU : IsFiniteOpenCover ({U₀, U₁} : Set (Set X)))
    {F J : Finset Γ} (hJ : ∀ h ∈ J, h⁻¹ ∈ F) {Φ : (J → I) → X} (hΦ : Continuous Φ)
    (h0 : ∀ t (h : J), t h = 0 → (h : Γ)⁻¹ • Φ t ∉ U₀)
    (h1 : ∀ t (h : J), t h = 1 → (h : Γ)⁻¹ • Φ t ∉ U₁) :
    J.card ≤ coverDim (joinCover F ({U₀, U₁} : Set (Set X))) := by
  classical
  obtain ⟨V, hV, hVU, hk⟩ := exists_coverDim (joinCover_isFiniteOpenCover hU F)
  have := hV.finite.fintype
  obtain ⟨t, ht⟩ := exists_mem_many (U := fun v : V => Φ ⁻¹' (v : Set X))
    (fun v => (hV.isOpen v v.2).preimage hΦ)
    (fun t => by
      obtain ⟨v, hv, h⟩ := hV.exists_mem (Φ t)
      exact ⟨⟨v, hv⟩, h⟩) (by
      rintro ⟨v, hv⟩ h ⟨⟨t, ht, ht0⟩, t', ht', ht1⟩
      obtain ⟨_, ⟨f, hf, rfl⟩, hvf⟩ := hVU v hv
      have hF := hJ h h.2
      have e0 := mem_iInter₂.1 (hvf ht) _ hF
      have e1 := mem_iInter₂.1 (hvf ht') _ hF
      rw [mem_smul_set_iff_inv_smul_mem, inv_inv] at e0 e1
      rcases hf _ hF with hf | hf
      · rw [hf] at e0; exact h0 t h ht0 e0
      · rw [mem_singleton_iff.1 hf] at e1; exact h1 t' h ht1 e1)
  have h2 : (Finset.univ.filter fun v : V => t ∈ Φ ⁻¹' (v : Set X)).card ≤
      {v ∈ V | Φ t ∈ v}.ncard := by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
    refine ncard_le_ncard ?_ (hV.finite.subset (sep_subset _ _))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2, by simpa using hv⟩
  have h3 := hk (Φ t)
  rw [Fintype.card_coe] at ht
  omega

/-- The action of `Γ` on a closed invariant set by `shift`. -/
@[reducible] def subshiftAction {Γ : Type*} [Group Γ] (X : Set (Γ → I))
    (hX : ∀ g : Γ, ∀ x ∈ X, shift g x ∈ X) : MulAction Γ X where
  smul g x := ⟨shift g x, hX g x x.2⟩
  one_smul x := Subtype.ext (funext fun h => by change (x : Γ → I) (1⁻¹ * h) = _; simp)
  mul_smul a b x := Subtype.ext (funext fun h => by
    change (x : Γ → I) ((a * b)⁻¹ * h) = (x : Γ → I) (b⁻¹ * (a⁻¹ * h)); simp [mul_assoc])

/-- **Corollary 2** (the answer to Question 4.48 of García-Ramos and Li). Every countably infinite
amenable group `Γ` has a minimal action by homeomorphisms on a compact metrizable space with more than
one point that has uniformly positive mean dimension: for every standard open cover the mean dimension
exists and is positive. -/
theorem exists_minimal_uniformlyPositiveMeanDimension (Γ : Type u) [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : IsAmenable Γ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MulAction Γ X), CompactSpace X ∧
      TopologicalSpace.MetrizableSpace X ∧ ContinuousConstSMul Γ X ∧ Nontrivial X ∧
      MulAction.IsMinimal Γ X ∧ UniformlyPositiveMeanDimension Γ X := by
  classical
  obtain ⟨X, hc, hinv, hnt, hmin, hcube⟩ := exists_minimal_independent Γ
  let act : MulAction Γ X := subshiftAction X hinv
  have hcomp : CompactSpace X := isCompact_iff_compactSpace.1 hc.isCompact
  have hcont : ContinuousConstSMul Γ X := ⟨fun g => continuous_induced_rng.2
    (continuous_pi fun h => (continuous_apply (g⁻¹ * h)).comp continuous_subtype_val)⟩
  refine ⟨X, inferInstance, act, hcomp, inferInstance, hcont, hnt.coe_sort, ⟨fun x => ?_⟩, ?_⟩
  · intro y
    rw [closure_subtype]
    refine closure_mono ?_ (hmin x x.2 y.2)
    rintro _ ⟨g, rfl⟩
    exact ⟨g • x, ⟨g, rfl⟩, rfl⟩
  rintro _ ⟨U₀, U₁, rfl, hU₀, hU₁, hcov, hd₀, hd₁⟩
  have hU : IsFiniteOpenCover ({U₀, U₁} : Set (Set X)) :=
    ⟨by simp, by rintro u (rfl | rfl) <;> assumption, by simpa using hcov⟩
  -- the open sets `Oᵢ`, the interiors of the complements
  have hO : ∀ {U : Set X}, ¬ Dense U → ∃ O : Set (Γ → I), IsOpen O ∧ (∃ x : X, (x : Γ → I) ∈ O) ∧
      ∀ x : X, (x : Γ → I) ∈ O → x ∉ U := by
    intro U hU
    obtain ⟨x, hx⟩ := not_forall.1 hU
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isClosed_closure (s := U)).isOpen_compl
    have hmem : ∀ x : X, (x : Γ → I) ∈ O ↔ x ∉ closure U := fun x => by
      rw [← mem_compl_iff, ← hOe]; rfl
    exact ⟨O, hO, ⟨x, (hmem x).2 hx⟩, fun y hy h => (hmem y).1 hy (subset_closure h)⟩
  obtain ⟨O₀, hO₀, ⟨x₀, hx₀⟩, h0⟩ := hO hd₀
  obtain ⟨O₁, hO₁, ⟨x₁, hx₁⟩, h1⟩ := hO hd₁
  have hne : (x₀ : Γ → I) ≠ x₁ := by
    intro h
    have h2 : x₀ ∈ U₀ ∪ U₁ := hcov ▸ mem_univ x₀
    rcases h2 with h2 | h2
    · exact h0 x₀ hx₀ h2
    · exact h1 x₀ (h ▸ hx₁) h2
  obtain ⟨q, hq, hF⟩ := hcube x₀ x₀.2 x₁ x₁.2 hne O₀ O₁ hO₀ hO₁ hx₀ hx₁
  have hbound : ∀ F : Finset Γ, q * F.card ≤ coverDim (joinCover F ({U₀, U₁} : Set (Set X))) := by
    intro F
    obtain ⟨J, hJ, hcard, Φ, hΦ, hΦX⟩ := hF (F.image (·⁻¹))
    rw [Finset.card_image_of_injective _ inv_injective] at hcard
    refine hcard.trans (Nat.cast_le.2 (le_coverDim_joinCover hU (Φ := fun t => ⟨Φ t, (hΦX t).1⟩)
      (fun h hh => ?_) (hΦ.subtype_mk _) (fun t h ht => ?_) fun t h ht => ?_))
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (hJ hh)
      simpa using hg
    · exact h0 _ (((hΦX t).2 h).1 ht)
    · exact h1 _ (((hΦX t).2 h).2 ht)
  obtain ⟨L, hL⟩ := exists_hasMeanDimension hΓ hU
  refine ⟨L, hq.trans_le ?_, hL⟩
  obtain ⟨F, hF⟩ := hΓ
  refine ge_of_tendsto' (hL F hF) fun n => ?_
  rw [le_div_iff₀ (by exact_mod_cast (hF.1 n).card_pos)]
  exact hbound (F n)

/-- Corollary 2 fails for every finite group: a minimal action of a finite group on a Hausdorff space
with more than one point does not have uniformly positive mean dimension. The space is finite, and the
mean dimension of every finite open cover is `0`. -/
theorem not_uniformlyPositiveMeanDimension_of_finite {Γ X : Type*} [Group Γ] [Finite Γ]
    [TopologicalSpace X] [T2Space X] [Nontrivial X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    [MulAction.IsMinimal Γ X] : ¬ UniformlyPositiveMeanDimension Γ X := by
  classical
  have := Fintype.ofFinite Γ
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hfin : Finite X := by
    have h1 : (MulAction.orbit Γ x).Finite := finite_range _
    have h2 := (MulAction.dense_orbit Γ x).closure_eq
    rw [h1.isClosed.closure_eq] at h2
    exact finite_univ_iff.1 (h2 ▸ h1)
  have hopen : ∀ s : Set X, IsOpen s := fun s => by
    rw [← isClosed_compl_iff]; exact (toFinite _).isClosed
  have hnd : ∀ s : Set X, s ≠ univ → ¬ Dense s := fun s hs hd =>
    hs (by rw [← hd.closure_eq, (toFinite s).isClosed.closure_eq])
  have hcov : IsStandardCover ({{x}, {x}ᶜ} : Set (Set X)) :=
    ⟨_, _, rfl, hopen _, hopen _, union_compl_self _,
      hnd _ fun h => hxy (h ▸ mem_univ y : y ∈ ({x} : Set X)).symm,
      hnd _ fun h => (h ▸ mem_univ x : x ∈ ({x}ᶜ : Set X)) rfl⟩
  obtain ⟨L, hL, hlim⟩ := h _ hcov
  have hU : IsFiniteOpenCover ({{x}, {x}ᶜ} : Set (Set X)) := ⟨by simp, fun u _ => hopen u, by simp⟩
  have hF : IsFolner fun _ : ℕ => (Finset.univ : Finset Γ) := by
    refine ⟨fun _ => Finset.univ_nonempty, fun K hK δ hδ => .of_forall fun _ => ?_⟩
    obtain ⟨k, hk⟩ := hK
    have hKu : (K : Set Γ) * univ = univ :=
      eq_univ_of_forall fun g => ⟨k, hk, k⁻¹ * g, mem_univ _, mul_inv_cancel_left k g⟩
    rw [Finset.coe_univ, hKu, symmDiff_self]
    simp only [bot_eq_empty, ncard_empty, Nat.cast_zero]
    positivity
  have hzero : coverDim (joinCover (Finset.univ : Finset Γ) ({{x}, {x}ᶜ} : Set (Set X))) = 0 := by
    have hJ := joinCover_isFiniteOpenCover hU (Finset.univ : Finset Γ)
    refine Nat.le_zero.1 (coverDim_le (V := range fun z : X => ({z} : Set X))
      ⟨finite_range _, fun _ _ => hopen _,
        eq_univ_of_forall fun z => ⟨{z}, ⟨z, rfl⟩, rfl⟩⟩ ?_ fun z => ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨u, hu, hz⟩ := hJ.exists_mem z
      exact ⟨u, hu, singleton_subset_iff.2 hz⟩
    · refine (ncard_le_ncard (t := {({z} : Set X)}) ?_ (finite_singleton _)).trans (by simp)
      rintro _ ⟨⟨w, rfl⟩, hz⟩
      rw [mem_singleton_iff.1 hz]; rfl
  have h1 := hlim _ hF
  simp only [hzero, Nat.cast_zero, zero_div] at h1
  exact hL.ne (tendsto_nhds_unique tendsto_const_nhds h1)

open scoped symmDiff

/-- For an amenable group the mean dimension of a cover is unique. -/
theorem HasMeanDimension.unique {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (hΓ : IsAmenable Γ) {U : Set (Set X)} {L L' : ℝ} (h : HasMeanDimension Γ U L)
    (h' : HasMeanDimension Γ U L') : L = L' := by
  obtain ⟨F, hF⟩ := hΓ
  exact tendsto_nhds_unique (h F hF) (h' F hF)

/-- For a finite open cover of a compact Hausdorff space the limit along one Følner sequence is the mean
dimension. -/
theorem hasMeanDimension_of_tendsto {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [CompactSpace X] [T2Space X] [ContinuousConstSMul Γ X] {U : Set (Set X)}
    (hU : IsFiniteOpenCover U) {F : ℕ → Finset Γ} (hF : IsFolner F) {L : ℝ}
    (h : Tendsto (fun n => (coverDim (joinCover (F n) U) : ℝ) / (F n).card) atTop (𝓝 L)) :
    HasMeanDimension Γ U L := by
  obtain ⟨L', hL'⟩ := exists_hasMeanDimension ⟨F, hF⟩ hU
  exact tendsto_nhds_unique h (hL' F hF) ▸ hL'

/-- The infinite cyclic group is amenable, so Corollary 2 applies to it. -/
theorem isAmenable_int : IsAmenable (Multiplicative ℤ) := by
  classical
  let F : ℕ → Finset (Multiplicative ℤ) := fun n =>
    (Finset.Ico (0 : ℤ) (n + 1)).map Multiplicative.ofAdd.toEmbedding
  have hcard : ∀ n, (F n).card = n + 1 := fun n => by simp [F]
  have hmem : ∀ n x, x ∈ F n ↔ 0 ≤ x.toAdd ∧ x.toAdd < n + 1 := fun n x => by
    simp only [F, Finset.mem_map_equiv, Finset.mem_Ico]; rfl
  refine ⟨F, fun n => Finset.card_pos.1 (by rw [hcard]; omega), fun K hK δ hδ => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k ∈ K, k.toAdd.natAbs ≤ m :=
    ⟨K.sup fun k => k.toAdd.natAbs, fun k hk => Finset.le_sup (f := fun k => k.toAdd.natAbs) hk⟩
  obtain ⟨k₀, hk₀⟩ := hK
  filter_upwards [eventually_ge_atTop ⌈(4 * m : ℝ) / δ⌉₊] with n hn
  let A : Finset (Multiplicative ℤ) := (Finset.Ico (-m : ℤ) m ∪ Finset.Ico (n + 1 - m : ℤ) (n + 1 + m)).map
    Multiplicative.ofAdd.toEmbedding
  have hA : A.card ≤ 4 * m := by
    rw [Finset.card_map]
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Int.card_Ico]
    omega
  have hsub : ((K : Set (Multiplicative ℤ)) * (F n : Set (Multiplicative ℤ))) ∆ F n ⊆ A := by
    intro x hx
    have hA' : x ∈ A ↔ (-m ≤ x.toAdd ∧ x.toAdd < m) ∨ (n + 1 - m ≤ x.toAdd ∧ x.toAdd < n + 1 + m) := by
      simp only [A, Finset.mem_map_equiv, Finset.mem_union, Finset.mem_Ico]; rfl
    rw [Finset.mem_coe, hA']
    rcases hx with ⟨⟨k, hk, f, hf, rfl⟩, hx⟩ | ⟨hx, hx'⟩
    · have h1 := hm k hk
      have h2 := (hmem n f).1 hf
      have h3 := fun h => hx ((hmem n _).2 h)
      change ¬(0 ≤ k.toAdd + f.toAdd ∧ k.toAdd + f.toAdd < n + 1) at h3
      change (-m ≤ k.toAdd + f.toAdd ∧ k.toAdd + f.toAdd < m) ∨
        (n + 1 - m ≤ k.toAdd + f.toAdd ∧ k.toAdd + f.toAdd < n + 1 + m)
      omega
    · have h1 := hm k₀ hk₀
      have h2 := (hmem n x).1 hx
      have h3 : k₀⁻¹ * x ∉ F n := fun h => hx' ⟨k₀, hk₀, _, h, mul_inv_cancel_left _ _⟩
      rw [hmem] at h3
      simp only [toAdd_mul, toAdd_inv] at h3
      omega
  have h1 : (((K : Set (Multiplicative ℤ)) * (F n : Set (Multiplicative ℤ))) ∆ F n).ncard ≤ 4 * m := by
    refine (ncard_le_ncard hsub A.finite_toSet).trans ?_
    rwa [ncard_coe_finset]
  have h2 : (4 * m : ℝ) ≤ δ * n := by
    rw [mul_comm δ]; exact (div_le_iff₀ hδ).1 (Nat.ceil_le.1 hn)
  rw [hcard]
  push_cast
  calc _ ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ δ * (n + 1) := by push_cast; nlinarith

end MinimalUpmd
