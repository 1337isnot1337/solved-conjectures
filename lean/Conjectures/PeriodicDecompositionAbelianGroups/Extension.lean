import Conjectures.PeriodicDecompositionAbelianGroups.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Extension of pointwise continuous functionals

Let `H` be a discrete space and let `K` be a subspace of the bounded functions on `H` that is closed
under pointwise limits of bounded nets. A bounded linear functional on `K` that is continuous for
pointwise convergence on bounded sets extends to a functional of the same kind on all bounded
functions. The norm grows by at most `1`. This replaces the use of the theorem of Krein and Šmulian
and of the lifting property of `ℓ¹` in the proof of Lemma 9.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace PeriodicDecompositionAbelianGroups

universe u

variable {H : Type u} [TopologicalSpace H] [DiscreteTopology H]

/-- `φ` is continuous at `0` for pointwise convergence on bounded sets of `K`. -/
def PC {K : Submodule ℝ (H →ᵇ ℝ)} (φ : K →ₗ[ℝ] ℝ) : Prop :=
  ∀ (ι : Type u) (𝓤 : Ultrafilter ι) (f : ι → K) (B : ℝ), (∀ i, ‖(f i : H →ᵇ ℝ)‖ ≤ B) →
    (∀ h, Tendsto (fun i => (f i : H →ᵇ ℝ) h) 𝓤 (𝓝 0)) → Tendsto (fun i => φ (f i)) 𝓤 (𝓝 0)

/-- The same property for functionals on all bounded functions. -/
def PCfull (φ : (H →ᵇ ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (ι : Type u) (𝓤 : Ultrafilter ι) (f : ι → H →ᵇ ℝ) (B : ℝ), (∀ i, ‖f i‖ ≤ B) →
    (∀ h, Tendsto (fun i => f i h) 𝓤 (𝓝 0)) → Tendsto (fun i => φ (f i)) 𝓤 (𝓝 0)

/-- `K` is closed under pointwise limits of bounded nets. -/
def PClosed (K : Submodule ℝ (H →ᵇ ℝ)) : Prop :=
  ∀ (ι : Type u) (𝓤 : Ultrafilter ι) (f : ι → H →ᵇ ℝ) (g : H →ᵇ ℝ), (∀ i, f i ∈ K) →
    (∀ h, Tendsto (fun i => f i h) 𝓤 (𝓝 (g h))) → g ∈ K

/-- A bounded function on a discrete space as an element of `H →ᵇ ℝ`. -/
noncomputable def mkD (f : H → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C) : H →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C h

@[simp] lemma mkD_apply (f : H → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C) (x : H) : mkD f C h x = f x := rfl

omit [DiscreteTopology H] in
lemma bcf_norm_le {f : H →ᵇ ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 h

omit [DiscreteTopology H] in
lemma bcf_abs_le (f : H →ᵇ ℝ) (x : H) : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x

/-- Bounded nets have pointwise limits along ultrafilters. -/
lemma exists_limit {ι : Type*} (𝓤 : Ultrafilter ι) {f : ι → H →ᵇ ℝ} {B : ℝ} (hB : ∀ i, ‖f i‖ ≤ B) :
    ∃ g : H →ᵇ ℝ, (∀ h, Tendsto (fun i => f i h) 𝓤 (𝓝 (g h))) := by
  have h1 : ∀ h, ∃ l ∈ Icc (-B) B, Tendsto (fun i => f i h) 𝓤 (𝓝 l) := fun h =>
    isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := -B) (b := B)) (𝓤.map fun i => f i h) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun i => abs_le.1 ((bcf_abs_le _ h).trans (hB i)))
  choose l hl hl' using h1
  exact ⟨mkD l B fun x => abs_le.2 (hl x), hl'⟩

variable {K : Submodule ℝ (H →ᵇ ℝ)}

private lemma step_aux (hK : PClosed K) {φ : K →ₗ[ℝ] ℝ} (hφ : PC φ) {M : ℝ}
    (hM : ∀ f : K, |φ f| ≤ M * ‖(f : H →ᵇ ℝ)‖) (h0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset H, ∀ f : K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(f : H →ᵇ ℝ)‖ ≤ 1 → (∀ h ∈ F, |(f : H →ᵇ ℝ) h| ≤ t) →
      φ f ≤ M * t + ε := by
  classical
  by_contra hcon
  push Not at hcon
  choose f t ht0 ht1 hf1 hft hφf using hcon
  let 𝓤 : Ultrafilter (Finset H) := Ultrafilter.of atTop
  obtain ⟨s, hs, hts⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (𝓤.map t) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun i => ⟨ht0 i, ht1 i⟩)
  have hts' : Tendsto t 𝓤 (𝓝 s) := hts
  obtain ⟨g, hg⟩ := exists_limit 𝓤 (f := fun F => (f F : H →ᵇ ℝ)) hf1
  have hgK : g ∈ K := hK _ 𝓤 _ g (fun F => (f F).2) hg
  have hgs : ‖g‖ ≤ s := by
    refine bcf_norm_le hs.1 fun h => le_of_tendsto_of_tendsto (hg h).abs hts' ?_
    have h1 : ∀ᶠ F in (𝓤 : Filter (Finset H)), h ∈ F :=
      (Ultrafilter.of_le (atTop : Filter (Finset H))) (eventually_ge_atTop {h} |>.mono fun F hF => by
        simpa using hF)
    exact h1.mono fun F hF => hft F h hF
  have h2 : Tendsto (fun F => φ (f F - ⟨g, hgK⟩)) 𝓤 (𝓝 0) := by
    refine hφ _ 𝓤 _ (1 + ‖g‖) (fun F => (norm_sub_le _ _).trans (add_le_add (hf1 F) le_rfl))
      fun h => ?_
    simpa using (hg h).sub_const (g h)
  have h3 : Tendsto (fun F => φ (f F)) 𝓤 (𝓝 (φ ⟨g, hgK⟩)) := by
    have h3 := h2.add_const (φ ⟨g, hgK⟩)
    rw [zero_add] at h3
    refine h3.congr fun F => ?_
    rw [← map_add]
    exact congrArg φ (Subtype.ext (sub_add_cancel (f F : H →ᵇ ℝ) g))
  have h4 : M * s + ε ≤ φ ⟨g, hgK⟩ :=
    le_of_tendsto_of_tendsto ((hts'.const_mul M).add_const ε) h3
      (Eventually.of_forall fun F => (hφf F).le)
  have h5 : φ ⟨g, hgK⟩ ≤ M * s :=
    (le_abs_self _).trans ((hM _).trans (mul_le_mul_of_nonneg_left hgs h0))
  linarith

private lemma step_bound (hK : PClosed K) {φ : K →ₗ[ℝ] ℝ} (hφ : PC φ) {M : ℝ}
    (hM : ∀ f : K, |φ f| ≤ M * ‖(f : H →ᵇ ℝ)‖) (h0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset H, ∀ f : K, ∀ t : ℝ, 0 ≤ t → (∀ h ∈ F, |(f : H →ᵇ ℝ) h| ≤ t) →
      φ f ≤ M * t + ε * ‖(f : H →ᵇ ℝ)‖ := by
  obtain ⟨F, hF⟩ := step_aux hK hφ hM h0 hε
  refine ⟨F, fun f t ht hft => ?_⟩
  rcases (norm_nonneg (f : H →ᵇ ℝ)).eq_or_lt with h | h
  · have : f = 0 := Subtype.ext (norm_eq_zero.1 h.symm)
    subst this; simp; positivity
  · rcases le_total t ‖(f : H →ᵇ ℝ)‖ with h1 | h1
    · have h2 := hF (‖(f : H →ᵇ ℝ)‖⁻¹ • f) (‖(f : H →ᵇ ℝ)‖⁻¹ * t) (by positivity)
        (by rw [inv_mul_le_iff₀ h]; simpa using h1)
        (by rw [Submodule.coe_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne'])
        (fun x hx => by
          have := mul_le_mul_of_nonneg_left (hft x hx) (inv_nonneg.2 h.le)
          simpa [abs_mul, abs_of_pos h] using this)
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ h] at h2
      refine h2.trans (le_of_eq ?_)
      field_simp
    · have h2 := (le_abs_self _).trans (hM f)
      have h3 := mul_le_mul_of_nonneg_left h1 h0
      have h4 : 0 ≤ ε * ‖(f : H →ᵇ ℝ)‖ := by positivity
      linarith

/-- One step of the extension: `φ` agrees on `K` up to `ε` with a functional that depends on finitely
many values. -/
private lemma step (hK : PClosed K) {φ : K →ₗ[ℝ] ℝ} (hφ : PC φ) {M : ℝ}
    (hM : ∀ f : K, |φ f| ≤ M * ‖(f : H →ᵇ ℝ)‖) (h0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : (H →ᵇ ℝ) →ₗ[ℝ] ℝ, PCfull ν ∧ (∀ f, |ν f| ≤ M * ‖f‖) ∧
      ∀ f : K, |φ f - ν f| ≤ ε * ‖(f : H →ᵇ ℝ)‖ := by
  obtain ⟨F, hF⟩ := step_bound hK hφ hM h0 hε
  let R : (H →ᵇ ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun f x => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hR : ∀ f, ‖R f‖ ≤ ‖f‖ := fun f =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun x => bcf_abs_le f x
  let J : (H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ) × (F → ℝ) := LinearMap.id.prod R
  let P : ((H →ᵇ ℝ) × (F → ℝ)) →ₗ.[ℝ] ℝ :=
    { domain := K.map J
      toFun := φ ∘ₗ LinearMap.codRestrict K (LinearMap.fst ℝ _ _ ∘ₗ (K.map J).subtype) (by
        rintro ⟨_, f, hf, rfl⟩; exact hf) }
  let N : (H →ᵇ ℝ) × (F → ℝ) → ℝ := fun p => M * ‖p.2‖ + ε * ‖p.1‖
  obtain ⟨G, hG, hGN⟩ := exists_extension_of_le_sublinear P N
    (fun c hc x => by simp only [N, Prod.smul_fst, Prod.smul_snd, norm_smul,
      Real.norm_of_nonneg hc.le]; ring)
    (fun x y => by
      have h1 := mul_le_mul_of_nonneg_left (norm_add_le x.2 y.2) h0
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le x.1 y.1) hε.le
      simp only [N, Prod.fst_add, Prod.snd_add]; linarith)
    (by
      rintro ⟨_, f, hf, rfl⟩
      exact hF ⟨f, hf⟩ ‖R f‖ (norm_nonneg _) fun h hh => norm_le_pi_norm (R f) ⟨h, hh⟩)
  have hGa : ∀ x, |G x| ≤ N x := fun x => abs_le'.2 ⟨hGN x, by
    have := hGN (-x); simpa [N] using this⟩
  let ν : (H →ᵇ ℝ) →ₗ[ℝ] ℝ := (G ∘ₗ LinearMap.inr ℝ _ _) ∘ₗ R
  refine ⟨ν, ?_, fun f => ?_, fun f => ?_⟩
  · intro ι 𝓤 f B _ hf
    have h1 : Continuous (G ∘ₗ LinearMap.inr ℝ (H →ᵇ ℝ) (F → ℝ)) :=
      LinearMap.continuous_of_finiteDimensional _
    have h2 : Tendsto (fun i => R (f i)) 𝓤 (𝓝 0) := tendsto_pi_nhds.2 fun x => hf x
    have h3 := (h1.tendsto 0).comp h2
    rw [map_zero] at h3
    exact h3
  · refine (hGa _).trans ?_
    simpa [N] using mul_le_mul_of_nonneg_left (hR f) h0
  · have h1 : φ f = G (J f) := (hG ⟨J f, Submodule.mem_map_of_mem f.2⟩).symm
    have h2 : φ f - ν f = G ((f : H →ᵇ ℝ), 0) := by
      rw [h1]; show G (J f) - G (0, R f) = _
      rw [← map_sub]; congr 1; ext <;> simp [J]
    rw [h2]; refine (hGa _).trans (by simp [N])

open Classical in
private noncomputable def nu (φ : K →ₗ[ℝ] ℝ) (M ε : ℝ) : (H →ᵇ ℝ) →ₗ[ℝ] ℝ :=
  if h : ∃ ν : (H →ᵇ ℝ) →ₗ[ℝ] ℝ, PCfull ν ∧ (∀ f, |ν f| ≤ M * ‖f‖) ∧
      ∀ f : K, |φ f - ν f| ≤ ε * ‖(f : H →ᵇ ℝ)‖ then h.choose else 0

private noncomputable def bd (M : ℝ) : ℕ → ℝ
  | 0 => M
  | k + 1 => (1 / 2) / 2 ^ k

private noncomputable def ph (φ : K →ₗ[ℝ] ℝ) (M : ℝ) : ℕ → (K →ₗ[ℝ] ℝ)
  | 0 => φ
  | k + 1 => ph φ M k - (nu (ph φ M k) (bd M k) (bd M (k + 1))).domRestrict K

/-- The extension theorem. -/
theorem exists_extension (hK : PClosed K) {φ : K →ₗ[ℝ] ℝ} (hφ : PC φ) {M : ℝ}
    (hM : ∀ f : K, |φ f| ≤ M * ‖(f : H →ᵇ ℝ)‖) (h0 : 0 ≤ M) :
    ∃ Ψ : (H →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f : K, Ψ f = φ f) ∧ PCfull Ψ ∧ ∀ f, |Ψ f| ≤ (M + 1) * ‖f‖ := by
  have hb0 : ∀ k, 0 ≤ bd M k := fun k => by cases k <;> simp only [bd] <;> positivity
  have hb1 : ∀ k, 0 < bd M (k + 1) := fun k => by simp only [bd]; positivity
  let ν : ℕ → (H →ᵇ ℝ) →ₗ[ℝ] ℝ := fun k => nu (ph φ M k) (bd M k) (bd M (k + 1))
  have main : ∀ k, PC (ph φ M k) ∧ ∀ f : K, |ph φ M k f| ≤ bd M k * ‖(f : H →ᵇ ℝ)‖ := by
    intro k
    induction k with
    | zero => exact ⟨hφ, hM⟩
    | succ k ih =>
      have hex := step hK ih.1 ih.2 (hb0 k) (hb1 k)
      have hsp : nu (ph φ M k) (bd M k) (bd M (k + 1)) = hex.choose := dite_eq_left hex
      have hs := hex.choose_spec
      rw [← hsp] at hs
      refine ⟨fun ι 𝓤 f B hB hf => ?_, fun f => hs.2.2 f⟩
      have h1 := (ih.1 ι 𝓤 f B hB hf).sub (hs.1 ι 𝓤 (fun i => f i) B hB hf)
      simpa [ph] using h1
  have hν : ∀ k, PCfull (ν k) ∧ ∀ f, |ν k f| ≤ bd M k * ‖f‖ := by
    intro k
    have hex := step hK (main k).1 (main k).2 (hb0 k) (hb1 k)
    have hsp : ν k = hex.choose := dite_eq_left hex
    rw [hsp]; exact ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩
  have hbs : HasSum (bd M) (M + 1) := by
    have h1 : HasSum (fun k => bd M (k + 1)) 1 := hasSum_geometric_two' 1
    have := (hasSum_nat_add_iff (f := bd M) 1).1 h1
    simpa [bd, add_comm] using this
  have hsum : ∀ f, Summable fun k => ν k f := fun f =>
    (hbs.summable.mul_right ‖f‖).of_norm_bounded fun k => (hν k).2 f
  have hph : ∀ n, ∀ f : K, ph φ M n f = φ f - ∑ k ∈ Finset.range n, ν k f := by
    intro n f
    induction n with
    | zero => simp [ph]
    | succ n ih => rw [Finset.sum_range_succ, ← sub_sub, ← ih]; rfl
  refine ⟨{ toFun := fun f => ∑' k, ν k f
            map_add' := fun f g => by
              simp only [map_add]; exact (hsum f).tsum_add (hsum g)
            map_smul' := fun c f => by
              simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact tsum_mul_left },
    fun f => ?_, ?_, fun f => ?_⟩
  · have h1 := (hsum f).hasSum.tendsto_sum_nat
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun n => ph φ M n f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (main n).2 f) ?_
      simpa using hbs.summable.tendsto_atTop_zero.mul_const ‖(f : H →ᵇ ℝ)‖
    have h3 := h2.const_sub (φ f)
    simp only [hph, sub_sub_cancel, sub_zero] at h3
    exact h3
  · intro ι 𝓤 f B hB hf
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := (𝓤 : Filter ι))
      (f := fun i k => ν k (f i)) (g := fun _ => (0 : ℝ)) (bound := fun k => bd M k * B)
      (hbs.summable.mul_right B) (fun k => (hν k).1 ι 𝓤 f B hB hf)
      (Eventually.of_forall fun i k => ((hν k).2 (f i)).trans
        (mul_le_mul_of_nonneg_left (hB i) (hb0 k)))
    simpa using h1
  · refine tsum_of_norm_bounded (f := fun k => ν k f) (hbs.mul_right ‖f‖) fun k => (hν k).2 f

end PeriodicDecompositionAbelianGroups
