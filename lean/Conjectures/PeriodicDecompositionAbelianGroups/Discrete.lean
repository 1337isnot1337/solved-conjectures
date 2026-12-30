import Conjectures.PeriodicDecompositionAbelianGroups.Extension
import Conjectures.PeriodicDecompositionAbelianGroups.Mean
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Lemma 9: decompositions on discrete groups

For steps `a₁, …, aₙ` in a discrete abelian group there are bounded linear decomposition maps that
are continuous for pointwise convergence on bounded sets.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace PeriodicDecompositionAbelianGroups

universe u

section

variable {H : Type u} [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]

/-- The space of all bounded functions with `Δ_{a₁} ⋯ Δ_{aₙ} f = 0`. -/
def kerDiffs {n : ℕ} (a : Fin n → H) : Submodule ℝ (H →ᵇ ℝ) where
  carrier := {f | diffs (List.ofFn a) (f : H → ℝ) = 0}
  zero_mem' := diffs_zero _
  add_mem' := fun {f g} hf hg => by
    have : diffs (List.ofFn a) ((f : H → ℝ) + g) = 0 := by rw [diffs_add, hf, hg, add_zero]
    exact this
  smul_mem' := fun c f hf => by
    have : diffs (List.ofFn a) (c • (f : H → ℝ)) = 0 := by rw [diffs_smul, hf, smul_zero]
    exact this

omit [DiscreteTopology H] in
lemma mem_kerDiffs {n : ℕ} {a : Fin n → H} {f : H →ᵇ ℝ} :
    f ∈ kerDiffs a ↔ diffs (List.ofFn a) (f : H → ℝ) = 0 := Iff.rfl

omit [TopologicalSpace H] [DiscreteTopology H] in
lemma tendsto_diffs {ι : Type*} {𝓕 : Filter ι} (l : List H) {f : ι → H → ℝ} {g : H → ℝ}
    (h : ∀ x, Tendsto (fun i => f i x) 𝓕 (𝓝 (g x))) (x : H) :
    Tendsto (fun i => diffs l (f i) x) 𝓕 (𝓝 (diffs l g x)) := by
  induction l generalizing x with
  | nil => exact h x
  | cons b l ih => exact (ih (x + b)).sub (ih x)

omit [DiscreteTopology H] in
lemma pclosed_kerDiffs {n : ℕ} (a : Fin n → H) : PClosed (kerDiffs a) := by
  intro ι 𝓤 f g hf hg
  refine funext fun x => tendsto_nhds_unique (tendsto_diffs (List.ofFn a) hg x) ?_
  refine tendsto_const_nhds.congr fun i => ?_
  exact (congrFun (hf i) x).symm

/-- Evaluation at a point. -/
def evalL (x : H) : (H →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The conclusion of Lemma 9. -/
structure DecMaps {n : ℕ} (a : Fin n → H) (Λ : Fin n → kerDiffs a →ₗ[ℝ] (H →ᵇ ℝ)) (C : ℝ) :
    Prop where
  nonneg : 0 ≤ C
  bound : ∀ j (f : kerDiffs a), ‖Λ j f‖ ≤ C * ‖(f : H →ᵇ ℝ)‖
  per : ∀ j f, Per (a j) (Λ j f)
  sum : ∀ f : kerDiffs a, (f : H →ᵇ ℝ) = ∑ j, Λ j f
  cont : ∀ j x, PC (evalL x ∘ₗ Λ j)

variable (b : H)

instance discreteTopology_quotient (L : AddSubgroup H) : DiscreteTopology (H ⧸ L) :=
  QuotientAddGroup.discreteTopology (isOpen_discrete _)

/-- The mean over the translations by `b` as a function on `H / ℤ b`. -/
noncomputable def avQ : (H →ᵇ ℝ) →ₗ[ℝ] ((H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) where
  toFun f := mkD (fun q => av b f q.out) ‖f‖ fun q => av_abs_le b (bcf_abs_le f) _
  map_add' f g := by
    ext q
    exact congrFun (av_add b (BC.of_bcf f).2 (BC.of_bcf g).2) q.out
  map_smul' c f := by
    ext q
    exact congrFun (av_smul b c (BC.of_bcf f).2) q.out

/-- The pullback of functions from `H / ℤ b`. -/
def pull : ((H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ) where
  toFun f := f.compContinuous ⟨QuotientAddGroup.mk, continuous_of_discreteTopology⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pull_apply (f : (H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) (x : H) :
    pull b f x = f (QuotientAddGroup.mk x) := rfl

lemma norm_pull_le (f : (H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) : ‖pull b f‖ ≤ ‖f‖ :=
  bcf_norm_le (norm_nonneg _) fun _ => bcf_abs_le f _

lemma norm_avQ_le (f : H →ᵇ ℝ) : ‖avQ b f‖ ≤ ‖f‖ :=
  bcf_norm_le (norm_nonneg _) fun q => av_abs_le b (bcf_abs_le f) q.out

lemma pull_avQ (f : H →ᵇ ℝ) : (pull b (avQ b f) : H → ℝ) = av b f := by
  funext x
  let q : H ⧸ AddSubgroup.zmultiples b := QuotientAddGroup.mk x
  have h1 : (QuotientAddGroup.mk q.out : H ⧸ AddSubgroup.zmultiples b) = QuotientAddGroup.mk x :=
    QuotientAddGroup.out_eq' q
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
  show av b f q.out = av b f x
  have := (av_per b (BC.of_bcf f).2).zsmul k q.out
  rw [← this, hk]; congr 1; abel

lemma per_pull (f : (H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) : Per b (pull b f) := fun x => by
  simp only [pull_apply]; congr 1
  rw [QuotientAddGroup.eq]; simp

lemma diffs_pull {n : ℕ} (a : Fin n → H) (f : (H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) :
    diffs (List.ofFn a) (pull b f : H → ℝ) =
      diffs (List.ofFn fun j => (QuotientAddGroup.mk (a j) : H ⧸ AddSubgroup.zmultiples b)) f ∘
        QuotientAddGroup.mk := by
  have := diffs_comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples b)) (List.ofFn a) f
  rw [List.map_ofFn] at this
  exact this

lemma pull_mem_iff {n : ℕ} (a : Fin n → H) (f : (H ⧸ AddSubgroup.zmultiples b) →ᵇ ℝ) :
    pull b f ∈ kerDiffs a ↔
      f ∈ kerDiffs fun j => (QuotientAddGroup.mk (a j) : H ⧸ AddSubgroup.zmultiples b) := by
  rw [mem_kerDiffs, mem_kerDiffs, diffs_pull]
  constructor
  · intro h; funext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact congrFun h x
  · intro h; rw [h]; rfl

end

/-- The projection `ρ` of the proof: a pointwise continuous linear projection of the bounded functions
onto the space `kerDiffs a`, built from the maps of Lemma 9. -/
lemma exists_projection {H : Type u} [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    {n : ℕ} {a : Fin n → H} {Λ : Fin n → kerDiffs a →ₗ[ℝ] (H →ᵇ ℝ)} {C : ℝ} (h : DecMaps a Λ C) :
    ∃ (ρ : (H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ)) (D : ℝ), 0 ≤ D ∧ (∀ f, ‖ρ f‖ ≤ D * ‖f‖) ∧
      (∀ f, ρ f ∈ kerDiffs a) ∧ (∀ f ∈ kerDiffs a, ρ f = f) ∧
      ∀ x, PCfull (evalL x ∘ₗ ρ) := by
  classical
  have hφ : ∀ j x (f : kerDiffs a), |(evalL x ∘ₗ Λ j) f| ≤ C * ‖(f : H →ᵇ ℝ)‖ := fun j x f =>
    (bcf_abs_le _ x).trans (h.bound j f)
  have hex : ∀ φ : kerDiffs a →ₗ[ℝ] ℝ, ∃ Ψ : (H →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (PC φ ∧ ∀ f, |φ f| ≤ C * ‖(f : H →ᵇ ℝ)‖) →
      (∀ f : kerDiffs a, Ψ f = φ f) ∧ PCfull Ψ ∧ ∀ f, |Ψ f| ≤ (C + 1) * ‖f‖ := by
    intro φ
    by_cases hc : PC φ ∧ ∀ f, |φ f| ≤ C * ‖(f : H →ᵇ ℝ)‖
    · obtain ⟨Ψ, hΨ⟩ := exists_extension (pclosed_kerDiffs a) hc.1 hc.2 h.nonneg
      exact ⟨Ψ, fun _ => hΨ⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose E hE using hex
  let Ψ : Fin n → H → (H →ᵇ ℝ) →ₗ[ℝ] ℝ := fun j x => E (evalL x ∘ₗ Λ j)
  have hΨ : ∀ j x, (∀ f : kerDiffs a, Ψ j x f = Λ j f x) ∧ PCfull (Ψ j x) ∧
      ∀ f, |Ψ j x f| ≤ (C + 1) * ‖f‖ := fun j x => hE _ ⟨h.cont j x, hφ j x⟩
  have hΨp : ∀ j x, Ψ j (x + a j) = Ψ j x := fun j x => by
    have : evalL (x + a j) ∘ₗ Λ j = evalL x ∘ₗ Λ j := by
      ext f; exact h.per j f x
    simp only [Ψ, this]
  have hC := h.nonneg
  let R : Fin n → (H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ) := fun j =>
    { toFun := fun f => mkD (fun x => Ψ j x f) ((C + 1) * ‖f‖) fun x => (hΨ j x).2.2 f
      map_add' := fun f g => by ext x; exact map_add (Ψ j x) f g
      map_smul' := fun c f => by ext x; exact map_smul (Ψ j x) c f }
  have hR : ∀ j x f, R j f x = Ψ j x f := fun _ _ _ => rfl
  have hsum : ∀ f x, (∑ j, R j) f x = ∑ j, Ψ j x f := fun f x => by
    rw [LinearMap.sum_apply]; simp [hR]
  refine ⟨∑ j, R j, n * (C + 1), by positivity, fun f => ?_, fun f => ?_, fun f hf => ?_,
    fun x ι 𝓤 f B hB hf => ?_⟩
  · refine bcf_norm_le (by positivity) fun x => ?_
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => (hΨ j x).2.2 f).trans ?_)
    simp [mul_assoc]
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine diffs_eq_zero_of_per (a := a j) (List.mem_ofFn.2 ⟨j, rfl⟩) fun x => ?_
    rw [hR, hR, hΨp]
  · ext x
    rw [hsum]
    have h1 := congrArg (fun F : H →ᵇ ℝ => F x) (h.sum ⟨f, hf⟩)
    simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => (hΨ j x).1 ⟨f, hf⟩
  · have h1 := tendsto_finsetSum Finset.univ fun j _ => (hΨ j x).2.1 ι 𝓤 f B hB hf
    rw [Finset.sum_const_zero] at h1
    refine h1.congr fun i => ?_
    exact (hsum (f i) x).symm

/-- **Lemma 9.** For `a₁, …, aₙ` in a discrete abelian group `H` there are bounded linear maps `Λⱼ`
on the space of bounded solutions of `Δ_{a₁} ⋯ Δ_{aₙ} f = 0` with `Δ_{aⱼ} Λⱼ f = 0` and
`f = Λ₁ f + ⋯ + Λₙ f` that are continuous on bounded sets for pointwise convergence. -/
theorem lemma9 (n : ℕ) : ∀ (H : Type u) [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    (a : Fin n → H), ∃ Λ C, DecMaps a Λ C := by
  induction n with
  | zero =>
    intro H _ _ _ a
    refine ⟨fun j => j.elim0, 0, le_rfl, fun j => j.elim0, fun j => j.elim0, fun f => ?_,
      fun j => j.elim0⟩
    have : ((f : H →ᵇ ℝ) : H → ℝ) = 0 := f.2
    ext x; simpa using congrFun this x
  | succ n ih =>
    intro H _ _ _ a
    let b := a 0
    let t : Fin n → H := fun j => a j.succ
    have hker : ∀ f : H → ℝ, diffs (List.ofFn a) f = diffs (b :: List.ofFn t) f := fun f => by
      rw [List.ofFn_succ]
    obtain ⟨Λ', C', hΛ'⟩ := ih (H ⧸ AddSubgroup.zmultiples b) fun j => QuotientAddGroup.mk (t j)
    obtain ⟨ρ, D, hD, hρb, hρm, hρi, hρc⟩ := exists_projection hΛ'
    obtain ⟨Λm, Cm, hΛm⟩ := ih H t
    -- the component with period `b`
    let L0 : (H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ) := pull b ∘ₗ (LinearMap.id - ρ) ∘ₗ avQ b
    have hL0 : ∀ f, L0 f = pull b (avQ b f) - pull b (ρ (avQ b f)) := fun f => by
      simp [L0]
    have hL0b : ∀ f, ‖L0 f‖ ≤ (1 + D) * ‖f‖ := fun f => by
      rw [hL0]
      have h1 := (norm_pull_le b (avQ b f)).trans (norm_avQ_le b f)
      have h2 := (norm_pull_le b (ρ (avQ b f))).trans ((hρb _).trans
        (mul_le_mul_of_nonneg_left (norm_avQ_le b f) hD))
      have := norm_sub_le (pull b (avQ b f)) (pull b (ρ (avQ b f)))
      linarith
    have hrest : ∀ f ∈ kerDiffs a, f - pull b (avQ b f) ∈ kerDiffs t := fun f hf => by
      have h1 : diffs (b :: List.ofFn t) (f : H → ℝ) = 0 := by rw [← hker]; exact hf
      have h2 := diffs_sub_av (BC.of_bcf f).2 h1
      rw [mem_kerDiffs, BoundedContinuousFunction.coe_sub, pull_avQ]; exact h2
    have hrest' : ∀ f : kerDiffs a, ((LinearMap.id - L0) ∘ₗ (kerDiffs a).subtype) f ∈
        kerDiffs t := fun f => by
      have h1 := Submodule.add_mem _ (hrest f f.2) ((pull_mem_iff b t _).2 (hρm (avQ b f)))
      have h2 : ((LinearMap.id - L0) ∘ₗ (kerDiffs a).subtype) f =
          (f : H →ᵇ ℝ) - pull b (avQ b f) + pull b (ρ (avQ b f)) := by
        show (f : H →ᵇ ℝ) - L0 f = _
        rw [hL0]; abel
      rw [h2]; exact h1
    let R : kerDiffs a →ₗ[ℝ] kerDiffs t :=
      LinearMap.codRestrict _ ((LinearMap.id - L0) ∘ₗ (kerDiffs a).subtype) hrest'
    have hR : ∀ f : kerDiffs a, (R f : H →ᵇ ℝ) = (f : H →ᵇ ℝ) - L0 f := fun f => rfl
    have hRb : ∀ f, ‖(R f : H →ᵇ ℝ)‖ ≤ (2 + D) * ‖(f : H →ᵇ ℝ)‖ := fun f => by
      rw [hR]
      have := (norm_sub_le (f : H →ᵇ ℝ) (L0 f)).trans (add_le_add le_rfl (hL0b f))
      linarith
    -- continuity of the component with period `b`
    have hL0c : ∀ x, PC (evalL x ∘ₗ L0 ∘ₗ (kerDiffs a).subtype) := by
      intro x ι 𝓤 f B hB hf
      obtain ⟨g, hg⟩ := exists_limit 𝓤 (f := fun i => avQ b (f i)) (B := B)
        fun i => (norm_avQ_le b _).trans (hB i)
      have hgm : g ∈ kerDiffs fun j => (QuotientAddGroup.mk (t j) : H ⧸ AddSubgroup.zmultiples b) := by
        rw [← pull_mem_iff, ← neg_mem_iff]
        refine pclosed_kerDiffs t ι 𝓤 (fun i => (f i : H →ᵇ ℝ) - pull b (avQ b (f i))) _
          (fun i => hrest _ (f i).2) fun h => ?_
        simpa using (hf h).sub (hg (QuotientAddGroup.mk h))
      have h1 := hρc (QuotientAddGroup.mk x) ι 𝓤 (fun i => avQ b (f i) - g) (B + ‖g‖)
        (fun i => (norm_sub_le _ _).trans (add_le_add ((norm_avQ_le b _).trans (hB i)) le_rfl))
        (fun h => by simpa using (hg h).sub_const (g h))
      have h2 := ((hg (QuotientAddGroup.mk x)).sub_const (g (QuotientAddGroup.mk x))).sub h1
      rw [sub_self, sub_zero] at h2
      refine h2.congr fun i => ?_
      show avQ b (f i) (QuotientAddGroup.mk x) - g (QuotientAddGroup.mk x)
        - (ρ (avQ b (f i) - g)) (QuotientAddGroup.mk x) = L0 (f i) x
      rw [hL0, map_sub, hρi g hgm]
      simp
    refine ⟨Fin.cons (L0 ∘ₗ (kerDiffs a).subtype) fun j => Λm j ∘ₗ R, 1 + D + Cm * (2 + D),
      ?_, ?_, ?_, ?_, ?_⟩
    · have := hΛm.nonneg; positivity
    · have h0 := hΛm.nonneg
      refine fun j => Fin.cases (fun f => ?_) (fun j f => ?_) j
      · refine (hL0b f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have : 0 ≤ Cm * (2 + D) := by positivity
        linarith
      · refine ((hΛm.bound j (R f)).trans (mul_le_mul_of_nonneg_left (hRb f) h0)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · refine fun j => Fin.cases (fun f => ?_) (fun j f => hΛm.per j (R f)) j
      show Per b (L0 f)
      rw [hL0]; exact (per_pull b _).sub (per_pull b _)
    · intro f
      rw [Fin.sum_univ_succ]
      have := hΛm.sum (R f)
      rw [hR] at this
      simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply] at this ⊢
      rw [← this]
      show (f : H →ᵇ ℝ) = L0 f + (f - L0 f)
      abel
    · refine fun j => Fin.cases (fun x => hL0c x) (fun j x => ?_) j
      intro ι 𝓤 f B hB hf
      refine hΛm.cont j x ι 𝓤 (fun i => R (f i)) ((2 + D) * B)
        (fun i => (hRb _).trans (mul_le_mul_of_nonneg_left (hB i) (by linarith))) fun h => ?_
      have := (hf h).sub (hL0c h ι 𝓤 f B hB hf)
      rw [sub_zero] at this
      exact this

end PeriodicDecompositionAbelianGroups
