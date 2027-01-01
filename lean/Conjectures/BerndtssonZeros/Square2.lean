import Conjectures.BerndtssonZeros.Power
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Duality on the unit square

The space `C₀` of the continuous functions on `[0,1]²` that vanish for `xy = 0`, and `L²([0,1]²)`.
-/

open MeasureTheory Set Filter Topology unitInterval
open scoped ENNReal InnerProductSpace

namespace BerndtssonZeros

/-- The monomial `xᵖ y^q` on the unit square. -/
noncomputable def mono (p q : ℕ) : C(I × I, ℂ) :=
  ⟨fun x => ((x.1 : ℝ) : ℂ) ^ p * ((x.2 : ℝ) : ℂ) ^ q, by fun_prop⟩

lemma mono_eq_mn {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : mono p q = mn p q := by
  ext x
  rw [mn_apply (by simpa using (by omega : 0 < p)) (by simpa using (by omega : 0 < q)), Complex.cpow_natCast, Complex.cpow_natCast]
  rfl

/-- The continuous functions on the unit square that vanish for `xy = 0`. -/
def C₀ : Submodule ℂ C(I × I, ℂ) where
  carrier := {f | ∀ x : I × I, (x.1 : ℝ) * (x.2 : ℝ) = 0 → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg x hx => by
    rw [ContinuousMap.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' := fun c f hf x hx => by rw [ContinuousMap.smul_apply, hf x hx, smul_zero]

lemma isClosed_C₀ : IsClosed (C₀ : Set C(I × I, ℂ)) := by
  have : (C₀ : Set C(I × I, ℂ)) =
      ⋂ x : I × I, ⋂ _ : (x.1 : ℝ) * (x.2 : ℝ) = 0, {f | f x = 0} := by
    ext f; simp [C₀]
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (ContinuousEvalConst.continuous_eval_const x) continuous_const

lemma mn_mem_C₀ {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : mn z w ∈ C₀ := by
  intro x hx
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  rw [mn_apply hz hw]
  rcases mul_eq_zero.1 hx with h | h
  · rw [h, Complex.ofReal_zero, Complex.zero_cpow hz0, zero_mul]
  · rw [h, Complex.ofReal_zero, Complex.zero_cpow hw0, mul_zero]

/-- The polynomials are dense, by the Stone–Weierstrass theorem. -/
lemma dense_mono (L : C(I × I, ℂ) →L[ℂ] ℂ) (h : ∀ p q, L (mono p q) = 0) : L = 0 := by
  set s : Set C(I × I, ℂ) := {mono 1 0, mono 0 1} with hs
  have hstar : star s = s := by
    have e : ∀ p q, star (mono p q) = mono p q := fun p q => by
      ext x; simp [mono]
    rw [hs, ← Set.image_star, Set.image_pair, e, e]
  set A : StarSubalgebra ℂ C(I × I, ℂ) := StarAlgebra.adjoin ℂ s with hA
  have hsub : s ⊆ A := StarAlgebra.subset_adjoin ℂ s
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A (by
    intro x y hxy
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      refine ⟨_, ⟨mono 0 1, hsub (by simp [hs]), rfl⟩, ?_⟩
      simpa [mono, Subtype.ext_iff] using h2
    · refine ⟨_, ⟨mono 1 0, hsub (by simp [hs]), rfl⟩, ?_⟩
      simpa [mono, Subtype.ext_iff] using h1)
  have hker : ∀ f ∈ A, L f = 0 := by
    intro f hf
    have h1 : f ∈ Algebra.adjoin ℂ s := by
      have : f ∈ (StarAlgebra.adjoin ℂ s).toSubalgebra := hf
      rwa [StarAlgebra.adjoin_toSubalgebra, hstar, Set.union_self] at this
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h1
    refine Submodule.span_induction (fun g hg => ?_) (map_zero L)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [map_smul, ha, smul_zero]) h1
    obtain ⟨p, q, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hg
    have : mono 1 0 ^ p * mono 0 1 ^ q = mono p q := by ext x; simp [mono]
    rw [this]; exact h p q
  ext f
  have hf : f ∈ A.topologicalClosure := by rw [htop]; trivial
  have hcl : IsClosed {g | L g = 0} := isClosed_eq L.continuous continuous_const
  exact closure_minimal (fun g hg => hker g hg) hcl hf

/-- Multiplication by a continuous function. -/
noncomputable def mulL (g : C(I × I, ℂ)) : C(I × I, ℂ) →L[ℂ] C(I × I, ℂ) :=
  ContinuousLinearMap.mul ℂ C(I × I, ℂ) g

/-- A functional that vanishes on the monomials `xᵖ y^q`, `p, q ≥ 1`, vanishes on `C₀`. -/
theorem vanish_C₀ (L : C(I × I, ℂ) →L[ℂ] ℂ) (h : ∀ p q, 1 ≤ p → 1 ≤ q → L (mono p q) = 0) :
    ∀ f ∈ C₀, L f = 0 := by
  have h1 : L ∘L mulL (mono 1 1) = 0 := dense_mono _ fun p q => by
    have : mono 1 1 * mono p q = mono (p + 1) (q + 1) := by ext x; simp [mono]; ring
    change L (mono 1 1 * mono p q) = 0
    rw [this]; exact h _ _ (by omega) (by omega)
  set J : Ideal C(I × I, ℂ) := Ideal.span {mono 1 1} with hJ
  have hLJ : ∀ f ∈ J, L f = 0 := fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [mul_comm]
    exact DFunLike.congr_fun h1 g
  intro f hf
  have h2 : f ∈ J.closure := by
    rw [← ContinuousMap.idealOfSet_ofIdeal_eq_closure, ContinuousMap.mem_idealOfSet]
    intro x hx
    refine hf x ?_
    have h3 := ContinuousMap.notMem_setOfIdeal.1 hx (Ideal.subset_span (mem_singleton _))
    have h4 : (((x.1 : ℝ) * (x.2 : ℝ) : ℝ) : ℂ) = 0 := by simpa [mono] using h3
    exact_mod_cast h4
  exact closure_minimal (fun g hg => hLJ g hg) (isClosed_eq L.continuous continuous_const) h2

/-- Density by duality. -/
lemma mem_closure_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Submodule ℂ E)
    (x : E) (h : ∀ L : E →L[ℂ] ℂ, (∀ y ∈ p, L y = 0) → L x = 0) : x ∈ p.topologicalClosure := by
  by_contra hx
  set P := p.topologicalClosure with hP
  have : IsClosed (P : Set E) := p.isClosed_topologicalClosure
  have hne : ‖(Submodule.Quotient.mk x : E ⧸ P)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ _ hne
  have h1 := h (g ∘L P.mkQL) fun y hy => by
    change g (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero P).2 (p.le_topologicalClosure hy), map_zero]
  change g (Submodule.Quotient.mk x) = 0 at h1
  rw [h1] at hg
  exact hne (Complex.ofReal_eq_zero.1 hg.symm)

/-- The embedding of the continuous functions in `L²([0,1]²)`. -/
noncomputable def toL2 : C(I × I, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (I × I)) :=
  ContinuousMap.toLp 2 volume ℂ

/-- `C₀` is dense in `L²`. -/
lemma dense_C₀ (g : Lp ℂ 2 (volume : Measure (I × I))) (h : ∀ f ∈ C₀, ⟪g, toL2 f⟫_ℂ = 0) : g = 0 := by
  have hb : ∀ x : I × I, ‖mono 1 1 x‖ ≤ 1 := fun x => by
    have h1 : mono 1 1 x = (((x.1 : ℝ) * (x.2 : ℝ) : ℝ) : ℂ) := by simp [mono]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg x.1.2.1 x.2.2.1)]
    exact (mul_le_of_le_one_left x.2.2.1 x.1.2.2).trans x.2.2.2
  have hG : MemLp (fun x => mono 1 1 x * g x) 2 (volume : Measure (I × I)) := by
    refine (Lp.memLp g).mono ((mono 1 1).continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have hinner : ∀ φ : C(I × I, ℂ), ⟪hG.toLp _, toL2 φ⟫_ℂ = 0 := fun φ => by
    rw [← h (mono 1 1 * φ) (fun x hx => by
      have h1 : mono 1 1 x = (((x.1 : ℝ) * (x.2 : ℝ) : ℝ) : ℂ) := by simp [mono]
      rw [ContinuousMap.mul_apply, h1, hx, Complex.ofReal_zero, zero_mul]), L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume φ,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (mono 1 1 * φ)] with x h1 h2 h3
    change ⟪(hG.toLp _ : I × I → ℂ) x, (ContinuousMap.toLp 2 volume ℂ φ : I × I → ℂ) x⟫_ℂ =
      ⟪g x, (ContinuousMap.toLp 2 volume ℂ (mono 1 1 * φ) : I × I → ℂ) x⟫_ℂ
    have h4 : (starRingEnd ℂ) (mono 1 1 x) = mono 1 1 x := by simp [mono]
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, h4, ContinuousMap.mul_apply]
    ring
  have hG0 : hG.toLp _ = 0 := by
    have hd : DenseRange (toL2) := ContinuousMap.toLp_denseRange ℂ volume ℂ (by norm_num)
    have h1 : ⟪hG.toLp _, hG.toLp _⟫_ℂ = 0 := by
      refine hd.induction_on (p := fun v => ⟪hG.toLp _, v⟫_ℂ = 0) _
        (isClosed_eq (by fun_prop) continuous_const) hinner
    exact inner_self_eq_zero.1 h1
  have n1 : ∀ᵐ x : I × I, x.1 ≠ 0 := by
    have : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
    exact this.quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 (measure_singleton (0 : I)) : ∀ᵐ x : I, x ≠ 0)
  have n2 : ∀ᵐ x : I × I, x.2 ≠ 0 := by
    have : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
    exact this.quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 (measure_singleton (0 : I)) : ∀ᵐ x : I, x ≠ 0)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h5 : (hG.toLp _ : I × I → ℂ) =ᵐ[volume] 0 := by rw [hG0]; exact Lp.coeFn_zero _ _ _
  filter_upwards [h5, hG.coeFn_toLp, n1, n2] with x h1 h2 h3 h4
  rw [h2] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  have a1 : (x.1 : ℝ) ≠ 0 := fun h' => h3 (Subtype.ext h')
  have a2 : (x.2 : ℝ) ≠ 0 := fun h' => h4 (Subtype.ext h')
  simp [mono, a1, a2]

end BerndtssonZeros
