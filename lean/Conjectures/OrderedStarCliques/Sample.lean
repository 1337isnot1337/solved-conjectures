import Conjectures.OrderedStarCliques.Exact
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Sampling a layer system

Independent uniform vertices of a finite system give a random infinite array. Its law is invariant
under injective reindexing. Sampling is with replacement; repeated vertices give empty palettes.
-/

namespace OrderedStarCliques

open Finset MeasureTheory

/-- Arrays: is color `c` present on the pair `x y`? -/
abbrev Om (κ : Type*) := ℕ → ℕ → κ → Bool

variable {κ : Type*} [Fintype κ]

/-- The palettes of an array. -/
def arr (ω : Om κ) (x y : ℕ) : Finset κ := univ.filter fun c => ω x y c = true

theorem mem_arr {ω : Om κ} {x y : ℕ} {c : κ} : c ∈ arr ω x y ↔ ω x y c = true := by simp [arr]

/-- Reindexing. -/
def shift (σ : ℕ → ℕ) (ω : Om κ) : Om κ := fun x y => ω (σ x) (σ y)

omit [Fintype κ] in
theorem continuous_shift (σ : ℕ → ℕ) : Continuous (shift (κ := κ) σ) := by
  unfold shift; fun_prop

omit [Fintype κ] in
theorem shift_iterate (σ : ℕ → ℕ) (n : ℕ) (ω : Om κ) :
    (shift σ)^[n] ω = shift (σ^[n]) ω := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext x y
    simp only [shift, ← Function.iterate_succ_apply' σ]

omit [Fintype κ] in
instance [Finite κ] : BorelSpace (Om κ) := by
  have : BorelSpace (ℕ → κ → Bool) := inferInstance
  exact Pi.borelSpace

section reindex
variable {V : Type*} [MeasurableSpace V] (P : Measure V) [IsProbabilityMeasure P]

theorem measurable_comp {α β : Type*} (e : α → β) : Measurable fun φ : β → V => φ ∘ e :=
  .of_eval fun a => measurable_pi_apply (e a)

theorem map_comp_infinitePi {α β : Type*} {e : α → β} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : β => P).map (fun φ => φ ∘ e) = Measure.infinitePi fun _ : α => P := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm := measurable_comp (V := V) e
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have : (fun φ : β → V => φ ∘ e) ⁻¹' (Set.pi s t) =
      Set.pi (s.image e : Finset β) (fun b => ⋂ a ∈ s.filter (fun a => e a = b), t a) := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Function.comp, mem_image, Set.mem_iInter,
      mem_filter]
    constructor
    · rintro h _ ⟨a, _, rfl⟩ b ⟨hb, hab⟩; rw [← hab]; exact h b hb
    · intro h a ha; exact h (e a) ⟨a, ha, rfl⟩ a ⟨ha, rfl⟩
  rw [this, Measure.infinitePi_pi _ (fun b _ => Finset.measurableSet_biInter _ fun a _ => ht a),
    prod_image he.injOn]
  refine prod_congr rfl fun a ha => ?_
  congr 1
  ext v
  simp only [Set.mem_iInter, mem_filter]
  constructor
  · intro h; exact h a ⟨ha, rfl⟩
  · rintro h b ⟨_, hb⟩; rw [he hb]; exact h

end reindex

variable {N : ℕ} [NeZero N]

/-- The uniform probability on `Fin N`. -/
noncomputable def unif (N : ℕ) [NeZero N] : Measure (Fin N) :=
  Measure.uniformOfFinset univ

instance : IsProbabilityMeasure (unif N) := ⟨by
  have h0 : (N : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [unif, Measure.uniformOfFinset, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top N)]⟩

theorem unif_singleton (v : Fin N) : (unif N) {v} = (N : ENNReal)⁻¹ := by
  rw [unif, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _)]; simp

/-- Independent uniform vertices. -/
noncomputable def verts (N : ℕ) [NeZero N] : Measure (ℕ → Fin N) := Measure.infinitePi fun _ => unif N

instance : IsProbabilityMeasure (verts N) := by unfold verts; infer_instance

theorem integral_verts {k : ℕ} {e : Fin k → ℕ} (he : Function.Injective e)
    (F : (Fin k → Fin N) → ℝ) :
    ∫ φ, F (φ ∘ e) ∂(verts N) = ((N : ℝ)⁻¹) ^ k * ∑ ψ, F ψ := by
  have h1 : ∫ φ, F (φ ∘ e) ∂(verts N) =
      ∫ ψ, F ψ ∂((verts N).map fun φ => φ ∘ e) := by
    rw [integral_map (measurable_comp e).aemeasurable (measurable_of_finite F).aestronglyMeasurable]
  rw [h1, verts, map_comp_infinitePi (unif N) he, integral_fintype .of_finite, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [Measure.real, Measure.infinitePi_singleton_of_fintype]
  simp [unif_singleton]

variable [DecidableEq κ]

open scoped Classical in
/-- The array of a sequence of vertices. -/
noncomputable def smap {V : Type*} (G : κ → SimpleGraph V) (φ : ℕ → V) : Om κ :=
  fun x y c => decide ((G c).Adj (φ x) (φ y))

omit [DecidableEq κ] in
theorem arr_smap {V : Type*} (G : κ → SimpleGraph V) (φ : ℕ → V) (x y : ℕ) :
    arr (smap G φ) x y = pal G (φ x) (φ y) := by
  ext c; simp [mem_arr, smap, mem_pal]

omit [Fintype κ] [DecidableEq κ] [NeZero N] in
theorem measurable_smap (G : κ → SimpleGraph (Fin N)) : Measurable (smap G) := by
  classical
  refine .of_eval fun x => .of_eval fun y => .of_eval fun c => ?_
  have h : Measurable fun p : Fin N × Fin N => decide ((G c).Adj p.1 p.2) := measurable_of_finite _
  have h2 : Measurable fun φ : ℕ → Fin N => (φ x, φ y) := by fun_prop
  exact h.comp h2

/-- The law of the sampled array. -/
noncomputable def law (G : κ → SimpleGraph (Fin N)) : ProbabilityMeasure (Om κ) :=
  ⟨(verts N).map (smap G), (Measure.isProbabilityMeasure_map_iff (measurable_smap G).aemeasurable).2 inferInstance⟩

omit [DecidableEq κ] in
theorem integral_law (G : κ → SimpleGraph (Fin N)) {f : Om κ → ℝ} (hf : Continuous f) :
    ∫ ω, f ω ∂(law G : Measure (Om κ)) = ∫ φ, f (smap G φ) ∂(verts N) := by
  change ∫ ω, f ω ∂((verts N).map (smap G)) = _
  rw [integral_map (measurable_smap G).aemeasurable hf.measurable.aestronglyMeasurable]

omit [DecidableEq κ] in
theorem law_shift (G : κ → SimpleGraph (Fin N)) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    (law G).map (shift σ) = law G := by
  apply Subtype.ext
  change ((verts N).map (smap G)).map (shift σ) = (verts N).map (smap G)
  have h1 : (verts N).map (fun φ => φ ∘ σ) = verts N := map_comp_infinitePi (unif N) hσ
  rw [Measure.map_map (continuous_shift σ).measurable (measurable_smap G)]
  conv_rhs => rw [← h1]
  rw [Measure.map_map (measurable_smap G) (measurable_comp σ)]
  rfl

end OrderedStarCliques
