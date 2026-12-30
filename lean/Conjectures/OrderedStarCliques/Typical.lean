import Conjectures.OrderedStarCliques.Sample
import Conjectures.OrderedStarCliques.Classes
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariant random arrays are typical

A random array whose law is invariant under injective reindexing, that has no ordered pattern, and
in which the deviations `d - 1` of two pairs at a common vertex are uncorrelated, is almost surely
typical in the sense of `Typical`.
-/

namespace OrderedStarCliques

open Finset MeasureTheory Filter

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The deviation of the deficit of `x v` from one. -/
def dev (ω : Om κ) (v x : ℕ) : ℝ := (dfc (arr ω) x v : ℝ) - 1

theorem continuous_dev (v x : ℕ) : Continuous fun ω : Om κ => dev ω v x := by
  let g : (κ → Bool) → ℝ := fun f => (((univ.filter fun c => f c = true)ᶜ.card : ℕ) : ℝ) - 1
  have h1 : Continuous g := continuous_of_discreteTopology
  have h2 : Continuous fun ω : Om κ => ω x v := by fun_prop
  exact h1.comp h2

theorem dev_shift (σ : ℕ → ℕ) (ω : Om κ) (v x : ℕ) : dev (shift σ ω) v x = dev ω (σ v) (σ x) := rfl

theorem abs_dev_le (ω : Om κ) (v x : ℕ) : |dev ω v x| ≤ Fintype.card κ + 1 := by
  have h1 : dfc (arr ω) x v ≤ Fintype.card κ := card_le_univ _
  have h2 : (dfc (arr ω) x v : ℝ) ≤ Fintype.card κ := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ dfc (arr ω) x v := Nat.cast_nonneg _
  unfold dev; rw [abs_le]; constructor <;> linarith

/-- What is used of the limit of the sampled laws. -/
structure LimitLaw (q : ℕ) (μ : Measure (Om κ)) : Prop where
  prob : IsProbabilityMeasure μ
  card : Fintype.card κ = q
  inv : ∀ σ : ℕ → ℕ, Function.Injective σ → MeasurePreserving (shift σ) μ μ
  symm : ∀ᵐ ω ∂μ, ∀ x y, arr ω x y = arr ω y x
  diag : ∀ᵐ ω ∂μ, ∀ x, arr ω x x = ∅
  free : ∀ᵐ ω ∂μ, PatFree q (arr ω)
  corr : ∀ v x y, v ≠ x → v ≠ y → x ≠ y → ∫ ω, dev ω v x * dev ω v y ∂μ = 0

/-- Fix the points of `F` and move all others by `M`. -/
def push (F : Finset ℕ) (x : ℕ) : ℕ := if x ∈ F then x else x + (F.sup id + 1)

theorem push_mem {F : Finset ℕ} {x : ℕ} (h : x ∈ F) (n : ℕ) : (push F)^[n] x = x :=
  Function.iterate_fixed (by simp [push, h]) n

theorem push_notMem {F : Finset ℕ} {x : ℕ} (h : x ∉ F) (n : ℕ) :
    (push F)^[n] x = x + n * (F.sup id + 1) ∧ (push F)^[n] x ∉ F := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : push F ((push F)^[n] x) = x + (n + 1) * (F.sup id + 1) := by
      rw [push, ite_eq_right ih.2, ih.1]; ring
    refine ⟨h1, fun h2 => ?_⟩
    have h3 : id _ ≤ F.sup id := le_sup (f := id) h2
    rw [h1, id] at h3
    nlinarith [Nat.zero_le (n * (F.sup id + 1))]

theorem push_injective (F : Finset ℕ) : Function.Injective (push F) := by
  intro x y h
  by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
  · simpa [push, hx, hy] using h
  · exact absurd (show push F y ∈ F by rw [← h]; simp [push, hx]) (push_notMem hy 1).2
  · exact absurd (show push F x ∈ F by rw [h]; simp [push, hy]) (push_notMem hx 1).2
  · simpa [push, hx, hy] using h

namespace LimitLaw

variable {q : ℕ} {μ : Measure (Om κ)} (hμ : LimitLaw q μ)
include hμ

theorem integrable {f : Om κ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f μ := by
  have := hμ.prob
  exact Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)

theorem measurable_dev (v x : ℕ) : Measurable fun ω : Om κ => dev ω v x := by
  have := hμ.prob
  exact (continuous_dev v x).measurable

/-- Averages over far indices kill the deviations on any event kept by the push. -/
theorem setIntegral_dev {F : Finset ℕ} {E : Set (Om κ)} (hE : MeasurableSet E)
    (hsub : E ⊆ shift (push F) ⁻¹' E) {v x : ℕ} (hv : v ∈ F) (hx : x ∉ F) :
    ∫ ω in E, dev ω v x ∂μ = 0 := by
  classical
  have := hμ.prob
  set T := shift (κ := κ) (push F) with hT
  have hpres : MeasurePreserving T μ μ := hμ.inv _ (push_injective F)
  have hae : T ⁻¹' E =ᵐ[μ] E :=
    (ae_eq_of_subset_of_measure_ge hsub (hpres.measure_preimage hE.nullMeasurableSet).le
      hE.nullMeasurableSet (measure_ne_top _ _)).symm
  let σ : ℕ → ℕ := fun k => (push F)^[k] x
  have hσv : ∀ k, v ≠ σ k := fun k h => (push_notMem hx k).2
    (by rw [show (push F)^[k] x = v from h.symm]; exact hv)
  have hσ : ∀ k l, k ≠ l → σ k ≠ σ l := by
    intro k l hkl h
    simp only [σ, (push_notMem hx k).1, (push_notMem hx l).1] at h
    have : k * (F.sup id + 1) = l * (F.sup id + 1) := by omega
    exact hkl (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) this)
  set I := ∫ ω in E, dev ω v x ∂μ with hI
  have hstep : ∀ k, ∫ ω in E, dev ω v (σ k) ∂μ = I := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have h1 : ∫ ω in T ⁻¹' E, dev (T ω) v (σ k) ∂μ = ∫ ω in E, dev ω v (σ k) ∂μ := by
        rw [← setIntegral_map hE (hμ.measurable_dev _ _).aestronglyMeasurable
          hpres.measurable.aemeasurable, hpres.map_eq]
      rw [← h1, setIntegral_congr_set hae]
      refine setIntegral_congr_fun hE fun ω _ => ?_
      simp only [hT, dev_shift]
      rw [show push F v = v from push_mem hv 1]
      exact congrArg (dev ω v) (Function.iterate_succ_apply' (push F) k x)
  set c : ℝ := Fintype.card κ + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hint : ∀ k l, Integrable (fun ω => dev ω v (σ k) * dev ω v (σ l)) μ := fun k l =>
    hμ.integrable ((hμ.measurable_dev _ _).mul (hμ.measurable_dev _ _)) (c * c) fun ω => by
      rw [abs_mul]; exact mul_le_mul (abs_dev_le _ _ _) (abs_dev_le _ _ _) (abs_nonneg _) hc0
  have hint1 : ∀ k, Integrable (fun ω => dev ω v (σ k)) μ := fun k =>
    hμ.integrable (hμ.measurable_dev _ _) c fun ω => abs_dev_le _ _ _
  have hsq : ∀ K : ℕ, ∫ ω, (∑ k ∈ range K, dev ω v (σ k)) ^ 2 ∂μ ≤ K * c ^ 2 := by
    intro K
    have h1 : ∀ ω : Om κ, (∑ k ∈ range K, dev ω v (σ k)) ^ 2 =
        ∑ k ∈ range K, ∑ l ∈ range K, dev ω v (σ k) * dev ω v (σ l) := fun ω => by
      rw [sq, sum_mul_sum]
    simp_rw [h1]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
    calc _ ≤ ∑ _k ∈ range K, c ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          have h2 : ∀ l ∈ range K, l ≠ k → ∫ ω, dev ω v (σ k) * dev ω v (σ l) ∂μ = 0 :=
            fun l _ hl => hμ.corr v _ _ (hσv k) (hσv l) (hσ k l (Ne.symm hl))
          rw [integral_finsetSum _ fun l _ => hint k l, sum_eq_single_of_mem k hk h2]
          calc _ ≤ ∫ _ω, c ^ 2 ∂μ := integral_mono (hint k k) (integrable_const _) fun ω => by
                have := abs_dev_le ω v (σ k)
                change dev ω v (σ k) * dev ω v (σ k) ≤ c ^ 2
                rw [← sq, ← sq_abs]; gcongr
            _ = _ := by simp
      _ = _ := by simp
  have hbound : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * |I| ≤ c ^ 2 + 1 := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set A : Om κ → ℝ := fun ω => ∑ k ∈ range (m ^ 2), dev ω v (σ k) with hA
    have hAint : Integrable A μ := integrable_finsetSum _ fun k _ => hint1 k
    have hA2 : Integrable (fun ω => A ω ^ 2) μ := by
      refine hμ.integrable ?_ (((m ^ 2 : ℕ) * c) ^ 2) fun ω => ?_
      · exact (Finset.measurable_fun_sum _ fun k _ => hμ.measurable_dev _ _).pow_const 2
      · rw [abs_pow]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => abs_dev_le _ _ _).trans ?_)
        simp only [sum_const, card_range, nsmul_eq_mul]; exact le_rfl
    have h1 : ∫ ω in E, A ω ∂μ = (m : ℝ) ^ 2 * I := by
      rw [hA, integral_finsetSum _ fun k _ => (hint1 k).integrableOn, sum_congr rfl fun k _ => hstep k]
      simp
    have h2 : |∫ ω in E, A ω ∂μ| ≤ ∫ ω, ((m : ℝ)⁻¹ * A ω ^ 2 + m) ∂μ := by
      calc _ ≤ ∫ ω in E, |A ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, |A ω| ∂μ := setIntegral_le_integral hAint.abs (.of_forall fun _ => abs_nonneg _)
        _ ≤ _ := integral_mono hAint.abs ((hA2.const_mul _).add (integrable_const _)) fun ω => by
            change |A ω| ≤ (m : ℝ)⁻¹ * A ω ^ 2 + m
            have h3 : (m : ℝ)⁻¹ * A ω ^ 2 + m - |A ω| = (m : ℝ)⁻¹ * ((|A ω| - m / 2) ^ 2 + 3 / 4 * m ^ 2) := by
              rw [← sq_abs]; field_simp; ring
            have : 0 ≤ (m : ℝ)⁻¹ * ((|A ω| - m / 2) ^ 2 + 3 / 4 * m ^ 2) := by positivity
            linarith
    have h4 : ∫ ω, ((m : ℝ)⁻¹ * A ω ^ 2 + m) ∂μ ≤ m * (c ^ 2 + 1) := by
      rw [integral_add (hA2.const_mul _) (integrable_const _), integral_const_mul]
      have h5 := hsq (m ^ 2)
      have h6 : (m : ℝ)⁻¹ * ∫ ω, A ω ^ 2 ∂μ ≤ (m : ℝ)⁻¹ * ((m ^ 2 : ℕ) * c ^ 2) := by gcongr
      have h7 : (m : ℝ)⁻¹ * ((m ^ 2 : ℕ) * c ^ 2) = m * c ^ 2 := by push_cast; field_simp
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    rw [h1, abs_mul, abs_of_nonneg (by positivity)] at h2
    have h8 : (m : ℝ) * (m * |I|) ≤ m * (c ^ 2 + 1) := by nlinarith
    exact le_of_mul_le_mul_left h8 hm0
  by_contra hI0
  have hpos : 0 < |I| := abs_pos.2 hI0
  obtain ⟨m, hm⟩ := exists_nat_gt ((c ^ 2 + 1) / |I|)
  rw [div_lt_iff₀ hpos] at hm
  have := hbound (m + 1) (by omega)
  push_cast at this
  nlinarith

theorem ae_ge : ∀ᵐ ω ∂μ, ∀ S : Finset ℕ, (∀ x ∉ S, S.card ≤ ∑ v ∈ S, dfc (arr ω) x v) →
    ∀ x ∉ S, ∑ v ∈ S, dfc (arr ω) x v = S.card := by
  have := hμ.prob
  rw [ae_all_iff]; intro S
  let E : Set (Om κ) := {ω | ∀ x ∉ S, 0 ≤ ∑ v ∈ S, dev ω v x}
  have hEm : MeasurableSet E := by
    have : E = ⋂ x : ℕ, ⋂ _ : x ∉ S, {ω | 0 ≤ ∑ v ∈ S, dev ω v x} := by ext; simp [E]
    rw [this]
    exact .iInter fun x => .iInter fun _ => measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun k _ => hμ.measurable_dev _ _)
  have hsub : E ⊆ shift (push S) ⁻¹' E := by
    intro ω hω x hx
    have := hω _ (push_notMem hx 1).2
    refine this.trans_eq (sum_congr rfl fun v hv => ?_)
    rw [dev_shift, show push S v = v from push_mem hv 1]; rfl
  have hcast : ∀ ω : Om κ, ∀ x, ∑ v ∈ S, dev ω v x = ((∑ v ∈ S, dfc (arr ω) x v : ℕ) : ℝ) - S.card := by
    intro ω x; simp [dev, sum_sub_distrib]
  have key : ∀ x, x ∉ S → ∀ᵐ ω ∂μ, ω ∈ E → ∑ v ∈ S, dev ω v x = 0 := by
    intro x hx
    have h0 : ∫ ω in E, ∑ v ∈ S, dev ω v x ∂μ = 0 := by
      rw [integral_finsetSum _ fun v _ => (hμ.integrable (hμ.measurable_dev _ _) _
        fun ω => abs_dev_le _ _ _).integrableOn]
      exact sum_eq_zero fun v hv => hμ.setIntegral_dev hEm hsub hv hx
    have hint : IntegrableOn (fun ω => ∑ v ∈ S, dev ω v x) E μ :=
      (integrable_finsetSum _ fun v _ => hμ.integrable (hμ.measurable_dev _ _) _
        fun ω => abs_dev_le _ _ _).integrableOn
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hEm).2 (.of_forall fun ω hω => hω x hx)) hint).1 h0
    exact (ae_restrict_iff' hEm).1 h1
  have key' := ae_all_iff.2 fun x => ae_all_iff.2 (key x)
  filter_upwards [key'] with ω hω hS x hx
  have h2 := hω x hx (fun y hy => by
    rw [hcast, sub_nonneg]; exact_mod_cast hS y hy)
  rw [hcast, sub_eq_zero] at h2
  exact_mod_cast h2

theorem ae_le : ∀ᵐ ω ∂μ, ∀ y, (∀ x, x ≠ y → dfc (arr ω) x y ≤ 1) →
    ∀ x, x ≠ y → dfc (arr ω) x y = 1 := by
  have := hμ.prob
  rw [ae_all_iff]; intro y
  let E : Set (Om κ) := {ω | ∀ x, x ≠ y → dev ω y x ≤ 0}
  have hEm : MeasurableSet E := by
    have : E = ⋂ x : ℕ, ⋂ _ : x ≠ y, {ω | dev ω y x ≤ 0} := by ext; simp [E]
    rw [this]
    exact .iInter fun x => .iInter fun _ => measurableSet_le (hμ.measurable_dev _ _) measurable_const
  have hsub : E ⊆ shift (push {y}) ⁻¹' E := by
    intro ω hω x hx
    rw [dev_shift, show push {y} y = y from push_mem (by simp) 1]
    exact hω _ (by simpa using (push_notMem (F := {y}) (x := x) (by simpa using hx) 1).2)
  have key : ∀ x, x ≠ y → ∀ᵐ ω ∂μ, ω ∈ E → -dev ω y x = 0 := by
    intro x hx
    have h0 : ∫ ω in E, -dev ω y x ∂μ = 0 := by
      rw [integral_neg, hμ.setIntegral_dev hEm hsub (by simp) (by simpa using hx), neg_zero]
    have hint : IntegrableOn (fun ω => -dev ω y x) E μ :=
      (hμ.integrable (hμ.measurable_dev _ _) _ fun ω => abs_dev_le _ _ _).neg.integrableOn
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hEm).2 (.of_forall fun ω hω => by
        have := hω x hx
        change 0 ≤ -dev ω y x
        linarith)) hint).1 h0
    exact (ae_restrict_iff' hEm).1 h1
  have key' := ae_all_iff.2 fun x => ae_all_iff.2 (key x)
  filter_upwards [key'] with ω hω hS x hx
  have h2 := hω x hx (fun z hz => by
    have : (dfc (arr ω) z y : ℝ) ≤ 1 := by exact_mod_cast hS z hz
    unfold dev; linarith)
  unfold dev at h2
  have h3 : (dfc (arr ω) x y : ℝ) = 1 := by linarith
  exact_mod_cast h3

theorem ae_recur : ∀ᵐ ω ∂μ, ∀ F S T : Finset ℕ, Disjoint F S → ∃ g : ℕ → ℕ,
    Function.Injective g ∧ (∀ x ∈ F, g x = x) ∧ (∀ x ∈ S, g x ∉ T) ∧
    ∀ x ∈ F ∪ S, ∀ y ∈ F ∪ S, arr ω (g x) (g y) = arr ω x y := by
  classical
  have := hμ.prob
  rw [ae_all_iff]; intro F
  rw [ae_all_iff]; intro S
  have hcons := (hμ.inv _ (push_injective F)).conservative
  let A : (((F ∪ S : Finset ℕ) × (F ∪ S : Finset ℕ)) → κ → Bool) → Set (Om κ) := fun p =>
    {ω | ∀ z, ω z.1 z.2 = p z}
  have hA : ∀ p, MeasurableSet (A p) := by
    intro p
    have : A p = ⋂ z, {ω | ω z.1.1 z.2.1 = p z} := by ext; simp [A]
    rw [this]
    refine .iInter fun z => ?_
    have h2 : Continuous fun ω : Om κ => ω z.1.1 z.2.1 := by fun_prop
    exact h2.measurable (measurableSet_singleton _)
  have key : ∀ᵐ ω ∂μ, ∀ p, ω ∈ A p → ∃ᶠ n in atTop, (shift (push F))^[n] ω ∈ A p :=
    ae_all_iff.2 fun p => hcons.ae_mem_imp_frequently_image_mem (hA p).nullMeasurableSet
  filter_upwards [key] with ω hω T hd
  obtain ⟨n, hn, hnT⟩ := ((hω (fun z => ω z.1 z.2) (fun z => rfl)).and_eventually
    (eventually_gt_atTop (T.sup id))).exists
  refine ⟨(push F)^[n], (push_injective F).iterate n, fun x hx => push_mem hx n, fun x hx hT => ?_,
    fun x hx y hy => ?_⟩
  · have h1 := (push_notMem (disjoint_right.1 hd hx) n).1
    have h2 : id _ ≤ T.sup id := le_sup (f := id) hT
    rw [h1, id] at h2
    have : n * 1 ≤ n * (F.sup id + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have := hn (⟨x, hx⟩, ⟨y, hy⟩)
    rw [shift_iterate] at this
    ext c
    rw [mem_arr, mem_arr]
    have h3 := congrFun this c
    simp only [shift] at h3
    rw [h3]

/-- Almost every array is typical. -/
theorem ae_typical : ∀ᵐ ω ∂μ, Typical q (arr ω) := by
  filter_upwards [hμ.symm, hμ.diag, hμ.free, hμ.ae_recur, hμ.ae_ge, hμ.ae_le]
    with ω h1 h2 h3 h4 h5 h6
  exact ⟨hμ.card, h1, h2, h3, h4, h5, h6⟩

end LimitLaw
end OrderedStarCliques
