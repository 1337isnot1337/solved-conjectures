import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Convergence of finite measures on count vectors from their generating functions -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {κ : Type*} [Fintype κ]

/-- The generating function of the counts at the arguments `e^(-k u)`. -/
noncomputable def gen (k N : κ → ℕ) : ℝ := ∏ u, Real.exp (-(k u : ℝ)) ^ N u

/-- The cube of the numbers `e^(-N u)`. -/
abbrev Icb (κ : Type*) := κ → Icc (0 : ℝ) 1

/-- The embedding of the count vectors into a compact cube. -/
noncomputable def embN (N : κ → ℕ) : Icb κ := fun u => ⟨Real.exp (-(N u : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))⟩

/-- A coordinate of the cube. -/
def crd (u : κ) : C(Icb κ, ℝ) := ⟨fun y => (y u : ℝ), continuous_subtype_val.comp (continuous_apply u)⟩

lemma bdd_int {m : Measure (κ → ℕ)} [IsFiniteMeasure m] {f : (κ → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) : Integrable f m :=
  (integrable_const C).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ hf)

omit [Fintype κ] in
lemma int_bound {m : Measure (κ → ℕ)} [IsFiniteMeasure m] {f : (κ → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) : |∫ N, f N ∂m| ≤ C * m.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := C) (ae_of_all _ hf)
  rwa [Real.norm_eq_abs] at this

/-- **Generating functions determine the limits of finite measures on count vectors**, tested on all bounded functions. -/
theorem gen_lim {ι : Type*} {L : Filter ι} (m : ι → Measure (κ → ℕ)) [∀ i, IsFiniteMeasure (m i)] (m₀ : Measure (κ → ℕ)) [IsFiniteMeasure m₀]
    (h : ∀ k : κ → ℕ, Tendsto (fun i => ∫ N, gen k N ∂(m i)) L (𝓝 (∫ N, gen k N ∂m₀))) {f : (κ → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) :
    Tendsto (fun i => ∫ N, f N ∂(m i)) L (𝓝 (∫ N, f N ∂m₀)) := by
  classical
  have hmass : Tendsto (fun i => (m i).real univ) L (𝓝 (m₀.real univ)) := by simpa [gen] using h 0
  have bd : ∀ F : C(Icb κ, ℝ), ∀ N, |F (embN N)| ≤ ‖F‖ := fun F N => F.norm_coe_le_norm _
  -- all continuous functions on the cube
  let S : Submodule ℝ C(Icb κ, ℝ) :=
    { carrier := {F | Tendsto (fun i => ∫ N, F (embN N) ∂(m i)) L (𝓝 (∫ N, F (embN N) ∂m₀))}
      add_mem' := fun {F G} hF hG => by
        have : ∀ μ : Measure (κ → ℕ), IsFiniteMeasure μ → ∫ N, (F + G) (embN N) ∂μ = (∫ N, F (embN N) ∂μ) + ∫ N, G (embN N) ∂μ := fun μ _ =>
          integral_add (bdd_int (bd F)) (bdd_int (bd G))
        simp only [mem_ofPred_eq] at hF hG ⊢
        rw [this m₀ inferInstance]; simp only [fun i => this (m i) inferInstance]; exact hF.add hG
      zero_mem' := by simpa using tendsto_const_nhds
      smul_mem' := fun c F hF => by
        simp only [mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] at hF ⊢; exact hF.const_mul c }
  have hcl : ∀ F ∈ closure (S : Set C(Icb κ, ℝ)), F ∈ S := fun F hF => by
    change Tendsto (fun i => ∫ N, F (embN N) ∂(m i)) L (𝓝 (∫ N, F (embN N) ∂m₀))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set T := m₀.real univ + 1
    have hT : 0 < T := by have := measureReal_nonneg (μ := m₀) (s := univ); positivity
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 hF (ε / (3 * T)) (by positivity)
    have hG' : Tendsto (fun i => ∫ N, G (embN N) ∂(m i)) L (𝓝 (∫ N, G (embN N) ∂m₀)) := hG
    have e : ∀ μ : Measure (κ → ℕ), IsFiniteMeasure μ → μ.real univ ≤ T → |(∫ N, F (embN N) ∂μ) - ∫ N, G (embN N) ∂μ| ≤ ε / 3 := fun μ _ hμ => by
      rw [← integral_sub (bdd_int (bd F)) (bdd_int (bd G))]
      refine (int_bound (C := ε / (3 * T)) fun N => ?_).trans ?_
      · rw [dist_eq_norm] at hFG
        exact (bd (F - G) N).trans hFG.le
      · calc _ ≤ ε / (3 * T) * T := mul_le_mul_of_nonneg_left hμ (by positivity)
          _ = ε / 3 := by field_simp
    filter_upwards [hmass.eventually_le_const (show m₀.real univ < T by simp only [T]; linarith), Metric.tendsto_nhds.1 hG' (ε / 3) (by positivity)] with i a1 a2
    have b1 := abs_le.1 (e (m i) inferInstance a1)
    have b2 := abs_le.1 (e m₀ inferInstance (by simp only [T]; linarith))
    rw [Real.dist_eq, abs_lt] at a2 ⊢
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  let A : Subalgebra ℝ C(Icb κ, ℝ) := Algebra.adjoin ℝ (range crd)
  have hmon : ∀ F ∈ Submonoid.closure (range (crd (κ := κ))), ∃ k : κ → ℕ, ∀ N, F (embN N) = gen k N := fun F hF => by
    induction hF using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      refine ⟨Pi.single u 1, fun N => ?_⟩
      rw [gen, Finset.prod_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
      simp [crd, embN, ← Real.exp_nat_mul]
    | one => exact ⟨0, fun N => by simp [gen]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      refine ⟨k + l, fun N => ?_⟩
      rw [ContinuousMap.mul_apply, hk, hl, gen, gen, gen, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← mul_pow, ← Real.exp_add]; congr 2; push_cast [Pi.add_apply]; ring
  have hAS : ∀ F ∈ A, F ∈ S := fun F hF => by
    have h1 : F ∈ Submodule.span ℝ (Submonoid.closure (range (crd (κ := κ))) : Set C(Icb κ, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]; exact hF
    refine (Submodule.span_le.2 fun G hG => ?_) h1
    obtain ⟨k, hk⟩ := hmon G hG
    change Tendsto (fun i => ∫ N, G (embN N) ∂(m i)) L (𝓝 (∫ N, G (embN N) ∂m₀))
    simp only [hk]; exact h k
  have hsep : A.SeparatesPoints := fun x y hxy => by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hxy
    exact ⟨crd u, ⟨crd u, Algebra.subset_adjoin (mem_range_self u), rfl⟩, fun h => hu (Subtype.ext h)⟩
  have hall : ∀ F : C(Icb κ, ℝ), Tendsto (fun i => ∫ N, F (embN N) ∂(m i)) L (𝓝 (∫ N, F (embN N) ∂m₀)) := fun F => by
    have h1 : F ∈ A.topologicalClosure := by rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]; trivial
    exact hcl F (closure_mono (fun G hG => hAS G hG) h1)
  -- the mass of one count vector
  have hpt : ∀ n : κ → ℕ, Tendsto (fun i => (m i).real {n}) L (𝓝 (m₀.real {n})) := fun n => by
    let δ : κ → ℝ := fun u => Real.exp (-(n u : ℝ)) - Real.exp (-((n u : ℝ) + 1))
    have hδ : ∀ u, 0 < δ u := fun u => sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
    let F : C(Icb κ, ℝ) := ⟨fun y => ∏ u, max 0 (1 - |(y u : ℝ) - Real.exp (-(n u : ℝ))| / δ u), by
      refine continuous_finsetProd _ fun u _ => continuous_const.max (continuous_const.sub ((((continuous_subtype_val.comp (continuous_apply u)).sub continuous_const).abs).div_const _))⟩
    have hF : ∀ N, F (embN N) = ({n} : Set (κ → ℕ)).indicator (fun _ => (1 : ℝ)) N := fun N => by
      change ∏ u, max 0 (1 - |Real.exp (-(N u : ℝ)) - Real.exp (-(n u : ℝ))| / δ u) = _
      by_cases hN : N = n
      · subst hN; rw [indicator_of_mem (mem_singleton _)]; simp
      · rw [indicator_of_notMem (by simpa using hN)]
        obtain ⟨u, hu⟩ := Function.ne_iff.1 hN
        refine Finset.prod_eq_zero (Finset.mem_univ u) (max_eq_left ?_)
        rw [sub_nonpos, one_le_div (hδ u)]
        rcases lt_or_gt_of_ne hu with hlt | hlt
        · have a1 : (N u : ℝ) + 1 ≤ n u := by exact_mod_cast hlt
          refine le_trans ?_ (le_abs_self _)
          -- the gaps decrease
          have a2 : Real.exp (-(n u : ℝ)) ≤ Real.exp (-((N u : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith)
          have a3 : ∀ x : ℝ, Real.exp (-(x + 1)) = Real.exp (-x) * Real.exp (-1) := fun x => by rw [← Real.exp_add]; congr 1; ring
          have a4 : 0 < Real.exp (-(1 : ℝ)) := Real.exp_pos _
          have a5 : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
          simp only [δ]; rw [a3] at a2 ⊢
          have a6 := Real.exp_pos (-(N u : ℝ))
          have a7 : Real.exp (-(n u : ℝ)) ≤ Real.exp (-(N u : ℝ)) := Real.exp_le_exp.2 (by linarith)
          nlinarith
        · have a1 : (n u : ℝ) + 1 ≤ N u := by exact_mod_cast hlt
          refine le_trans ?_ (neg_abs_le _ |> neg_le_neg |>.trans_eq (neg_neg _))
          have a2 : Real.exp (-(N u : ℝ)) ≤ Real.exp (-((n u : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith)
          simp only [δ]; linarith
    have e : ∀ μ : Measure (κ → ℕ), ∫ N, F (embN N) ∂μ = μ.real {n} := fun μ => by
      simp only [hF]; rw [integral_indicator (MeasurableSet.singleton n)]; simp [Measure.real]
    have := hall F
    rw [e m₀] at this; simpa only [e] using this
  -- bounded functions
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : ∃ F₀ : Finset (κ → ℕ), m₀.real (F₀ : Set (κ → ℕ))ᶜ < ε / (4 * (C + 1)) := by
    have h1 : Tendsto (fun F : Finset (κ → ℕ) => m₀.real (F : Set (κ → ℕ))) atTop (𝓝 (m₀.real univ)) := by
      have h2 : ∀ F : Finset (κ → ℕ), m₀.real (F : Set (κ → ℕ)) = ∑ n ∈ F, m₀.real {n} := fun F => (sum_measureReal_singleton F).symm
      simp only [h2]
      have h3 : HasSum (fun n => m₀.real {n}) (m₀.real univ) := by
        have h4 := hasSum_integral_iUnion (μ := m₀) (f := fun _ => (1 : ℝ)) (s := fun n : κ → ℕ => {n}) (fun n => MeasurableSet.singleton n)
          (fun a b hab => disjoint_singleton.2 hab) (integrable_const _).integrableOn
        simpa [iUnion_of_singleton, Measure.real] using h4
      exact h3
    obtain ⟨F, hF⟩ := (h1.eventually_const_lt (show m₀.real univ - ε / (4 * (C + 1)) < m₀.real univ by have : 0 < ε / (4 * (C + 1)) := by positivity
                                                                                                       linarith)).exists
    exact ⟨F, by rw [measureReal_compl F.measurableSet]; linarith⟩
  obtain ⟨F₀, hF₀⟩ := htail
  have e : ∀ μ : Measure (κ → ℕ), IsFiniteMeasure μ → |(∫ N, f N ∂μ) - ∑ n ∈ F₀, f n * μ.real {n}| ≤ C * μ.real (F₀ : Set (κ → ℕ))ᶜ := fun μ _ => by
    have h1 : ∫ N in (F₀ : Set (κ → ℕ)), f N ∂μ = ∑ n ∈ F₀, f n * μ.real {n} := by
      rw [setIntegral_finset F₀ (bdd_int hf).integrableOn]
      exact Finset.sum_congr rfl fun n _ => by rw [smul_eq_mul, mul_comm]
    rw [← h1, ← integral_add_compl F₀.measurableSet (bdd_int hf), add_sub_cancel_left]
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := (F₀ : Set (κ → ℕ))ᶜ) (f := f) (C := C) (measure_lt_top _ _) fun N _ => hf N
    rwa [Real.norm_eq_abs] at this
  have l1 : Tendsto (fun i => ∑ n ∈ F₀, f n * (m i).real {n}) L (𝓝 (∑ n ∈ F₀, f n * m₀.real {n})) := tendsto_finsetSum _ fun n _ => (hpt n).const_mul _
  have l2 : Tendsto (fun i => (m i).real (F₀ : Set (κ → ℕ))ᶜ) L (𝓝 (m₀.real (F₀ : Set (κ → ℕ))ᶜ)) := by
    have e1 : ∀ μ : Measure (κ → ℕ), IsFiniteMeasure μ → μ.real (F₀ : Set (κ → ℕ))ᶜ = μ.real univ - ∑ n ∈ F₀, μ.real {n} := fun μ _ => by
      rw [measureReal_compl F₀.measurableSet, sum_measureReal_singleton]
    rw [e1 m₀ inferInstance]; simp only [fun i => e1 (m i) inferInstance]
    exact hmass.sub (tendsto_finsetSum _ fun n _ => hpt n)
  have hCε : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  filter_upwards [Metric.tendsto_nhds.1 l1 (ε / 4) (by positivity), l2.eventually_lt_const hF₀] with i a1 a2
  have b1 := abs_le.1 ((e (m i) inferInstance).trans ((mul_le_mul_of_nonneg_left a2.le hC).trans hCε))
  have b2 := abs_le.1 ((e m₀ inferInstance).trans ((mul_le_mul_of_nonneg_left hF₀.le hC).trans hCε))
  rw [Real.dist_eq, abs_lt] at a1 ⊢
  constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, b2.1, b2.2]

end PartialCubeProfiles
