import Conjectures.NormalityBeyondPisot.LawSpace
import Conjectures.NormalityBeyondPisot.OrthLLN
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Conjectures.BugeaudCantorSelfNormal.Words
import Conjectures.BugeaudCantorSelfNormal.Cylinders

/-!
# Conditional laws of the greedy remainders

A sequence of laws `λ m` is a version of the conditional law of the `m`-th remainder of a random
point given some initial information and the first `m` digits. Functions of the past and finitely
many further digits have the same time averages as their integrals against these laws, also after
conditioning on a random variable.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The time average of conditional means at the parameter `u`, over the times `1, …, N`. -/
noncomputable def avg {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] (κ : Kernel E Ω) (N : ℕ)
    (u : E) (V : ℕ → Ω → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, V (k + 1) ω ∂(κ u)

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `lam` is a regular conditional law of the random variable `Y` in `[0, 1]` given `𝓕`. -/
structure IsCondLaw (P : Measure Ω) (𝓕 : MeasurableSpace Ω) (Y : Ω → ℝ) (lam : Ω → Law) : Prop where
  measurable : Measurable[𝓕] lam
  law : ∀ A, MeasurableSet[𝓕] A → ∀ B, MeasurableSet B →
    P (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, ofLaw (lam ω) B ∂P

/-- The sample space with the σ-algebra `𝓕`. -/
def Past (_ : MeasurableSpace Ω) : Type _ := Ω

instance (𝓕 : MeasurableSpace Ω) : MeasurableSpace (Past 𝓕) := 𝓕

/-- The identity as a map to the sample space with a smaller σ-algebra. -/
def toPast (𝓕 : MeasurableSpace Ω) (ω : Ω) : Past 𝓕 := ω

/-- The initial information `𝓕₀` together with the first `m` greedy digits of `y`. -/
@[instance_reducible] noncomputable def past (𝓕₀ : MeasurableSpace Ω) (a : ℝ) (y : Ω → ℝ) (m : ℕ) : MeasurableSpace Ω :=
  𝓕₀ ⊔ MeasurableSpace.comap (fun ω => digs a m (y ω)) ⊤

/-- The value of the first `r` digits. -/
noncomputable def trunc (a : ℝ) (r : ℕ) (v : ℝ) : ℝ := val a (digs a r v)

section past

variable {a : ℝ} {y : Ω → ℝ}

lemma measurable_comp_digs {β : Type*} [MeasurableSpace β] (m : ℕ) (g : List ℕ → β) :
    Measurable[past 𝓕₀ a y m] fun ω => g (digs a m (y ω)) := by
  intro B _
  exact (le_sup_right : _ ≤ past 𝓕₀ a y m) _ ⟨g ⁻¹' B, trivial, rfl⟩

lemma past_mono {m m' : ℕ} (h : m ≤ m') : past 𝓕₀ a y m ≤ past 𝓕₀ a y m' := by
  refine sup_le le_sup_left ?_
  rintro _ ⟨S, -, rfl⟩
  refine (le_sup_right : _ ≤ past 𝓕₀ a y m') _ ⟨{w | w.take m ∈ S}, trivial, ?_⟩
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [digs_add, List.take_left' (length_digs a m _)]

lemma past_le (h₀ : 𝓕₀ ≤ mΩ) (hy : Measurable y) (m : ℕ) : past 𝓕₀ a y m ≤ mΩ := by
  refine sup_le h₀ ?_
  rintro _ ⟨S, -, rfl⟩
  exact hy (measurableSet_digs a m S)

lemma measurable_trunc (r : ℕ) : Measurable (trunc a r) := fun B _ =>
  measurableSet_digs a r (val a ⁻¹' B)

lemma trunc_mem (ha : 1 < a) (r : ℕ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    trunc a r v ≤ v ∧ v ≤ trunc a r v + (a⁻¹) ^ r := by
  have ha0 : 0 < a := by linarith
  have h := iterate_greedy_mem a hv r
  have h1 : 0 ≤ (a⁻¹) ^ r * (greedy a)^[r] v := by have := h.1; positivity
  have h2 : (a⁻¹) ^ r * (greedy a)^[r] v ≤ (a⁻¹) ^ r := mul_le_of_le_one_right (by positivity) h.2
  rw [trunc, val_digs ha r hv.1]
  constructor <;> linarith

lemma trunc_nonneg (ha : 1 < a) (r : ℕ) (v : ℝ) : 0 ≤ trunc a r v := val_nonneg (by linarith) _

/-- The truncated remainder is determined by further digits. -/
lemma measurable_trunc_iterate (m r : ℕ) :
    Measurable[past 𝓕₀ a y (m + r)] fun ω => trunc a r ((greedy a)^[m] (y ω)) := by
  have e : (fun ω => trunc a r ((greedy a)^[m] (y ω)))
      = fun ω => (fun w : List ℕ => val a (w.drop m)) (digs a (m + r) (y ω)) := by
    ext ω
    simp only
    rw [digs_add, List.drop_left' (length_digs a m _), trunc]
  rw [e]
  exact measurable_comp_digs (m + r) fun w : List ℕ => val a (w.drop m)

end past

/-- Integration of a function of the past and of `Y`. -/
lemma integral_of_law {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P] {S : Ω → Ω'}
    (hS : Measurable S) {Y : Ω → ℝ} (hY : Measurable Y) {lam : Ω' → Law} (hlam : Measurable lam)
    (h : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      P (S ⁻¹' A ∩ Y ⁻¹' B) = ∫⁻ ω in S ⁻¹' A, ofLaw (lam (S ω)) B ∂P)
    {Φ : Ω' × ℝ → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ q, |Φ q| ≤ C) :
    ∫ ω, Φ (S ω, Y ω) ∂P = ∫ ω, ∫ v, Φ (S ω, v) ∂(ofLaw (lam (S ω))) ∂P := by
  have hSY : Measurable fun ω => (S ω, Y ω) := hS.prodMk hY
  have hP1 : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hP2 : IsProbabilityMeasure (P.map fun ω => (S ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hSY.aemeasurable).2 inferInstance
  have e : P.map (fun ω => (S ω, Y ω)) = (P.map S) ⊗ₘ (ofLaw.comap lam hlam) := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hSY (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hS]
    exact h A hA B hB
  have hi : Integrable Φ ((P.map S) ⊗ₘ (ofLaw.comap lam hlam)) :=
    Integrable.of_bound hΦ.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [← integral_map (φ := fun ω => (S ω, Y ω)) hSY.aemeasurable hΦ.aestronglyMeasurable, e,
    Measure.integral_compProd hi, integral_map hS.aemeasurable]
  · rfl
  · exact (hΦ.stronglyMeasurable.integral_kernel_prod_right'
      (κ := ofLaw.comap lam hlam)).aestronglyMeasurable

section average

variable [IsProbabilityMeasure P] {a : ℝ} {y : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The deviation of a function of the past and of the truncated remainder from its conditional
mean. -/
noncomputable def dev (a : ℝ) (y : Ω → ℝ) (lam : ℕ → Ω → Law) (m r : ℕ) (Φ : Ω → ℝ → ℝ) (ω : Ω) : ℝ :=
  Φ ω (trunc a r ((greedy a)^[m] (y ω))) - ∫ v, Φ ω (trunc a r v) ∂(ofLaw (lam m ω))

omit [IsProbabilityMeasure P] in
/-- The conditional mean of a function of the past and of the remainder. -/
lemma measurable_mean {𝓕 : MeasurableSpace Ω} {L : Ω → Law} (hL : Measurable[𝓕] L)
    {Φ : Ω → ℝ → ℝ} (hΦ : Measurable fun q : Past 𝓕 × ℝ => Φ q.1 q.2) :
    Measurable[𝓕] fun ω => ∫ v, Φ ω v ∂(ofLaw (L ω)) := by
  have hL' : Measurable (fun ω : Past 𝓕 => L ω) := hL
  exact (hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ := ofLaw.comap _ hL')).measurable

omit [IsProbabilityMeasure P] in
lemma abs_mean_le {L : Law} {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ v, |φ v| ≤ C) : |∫ v, φ v ∂(ofLaw L)| ≤ C := by
  have h : ∀ᵐ v ∂(ofLaw L), ‖φ v‖ ≤ C := Eventually.of_forall hC
  have := norm_integral_le_of_norm_le_const h
  simpa using this

omit [IsProbabilityMeasure P] in
lemma measurable_dev (hlam : ∀ m, IsCondLaw P (past 𝓕₀ a y m) (fun ω => (greedy a)^[m] (y ω)) (lam m))
    (m r : ℕ) {Φ : Ω → ℝ → ℝ} (hΦ : Measurable fun q : Past (past 𝓕₀ a y m) × ℝ => Φ q.1 q.2) :
    Measurable[past 𝓕₀ a y (m + r)] (dev a y lam m r Φ) := by
  have h1 : Measurable[past 𝓕₀ a y m] fun ω => ∫ v, Φ ω (trunc a r v) ∂(ofLaw (lam m ω)) :=
    measurable_mean (hlam m).measurable
      (hΦ.comp (measurable_fst.prodMk ((measurable_trunc r).comp measurable_snd)))
  have h2 : Measurable (fun ω : Past (past 𝓕₀ a y (m + r)) =>
      (toPast (past 𝓕₀ a y m) ω, trunc a r ((greedy a)^[m] (y ω)))) :=
    Measurable.prodMk (fun s hs => past_mono (Nat.le_add_right m r) s hs) (measurable_trunc_iterate m r)
  exact (hΦ.comp h2).sub (h1.mono (past_mono (Nat.le_add_right m r)) le_rfl)

/-- **Averages of deviations vanish.** -/
theorem ae_tendsto_avg_dev (h₀ : 𝓕₀ ≤ mΩ) (hy : Measurable y)
    (hlam : ∀ m, IsCondLaw P (past 𝓕₀ a y m) (fun ω => (greedy a)^[m] (y ω)) (lam m))
    {E : Type*} [MeasurableSpace E] {x : Ω → E} {κ : Kernel E Ω} [IsMarkovKernel κ]
    (hκ : κ ∘ₘ (P.map x) = P) {m r : ℕ → ℕ} {s : ℕ} (hs : ∀ k l, k + s ≤ l → m k + r k ≤ m l)
    {Φ : ℕ → Ω → ℝ → ℝ} {C : ℝ}
    (hΦ : ∀ k, Measurable fun q : Past (past 𝓕₀ a y (m k)) × ℝ => Φ k q.1 q.2)
    (hC : ∀ k ω v, |Φ k ω v| ≤ C) :
    ∀ᵐ u ∂(P.map x), Tendsto (fun N => avg κ N u (fun k => dev a y lam (m k) (r k) (Φ k))) atTop (𝓝 0) := by
  have hdm := fun k => measurable_dev hlam (m k) (r k) (hΦ k)
  have hYm : ∀ k, Measurable fun ω => (greedy a)^[k] (y ω) := fun k => (measurable_iterate_greedy k).comp hy
  have hdb : ∀ k ω, |dev a y lam (m k) (r k) (Φ k) ω| ≤ 2 * C := fun k ω => by
    refine (abs_sub _ _).trans ?_
    have h1 := hC k ω (trunc a (r k) ((greedy a)^[m k] (y ω)))
    have h2 := abs_mean_le (L := lam (m k) ω) fun v => hC k ω (trunc a (r k) v)
    linarith
  refine ae_tendsto_avg_kernel (s := s) (C := 2 * C) hκ
    (ξ := fun k => dev a y lam (m (k + 1)) (r (k + 1)) (Φ (k + 1)))
    (fun k => (hdm _).mono (past_le h₀ hy _) le_rfl) (fun k ω => hdb _ ω) fun k l hkl => ?_
  have hkl' := hs (k + 1) (l + 1) (by omega)
  set η : Past (past 𝓕₀ a y (m (l + 1))) → ℝ := dev a y lam (m (k + 1)) (r (k + 1)) (Φ (k + 1)) with hη
  have hηm : Measurable η := (hdm (k + 1)).mono (past_mono hkl') le_rfl
  set Ψ : Past (past 𝓕₀ a y (m (l + 1))) × ℝ → ℝ := fun q => η q.1 * Φ (l + 1) q.1 (trunc a (r (l + 1)) q.2) with hΨ
  have hΨm : Measurable Ψ := (hηm.comp measurable_fst).mul
    ((hΦ (l + 1)).comp (measurable_fst.prodMk ((measurable_trunc _).comp measurable_snd)))
  have hle := past_le (a := a) h₀ hy (m (l + 1))
  have h1 := integral_of_law (P := P) (S := toPast (past 𝓕₀ a y (m (l + 1)))) (fun s hs => hle s hs) (hYm (m (l + 1)))
    (lam := lam (m (l + 1))) (hlam (m (l + 1))).measurable
    (fun A hA B hB => (hlam (m (l + 1))).law A hA B hB) hΨm (C := 2 * C * C) (fun q => by
      simp only [hΨ]
      rw [abs_mul]
      exact mul_le_mul (hdb _ _) (hC _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hdb (k + 1) q.1)))
  have hb1 : ∀ ω, |η ω * Φ (l + 1) ω (trunc a (r (l + 1)) ((greedy a)^[m (l + 1)] (y ω)))| ≤ 2 * C * C :=
    fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hdb _ _) (hC _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hdb (k + 1) ω))
  have hb2 : ∀ ω, |η ω * ∫ v, Φ (l + 1) ω (trunc a (r (l + 1)) v) ∂(ofLaw (lam (m (l + 1)) ω))|
      ≤ 2 * C * C := fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hdb _ _) (abs_mean_le fun v => hC _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hdb (k + 1) ω))
  have hηm' : Measurable fun ω : Ω => η ω :=
    (hdm (k + 1)).mono (past_le h₀ hy _) le_rfl
  have hm3 : Measurable[past 𝓕₀ a y (m (l + 1))]
      fun ω => ∫ v, Φ (l + 1) ω (trunc a (r (l + 1)) v) ∂(ofLaw (lam (m (l + 1)) ω)) :=
    measurable_mean (Φ := fun ω v => Φ (l + 1) ω (trunc a (r (l + 1)) v)) (hlam (m (l + 1))).measurable
      ((hΦ (l + 1)).comp (measurable_fst.prodMk ((measurable_trunc _).comp measurable_snd)))
  have hm2 : Measurable fun ω => ∫ v, Φ (l + 1) ω (trunc a (r (l + 1)) v) ∂(ofLaw (lam (m (l + 1)) ω)) :=
    hm3.mono hle le_rfl
  have hm1 : Measurable fun ω => Φ (l + 1) ω (trunc a (r (l + 1)) ((greedy a)^[m (l + 1)] (y ω))) := by
    have : (fun ω => Φ (l + 1) ω (trunc a (r (l + 1)) ((greedy a)^[m (l + 1)] (y ω))))
        = fun ω => dev a y lam (m (l + 1)) (r (l + 1)) (Φ (l + 1)) ω
          + ∫ v, Φ (l + 1) ω (trunc a (r (l + 1)) v) ∂(ofLaw (lam (m (l + 1)) ω)) := by
      ext ω; rw [dev]; ring
    rw [this]
    exact ((hdm _).mono (past_le h₀ hy _) le_rfl).add hm2
  have i1 := Integrable.of_bound (μ := P) (hηm'.mul hm1).aestronglyMeasurable _ (Eventually.of_forall hb1)
  have i2 := Integrable.of_bound (μ := P) (hηm'.mul hm2).aestronglyMeasurable _ (Eventually.of_forall hb2)
  have e : ∀ ω, dev a y lam (m (k + 1)) (r (k + 1)) (Φ (k + 1)) ω
      * dev a y lam (m (l + 1)) (r (l + 1)) (Φ (l + 1)) ω
      = η ω * Φ (l + 1) ω (trunc a (r (l + 1)) ((greedy a)^[m (l + 1)] (y ω)))
        - η ω * ∫ v, Φ (l + 1) ω (trunc a (r (l + 1)) v) ∂(ofLaw (lam (m (l + 1)) ω)) := fun ω => by
    rw [← mul_sub]; rfl
  simp only [e]
  refine (integral_sub i1 i2).trans (sub_eq_zero.2 (h1.trans ?_))
  refine (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  exact integral_const_mul (η ω) _

end average

end NormalityBeyondPisot
