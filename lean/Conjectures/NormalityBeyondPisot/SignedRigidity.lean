import Conjectures.NormalityBeyondPisot.Rigidity

/-!
# Signs over a Bernoulli shift

The shift on codes together with the parity of the number of maps of negative ratio. The parity has
the uniform law if some ratio is negative, and is constant otherwise. The product is ergodic, and
unimodular cocycles over it are rigid.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift measurable_shift)
open scoped ENNReal

namespace NormalityBeyondPisot

variable {K : ℕ}

/-- Whether the ratio of the letter is negative. -/
noncomputable def isNeg (r : Fin K → ℝ) (j : Fin K) : Bool := decide (r j < 0)

/-- The shift together with the parity of the number of negative ratios. -/
noncomputable def signShift (r : Fin K → ℝ) (q : Code K × Bool) : Code K × Bool :=
  (shift 1 q.1, xor q.2 (isNeg r (q.1 0)))

open Classical in
/-- The law of the parity. -/
noncomputable def signLaw (r : Fin K → ℝ) : Measure Bool :=
  if ∃ j, r j < 0 then (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) else Measure.dirac false

/-- The parities that occur. -/
def Occurs (r : Fin K → ℝ) (s : Bool) : Prop := s = false ∨ ∃ j, r j < 0

variable (r : Fin K → ℝ)

instance : IsProbabilityMeasure (signLaw r) := by
  unfold signLaw
  split_ifs
  · constructor
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · infer_instance

lemma measurable_signShift : Measurable (signShift r) :=
  ((measurable_shift 1).comp measurable_fst).prodMk
    ((measurable_of_countable fun q : Bool × Fin K => xor q.1 (isNeg r q.2)).comp
      (measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst)))

lemma signLaw_xor (j : Fin K) : (signLaw r).map (fun s => xor s (isNeg r j)) = signLaw r := by
  have hm : ∀ t : Bool, Measurable fun s : Bool => xor s t := fun t => measurable_of_countable _
  unfold signLaw
  split_ifs with h
  · rw [Measure.map_smul _ (hm _).aemeasurable, Measure.map_add _ _ (hm _), Measure.map_dirac' (hm _),
      Measure.map_dirac' (hm _)]
    cases isNeg r j
    · simp
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]; rw [add_comm]
  · have : isNeg r j = false := by simp only [isNeg, decide_eq_false_iff_not]; exact fun h' => h ⟨j, h'⟩
    rw [this, Measure.map_dirac' (hm _)]; rfl

variable {r} {p : Fin K → ℝ} (hp : Weights p)

include hp in
lemma ae_sign_iff {P : Code K × Bool → Prop} (hP : MeasurableSet {q | P q}) :
    (∀ᵐ q ∂((codeLaw p).prod (signLaw r)), P q) ↔ ∀ s, Occurs r s → ∀ᵐ z ∂(codeLaw p), P (z, s) := by
  have hm : ∀ s : Bool, Measurable fun z : Code K => (z, s) := fun s => measurable_id.prodMk measurable_const
  have hf := hp.isProbabilityMeasure_code
  unfold signLaw
  split_ifs with h
  · rw [Measure.prod_smul_right, Measure.prod_add, Measure.prod_dirac, Measure.prod_dirac,
      Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top), ae_add_measure_iff,
      ae_map_iff (hm _).aemeasurable hP, ae_map_iff (hm _).aemeasurable hP]
    exact ⟨fun h1 s _ => by cases s; exacts [h1.1, h1.2], fun h1 => ⟨h1 _ (Or.inl rfl), h1 _ (Or.inr h)⟩⟩
  · rw [Measure.prod_dirac, ae_map_iff (hm _).aemeasurable hP]
    exact ⟨fun h1 s hs => by rcases hs with rfl | hs; exacts [h1, absurd hs h], fun h1 => h1 _ (Or.inl rfl)⟩

include hp in
lemma measurePreserving_signShift :
    MeasurePreserving (signShift r) ((codeLaw p).prod (signLaw r)) ((codeLaw p).prod (signLaw r)) := by
  have hf := hp.isProbabilityMeasure_code
  refine (measurePreserving_shift hp 1).skew_product (g := fun z s => xor s (isNeg r (z 0))) ?_
    (Eventually.of_forall fun z => signLaw_xor r (z 0))
  exact measurable_snd.comp (measurable_signShift r)

variable {c : Fin K → ℂ} (hc : ∀ j, ‖c j‖ = 1) {G : Code K × Bool → ℂ} (hG : Measurable G) {C : ℝ}
  (hGC : ∀ q, ‖G q‖ ≤ C)
  (hcoc : ∀ᵐ q ∂((codeLaw p).prod (signLaw r)), G (signShift r q) = c (q.1 0) * G q)
include hp hc hG hGC hcoc

/-- **Rigidity of cocycles over the signed shift.** -/
theorem signed_rigidity : ((∃ j, c j ^ 2 ≠ 1) → ∀ᵐ q ∂((codeLaw p).prod (signLaw r)), G q = 0) ∧
    ((∀ j, c j = 1) → ∃ a : ℂ, ∀ᵐ q ∂((codeLaw p).prod (signLaw r)), G q = a) := by
  have hset : ∀ a : ℂ, MeasurableSet {q | G q = a} := fun a => hG (measurableSet_singleton a)
  have hGs : ∀ s, Measurable fun z => G (z, s) := fun s => hG.comp (measurable_id.prodMk measurable_const)
  have hcocs : ∀ s, Occurs r s → ∀ᵐ z ∂(codeLaw p),
      G (shift 1 z, xor s (isNeg r (z 0))) = c (z 0) * G (z, s) := (ae_sign_iff hp (measurableSet_eq_fun (hG.comp (measurable_signShift r))
    (((measurable_of_countable c).comp ((measurable_pi_apply 0).comp measurable_fst)).mul hG))).1 hcoc
  simp only [ae_sign_iff hp (hset _)]
  by_cases hneg : ∃ j, r j < 0
  · -- the even and the odd part
    set sg : Fin K → ℂ := fun j => if isNeg r j then -1 else 1 with hsg
    have hc' : ∀ j, ‖c j * sg j‖ = 1 := fun j => by
      rw [norm_mul, hc, one_mul, hsg]; simp only; split_ifs <;> simp
    have h0 := hcocs false (Or.inl rfl)
    have h1 := hcocs true (Or.inr hneg)
    have hE := cocycle_rigidity hp hc (g := fun z => G (z, false) + G (z, true)) ((hGs _).add (hGs _)) (C := C + C)
      (fun z => (norm_add_le _ _).trans (add_le_add (hGC _) (hGC _))) (by
        filter_upwards [h0, h1] with z h2 h3
        cases hs : isNeg r (z 0)
        · simp only [hs, Bool.xor_false] at h2 h3; rw [h2, h3]; ring
        · simp only [hs, Bool.xor_true, Bool.not_false, Bool.not_true] at h2 h3; rw [h2, h3]; ring)
    have hO := cocycle_rigidity hp hc' (g := fun z => G (z, false) - G (z, true)) ((hGs _).sub (hGs _)) (C := C + C)
      (fun z => (norm_sub_le _ _).trans (add_le_add (hGC _) (hGC _))) (by
        filter_upwards [h0, h1] with z h2 h3
        cases hs : isNeg r (z 0)
        · simp only [hs, Bool.xor_false] at h2 h3; rw [h2, h3]; simp [hsg, hs]; ring
        · simp only [hs, Bool.xor_true, Bool.not_false, Bool.not_true] at h2 h3; rw [h2, h3]; simp [hsg, hs]; ring)
    constructor
    · rintro ⟨j, hj⟩ s -
      have h2 := hE.2.resolve_right fun h => hj (by rw [h j, one_pow])
      have h3 := hO.2.resolve_right fun h => hj (by
        have h4 := h j
        have h5 : sg j ^ 2 = 1 := by simp only [hsg]; split_ifs <;> norm_num
        have h6 : (c j * sg j) ^ 2 = 1 := by rw [h4, one_pow]
        rwa [mul_pow, h5, mul_one] at h6)
      filter_upwards [h2, h3] with z h4 h5
      cases s
      · linear_combination (h4 + h5) / 2
      · linear_combination (h4 - h5) / 2
    · intro hall
      obtain ⟨a, ha⟩ := hE.1
      obtain ⟨j, hj⟩ := hneg
      have h3 := hO.2.resolve_right fun h => by
        have h4 := h j
        have h5 : isNeg r j = true := decide_eq_true hj
        rw [hall, one_mul, hsg] at h4
        simp only [h5, ite_true] at h4
        norm_num at h4
      refine ⟨a / 2, fun s _ => ?_⟩
      filter_upwards [ha, h3] with z h4 h5
      cases s
      · linear_combination (h4 + h5) / 2
      · linear_combination (h4 - h5) / 2
  · have hocc : ∀ s, Occurs r s → s = false := fun s hs => hs.resolve_right hneg
    have hsn : ∀ j, isNeg r j = false := fun j => by
      simp only [isNeg, decide_eq_false_iff_not]; exact fun h' => hneg ⟨j, h'⟩
    have hR := cocycle_rigidity hp hc (hGs false) (fun z => hGC _) (by
      filter_upwards [hcocs false (Or.inl rfl)] with z h2
      simpa only [hsn, Bool.xor_false] using h2)
    constructor
    · rintro ⟨j, hj⟩ s hs
      rw [hocc s hs]
      exact hR.2.resolve_right fun h => hj (by rw [h j, one_pow])
    · intro _
      obtain ⟨a, ha⟩ := hR.1
      exact ⟨a, fun s hs => by rw [hocc s hs]; exact ha⟩

omit hc hG hGC hcoc in
/-- **The signed shift is ergodic.** -/
theorem ergodic_signShift : Ergodic (signShift r) ((codeLaw p).prod (signLaw r)) := by
  refine Ergodic.of_preimage_eq (measurePreserving_signShift hp) fun S hS hinv => ?_
  obtain ⟨a, ha⟩ := (signed_rigidity hp (c := fun _ => 1) (fun _ => by simp) (G := S.indicator fun _ => 1)
    (measurable_const.indicator hS) (C := 1) (fun q => by
      refine (norm_indicator_le_norm_self _ _).trans ?_; simp) (Eventually.of_forall fun q => by
      have h1 : signShift r q ∈ S ↔ q ∈ S := by rw [← mem_preimage, hinv]
      by_cases hq : q ∈ S
      · rw [indicator_of_mem hq, indicator_of_mem (h1.2 hq), one_mul]
      · rw [indicator_of_notMem hq, indicator_of_notMem fun h => hq (h1.1 h), one_mul])).2 fun _ => rfl
  refine eventuallyConst_pred.2 ?_
  by_cases h : a = 1
  · left
    filter_upwards [ha] with q hq
    by_contra hn
    rw [indicator_of_notMem hn, h] at hq
    exact zero_ne_one hq
  · right
    filter_upwards [ha] with q hq hn
    rw [indicator_of_mem hn] at hq
    exact h hq.symm

end NormalityBeyondPisot
