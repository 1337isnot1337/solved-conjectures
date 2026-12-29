import Conjectures.NormalityBeyondPisot.SignedRigidity

/-!
# Twisted codes

An involution `σ` of the alphabet that preserves the weights and the ratios. Fair coins decide at
every place whether the letter is replaced by its partner. This preserves the law of the code. For
a fixed code `z` the law of the coded point of the twisted code is the fibre measure of `z`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift shift_splice measurable_shift map_shift)
open scoped ENNReal

namespace NormalityBeyondPisot

variable {K : ℕ}

/-- The law of independent fair coins. -/
noncomputable def coins : Measure (Code 2) := codeLaw fun _ => 1 / 2

lemma weights_coin : Weights (fun _ : Fin 2 => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by simp⟩

instance : IsProbabilityMeasure coins := weights_coin.isProbabilityMeasure_code

/-- The code with the letters at the places marked by `1` replaced by their partners. -/
def twist (σ : Fin K → Fin K) (z : Code K) (ε : Code 2) : Code K := fun i => if ε i = 1 then σ (z i) else z i

lemma measurable_twist (σ : Fin K → Fin K) : Measurable fun q : Code K × Code 2 => twist σ q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun q : Fin K × Fin 2 => if q.2 = 1 then σ q.1 else q.1 := measurable_of_countable _
  have h2 : Measurable fun q : Code K × Code 2 => (q.1 i, q.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact h1.comp h2

/-- The fibre measure, the law of the coded point of the twisted code. -/
noncomputable def fibre (r t : Fin K → ℝ) (σ : Fin K → Fin K) (z : Code K) : Measure ℝ :=
  coins.map fun ε => pt r t (twist σ z ε)

lemma measurable_pt_twist (r t : Fin K → ℝ) (σ : Fin K → Fin K) (z : Code K) :
    Measurable fun ε => pt r t (twist σ z ε) :=
  (measurable_pt r t).comp ((measurable_twist σ).comp (measurable_const.prodMk measurable_id))

instance (r t : Fin K → ℝ) (σ : Fin K → Fin K) (z : Code K) : IsProbabilityMeasure (fibre r t σ z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pt_twist r t σ z).aemeasurable).2 inferInstance

/-- A letterwise map that preserves the letter law preserves the law of the code. -/
lemma map_letters {p : Fin K → ℝ} (hp : Weights p) {φ : ℕ → Fin K → Fin K}
    (hφ : ∀ i, (letterLaw p).map (φ i) = letterLaw p) :
    (codeLaw p).map (fun z i => φ i (z i)) = codeLaw p := by
  have := hp.isProbabilityMeasure
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => letterLaw p) (f := φ) fun i => measurable_of_countable _
  simp only [hφ] at h
  exact h

lemma letterLaw_involution {p : Fin K → ℝ} {σ : Fin K → Fin K} (hσ : ∀ j, σ (σ j) = j) (hp : ∀ j, p (σ j) = p j) :
    (letterLaw p).map σ = letterLaw p := by
  have hm : Measurable σ := measurable_of_countable _
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hm hA, letterLaw, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_bijective σ (Function.Involutive.bijective hσ) (fun _ => by simp) fun j _ => ?_
  rw [hp, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ (hm hA), Measure.dirac_apply' _ hA]
  rfl

/-- The first letter of a random code is independent of the rest. -/
lemma codeLaw_apply {p : Fin K → ℝ} (hp : Weights p) {A : Set (Code K)} (hA : MeasurableSet A) :
    codeLaw p A = ∑ j, ENNReal.ofReal (p j) * codeLaw p {z | splice (fun _ => j) 1 z ∈ A} := by
  have h0 := hp.isProbabilityMeasure
  have h1 := hp.isProbabilityMeasure_code
  conv_lhs => rw [← map_splice hp 1, Measure.map_apply (measurable_splice 1) hA,
    Measure.prod_apply (measurable_splice 1 hA)]
  have e : ∀ z z' : Code K, splice z 1 z' = splice (fun _ => z 0) 1 z' := fun z z' => by
    ext i; unfold splice; split_ifs with h
    · rw [Nat.lt_one_iff.1 h]
    · rfl
  have h2 : ∀ z : Code K, codeLaw p (Prod.mk z ⁻¹' ((fun q : Code K × Code K => splice q.1 1 q.2) ⁻¹' A))
      = (fun j => codeLaw p {z' | splice (fun _ => j) 1 z' ∈ A}) (z 0) := fun z => by
    congr 1; ext z'; simp only [mem_preimage, mem_ofPred_eq]; rw [e]
  simp only [h2]
  have h6 : MeasurePreserving (fun z : Code K => z 0) (codeLaw p) (letterLaw p) :=
    measurePreserving_eval_infinitePi (fun _ => letterLaw p) 0
  rw [h6.lintegral_comp (f := fun j => codeLaw p {z' | splice (fun _ => j) 1 z' ∈ A}) (measurable_of_countable _),
    letterLaw, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- **An alphabet with an involution.** The involution `σ` preserves the weights and the ratios and
moves some letter. The maps `f_j u = r_j u + t_j` map `[-D, D]` into itself, and the images of
`[-D, D]` under `f_j` and `f_{σ j}` are `δ` apart if `σ j ≠ j`. -/
structure Twisted (p r t : Fin K → ℝ) (σ : Fin K → Fin K) (D δ : ℝ) : Prop where
  weights : Weights p
  ratio_ne : ∀ j, r j ≠ 0
  ratio_lt : ∀ j, |r j| < 1
  invol : ∀ j, σ (σ j) = j
  weight_eq : ∀ j, p (σ j) = p j
  ratio_eq : ∀ j, r (σ j) = r j
  moves : ∃ j, σ j ≠ j
  nonneg : 0 ≤ D
  maps : ∀ j u, |u| ≤ D → |r j * u + t j| ≤ D
  pos : 0 < δ
  sep : ∀ j, σ j ≠ j → ∀ u v, |u| ≤ D → |v| ≤ D → δ ≤ |(r j * u + t j) - (r (σ j) * v + t (σ j))|

lemma pt_step {r t : Fin K → ℝ} (hr : Contracting r) (z : Code K) :
    pt r t z = r (z 0) * pt r t (shift 1 z) + t (z 0) := by
  rw [pt_eq hr t z 1]
  simp only [scale, PisotRajchmanNormality.trans, Finset.prod_range_one, Finset.sum_range_one, Finset.range_zero,
    Finset.prod_empty, one_mul]
  exact add_comm _ _

namespace Twisted

variable {p r t : Fin K → ℝ} {σ : Fin K → Fin K} {D δ : ℝ} (H : Twisted p r t σ D δ)
include H

/-- The coded points stay in the invariant interval. -/
lemma pt_le (z : Code K) : |pt r t z| ≤ D := by
  obtain ⟨c, B, hc0, hc1, hB, hsc, -, hpt⟩ := exists_code_bounds (r := r) H.ratio_lt t
  have h1 : ∀ n, ∀ z : Code K, |pt r t z| ≤ D + c ^ n * B := by
    intro n
    have key : ∀ n, ∀ z : Code K, |pt r t z| ≤ D + |scale r z n| * B := by
      intro n
      induction n with
      | zero => intro z; simp only [scale, Finset.range_zero, Finset.prod_empty, abs_one, one_mul]; linarith [hpt z, H.nonneg]
      | succ n ih =>
        intro z
        set y := pt r t (shift 1 z) with hy
        set y' := max (-D) (min D y) with hy'
        have h2 := ih (shift 1 z)
        have h3 : |y'| ≤ D := abs_le.2 ⟨le_max_left _ _, max_le (by linarith [H.nonneg]) (min_le_left _ _)⟩
        have h4 : |y - y'| ≤ |scale r (shift 1 z) n| * B := by
          have h5 := abs_le.1 h2
          have h6 : 0 ≤ |scale r (shift 1 z) n| * B := by positivity
          rw [hy', abs_le]
          rcases le_total D y with h | h
          · rw [min_eq_left h, max_eq_right (by linarith [H.nonneg])]; constructor <;> linarith [h5.2]
          · rw [min_eq_right h]
            rcases le_total (-D) y with h' | h'
            · rw [max_eq_right h']; constructor <;> linarith
            · rw [max_eq_left h']; constructor <;> linarith [h5.1]
        have h7 : scale r z (n + 1) = r (z 0) * scale r (shift 1 z) n := by
          rw [scale, Finset.prod_range_succ', mul_comm, scale]
          congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [shift, add_comm]
        rw [pt_step H.ratio_lt, h7, abs_mul, mul_assoc]
        have h8 : r (z 0) * y + t (z 0) = (r (z 0) * y' + t (z 0)) + r (z 0) * (y - y') := by ring
        rw [← hy, h8]
        refine (abs_add_le _ _).trans (add_le_add (H.maps _ _ h3) ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    intro z
    exact (key n z).trans (by gcongr; exact hsc z n)
  have h2 : Tendsto (fun n => D + c ^ n * B) atTop (𝓝 (D + 0 * B)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const B).const_add D
  rw [zero_mul, add_zero] at h2
  exact ge_of_tendsto' h2 fun n => h1 n z

lemma fibre_ae (z : Code K) : ∀ᵐ x ∂(fibre r t σ z), |x| ≤ D :=
  (ae_map_iff (measurable_pt_twist r t σ z).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
    (Eventually.of_forall fun _ => H.pt_le _)

/-- **Twisting preserves the law of the code.** -/
lemma map_twist : ((codeLaw p).prod coins).map (fun q => twist σ q.1 q.2) = codeLaw p := by
  have h0 := H.weights.isProbabilityMeasure_code
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_twist σ) hA, Measure.prod_apply_symm (measurable_twist σ hA)]
  have h1 : ∀ ε : Code 2, codeLaw p ((fun z => (z, ε)) ⁻¹' ((fun q : Code K × Code 2 => twist σ q.1 q.2) ⁻¹' A))
      = codeLaw p A := fun ε => by
    have h2 := map_letters H.weights (φ := fun i j => if ε i = 1 then σ j else j) fun i => by
      by_cases h : ε i = 1
      · simp only [h, ite_true]; exact letterLaw_involution H.invol H.weight_eq
      · simp only [h, ite_false]; exact Measure.map_id
    have h3 : Measurable fun (z : Code K) i => if ε i = 1 then σ (z i) else z i :=
      measurable_pi_iff.2 fun i => (measurable_of_countable fun j => if ε i = 1 then σ j else j).comp
        (measurable_pi_apply i)
    conv_rhs => rw [← h2, Measure.map_apply h3 hA]
    rfl
  simp only [h1, lintegral_const, measure_univ, mul_one]

/-- The fibre measure is the same for all twisted codes. -/
lemma fibre_twist (z : Code K) (ε : Code 2) : fibre r t σ (twist σ z ε) = fibre r t σ z := by
  have h2 := map_letters weights_coin (φ := fun i j => ε i + j) fun i => by
    have h3 : ∀ e : Fin 2, (letterLaw fun _ : Fin 2 => (1 / 2 : ℝ)).map (fun j => e + j) = letterLaw fun _ => 1 / 2 :=
      fun e => letterLaw_involution (σ := fun j => e + j) (by fin_cases e <;> decide) fun _ => rfl
    exact h3 _
  have h3 : Measurable fun (z : Code 2) (i : ℕ) => ε i + z i :=
    measurable_pi_iff.2 fun i => (measurable_of_countable fun j => ε i + j).comp (measurable_pi_apply i)
  have e : (fun ε' => pt r t (twist σ (twist σ z ε) ε')) = (fun ε' => pt r t (twist σ z ε')) ∘ fun ε' i => ε i + ε' i := by
    ext1 ε'
    simp only [Function.comp_apply]
    congr 1; ext1 i
    have : ∀ (a b : Fin 2) (j : Fin K), (if b = 1 then σ (if a = 1 then σ j else j) else if a = 1 then σ j else j)
        = if a + b = 1 then σ j else j := by
      intro a b j
      fin_cases a <;> fin_cases b <;> simp [H.invol]
    exact this (ε i) (ε' i) (z i)
  rw [fibre, e, ← Measure.map_map (measurable_pt_twist r t σ z) h3]
  exact congrArg _ h2

/-- **One step of the fibre measure.** -/
lemma fibre_apply (z : Code K) {A : Set ℝ} (hA : MeasurableSet A) :
    fibre r t σ z A = 2⁻¹ * fibre r t σ (shift 1 z) {u | r (z 0) * u + t (z 0) ∈ A}
      + 2⁻¹ * fibre r t σ (shift 1 z) {u | r (σ (z 0)) * u + t (σ (z 0)) ∈ A} := by
  have hm := measurable_pt_twist r t σ z
  have hf : ∀ j : Fin K, MeasurableSet {u : ℝ | r j * u + t j ∈ A} := fun j =>
    (by fun_prop : Measurable fun u : ℝ => r j * u + t j) hA
  rw [fibre, Measure.map_apply hm hA, coins, codeLaw_apply weights_coin (hm hA), Fin.sum_univ_two]
  have h1 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hstep : ∀ (j : Fin 2) (ε : Code 2), pt r t (twist σ z (splice (fun _ => j) 1 ε))
      = r (if j = 1 then σ (z 0) else z 0) * pt r t (twist σ (shift 1 z) ε) + t (if j = 1 then σ (z 0) else z 0) := by
    intro j ε
    rw [pt_step H.ratio_lt]
    have h2 : shift 1 (twist σ z (splice (fun _ => j) 1 ε)) = twist σ (shift 1 z) ε := by
      ext1 i; simp only [shift, twist, splice_add]
    have h3 : twist σ z (splice (fun _ => j) 1 ε) 0 = if j = 1 then σ (z 0) else z 0 := by
      simp only [twist, splice_lt zero_lt_one]
    rw [h2, h3]
  rw [h1, fibre, coins, Measure.map_apply (measurable_pt_twist _ _ _ _) (hf _),
    Measure.map_apply (measurable_pt_twist _ _ _ _) (hf _)]
  simp only [mem_preimage, hstep]
  simp only [zero_ne_one, ite_false, ite_true]
  rfl

end Twisted

end NormalityBeyondPisot
