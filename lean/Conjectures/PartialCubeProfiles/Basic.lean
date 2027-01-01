import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Simple random walk on the integer lattice

The step space and its law, the splitting of a path at a fixed time, and the maximal inequality for
nonnegative processes whose conditional mean does not increase. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

/-- A site of the lattice. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- One step: an axis and a sign. -/
abbrev Dir (d : ℕ) := Fin d × Bool

/-- A sequence of steps. -/
abbrev Steps (d : ℕ) := ℕ → Dir d

variable {d : ℕ}

/-- The unit vector of a step. -/
def vec (e : Dir d) : Site d := Pi.single e.1 (if e.2 then 1 else -1)

/-- The position after `n` steps, starting from `0`. -/
def pos (ω : Steps d) (n : ℕ) : Site d := ∑ k ∈ Finset.range n, vec (ω k)

section law
variable [NeZero d]

/-- A uniformly chosen step. -/
noncomputable def coin (d : ℕ) [NeZero d] : Measure (Dir d) :=
  (2 * d : ℝ≥0∞)⁻¹ • Measure.count

/-- The law of independent uniform steps. -/
noncomputable def W (d : ℕ) [NeZero d] : Measure (Steps d) := Measure.infinitePi fun _ : ℕ => coin d

instance : IsProbabilityMeasure (coin d) := ⟨by
  have h : (2 * d : ℝ≥0∞) ≠ 0 := by simpa using NeZero.ne d
  have h2 : (2 * d : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  simp only [coin, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [show ((((d * 2 : ℕ) : ℕ∞)) : ℝ≥0∞) = 2 * d by push_cast; ring]
  exact ENNReal.inv_mul_cancel h h2⟩
instance : IsProbabilityMeasure (W d) := by unfold W; infer_instance

/-- The probability of an event, as a real number. -/
noncomputable def Pr (A : Set (Steps d)) : ℝ := (W d).real A

end law

/-- The average over the `2d` steps. -/
noncomputable def avg (g : Dir d → ℝ) : ℝ := (∑ e, g e) / (2 * d)

lemma avg_mono {g h : Dir d → ℝ} (H : ∀ e, g e ≤ h e) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => H e) (by positivity)

lemma avg_add (g h : Dir d → ℝ) : avg (fun e => g e + h e) = avg g + avg h := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (g h : Dir d → ℝ) : avg (fun e => g e - h e) = avg g - avg h := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_mul_left (c : ℝ) (g : Dir d → ℝ) : avg (fun e => c * g e) = c * avg g := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_nonneg {g : Dir d → ℝ} (H : ∀ e, 0 ≤ g e) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun e _ => H e) (by positivity)

/-- Drop `k` steps. -/
def shift (k : ℕ) (ω : Steps d) : Steps d := fun n => ω (k + n)

/-- Use `k` steps of `ω`, then `ω'`. -/
def splice (k : ℕ) (ω ω' : Steps d) : Steps d := fun n => if n < k then ω n else ω' (n - k)

@[simp] lemma shift_splice (k : ℕ) (ω ω' : Steps d) : shift k (splice k ω ω') = ω' := by
  funext n; simp [shift, splice]

@[simp] lemma splice_shift (k : ℕ) (ω : Steps d) : splice k ω (shift k ω) = ω := by
  funext n; by_cases h : n < k
  · simp [splice, h]
  · simp [splice, h, shift, Nat.add_sub_cancel' (not_lt.1 h)]

lemma splice_splice (j k : ℕ) (ω ω' ω'' : Steps d) :
    splice j ω (splice k ω' ω'') = splice (j + k) (splice j ω ω') ω'' := by
  funext n
  simp only [splice]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

@[simp] lemma pos_zero (ω : Steps d) : pos ω 0 = 0 := rfl

lemma pos_succ (ω : Steps d) (n : ℕ) : pos ω (n + 1) = pos ω n + vec (ω n) := by
  simp [pos, Finset.sum_range_succ]

lemma pos_add (ω : Steps d) (k n : ℕ) : pos ω (k + n) = pos ω k + pos (shift k ω) n := by
  simp [pos, Finset.sum_range_add, shift]

lemma pos_splice_le {k n : ℕ} (h : n ≤ k) (ω ω' : Steps d) : pos (splice k ω ω') n = pos ω n := by
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [splice, (Finset.mem_range.1 hi).trans_le h]

lemma pos_splice_add (k n : ℕ) (ω ω' : Steps d) :
    pos (splice k ω ω') (k + n) = pos ω k + pos ω' n := by
  rw [pos_add, shift_splice, pos_splice_le le_rfl]

/-- `f` depends only on the first `k` steps. -/
def Dep {α : Type*} (k : ℕ) (f : Steps d → α) : Prop :=
  ∀ ω ω', (∀ i < k, ω i = ω' i) → f ω = f ω'

lemma Dep.mono {α : Type*} {k l : ℕ} (hkl : k ≤ l) {f : Steps d → α} (h : Dep k f) : Dep l f :=
  fun ω ω' H => h ω ω' fun i hi => H i (hi.trans_le hkl)

lemma Dep.comp {α β : Type*} {k : ℕ} {f : Steps d → α} (h : Dep k f) (g : α → β) :
    Dep k fun ω => g (f ω) := fun ω ω' H => congrArg g (h ω ω' H)

lemma Dep.comp2 {α β γ : Type*} {k : ℕ} {f : Steps d → α} {f' : Steps d → β} (h : Dep k f)
    (h' : Dep k f') (g : α → β → γ) : Dep k fun ω => g (f ω) (f' ω) := fun ω ω' H => by
  beta_reduce; rw [h ω ω' H, h' ω ω' H]

lemma dep_const {α : Type*} (k : ℕ) (a : α) : Dep (d := d) k fun _ => a := fun _ _ _ => rfl

lemma Dep.pi {α ι : Type*} {k : ℕ} {f : ι → Steps d → α} (h : ∀ i, Dep k (f i)) :
    Dep k fun ω i => f i ω := fun ω ω' H => funext fun i => h i ω ω' H

lemma Dep.sum {ι : Type*} {k : ℕ} {s : Finset ι} {f : ι → Steps d → ℝ} (h : ∀ i ∈ s, Dep k (f i)) :
    Dep k fun ω => ∑ i ∈ s, f i ω := fun ω ω' H => Finset.sum_congr rfl fun i hi => h i hi ω ω' H

lemma Dep.prod {ι : Type*} {k : ℕ} {s : Finset ι} {f : ι → Steps d → ℝ} (h : ∀ i ∈ s, Dep k (f i)) :
    Dep k fun ω => ∏ i ∈ s, f i ω := fun ω ω' H => Finset.prod_congr rfl fun i hi => h i hi ω ω' H

lemma Dep.splice {α : Type*} {k : ℕ} {f : Steps d → α} (h : Dep k f) (ω ω' : Steps d) :
    f (splice k ω ω') = f ω := h _ _ fun i hi => by simp [PartialCubeProfiles.splice, hi]

lemma Dep.splice_right {α : Type*} {j k : ℕ} {f : Steps d → α} (h : Dep (j + k) f) (ω : Steps d) :
    Dep k fun ω' => f (PartialCubeProfiles.splice j ω ω') := fun ω₁ ω₂ H => h _ _ fun i hi => by
  simp only [PartialCubeProfiles.splice]; split_ifs
  · rfl
  · exact H _ (by omega)

lemma Dep.shift {α : Type*} {j k : ℕ} {f : Steps d → α} (h : Dep k f) :
    Dep (j + k) fun ω => f (PartialCubeProfiles.shift j ω) := fun ω₁ ω₂ H => h _ _ fun i hi =>
  H _ (by omega)

lemma dep_pos {k n : ℕ} (h : n ≤ k) : Dep (d := d) k fun ω => pos ω n := fun ω ω' H =>
  Finset.sum_congr rfl fun i hi => by rw [H i ((Finset.mem_range.1 hi).trans_le h)]

/-- The prefix of length `k`. -/
def pre (k : ℕ) (ω : Steps d) : Fin k → Dir d := fun i => ω i

lemma measurable_pre (k : ℕ) : Measurable (pre (d := d) k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

lemma measurable_shift (k : ℕ) : Measurable (shift (d := d) k) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (k + n)

section law
variable [NeZero d]

instance : Inhabited (Dir d) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true)⟩

lemma d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))

@[simp] lemma avg_const (c : ℝ) : avg (d := d) (fun _ => c) = c := by
  have := d_pos (d := d)
  simp [avg, Finset.card_univ]; field_simp

lemma coin_real (e : Dir d) : (coin d).real {e} = 1 / (2 * d) := by
  simp [Measure.real, coin]

lemma integral_coin (g : Dir d → ℝ) : ∫ e, g e ∂(coin d) = avg g := by
  rw [integral_fintype (Integrable.of_finite)]
  simp_rw [coin_real, smul_eq_mul, avg, ← Finset.mul_sum]; ring

lemma Dep.factor {α : Type*} {k : ℕ} {f : Steps d → α} (h : Dep k f) :
    f = (fun v : Fin k → Dir d => f fun n => if hn : n < k then v ⟨n, hn⟩ else default) ∘ pre k := by
  funext ω
  exact h _ _ fun i hi => by simp [pre, hi]

lemma Dep.measurable {α : Type*} [MeasurableSpace α] {k : ℕ} {f : Steps d → α} (h : Dep k f) :
    Measurable f := by
  rw [h.factor]; exact (measurable_of_finite _).comp (measurable_pre k)

lemma Dep.integrable {k : ℕ} {f : Steps d → ℝ} (h : Dep k f) : Integrable f (W d) := by
  rw [h.factor]
  exact Integrable.comp_measurable Integrable.of_finite (measurable_pre k)

lemma Dep.measurableSet {k : ℕ} {p : Steps d → Prop} (h : Dep k p) : MeasurableSet {ω | p ω} :=
  h.measurable (measurableSet_singleton True) |>.congr (by ext; simp)

lemma Dep.bounded {k : ℕ} {f : Steps d → ℝ} (h : Dep k f) : ∃ C, ∀ ω, |f ω| ≤ C := by
  rw [h.factor]
  obtain ⟨C, hC⟩ := (Set.finite_range fun v : Fin k → Dir d =>
    |f fun n => if hn : n < k then v ⟨n, hn⟩ else default|).bddAbove
  exact ⟨C, fun ω => hC ⟨_, rfl⟩⟩

omit [NeZero d] in
lemma measurable_splice (k : ℕ) : Measurable fun p : Steps d × Steps d => splice k p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n < k
  · simp only [splice, h, ite_true]; fun_prop
  · simp only [splice, h, ite_false]; fun_prop

lemma W_box (s : Finset ℕ) (t : ℕ → Set (Dir d)) :
    W d (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, coin d (t i) :=
  Measure.infinitePi_pi (μ := fun _ : ℕ => coin d) fun _ _ => (Set.toFinite _).measurableSet

/-- A prefix of length `k` and the remaining steps are independent. -/
lemma mp_splice (k : ℕ) :
    MeasurePreserving (fun p : Steps d × Steps d => splice k p.1 p.2) ((W d).prod (W d)) (W d) := by
  refine ⟨measurable_splice k, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => coin d) fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice k)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun p : Steps d × Steps d => splice k p.1 p.2) ⁻¹' (Set.pi (s : Set ℕ) t) =
      (Set.pi ((s.filter (· < k) : Finset ℕ) : Set ℕ) t) ×ˢ
      (Set.pi (((s.filter (¬ · < k)).image (· - k) : Finset ℕ) : Set ℕ) fun i => t (i + k)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · intro H
      refine ⟨fun i hi => by simpa [hi.2] using H i hi.1, ?_⟩
      rintro i ⟨j, hj, rfl⟩
      have := H j hj.1
      rw [ite_eq_right hj.2] at this
      rwa [Nat.sub_add_cancel (by omega)]
    · rintro ⟨H1, H2⟩ i hi
      by_cases hk : i < k
      · rw [ite_eq_left hk]; exact H1 i ⟨hi, hk⟩
      · rw [ite_eq_right hk]
        have := H2 (i - k) ⟨i, ⟨hi, hk⟩, rfl⟩
        rwa [Nat.sub_add_cancel (by omega)] at this
  rw [h, Measure.prod_prod, W_box, W_box, Finset.prod_image,
    ← Finset.prod_filter_mul_prod_filter_not s (· < k)]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2
    rw [Nat.sub_add_cancel (by omega)]
  · intro i hi j hj hij
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    simp only at hij
    omega

lemma integral_splice {f : Steps d → ℝ} (hf : Integrable f (W d)) (k : ℕ) :
    ∫ ω, f ω ∂(W d) = ∫ ω, ∫ ω', f (splice k ω ω') ∂(W d) ∂(W d) := by
  have h := mp_splice (d := d) k
  have e : ∫ ω, f ω ∂(W d) = ∫ p : Steps d × Steps d, f (splice k p.1 p.2) ∂((W d).prod (W d)) := by
    conv_lhs => rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.1)
  rw [e, integral_prod (fun p : Steps d × Steps d => f (splice k p.1 p.2))
    (h.integrable_comp_of_integrable hf)]

lemma integral_first (g : Dir d → ℝ) : ∫ ω, g (ω 0) ∂(W d) = avg g := by
  have h : MeasurePreserving (fun ω : Steps d => ω 0) (W d) (coin d) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => coin d) 0
  rw [← integral_coin, ← h.map_eq, integral_map h.measurable.aemeasurable]
  exact (measurable_of_finite g).aestronglyMeasurable

lemma mp_shift (k : ℕ) : MeasurePreserving (shift (d := d) k) (W d) (W d) := by
  refine ⟨measurable_shift k, ?_⟩
  have h := mp_splice (d := d) k
  conv_lhs => rw [← h.map_eq]
  rw [Measure.map_map (measurable_shift k) h.measurable]
  have : shift k ∘ (fun p : Steps d × Steps d => splice k p.1 p.2) = Prod.snd := by funext p; simp
  rw [this]; exact (measurePreserving_snd (μ := W d) (ν := W d)).map_eq

lemma Pr_shift (k : ℕ) {A : Set (Steps d)} (hA : MeasurableSet A) : Pr (shift k ⁻¹' A) = Pr A := by
  rw [Pr, Pr, (mp_shift k).measureReal_preimage hA.nullMeasurableSet]

lemma Pr_nonneg (A : Set (Steps d)) : 0 ≤ Pr A := measureReal_nonneg
lemma Pr_le_one (A : Set (Steps d)) : Pr A ≤ 1 := measureReal_le_one
lemma Pr_mono {A B : Set (Steps d)} (h : A ⊆ B) : Pr A ≤ Pr B := measureReal_mono h
lemma Pr_union (A B : Set (Steps d)) : Pr (A ∪ B) ≤ Pr A + Pr B := measureReal_union_le A B
lemma Pr_compl {A : Set (Steps d)} (h : MeasurableSet A) : Pr Aᶜ = 1 - Pr A :=
  probReal_compl_eq_one_sub h
lemma Pr_biUnion {β : Type*} (s : Finset β) (A : β → Set (Steps d)) :
    Pr (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, Pr (A i) := measureReal_biUnion_finset_le s A

lemma Pr_eq_integral {A : Set (Steps d)} (h : MeasurableSet A) :
    Pr A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂(W d) := by
  rw [integral_indicator h]; simp [Pr]

lemma Pr_splice {A : Set (Steps d)} (h : MeasurableSet A) (k : ℕ) :
    Pr A = ∫ ω, Pr {ω' | splice k ω ω' ∈ A} ∂(W d) := by
  rw [Pr_eq_integral h, integral_splice ((integrable_const 1).indicator h) k]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hm : MeasurableSet {ω' | splice k ω ω' ∈ A} :=
    (measurable_splice k).comp (measurable_const.prodMk measurable_id) h
  simp only [Pr_eq_integral hm]
  rfl

/-- An event of the first `k` steps and an event of the later steps are independent. -/
lemma Pr_indep {k : ℕ} {D A : Set (Steps d)} (hD : Dep k (· ∈ D)) (hA : MeasurableSet A) :
    Pr (D ∩ shift k ⁻¹' A) = Pr D * Pr A := by
  have hD' : MeasurableSet D := hD.measurableSet
  rw [Pr_splice (hD'.inter (measurable_shift k hA)) k, Pr_eq_integral hD',
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e : ∀ ω', (splice k ω ω' ∈ D ∩ shift k ⁻¹' A) ↔ (ω ∈ D ∧ ω' ∈ A) := fun ω' => by
    rw [mem_inter_iff, mem_preimage, shift_splice, hD.splice ω ω']
  simp only [e]
  by_cases h : ω ∈ D
  · rw [indicator_of_mem h]; simp [h]
  · rw [indicator_of_notMem h]; simp [h, Pr]

lemma Pr_iUnion_le {A : ℕ → Set (Steps d)} (hm : Monotone A) {c : ℝ} (h : ∀ k, Pr (A k) ≤ c) :
    Pr (⋃ k, A k) ≤ c := by
  have : Tendsto (fun k => Pr (A k)) atTop (𝓝 (Pr (⋃ k, A k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  exact le_of_tendsto' this h

/-- The maximal inequality: a nonnegative process, observed along the times `t k`, whose conditional
mean given the past does not increase reaches the level one with probability at most its initial value. -/
theorem ville {t : ℕ → ℕ} {ℓ : ℕ → ℕ} (ht0 : t 0 = 0) (ht : ∀ k, t (k + 1) = t k + ℓ k)
    {Z : ℕ → Steps d → ℝ} (hdep : ∀ k, Dep (t k) (Z k)) (h0 : ∀ k ω, 0 ≤ Z k ω)
    (hZ : ∀ k ω, ∫ ω', Z (k + 1) (splice (t k) ω ω') ∂(W d) ≤ Z k ω) {c : ℝ} (hc : ∀ ω, Z 0 ω ≤ c) :
    Pr {ω | ∃ k, 1 ≤ Z k ω} ≤ c := by
  have hmono : Monotone t := monotone_nat_of_le_succ fun k => by rw [ht]; omega
  have key : ∀ m j, ∀ ω, Pr {ω' | ∃ k, j ≤ k ∧ k ≤ j + m ∧ 1 ≤ Z k (splice (t j) ω ω')} ≤ Z j ω := by
    intro m
    induction m with
    | zero =>
      intro j ω
      by_cases h : 1 ≤ Z j ω
      · exact (Pr_le_one _).trans h
      · have : {ω' | ∃ k, j ≤ k ∧ k ≤ j + 0 ∧ 1 ≤ Z k (splice (t j) ω ω')} = ∅ := by
          ext ω'
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨k, h1, h2, h3⟩
          obtain rfl : k = j := by omega
          rw [(hdep k).splice] at h3; exact h h3
        rw [this]; simpa [Pr] using h0 j ω
    | succ m ih =>
      intro j ω
      by_cases h : 1 ≤ Z j ω
      · exact (Pr_le_one _).trans h
      have hsub : {ω' | ∃ k, j ≤ k ∧ k ≤ j + (m + 1) ∧ 1 ≤ Z k (splice (t j) ω ω')} ⊆
          {ω' | ∃ k, j + 1 ≤ k ∧ k ≤ j + 1 + m ∧ 1 ≤ Z k (splice (t j) ω ω')} := by
        rintro ω' ⟨k, h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h4 | h4
        · subst h4; rw [(hdep _).splice] at h3; exact (h h3).elim
        · exact ⟨k, h4, by omega, h3⟩
      refine (Pr_mono hsub).trans ?_
      have hd' : Dep (t (j + 1 + m) - t j) fun ω' =>
          ∃ k, j + 1 ≤ k ∧ k ≤ j + 1 + m ∧ 1 ≤ Z k (splice (t j) ω ω') := by
        intro ω₁ ω₂ H
        have : ∀ k, j + 1 ≤ k → k ≤ j + 1 + m →
            Z k (splice (t j) ω ω₁) = Z k (splice (t j) ω ω₂) := by
          intro k h1 h2
          refine hdep k _ _ fun i hi => ?_
          simp only [splice]; split_ifs
          · rfl
          · have := hmono h2; exact H _ (by omega)
        refine propext ⟨?_, ?_⟩
        · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, h2, by rwa [← this k h1 h2]⟩
        · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, h2, by rwa [this k h1 h2]⟩
      rw [Pr_splice hd'.measurableSet (ℓ j)]
      refine le_trans ?_ (hZ j ω)
      have hdZ : Dep (ℓ j) fun ω' => Z (j + 1) (splice (t j) ω ω') :=
        Dep.splice_right (by rw [← ht]; exact hdep (j + 1)) ω
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => Pr_nonneg _) hdZ.integrable
        (ae_of_all _ fun ω' => ?_)
      have := ih (j + 1) (splice (t j) ω ω')
      simpa only [mem_ofPred_eq, splice_splice, ← ht] using this
  have hU : {ω | ∃ k, 1 ≤ Z k ω} = ⋃ m, {ω | ∃ k, k ≤ m ∧ 1 ≤ Z k ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨k, h⟩; exact ⟨k, k, le_rfl, h⟩
    · rintro ⟨_, k, _, h⟩; exact ⟨k, h⟩
  rw [hU]
  refine Pr_iUnion_le (A := fun m => {ω | ∃ k, k ≤ m ∧ 1 ≤ Z k ω}) ?_ fun m => ?_
  · rintro a b hab ω ⟨k, h1, h2⟩; exact ⟨k, h1.trans hab, h2⟩
  have h := key m 0 default
  have e : ∀ ω' : Steps d, splice (t 0) default ω' = ω' := fun ω' => by
    rw [ht0]; funext n; simp [splice]
  simp only [e, Nat.zero_le, true_and, Nat.zero_add] at h
  exact h.trans (hc _)

end law

end PartialCubeProfiles
