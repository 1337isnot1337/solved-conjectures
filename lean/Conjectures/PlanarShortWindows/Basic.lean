import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The planar simple random walk

The step space, its law, and the basic decompositions of that law: a first step followed by an
independent walk, and a prefix of fixed length followed by an independent walk. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PlanarShortWindows

/-- A site of the square lattice. -/
abbrev Site := ℤ × ℤ

/-- One step: an axis and a sign. -/
abbrev Dir := Fin 2 × Bool

/-- A sequence of steps. -/
abbrev Steps := ℕ → Dir

/-- The unit vector of a step. -/
def vec (e : Dir) : Site :=
  if e.1 = 0 then (if e.2 then (1, 0) else (-1, 0)) else (if e.2 then (0, 1) else (0, -1))

/-- The position after `n` steps, starting from `0`. -/
def pos (ω : Steps) (n : ℕ) : Site := ∑ k ∈ Finset.range n, vec (ω k)

/-- A uniformly chosen step. -/
noncomputable def coin : Measure Dir := ∑ e, (4⁻¹ : ℝ≥0∞) • Measure.dirac e

/-- The law of independent uniform steps. -/
noncomputable def W : Measure Steps := Measure.infinitePi fun _ : ℕ => coin

lemma coin_singleton (e : Dir) : coin {e} = 4⁻¹ := by
  simp [coin, Set.indicator]

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ]
  simp [ENNReal.mul_inv_cancel]⟩
instance : IsProbabilityMeasure W := by unfold W; infer_instance

/-- The probability of an event, as a real number. -/
noncomputable def Pr (A : Set Steps) : ℝ := W.real A

/-- The average over the four steps. -/
noncomputable def avg (g : Dir → ℝ) : ℝ := (∑ e, g e) / 4

lemma avg_eq (g : Dir → ℝ) :
    avg g = (g (0, true) + g (0, false) + g (1, true) + g (1, false)) / 4 := by
  simp [avg, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

lemma avg_mono {g h : Dir → ℝ} (H : ∀ e, g e ≤ h e) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => H e) (by norm_num)

@[simp] lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by rw [avg_eq]; ring

lemma coin_real (e : Dir) : coin.real {e} = 1 / 4 := by
  rw [Measure.real, coin_singleton]; simp

lemma integral_coin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Dir → E) : ∫ e, g e ∂coin = (1 / 4 : ℝ) • ∑ e, g e := by
  rw [integral_fintype (Integrable.of_finite)]
  simp_rw [coin_real, Finset.smul_sum]

/-- Prepend a step. -/
def cons (e : Dir) (ω : Steps) : Steps
  | 0 => e
  | n + 1 => ω n

/-- Drop `k` steps. -/
def shift (k : ℕ) (ω : Steps) : Steps := fun n => ω (k + n)

/-- Use `k` steps of `ω`, then `ω'`. -/
def splice (k : ℕ) (ω ω' : Steps) : Steps := fun n => if n < k then ω n else ω' (n - k)

@[simp] lemma cons_zero (e : Dir) (ω : Steps) : cons e ω 0 = e := rfl
@[simp] lemma cons_succ (e : Dir) (ω : Steps) (n : ℕ) : cons e ω (n + 1) = ω n := rfl

@[simp] lemma shift_cons (e : Dir) (ω : Steps) : shift 1 (cons e ω) = ω := by
  funext n; simp [shift, Nat.add_comm 1 n]

lemma measurable_cons : Measurable fun p : Dir × Steps => cons p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

lemma measurable_splice (k : ℕ) : Measurable fun p : Steps × Steps => splice k p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n < k
  · simp only [splice, h, ite_true]; fun_prop
  · simp only [splice, h, ite_false]; fun_prop

lemma measurable_shift (k : ℕ) : Measurable (shift k) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (k + n)

lemma W_box (s : Finset ℕ) (t : ℕ → Set Dir) :
    W (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, coin (t i) :=
  Measure.infinitePi_pi (μ := fun _ : ℕ => coin) fun _ _ => (Set.toFinite _).measurableSet

/-- A prefix of length `k` and the remaining steps are independent. -/
lemma mp_splice (k : ℕ) :
    MeasurePreserving (fun p : Steps × Steps => splice k p.1 p.2) (W.prod W) W := by
  refine ⟨measurable_splice k, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => coin) fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice k)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun p : Steps × Steps => splice k p.1 p.2) ⁻¹' (Set.pi (s : Set ℕ) t) =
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
  rw [h, Measure.prod_prod, W_box, W_box, Finset.prod_image, ← Finset.prod_filter_mul_prod_filter_not s (· < k)]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2
    rw [Nat.sub_add_cancel (by omega)]
  · intro i hi j hj hij
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    simp only at hij
    omega

lemma mp_cons : MeasurePreserving (fun p : Dir × Steps => cons p.1 p.2) (coin.prod W) W := by
  have h1 : MeasurePreserving (fun ω : Steps => ω 0) W coin :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => coin) 0
  have h2 := h1.prod (MeasurePreserving.id W)
  refine ⟨measurable_cons, ?_⟩
  have h3 := (mp_splice 1).map_eq
  rw [← h2.map_eq, Measure.map_map measurable_cons h2.measurable]
  refine Eq.trans ?_ h3
  congr 1
  funext p n
  cases n with
  | zero => simp [splice, cons]
  | succ n => simp [splice, cons]

/-- `f` depends only on the first `k` steps. -/
def Dep {α : Type*} (k : ℕ) (f : Steps → α) : Prop :=
  ∀ ω ω', (∀ i < k, ω i = ω' i) → f ω = f ω'

/-- The prefix of length `k`. -/
def pre (k : ℕ) (ω : Steps) : Fin k → Dir := fun i => ω i

lemma measurable_pre (k : ℕ) : Measurable (pre k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

lemma Dep.factor {α : Type*} {k : ℕ} {f : Steps → α} (h : Dep k f) :
    f = (fun v : Fin k → Dir => f fun n => if hn : n < k then v ⟨n, hn⟩ else (0, true)) ∘ pre k := by
  funext ω
  exact h _ _ fun i hi => by simp [pre, hi]

lemma Dep.measurable {α : Type*} [MeasurableSpace α] {k : ℕ} {f : Steps → α} (h : Dep k f) :
    Measurable f := by
  rw [h.factor]; exact (measurable_of_finite _).comp (measurable_pre k)

lemma Dep.integrable {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {f : Steps → E} (h : Dep k f) : Integrable f W := by
  rw [h.factor]
  refine Integrable.comp_measurable ?_ (measurable_pre k)
  exact Integrable.of_finite

lemma Dep.measurableSet {k : ℕ} {p : Steps → Prop} (h : Dep k p) : MeasurableSet {ω | p ω} :=
  h.measurable (measurableSet_singleton True) |>.congr (by ext; simp)

lemma Dep.mono {α : Type*} {k l : ℕ} (hkl : k ≤ l) {f : Steps → α} (h : Dep k f) : Dep l f :=
  fun ω ω' H => h ω ω' fun i hi => H i (hi.trans_le hkl)

lemma Dep.comp {α β : Type*} {k : ℕ} {f : Steps → α} (h : Dep k f) (g : α → β) :
    Dep k fun ω => g (f ω) := fun ω ω' H => congrArg g (h ω ω' H)

lemma integral_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Steps → E} (hf : Integrable f W) :
    ∫ ω, f ω ∂W = (1 / 4 : ℝ) • ∑ e, ∫ ω, f (cons e ω) ∂W := by
  have h := mp_cons
  have e : ∫ ω, f ω ∂W = ∫ p : Dir × Steps, f (cons p.1 p.2) ∂(coin.prod W) := by
    conv_lhs => rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.1)
  rw [e, integral_prod (fun p : Dir × Steps => f (cons p.1 p.2))
    (h.integrable_comp_of_integrable hf), integral_coin]

lemma integral_cons_real {f : Steps → ℝ} (hf : Integrable f W) :
    ∫ ω, f ω ∂W = avg fun e => ∫ ω, f (cons e ω) ∂W := by
  rw [integral_cons hf, avg, smul_eq_mul]; ring

lemma integral_splice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Steps → E} (hf : Integrable f W) (k : ℕ) :
    ∫ ω, f ω ∂W = ∫ ω, ∫ ω', f (splice k ω ω') ∂W ∂W := by
  have h := mp_splice k
  have e : ∫ ω, f ω ∂W = ∫ p : Steps × Steps, f (splice k p.1 p.2) ∂(W.prod W) := by
    conv_lhs => rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.1)
  rw [e, integral_prod (fun p : Steps × Steps => f (splice k p.1 p.2))
    (h.integrable_comp_of_integrable hf)]

lemma Pr_nonneg (A : Set Steps) : 0 ≤ Pr A := measureReal_nonneg
lemma Pr_le_one (A : Set Steps) : Pr A ≤ 1 := measureReal_le_one
lemma Pr_mono {A B : Set Steps} (h : A ⊆ B) : Pr A ≤ Pr B := measureReal_mono h
lemma Pr_union (A B : Set Steps) : Pr (A ∪ B) ≤ Pr A + Pr B := measureReal_union_le A B
lemma Pr_compl {A : Set Steps} (h : MeasurableSet A) : Pr Aᶜ = 1 - Pr A := probReal_compl_eq_one_sub h

lemma Pr_eq_integral {A : Set Steps} (h : MeasurableSet A) :
    Pr A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂W := by
  rw [integral_indicator h]; simp [Pr]

lemma meas_restart {k : ℕ} {D : Set Steps} {Q : Steps → Set Steps} (hD : Dep k (· ∈ D))
    (hQ : Dep k Q) (hm : ∀ ω, MeasurableSet (Q ω)) :
    MeasurableSet {ω | ω ∈ D ∧ shift k ω ∈ Q ω} := by
  have : {ω | ω ∈ D ∧ shift k ω ∈ Q ω} =
      ⋃ v : Fin k → Dir, (pre k ⁻¹' {v}) ∩ {ω | ω ∈ D} ∩ shift k ⁻¹' (Q fun n =>
        if hn : n < k then v ⟨n, hn⟩ else (0, true)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    have h0 : Q ω = Q fun n => if hn : n < k then pre k ω ⟨n, hn⟩ else (0, true) :=
      hQ _ _ fun i hi => by simp [pre, hi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pre k ω, ⟨rfl, h1⟩, by rw [← h0]; exact h2⟩
    · rintro ⟨v, ⟨rfl, h1⟩, h2⟩
      exact ⟨h1, by rw [h0]; exact h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun v => ((measurable_pre k (measurableSet_singleton v)).inter
    hD.measurableSet).inter (measurable_shift k (hm _))

/-- Restart at a fixed time: the probability of `{ω | shift k ω ∈ Q ω}` on a prefix event. -/
lemma Pr_restart {k : ℕ} {D : Set Steps} {Q : Steps → Set Steps} (hD : Dep k (· ∈ D))
    (hQ : Dep k Q) (hm : ∀ ω, MeasurableSet (Q ω)) :
    Pr {ω | ω ∈ D ∧ shift k ω ∈ Q ω} = ∫ ω, D.indicator (fun ω => Pr (Q ω)) ω ∂W := by
  have hmeas := meas_restart hD hQ hm
  rw [Pr_eq_integral hmeas, integral_splice ((integrable_const 1).indicator hmeas) k]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  have e1 : ∀ ω', (splice k ω ω' ∈ D) = (ω ∈ D) := fun ω' => hD _ _ fun i hi => by simp [splice, hi]
  have e2 : ∀ ω', Q (splice k ω ω') = Q ω := fun ω' => hQ _ _ fun i hi => by simp [splice, hi]
  have e3 : ∀ ω', shift k (splice k ω ω') = ω' := fun ω' => by funext n; simp [shift, splice]
  by_cases h : ω ∈ D
  · rw [indicator_of_mem h, Pr_eq_integral (hm ω)]
    refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
    have e4 : splice k ω ω' ∈ {ω | ω ∈ D ∧ shift k ω ∈ Q ω} ↔ ω' ∈ Q ω := by
      rw [mem_ofPred_eq, e1, e2, e3]; simp [h]
    by_cases h5 : ω' ∈ Q ω
    · rw [indicator_of_mem h5]; exact indicator_of_mem (e4.2 h5) _
    · rw [indicator_of_notMem h5]; exact indicator_of_notMem (fun h6 => h5 (e4.1 h6)) _
  · rw [indicator_of_notMem h]
    simp [indicator, e1, h]

lemma hasSum_Pr {A : ℕ → Set Steps} (hm : ∀ k, MeasurableSet (A k))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : HasSum (fun k => Pr (A k)) (Pr (⋃ k, A k)) := by
  have h := (ENNReal.summable (f := fun k => W (A k))).hasSum
  rw [← measure_iUnion hd hm] at h
  have h2 := (ENNReal.hasSum_toReal (f := fun k => W (A k))
    (by rw [← measure_iUnion hd hm]; exact measure_ne_top _ _))
  rw [← ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _, ← measure_iUnion hd hm] at h2
  exact h2

/-- Restart bounds: if every conditional probability is at most `ε` then so is the ratio. -/
lemma restart_le {D : ℕ → Set Steps} {Q : ℕ → Steps → Set Steps} {ε : ℝ}
    (hD : ∀ k, Dep k (· ∈ D k)) (hQ : ∀ k, Dep k (Q k)) (hm : ∀ k ω, MeasurableSet (Q k ω))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (h : ∀ k, ∀ ω ∈ D k, Pr (Q k ω) ≤ ε) :
    Pr {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ Q k ω} ≤ ε * Pr (⋃ k, D k) := by
  have m1 : ∀ k, MeasurableSet (D k) := fun k => (hD k).measurableSet
  have hsub : ∀ k, {ω | ω ∈ D k ∧ shift k ω ∈ Q k ω} ⊆ D k := fun k ω h => h.1
  have hms : ∀ k, MeasurableSet {ω | ω ∈ D k ∧ shift k ω ∈ Q k ω} := fun k => meas_restart (hD k) (hQ k) (hm k)
  have e1 : {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ Q k ω} = ⋃ k, {ω | ω ∈ D k ∧ shift k ω ∈ Q k ω} := by
    ext; simp
  have s1 : HasSum (fun k => Pr {ω | ω ∈ D k ∧ shift k ω ∈ Q k ω})
      (Pr {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ Q k ω}) := by
    rw [e1]
    exact hasSum_Pr hms fun i j hij => (hd hij).mono (hsub i) (hsub j)
  have s2 : HasSum (fun k => Pr (D k)) (Pr (⋃ k, D k)) := hasSum_Pr m1 hd
  refine hasSum_le (fun k => ?_) s1 (s2.mul_left ε)
  rw [Pr_restart (hD k) (hQ k) (hm k), Pr_eq_integral (m1 k), ← integral_const_mul]
  refine integral_mono (Dep.integrable (k := k) ?_) (((integrable_const 1).indicator (m1 k)).const_mul _)
    fun ω => ?_
  · intro ω ω' H
    have a1 := hD k ω ω' H
    have a2 := hQ k ω ω' H
    simp only at a1
    by_cases h1 : ω ∈ D k
    · rw [indicator_of_mem h1, indicator_of_mem (a1 ▸ h1), a2]
    · rw [indicator_of_notMem h1, indicator_of_notMem (a1 ▸ h1)]
  · by_cases h1 : ω ∈ D k
    · simpa [h1] using h k ω h1
    · simp [h1]

lemma restart_ge {D : ℕ → Set Steps} {Q : ℕ → Steps → Set Steps} {ε : ℝ}
    (hD : ∀ k, Dep k (· ∈ D k)) (hQ : ∀ k, Dep k (Q k)) (hm : ∀ k ω, MeasurableSet (Q k ω))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (h : ∀ k, ∀ ω ∈ D k, ε ≤ Pr (Q k ω)) :
    ε * Pr (⋃ k, D k) ≤ Pr {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ Q k ω} := by
  have h1 := restart_le (Q := fun k ω => (Q k ω)ᶜ) (ε := 1 - ε) hD
    (fun k => (hQ k).comp compl) (fun k ω => (hm k ω).compl) hd
    (fun k ω hω => by rw [Pr_compl (hm k ω)]; linarith [h k ω hω])
  have h2 : (⋃ k, D k) ⊆ {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ Q k ω} ∪
      {ω | ∃ k, ω ∈ D k ∧ shift k ω ∈ (Q k ω)ᶜ} := by
    intro ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.1 hω
    by_cases h3 : shift k ω ∈ Q k ω
    · exact Or.inl ⟨k, hk, h3⟩
    · exact Or.inr ⟨k, hk, h3⟩
  have h3 := (Pr_mono h2).trans (Pr_union _ _)
  linarith

/-! ### Machines driven by the steps -/

section Run
variable {S : Type*}

/-- The state after `i` steps of a machine with transition `nx`. -/
def run (nx : S → Dir → S) : ℕ → S → Steps → S
  | 0, s, _ => s
  | i + 1, s, ω => run nx i (nx s (ω 0)) (shift 1 ω)

/-- The machine frozen once `p` holds. -/
noncomputable def frz (p : S → Prop) (nx : S → Dir → S) (s : S) (e : Dir) : S :=
  open Classical in if p s then s else nx s e

variable (nx : S → Dir → S) (p : S → Prop)

@[simp] lemma run_zero (s : S) (ω : Steps) : run nx 0 s ω = s := rfl

lemma run_cons (i : ℕ) (s : S) (e : Dir) (ω : Steps) :
    run nx (i + 1) s (cons e ω) = run nx i (nx s e) ω := by simp [run]

lemma run_succ (i : ℕ) : ∀ (s : S) (ω : Steps), run nx (i + 1) s ω = nx (run nx i s ω) (ω i) := by
  induction i with
  | zero => intro s ω; rfl
  | succ i ih =>
    intro s ω
    have := ih (nx s (ω 0)) (shift 1 ω)
    rw [run, this]
    simp [run, shift, Nat.add_comm 1 i]

lemma run_add (i j : ℕ) (s : S) (ω : Steps) :
    run nx (i + j) s ω = run nx j (run nx i s ω) (shift i ω) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, run_succ, ih, run_succ]; rfl

lemma dep_run (i : ℕ) (s : S) : Dep i (run nx i s) := by
  induction i with
  | zero => intro _ _ _; rfl
  | succ i ih =>
    intro ω ω' h
    rw [run_succ, run_succ, ih ω ω' fun j hj => h j (by omega), h i (by omega)]

lemma run_inv {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {s : S} (hs : I s) (ω : Steps) (i : ℕ) :
    I (run nx i s ω) := by
  induction i with
  | zero => exact hs
  | succ i ih => rw [run_succ]; exact hI _ _ ih

lemma frz_inv {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) : ∀ s e, I s → I (frz p nx s e) := by
  intro s e h; unfold frz; split_ifs; exacts [h, hI s e h]

variable {nx p}

lemma frz_of_not {i : ℕ} {s : S} {ω : Steps} (h : ∀ j < i, ¬ p (run nx j s ω)) :
    run (frz p nx) i s ω = run nx i s ω := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, run_succ, ih fun j hj => h j (by omega), frz, ite_eq_right (h i (by omega))]

lemma frz_stay {i j : ℕ} {s : S} {ω : Steps} (hij : i ≤ j) (h : p (run (frz p nx) i s ω)) :
    run (frz p nx) j s ω = run (frz p nx) i s ω := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [run_succ, ih, frz, ite_eq_left h]

/-- The run is stopped by `p`, at a state with property `q`. -/
def Ev (nx : S → Dir → S) (p q : S → Prop) (s : S) : Set Steps :=
  {ω | ∃ j, (p (run nx j s ω) ∧ q (run nx j s ω)) ∧ ∀ l < j, ¬ p (run nx l s ω)}

lemma frz_cases (i : ℕ) (s : S) (ω : Steps) :
    (∃ j ≤ i, run (frz p nx) i s ω = run nx j s ω ∧ p (run nx j s ω) ∧
      ∀ l < j, ¬ p (run nx l s ω)) ∨
    (run (frz p nx) i s ω = run nx i s ω ∧ ∀ j ≤ i, ¬ p (run nx j s ω)) := by
  classical
  by_cases h : ∃ j ≤ i, p (run nx j s ω)
  · left
    have h' : ∃ j, p (run nx j s ω) := h.imp fun _ => And.right
    have hf : Nat.find h' ≤ i := by obtain ⟨j, hj, hp⟩ := h; exact (Nat.find_min' h' hp).trans hj
    have hl : ∀ l < Nat.find h', ¬ p (run nx l s ω) := fun l hl => Nat.find_min h' hl
    refine ⟨Nat.find h', hf, ?_, Nat.find_spec h', hl⟩
    have e := frz_of_not hl
    rw [frz_stay hf (by rw [e]; exact Nat.find_spec h'), e]
  · right
    push Not at h
    exact ⟨frz_of_not fun j hj => h j hj.le, h⟩

lemma mem_Ev_iff {q : S → Prop} {s : S} {ω : Steps} : ω ∈ Ev nx p q s ↔
    ∃ i, p (run (frz p nx) i s ω) ∧ q (run (frz p nx) i s ω) := by
  constructor
  · rintro ⟨j, hj, hl⟩; exact ⟨j, by rw [frz_of_not hl]; exact hj⟩
  · rintro ⟨i, hp, hq⟩
    rcases frz_cases (nx := nx) (p := p) i s ω with ⟨j, _, e, h1, h2⟩ | ⟨e, h⟩
    · exact ⟨j, ⟨h1, e ▸ hq⟩, h2⟩
    · exact absurd (e ▸ hp) (h i le_rfl)

lemma meas_run (i : ℕ) (s : S) (q : S → Prop) : MeasurableSet {ω | q (run nx i s ω)} :=
  ((dep_run nx i s).comp q).measurableSet

lemma meas_Ev (q : S → Prop) (s : S) : MeasurableSet (Ev nx p q s) := by
  have : Ev nx p q s = ⋃ i, {ω | p (run (frz p nx) i s ω) ∧ q (run (frz p nx) i s ω)} := by
    ext ω; rw [mem_Ev_iff]; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => meas_run i s fun s => p s ∧ q s

lemma Ev_tendsto (q : S → Prop) (s : S) :
    Tendsto (fun i => Pr {ω | p (run (frz p nx) i s ω) ∧ q (run (frz p nx) i s ω)}) atTop
      (𝓝 (Pr (Ev nx p q s))) := by
  have : Ev nx p q s = ⋃ i, {ω | p (run (frz p nx) i s ω) ∧ q (run (frz p nx) i s ω)} := by
    ext ω; rw [mem_Ev_iff]; simp
  rw [this]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
  intro i j hij ω h
  change p _ ∧ q _
  rw [frz_stay hij h.1]; exact h

/-- Optional stopping for a machine with a subharmonic function on the states satisfying `I`. -/
lemma ost {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {f : S → ℝ}
    (hf : ∀ s, I s → ¬ p s → f s ≤ avg fun e => f (nx s e)) (i : ℕ) :
    ∀ s, I s → f s ≤ ∫ ω, f (run (frz p nx) i s ω) ∂W := by
  induction i with
  | zero => intro s _; simp
  | succ i ih =>
    intro s hs
    rw [integral_cons_real ((dep_run _ (i + 1) s).comp f).integrable]
    simp_rw [run_cons]
    have h1 : f s ≤ avg fun e => f (frz p nx s e) := by
      by_cases h : p s
      · simp [frz, h]
      · simpa [frz, h] using hf s hs h
    exact h1.trans (avg_mono fun e => ih _ (frz_inv nx p hI s e hs))

lemma ost' {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {f : S → ℝ}
    (hf : ∀ s, I s → ¬ p s → avg (fun e => f (nx s e)) ≤ f s) (i : ℕ) (s : S) (hs : I s) :
    ∫ ω, f (run (frz p nx) i s ω) ∂W ≤ f s := by
  have := ost (p := p) hI (f := fun s => - f s) (fun s h1 h2 => by
    have := hf s h1 h2; rw [avg_eq] at this ⊢; linarith) i s hs
  rw [integral_neg] at this; linarith

/-- An upper bound for a stopping probability. -/
lemma Ev_le {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {q : S → Prop} {f : S → ℝ}
    (hf : ∀ s, I s → ¬ p s → avg (fun e => f (nx s e)) ≤ f s) (h0 : ∀ s, I s → 0 ≤ f s)
    (h1 : ∀ s, I s → p s → q s → 1 ≤ f s) (s : S) (hs : I s) : Pr (Ev nx p q s) ≤ f s := by
  refine le_of_tendsto' (Ev_tendsto q s) fun i => ?_
  refine le_trans ?_ (ost' (p := p) hI hf i s hs)
  rw [Pr_eq_integral (meas_run i s fun s => p s ∧ q s)]
  refine integral_mono (((integrable_const 1).indicator (meas_run i s fun s => p s ∧ q s)))
    ((dep_run _ i s).comp f).integrable fun ω => ?_
  have hi := run_inv _ (frz_inv nx p hI) hs ω i
  simp only [indicator]
  split_ifs with h
  · exact h1 _ hi h.1 h.2
  · exact h0 _ hi

/-- The probability that the machine has not stopped after `i` steps. -/
noncomputable def live (nx : S → Dir → S) (p : S → Prop) (s : S) (i : ℕ) : ℝ :=
  Pr {ω | ¬ p (run (frz p nx) i s ω)}

/-- A lower bound for a stopping probability. -/
lemma Ev_ge {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {q : S → Prop} {f : S → ℝ} {B : ℝ}
    (hf : ∀ s, I s → ¬ p s → f s ≤ avg fun e => f (nx s e)) (hB : ∀ s, I s → ¬ p s → f s ≤ B)
    (h1 : ∀ s, I s → p s → q s → f s ≤ 1) (h2 : ∀ s, I s → p s → ¬ q s → f s ≤ 0)
    (s : S) (hs : I s) (hl : Tendsto (live nx p s) atTop (𝓝 0)) : f s ≤ Pr (Ev nx p q s) := by
  have hlim := (Ev_tendsto (nx := nx) (p := p) q s).add (hl.const_mul |B|)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun i => (ost (p := p) hI hf i s hs).trans ?_
  have m1 := meas_run (nx := frz p nx) i s fun s => p s ∧ q s
  have m2 := meas_run (nx := frz p nx) i s fun s => ¬ p s
  rw [live, Pr_eq_integral m1, Pr_eq_integral m2, ← integral_const_mul, ← integral_add
    ((integrable_const 1).indicator m1) (((integrable_const 1).indicator m2).const_mul _)]
  refine integral_mono ((dep_run _ i s).comp f).integrable
    (((integrable_const 1).indicator m1).add (((integrable_const 1).indicator m2).const_mul _))
    fun ω => ?_
  have hi := run_inv _ (frz_inv nx p hI) hs ω i
  simp only [indicator, mem_ofPred_eq]
  by_cases hp : p (run (frz p nx) i s ω)
  · by_cases hq : q (run (frz p nx) i s ω)
    · simpa [hp, hq] using h1 _ hi hp hq
    · simpa [hp, hq] using h2 _ hi hp hq
  · simpa [hp] using (hB _ hi hp).trans (le_abs_self B)

/-- A nonnegative function that drops by one on average bounds the time to stop. -/
lemma live_le {I : S → Prop} (hI : ∀ s e, I s → I (nx s e)) {f : S → ℝ}
    (h0 : ∀ s, I s → 0 ≤ f s) (hf : ∀ s, I s → ¬ p s → avg (fun e => f (nx s e)) + 1 ≤ f s)
    (i : ℕ) : ∀ s, I s → i * live nx p s i ≤ f s := by
  have key : ∀ i, ∀ s, I s →
      i * live nx p s i + ∫ ω, f (run (frz p nx) i s ω) ∂W ≤ f s := by
    intro i
    induction i with
    | zero => intro s _; simp
    | succ i ih =>
      intro s hs
      by_cases h : p s
      · have e : ∀ ω, run (frz p nx) (i + 1) s ω = s := fun ω => frz_stay (i := 0) (by omega) h
        simp [live, e, h, Pr]
      · have e1 : live nx p s (i + 1) = avg fun e => live nx p (nx s e) i := by
          have m2 := meas_run (nx := frz p nx) (i + 1) s fun s => ¬ p s
          rw [live, Pr_eq_integral m2, integral_cons_real ((integrable_const 1).indicator m2)]
          congr 1
          funext e
          rw [live, Pr_eq_integral (meas_run i _ fun s => ¬ p s)]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          have e0 : run (frz p nx) (i + 1) s (cons e ω) = run (frz p nx) i (nx s e) ω := by
            rw [run_cons]; simp [frz, h]
          by_cases h5 : p (run (frz p nx) i (nx s e) ω) <;> simp [indicator, e0, h5]
        have e2 : ∫ ω, f (run (frz p nx) (i + 1) s ω) ∂W =
            avg fun e => ∫ ω, f (run (frz p nx) i (nx s e) ω) ∂W := by
          rw [integral_cons_real ((dep_run _ (i + 1) s).comp f).integrable]
          simp_rw [run_cons]
          simp [frz, h]
        have e3 := avg_mono fun e => ih (nx s e) (hI s e hs)
        have e4 := hf s hs h
        have e5 : live nx p s (i + 1) ≤ 1 := Pr_le_one _
        rw [e1] at e5
        rw [e1, e2]
        simp only [avg_eq] at e3 e4 e5 ⊢
        push_cast
        linarith
  intro s hs
  refine le_trans ?_ (key i s hs)
  have := integral_nonneg (μ := W) (f := fun ω => f (run (frz p nx) i s ω)) fun ω =>
    h0 _ (run_inv _ (frz_inv nx p hI) hs ω i)
  linarith

end Run

end PlanarShortWindows
