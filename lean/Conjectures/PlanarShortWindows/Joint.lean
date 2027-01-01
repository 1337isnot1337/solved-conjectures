import Conjectures.PlanarShortWindows.Plain

/-! # Independent past and future

Seen from the walk at time `n`, the reversed past and the future are independent walks. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The law of a pair (future, past) of independent walks. -/
noncomputable def W2 : Measure (Steps × Steps) := W.prod W

instance : IsProbabilityMeasure W2 := by unfold W2; infer_instance

/-- The probability of an event for the pair. -/
noncomputable def PP (D : Set (Steps × Steps)) : ℝ := W2.real D

lemma PP_nonneg (D : Set (Steps × Steps)) : 0 ≤ PP D := measureReal_nonneg
lemma PP_mono {D D' : Set (Steps × Steps)} (h : D ⊆ D') : PP D ≤ PP D' := measureReal_mono h
lemma PP_union (D D' : Set (Steps × Steps)) : PP (D ∪ D') ≤ PP D + PP D' := measureReal_union_le D D'
lemma PP_mono_ae {D D' : Set (Steps × Steps)} (h : ∀ᵐ p ∂W2, p ∈ D → p ∈ D') : PP D ≤ PP D' :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma PP_eq_integral {D : Set (Steps × Steps)} (h : MeasurableSet D) :
    PP D = ∫ p, D.indicator (fun _ => (1 : ℝ)) p ∂W2 := by
  rw [integral_indicator_const _ h, smul_eq_mul, mul_one]; rfl

lemma PP_fut {D : Set (Steps × Steps)} (h : MeasurableSet D) :
    PP D = ∫ η, Pr {ω | (η, ω) ∈ D} ∂W := by
  rw [PP_eq_integral h, W2, integral_prod (fun p => D.indicator (fun _ => (1 : ℝ)) p)
    ((integrable_const 1).indicator h)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  exact (Pr_eq_integral (measurable_prodMk_left h)).symm

lemma PP_past {D : Set (Steps × Steps)} (h : MeasurableSet D) :
    PP D = ∫ ω, Pr {η | (η, ω) ∈ D} ∂W := by
  rw [PP_eq_integral h, W2, integral_prod_symm (fun p => D.indicator (fun _ => (1 : ℝ)) p)
    ((integrable_const 1).indicator h)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  exact (Pr_eq_integral (measurable_prodMk_right h)).symm

lemma mp_fst : MeasurePreserving (Prod.fst : Steps × Steps → Steps) W2 W := measurePreserving_fst
lemma mp_snd : MeasurePreserving (Prod.snd : Steps × Steps → Steps) W2 W := measurePreserving_snd

lemma PP_fst {A : Set Steps} (h : MeasurableSet A) : PP {p | p.1 ∈ A} = Pr A := by
  unfold PP Pr Measure.real; rw [← mp_fst.measure_preimage h.nullMeasurableSet]; rfl
lemma PP_snd {A : Set Steps} (h : MeasurableSet A) : PP {p | p.2 ∈ A} = Pr A := by
  unfold PP Pr Measure.real; rw [← mp_snd.measure_preimage h.nullMeasurableSet]; rfl

lemma PP_prod (A B : Set Steps) : PP {p | p.1 ∈ A ∧ p.2 ∈ B} = Pr A * Pr B := measureReal_prod_prod A B

/-- The sites visited through time `m`. -/
def rng (m : ℕ) (ω : Steps) : Finset Site := (Finset.range (m + 1)).image (pos ω)

lemma mem_rng {m : ℕ} {ω : Steps} {y : Site} : y ∈ rng m ω ↔ ∃ j ≤ m, pos ω j = y := by
  simp [rng]

lemma zero_mem_rng (m : ℕ) (ω : Steps) : (0 : Site) ∈ rng m ω := mem_rng.2 ⟨0, Nat.zero_le _, pos_zero ω⟩

lemma dep_rng (m : ℕ) : Dep m (rng m) := by
  intro ω ω' h
  refine Finset.image_congr fun j hj => ?_
  exact (dep_pos j).mono (by simpa [Nat.lt_succ_iff] using hj) ω ω' h

lemma card_rng_pos (m : ℕ) (ω : Steps) : 1 ≤ (rng m ω).card :=
  Finset.card_pos.2 ⟨0, zero_mem_rng m ω⟩

lemma card_rng_le (m : ℕ) (ω : Steps) : (rng m ω).card ≤ m + 1 :=
  Finset.card_image_le.trans (by simp)

lemma meas_rng (m : ℕ) (P : Finset Site → Prop) : MeasurableSet {ω | P (rng m ω)} :=
  ((dep_rng m).comp P).measurableSet

lemma meas_joint (m : ℕ) {Q : Finset Site → Steps → Prop} (h : ∀ V, MeasurableSet {ω | Q V ω}) :
    MeasurableSet {p : Steps × Steps | Q (rng m p.1) p.2} := by
  have : {p : Steps × Steps | Q (rng m p.1) p.2} = ⋃ V : Finset Site, {η | rng m η = V} ×ˢ {ω | Q V ω} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iUnion fun V => (meas_rng m (· = V)).prod (h V)

/-- A joint event, conditioned on the future range. -/
lemma PP_rng (m : ℕ) {Q : Finset Site → Steps → Prop} (h : ∀ V, MeasurableSet {ω | Q V ω}) :
    PP {p | Q (rng m p.1) p.2} = ∫ η, Pr {ω | Q (rng m η) ω} ∂W := PP_fut (meas_joint m h)

lemma int_rng (m : ℕ) (f : Finset Site → ℝ) : Integrable (fun η => f (rng m η)) W :=
  ((dep_rng m).comp f).integrable

/-- A conditional bound integrates. -/
lemma PP_rng_le (m : ℕ) {Q : Finset Site → Steps → Prop} (h : ∀ V, MeasurableSet {ω | Q V ω})
    {f : Finset Site → ℝ} (hf : ∀ η, Pr {ω | Q (rng m η) ω} ≤ f (rng m η)) :
    PP {p | Q (rng m p.1) p.2} ≤ ∫ η, f (rng m η) ∂W := by
  rw [PP_rng m h]
  exact integral_mono (int_rng m fun V => Pr {ω | Q V ω}) (int_rng m f) hf

lemma PP_rng_and_le (m : ℕ) {P : Finset Site → Prop} {Q : Finset Site → Steps → Prop}
    (h : ∀ V, MeasurableSet {ω | Q V ω})
    {c : ℝ} (hf : ∀ η, P (rng m η) → Pr {ω | Q (rng m η) ω} ≤ c) :
    PP {p | P (rng m p.1) ∧ Q (rng m p.1) p.2} ≤ c * Pr {η | P (rng m η)} := by
  classical
  have hm : ∀ V, MeasurableSet {ω | P V ∧ Q V ω} := fun V => by
    by_cases hP : P V <;> simp [hP, h V]
  refine (PP_rng_le m (Q := fun V ω => P V ∧ Q V ω) hm (f := fun V => if P V then c else 0) ?_).trans
    (le_of_eq ?_)
  · intro η
    split_ifs with hP
    · simpa [hP] using hf η hP
    · simp [hP, Pr]
  · rw [Pr_eq_integral (meas_rng m P), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    by_cases hP : P (rng m η) <;> simp [hP]

/-! ### The transfer -/

lemma rev_rev (n : ℕ) (ω : Steps) : rev n (rev n ω) = ω := by
  funext i
  by_cases h : i < n
  · simp only [rev, h, ite_true, show n - 1 - i < n by omega, flp_flp]; congr 1; omega
  · simp [rev, h]

/-- The path whose reversed past is `ω` and whose future is `η`. -/
def glue (n : ℕ) (p : Steps × Steps) : Steps := splice n (rev n p.2) p.1

lemma mp_glue (n : ℕ) : MeasurePreserving (glue n) W2 W := by
  have h1 : MeasurePreserving (fun p : Steps × Steps => (rev n p.2, p.1)) W2 (W.prod W) :=
    ((mp_rev n).prod (MeasurePreserving.id W)).comp Measure.measurePreserving_swap
  exact (mp_splice n).comp h1

lemma shift_glue (n : ℕ) (p : Steps × Steps) : shift n (glue n p) = p.1 := by
  funext i; simp [shift, glue, splice]

lemma rev_glue (n : ℕ) (p : Steps × Steps) {i : ℕ} (h : i < n) : rev n (glue n p) i = p.2 i := by
  have : rev n (glue n p) i = rev n (rev n p.2) i := by
    simp only [rev, h, ite_true, glue, splice, show n - 1 - i < n by omega]
  rw [this, rev_rev]

/-- **Transfer.** The future range and the reversed past are those of two independent walks. -/
lemma transfer (n m : ℕ) {Q : Finset Site → Steps → Prop} (h : ∀ V, Dep n (Q V)) :
    Pr {ω | Q (rng m (shift n ω)) (rev n ω)} = PP {p | Q (rng m p.1) p.2} := by
  have hm : MeasurableSet {ω | Q (rng m (shift n ω)) (rev n ω)} :=
    (meas_joint m fun V => (h V).measurableSet).preimage ((measurable_shift n).prodMk (measurable_rev n))
  unfold Pr PP Measure.real
  rw [← (mp_glue n).measure_preimage hm.nullMeasurableSet]
  congr 2
  ext p
  simp only [mem_preimage, mem_ofPred_eq, shift_glue]
  rw [h _ _ _ fun i hi => rev_glue n p hi]

lemma meas_joint_fun (m : ℕ) {α : Type*} [MeasurableSpace α] {f : Finset Site → Steps → α}
    (h : ∀ V, Measurable (f V)) : Measurable fun p : Steps × Steps => f (rng m p.1) p.2 :=
  fun s hs => meas_joint m (Q := fun V ω => f V ω ∈ s) fun V => h V hs

lemma Dep.glue {n : ℕ} {α : Type*} {f : Steps → α} (h : Dep n f) (p : Steps × Steps) :
    f (rev n (PlanarShortWindows.glue n p)) = f p.2 := h _ _ fun _ hi => rev_glue n p hi

lemma map_glue (n : ℕ) {α : Type*} [MeasurableSpace α] {F : Steps → α} {K : Steps × Steps → α}
    (hF : Measurable F) (h : ∀ p, F (PlanarShortWindows.glue n p) = K p) :
    Measure.map F W = Measure.map K W2 := by
  rw [← (mp_glue n).map_eq, Measure.map_map hF (mp_glue n).measurable]
  congr 1; funext p; exact h p

/-- The transfer for the law of a random variable. -/
lemma transfer_map (n m : ℕ) {α : Type*} [MeasurableSpace α] {f : Finset Site → Steps → α}
    (h : ∀ V, Dep n (f V)) :
    Measure.map (fun ω => f (rng m (shift n ω)) (rev n ω)) W =
      Measure.map (fun p : Steps × Steps => f (rng m p.1) p.2) W2 := by
  have h1 : Measurable fun p : Steps × Steps => f (rng m p.1) p.2 :=
    meas_joint_fun (f := f) m fun V => (h V).measurable
  have h2 : Measurable fun ω => (shift n ω, rev n ω) := (measurable_shift n).prodMk (measurable_rev n)
  have h3 := h1.comp h2
  refine map_glue n h3 fun p => ?_
  rw [shift_glue]; exact (h (rng m p.1)).glue p

end PlanarShortWindows
