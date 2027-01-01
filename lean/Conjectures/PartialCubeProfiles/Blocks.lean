import Conjectures.PartialCubeProfiles.Long

/-! # Independent blocks and visits outside a block

The reversal of the past is adapted from `Conjectures.PlanarShortWindows.Plain`. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The opposite step. -/
def flp (e : Dir d) : Dir d := (e.1, !e.2)

@[simp] lemma flp_flp (e : Dir d) : flp (flp e) = e := by simp [flp]

lemma vec_flp (e : Dir d) : vec (flp e) = -vec e := by
  obtain ⟨i, b⟩ := e; cases b <;> simp [vec, flp, ← Pi.single_neg]

/-- Reverse the first `n` steps and change their signs. -/
def rev (n : ℕ) (ω : Steps d) : Steps d := fun i => if i < n then flp (ω (n - 1 - i)) else ω i

lemma measurable_rev (n : ℕ) : Measurable (rev (d := d) n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i < n
  · simp only [rev, h, ite_true]
    exact (measurable_of_finite flp).comp (measurable_pi_apply _)
  · simp only [rev, h, ite_false]; exact measurable_pi_apply _

lemma pos_rev {n j : ℕ} (h : j ≤ n) (ω : Steps d) : pos (rev n ω) j = pos ω (n - j) - pos ω n := by
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    rw [pos_succ, ih (by omega), rev, ite_eq_left (by omega), vec_flp]
    have : n - j = (n - (j + 1)) + 1 := by omega
    rw [this, pos_succ, show n - 1 - j = n - (j + 1) by omega]; abel

section law
variable [NeZero d]

lemma coin_flp (t : Set (Dir d)) : coin d (flp ⁻¹' t) = coin d t := by
  have h : flp ⁻¹' t = flp '' t := by
    ext e; exact ⟨fun h => ⟨flp e, h, flp_flp e⟩, by rintro ⟨e', h, rfl⟩; simpa using h⟩
  simp only [coin, Measure.smul_apply]
  rw [h, Measure.count_injective_image (Function.Involutive.injective flp_flp)]

lemma mp_rev (n : ℕ) : MeasurePreserving (rev (d := d) n) (W d) (W d) := by
  classical
  refine ⟨measurable_rev n, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => coin d) fun s t ht => ?_
  rw [Measure.map_apply (measurable_rev n) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let σ : ℕ → ℕ := fun i => if i < n then n - 1 - i else i
  have hσσ : ∀ i, σ (σ i) = i := by intro i; simp only [σ]; split_ifs <;> omega
  have hσ : Function.Injective σ := Function.LeftInverse.injective hσσ
  have hσn : ∀ i, σ i < n ↔ i < n := by intro i; simp only [σ]; split_ifs <;> omega
  have h : rev n ⁻¹' (Set.pi (s : Set ℕ) t) = Set.pi ((s.image σ : Finset ℕ) : Set ℕ)
      (fun i => if i < n then flp ⁻¹' (t (σ i)) else t (σ i)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, hσσ, hσn]
    refine forall₂_congr fun i _ => ?_
    by_cases hi : i < n <;> simp [rev, hi, σ]
  rw [h, W_box, Finset.prod_image fun i _ j _ h => hσ h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hσσ, hσn]
  split_ifs
  · exact coin_flp _
  · rfl

lemma Pr_rev (n : ℕ) {A : Set (Steps d)} (hA : MeasurableSet A) : Pr (rev n ⁻¹' A) = Pr A := by
  rw [Pr, Pr, (mp_rev n).measureReal_preimage hA.nullMeasurableSet]

/-- No success among independent blocks. -/
lemma none_le {L : ℕ} {A : Set (Steps d)} (hA : Dep L (· ∈ A)) (a M : ℕ) :
    Pr {ω | ∀ m < M, shift (a + m * L) ω ∉ A} ≤ Real.exp (-(Pr A * M)) := by
  have hm : MeasurableSet A := hA.measurableSet
  have hms : ∀ M, MeasurableSet {ω : Steps d | ∀ m < M, shift (m * L) ω ∉ A} := fun M => by
    have : {ω : Steps d | ∀ m < M, shift (m * L) ω ∉ A} = ⋂ m ∈ Finset.range M, shift (m * L) ⁻¹' Aᶜ := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun m _ => measurable_shift _ hm.compl
  have h1 : ∀ M, Pr {ω : Steps d | ∀ m < M, shift (m * L) ω ∉ A} ≤ Real.exp (-(Pr A * M)) := fun M => by
    induction M with
    | zero => simpa using Pr_le_one _
    | succ M ih =>
      have e : {ω : Steps d | ∀ m < M + 1, shift (m * L) ω ∉ A} = Aᶜ ∩ shift L ⁻¹' {ω | ∀ m < M, shift (m * L) ω ∉ A} := by
        ext ω
        have e1 : ∀ m, shift (m * L) (shift L ω) = shift ((m + 1) * L) ω := fun m => by
          funext n; simp only [shift]; congr 1; ring
        have e0 : shift 0 ω = ω := by funext n; simp [shift]
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, e1]
        constructor
        · intro h; exact ⟨by simpa [e0] using h 0 (by omega), fun m hm => h (m + 1) (by omega)⟩
        · rintro ⟨h0, h⟩ m hm'
          cases m with
          | zero => simpa [e0] using h0
          | succ m => exact h m (by omega)
      have hc : Dep L (· ∈ Aᶜ) := hA.comp Not
      rw [e, Pr_indep hc (hms M), Pr_compl hm]
      have h2 : 1 - Pr A ≤ Real.exp (-Pr A) := by linarith [Real.add_one_le_exp (-Pr A)]
      calc _ ≤ Real.exp (-Pr A) * Real.exp (-(Pr A * M)) := mul_le_mul h2 ih (Pr_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have e : {ω : Steps d | ∀ m < M, shift (a + m * L) ω ∉ A} = shift a ⁻¹' {ω | ∀ m < M, shift (m * L) ω ∉ A} := by
    ext ω
    have e1 : ∀ m, shift (m * L) (shift a ω) = shift (a + m * L) ω := fun m => by funext n; simp only [shift]; congr 1; ring
    simp only [mem_ofPred_eq, mem_preimage, e1]
  rw [e, Pr_shift _ (hms M)]; exact h1 M

/-- An unlikely continuation after an event of the past. -/
lemma fut_le {N : ℕ} {A : Set (Steps d)} (hA : Dep N (· ∈ A)) {B : Site d → Set (Steps d)} (hB : ∀ x, MeasurableSet (B x)) {q : ℝ}
    (hq : ∀ x, Pr (B x) ≤ q) : MeasurableSet {ω | ω ∈ A ∧ shift N ω ∈ B (pos ω N)} ∧ Pr {ω | ω ∈ A ∧ shift N ω ∈ B (pos ω N)} ≤ Pr A * q := by
  have mA : MeasurableSet A := hA.measurableSet
  have mE : MeasurableSet {ω | ω ∈ A ∧ shift N ω ∈ B (pos ω N)} := by
    have : {ω : Steps d | shift N ω ∈ B (pos ω N)} = ⋃ x : Site d, {ω | pos ω N = x} ∩ (shift N ⁻¹' (B x)) := by
      ext ω; simp
    have hS : MeasurableSet {ω : Steps d | shift N ω ∈ B (pos ω N)} := by
      rw [this]
      exact MeasurableSet.iUnion fun x => (((dep_pos (k := N) le_rfl).comp fun y => y = x).measurableSet).inter (measurable_shift N (hB x))
    exact mA.inter hS
  refine ⟨mE, ?_⟩
  rw [Pr_splice mE N, Pr_eq_integral mA, ← integral_mul_const]
  refine integral_mono ?_ (((integrable_const _).indicator mA).mul_const _) fun ω => ?_
  · have hdE : Dep (d := d) N fun ω => Pr {ω' | splice N ω ω' ∈ {ω | ω ∈ A ∧ shift N ω ∈ B (pos ω N)}} := fun ω ω' H => by
      have : ∀ ω'', splice N ω ω'' = splice N ω' ω'' := fun ω'' => by
        funext i; simp only [splice]; split_ifs with h
        · exact H i h
        · rfl
      simp only [this]
    exact hdE.integrable
  · beta_reduce
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, one_mul]
      refine (Pr_mono fun ω' hω' => ?_).trans (hq (pos ω N))
      simpa only [mem_ofPred_eq, shift_splice, pos_splice_le le_rfl] using hω'.2
    · rw [indicator_of_notMem hω, zero_mul]
      have e : {ω' : Steps d | splice N ω ω' ∈ {ω | ω ∈ A ∧ shift N ω ∈ B (pos ω N)}} = ∅ := by
        ext ω'
        have : (splice N ω ω' ∈ A) = (ω ∈ A) := hA.splice ω ω'
        simp only [mem_ofPred_eq, this, mem_empty_iff_false, iff_false]; exact fun h => hω h.1
      rw [e]; simp [Pr]

/-- Much occupation of the ball about the position at time `t` before that time. -/
def PastBad (r H η : ℝ) (t : ℕ) (ω : Steps d) : Prop :=
  η < (∑ j ∈ Finset.range t, indicator (Metric.ball (0 : Eu d) H) 1 (r⁻¹ • emb (pos ω j - pos ω t))) / r ^ d

omit [NeZero d] in
lemma dep_past (r H η : ℝ) (t : ℕ) : Dep (d := d) t (PastBad r H η t) := fun ω ω' h => by
  have h1 : ∀ j ≤ t, pos ω j = pos ω' j := fun j hj => dep_pos hj ω ω' h
  unfold PastBad
  rw [Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.mem_range.1 hj).le, h1 t le_rfl]]

lemma past_le {r H η : ℝ} (hr : 0 < r) (t : ℕ) :
    Pr {ω : Steps d | PastBad r H η t ω} ≤ Pr {ω : Steps d | ∃ M : ℕ, η < occT r 0 ω M (indicator (Metric.ball 0 H) 1)} := by
  rw [← Pr_rev t (quiet_meas r 0 _ η)]
  refine Pr_mono fun ω hω => ⟨t + 1, lt_of_lt_of_le hω (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  rw [Finset.sum_range_succ', ← Finset.sum_range_reflect]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j hj => le_of_eq ?_) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h1 := Finset.mem_range.1 hj
  rw [zero_add, pos_rev (by omega), show t - 1 - j = t - (j + 1) by omega]

/-- Much occupation of the ball about the start after time `L`. -/
def FutBad (r H η : ℝ) (L : ℕ) (ω : Steps d) : Prop :=
  ∃ M : ℕ, η < occT r (pos ω L) (shift L ω) M (indicator (Metric.ball 0 H) 1)

/-- **One unspoiled success.** -/
theorem one_good {L : ℕ} {A : Set (Steps d)} (hA : Dep L (· ∈ A)) {r H η q : ℝ} (hr : 0 < r)
    (hq : ∀ x : Site d, Pr {ω | ∃ M : ℕ, η < occT r x ω M (indicator (Metric.ball 0 H) 1)} ≤ q) (a M : ℕ) :
    Pr {ω | ¬ ∃ m < M, shift (a + m * L) ω ∈ A ∧ ¬ PastBad r H η (a + m * L) ω ∧ ¬ FutBad r H η L (shift (a + m * L) ω)} ≤
      Real.exp (-(Pr A * M)) + 2 * (M * Pr A * q) := by
  have mA : MeasurableSet A := hA.measurableSet
  obtain ⟨mF, hF⟩ := fut_le hA (fun x => quiet_meas r x _ η) hq
  let S : ℕ → Set (Steps d) := fun m => ({ω | PastBad r H η (a + m * L) ω} ∩ shift (a + m * L) ⁻¹' A) ∪
    shift (a + m * L) ⁻¹' {ω | ω ∈ A ∧ shift L ω ∈ {ω' | ∃ M : ℕ, η < occT r (pos ω L) ω' M (indicator (Metric.ball 0 H) 1)}}
  have hS : ∀ m, Pr (S m) ≤ 2 * (Pr A * q) := fun m => by
    refine (Pr_union _ _).trans ?_
    rw [Pr_indep (D := {ω | PastBad r H η (a + m * L) ω}) (dep_past r H η _) mA, Pr_shift _ mF]
    have := mul_le_mul_of_nonneg_right ((past_le (d := d) (H := H) (η := η) hr (a + m * L)).trans (hq 0)) (Pr_nonneg A)
    linarith
  have hsub : {ω | ¬ ∃ m < M, shift (a + m * L) ω ∈ A ∧ ¬ PastBad r H η (a + m * L) ω ∧ ¬ FutBad r H η L (shift (a + m * L) ω)} ⊆
      {ω | ∀ m < M, shift (a + m * L) ω ∉ A} ∪ ⋃ m ∈ Finset.range M, S m := by
    intro ω hω
    by_cases h : ∀ m < M, shift (a + m * L) ω ∉ A
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨m, hm, hmA⟩ := h
      refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, ?_⟩
      by_contra hcon
      refine hω ⟨m, hm, hmA, fun h1 => hcon (Or.inl ⟨h1, hmA⟩), fun h2 => hcon (Or.inr ⟨hmA, h2⟩)⟩
  refine (Pr_mono hsub).trans ((Pr_union _ _).trans (add_le_add (none_le hA a M) ((Pr_biUnion _ _).trans ?_)))
  refine (Finset.sum_le_sum fun m _ => hS m).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end law

end PartialCubeProfiles
