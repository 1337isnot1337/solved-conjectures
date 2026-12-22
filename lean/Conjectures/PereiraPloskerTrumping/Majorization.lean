module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

/-! # Majorization of countable probability vectors -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {ι κ : Type*}

/-- A probability vector: nonnegative entries of sum one. -/
def IsProb (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ HasSum x 1

/-- The sum of the `k` largest entries, as a supremum over index sets of size at most `k`. -/
noncomputable def topSum (x : ι → ℝ) (k : ℕ) : ℝ :=
  ⨆ s : {s : Finset ι // s.card ≤ k}, ∑ i ∈ s.1, x i

/-- `x ≺ y`: the sorted partial sums of `x` are at most those of `y`, and the totals agree. -/
def Majorized (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  (∀ k, topSum x k ≤ topSum y k) ∧ ∑' i, x i = ∑' j, y j

/-- All pairwise products. -/
def tensor {γ : Type*} (x : ι → ℝ) (c : γ → ℝ) : ι × γ → ℝ := fun p => x p.1 * c p.2

lemma sum_le_topSum {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) (hs : Summable x) {k : ℕ} (s : Finset ι)
    (h : s.card ≤ k) : ∑ i ∈ s, x i ≤ topSum x k := by
  refine le_ciSup (f := fun s : {s : Finset ι // s.card ≤ k} => ∑ i ∈ s.1, x i)
    ⟨∑' i, x i, ?_⟩ ⟨s, h⟩
  rintro _ ⟨t, rfl⟩
  exact hs.sum_le_tsum _ fun i _ => h0 i

lemma topSum_le {x : ι → ℝ} {k : ℕ} {M : ℝ} (h : ∀ s : Finset ι, s.card ≤ k → ∑ i ∈ s, x i ≤ M) :
    topSum x k ≤ M :=
  haveI : Nonempty {s : Finset ι // s.card ≤ k} := ⟨⟨∅, by simp⟩⟩
  ciSup_le fun s => h s.1 s.2

/-- For a decreasing sequence `topSum` is the ordinary partial sum. -/
theorem topSum_eq_sum_range {x : ℕ → ℝ} (h0 : ∀ i, 0 ≤ x i) (hs : Summable x) (ha : Antitone x)
    (k : ℕ) : topSum x k = ∑ i ∈ Finset.range k, x i := by
  refine le_antisymm (topSum_le fun s hsk => ?_) (sum_le_topSum h0 hs _ (by simp))
  have h1 : ∑ i ∈ s, x i ≤ ∑ i ∈ Finset.range s.card, x i := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := Finset.range s.card)),
      ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s) (s₂ := Finset.range s.card))]
    refine add_le_add ?_ le_rfl
    rcases s.card.eq_zero_or_pos with hc | hc
    · simp [Finset.card_eq_zero.1 hc]
    calc ∑ i ∈ s \ (s ∩ Finset.range s.card), x i
        ≤ (s \ (s ∩ Finset.range s.card)).card • x (s.card - 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ha ?_
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_range] at hi
          have h : ¬ i < s.card := fun h => hi.2 ⟨hi.1, h⟩
          omega
      _ = (Finset.range s.card \ (s ∩ Finset.range s.card)).card • x (s.card - 1) := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
            Finset.card_sdiff_of_subset Finset.inter_subset_right, Finset.card_range]
      _ ≤ _ := by
          refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ha ?_
          simp only [Finset.mem_sdiff, Finset.mem_range] at hi
          omega
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsk) fun i _ _ => h0 i)

/-! ### Hinge functions -/

/-- The sum of positive parts above a threshold. -/
noncomputable def phi (x : ι → ℝ) (p : ℝ) : ℝ := ∑' i, max (x i - p) 0

lemma summable_phi {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) (hs : Summable x) {p : ℝ} (hp : 0 ≤ p) :
    Summable fun i => max (x i - p) 0 :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun i => max_le (by linarith) (h0 i)) hs

lemma sum_le_phi {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) (hs : Summable x) {p : ℝ} (hp : 0 ≤ p)
    {k : ℕ} (s : Finset ι) (h : s.card ≤ k) : ∑ i ∈ s, x i ≤ k * p + phi x p := by
  calc ∑ i ∈ s, x i ≤ ∑ i ∈ s, (p + max (x i - p) 0) :=
        Finset.sum_le_sum fun i _ => by linarith [le_max_left (x i - p) 0]
    _ = s.card * p + ∑ i ∈ s, max (x i - p) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp)
        ((summable_phi h0 hs hp).sum_le_tsum _ fun i _ => le_max_right _ _)

/-- A threshold and an index set realizing the largest `k` entries. -/
lemma exists_top {y : κ → ℝ} (h0 : ∀ i, 0 ≤ y i) (hs : Summable y) (k : ℕ) :
    ∃ (t : Finset κ) (p : ℝ), 0 ≤ p ∧ t.card ≤ k ∧ (∀ i ∈ t, p ≤ y i) ∧ (∀ i ∉ t, y i ≤ p) ∧
      (t.card = k ∨ p = 0) := by
  classical
  induction k with
  | zero =>
    obtain ⟨M, hM⟩ : ∃ M, ∀ i, y i ≤ M := ⟨∑' i, y i, fun i => hs.le_tsum i fun j _ => h0 j⟩
    exact ⟨∅, max M 0, le_max_right _ _, by simp, by simp,
      fun i _ => (hM i).trans (le_max_left _ _), Or.inl (by simp)⟩
  | succ k ih =>
    obtain ⟨t, p, hp, htk, h1, h2, h3⟩ := ih
    by_cases hall : ∀ i ∉ t, y i = 0
    · exact ⟨t, 0, le_rfl, by omega, fun i _ => h0 i, fun i hi => (hall i hi).le, Or.inr rfl⟩
    push Not at hall
    obtain ⟨i₀, hi₀, hy₀⟩ := hall
    have hy : 0 < y i₀ := lt_of_le_of_ne (h0 _) hy₀.symm
    have hfin : {i | ¬ y i < y i₀}.Finite := by
      have := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hy)
      exact Filter.eventually_cofinite.1 this
    obtain ⟨j, hj, hjm⟩ := Finset.exists_max_image (hfin.toFinset \ t) y
      ⟨i₀, by simp [hi₀]⟩
    simp only [Finset.mem_sdiff, Finite.mem_toFinset, mem_ofPred_eq, not_lt] at hj hjm
    refine ⟨insert j t, y j, h0 j, by rw [Finset.card_insert_of_notMem hj.2]; omega, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (h2 j hj.2).trans (h1 i hi)
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rcases lt_or_ge (y i) (y i₀) with h | h
      · exact h.le.trans hj.1
      · exact hjm i ⟨h, hi.2⟩
    · rcases h3 with h3 | h3
      · left; rw [Finset.card_insert_of_notMem hj.2, h3]
      · right; exact le_antisymm (h3 ▸ h2 j hj.2) (h0 j)

theorem majorized_iff_phi {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Summable x) (hys : Summable y) (ht : ∑' i, x i = ∑' j, y j) :
    Majorized x y ↔ ∀ p > 0, phi x p ≤ phi y p := by
  constructor
  · rintro ⟨h, -⟩ p hp
    have hfin : {i | ¬ x i < p}.Finite :=
      Filter.eventually_cofinite.1 (hxs.tendsto_cofinite_zero.eventually (gt_mem_nhds hp))
    set s := hfin.toFinset with hsdef
    have hmem : ∀ i, i ∈ s ↔ p ≤ x i := fun i => by simp [hsdef]
    have h1 : phi x p = ∑ i ∈ s, x i - s.card * p := by
      unfold phi
      rw [tsum_eq_sum (s := s), Finset.sum_congr rfl fun i hi =>
        max_eq_left (sub_nonneg.2 ((hmem i).1 hi)), Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      intro i hi
      rw [hmem, not_le] at hi
      exact max_eq_right (by linarith)
    have h2 : topSum y s.card ≤ s.card * p + phi y p :=
      topSum_le fun t ht => sum_le_phi hy hys hp.le t ht
    have h3 := sum_le_topSum hx hxs s le_rfl
    have h4 := h s.card
    linarith
  · intro h
    refine ⟨fun k => topSum_le fun s hs => ?_, ht⟩
    obtain ⟨t, p, hp, htk, h1, h2, h3⟩ := exists_top hy hys k
    have hle : phi x p ≤ phi y p := by
      rcases hp.eq_or_lt with h' | h'
      · subst h'
        simp only [phi, sub_zero, max_eq_left (hx _), max_eq_left (hy _)]
        exact ht.le
      · exact h p h'
    have h4 : phi y p = ∑ i ∈ t, y i - t.card * p := by
      unfold phi
      rw [tsum_eq_sum (s := t), Finset.sum_congr rfl fun i hi =>
        max_eq_left (sub_nonneg.2 (h1 i hi)), Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      intro i hi
      exact max_eq_right (by linarith [h2 i hi])
    have h5 : (k : ℝ) * p = t.card * p := by
      rcases h3 with h3 | h3
      · rw [h3]
      · rw [h3]; simp
    have h6 := sum_le_phi hx hxs hp s hs
    have h7 := sum_le_topSum hy hys t htk
    linarith

/-- The sum of the `k` largest entries does not depend on the labelling of the entries. -/
lemma topSum_comp_equiv {ι' : Type*} (e : ι' ≃ ι) (x : ι → ℝ) (k : ℕ) :
    topSum (x ∘ e) k = topSum x k := by
  unfold topSum
  refine Equiv.iSup_congr
    ⟨fun s => ⟨s.1.map e.toEmbedding, by simpa using s.2⟩,
     fun s => ⟨s.1.map e.symm.toEmbedding, by simpa using s.2⟩,
     fun s => by ext; simp, fun s => by ext; simp⟩ fun s => by simp

/-- If `e` lists the entries of `x` in decreasing order, `topSum` is the ordinary partial sum of
that list.  This applies to countably infinite index types, such as pairs of naturals. -/
theorem topSum_eq_sum_range_of_equiv {x : ι → ℝ} (h0 : ∀ i, 0 ≤ x i) (hs : Summable x) (e : ℕ ≃ ι)
    (ha : Antitone (x ∘ e)) (k : ℕ) : topSum x k = ∑ i ∈ Finset.range k, x (e i) := by
  rw [← topSum_comp_equiv e x k]
  exact topSum_eq_sum_range (fun i => h0 _) (e.summable_iff.2 hs) ha k

/-- Majorization does not depend on the labelling of the entries of either vector. -/
theorem majorized_comp_equiv {ι' κ' : Type*} (e : ι' ≃ ι) (f : κ' ≃ κ) (x : ι → ℝ) (y : κ → ℝ) :
    Majorized (x ∘ e) (y ∘ f) ↔ Majorized x y := by
  unfold Majorized
  simp only [topSum_comp_equiv, Function.comp_apply]
  rw [e.tsum_eq x, f.tsum_eq y]

/-! ### Power sums and entropy -/

/-- `∑ xᵢ^s`. -/
noncomputable def powerSum (x : ι → ℝ) (s : ℝ) : ℝ := ∑' i, x i ^ s

/-- Shannon entropy with the natural logarithm. -/
noncomputable def entropy (x : ι → ℝ) : ℝ := ∑' i, Real.negMulLog (x i)

/-- The defining series of the Shannon entropy converges. -/
def FiniteEntropy (x : ι → ℝ) : Prop := Summable fun i => Real.negMulLog (x i)

lemma IsProb.le_one {x : ι → ℝ} (h : IsProb x) (i : ι) : x i ≤ 1 := by
  rw [← h.2.tsum_eq]; exact h.2.summable.le_tsum i fun j _ => h.1 j

lemma IsProb.summable_rpow {x : ι → ℝ} (h : IsProb x) {s : ℝ} (hs : 1 ≤ s) :
    Summable fun i => x i ^ s :=
  Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (h.1 i) _)
    (fun i => Real.rpow_le_self_of_le_one (h.1 i) (h.le_one i) hs) h.2.summable

lemma IsProb.exists_pos {x : ι → ℝ} (h : IsProb x) : ∃ i, 0 < x i := by
  by_contra hcon
  push Not at hcon
  have : x = fun _ => 0 := funext fun i => le_antisymm (hcon i) (h.1 i)
  have h2 := h.2; rw [this] at h2
  exact zero_ne_one (hasSum_zero.unique h2)

lemma IsProb.powerSum_pos {x : ι → ℝ} (h : IsProb x) {s : ℝ} (hs : 1 ≤ s) : 0 < powerSum x s := by
  obtain ⟨i, hi⟩ := h.exists_pos
  exact (h.summable_rpow hs).tsum_pos (fun i => Real.rpow_nonneg (h.1 i) _) i
    (Real.rpow_pos_of_pos hi _)

lemma IsProb.tensor {γ : Type*} {x : ι → ℝ} {c : γ → ℝ} (h : IsProb x) (hc : IsProb c) :
    IsProb (tensor x c) := by
  refine ⟨fun p => mul_nonneg (h.1 _) (hc.1 _), ?_⟩
  have := h.2.mul hc.2 (h.2.summable.mul_of_nonneg hc.2.summable h.1 hc.1)
  rwa [mul_one] at this

lemma powerSum_tensor {γ : Type*} {x : ι → ℝ} {c : γ → ℝ} (h : IsProb x) (hc : IsProb c)
    {s : ℝ} (hs : 1 ≤ s) : powerSum (tensor x c) s = powerSum x s * powerSum c s := by
  have := (h.summable_rpow hs).hasSum.mul (hc.summable_rpow hs).hasSum
    ((h.summable_rpow hs).mul_of_nonneg (hc.summable_rpow hs)
      (fun i => Real.rpow_nonneg (h.1 i) _) (fun i => Real.rpow_nonneg (hc.1 i) _))
  unfold powerSum
  rw [← this.tsum_eq]
  exact tsum_congr fun p => Real.mul_rpow (h.1 _) (hc.1 _)

/-- The derivative of the power sums at one is minus the entropy. -/
lemma tendsto_entropy {x : ι → ℝ} (h : IsProb x) (hH : FiniteEntropy x) :
    Tendsto (fun u : ℝ => (1 - powerSum x (1 + u)) / u) (𝓝[>] 0) (𝓝 (entropy x)) := by
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun u i => (x i - x i ^ (1 + u)) / u) (g := fun i => Real.negMulLog (x i))
    (bound := fun i => Real.negMulLog (x i)) hH (fun i => ?_) ?_
  · refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [tsum_div_const, Summable.tsum_sub h.2.summable (h.summable_rpow (by
      have := mem_Ioi.1 hu; linarith)), h.2.tsum_eq, powerSum]
  · rcases (h.1 i).eq_or_lt with h0 | h0
    · rw [← h0, Real.negMulLog_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Real.zero_rpow (by have := mem_Ioi.1 hu; linarith)]; simp
    · have hd : HasDerivAt (fun u : ℝ => x i ^ (1 + u)) (x i * Real.log (x i)) 0 := by
        have := HasDerivAt.const_rpow h0 ((hasDerivAt_id (0 : ℝ)).const_add 1)
        simpa [mul_comm] using this
      have := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun u (hu : 0 < u) => (ne_of_gt hu : u ≠ 0)))
      refine (this.neg).congr' ?_ |>.trans (by rw [Real.negMulLog, neg_mul])
      filter_upwards with u
      simp; ring
  · filter_upwards [self_mem_nhdsWithin] with u hu i
    have hu : 0 < u := hu
    have hle : x i ^ (1 + u) ≤ x i :=
      Real.rpow_le_self_of_le_one (h.1 i) (h.le_one i) (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hu.le), div_le_iff₀ hu]
    rcases (h.1 i).eq_or_lt with h0 | h0
    · rw [← h0, Real.negMulLog_zero, Real.zero_rpow (by linarith)]; simp
    · rw [Real.rpow_add h0, Real.rpow_one, Real.negMulLog, Real.rpow_def_of_pos h0]
      nlinarith [Real.add_one_le_exp (Real.log (x i) * u)]

lemma tendsto_powerSum_one {x : ι → ℝ} (h : IsProb x) :
    Tendsto (fun u : ℝ => powerSum x (1 + u)) (𝓝[>] 0) (𝓝 1) := by
  suffices Tendsto (fun u : ℝ => powerSum x (1 + u)) (𝓝[>] 0) (𝓝 (∑' i, x i)) by
    rwa [h.2.tsum_eq] at this
  refine tendsto_tsum_of_dominated_convergence (bound := x) h.2.summable (fun i => ?_) ?_
  · rcases (h.1 i).eq_or_lt with h0 | h0
    · rw [← h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Real.zero_rpow (by have := mem_Ioi.1 hu; linarith)]
    · have : Continuous fun u : ℝ => x i ^ (1 + u) :=
        Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl h0.ne'
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu i
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.1 i) _)]
    exact Real.rpow_le_self_of_le_one (h.1 i) (h.le_one i) (by have := mem_Ioi.1 hu; linarith)

end PereiraPloskerTrumping
