import Conjectures.PartialCubeProfiles.Scan
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finsupp.Encodable

/-! # A countable family of constraints that determines the limits -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Local patterns: finitely supported potentials with values in `ℚ≥0 ∪ {∞}`. -/
abbrev Pat (d : ℕ) := Site d →₀ WithTop ℚ≥0

/-- The factor `e^(-t)`, with `e^(-∞) = 0`. -/
noncomputable def ex : WithTop ℚ≥0 → ℝ
  | ⊤ => 0
  | (q : ℚ≥0) => Real.exp (-(q : ℝ))

/-- The factors `e^(-V(u))` of a pattern. -/
noncomputable def wt (V : Pat d) (u : Site d) : ℝ := ex (V u)

lemma ex_nonneg : ∀ t, 0 ≤ ex t
  | ⊤ => le_rfl
  | (q : ℚ≥0) => (Real.exp_pos _).le

lemma ex_le_one : ∀ t, ex t ≤ 1
  | ⊤ => zero_le_one
  | (q : ℚ≥0) => Real.exp_le_one_iff.2 (neg_nonpos.2 (by exact_mod_cast q.2))

lemma ex_zero : ex 0 = 1 := by
  change Real.exp (-((0 : ℚ≥0) : ℝ)) = 1; simp

lemma wt_pat (V : Pat d) : IsPat (wt V) V.support :=
  ⟨fun _ => ex_nonneg _, fun _ => ex_le_one _, fun u hu => by rw [wt, Finsupp.notMem_support_iff.1 hu, ex_zero]⟩

/-- Smooth tests supported in a ball admit a countable family that approximates all of them. -/
lemma dense_tests (d R : ℕ) : ∃ F : Set (Eu d → ℝ), F.Countable ∧
    (∀ φ ∈ F, Smooth φ ∧ tsupport φ ⊆ Metric.ball 0 R) ∧
    ∀ φ : Eu d → ℝ, Smooth φ → tsupport φ ⊆ Metric.ball 0 R → ∀ ε > 0, ∃ φ' ∈ F, ∀ x, |tst φ x - tst φ' x| ≤ ε := by
  let K := Metric.closedBall (0 : Eu d) R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcpt : ∀ φ : Eu d → ℝ, tsupport φ ⊆ Metric.ball 0 R → HasCompactSupport φ := fun φ h =>
    (isCompact_closedBall (0 : Eu d) R).of_isClosed_subset (isClosed_tsupport _) (h.trans Metric.ball_subset_closedBall)
  let S : Set C(K, ℝ) := {f | ∃ φ : Eu d → ℝ, Smooth φ ∧ tsupport φ ⊆ Metric.ball 0 R ∧ ∀ x : K, f x = tst φ x}
  obtain ⟨t, htS, htc, hts⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hch : ∀ f : t, ∃ φ : Eu d → ℝ, Smooth φ ∧ tsupport φ ⊆ Metric.ball 0 R ∧ ∀ x : K, f.1 x = tst φ x := fun f => htS f.2
  choose g h1 h2 h3 using hch
  have : Countable t := htc.to_subtype
  refine ⟨range g, countable_range g, ?_, fun φ hφ hs ε hε => ?_⟩
  · rintro _ ⟨f, rfl⟩; exact ⟨h1 f, h2 f⟩
  · have hm : (⟨fun x : K => tst φ x, (tst_cont hφ).comp continuous_subtype_val⟩ : C(K, ℝ)) ∈ closure t :=
      hts ⟨φ, hφ, hs, fun _ => rfl⟩
    obtain ⟨f, hf, hfd⟩ := Metric.mem_closure_iff.1 hm ε hε
    refine ⟨g ⟨f, hf⟩, ⟨_, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have := (ContinuousMap.dist_apply_le_dist (f := (⟨fun x : K => tst φ x, (tst_cont hφ).comp continuous_subtype_val⟩ : C(K, ℝ))) (g := f) ⟨x, hx⟩).trans hfd.le
      rw [Real.dist_eq, h3 ⟨f, hf⟩ ⟨x, hx⟩] at this; exact this
    · have hx' : x ∉ Metric.ball (0 : Eu d) R := fun h => hx (Metric.ball_subset_closedBall h)
      rw [tst_zero fun h => hx' (hs h), tst_zero fun h => hx' (h2 _ h), sub_zero, abs_zero]; exact hε.le

lemma disc_mono [NeZero d] (w : Site d → ℝ) (K : Finset (Site d)) (s : ℝ) {B B' : Finset (Site d)} (h : B ⊆ B')
    (x : Site d) (ω : Steps d) (N : ℕ) : disc w K s B x ω N ≤ disc w K s B' x ω N :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

lemma occT_add (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (φ φ' : Eu d → ℝ) :
    occT r x ω N (fun y => φ y + φ' y) = occT r x ω N φ + occT r x ω N φ' := by
  simp only [occT, Finset.sum_add_distrib, add_div]

lemma occT_mul (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (a : ℝ) (φ : Eu d → ℝ) :
    occT r x ω N (fun y => a * φ y) = a * occT r x ω N φ := by
  simp only [occT, ← Finset.mul_sum, mul_div_assoc]

/-- **A determining family.** -/
theorem family [NeZero d] (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) : ∃ F : Set (ℝ → Site d → Steps d → ℕ → Prop), F.Countable ∧
    (∀ P ∈ F, ∃ q' > q, Good q' P) ∧
    ∀ (ι : Type) (L : Ultrafilter ι) (r : ι → ℝ) (x : ι → Site d) (ω : ι → Steps d) (N : ι → ℕ) (b : ℝ≥0∞),
      Tendsto r L atTop → (∀ P ∈ F, ∀ᶠ i in L, P (r i) (x i) (ω i) (N i)) →
      (∀ c > b, ∀ᶠ i in L, ENNReal.ofReal (N i / r i ^ d) ≤ c) →
      ∃ h, Prof h (2 * d * q) b ∧
        (∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
          Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y * h y ^ 2))) ∧
        ∀ (V : Pat d) (φ : Eu d → ℝ), Continuous φ → HasCompactSupport φ →
          Tendsto (fun i => trT (wt V) (r i) (x i) (ω i) (N i) φ) L
            (𝓝 (∫ y, φ y * (1 - Real.exp (-(capW (wt V) V.support * h y ^ 2))))) := by
  have hdp := d_pos (d := d)
  choose T hTc hT1 hT2 using dense_tests d
  have hcpt : ∀ R, ∀ φ ∈ T R, HasCompactSupport φ := fun R φ h =>
    (isCompact_closedBall (0 : Eu d) R).of_isClosed_subset (isClosed_tsupport _) ((hT1 R φ h).2.trans Metric.ball_subset_closedBall)
  have hball : ∀ R : ℕ, ∀ φ ∈ T R, ∀ x ∈ tsupport φ, ‖x‖ < ((R + 1 : ℕ) : ℝ) := fun R φ h x hx => by
    have := (hT1 R φ h).2 hx; rw [mem_ball_zero_iff] at this; push_cast; linarith
  have hlev : ∀ m : ℕ, 0 < q + 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hdisc : ∀ (V : Pat d) (H l : ℕ), ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Good (d := d) (q + 1) fun r x ω N => disc (wt V) V.support (δ * r) (gridB d δ ((H : ℝ) + 1)) x ω N ≤ 1 / ((l : ℝ) + 1) * r ^ d :=
    fun V H l => good_disc (wt_pat V) hd (by positivity) (by positivity) (by positivity)
  choose δ₀ hδ₀ hδG using hdisc
  have hδm : ∀ V H l, ∀ m : ℕ, 0 < δ₀ V H l / ((m : ℝ) + 1) ∧ δ₀ V H l / ((m : ℝ) + 1) ≤ δ₀ V H l := fun V H l m =>
    ⟨div_pos (hδ₀ V H l) (by positivity), div_le_self (hδ₀ V H l).le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  let F1 : Site d × ℕ → (ℝ → Site d → Steps d → ℕ → Prop) := fun p r x ω N =>
    occT r x ω N (indicator (Metric.ball (emb p.1) ((p.2 : ℝ) + 1)) 1) ≤ gC * (q + 1) * ((p.2 : ℝ) + 1) ^ 2
  let F2 : (Σ R : ℕ, T R × ℕ) → (ℝ → Site d → Steps d → ℕ → Prop) := fun p r x ω N =>
    occT r x ω N (tst p.2.1.1) / (2 * d) < (q + 1 / ((p.2.2 : ℝ) + 1)) +
      tC hd (hT1 _ _ p.2.1.2).1 (hcpt _ _ p.2.1.2) (hball _ _ p.2.1.2) / r *
        occT r x ω N (indicator (Metric.ball 0 ((p.1 + 1 : ℕ) : ℝ)) 1)
  let F3 : Pat d × ℕ × ℕ × ℕ → (ℝ → Site d → Steps d → ℕ → Prop) := fun p r x ω N =>
    disc (wt p.1) p.1.support (δ₀ p.1 p.2.1 p.2.2.1 / ((p.2.2.2 : ℝ) + 1) * r)
      (gridB d (δ₀ p.1 p.2.1 p.2.2.1 / ((p.2.2.2 : ℝ) + 1)) ((p.2.1 : ℝ) + 1)) x ω N ≤ 1 / ((p.2.2.1 : ℝ) + 1) * r ^ d
  have : ∀ R, Countable (T R) := fun R => (hTc R).to_subtype
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  have : Countable (WithTop ℚ≥0) := inferInstanceAs (Countable (Option ℚ≥0))
  have : Countable (Pat d) := inferInstance
  refine ⟨range F1 ∪ range F2 ∪ range F3, ((countable_range _).union (countable_range _)).union (countable_range _), ?_, ?_⟩
  · rintro P ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact ⟨q + 1, by simp, good_growth hd (by linarith) (by linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]) _⟩
    · exact ⟨q + 1 / ((p.2.2 : ℝ) + 1), lt_add_of_pos_right _ (by positivity), good_test hd _ _ (by positivity) _ (hlev _)⟩
    · exact ⟨q + 1, by simp, hδG _ _ _ _ (hδm _ _ _ _).1 (hδm _ _ _ _).2⟩
  intro ι L r x ω N b hr hF hb
  have hr0 := hr.eventually_gt_atTop 0
  set A := gC * (q + 1) * ((d : ℝ) + 3) ^ 2 with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; unfold gC; positivity
  have hA : ∀ y : Eu d, ∀ R : ℝ, 1 ≤ R → ∀ᶠ i in L, occT (r i) (x i) (ω i) (N i) (indicator (Metric.ball y R) 1) ≤ A * R ^ 2 := by
    intro y R hR
    set n := ⌈R + d⌉₊ with hn
    have hn1 : R + d ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < R + d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : Metric.ball y R ⊆ Metric.ball (emb (flr y)) ((n : ℝ) + 1) := fun z hz => by
      rw [mem_ball_iff_norm] at hz ⊢
      have h1 := norm_flr_sub y
      have h2 := norm_sub_le_norm_sub_add_norm_sub z y (emb (flr y))
      rw [norm_sub_rev y] at h2; linarith
    filter_upwards [hr0, hF (F1 (flr y, n)) (Or.inl (Or.inl ⟨_, rfl⟩))] with i hi h1
    refine (occT_mono hi _ _ _ fun z => indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) z).trans (h1.trans ?_)
    rw [hAdef, mul_assoc (gC * (q + 1)), ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by unfold gC; positivity)
    change (n : ℝ) + 1 ≤ _
    nlinarith
  refine (visit_limit hd L hr hA0 hA (a := q) (b := b) ?_ hb).imp fun h h1 => ⟨h1.1, h1.2.1, fun V φ hφ hc => ?_⟩
  · intro φ hφ hc ε hε
    obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_ball 0
    set R := ⌈ρ⌉₊ with hR
    have hsR : tsupport φ ⊆ Metric.ball 0 (R : ℝ) := hρ.trans (Metric.ball_subset_ball (Nat.le_ceil _))
    set M := A * ((R + 1 : ℕ) : ℝ) ^ 2 with hM
    have hM0 : 0 ≤ M := by positivity
    obtain ⟨φ', hφ', hclose⟩ := hT2 R φ hφ hsR (ε / (4 * (M + 1))) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    have hlim : Tendsto (fun i => tC hd (hT1 _ _ hφ').1 (hcpt _ _ hφ') (hball _ _ hφ') / r i * M) L (𝓝 0) := by
      simpa using (hr.const_div_atTop (tC hd (hT1 _ _ hφ').1 (hcpt _ _ hφ') (hball _ _ hφ'))).mul_const M
    have hC0 : 0 ≤ tC hd (hT1 _ _ hφ').1 (hcpt _ _ hφ') (hball _ _ hφ') :=
      (test_prob hd (hT1 _ _ hφ').1 (hcpt _ _ hφ') (hball _ _ hφ')).choose_spec.1
    filter_upwards [hr0, hF (F2 ⟨R, ⟨φ', hφ'⟩, m⟩) (Or.inl (Or.inr ⟨_, rfl⟩)),
      hA 0 ((R + 1 : ℕ) : ℝ) (by push_cast; linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]),
      hlim.eventually_lt_const (show 0 < ε / 4 by positivity)] with i hi h1 h2 h3
    have h4 : occT (r i) (x i) (ω i) (N i) (tst φ) ≤ occT (r i) (x i) (ω i) (N i) (tst φ') + ε / 4 := by
      have h5 : occT (r i) (x i) (ω i) (N i) (tst φ) ≤ occT (r i) (x i) (ω i) (N i)
          (fun y => tst φ' y + ε / (4 * (M + 1)) * indicator (Metric.ball 0 ((R + 1 : ℕ) : ℝ)) 1 y) := by
        refine occT_mono hi _ _ _ fun y => ?_
        by_cases hy : y ∈ Metric.ball (0 : Eu d) ((R + 1 : ℕ) : ℝ)
        · rw [indicator_of_mem hy]
          have := (abs_le.1 (hclose y)).2
          simp only [Pi.one_apply, mul_one]; linarith
        · rw [indicator_of_notMem hy, tst_zero, tst_zero, mul_zero, add_zero]
          · exact fun h => hy (by rw [mem_ball_zero_iff]; exact hball R φ' hφ' y h)
          · refine fun h => hy (Metric.ball_subset_ball ?_ (hsR h)); push_cast; linarith
      rw [occT_add, occT_mul] at h5
      refine h5.trans (add_le_add_right ?_ _)
      calc _ ≤ ε / (4 * (M + 1)) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h6 : occT (r i) (x i) (ω i) (N i) (tst φ') / (2 * d) < q + 1 / ((m : ℝ) + 1) + ε / 4 := by
      refine lt_of_lt_of_le h1 (add_le_add_right ?_ _)
      exact (mul_le_mul_of_nonneg_left h2 (div_nonneg hC0 hi.le)).trans h3.le
    have hd1 : (1 : ℝ) ≤ 2 * d := by have : (3 : ℝ) ≤ d := by exact_mod_cast hd
                                     linarith
    calc _ ≤ (occT (r i) (x i) (ω i) (N i) (tst φ') + ε / 4) / (2 * d) := div_le_div_of_nonneg_right h4 (by positivity)
      _ ≤ occT (r i) (x i) (ω i) (N i) (tst φ') / (2 * d) + ε / 4 := by
          rw [add_div]; exact add_le_add_right (div_le_self (by positivity) hd1) _
      _ ≤ _ := by linarith
  · refine h1.2.2 _ _ (wt_pat V) (fun H lam hH hlam => ?_) φ hφ hc
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hlam
    set n := ⌈H⌉₊
    have ht : Tendsto (fun m : ℕ => δ₀ V n l / ((m : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (hδm V n l m).1⟩
      exact Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun m => ?_))
    filter_upwards [hr0, hF (F3 (V, n, l, m)) (Or.inr ⟨_, rfl⟩)] with i hi h1
    have hsub : gridB d (δ₀ V n l / ((m : ℝ) + 1)) H ⊆ gridB d (δ₀ V n l / ((m : ℝ) + 1)) ((n : ℝ) + 1) := fun β hβ => by
      rw [mem_gridB (hδm V n l m).1] at hβ ⊢
      exact fun j => (hβ j).trans ((Nat.le_ceil H).trans (by linarith))
    exact (disc_mono _ _ _ hsub _ _ _).trans (h1.trans (mul_le_mul_of_nonneg_right hl.le (by positivity)))

end PartialCubeProfiles
