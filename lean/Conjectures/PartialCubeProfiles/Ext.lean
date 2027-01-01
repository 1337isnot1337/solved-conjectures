import Conjectures.PartialCubeProfiles.Upper
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Countably many occupation tests determine a profile -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- A countable uniformly dense family of tests on a ball. -/
lemma dense_cont (d R : ℕ) : ∃ F : Set (Eu d → ℝ), F.Countable ∧
    (∀ φ ∈ F, Continuous φ ∧ tsupport φ ⊆ Metric.ball 0 R) ∧
    ∀ φ : Eu d → ℝ, Continuous φ → tsupport φ ⊆ Metric.ball 0 R → ∀ ε > 0, ∃ φ' ∈ F, ∀ x, |φ x - φ' x| ≤ ε := by
  let K := Metric.closedBall (0 : Eu d) R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let S : Set C(K, ℝ) := {f | ∃ φ : Eu d → ℝ, Continuous φ ∧ tsupport φ ⊆ Metric.ball 0 R ∧ ∀ x : K, f x = φ x}
  obtain ⟨t, htS, htc, hts⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hch : ∀ f : t, ∃ φ : Eu d → ℝ, Continuous φ ∧ tsupport φ ⊆ Metric.ball 0 R ∧ ∀ x : K, f.1 x = φ x := fun f => htS f.2
  choose g h1 h2 h3 using hch
  have : Countable t := htc.to_subtype
  refine ⟨range g, countable_range g, ?_, fun φ hφ hs ε hε => ?_⟩
  · rintro _ ⟨f, rfl⟩; exact ⟨h1 f, h2 f⟩
  · have hm : (⟨fun x : K => φ x, hφ.comp continuous_subtype_val⟩ : C(K, ℝ)) ∈ closure t :=
      hts ⟨φ, hφ, hs, fun _ => rfl⟩
    obtain ⟨f, hf, hfd⟩ := Metric.mem_closure_iff.1 hm ε hε
    refine ⟨g ⟨f, hf⟩, ⟨_, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have := (ContinuousMap.dist_apply_le_dist (f := (⟨fun x : K => φ x, hφ.comp continuous_subtype_val⟩ : C(K, ℝ))) (g := f) ⟨x, hx⟩).trans hfd.le
      rw [Real.dist_eq, h3 ⟨f, hf⟩ ⟨x, hx⟩] at this; exact this
    · have hx' : x ∉ Metric.ball (0 : Eu d) R := fun h => hx (Metric.ball_subset_closedBall h)
      rw [image_eq_zero_of_notMem_tsupport fun h => hx' (hs h), image_eq_zero_of_notMem_tsupport fun h => hx' (h2 _ h), sub_zero, abs_zero]
      exact hε.le

/-- The countable family. -/
noncomputable def tests (d : ℕ) : Set (Eu d → ℝ) := insert (fun _ => 0) (⋃ R : ℕ, (dense_cont d R).choose)

lemma tests_countable : (tests d).Countable := (countable_iUnion fun R => (dense_cont d R).choose_spec.1).insert _

lemma tests_spec {φ : Eu d → ℝ} (h : φ ∈ tests d) : Continuous φ ∧ HasCompactSupport φ := by
  rcases h with h | h
  · rw [h]; exact ⟨continuous_const, HasCompactSupport.zero⟩
  · obtain ⟨R, hR⟩ := mem_iUnion.1 h
    have := (dense_cont d R).choose_spec.2.1 φ hR
    exact ⟨this.1, (isCompact_closedBall (0 : Eu d) R).of_isClosed_subset (isClosed_tsupport _) (this.2.trans Metric.ball_subset_closedBall)⟩

/-- An enumeration of the family. -/
lemma exists_enum (d : ℕ) : ∃ e : ℕ → Eu d → ℝ, tests d = range e := tests_countable.exists_eq_range (insert_nonempty _ _)

/-- The enumerated tests. -/
noncomputable def te (d : ℕ) : ℕ → Eu d → ℝ := (exists_enum d).choose

lemma te_range : tests d = range (te d) := (exists_enum d).choose_spec
lemma te_spec (j : ℕ) : Continuous (te d j) ∧ HasCompactSupport (te d j) := tests_spec (te_range ▸ ⟨j, rfl⟩)

/-- **The countable family determines the squares of profiles.** -/
theorem sq_ext (hd : 3 ≤ d) {h h' : Eu d → ℝ} {D D' : ℝ} (H : Hom h D) (H' : Hom h' D')
    (he : ∀ j, ∫ x, te d j x * h x ^ 2 = ∫ x, te d j x * h' x ^ 2) : ∀ᵐ x, h x ^ 2 = h' x ^ 2 := by
  have g1 := H.grow hd
  have g2 := H'.grow hd
  have key : ∀ φ : Eu d → ℝ, Continuous φ → HasCompactSupport φ → ∫ x, φ x * h x ^ 2 = ∫ x, φ x * h' x ^ 2 := fun φ hφ hc => by
    obtain ⟨R', hR'⟩ := hc.isCompact.isBounded.subset_ball 0
    obtain ⟨R, hR⟩ := exists_nat_ge R'
    have hs := hR'.trans (Metric.ball_subset_ball hR)
    have est : ∀ {h : Eu d → ℝ} {D : ℝ} (_ : Grow volume (fun x => h x ^ 2) D), ∀ δ > 0, ∀ φ' : Eu d → ℝ, Continuous φ' →
        tsupport φ' ⊆ Metric.ball 0 R → (∀ x, |φ x - φ' x| ≤ δ) →
        |(∫ x, φ x * h x ^ 2) - ∫ x, φ' x * h x ^ 2| ≤ δ * ∫ x in Metric.ball 0 R, h x ^ 2 := fun {h D} g δ hδ φ' c1 c2 c3 => by
      have hc' : HasCompactSupport φ' := (isCompact_closedBall (0 : Eu d) R).of_isClosed_subset (isClosed_tsupport _) (c2.trans Metric.ball_subset_closedBall)
      rw [← integral_sub (g.integrable_mul hφ hc) (g.integrable_mul c1 hc'), ← integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ?_ ?_
      · exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (Integrable.const_mul (g.int R) δ)
      · refine ae_of_all _ fun x => ?_
        beta_reduce
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ Metric.ball (0 : Eu d) R
        · rw [indicator_of_mem hx, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ h x ^ 2 by positivity)]
          exact mul_le_mul_of_nonneg_right (c3 x) (by positivity)
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h' => hx (hs h'), image_eq_zero_of_notMem_tsupport fun h' => hx (c2 h')]
          simp
    set K := (∫ x in Metric.ball (0 : Eu d) R, h x ^ 2) + ∫ x in Metric.ball (0 : Eu d) R, h' x ^ 2
    have hK : 0 ≤ K := add_nonneg (integral_nonneg fun x => by positivity) (integral_nonneg fun x => by positivity)
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨φ', hφ', hcl⟩ := (dense_cont d R).choose_spec.2.2 φ hφ hs (ε / (K + 1)) (by positivity)
    have hsp := (dense_cont d R).choose_spec.2.1 φ' hφ'
    obtain ⟨j, hj⟩ : φ' ∈ range (te d) := te_range ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨R, hφ'⟩)
    have e1 := est g1 _ (by positivity) φ' hsp.1 hsp.2 hcl
    have e2 := est g2 _ (by positivity) φ' hsp.1 hsp.2 hcl
    have e3 := he j
    rw [hj] at e3
    have e4 : ε / (K + 1) * K ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    rw [abs_le] at e1 e2 ⊢
    have e5 : ε / (K + 1) * K = ε / (K + 1) * (∫ x in Metric.ball (0 : Eu d) R, h x ^ 2) + ε / (K + 1) * ∫ x in Metric.ball (0 : Eu d) R, h' x ^ 2 := mul_add _ _ _
    constructor <;> linarith
  exact ae_eq_of_integral_contDiff_smul_eq (locInt_of_balls g1.int) (locInt_of_balls g2.int) fun g a b => by
    simpa only [smul_eq_mul] using key g a.continuous b

lemma prof_congr [NeZero d] {h h' : Eu d → ℝ} (he : ∀ᵐ x, h x ^ 2 = h' x ^ 2) : prof h = prof h' := by
  funext ⟨o, φ⟩
  cases o with
  | none => exact integral_congr_ae (by filter_upwards [he] with x hx using by rw [hx])
  | some V => exact integral_congr_ae (by filter_upwards [he] with x hx using by rw [hx])

end PartialCubeProfiles
