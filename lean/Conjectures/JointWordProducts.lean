import Conjectures.JointWordBounds

/-! Product stationarity determines the joint law on tests. The
stationary power on one coordinate may differ from that on every
other coordinate, and some of the powers may be zero. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : J → Ω → RankSpace} {s : Finset J} {r : J → ℕ}

def productTest (s : Finset J) (X : J → Ω → RankSpace) (F : J → RankTest) (z : Ω) :=
  ∏ j ∈ s, F j (X j z)

def advance (r : J → ℕ) (F : J → RankTest) (j : J) := splitMerge^[r j] (F j)

def Preserves (μ : Measure Ω) (X : J → Ω → RankSpace) (s : Finset J) (r : J → ℕ) : Prop :=
  ∀ F : J → RankTest, (∫ z, productTest s X F z ∂μ) =
    ∫ z, productTest s X (advance r F) z ∂μ

omit [IsProbabilityMeasure μ] in
theorem Preserves.mul (hs : Preserves μ X s r) (k : ℕ) :
    Preserves μ X s (fun j => k * r j) := by
  induction k with
  | zero => intro F; simp only [zero_mul]; rfl
  | succ k ih =>
    intro F
    rw [ih F,hs (advance (fun j => k * r j) F)]
    have he : advance r (advance (fun j => k * r j) F) =
        advance (fun j => (k+1) * r j) F := by
      funext j
      simp only [advance,add_mul,one_mul]
      rw [add_comm,Function.iterate_add_apply]
    rw [he]

theorem product_measurable (hX : ∀ j ∈ s, Measurable (X j)) (F : J → RankTest) :
    Measurable (productTest s X F) :=
  Finset.measurable_prod s fun j hj => (F j).continuous.measurable.comp (hX j hj)

omit [MeasurableSpace Ω] in
theorem product_bound (F : J → RankTest) (z : Ω) :
    |productTest s X F z| ≤ ∏ j ∈ s, ‖F j‖ := by
  rw [productTest,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
    simpa using (F j).norm_coe_le_norm (X j z)

omit [IsProbabilityMeasure μ] in
theorem advance_bound (hX : ∀ j ∈ s, Measurable (X j))
    (hx : ∀ j ∈ s, μ.map (X j) = (stickProbability : Measure RankSpace))
    (r : J → ℕ) (F : J → RankTest) :
    ∀ᵐ z ∂μ, |productTest s X (advance r F) z| ≤ ∏ j ∈ s, ‖F j‖ := by
  have hu : ∀ᵐ z ∂μ, ∀ j ∈ s, massPartition (X j z) := by
    apply (Filter.eventually_all_finset s).mpr
    intro j hj
    rw [← ae_map_iff (hX j hj).aemeasurable measurable_massPartition,hx j hj]
    exact reference_mass
  filter_upwards [hu] with z hz
  rw [productTest,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => step_bound (F j) (r j) (hz j hj)

omit [IsProbabilityMeasure μ] in
theorem product_corr {i : J} (hi : i ∉ s) (F : J → RankTest) :
    (∫ z, productTest (insert i s) X F z ∂μ) = corr μ (X i) (productTest s X F) (F i) := by
  simp only [corr,productTest,prod_insert hi]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

omit [IsProbabilityMeasure μ] in
theorem Preserves.advances {i : J} (hi : i ∉ s)
    (hX : ∀ j ∈ s, Measurable (X j))
    (hx : ∀ j ∈ s, μ.map (X j) = (stickProbability : Measure RankSpace))
    (hs : Preserves μ X (insert i s) r) (hr : 0 < r i) (F : J → RankTest) :
    Advances μ (X i) (productTest s X F) (∏ j ∈ s, ‖F j‖) := by
  intro k
  let d := fun j => k * r j
  refine ⟨k * r i, Nat.le_mul_of_pos_right k hr,productTest s X (advance d F),
    product_measurable hX _,advance_bound hX hx d F,?_⟩
  intro G
  let H := Function.update F i G
  have he : productTest s X H = productTest s X F := by
    funext z
    exact prod_congr rfl fun j hj => by
      simp [H,Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  have he' : productTest s X (advance d H) = productTest s X (advance d F) := by
    funext z
    exact prod_congr rfl fun j hj => by
      simp [advance,H,Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  have hm := hs.mul k H
  change (∫ z, productTest (insert i s) X H z ∂μ) =
    ∫ z, productTest (insert i s) X (advance d H) z ∂μ at hm
  rw [product_corr hi,product_corr hi,he,he'] at hm
  simpa only [advance,H,Function.update_self,d] using hm

theorem product_limit (hX : ∀ j ∈ s, Measurable (X j))
    (hx : ∀ j ∈ s, μ.map (X j) = (stickProbability : Measure RankSpace))
    (hs : ∀ t ⊆ s, ∀ i ∈ t, ∃ r : J → ℕ, 0 < r i ∧ Preserves μ X t r)
    (F : J → RankTest) :
    (∫ z, productTest s X F z ∂μ) = ∏ j ∈ s, stickMean (F j) := by
  induction s using Finset.induction_on with
  | empty => simp [productTest]
  | @insert i s hi ih =>
    have hsub := subset_insert i s
    have hX' j hj := hX j (hsub hj)
    have hx' j hj := hx j (hsub hj)
    obtain ⟨r,hr,hp⟩ := hs _ Subset.rfl i (mem_insert_self i s)
    have ha := hp.advances hi hX' hx' hr F
    have hu := ha.signed (hX i (mem_insert_self i s)) (hx i (mem_insert_self i s))
      (product_measurable hX' F) (Eventually.of_forall (product_bound F)) (F i)
    rw [product_corr hi,hu,ih hX' hx' (fun t ht => hs t (ht.trans hsub)),prod_insert hi,mul_comm]


end
end FerayNonpower.Joint
