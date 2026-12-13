import Conjectures.RuzsaUniformDensityWeyl

/-! Joint interval moments, including subtraction of the target density. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter MeasureTheory UnitAddTorus Metric
open scoped BigOperators Topology ENNReal

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def event (S : Finset Ω) (B : Set UnitAddCircle) : Set (UnitAddTorus Ω) :=
  Set.univ.pi fun i => if i ∈ S then B else Set.univ

omit [Fintype Ω] in
theorem event_mem (S : Finset Ω) (B : Set UnitAddCircle) (z : UnitAddTorus Ω) :
    z ∈ event S B ↔ ∀ i ∈ S, z i ∈ B := by
  simp [event]

theorem event_volume (S : Finset Ω) (B : Set UnitAddCircle) :
    volume (event S B) = volume B ^ S.card := by
  unfold event
  rw [volume_pi_pi]
  simp only [apply_ite (volume : Measure UnitAddCircle), measure_univ, ← prod_filter,
    filter_mem_eq_inter, univ_inter, prod_const]

private theorem null_frontier_event (S : Finset Ω) (r : ℝ) :
    volume (frontier (event S (ball 0 r))) = 0 := by
  have ho : IsOpen (event S (ball 0 r)) := by
    exact isOpen_set_pi (Set.finite_univ) fun i _ => by
      split <;> [exact isOpen_ball; exact isOpen_univ]
  have hc : IsClosed (event S (closedBall 0 r)) := by
    exact isClosed_set_pi fun i _ => by split <;> [exact isClosed_closedBall; exact isClosed_univ]
  have hs : event S (ball 0 r) ⊆ event S (closedBall 0 r) :=
    Set.pi_mono fun i _ => by split <;> [exact ball_subset_closedBall; exact Set.Subset.rfl]
  rw [frontier, ho.interior_eq]
  refine measure_mono_null (Set.sdiff_subset_sdiff_left (closure_minimal hs hc)) ?_
  rw [measure_sdiff hs ho.measurableSet.nullMeasurableSet (measure_ne_top _ _),
    event_volume, event_volume, measure_congr AddCircle.closedBall_ae_eq_ball, tsub_self]

def inside (α : ℝ) (x : UnitAddCircle) : ℝ := if ‖x‖ < α/2 then 1 else 0

private theorem empirical_event {A : Type*} [Fintype A] [Nonempty A] (x : A → UnitAddTorus Ω)
    (S : Finset Ω) (α : ℝ) :
    ((empirical x : Measure _) (event S (ball 0 (α/2)))).toReal =
      𝔼 a, ∏ i ∈ S, inside α (x a i) := by
  classical
  simp only [empirical, ProbabilityMeasure.coe_mk, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.dirac_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card]
  rw [ENNReal.toReal_sum (fun i _ => by
    simp only [Set.indicator]; split <;> simp)]
  conv_rhs => rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [inside, prod_boole, Set.indicator, event_mem, mem_ball, dist_zero_right]
  split <;> simp

variable {s : ℕ}

theorem intervalMoments (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (PairVertex s)) :
    Tendsto (fun n => 𝔼 p : Trials s n, ∏ i ∈ S, inside α (verticals (center n) p i))
      atTop (𝓝 (α ^ S.card)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (cubeLaw hs center) (E := event S (ball 0 (α/2))) (null_frontier_event _ _)
  simp only [ProbabilityMeasure.coe_mk] at h
  have e := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have he : volume (ball (0 : UnitAddCircle) (α/2)) = ENNReal.ofReal α := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), min_eq_right ha']
  simpa only [Function.comp_def, empirical_event,
    event_volume, he, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha] using e

theorem centeredMoments (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (PairVertex s)) (hS : S.Nonempty) :
    Tendsto (fun n => 𝔼 p : Trials s n, ∏ i ∈ S, (inside α (verticals (center n) p i) - α))
      atTop (𝓝 0) := by
  have e : (∑ t ∈ S.powerset, (α ^ t.card) * (-α) ^ (S \ t).card) = 0 := by
    simpa [prod_const, zero_pow hS.card_ne_zero] using
      (prod_add (fun _ => α) (fun _ => -α) S).symm
  simp only [sub_eq_add_neg, prod_add, expect_sum_comm, prod_const, ← expect_mul]
  rw [← e]
  exact tendsto_finsetSum _ fun t _ => (intervalMoments hs center ha ha' t).mul_const _

end Conjectures.Ruzsa
