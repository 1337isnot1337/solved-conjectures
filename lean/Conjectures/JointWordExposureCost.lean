import Conjectures.JointWordClusterGrowth

/-! If a large part remains outside the cluster, a mass-biased ordered
pair produces a definite expected gain. It suffices to count pairs
whose first hit is inside and whose second hit is that one part. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P : Type*} {x : P → ℝ} (S : Finset P)

theorem part_bound (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) (i : P) : x i ≤ 1 := by
  simpa only [sum_singleton,hs.tsum_eq] using
    hs.summable.sum_le_tsum {i} (fun k _ => hx k)

theorem gain_range (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) (i j : P) :
    gain x S i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hb (k : P) : x k ∈ Set.Icc (0 : ℝ) 1 := ⟨hx k,part_bound hx hs k⟩
  unfold gain
  split <;> split
  · simp
  · exact hb j
  · exact hb i
  · simp

def flow (x : P → ℝ) (S : Finset P) (p : P × P) := x p.1 * x p.2 * gain x S p.1 p.2

theorem flow_nonneg (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) (p : P × P) :
    0 ≤ flow x S p :=
  mul_nonneg (mul_nonneg (hx _) (hx _)) (gain_range S hx hs _ _).1

theorem flow_summable (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) : Summable (flow x S) :=
  Summable.of_nonneg_of_le (flow_nonneg S hx hs)
    (fun p => mul_le_of_le_one_right (mul_nonneg (hx p.1) (hx p.2)) (gain_range S hx hs _ _).2)
    (hs.summable.mul_of_nonneg hs.summable hx hx)

def meanGain (x : P → ℝ) (S : Finset P) := ∑' p, flow x S p

theorem meanGain_part (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) {j : P} (hj : j ∉ S) :
    (∑ i ∈ S, x i) * x j ^ 2 ≤ meanGain x S := by
  have hh := (flow_summable S hx hs).sum_le_tsum (S ×ˢ {j})
    (fun p _ => flow_nonneg S hx hs p)
  rw [sum_product] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_singleton,flow,gain,ite_eq_left hi,ite_eq_right hj,pow_two,mul_assoc]

/-- A fixed lower bound on the initial cluster is sufficient throughout,
because mergers only increase its mass. -/
theorem outside_cost (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ η) (ht : δ ≤ ∑ i ∈ S, x i) :
    δ * η^2 * ticket (∃ j ∉ S, η ≤ x j) ≤ meanGain x S := by
  unfold ticket
  split
  · next hh =>
    obtain ⟨j,hj,hm⟩ := hh
    rw [mul_one]
    exact (mul_le_mul ht (pow_le_pow_left₀ he hm 2) (sq_nonneg _)
      (hd.trans ht)).trans (meanGain_part S hx hs hj)
  · rw [mul_zero]
    exact tsum_nonneg (flow_nonneg S hx hs)

end
end FerayNonpower.Joint
