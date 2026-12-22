import Conjectures.CliqueFreePackingSharpPlan

/-! Outside the chosen groups use the entries of the active plan,
scaled by θ. On each active line these entries sum to one before the
grouped entries are suppressed. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {y q : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {η p θ R μ : ℝ} {b : B} {z : Fin k ⊕ V} {i : Cell B k V}

def propose {I : Type} [DecidableEq I] (y : I → ℝ) (θ : ℝ) (G : Finset I) (i : I) :=
  if i ∈ G then 0 else θ*y i

theorem site_of_line (hi : i ∈ line D b z) : z ∈ sites D b := by
  cases z with
  | inl r =>
    obtain ⟨ha,he⟩ := resource_iff.mp hi
    exact inl_mem_disjSum.mpr (he ▸ (supported_iff.mp ha).2.1)
  | inr c =>
    obtain ⟨ha,he⟩ := resource_iff.mp hi
    exact inr_mem_disjSum.mpr (he ▸ (supported_iff.mp ha).2.2.1)

private theorem factor_limit (hη : 0 < η) (hs : η ≤ 1/30) :
    (1+η/100)^2 / (1-η) ≤ 4 := by
  rw [div_le_iff₀ (show 0 < 1-η by linarith)]
  nlinarith only [hs,mul_le_mul_of_nonneg_left hs hη.le]

theorem Plan.pointwise (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hη : 0 < η) (hs : η ≤ 1/30) (i : Cell B k V) :
    y i ≤ ((1+η/100)^2)/(1-η)*p*f.x i := by
  have he : 0 < 1-η := by linarith
  have hx := a.nn i
  by_cases hi : i ∈ support D i.1
  · have hr : Sum.inl (row i) ∈ sites D i.1 := inl_mem_disjSum.mpr (supported_iff.mp hi).2.1
    have hc : Sum.inr (col i) ∈ sites D i.1 := inr_mem_disjSum.mpr (supported_iff.mp hi).2.2.1
    have hw : f.w i ≤ ((1+η/100)*p) * ((1+η/100)*p) * f.x i :=
      mul_le_mul_of_nonneg_right (mul_le_mul (a.upper _ _ hr) (a.upper _ _ hc)
        (hp.le.trans (a.lower _ _ hc)) (by positivity)) hx
    apply le_of_mul_le_mul_left _ (mul_pos hp he)
    exact ((h.bound i hi).trans hw).trans_eq (by field_simp)
  rw [h.off i hi]
  positivity

theorem Plan.entry (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hη : 0 < η) (hs : η ≤ 1/30) (i : Cell B k V) :
    y i ≤ 4*p*f.x i :=
  (h.pointwise a hp hη hs i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor_limit hη hs) hp.le) (a.nn i))

theorem Plan.line_entry (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hη : 0 < η) (hs : η ≤ 1/30) (hz : z ∈ sites D b) (i : Cell B k V) :
    y i ≤ 4*f.u b z i := by
  rw [Weights.u,← mul_assoc]
  exact (h.entry a hp hη hs i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.lower b z hz) (by norm_num)) (a.nn i))

variable [DecidableEq B] [DecidableEq V]

omit [Fintype B] [Fintype V] in
theorem propose_skip (y : Cell B k V → ℝ) (θ : ℝ) (hi : i ∈ G) : propose y θ G i = 0 :=
  ite_eq_left hi

theorem Plan.propose_bounds (h : Plan D f p η y) (ht : 0 ≤ θ)
    (G : Finset (Cell B k V)) (i : Cell B k V) :
    0 ≤ propose y θ G i ∧ propose y θ G i ≤ θ*y i := by
  have he := mul_nonneg ht (h.nn i)
  unfold propose
  split <;> simp [he]

theorem Plan.propose_rate (h : Plan D f p η y) (ht : 0 ≤ θ)
    (G : Finset (Cell B k V)) (b : B) (z : Fin k ⊕ V) :
    rateAt (propose y θ G) D b z ≤ θ := by
  by_cases hz : z ∈ sites D b
  · refine (sum_le_sum (s:=line D b z) fun i _ => (h.propose_bounds ht G i).2).trans_eq ?_
    rw [← mul_sum,h.unit b z hz,mul_one]
  have he : line D b z = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi => hz (site_of_line hi)
  simpa only [rateAt,he,sum_empty] using ht

end
end CliqueFreePacking.Sharp
