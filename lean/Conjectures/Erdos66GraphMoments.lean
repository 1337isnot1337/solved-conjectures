module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphMoments.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphStar

/-! The second factorial moment for arbitrary independent Bernoulli parameters.
The diagonal is removed before applying the inclusion law. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mean_graphWeight (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (b : Finset V → ℝ) :
    (∑ ω ∈ s, w ω * graphWeight G (chosen ω) b) =
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  simp only [graphWeight, presentEdges, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← law.joint _ (h.contained e he), sum_mul, sum_filter]

/-- Ordered distinct pairs in a fixed realization. -/
theorem present_second_factorial (G : Finset (Finset V)) (C : Finset V) :
    ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, ∑ f ∈ G.erase e, if e ∪ f ⊆ C then (1 : ℝ) else 0 := by
  let M := presentEdges G C
  have eq : ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) =
      ∑ e ∈ G, if e ⊆ C then ((M.card : ℝ) - 1) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [eq]
  refine sum_congr rfl fun e he ↦ ?_
  by_cases h : e ⊆ C
  · have hm : e ∈ M := mem_filter.mpr ⟨he, h⟩
    simp only [union_subset_iff, h, true_and, ↓reduceIte, sum_boole]
    rw [filter_erase]
    change (M.card : ℝ) - 1 = ↑(M.erase e).card
    rw [← card_erase_add_one hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · simp [union_subset_iff, h]

theorem SelectionLaw.second_factorial_identity (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) =
    ∑ e ∈ G, ∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v := by
  simp only [present_second_factorial, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [← sum_filter]
  exact law.joint _ (union_subset (h.contained e he) (h.contained f (mem_erase.mp hf).2))

theorem TwoGraph.joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {e f : Finset V} (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    (∏ x ∈ e ∪ f, p x) ≤ (∏ x ∈ e, p x) *
      ((∏ x ∈ f, p x) + ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0) := by
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  have hf0 : 0 ≤ ∏ x ∈ f, p x := prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)
  have hs : ∀ v ∈ e, 0 ≤ if v ∈ f then ∏ x ∈ f.erase v, p x else 0 := by
    intro v _
    split_ifs
    · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
    · exact le_rfl
  by_cases hd : Disjoint e f
  · rw [prod_union hd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg hs)) h0
  obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.mp hd
  have hd' := h.incident_disjoint (v := v) (mem_filter.mpr ⟨he, hve⟩)
    (mem_filter.mpr ⟨hf, hvf⟩) hne
  have hsep : Disjoint e (f.erase v) := by
    refine disjoint_left.mpr fun x hxe hxf ↦ ?_
    exact disjoint_left.mp hd' (mem_erase.mpr ⟨(mem_erase.mp hxf).1, hxe⟩) hxf
  rw [← union_erase_of_mem hve f, prod_union hsep]
  apply mul_le_mul_of_nonneg_left _ h0
  refine le_trans ?_ (le_add_of_nonneg_left hf0)
  simpa only [hvf, ↓reduceIte] using single_le_sum hs hve

theorem TwoGraph.sum_joint_pair_le (h : TwoGraph G U) (hp : ∀ v ∈ U, 0 ≤ p v)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    {e : Finset V} (he : e ∈ G) :
    (∑ f ∈ G.erase e, ∏ v ∈ e ∪ f, p v) ≤
      (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) := by
  let q := fun f : Finset V ↦ (∏ x ∈ f, p x) +
    ∑ v ∈ e, if v ∈ f then ∏ x ∈ f.erase v, p x else 0
  have h0 : 0 ≤ ∏ x ∈ e, p x := prod_nonneg fun x hx ↦ hp x (h.contained e he hx)
  calc
    _ ≤ ∑ f ∈ G.erase e, (∏ v ∈ e, p v) * q f := by
      refine sum_le_sum fun f hf ↦ ?_
      exact h.joint_pair_le hp he (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm
    _ = (∏ v ∈ e, p v) * ∑ f ∈ G.erase e, q f := (mul_sum _ _ _).symm
    _ ≤ (∏ v ∈ e, p v) * ∑ f ∈ G, q f := by
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset e G) ?_) h0
      intro f hf _
      refine add_nonneg (prod_nonneg fun x hx ↦ hp x (h.contained f hf hx)) ?_
      refine sum_nonneg fun v _ ↦ ?_
      split_ifs
      · exact prod_nonneg fun x hx ↦ hp x (h.contained f hf (mem_erase.mp hx).2)
      · exact le_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ h0
      unfold q
      rw [sum_add_distrib, sum_comm (s := G) (t := e)]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ _v ∈ e, Δ := by
          refine sum_le_sum fun v hv ↦ ?_
          rw [← sum_filter]
          exact hd v (h.contained e he hv)
        _ = _ := by rw [sum_const, nsmul_eq_mul, h.pair e he, Nat.cast_ofNat]

/-- Expected number of ordered pairs of different present edges. -/
theorem SelectionLaw.second_factorial_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * (((presentEdges G (chosen ω)).card : ℝ) *
      ((presentEdges G (chosen ω)).card - 1 : ℝ))) ≤
      graphMean G p * (graphMean G p + 2 * Δ) := by
  rw [law.second_factorial_identity h]
  calc
    _ ≤ ∑ e ∈ G, (∏ v ∈ e, p v) * (graphMean G p + 2 * Δ) :=
      sum_le_sum fun e he ↦ h.sum_joint_pair_le law.prob_nonneg hd he
    _ = _ := (sum_mul _ _ _).symm

end Erdos66
