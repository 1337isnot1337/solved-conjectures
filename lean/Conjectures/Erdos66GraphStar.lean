module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphStar.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphMatching

/-! Sharp star and matching bounds, and the resulting tail for a weighted graph. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.graphMean_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U) :
    0 ≤ graphMean G p :=
  sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)

theorem SelectionLaw.neighborMass_nonneg (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    (v : V) : 0 ≤ neighborMass G p v :=
  sum_nonneg fun e he ↦ prod_nonneg fun u hu ↦
    law.prob_nonneg u (h.contained e (mem_filter.mp he).1 (mem_erase.mp hu).2)

/-- The tail at one specified center. Only the leaves need be disjoint. -/
theorem SelectionLaw.center_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {v : V} (hv : v ∈ U) {t : ℕ} (ht : 0 < t) :
    eventMass s w (fun ω ↦ t ≤ (incidentEdges (presentEdges G (chosen ω)) v).card) ≤
      p v * (neighborMass G p v ^ t / (t.factorial : ℝ)) := by
  let A := (incidentEdges G v).powersetCard t
  let strip := fun e : Finset V ↦ e.erase v
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ insert v (M.biUnion strip) ⊆ chosen ω
  have h0 : ∀ e ∈ incidentEdges G v, 0 ≤ ∏ x ∈ strip e, p x :=
    fun e he ↦ prod_nonneg fun x hx ↦
      law.prob_nonneg x (h.contained e (mem_filter.mp he).1 (mem_erase.mp hx).2)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      obtain ⟨M, hM⟩ := powersetCard_nonempty.mpr hge
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hM
      have hM' : M ⊆ incidentEdges G v := by
        intro e he
        obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
        exact mem_filter.mpr ⟨(mem_filter.mp he').1, hve⟩
      obtain ⟨e, he⟩ := card_pos.mp (hc.symm ▸ ht : 0 < M.card)
      obtain ⟨he', hve⟩ := mem_filter.mp (hsub he)
      refine ⟨M, mem_powersetCard.mpr ⟨hM', hc⟩, insert_subset ((mem_filter.mp he').2 hve) ?_⟩
      exact biUnion_subset.mpr fun f hf ↦
        (erase_subset _ _).trans (mem_filter.mp (mem_filter.mp (hsub hf)).1).2
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, p v * ∏ e ∈ M, ∏ x ∈ strip e, p x := by
      refine sum_congr rfl fun M hM ↦ ?_
      have hsub := (mem_powersetCard.mp hM).1
      have hd : Set.PairwiseDisjoint (M : Set (Finset V)) strip :=
        fun _ he _ hf ↦ h.incident_disjoint (hsub he) (hsub hf)
      have hnu : v ∉ M.biUnion strip := by simp [strip]
      have hu : insert v (M.biUnion strip) ⊆ U := insert_subset hv (biUnion_subset.mpr
        fun e he ↦ (erase_subset _ _).trans (h.contained e (mem_filter.mp (hsub he)).1))
      exact (law.mass_subset hu).trans (by rw [prod_insert hnu, prod_biUnion hd])
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_prod_powersetCard_le (incidentEdges G v) (fun e ↦ ∏ x ∈ strip e, p x) h0 t)
        (law.prob_nonneg v hv)

/-- The unconditioned mass of a selected star of size t+1. -/
theorem SelectionLaw.star_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)) ≤
      2 * graphMean G p * Δ ^ t / ((t+1).factorial : ℝ) := by
  let E := fun v ω ↦ t + 1 ≤ (incidentEdges (presentEdges G (chosen ω)) v).card
  calc
    _ ≤ ∑ v ∈ U, eventMass s w (E v) := eventMass_union_bound law.nonneg U E
    _ ≤ ∑ v ∈ U, (p v * neighborMass G p v) * Δ ^ t / ((t+1).factorial : ℝ) := by
      refine sum_le_sum fun v hv ↦ (law.center_le h hv (Nat.succ_pos t)).trans ?_
      rw [pow_succ', ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (law.neighborMass_nonneg h v) (hd v hv) _)
          (mul_nonneg (law.prob_nonneg v hv) (law.neighborMass_nonneg h v)))
        (Nat.cast_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, ← sum_mul, h.incidence_identity]

theorem SelectionLaw.many_edges_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  let E := fun ω ↦ HasMatching (presentEdges G (chosen ω)) (t+1)
  let F := fun ω ↦ HasStar (presentEdges G (chosen ω)) U (t+1)
  calc
    _ ≤ eventMass s w (fun ω ↦ E ω ∨ F ω) := by
      refine eventMass_mono law.nonneg fun ω _ hge ↦ ?_
      by_contra! hno
      exact not_lt_of_ge hge ((h.present (chosen ω)).few_edges (Nat.succ_pos t) hno.1 hno.2)
    _ ≤ _ := eventMass_or law.nonneg E F
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (law.matching_le h (t+1)) (law.star_le h hd t)

/-- Each distinct edge may represent several ordered solutions. -/
def graphWeight (G : Finset (Finset V)) (C : Finset V) (b : Finset V → ℝ) : ℝ :=
  ∑ e ∈ presentEdges G C, b e

theorem graphWeight_le_card {b : Finset V → ℝ} {B : ℝ}
    (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b ≤ ((presentEdges G C).card : ℝ) * B := by
  unfold graphWeight
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he ↦ hb e (mem_filter.mp he).1

theorem SelectionLaw.large_weight_le (law : SelectionLaw s w chosen U p) (h : TwoGraph G U)
    {Δ B : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) (hB : 0 ≤ B)
    {b : Finset V → ℝ} (hb : ∀ e ∈ G, b e ≤ B) (t : ℕ) :
    eventMass s w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * B < graphWeight G (chosen ω) b) ≤
      (graphMean G p ^ (t+1) + 2 * graphMean G p * Δ ^ t) / ((t+1).factorial : ℝ) := by
  apply le_trans _ (law.many_edges_le h hd t)
  refine eventMass_mono law.nonneg fun ω _ hlt ↦ ?_
  by_contra! hs
  exact not_lt_of_ge ((graphWeight_le_card hb _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le) hB)) hlt

end Erdos66
