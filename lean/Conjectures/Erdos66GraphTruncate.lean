module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphTruncate.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphMoments
public import Conjectures.Erdos66Bernoulli

/-! Single-hit truncation on the original finite sample space, §6.3. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)} {B : ℝ} {b : Finset V → ℝ}

/-- A column pair contributes its edge weight exactly when there is a unique hit. -/
def singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) : ℝ :=
  if (presentEdges G C).card = 1 then graphWeight G C b else 0

def multipleHit (G : Finset (Finset V)) (C : Finset V) : ℝ :=
  if 2 ≤ (presentEdges G C).card then 1 else 0

theorem TwoGraph.present_congr (h : TwoGraph G U) {C D : Finset V}
    (he : ∀ v ∈ U, v ∈ C ↔ v ∈ D) : presentEdges G C = presentEdges G D := by
  refine filter_congr fun e he' ↦ ?_
  exact ⟨fun h' v hv ↦ (he v (h.contained e he' hv)).mp (h' hv),
    fun h' v hv ↦ (he v (h.contained e he' hv)).mpr (h' hv)⟩

theorem TwoGraph.singleHit_local (h : TwoGraph G U) (b : Finset V → ℝ) :
    usesOnly U (singleHit G b) := by
  intro C D he
  unfold singleHit graphWeight
  rw [h.present_congr he]

theorem TwoGraph.multipleHit_local (h : TwoGraph G U) :
    usesOnly U (multipleHit G) := by
  intro C D he
  unfold multipleHit
  rw [h.present_congr he]

theorem graphWeight_nonneg (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    0 ≤ graphWeight G C b :=
  sum_nonneg fun e he ↦ h0 e (mem_filter.mp he).1

theorem singleHit_le_weight (h0 : ∀ e ∈ G, 0 ≤ b e) (C : Finset V) :
    singleHit G b C ≤ graphWeight G C b := by
  unfold singleHit
  split_ifs
  · exact le_rfl
  · exact graphWeight_nonneg h0 C

theorem singleHit_mem (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ∈ Set.Icc (0 : ℝ) B)
    (C : Finset V) : singleHit G b C ∈ Set.Icc (0 : ℝ) B := by
  unfold singleHit
  split_ifs with he
  · refine ⟨graphWeight_nonneg (fun e he ↦ (hb e he).1) C, ?_⟩
    simpa only [he, Nat.cast_one, one_mul] using
      graphWeight_le_card (fun e he ↦ (hb e he).2) C
  · exact ⟨le_rfl, hB⟩

theorem weight_sub_singleHit (G : Finset (Finset V)) (b : Finset V → ℝ) (C : Finset V) :
    graphWeight G C b - singleHit G b C = multipleHit G C * graphWeight G C b := by
  unfold singleHit multipleHit
  by_cases h : (presentEdges G C).card = 0
  · have h0 := card_eq_zero.mp h
    simp [graphWeight, h0]
  by_cases h1 : (presentEdges G C).card = 1
  · simp [h1]
  have h2 : 2 ≤ (presentEdges G C).card := by omega
  simp [h1, h2]

theorem multipleHit_le_factorial (G : Finset (Finset V)) (C : Finset V) :
    multipleHit G C ≤ ((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ) := by
  unfold multipleHit
  split_ifs with h
  · have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · by_cases h0 : (presentEdges G C).card = 0
    · simp [h0]
    have h1 : (presentEdges G C).card = 1 := by omega
    simp [h1]

theorem weight_loss_le_factorial (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) (C : Finset V) :
    graphWeight G C b - singleHit G b C ≤
      B * (((presentEdges G C).card : ℝ) * ((presentEdges G C).card - 1 : ℝ)) := by
  rw [weight_sub_singleHit]
  by_cases h : 2 ≤ (presentEdges G C).card
  · simp only [multipleHit, h, ↓reduceIte, one_mul]
    have h' : (2 : ℝ) ≤ (presentEdges G C).card := by exact_mod_cast h
    refine (graphWeight_le_card hb C).trans ?_
    rw [mul_comm _ B]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hB
  · have h0 : multipleHit G C = 0 := by simp [multipleHit, h]
    rw [h0, zero_mul]
    exact mul_nonneg hB (h0 ▸ multipleHit_le_factorial G C)

theorem SelectionLaw.expected_multipleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ) :
    (∑ ω ∈ s, w ω * multipleHit G (chosen ω)) ≤
      graphMean G p * (graphMean G p + 2 * Δ) :=
  le_trans (sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (multipleHit_le_factorial G (chosen ω)) (law.nonneg ω hω))
      (law.second_factorial_le h hd)

theorem SelectionLaw.expected_singleHit_loss_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) {Δ : ℝ} (hd : ∀ v ∈ U, neighborMass G p v ≤ Δ)
    (hB : 0 ≤ B) (hb : ∀ e ∈ G, b e ≤ B) :
    (∑ e ∈ G, (∏ v ∈ e, p v) * b e) -
      (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      B * (graphMean G p * (graphMean G p + 2 * Δ)) := by
  rw [← law.mean_graphWeight h b, ← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (law.second_factorial_le h hd) hB)
  rw [mul_sum]
  refine sum_le_sum fun ω hω ↦ ?_
  rw [← mul_sub, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (weight_loss_le_factorial hB hb _) (law.nonneg ω hω)

theorem SelectionLaw.expected_singleHit_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (h0 : ∀ e ∈ G, 0 ≤ b e) :
    (∑ ω ∈ s, w ω * singleHit G b (chosen ω)) ≤
      ∑ e ∈ G, (∏ v ∈ e, p v) * b e := by
  rw [← law.mean_graphWeight h b]
  exact sum_le_sum fun ω hω ↦
    mul_le_mul_of_nonneg_left (singleHit_le_weight h0 _) (law.nonneg ω hω)

end Erdos66
