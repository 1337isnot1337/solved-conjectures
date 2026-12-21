module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteAggregate.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteBands

/-! Assemble all older dyadic intervals against the whole later stage.
The upper bounds are uniform but the older free-string count may vary
from one band to another. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

/-- s bounds the numerator of the sampling probability, typically a
constant depending on c times sqrt(log X). -/
structure DyadicBlocks (A : BipartiteLabels α β V) (p : V → ℝ) (s : ℝ) (I J : Type*) where
  older : Finset I
  later : Finset J
  left : I → Finset α
  right : J → Finset β
  left_bands : Bands A.left older left
  right_bands : Bands A.right later right
  u : I → ℝ
  v : J → ℝ
  gap : I → J → ℝ
  s_nonneg : 0 ≤ s
  u_pos : ∀ i ∈ older, 0 < u i
  v_pos : ∀ j ∈ later, 0 < v j
  p_left : ∀ i ∈ older, ∀ a ∈ left i, p (A.l a) ∈ Set.Icc 0 (s / √(u i))
  p_right : ∀ j ∈ later, ∀ b ∈ right j, p (A.r b) ∈ Set.Icc 0 (s / √(v j))

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {m : α → β → ℕ} {B P T : ℝ}

def tables (m : α → β → ℕ) (T B P : ℝ) : Prop :=
  ∀ i ∈ D.older, ∀ j ∈ D.later,
    Rectangle (D.left i) (D.right j) m (D.u i) (D.v j) (D.gap i j) T B P

include D in
theorem p_nonneg (v : V) (hv : v ∈ A.vertices) : 0 ≤ p v := by
  rcases mem_union.mp hv with hl | hr
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    exact (D.p_left i hi a hai).1
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    exact (D.p_right j hj b hbj).1

theorem mean_le (h : D.tables m T B P) :
    graphMean (A.edges m) p ≤ ∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j) := by
  refine (A.graphMean_le m p D.p_nonneg).trans ?_
  rw [D.left_bands.sum_eq]
  refine sum_le_sum fun i hi ↦ ?_
  simp_rw [D.right_bands.sum_eq]
  rw [sum_comm]
  exact sum_le_sum fun j hj ↦ (h i hi j hj).weighted_total (D.u_pos i hi) (D.v_pos j hj)
    D.s_nonneg (D.p_left i hi) (D.p_right j hj)

theorem neighbor_le (h : D.tables m T B P) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ Δ)
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ Δ)
    (v : V) : neighborMass (A.edges m) p v ≤ Δ := by
  refine A.neighborMass_le m p D.p_nonneg hΔ ?_ ?_ v
  · intro a ha
    obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
    rw [D.right_bands.sum_eq]
    exact le_trans (sum_le_sum fun j hj ↦
      (h i hi j hj).weighted_row (D.v_pos j hj) D.s_nonneg
        (fun b hb ↦ (D.p_right j hj b hb).2) hai) (hr i hi)
  · intro b hb
    obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
    rw [D.left_bands.sum_eq]
    exact le_trans (sum_le_sum fun i hi ↦
      (h i hi j hj).weighted_col (D.u_pos i hi) D.s_nonneg
        (fun a ha ↦ (D.p_left i hi a ha).2) hbj) hc

theorem weight_le (h : D.tables m T B P) (e : Finset V) (he : e ∈ A.edges m) :
    A.weight m e ≤ P := by
  refine (A.weight_bounds m ?_ e he).2
  intro a ha b hb
  obtain ⟨i, hi, hai⟩ := D.left_bands.locate ha
  obtain ⟨j, hj, hbj⟩ := D.right_bands.locate hb
  exact (h i hi j hj).entry a hai b hbj

theorem tail_le {samples : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V} {U : Finset V}
    (law : SelectionLaw samples w chosen U p) (hs : A.vertices ⊆ U)
    (h : D.tables m T B P) (hP : 0 ≤ P) {R : ℝ}
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hr : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hc : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (t : ℕ) :
    eventMass samples w (fun ω ↦ (↑(2 * (t+1)^2 : ℕ) : ℝ) * P <
      graphWeight (A.edges m) (chosen ω) (A.weight m)) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hg := (A.twoGraph m).enlarge hs
  have hΔ := D.neighbor_le h (exp_pos _).le hr hc
  exact (law.large_weight_le hg (fun v _ ↦ hΔ v) hP (D.weight_le h) t).trans
    (graph_tail_le_exp (law.graphMean_nonneg hg) (exp_pos _).le ((D.mean_le h).trans hm)
      le_rfl t)

theorem sum_by_card {K : Type*} {J' : Finset K} {g : K → ℝ} {a N : ℝ} (ha : 0 ≤ a)
    (hJ : (J'.card : ℝ) ≤ N) (hg : ∀ j ∈ J', g j ≤ a) : (∑ j ∈ J', g j) ≤ N*a := by
  refine (sum_le_sum hg).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ ha

/-- The three scalar tests after all varying older parameters have been bounded.
N may be a common upper bound on the number of dyadic intervals on each side. -/
theorem scalar_tests {N r h R : ℝ} (hn : 0 ≤ N) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hr0 : 0 ≤ r) (hh0 : 0 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ N) (hn₂ : (D.later.card : ℝ) ≤ N)
    (hr : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ r)
    (hh : ∀ i ∈ D.older, 1/√(D.u i) + 1/T ≤ h)
    (hm : N * (N * (B*s^2*r)) ≤ exp (-R)) (ho : N * (B*s*r) ≤ exp (-R))
    (hl : N * (P*s*h) ≤ exp (-R)) :
    (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R) ∧
    (∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R)) ∧
    (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R) := by
  have hs := D.s_nonneg
  refine ⟨le_trans ?_ hm, fun i hi ↦ le_trans ?_ ho, le_trans ?_ hl⟩
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦ sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₂ fun j hj ↦
      mul_le_mul_of_nonneg_left (hr i hi j hj) (by positivity)
  · exact sum_by_card (by positivity) hn₁ fun i hi ↦
      mul_le_mul_of_nonneg_left (hh i hi) (by positivity)

end DyadicBlocks
end Erdos66.Remote
