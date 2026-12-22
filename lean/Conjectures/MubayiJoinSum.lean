import Conjectures.MubayiJoinPol

/-! The polynomial recursion with normalized child weights, including
arbitrary zero-mass branches. -/

namespace LiuMubayiNonjump.Canopy

noncomputable section
open Finset

variable (A B : Rooted)

def assembled (t a b : ℝ) (x : A.V → ℝ) (y : B.V → ℝ) : Fork A B → ℝ
  | none => t
  | some (.inl i) => a * x i
  | some (.inr j) => b * y j

variable {A B} {t a b : ℝ} {x : A.V → ℝ} {y : B.V → ℝ}

theorem assembled_mem (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : t+a+b = 1)
    (hx : x ∈ Simp A.V) (hy : y ∈ Simp B.V) : assembled A B t a b x y ∈ Simp (Fork A B) := by
  constructor
  · rintro (_ | (i | j))
    · exact ht
    · exact mul_nonneg ha (hx.1 i)
    · exact mul_nonneg hb (hy.1 j)
  · rw [Fintype.sum_option, Fintype.sum_sum_type]
    change t + ((∑ i, a*x i) + ∑ j, b*y j) = 1
    rw [← mul_sum, ← mul_sum, hx.2, hy.2, mul_one, mul_one, ← add_assoc, m]

theorem assembled_pol (t a b : ℝ) (hx : x ∈ Simp A.V) (hy : y ∈ Simp B.V) :
    Pol (graft A B).edges (assembled A B t a b x y) =
      joinVal t a b (x A.top) (y B.top) (Pol A.edges x) (Pol B.edges y) := by
  change Pol ((A.edges.map (liftE (leftIn A B)) ∪
    B.edges.map (liftE (rightIn A B))) ∪ crown A B) _ = _
  rw [Pol_union (apart_crown A B), Pol_union (apart A B), Pol_map, Pol_map, crown_pol]
  change Pol A.edges (fun i => a*x i) + Pol B.edges (fun j => b*y j) +
    t * ((∑ i, a*x i)*(∑ j, b*y j) +
      (a*x A.top) * ((∑ i, a*x i) - a*x A.top) +
      (b*y B.top) * ((∑ j, b*y j) - b*y B.top)) = _
  rw [Pol_smul A.uniform, Pol_smul B.uniform, ← mul_sum, ← mul_sum, hx.2, hy.2]
  unfold joinVal
  ring

theorem decompose (A B : Rooted) (w : Fork A B → ℝ) (hw : w ∈ Simp (Fork A B)) :
    ∃ a b : ℝ, ∃ x ∈ Simp A.V, ∃ y ∈ Simp B.V,
      0 ≤ a ∧ 0 ≤ b ∧ w none+a+b = 1 ∧ w = assembled A B (w none) a b x y := by
  let z := fun i => w (leftIn A B i)
  let u := fun j => w (rightIn A B j)
  have hz : ∀ i, 0 ≤ z i := fun _ => hw.1 _
  have hu : ∀ j, 0 ≤ u j := fun _ => hw.1 _
  obtain ⟨x, hx, ex⟩ := A.normalize z hz
  obtain ⟨y, hy, ey⟩ := B.normalize u hu
  refine ⟨∑ i, z i, ∑ j, u j, x, hx, y, hy, sum_nonneg (fun i _ => hz i),
    sum_nonneg (fun j _ => hu j), ?_, ?_⟩
  · have total := hw.2
    rw [Fintype.sum_option, Fintype.sum_sum_type] at total
    rw [add_assoc]
    exact total
  · funext v
    rcases v with _ | (i | j)
    · rfl
    · exact congrFun ex i
    · exact congrFun ey j

end

end LiuMubayiNonjump.Canopy
