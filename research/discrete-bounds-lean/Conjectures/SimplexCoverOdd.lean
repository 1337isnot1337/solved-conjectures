import Conjectures.SimplexCoverDefs
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Odd extensions of a signed norm

On the prescribed set and its negative, the separation estimate supplies
the Lipschitz inequality across the two signs. Extend to the ambient space
and take the odd part.
-/
open Set
namespace SimplexSphereCover
noncomputable section
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E]

lemma odd_part_lipschitz {g : E → ℝ} (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (fun x ↦ (g x - g (-x))/2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hg.dist_le_mul x y
  have k := hg.dist_le_mul (-x) (-y)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, dist_neg_neg] at h k ⊢
  rw [abs_le] at h k ⊢
  constructor <;> linarith

lemma signed_extension (P : Set E) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (sep : ∀ x ∈ P, ∀ y ∈ P, a * (‖x‖ + ‖y‖) ≤ ‖x+y‖) :
    ∃ f : E → ℝ, Function.Odd f ∧ LipschitzWith 1 f ∧ ∀ x ∈ P, f x = a * ‖x‖ := by
  let T := {x : E | x ∈ P ∨ -x ∈ P}
  let F := fun x : E ↦ if x ∈ P then a*‖x‖ else -(a*‖x‖)
  have pos (x) (hx : x ∈ P) : F x = a*‖x‖ := ite_eq_left hx
  have neg (x) (hx : -x ∈ P) : F x = -(a*‖x‖) := by
    by_cases h : x ∈ P
    · have e := sep x h (-x) hx
      rw [norm_neg, add_neg_cancel, norm_zero] at e
      rw [pos x h]
      linarith only [e, mul_nonneg ha (norm_nonneg x)]
    · exact ite_eq_right h
  have same (x y : E) : |a*‖x‖ - a*‖y‖| ≤ dist x y := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, dist_eq_norm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans (abs_norm_sub_norm_le x y)
  have other (x y : E) (hx : x ∈ P) (hy : -y ∈ P) : |F x - F y| ≤ dist x y := by
    rw [pos x hx, neg y hy, sub_neg_eq_add, ← mul_add, abs_of_nonneg (by positivity), dist_eq_norm]
    simpa only [norm_neg, sub_eq_add_neg] using sep x hx (-y) hy
  have hf : LipschitzOnWith 1 F T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [pos x hx, pos y hy]
      exact same x y
    · exact other x y hx hy
    · rw [abs_sub_comm, dist_comm]
      exact other y x hy hx
    · rw [neg x hx, neg y hy, neg_sub_neg]
      exact (same y x).trans_eq (dist_comm y x)
  obtain ⟨g, hg, eq⟩ := hf.extend_real
  refine ⟨fun x ↦ (g x - g (-x))/2, ?_, odd_part_lipschitz hg, ?_⟩
  · intro x
    simp only [neg_neg]
    ring
  · intro x hx
    have hm : - -x ∈ P := by simpa using hx
    dsimp only
    rw [← eq (show x ∈ T from Or.inl hx), ← eq (show -x ∈ T from Or.inr hm),
      pos x hx, neg (-x) hm, norm_neg]
    ring

/-- The absolute-value margin for n odd functions on Euclidean n-space. -/
def AbsoluteMargin (n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : Fin n → Euc n → ℝ,
    (∀ i, Function.Odd (f i) ∧ LipschitzWith 1 (f i)) ∧
      ∀ x, ∃ i, a*‖x‖ ≤ |f i x|

def bestAbsoluteMargin (n : ℕ) := sSup {a | AbsoluteMargin n a}

lemma margin_le_one {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : AbsoluteMargin n a) : a ≤ 1 := by
  obtain ⟨-, f, hf, mx⟩ := ha
  let x : Euc n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  obtain ⟨i,hi⟩ := mx x
  have h0 := (hf i).1 0
  rw [neg_zero] at h0
  have hz : f i 0 = 0 := by linarith
  have h := (hf i).2.dist_le_mul x 0
  simp only [hz, NNReal.coe_one, one_mul, dist_zero_right, hx] at h
  rw [hx, mul_one] at hi
  exact hi.trans h

end
end SimplexSphereCover
