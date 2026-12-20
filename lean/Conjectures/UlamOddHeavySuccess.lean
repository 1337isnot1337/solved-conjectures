import Conjectures.UlamOddHeavyConflict
import Conjectures.UlamOddHeavyCenter

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] [Nonempty V] [Nonempty ↥F] {G : ↥F → Finset V}

theorem success_prob (r : Uniform (d+1) R) (h : Labels d R l L) (lo : 1 ≤ j) (hi : j ≤ d)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val) (size : ∀ i, (G i).card = j)
    (a : Prepared Q P d j) (hp : p ∈ P)
    (center : (cores P).card*(((j:ℝ)+L^2)*(Fintype.card V:ℝ)^d/F.card) ≤ 1/4)
    (rest : (p.2.card*(support P).card/(Fintype.card V:ℝ)) +
      P.card*(L^2/Fintype.card V) ≤ 1/4)
    {v : ℝ} (rich : ∀ i, v ≤ codegree R (G i)) :
    v/(Fintype.card V:ℝ)^(d+1-j)/2 ≤ prob (fun w => success R l P G w p) := by
  let E (w : (Finset V → ↥F) × (V → V)) := hit R (G (w.1 p.1)) p.2 w.2
  let D (w : (Finset V → ↥F) × (V → V)) := GoodDraw R l P G p w.1 w.2
  let M (w : (Finset V → ↥F) × (V → V)) := GoodMap R l P G p w.1 w.2
  have low : v/(Fintype.card V:ℝ)^(d+1-j) ≤ prob E := by
    rw [prob_bind,← avg_const (S := Finset V → ↥F) (v/_)]
    apply avg_mono
    intro g
    rw [← (a.sizes _ hp).2]
    exact (div_le_div_of_nonneg_right (rich (g p.1)) (by positivity)).trans
      (hit_low r (by rw [size,(a.sizes _ hp).2]; omega))
  have draw : prob (fun w => E w ∧ ¬ D w) ≤ (1/4:ℝ)*prob E := by
    rw [swap_prob,swap_prob E,← avg_mul]
    apply avg_mono
    intro f
    exact (center_fail r h lo hi u sub size (a.sizes _ hp).2 P f).trans
      (mul_le_mul_of_nonneg_right center (prob_nonneg _))
  have map : prob (fun w => E w ∧ ¬ M w) ≤ (1/4:ℝ)*prob E := by
    rw [prob_bind,prob_bind E,← avg_mul]
    apply avg_mono
    intro g
    exact (map_fail r h hi size a hp g).trans (mul_le_mul_of_nonneg_right rest (prob_nonneg _))
  have union : prob E ≤ prob (fun w => success R l P G w p) +
      (prob (fun w => E w ∧ ¬ D w) + prob (fun w => E w ∧ ¬ M w)) := by
    refine le_trans ?_ (add_le_add le_rfl (prob_or _ _))
    refine le_trans ?_ (prob_or _ _)
    apply prob_mono
    intro w he
    by_cases d : D w
    · by_cases m : M w
      · exact Or.inl ⟨he,d,m⟩
      exact Or.inr (Or.inr ⟨he,m⟩)
    exact Or.inr (Or.inl ⟨he,d⟩)
  linarith only [low,draw,map,union]

end
end Ulam.Odd.Align.Heavy
