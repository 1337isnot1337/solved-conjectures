import Conjectures.UlamMomentRaw

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {I W X : Type} [Fintype I] [DecidableEq I] [Fintype W] [Nonempty W]
    {v : ℝ}

omit [Nonempty W] in
theorem prob_singleton (x : W) : prob (fun z => z = x) = (Fintype.card W:ℝ)⁻¹ := by
  simpa using Embed.prob_mem ({x} : Finset W)

theorem equal_prob (g : W → X) (small : ∀ x, prob (fun w => g w = x) ≤ v)
    {i j : I} (ne : i ≠ j) :
    prob (fun w : I → W => g (w i) = g (w j)) ≤ v := by
  let E (z : W) (w : I → W) := w i = z ∧ g (w j) = g z
  have b (z) : prob (E z) ≤ (Fintype.card W:ℝ)⁻¹ * v := by
    rw [show prob (E z) = _ from Embed.prob_two i j ne (fun a => a = z) (fun a => g a = g z),
      prob_singleton]
    exact mul_le_mul_of_nonneg_left (small _) (by positivity)
  refine (prob_mono (F := fun w => ∃ z ∈ univ, E z w)
    (fun w h => ⟨w i,mem_univ _,rfl,h.symm⟩)).trans
    ((prob_exists univ E).trans ((sum_le_sum (fun z _ => b z)).trans ?_))
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem collision (g : W → X) (pos : 0 ≤ v)
    (small : ∀ x, prob (fun w => g w = x) ≤ v) :
    prob (fun w : I → W => ¬ Injective (fun j => g (w j))) ≤ (Fintype.card I:ℝ)^2 * v := by
  let B := (univ : Finset (I × I)).filter fun p => p.1 ≠ p.2
  let E (p : I × I) (w : I → W) := g (w p.1) = g (w p.2)
  have f (w : I → W) (e : ¬ Injective (fun j => g (w j))) : ∃ p ∈ B, E p w := by
    by_contra h
    exact e fun i j a => by
      by_contra ne
      exact h ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,a⟩
  have a (p) (h : p ∈ B) : prob (E p) ≤ v := equal_prob g small (mem_filter.mp h).2
  refine (prob_mono f).trans ((prob_exists B E).trans ((sum_le_sum a).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ pos
  have h := card_filter_le (univ : Finset (I × I)) (fun p => p.1 ≠ p.2)
  rw [card_univ,Fintype.card_prod,← pow_two] at h
  exact_mod_cast h

theorem complementary (E : W → Prop) : prob E + prob (fun w => ¬ E w) = 1 := by
  unfold prob
  rw [← avg_add]
  refine Eq.trans ?_ (avg_const (S:=W) 1)
  congr 1
  funext w
  by_cases a : E w <;> simp [a]

end
end Ulam.Moment
