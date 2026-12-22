import Conjectures.UlamConcentratedTrials

/-! A union bound over ordered source vertex pairs controls the loss for
a fixed target. The bound is relative to the landing probability. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

variable [Fintype V] [Nonempty V] [Nonempty ↥H]

theorem charge (r : Pairs R) (lab : Labels R l N) (hf : f ∈ R) (hn : 1 ≤ N)
    (few : (U.card:ℝ)^2*(3*N^2*(H.card:ℝ)⁻¹) ≤ 1/2) :
    prob (fun ω : V → Coin H => e.image (place ω) = f) / 2 ≤
    prob (fun ω : V → Coin H => safe U e f R l (place ω)) := by
  let E := fun ω : V → Coin H => e.image (place ω) = f
  let S := fun ω : V → Coin H => safe U e f R l (place ω)
  let T := (U ×ˢ U).filter fun p => p.1 ∉ e ∧ p.1 ≠ p.2
  let Bad := fun (p : V × V) (ω : V → Coin H) =>
    E ω ∧ place ω p.1 ∈ blocked R l f (place ω p.2)
  have cases (ω : V → Coin H) : E ω → S ω ∨ ∃ p ∈ T, Bad p ω := by
    intro hit
    by_cases ok : S ω
    · exact Or.inl ok
    unfold S safe at ok
    rw [and_iff_right hit] at ok
    push Not at ok
    obtain ⟨z,hz,out,w,hw,ne,block⟩ := ok
    exact Or.inr ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,out,ne⟩,hit,block⟩
  have price := (prob_mono cases).trans
    ((prob_or _ _).trans (add_le_add le_rfl (prob_exists T Bad)))
  have bound : ∑ p ∈ T, prob (Bad p) ≤ 1/2 * prob E := by
    have cap : (T.card:ℝ) ≤ (U.card:ℝ)^2 := by
      exact_mod_cast (card_le_card (show T ⊆ U ×ˢ U from filter_subset _ _)).trans_eq
        (by rw [card_product,pow_two] : (U ×ˢ U).card = U.card^2)
    refine (sum_le_sum (s:=T) (fun p hp => conflict (H:=H) r lab hf hn
      (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right cap (by positivity)).trans few) (prob_nonneg _)
  change prob E / 2 ≤ prob S
  linarith only [price,bound]

end
end Ulam.Embed
