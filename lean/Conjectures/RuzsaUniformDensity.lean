import Conjectures.RuzsaUniformDensityTransfer
import Conjectures.RuzsaUniformDensityBudget
import Conjectures.RuzsaUniformDensityColor

/-! The density assertion in Ruzsa's problem from the precise coloring theorem. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter RuzsaUniform
open scoped Topology

private theorem labelCard (H K : ℕ) :
    Fintype.card (Label H (Fin K)) = (4*H*H.factorial+1)^2 * K^4 := by
  simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  ring

/-- One sequence for the entire finite nonempty family, every positive group
order, density rounded up, the normalized centered U^(k-2) cube average,
and the quantitative bound on the limsup of the maximum pattern density. -/
theorem density_of_coloring (coloring : ColoringTheorem) {k : ℕ} (hk : 4 ≤ k)
    {T : Type*} [Fintype T] [Nonempty T] (a : T → Fin k → ℤ)
    (ha : ∀ t, StrictMono (a t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ α : ℝ in 𝓝[>] 0,
      Realizes (k-2) α (α ^ (c * Real.log (Real.log (1/α)))) a := by
  classical
  have : NeZero k := ⟨by omega⟩
  let z (t : T) := a t 0
  let u (t : T) (i : Fin k) := a t i - z t
  let H := 3 + univ.sup (fun p : T × Fin k => (u p.1 p.2).toNat)
  have hH : 3 ≤ H := Nat.le_add_right _ _
  have hu (t : T) (i : Fin k) : 0 ≤ u t i ∧ u t i ≤ H := by
    have h := le_sup (f := fun p : T × Fin k => (u p.1 p.2).toNat) (mem_univ (t,i))
    have h₀ : 0 ≤ u t i := sub_nonneg.mpr ((ha t).monotone (Fin.zero_le i))
    exact ⟨h₀, by unfold H; dsimp only at h; omega⟩
  have hi (t : T) : Function.Injective (u t) :=
    fun _ _ he => (ha t).injective (sub_left_inj.mp he)
  choose w hw he using fun t => interpolationWeights (s := k-2)
    (by rw [Fintype.card_fin]; omega) (hi t)
  let W := 1 + univ.sup (fun t => (∑ i, |w t i|).toNat)
  have hW : 0 < W := Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have hw' (t : T) : (∑ i, |w t i|) ≤ (W : ℤ) := by
    have h := le_sup (f := fun t => (∑ i, |w t i|).toNat) (mem_univ t)
    unfold W
    omega
  obtain ⟨C,hC,N₀,hN⟩ := coloring H hH
  let B := (4*H*H.factorial+1)^2
  let U := Fintype.card T * B^k + 1
  let P : ℝ := 2 * (W : ℝ)^2 * U
  have hP : 0 < P := by unfold P U; positivity
  obtain ⟨c,hc,hsmall⟩ := densityBudget hC hP (4*k) H.factorial N₀
  refine ⟨c,hc,?_⟩
  filter_upwards [hsmall] with α hα
  obtain ⟨ha₀,ha₁,M,hM,hNM,hβ,hcost⟩ := hα
  obtain ⟨K,χ,hb,hK,hχ⟩ := hN _ hNM
  have hK₀ : 0 < K := Nat.zero_lt_of_lt (hb 1 le_rfl (by omega))
  obtain ⟨f,hf⟩ := separates_of_coloring (I := Fin k)
    (by rw [Fintype.card_fin]; omega) χ hb hχ
  let J := U * K^(4*k)
  refine transfer (s := k-2) (by omega) ha₀.le ha₁ (by omega : 1 ≤ H) hM hW
    a z u (fun _ _ => rfl) hu hi w hw he hw' f (fun t => hf _ (hu t) (hi t)) (J := J) ?_ ?_ hβ
  · rw [labelCard, Fintype.card_fin, mul_pow, ← pow_mul K 4 k, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hK₀ _)
  · unfold J
    push_cast
    rw [← mul_assoc]
    exact hcost K hK

end Conjectures.Ruzsa
