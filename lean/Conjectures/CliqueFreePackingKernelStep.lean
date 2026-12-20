import Conjectures.CliqueFreePackingReverse

/-!
# Sufficient kernel estimates for the splitting lemma

Only average relative entropy and the sum of row distances at
ordered triangle corners are needed. All quantities use the
same unnormalized triangle weights, including on empty graphs.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {K : V → V → V → ℝ} {l C D X Λ : ℝ} {r : ℕ}

structure Useful (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) (C D l : ℝ) : Prop where
  rows : Stochastic K
  rev : Reversible G q K
  density : BoundedDensity G q K l
  entropy : totalEntropy G q K ≤ C*log l*triangleTotal G q
  variation : Dual.variation G q K ≤ loss D l * triangleTotal G q

theorem Useful.loss_bound (h : Useful G q K C D l) (hq : ∀ i, 0 < q i) (hl : 1 ≤ l) :
    failure G q K l + Dual.variation G q K ≤ loss (C+1+D) l * triangleTotal G q := by
  have small := (failure_bound hq h.rows h.rev h.density hl).trans
    (add_le_add_left h.entropy _)
  have fail : failure G q K l ≤ loss (C+1) l * triangleTotal G q := by
    refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr (zero_lt_one.trans_le hl))
    rw [loss,← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr (zero_lt_one.trans_le hl)).ne']
    linarith only [small]
  refine (add_le_add fail h.variation).trans (le_of_eq ?_)
  unfold loss
  ring

def Kernels (r : ℕ) (C D X Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ), LevelData H part w x y r Λ →
    ∀ (t : ℤ) (s : Split H w x y t) (l : ℝ), X ≤ l → l ≤ log (8*Λ) → s.size l →
      Thick s.G s.q (1/l) →
      ∃ K : s.V → s.V → s.V → ℝ, Useful s.G s.q K C D l

theorem Kernels.split (kernels : Kernels r C D X Λ) :
    Splitting r (6*(C+1+D)) (max 1 X) Λ := by
  intro I B _ _ _ _ H part w x y data t s l hl hl' size thick
  obtain ⟨h1,hx⟩ := max_le_iff.mp hl
  obtain ⟨K,h⟩ := kernels H part w x y data t s l hx hl' size thick
  have hw := fun i => (data.weight i).1
  exact s.from_kernel hw h.rows (h.loss_bound (s.q_pos hw) h1)

theorem packing_of_kernels (hc : 0 ≤ C) (hd : 0 ≤ D)
    (kernels : ∀ᶠ Λ : ℝ in atTop, Kernels r C D X Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in atTop, Packing (r+2) c d :=
  packing_of_splitting (X:=max 1 X) (C:=6*(C+1+D)) (by positivity)
    (kernels.mono fun _ h => h.split)

end Dual

end
end CliqueFreePacking.Drift
