import Conjectures.MubayiSimplex
import Conjectures.MubayiBlocks
import Conjectures.MubayiAttach

/-! One tree block and a variable number of singleton blocks. -/
namespace LiuMubayiNonjump.Canopy
open Finset
noncomputable section

abbrev eight (n : ℕ) (R : Rooted) : Option (Fin n) → Block
  | none => treeBlock R
  | some _ => single

variable {n : ℕ} {R : Rooted} {z : ℝ} {x : Option (Fin n) → ℝ}
    {w : ∀ i, (eight n R i).V → ℝ}

theorem objective_eight (h : Valid (eight n R) z x w) :
    Objective (eight n R) z x w =
      z*((1-z)^2-(x none)^2-(∑ i : Fin n, (x (some i))^2))/2 +
        ((x none)^3 * Pol R.edges (w none) + z*(x none)^2*w none R.top*(1-w none R.top)) := by
  have total := h.total
  have eq : (∑ i, x i) = 1-z := by linarith
  have zeros (i : Fin n) :
      (x (some i))^3 * Pol (eight n R (some i)).edges (w (some i)) +
        z*(x (some i))^2* Pol (eight n R (some i)).link (w (some i)) = 0 := by
    change (x (some i))^3 * Pol single.edges (w (some i)) +
        z*(x (some i))^2* Pol single.link (w (some i)) = 0
    rw [(single_zero (w (some i))).1,(single_zero (w (some i))).2]
    ring
  rw [Objective,eq,Fintype.sum_option,Fintype.sum_option]
  simp only [zeros,sum_const_zero,add_zero]
  change z*((1-z)^2-((x none)^2+(∑ i : Fin n, (x (some i))^2)))/2 +
    ((x none)^3 * Pol R.edges (w none) +
      z*(x none)^2*Pol (treeBlock R).link (w none)) = _
  rw [tree_link R (w none) (h.weights none)]
  ring

theorem singleton_penalty (hn : 0 < n) (f : Fin n → ℝ) :
    (∑ i, f i)^2 / (n:ℝ) ≤ ∑ i, (f i)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let y := ∑ i, f i
  have h : 0 ≤ ∑ i, ((n:ℝ)*f i-y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold y at h
  rw [div_le_iff₀ hn']
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h]

end
end LiuMubayiNonjump.Canopy
