import Conjectures.EightCycleStage
import Mathlib.Analysis.Real.Sqrt

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable {m₀ d₀ N₀ : ℝ}

theorem constants (hn : 1 ≤ N₀) (hd : 32 * Real.sqrt N₀ ≤ d₀) :
    0 < d₀ ∧ 2 ≤ d₀^2/(128*N₀) ∧ 0 < 16*N₀/d₀ ∧ 16*N₀/d₀ ≤ (d₀/2)/8 ∧
    2*N₀ ≤ (16*N₀/d₀)*((d₀/2)/2) ∧
    (d₀/2)^2/4 + N₀ * (d₀^2/(128*N₀)) ≤ (3*(d₀/2)/8)*(d₀/2-1) ∧ 4 ≤ d₀/2 := by
  have hn' : 0 < N₀ := by linarith only [hn]
  have hs : 1 ≤ Real.sqrt N₀ := by simpa using Real.sqrt_le_sqrt hn
  have hd' : 32 ≤ d₀ := by linarith only [hd,hs]
  have hp : 0 < d₀ := by linarith only [hd']
  have hq : 1024*N₀ ≤ d₀^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 32*Real.sqrt N₀ by positivity) hd 2
    rw [mul_pow,Real.sq_sqrt hn'.le] at h
    norm_num at h
    exact h
  refine ⟨hp,?_,by positivity,?_,?_,?_,by linarith only [hd']⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hq,hn']
  · rw [div_le_iff₀ hp]
    nlinarith only [hq,hn']
  · have he : 16*N₀/d₀*(d₀/2/2) = 4*N₀ := by field_simp;ring
    linarith only [he,hn']
  · have he : N₀ * (d₀^2/(128*N₀)) = d₀^2/128 := by field_simp
    nlinarith only [he,mul_le_mul_of_nonneg_right hd' hp.le,hp]

theorem numerical (hn : 0 < N₀) (hd : 0 < d₀)
    (h : d₀^2/(128*N₀)*((d₀/2)^2/4) ≤ (d₀^2/(128*N₀) + 16*N₀/d₀)*m₀) :
    d₀^5/(64*(d₀^3 + 2304*N₀^2)) ≤ m₀ := by
  have ht : d₀^5 ≤ 16*(d₀^3+2048*N₀^2)*m₀ := by
    field_simp at h
    nlinarith only [h]
  have hm : 0 ≤ m₀ := by
    by_contra! hx
    exact (not_lt_of_ge ((show 0 ≤ d₀^5 by positivity).trans ht))
      (mul_neg_of_pos_of_neg (by positivity) hx)
  rw [div_le_iff₀ (by positivity)]
  linarith only [ht, mul_nonneg (by positivity : 0 ≤ d₀^3) hm,
    mul_nonneg (sq_nonneg N₀) hm]

end
end EightCycle
