import Conjectures.MooreFifthSum

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

open Real

theorem arithmetic {n z r a u : ℝ}
    (hn : 0 < n) (hz : 0 < z) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ge : n ≤ r*(a+1)) (cap : a ≤ log z^(1/8:ℝ))
    (err : (1 + log z^(1/8:ℝ)) * (2/z) * u ≤ 1/100)
    (h : 1/10*r*z ≤ n*2*u) : False := by
  have lim : (a+1)*2*u ≤ 1/100*z := calc
    _ = (1+a) * (2/z) * u * z := by field_simp; ring
    _ ≤ (1+log z^(1/8:ℝ)) * (2/z) * u * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hu) hz.le
    _ ≤ _ := mul_le_mul_of_nonneg_right err hz.le
  have hi : 1/10*n*z ≤ n*(1/100*z) := calc
    _ ≤ 1/10*(r*(a+1))*z := by gcongr
    _ = 1/10*r*z*(a+1) := by ring
    _ ≤ n*2*u*(a+1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = n*((a+1)*2*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lim hn.le
  linarith only [hi,mul_pos hn hz]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem contradiction (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (U : Joint.Data G d 4 c σ) (hz : 8 ≤ (d:ℝ)-1) (sm : 8*Joint.gap V d 4 ≤ (d:ℝ)-1)
    (large : 256 ≤ log ((d:ℝ)-1))
    (cap : Joint.gap V d 4 ≤ log ((d:ℝ)-1)^(1/8:ℝ)/8)
    (small : Small U)
    (error : ∀ L : ℕ, (L:ℝ) ≤ log ((d:ℝ)-1)/128 →
      (1+log ((d:ℝ)-1)^(1/8:ℝ)) * (2/((d:ℝ)-1)) * (1+2^L) ≤ 1/100) : False := by
  obtain ⟨b,hb,ub,pick⟩ := select hd hs h U hz sm small
  obtain ⟨L,low,high⟩ := Kernel.length_exists (M:=2*Joint.gap V d 4) large
    (by linarith) (by linarith)
  have upper := w_upper h U hb ub L
  have lower := w_strong hd hs h U hz sm small hb ub pick low
  exact arithmetic (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨U.i⟩))
    (by linarith) (by linarith) (by positivity) (active_size h U hb) (by linarith)
    (error L high) (lower.trans upper)

end
end MooreGap.Fifth
