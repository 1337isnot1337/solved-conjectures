import Conjectures.MooreGapScale
import Conjectures.MooreGapResult

namespace MooreGap.EvenWalk
open Filter SimpleGraph

theorem size_of_gap {d m s : ℕ} (hm : 2 ≤ m)
    (near : 2*T d m < s + (d-2)) : (d-1)^m + 1 ≤ s := by
  have term := term_le d (le_refl m)
  have extra := term_le d (show 1 ≤ m by omega)
  rw [pow_one] at extra
  omega

theorem witness {m d : ℕ} (hm : 2 ≤ m) (hd : 4*m+5 ≤ d) (n : ℕ)
    (bad : ¬ Assert m d (Walk.exponent n)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (c : G.Coloring (Fin 2)) (σ : ℝ), |σ| = 1 ∧ Data G d m c σ ∧
      |(Fintype.card V:ℝ) - 2*T d m| ≤ (d:ℝ)^Walk.exponent n ∧
      (d-1)^m+1 ≤ Fintype.card V := by
  classical
  unfold Assert at bad
  obtain ⟨V,bad⟩ := not_forall.mp bad
  obtain ⟨ft,bad⟩ := not_forall.mp bad
  obtain ⟨dec,bad⟩ := not_forall.mp bad
  obtain ⟨ne,bad⟩ := not_forall.mp bad
  obtain ⟨G,bad⟩ := not_forall.mp bad
  obtain ⟨adj,bad⟩ := not_forall.mp bad
  refine ⟨V,ft,dec,ne,G,adj,?_⟩
  have small := Walk.power_small (show 9 ≤ d by omega) n
  rcases not_and_or.mp bad with g|a
  · push Not at g
    obtain ⟨mind,girth,fail⟩ := g
    have near : Fintype.card V < 2*T d m + (d-2) := by
      exact_mod_cast fail.trans_le (add_le_add_right small (2*(T d m:ℝ)))
    obtain ⟨moore,c,data⟩ := of_girth hd hm mind girth near
    refine ⟨c,1,abs_one,data,?_,size_of_gap hm (by omega)⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast moore))]
    linarith only [fail]
  · push Not at a
    obtain ⟨maxd,bip,diam,fail⟩ := a
    have near : 2*T d m < Fintype.card V + (d-2) := by
      exact_mod_cast fail.trans_le (add_le_add_right small (Fintype.card V:ℝ))
    obtain ⟨moore,c,data⟩ := of_diam hd hm maxd bip diam near
    refine ⟨c,-1,by simp,data,?_,size_of_gap hm near⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast moore))]
    linarith only [fail]

end MooreGap.EvenWalk
