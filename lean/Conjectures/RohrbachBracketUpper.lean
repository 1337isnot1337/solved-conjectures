import Conjectures.RohrbachBracketPad
import Conjectures.RohrbachBands

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem raw_bracket (ha : Bands a) (hp : 0 < a) (hu : a ≤ 1)
    (hn : 0 < n) (hm : 1 < m) (hh : 2*m ≤ h^2) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ total n w ≤ 1+2*h*unitMark n ∧
      ∀ s < n, a*((m:ℝ)-1)/m ≤ n * square w s := by
  obtain ⟨u,hp',ht,hw⟩ := ha m n hm hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let f := fun i => window m u i / m
  have hf : ∀ i, 0 ≤ f i := fun i => div_nonneg (window_pos hp' _ _) hm'.le
  refine ⟨fun i => f i + bonus h n i,
    fun i => add_nonneg (hf _) (bonus_pos _ _ _),?_,fun s hs => ?_⟩
  · have hl : total n f ≤ 1 := by
      rw [show total n f = total n (window m u) / m from total_div _ _ _,
        div_le_iff₀ hm',one_mul]
      exact (total_window hp' m n).trans
        ((mul_le_mul_of_nonneg_left ht hm'.le).trans_eq (mul_one _))
    unfold total
    rw [sum_add_distrib]
    exact add_le_add hl (bonus_cost h n)
  rcases lt_or_ge s (2*m) with hl|hl
  · have h₁ : a*((m:ℝ)-1)/m ≤ 1 := by
      rw [div_le_iff₀ hm',one_mul]
      nlinarith
    exact (h₁.trans (bonus_bound hn (hl.trans_le hh))).trans
      (mul_le_mul_of_nonneg_left (square_mono (bonus_pos h n)
        (fun i => le_add_of_nonneg_left (hf i)) s) (Nat.cast_nonneg _))
  exact central_of (by omega) hp' hw
    (fun i => le_add_of_nonneg_right (bonus_pos h n i)) hl hs

theorem bracket_upper (ha : Bands a) (hp : 0 < a) (hu : a ≤ 1)
    (hn : 0 < n) (hm : 1 < m) (hh : 2*m ≤ h^2) :
    a ≤ (1+2*h/Real.sqrt n)^2 / (1-1/(m:ℝ)) * peak n := by
  let D := 1+2*h*unitMark n
  have hd : 0 < D := by have := mark_pos n;unfold D;positivity
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < 1-1/(m:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (m:ℝ))).mpr (by linarith))
  obtain ⟨w,h₁,h₂,h₃⟩ := raw_bracket ha hp hu hn hm hh
  have hx : Fits n (fun i => w i / D) (a*((m:ℝ)-1)/m/D^2) := by
    refine ⟨fun _ => div_nonneg (h₁ _) hd.le,?_,fun i hi => ?_⟩
    · rw [total_div,div_le_iff₀ hd,one_mul]
      exact h₂
    rw [square_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h₃ i hi) (sq_nonneg _)
  rw [show (1+2*h/Real.sqrt n) = D by unfold D unitMark;ring,
    div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm (D^2),← div_le_iff₀ (by positivity)]
  have ht : 0 < (m:ℝ) := by linarith
  rw [show a*(1-1/(m:ℝ)) = a*((m:ℝ)-1)/m by field_simp]
  exact hx.le_peak hn

end
end Rohrbach
