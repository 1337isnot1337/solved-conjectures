import Conjectures.RohrbachAtom
import Conjectures.RohrbachTriangle
import Conjectures.RohrbachNormalized

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- One atom and the heights on unit cells. Bound each endpoint of
each affine piece separately. -/
structure Profile (L : ℕ) (a : ℝ) (w : ℕ → ℝ) (b : ℝ) : Prop where
  nonempty : 0 < L
  positive : 0 ≤ a
  heights : ∀ i, 0 ≤ w i
  left : ∀ i < L, b ≤ 2*a*w i + prev w i
  right : ∀ i < L, b ≤ 2*a*w i + square w i

variable {D R : ℕ} {B₀ : ℝ}

def refined (R : ℕ) (a : ℝ) (w : ℕ → ℝ) :=
  atom (R*a) (flat R w)

theorem Profile.rich (p : Profile D a w B₀) (hi : i < D) (hr : r < R) :
    (R:ℝ)*B₀ ≤ square (refined R a w) (i*R+r) := by
  apply le_trans _ (square_atom _ _ _)
  rw [triangle w i hr,flat_at w i hr]
  have h₁ := mul_le_mul_of_nonneg_left (p.right _ hi) (Nat.cast_nonneg (α:=ℝ) (r+1))
  have h₂ := mul_le_mul_of_nonneg_left (p.left _ hi) (Nat.cast_nonneg (α:=ℝ) (R-(r+1)))
  rw [Nat.cast_sub (show r+1 ≤ R from hr)] at h₂ ⊢
  linarith

theorem Profile.grids (p : Profile D a w B₀) :
    Grids (a + total D w) (D * B₀) := by
  intro N
  let R := N+1
  have hr : 0 < R := Nat.succ_pos _
  have hd := p.nonempty
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  refine ⟨D*R,(Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hd),
    fun i => refined R a w i / R,fun i => ?_,?_,fun s hs => ?_⟩
  · have ha := p.positive
    have hh := p.heights (i/R)
    dsimp only [refined,atom,flat]
    split <;> positivity
  · rw [total_div,refined,total_atom _ _ (mul_pos hd hr),total_flat]
    exact le_of_eq (by field_simp;ring)
  rw [square_div,Nat.cast_mul]
  have hi := (Nat.div_lt_iff_lt_mul hr).mpr hs
  have hm := p.rich hi (Nat.mod_lt s hr)
  rw [Nat.mul_comm,Nat.div_add_mod] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hm (sq_nonneg (R:ℝ))) (by positivity : 0 ≤ (D:ℝ)*R))
  exact le_of_eq (by field_simp)

end
end Rohrbach
