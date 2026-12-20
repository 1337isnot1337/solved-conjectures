import Conjectures.MubayiPolys

/-! The last collection of triples at size D pays for the increase
of the baseline and the tree contributions at size D+1. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

def coneBase (D : ℕ) := (2:ℝ)/27*(1-1/(D:ℝ))

theorem consecutive {D b a d : ℕ} (big : 40000*(b+1) ≤ D)
    (size : D = 2*b+3*a+d) (rem : d ≤ 2) :
    coneBase (D+1) + (b:ℝ)*g*(24/((D+1:ℕ):ℝ))^3 ≤
      coneBase D + 8*(a:ℝ)/(27*(D:ℝ)^3) := by
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have cap : 40000*((b:ℝ)+1) ≤ D := by exact_mod_cast big
  have parts : (D:ℝ) ≤ 2*b+3*a+2 := by exact_mod_cast (show D ≤ 2*b+3*a+2 by omega)
  have delta : coneBase (D+1) ≤ coneBase D + (2/27)/(D:ℝ)^2 := by
    have eq : coneBase (D+1) = coneBase D + (2/27)/((D:ℝ)*(D+1)) := by
      unfold coneBase
      push_cast
      field_simp
      ring
    rw [eq]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  have err : (b:ℝ)*g*(24/((D+1:ℕ):ℝ))^3 ≤ (b:ℝ)*g*(24/(D:ℝ))^3 := by
    have hg : 0 ≤ g := by norm_num [g]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hd (by push_cast; linarith)
  apply (add_le_add delta err).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  unfold g
  field_simp
  linarith only [parts,cap,Nat.cast_nonneg (α:=ℝ) b]

end
end LiuMubayiNonjump.Canopy
