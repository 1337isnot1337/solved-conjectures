import Conjectures.MubayiMassEq

/-! Uniform block mass estimates for the large cones. They do not
depend on the number of triples or on the tree decisions. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
variable {I : Type} [Fintype I] {B : I → Block} {z : ℝ} {x : I → ℝ}
  {w : ∀ i, (B i).V → ℝ} {D : ℕ}

theorem mass_range (h : Valid B z x w) (big : 100000 ≤ D)
    (lo : Fintype.card I ≤ D) (hi : D ≤ 3*Fintype.card I)
    (test : 2/27*(1-1/(D:ℝ)) ≤ Objective B z x w)
    (upper : ∀ i, let p := Pol (B i).edges (w i)
                  let q := Pol (B i).link (w i)
                  (p ≤ g ∧ q ≤ 1/4) ∨ (p ≤ 1/27 ∧ q ≤ 1/3))
    (best : ∀ y, Valid B z y w → Objective B z y w ≤ Objective B z x w) :
    ∀ i, 1/(16*(D:ℝ)) ≤ x i ∧ x i ≤ 24/(D:ℝ) ∧ 3/4 ≤ z/x i := by
  obtain ⟨hz,hu,small⟩ := mass_bound h big test upper
  have comp := mass_compare h upper best hz small
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlo : (Fintype.card I:ℝ) ≤ D := by exact_mod_cast lo
  have hhi : (D:ℝ) ≤ 3*Fintype.card I := by exact_mod_cast hi
  intro i
  have a := sum_le_sum (s:=univ) (fun j _ => comp j i)
  rw [sum_const,card_univ,nsmul_eq_mul] at a
  have b := sum_le_sum (s:=univ) (fun j _ => comp i j)
  rw [sum_const,card_univ,nsmul_eq_mul, ← mul_sum] at b
  have lower : 1/(16*(D:ℝ)) ≤ x i := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 16*D)).mpr
    linarith only [a,h.total,hu,mul_le_mul_of_nonneg_right hlo (h.masses i)]
  have pos : 0 < x i := lt_of_lt_of_le (by positivity : 0 < 1/(16*(D:ℝ))) lower
  refine ⟨lower,(le_div_iff₀ hd).mpr ?_,(le_div_iff₀ pos).mpr ?_⟩
  · linarith only [b,h.total,h.apex,mul_le_mul_of_nonneg_right hhi (h.masses i)]
  linarith only [small i,hz]

end
end LiuMubayiNonjump.Canopy
