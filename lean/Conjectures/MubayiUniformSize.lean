import Conjectures.MubayiUniformLower
import Conjectures.MubayiTreeOpt

/-! At a profile without triple blocks, the apex contributes at
most the balanced D-partite bound. A tree of mass x contributes
at most g x³ internally. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
variable {b a d D : ℕ} {T : Tree}

private theorem variance (x : Fin b → ℝ) (v : Fin d → ℝ) (r : ℝ)
    (size : D = 2*b+3*0+d) (hd : 0 < (D:ℝ))
    (tot : (∑ i, x i)+(∑ i,v i) = r) :
    r^2/(D:ℝ) ≤ (∑ i,(x i)^2)/2 + ∑ i,(v i)^2 := by
  let c := r/(D:ℝ)
  have lo (i : Fin b) : 4*c*x i - 4*c^2 ≤ (x i)^2 := by
    linarith only [sq_nonneg (x i-2*c)]
  have hi (j : Fin d) : 2*c*v j - c^2 ≤ (v j)^2 := by
    linarith only [sq_nonneg (v j-c)]
  have a1 := sum_le_sum (s:=univ) (fun i _ => lo i)
  have a2 := sum_le_sum (s:=univ) (fun j _ => hi j)
  rw [sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a1
  rw [sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a2
  have eq : 2*c*r - (2*(b:ℝ)+d)*c^2 = r^2/(D:ℝ) := by
    have h : (D:ℝ) = 2*b+d := by exact_mod_cast (show D = 2*b+d by omega)
    rw [← h]
    unfold c
    field_simp
    ring
  linarith only [eq,a1,a2,congrArg (fun t => c*t) tot]

theorem Profile.OK.cap {s : Profile b 0 d} (h : s.OK T)
    (size : D = 2*b+3*0+d) (big : 100000 ≤ D)
    (small : ∀ i, s.x i ≤ 24/(D:ℝ)) :
    s.score ≤ coneBase D + (b:ℝ)*g*(24/(D:ℝ))^3 := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hs := h.total
  simp only [Finset.univ_eq_empty, sum_empty,add_zero] at hs
  let r := 1-s.z
  have tot : (∑ i,s.x i)+(∑ i,s.v i) = r := by unfold r; linarith
  have pos : 0 ≤ r := tot ▸ add_nonneg (sum_nonneg fun i _ => h.trees i)
    (sum_nonneg fun j _ => h.singles j)
  have peak : s.z*r^2/2 ≤ 2/27 := by
    have gap : 0 ≤ (r-2/3)^2*(r/2+1/6) := by positivity
    unfold r at gap ⊢
    linarith only [gap]
  have factor : 0 ≤ 1-1/(D:ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hd).mpr (by rw [one_mul]; exact_mod_cast (show 1 ≤ D by omega))
  have apex := mul_le_mul_of_nonneg_right peak factor
  have cs := mul_le_mul_of_nonneg_left (variance s.x s.v r size hd tot) h.apex
  have each (i : Fin b) :
      (s.x i)^3*s.p i + s.z*(s.x i)^2*s.t i*(1-s.t i) ≤
        g*(24/(D:ℝ))^3 + (s.z/4)*(s.x i)^2 := by
    have xi := h.trees i
    have gp : 0 ≤ g := by norm_num [g]
    have cub := mul_le_mul (pow_le_pow_left₀ xi (small i) 3) (h.feasible i).range.2
      (h.feasible i).range.1 (by positivity)
    have gap := mul_nonneg (mul_nonneg h.apex (sq_nonneg (s.x i))) (sq_nonneg (s.t i-1/2))
    linarith only [cub,gap]
  have all := sum_le_sum (s:=univ) fun i _ => each i
  rw [sum_add_distrib (f:=fun _ => g*(24/(D:ℝ))^3),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum] at all
  unfold Profile.score coneBase
  simp only [Finset.univ_eq_empty,sum_empty,zero_div,sub_zero,add_zero]
  unfold r at apex cs
  rw [show (1-s.z)^2/(D:ℝ) = (1-s.z)^2*(1/(D:ℝ)) by ring] at cs
  linarith only [all,apex,cs]

end
end LiuMubayiNonjump.Canopy
