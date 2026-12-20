import Conjectures.PathPairPort

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq X] {r D : ℕ}

theorem count_heavy (L : V → Fin r → X) (D : ℕ) :
    ((excluded L D).card:ℝ) ≤
      ∑ x, 2*exp (-(D:ℝ)/2) * exp (visits L x:ℝ) := by
  classical
  let U (x : X) := (univ.filter fun p : V × Fin r => L p.1 p.2 = x).image Prod.fst
  let S (x : X) := if D < visits L x then U x else ∅
  have cover : excluded L D ⊆ univ.biUnion S := by
    intro v hv
    obtain ⟨j,hj⟩ := mem_excluded.mp hv
    refine mem_biUnion.mpr ⟨L v j,mem_univ _,?_⟩
    rw [show S (L v j) = U (L v j) from ite_eq_left hj]
    exact mem_image.mpr ⟨(v,j),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have h : ((excluded L D).card:ℝ) ≤ ∑ x, ((S x).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  refine h.trans (sum_le_sum fun x _ => ?_)
  unfold S
  split
  · next hd =>
    have hu : ((U x).card:ℝ) ≤ visits L x := by exact_mod_cast (card_image_le (s :=
      (univ.filter fun p : V × Fin r => L p.1 p.2 = x)) (f := Prod.fst))
    have h' : (D:ℝ) < visits L x := by exact_mod_cast hd
    rw [mul_assoc,← exp_add]
    linarith only [hu,h',add_one_le_exp (-(D:ℝ)/2 + visits L x)]
  · rw [card_empty,Nat.cast_zero]
    positivity

theorem port_avg [DecidableEq V] [Nonempty X]
    (mean : 8*(Fintype.card V:ℝ)*r ≤ D*(Fintype.card X:ℝ)) :
    avg (fun L : V → Fin r → X => ((excluded L D).card:ℝ)) ≤
      2*(Fintype.card X:ℝ)*exp (-(D:ℝ)/4) := by
  refine (avg_mono (fun L => count_heavy L D)).trans ?_
  rw [avg_sum univ (fun x (L : V → Fin r → X) => 2*exp (-(D:ℝ)/2)*exp (visits L x:ℝ))]
  calc
    _ ≤ ∑ _ : X, 2*exp (-(D:ℝ)/2)*exp ((D:ℝ)/4) := by
      refine sum_le_sum fun x _ => ?_
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (port_mgf mean x) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc (2:ℝ),← exp_add,
        show -(D:ℝ)/2 + D/4 = -(D:ℝ)/4 by ring]
      ring

end
end PathPair.Price
