import Conjectures.ErdosFaudreeOrdmanThreeArm

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

open scoped Classical
variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
  {s : Finset I} {u v z : I → ℝ}

def edge (Y : I → I → ℝ) (c i j : I) : ℝ :=
  if i = c then excess Y i j else 0

def addition (Y : I → I → ℝ) (c i j : I) : ℝ := edge Y c i j + edge Y c j i

theorem single (h : Dual S Y) (cl : Clique S s) (hu : On s u) (c : I) :
    bilinear u Y u + 12/31 * bilinear u (addition Y c) u ≤ 0 := by
  let x (i : I) := if i = c then u i else 0
  let v (i : I) := if 1 < 2*Y c i then u i else 0
  let z (i : I) := if i = c then 0 else if 1 < 2*Y c i then 0 else u i
  have hx : On s x := by
    refine ⟨fun i => ?_,fun i hi => hu.mem i ?_⟩
    · unfold x; split <;> simp [hu.nn]
    unfold x at hi; split at hi <;> linarith
  have hv : On s v := by
    refine ⟨fun i => ?_,fun i hi => hu.mem i ?_⟩
    · unfold v; split <;> simp [hu.nn]
    unfold v at hi; split at hi <;> linarith
  have hz : On s z := by
    refine ⟨fun i => ?_,fun i hi => hu.mem i ?_⟩
    · unfold z; split_ifs <;> simp [hu.nn]
    unfold z at hi; split_ifs at hi <;> linarith
  have eq : x+v+z = u := by
    ext i
    by_cases e : i = c
    · subst i
      simp [x,v,z,show ¬1 < 2*Y c c by linarith [h.diagonal c]]
    simp [x,v,z,e]
    split <;> simp
  have b := charge h cl hx hv hz
  rw [eq] at b
  have ev (i) : u i * excess Y c i = 2*(v i * Y c i) - v i := by
    unfold excess v
    split
    · rw [max_eq_right (by linarith)]
      ring
    rw [max_eq_left (by linarith)]
    ring
  have xform : bilinear x Y v = u c * ∑ j, v j * Y c j := by
    simp [bilinear,x,ite_mul]
  have row : bilinear u (edge Y c) u = 2*bilinear x Y v - (∑ i, x i)*(∑ i, v i) := by
    rw [xform]
    have term (i) : u i * (∑ j, u j * edge Y c i j) =
        if i = c then u c * (∑ j, u j * excess Y c j) else 0 := by
      by_cases e : i = c <;> simp [edge,e]
    simp only [bilinear,term,ev,sum_sub_distrib,← mul_sum,x]
    simp
    ring
  have both : bilinear u (addition Y c) u = 2*bilinear u (edge Y c) u := by
    have swap : bilinear u (fun i j => edge Y c j i) u = bilinear u (edge Y c) u := by
      simp only [bilinear,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [two_mul]
    conv_rhs =>
      lhs
      rw [← swap]
    simp only [bilinear,addition,sum_add_distrib,mul_add,add_comm]
  linarith only [row,both,b]

end
end ErdosFaudreeOrdmanRectangle.Three
