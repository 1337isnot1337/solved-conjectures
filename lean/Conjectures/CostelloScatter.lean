import Conjectures.CostelloPerturb
import Conjectures.CostelloRepeats

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def scatter (a : I → ℤ) (p : I) (x : I → Fin n) (z : I → Fin m) (i : I) :
    Fin (stretch a n * m) :=
  ⟨(point a p x z i - 1).toNat,by have := point_valid a p x z i;omega⟩

theorem scatter_val (a : I → ℤ) (p : I) (x : I → Fin n) (z : I → Fin m) (i : I) :
    ((scatter a p x z i).val:ℤ)+1 = point a p x z i := by
  have := point_valid a p x z i
  unfold scatter;dsimp;omega

theorem scatter_ok (p : I) {x : I → Fin n} (hx : x ∈ solutions a n) (z : I → Fin m) :
    scatter a p x z ∈ solutions a (stretch a n * m) := by
  rw [in_solutions,OddEquation.value]
  rw [in_solutions,OddEquation.value] at hx
  let T := (2*(mass a:ℤ)+1)*m
  calc
    _ = T * (∑ i, a i * ((x i).val+1:ℤ)) + ∑ i, a i * displacement a p z i := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [scatter_val,point]
      unfold T;ring
    _ = 0 := by rw [hx,displacement_kernel,mul_zero,zero_add]

theorem scatter_rec {p : I} (hp : a p ≠ 0) (x : I → Fin n) (z v : I → Fin m)
    (hs : scatter a p x z = scatter a p x v) (he : z p = v p) : z = v := by
  funext i
  rcases eq_or_ne i p with rfl|hi
  · exact he
  have h : point a p x z i = point a p x v i := by rw [← scatter_val,← scatter_val,hs]
  simp only [point,displacement,ite_eq_right hi,sub_zero,add_right_inj] at h
  have hh := mul_left_cancel₀ hp h
  exact Fin.ext (by omega)

theorem many (ha : Rich a) {x : I → Fin n} (hx : x ∈ solutions a n) (hm : 0 < m) :
    m^(Fintype.card I-1) ≤ total a (stretch a n*m) := by
  obtain ⟨p,j,k,_,_,_,hp,_⟩ := ha
  let φ : (I → Fin m) → (solutions a (stretch a n*m)) × Fin m :=
    fun z => (⟨_,scatter_ok p hx z⟩,z p)
  have hi : Function.Injective φ :=
    fun z v h => scatter_rec hp x z v (congrArg (fun v => v.1.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective φ hi
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at h
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨p⟩)
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← pow_succ,Nat.sub_add_cancel hpos]
  exact h

end
end Costello
