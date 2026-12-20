import Conjectures.UlamPrepareDefs
import Conjectures.UlamMomentNumbers

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

def heavyAt (Q : System (Fin n)) (z : ℝ) (x : Fin n) :=
  univ.filter fun y => x ≠ y ∧ z ≤ (codegree Q {x,y}:ℝ)

theorem count_corners (Q : System (Fin n)) (z : ℝ) :
    (Q.filter (corner Q z)).card ≤ ∑ x, (heavyAt Q z x).card^2 := by
  let bad (x : Fin n) := ((heavyAt Q z x) ×ˢ (heavyAt Q z x)).image
    (fun t => ({x,t.1,t.2} : Finset (Fin n)))
  have sub : Q.filter (corner Q z) ⊆ univ.biUnion bad := by
    intro e he
    obtain ⟨x,y,w,xy,xw,_,rfl,p,q⟩ := (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨(y,w),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,xy,p⟩,
        mem_filter.mpr ⟨mem_univ _,xw,q⟩⟩,rfl⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine sum_le_sum fun x _ => ?_
  unfold bad
  exact card_image_le.trans_eq (by rw [card_product,sq])

theorem heavyAt_bound (hn : 0 < n) (hm : 0 < m) (tr : Triple Q)
    (cap : ∀ x, (degree Q x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) (x : Fin n) :
    ((heavyAt Q (B n m*(n:ℝ)^(2*b k)) x).card:ℝ) ≤ 8*B n m*(n:ℝ)^(-b k) := by
  have pn : 0 < (n:ℝ) := by positivity
  have pb : 0 < B n m := by unfold B p; positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < B n m*(n:ℝ)^(2*b k))
  refine (heavy_partners tr x _).trans
    ((mul_le_mul_of_nonneg_left (cap x) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [show 2*b k = b k+b k by ring,rpow_add pn,rpow_neg pn.le,
    mul_assoc 4 ((n:ℝ)^2),← B_sq]
  field_simp
  norm_num

end
end Ulam.Moment
