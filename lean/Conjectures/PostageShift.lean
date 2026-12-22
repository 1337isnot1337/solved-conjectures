import Conjectures.PostageCarry

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Row h E → ℤ} {d : ℕ} {Z : Row h E → ℤ}

def adjust (a : E) (o : Fin h) (Z : Row h E → ℤ) (b : ℤ) (v : Col h E → ℝ) :
    Col h E → ℤ
  | none => 0
  | some (i,none) => if i = o then b + ∑ r, Z r - ∑ j ∈ univ.erase o, Z (port a j)
    else Z (port a i)
  | some (i,some w) => -⌊v (some (i,some w))⌋

omit [DecidableEq E] in
theorem adjust_sum (a : E) (o : Fin h) (Z : Row h E → ℤ) (b : ℤ) (v : Col h E → ℝ) :
    (∑ i, re (adjust a o Z b v) (first E i)) = b + ∑ r, re Z r := by
  rw [← add_sum_erase _ _ (mem_univ o)]
  have he (i : Fin h) (hi : i ∈ univ.erase o) :
      re (adjust a o Z b v) (first E i) = re Z (port a i) := by
    simp [re,adjust,(mem_erase.mp hi).1]
  rw [sum_congr rfl he]
  simp only [re,adjust,ite_true,Int.cast_sub,Int.cast_add,Int.cast_sum]
  ring

theorem shift (hl : Layout G o L) (he : Fits G a e) (hi : Inverts (stack L o a e) U d)
    (hZ : Z (port a o) = 0) (M : Moduli (Row h E)) (b : ℤ) :
    ∃ t : Col h E → ℤ,
      let y := start M U d Z + re t
      y none = 0 ∧
      (∑ j, y (first E j)) = (b:ℝ) + ∑ r, M.frac Z r ∧
      (∀ j ≠ o, y (first E j) = M.frac Z (port a j)) ∧
      ∀ i w, 0 ≤ y (some (i,some w)) ∧ y (some (i,some w)) ≤ 1 := by
  let v := start M U d Z
  have hv : ran (stack L o a e) v = M.frac Z - re Z := hi.solve _
  have h0 : v none = 0 := by
    have h := congrFun hv (port a o)
    rw [hl.port_stack he] at h
    simpa [Moduli.frac,re,hZ] using h
  refine ⟨adjust a o Z b v,?_⟩
  dsimp only
  change (v + _) none = _ ∧ (∑ j, (v + _) (first E j)) = _ ∧ _
  refine ⟨by simp [re,adjust,h0],?_,?_,?_⟩
  · have hu := hl.total_stack a e v
    rw [hv,h0,zero_add] at hu
    simp only [Pi.add_apply,sum_add_distrib,adjust_sum,← hu,Pi.sub_apply,sum_sub_distrib]
    ring
  · intro j hj
    have h := congrFun hv (port a j)
    rw [hl.port_stack he] at h
    change v (first E j) + re _ _ = _
    simp [hj,re,first,adjust] at h ⊢
    linarith
  intro i w
  let u := v (some (i,some w))
  change 0 ≤ u + ((-⌊u⌋:ℤ):ℝ) ∧ u + ((-⌊u⌋:ℤ):ℝ) ≤ 1
  rw [Int.cast_neg]
  constructor <;> linarith [Int.floor_le u,Int.lt_floor_add_one u]

end
end Postage.Lift
