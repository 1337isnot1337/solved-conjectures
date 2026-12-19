import Conjectures.CoverProductCoreNumber

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- An exceptional product must beat or tie all the ordinary core
constructions before it can affect the maximum or its equality test. -/
def Competitive (k q r : ℕ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → j * (j ⌈/⌉ r + (k+1-j)) ≤ k * (q+2)

/-- The single choice j = 2q+3 gives the required quadratic bound. -/
theorem Competitive.small (h : Competitive k q r) (hr : 3 ≤ r) : k ≤ 4*q+3 := by
  by_contra! hl
  let j := 2*q+3
  have ha : 1 ≤ j := by unfold j;omega
  have hb : j ≤ k := by unfold j;omega
  have hc : 1 ≤ j ⌈/⌉ r := by
    have := enough j (by omega : 0 < r)
    by_contra! hh
    rw [show j ⌈/⌉ r = 0 by omega,zero_mul] at this
    omega
  have he := (Nat.mul_le_mul_left j (show k+2-j ≤ j ⌈/⌉ r + (k+1-j) by omega)).trans
    (h j ha hb)
  have ha' := Nat.sub_add_cancel (show j ≤ k+2 by omega)
  have hg := congrArg (fun x => j * x) ha'
  change j * (k+2-j+j) = j * (k+2) at hg
  unfold j at he hg
  nlinarith [Nat.mul_le_mul_left (q+1) (show 4*q+4 ≤ k by omega)]

theorem Competitive.nine (h : Competitive k q r) (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hk : k+r = q*r+d+1) (hd : 1 ≤ d) : r ≤ 9 := by
  by_contra! h'
  have := h.small hr
  have he := congrArg (fun x => x*r) (Nat.sub_add_cancel hq)
  change (q-2+2)*r=q*r at he
  have ho := Nat.sub_add_cancel hq
  nlinarith [Nat.mul_le_mul_left (q-2) (show 10 ≤ r by omega)]

/-- For d at least three and r at least six, the previous estimate
forces q = 2, then the core of transversal number r+1 wins strictly.
No table over a rectangle of parameters is needed. -/
theorem Competitive.five (h : Competitive k q r) (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hk : k+r = q*r+d+1) (hd : 3 ≤ d) : r ≤ 5 := by
  by_contra! hh
  have hl := h.small hr
  have hq' : q = 2 := by
    by_contra hn
    have hq'' : 3 ≤ q := by omega
    have he := congrArg (fun x => x*r) (Nat.sub_add_cancel hq'')
    change (q-3+3)*r=q*r at he
    have ho := Nat.sub_add_cancel hq''
    nlinarith [Nat.mul_le_mul_left (q-3) (show 6 ≤ r by omega)]
  subst q
  have hc : 2 ≤ (r+1) ⌈/⌉ r := by
    by_contra! ho
    have := (ceiling (by omega : 0 < r)).mp (show (r+1) ⌈/⌉ r ≤ 1 by omega)
    omega
  have he := (Nat.mul_le_mul_left (r+1)
    (show 2+d+1 ≤ (r+1) ⌈/⌉ r + (k+1-(r+1)) by omega)).trans
    (h (r+1) (by omega) (by omega))
  have ho := Nat.sub_add_cancel hr
  have ht := congrArg (fun x => x*d) ho
  change (r-3+3)*d=r*d at ht
  nlinarith [Nat.mul_le_mul_left (r-3) hd]

end
end CoverProduct
