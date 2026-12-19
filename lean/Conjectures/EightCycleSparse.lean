import Conjectures.EightCycleRigid

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}

variable [Field F] [Fintype J]
  {T : Finset (Board J S F)} {A : Finset (Board (Option I) J F)}
  {g : Board (Option I) J F → Board (Option I) S F} {Y : Finset (Board I J F)}
  {u v : J → F} {X W : Board I J F} {M : Board J S F}

section
variable [Fintype I] [Fintype F]

theorem sparse (h : Matched T A g) (hsep : Separates I T)
    (hi : 0 < Fintype.card I) (hj : 0 < Fintype.card J) (hb : 0 < B)
    (h₁ : 2*factor (Option I × J) B ≤ Fintype.card F)
    (h₂ : factor (I × J) (loss I J B) ^ Fintype.card (I × J) < Fintype.card F) :
    B * A.card < Fintype.card (Board (Option I) J F) := by
  by_contra! hs
  obtain ⟨u,v,Y,hu,hv,hy⟩ := references hb hj h₁ hs
  have hij : 0 < Fintype.card (I × J) := by rw [Fintype.card_prod];positivity
  have hl : 0 < loss I J B := by
    unfold loss factor
    rw [Fintype.card_prod,Fintype.card_option]
    positivity
  exact rigid h hsep ⟨hu,hv⟩ hij hl h₂ hy

end

/-- A copy of a vertex is indexed by a slope and an output. -/
abbrev Point (I J S F : Type*) (T : Finset (Board J S F)) := T × Board I S F
abbrev Index (I J S F : Type*) := Board I J F × Board I S F

def allows (e : Index I J S F) (w : Point I J S F T) :=
  e.2 = act e.1 w.1.val + w.2

theorem index_inj {e f : Index I J S F} {w : Point I J S F T}
    (h1 : allows e w) (h2 : allows f w) (he : e.1 = f.1) : e = f := by
  unfold allows at h1 h2
  exact Prod.ext he (by rw [h1,h2,he])

theorem point_inj {e : Index I J S F} {w z : Point I J S F T}
    (h1 : allows e w) (h2 : allows e z) (he : w.1.val = z.1.val) : w = z := by
  unfold allows at h1 h2
  rw [he] at h1
  exact Prod.ext (Subtype.ext he) (add_left_cancel (h1.symm.trans h2))

theorem pair_form {e f : Index I J S F} {w : Point I J S F T}
    (h1 : allows e w) (h2 : allows f w) :
    e.2 - f.2 = act e.1 w.1.val - act f.1 w.1.val := by
  unfold allows at h1 h2
  rw [h1,h2,add_sub_add_right_eq_sub]

end
end EightCycle.Copies
