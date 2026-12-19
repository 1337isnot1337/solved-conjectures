import Conjectures.EightCycleRigidAxis
import Conjectures.EightCycleDirection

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

theorem fixed_diff (he : residual g u M X = residual g u M W)
    {L : Board J S F}
    (hl : g (stack u X) - g (stack u W) =
      act (stack u X) L - act (stack u W) L) :
    act X L - act W L = act X M - act W M := by
  ext ⟨i,s⟩
  have hx := congrFun he (i,s)
  change g (stack u X) (some i,s) - act X M (i,s) = g (stack u W) (some i,s) - act W M (i,s) at hx
  have hw := congrFun hl (some i,s)
  rw [Pi.sub_apply,Pi.sub_apply,act_stack,act_stack] at hw
  rw [Pi.sub_apply,Pi.sub_apply,← hw,sub_eq_iff_eq_add.mp hx]
  ring

variable [Fintype I] [Fintype F]

theorem rigid (h : Matched T A g) (hsep : Separates I T) (t : Tests A Y u v)
    (hi : 0 < Fintype.card (I × J)) (hb : 0 < B)
    (hq : factor (I × J) B ^ Fintype.card (I × J) < Fintype.card F)
    (hs : Fintype.card (Board I J F) ≤ B * Y.card) : False := by
  obtain ⟨Z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs))
  let M := observations g u v Z
  obtain ⟨D,hd,hD⟩ := hsep M (observed_row h t hz)
  obtain ⟨C,hc,he,hl⟩ := large_color (g:=residual g u M) hb hi hq hs
    (fun _ hx _ hy => rigid_axis h t hz hx hy)
  obtain ⟨X,hx,W,hw,hne,b,hb',hd'⟩ := direction hd hl
  obtain ⟨L,hL,L',hL',hm,ha,ha'⟩ := h _ (t.kept _ (hc hx)) _ (t.kept _ (hc hw))
  have hn : stack u X ≠ stack u W := fun e => hne (congrArg tail e)
  have hX := he X hx W hw
  have he₁ := force_slope hb' hd' hL hD (fixed_diff hX ha)
  have he₂ := force_slope hb' hd' hL' hD (fixed_diff hX ha')
  exact hm hn (he₁.trans he₂.symm)

end
end EightCycle.Copies
