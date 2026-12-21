import Conjectures.PostageAdjust

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Row h E → ℤ} {d : ℕ} {Z : Row h E → ℤ}

def value (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (q : ℕ) (v : V) (j : ℕ) (u : Input h E → ℤ) :=
  M.volume * (G.mark v + 1) + M.pack (act (L v) u + offset G o q v j)

theorem pack_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Moduli I) (f : J → I → ℤ) :
    ∑ j, M.pack (f j) = M.pack (∑ j, f j) := by
  simp only [Moduli.pack,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem sum_values (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (a : E) (e : Fin h → V) (q : ℕ) (x : Fin h → ℕ) (X : Col h E → ℤ) (h0 : X none = 0) :
    (∑ i, value G o L M q (e i) (x i) (block X i)) =
    (M.volume:ℤ) * ((∑ i, G.mark (e i)) + h) +
      M.pack (act (stack L o a e) X + net G o q e x) := by
  rw [stack_blocks L a e X h0]
  simp only [value,sum_add_distrib,← mul_sum,pack_sum,net,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem finish (hl : Layout G o L) (he : Fits G a e)
    {X : Col h E → ℤ} {y : Col h E → ℝ} (hy : y none = 0)
    (hv : M.frac (act (stack L o a e) X) = ran (stack L o a e) y)
    (ht : (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ((∑ i, G.mark (e i):ℤ):ℝ) -
      ∑ j, M.frac (net G o q e x) j) :
    (∑ i, value G o L M q (e i) (x i) (block X i)) = n := by
  rw [sum_values G o L M a e q x X (hl.pin he hy hv)]
  apply (Int.cast_injective (α:=ℝ))
  apply (div_left_inj' M.real_vol.ne').mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_natCast,
    Int.cast_natCast,add_div,mul_div_cancel_left₀ _ M.real_vol.ne',M.packed,
    M.frac_add,hv]
  simp only [Pi.add_apply,sum_add_distrib,hl.total_stack,hy,ht]
  ring

end
end Postage.Lift
