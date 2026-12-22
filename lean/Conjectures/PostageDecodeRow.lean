import Conjectures.PostageResidues

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem top_eq (ω : G.Ω) (u : S) (d : Fin h → Fin m) (x y : ↥G.A.good)
    (he : G.value ω (u,d,x) = G.value ω (u,d,y)) :
    G.topSum ω (u,d,x) = G.topSum ω (u,d,y) := by
  simp only [value,total,fine,sum_add_distrib,← mul_sum,add_right_inj] at he
  change _ + G.M.q * G.topSum ω (u,d,x) = _ + G.M.q * G.topSum ω (u,d,y) at he
  exact Nat.eq_of_mul_eq_mul_left (Low.positive G.M) (Nat.add_left_cancel he)

theorem high_eq (ω : G.Ω) (u : S) (d : Fin h → Fin m) (x y : ↥G.A.good)
    (he : G.value ω (u,d,x) = G.value ω (u,d,y)) : x = y := by
  have ht := congrArg (Nat.cast : ℕ → G.HighDigit) (G.top_eq ω u d x y he)
  rw [G.top,G.top] at ht
  have hu : (G.upper (u,d,x) : G.HighDigit) = G.upper (u,d,y) :=
    add_right_cancel ht
  apply Subtype.ext
  apply G.A.recover (G.aux u d) _ _ x.property y.property
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub]
  exact sub_eq_zero.mpr hu

theorem row_eq (ω : G.Ω) (u : S) (x y : G.Row) (hd : x.1 = y.1)
    (he : G.value ω (u,x) = G.value ω (u,y)) : x = y := by
  obtain ⟨d,x⟩ := x
  obtain ⟨e,y⟩ := y
  change d = e at hd
  subst e
  exact Prod.ext rfl (G.high_eq ω u d x y he)

theorem row_unique (ω : G.Ω) (u : S) :
    Function.Injective fun x => G.value ω (u,x) := by
  intro x y he
  change G.value ω (u,x) = G.value ω (u,y) at he
  have hc := G.separate ω u x y (by rw [he];simp) (.inl he)
  exact G.row_eq ω u x y hc.1 hc.2

end
end Postage.Place.Stage
