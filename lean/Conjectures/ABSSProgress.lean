import Conjectures.ABSSEnergy

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem advance {p ε γ : ℝ} {ω : V → Option V}
    (w : Window S A.B A.d A.Q p A.K ε) (room : Room A.B p A.K ε)
    (m : A.m = p*A.B/2) (slack : 256*A.d*A.Q ≤ A.B*Real.log A.K/1000)
    (h : A.Good γ ω) (small : A.delta^2 ≤ γ)
    (d1 : 1 ≤ A.d) (o : 2*A.θ*A.H ≤ γ*A.d^(0.25:ℝ)) :
    Window (A.update ω) A.B A.d A.Q ((1-A.θ)*p) A.K (ε+A.err γ) := by
  refine ⟨A.sh,A.balanced ω w.bal,fun _ v => A.update_entry ω v,
    A.update_size w room h small,?_,?_,?_,?_,?_⟩
  · intro x hx
    have old := A.update_sub ω false hx
    exact A.step_max room.ne A.sh.d0 (w.degree x old) (A.neighbors_drift h small old)
  · intro i hi t l
    have old := A.update_sub ω true hi
    exact A.step_max room.ne A.sh.q0 (w.forb i old t l) (A.foes_drift h small old l)
  · intro b x hx
    exact A.update_score w room h small d1 o (A.update_sub ω b hx)
  · intro b x hx
    exact A.update_energy w room m slack h small (A.update_sub ω b hx)
  · intro i hi
    have old : i ∈ S.I := A.update_sub ω true hi
    have mm : A.m ≤ A.B := by
      rw [m]
      linarith only [mul_le_mul_of_nonneg_right room.pu room.pb.le,room.pb]
    apply (A.drift_gram h small room.pb mm old).trans
    linarith only [w.gram i old]

end Round

end
end ABSS
