import Conjectures.ABSSInvariant
import Conjectures.ABSSNearResult

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Window

variable {S : State G} {B d Q p K ε H θ τ γ t r : ℝ} {P : V → V → ℝ}

def makeRound (w : Window S B d Q p K ε) (u : Regime B d Q p K H θ τ γ t r)
    (law : Matrix S (p*B/2) P) : Round S :=
  ⟨B,d,Q,K,H,p*B/2,16*K/(p*B/2),θ,P,w.sh,law,w.entry,u.pm,u.ht,u.kh,u.k1,
    u.h1,u.r0,u.cap,u.tiny,u.upper,u.narrow⟩

theorem select (w : Window S B d Q p K ε) (u : Regime B d Q p K H θ τ γ t r)
    (law : Matrix S (p*B/2) P) : ∃ ω, (w.makeRound u law).Good γ ω := by
  let A := w.makeRound u law
  have lim : A.Limits τ γ t :=
    ⟨u.b1,u.d1,u.q1,u.τ0,u.γ0,u.t0,u.wideB,u.wideD,u.wideQ,u.bound,u.prob,u.rej⟩
  exact A.select lim (A.thin u.pb u.pd u.pq u.wide u.sd u.sq) u.trial
    u.group u.row u.col u.budget

end Window

end
end ABSS
