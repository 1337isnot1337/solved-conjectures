import Conjectures.PCFTestDefs
import Conjectures.PCFScaleDefs

/-! A bound on one test uniform in the finite graph and the trial law. -/

namespace PCF

open Real

def TestBound (a α ε : ℝ) (R r J : ℕ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ k : ℕ,
    ∀ {V C W : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      [Fintype W] [Nonempty W] [NeZero R] {N : V → Finset V} {A : V → Finset C}
      {T B : Finset (Finset V)} {Q L M : ℕ} {K ξ : ℝ} {draw : V → W → Option C},
      Data N A T B Q L M K ξ → FirstLaw A Q α draw → 1 ≤ a^2*Q →
      8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2 →
      ∀ S ∈ T, prob (badTest (R:=R) N A B draw r J ε S) ≤ d*(Q:ℝ)^k*exp (-c*S.card)

end PCF
