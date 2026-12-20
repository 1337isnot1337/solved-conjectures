import Conjectures.ABSSDriftPair
import Conjectures.ABSSGramDefs
import Conjectures.ABSSNumDefs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- At residual fraction p the error ε is the sum of per-round allowances.
Track conflict mass from *either* side of the board. This replaces
separate edge and column estimates by one statistic. -/
structure Window (S : State G) (B d Q p K ε : ℝ) : Prop where
  sh : Shape G B d Q
  bal : S.balanced
  entry : ∀ a, S.allowed a → (S.w a = 0 ∨ 1 ≤ S.w a) ∧ S.w a ≤ K
  size : ∀ A b, |((S.part b A).card:ℝ) - p*(G.group A).card| ≤ ε*B
  degree : ∀ x ∈ S.X, ((S.neighbors x).card:ℝ) ≤ (p+ε)*d
  forb : ∀ i ∈ S.I, ∀ A, G.linked (G.g i) A → ((S.foes i A).card:ℝ) ≤ (p+ε)*Q
  score : ∀ b, ∀ x ∈ S.live b, S.score b x ≤ (2*p^3+ε)*(B*d*Q)
  energy : ∀ b, ∀ x ∈ S.live b,
    p*(G.group (G.g x)).card - (p*(1-p)/100+ε)*B ≤ S.energy K b x
  gram : ∀ i ∈ S.I, S.excess p i ≤ 4*ε*B^2

structure Room (B p K ε : ℝ) : Prop where
  pb : 0 < B
  pp : 0 < p
  pu : p ≤ 1
  k1 : 1 < K
  ne : 0 ≤ ε
  small : ε ≤ p^3/100000

end
end ABSS
