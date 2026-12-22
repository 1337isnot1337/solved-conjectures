import Conjectures.ABSSSize
import Conjectures.ABSSFlowPairs

/-! Input of the label subdivision. A block is indexed by a vertex in its parent group. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

abbrev Y (S : State G) (g : V → V) (z : V) := fiber S.X g z

structure Rows (S : State G) (g : V → V) (b C : ℝ) (e : V → V → ℝ) : Prop where
  parent : ∀ x ∈ S.X, G.g (g x) = G.g x
  apart : ∀ x ∈ S.X, ∀ y ∈ S.X, G.R x y → g x ≠ g y
  large : ∀ z, (Y S g z).Nonempty → b ≤ ((Y S g z).card:ℝ)
  small : ∀ z, ((Y S g z).card:ℝ) ≤ 2*b
  pairs_le : ∀ z t, (pairs G.R (Y S g z) (Y S g t):ℝ) ≤ C
  column : ∀ z, ∀ i ∈ S.part true (G.g z),
    9/10*((Y S g z).card:ℝ) ≤ ∑ x ∈ Y S g z, S.w (x,i)
  product : ∀ z, ∀ i ∈ S.part true (G.g z), ∀ j ∈ S.part true (G.g z),
    ∑ x ∈ Y S g z, S.w (x,i)*S.w (x,j) ≤ ((Y S g z).card:ℝ)*(1+e i j+1/1000)

structure Ready (S : State G) (B d Q p K : ℝ) (e : V → V → ℝ) : Prop where
  sh : Shape G B d Q
  balanced : S.balanced
  degree : ∀ x ∈ S.X, ((S.X.filter (G.R x)).card:ℝ) ≤ 2*p*d
  forb : ∀ i ∈ S.I, ∀ A, G.linked (G.g i) A →
    (((S.part true A).filter (G.L i)).card:ℝ) ≤ 2*p*Q
  size : ∀ x : V, p*B/2 ≤ ((S.part true (G.g x)).card:ℝ)
  entry : ∀ a, S.allowed a → 0 ≤ S.w a ∧ S.w a ≤ K
  row : ∀ x ∈ S.X, 98/100*((S.line false x).card:ℝ) ≤ ∑ i ∈ S.line false x, S.w (x,i)
  err : ∀ i ∈ S.I, ∀ j ∈ S.part true (G.g i), 0 ≤ e i j ∧ e i j ≤ K^2
  excess : ∀ i ∈ S.I, ∑ j ∈ S.part true (G.g i), e i j ≤
    1/1000*((S.part true (G.g i)).card:ℝ)

def risk (b C K : ℝ) := Real.exp (-(b/(10000000*C*K^4)))

structure Budget (B d Q p K b C : ℝ) : Prop where
  pb : 0 < b
  pB : 0 < B
  pp : 0 < p
  k1 : 1 ≤ K
  c1 : 1 ≤ C
  short : 8*b ≤ p*B
  mean : 128*b^2*p*d*Q/B ≤ b/(400000*C*K^2)
  rare : 4*(2*B*d+1)^2*(2*B)*(4*B+1)*risk b C K ≤ 1

end
end ABSS.Label
