import Conjectures.ABSSNearGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ABSS
open Real Filter
noncomputable section

structure Regime (B d Q p K H θ τ γ t r : ℝ) : Prop where
  pb : 0 < B
  pd : 0 < d
  pq : 0 < Q
  pp : 0 < p
  pu : p ≤ 1
  pm : 0 < p*B/2
  ht : 0 < θ
  kh : 1 ≤ log K
  k1 : 1 < K
  h1 : 1 ≤ H
  r0 : 0 ≤ 16*K/(p*B/2)
  cap : 16*K ≤ (p*B/2)*(16*K/(p*B/2))
  tiny : θ*H ≤ 1/100
  upper : d*Q*(16*K/(p*B/2)) ≤ H
  narrow : (1+d+Q)*(16*K/(p*B/2)) ≤ θ
  b1 : 1 ≤ B
  d1 : 1 ≤ d
  q1 : 1 ≤ Q
  τ0 : 0 ≤ τ
  γ0 : 0 ≤ γ
  t0 : 0 ≤ t
  wideB : 1 ≤ τ*B
  wideD : 1 ≤ τ*d
  wideQ : 1 ≤ τ*Q
  bound : t*τ*K^2 ≤ 1
  prob : 2*t*τ*K^4 ≤ γ
  rej : 32*θ^2*(H+1) ≤ γ
  trial : 2*exp (-(t*γ)/2) ≤ r
  group : 8*(exp (-(θ*(2*B))/4) + exp (-(γ*(2*B))/64)) ≤ r
  row : 8*(exp (-(θ*d)/4) + exp (-(γ*d)/64)) ≤ r
  col : 8*(exp (-(θ*Q)/4) + exp (-(γ*Q)/64)) ≤ r
  budget : 4*((1+2*B*d)^6+1)*Round.groupRisk B d r ≤ 1
  wide : 4*(d+Q+1) ≤ τ*B
  sd : 8 ≤ τ*d
  sq : 8 ≤ τ*Q
  square : (θ*H)^2 ≤ γ
  slack : 256*d*Q ≤ B*log K/1000
  overlap : 2*θ*H ≤ γ*d^(0.25:ℝ)

end
end ABSS
