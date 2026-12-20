import Conjectures.PCFDefs

/-! Numerical conditions for a common schedule in the list-coloring process. -/

namespace PCF

open Real

structure Scale (a α ε : ℝ) (R q m r J : ℕ) : Prop where
  apos : 0 < a
  asmall : a ≤ 1/100
  tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000
  alpha : α ≤ a^2/32
  pos : 0 < ε
  small : ε ≤ α
  mesh : 1/(R:ℝ) ≤ ε^4
  early : 8 ≤ ε^2*J
  rpos : 0 < R
  qr : q ≤ r
  mr : m ≤ r
  rR : r ≤ R
  q_time : 1-(q:ℝ)/R = 1/10000
  m_time : 1-(m:ℝ)/R = α^3/1000
  r_time : 1-(r:ℝ)/R = ε
  blocks_end : 30*ε ≤ exp ((1+10*α)*(log ε - log (1/10000))) * (1/20)
  flex_end : 30*ε ≤ exp ((998/1000)*(log ε - log (α^3/1000))) *
    (exp ((1+10*α)*(log (α^3/1000) - log 1)) * (α/4))

end PCF
