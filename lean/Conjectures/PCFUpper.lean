import Conjectures.PCFDefs

namespace PCF
open Real
noncomputable section

def perCost (a ε : ℝ) (R Q s : ℕ) :=
  (R:ℝ)*exp (-((ε/(100*R))^2/16)*s) + 2*Q*R*exp (-((ε/(100*R))^2/16)*s) +
    (2*Q*R*exp (-((ε/(100*R))^2/16)*s) + exp (-(s:ℝ)/10000000) +
      exp (-(s:ℝ)/10000000) + (s:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10))

end
end PCF
