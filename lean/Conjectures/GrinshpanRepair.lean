import Conjectures.GrinshpanScalar

namespace Grinshpan.Scalar
open Finset
noncomputable section


def tailBound (p j : ℕ) : ℚ :=
  (j:ℚ)^2 / (3*(2*(p:ℚ)-3)*(2*j+2*(p:ℚ)-3))

def zeroBound (p j : ℕ) : ℚ :=
  if j = 0 then 0 else
    (2*(p:ℚ)-3)/(j+1)

def source (p : ℕ) : ℚ := if p = 3 then 5/2 else invGamma p

def left (j : ℕ) : ℚ := if j = 1 then 5/2 else 2
def right (j : ℕ) : ℚ := if j = 0 then 5/3 else 2

def testWith (p j : ℕ) (H Q : ℚ) : ℚ :=
  2 * d p j * e p j * H / (d p j + e p j)^2 *
    (((1 + tailBound p j / 3) * source p + left j * Q) / W p j +
      (zeroBound p j + right j * (1+ W p (j+1)/(e p j*H))) / W p (j+1))

def repaired (p j : ℕ) := testWith p j (h p j) (q p j)

def verify (p j : ℕ) (cap : ℚ) : Bool :=
  decide (0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ repaired p j ∧ repaired p j ≤ cap)

end
end Grinshpan.Scalar
