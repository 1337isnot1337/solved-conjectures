import Conjectures.GrinshpanCore

namespace Grinshpan.Scalar
open Finset
noncomputable section

def rise (d j : ℕ) := (j+1).ascFactorial d / d.factorial

theorem rise_eq (d j : ℕ) : rise d j = (d+j).choose j := by
  rw [rise,← Nat.choose_symm_add,add_comm d j,Nat.choose_eq_asc_factorial_div_factorial]

def mass (a j : ℕ) :=
  if a = 0 then (if j = 0 then 1 else 0) else rise (2*a-1) j

theorem mass_eq {a : ℕ} (ha : 0 < a) (j : ℕ) : mass a j = (2*a+j-1).choose j := by
  rw [mass,ite_eq_right ha.ne',rise_eq,show 2*a-1+j=2*a+j-1 by omega]

def shifted (a j i : ℕ) := if i ≤ j then mass a (j-i) else 0

/-- First and second factorial moments of the count of a given part,
before dividing by the total weight. -/
def one (a j i : ℕ) := a * (i+1) * shifted (a-1) j i
def two (a j i : ℕ) := a * (a-1) * (i+1)^2 * shifted (a-2) j (2*i)

def variance (a j i : ℕ) : ℚ :=
  ((mass a j * (one a j i + two a j i) : ℕ) : ℚ) / (one a j i : ℚ)^2 - 1

def H (p j : ℕ) : ℚ := ((p * rise (2*p) j : ℕ) : ℚ) / (p+j:ℕ)
def h (p j : ℕ) : ℚ :=
  H p j - (if 1 ≤ j then 2 * H p (j-1) else 0) + (if 2 ≤ j then H p (j-2) else 0)

def W (p j : ℕ) : ℚ := ((p * mass (p-1) j : ℕ) : ℚ)
def d (p j : ℕ) : ℚ := (p+j:ℕ)
def e (p j : ℕ) : ℚ := (p-2+j:ℕ)
def q (p j : ℕ) : ℚ := 1 - W p j / (d p j * h p j)
def invGamma (p : ℕ) : ℚ := ((3*(2*p-1):ℕ):ℚ) / p

def test (p j : ℕ) : ℚ :=
  2 * e p j * h p j / (d p j + e p j)^2 *
    ((invGamma p + 2*variance (p-1) j 0 + 2*q p j) / W p j +
      (2*variance (p-1) (j+1) 1 + 2/q p (j+1)) / W p (j+1))

def check (p j : ℕ) (cap : ℚ) : Bool :=
  decide (0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ test p j ∧ test p j ≤ cap)

end
end Grinshpan.Scalar
