import Conjectures.ZanelloGorensteinInterval.Numerics
import Conjectures.GorensteinFourSI.Defs

/-!
# Gorenstein Hilbert functions and the transferred vectors

A standard graded algebra over a field `K` is a quotient of a polynomial ring in finitely many
variables by a homogeneous ideal. `GorensteinFourSI.IsGorenstein I d` says that the quotient by `I`
is Artinian and that the elements annihilated by all variables form its graded piece of degree `d`,
which has dimension one. `ZanelloLevelInterval.IsLevelHilbert` is the corresponding definition for
level algebras of any type.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial
open ZanelloLevelInterval (hilbertFunction)
open GorensteinFourSI (IsGorenstein)

/-- `h` is the Hilbert function of a standard graded Artinian Gorenstein algebra of socle degree `d`
over `K`. -/
def IsGorensteinHilbert (K : Type*) [Field K] (d : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)), IsGorenstein I d ∧ ∀ j, hilbertFunction I j = h j

/-- The finite vector `v` is the Hilbert function of a standard graded Artinian Gorenstein algebra
whose socle degree is the position of the last entry of `v`. -/
def IsGorensteinVector (K : Type*) [Field K] (v : List ℕ) : Prop :=
  IsGorensteinHilbert K (v.length - 1) fun j => v.getD j 0

/-- The numbers `C_0, …, C_{d-1}` and `C_d = 0`. They are the dimensions of the coefficient ring for
`c = d - e - 3`. -/
def coeffEntry (r t e d l : ℕ) : ℕ := if l < d then coeffDim r t (d - e - 3) l else 0

/-- The vector `a`: a copy of `v_0, …, v_e` that starts in degree three and its reflection. In a
degree that belongs to both copies the two entries are added. -/
def copies (e d : ℕ) (v : ℕ → ℕ) (l : ℕ) : ℕ :=
  (if 3 ≤ l ∧ l ≤ e + 3 then v (l - 3) else 0) +
    if 3 ≤ d - l ∧ d - l ≤ e + 3 then v (d - l - 3) else 0

/-- **The vector (3)**, `h_l = C_l + C_{d-l} + a_l` for `0 ≤ l ≤ d`, extended by zero. -/
def transferVec (r t e d : ℕ) (v : ℕ → ℕ) (l : ℕ) : ℕ :=
  if l ≤ d then coeffEntry r t e d l + coeffEntry r t e d (d - l) + copies e d v l else 0

end ZanelloGorensteinInterval
