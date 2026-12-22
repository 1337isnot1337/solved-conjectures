import Conjectures.ErdosMinimumOverlapMoments.MixtureData

/-!
# Integer checks for the two-prefix test

For each listed profile and each direction interval, `branchCheck` is the certificate inequality
with cleared denominators.  Correlations at all lags are packed into one product of natural numbers.
The kernel evaluates the checks with `decide +kernel`; `Mixtures.lean` proves that they are sound.
-/

set_option autoImplicit false
set_option Elab.async false

namespace ErdosMinimumOverlapMoments

/-- Spin numerators of the first 96 cells. -/
def Atom.half (A : Atom) : List Int := A.runs.flatMap fun r => List.replicate r.2 r.1

/-- Spin numerators of all 192 cells. -/
def Atom.full (A : Atom) : List Int := A.half ++ A.half.reverse

/-- Spin numerators, with the two colors exchanged when `s = true`. -/
def Atom.spins (A : Atom) (s : Bool) : List Int :=
  if s then A.full.map fun x => -x else A.full

/-- Kronecker substitution. -/
def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + B * pack B l

/-- The packing base. -/
def packBase : Nat := 2 ^ 288

/-- Twice the first-color heights, over the common denominator. -/
def heightsA (D : Nat) (L : List Int) : List Nat := L.map fun x => ((D : Int) + x).toNat

/-- Twice the second-color heights, over the common denominator. -/
def heightsB (D : Nat) (L : List Int) : List Nat := L.map fun x => ((D : Int) - x).toNat

/-- The packed product of the first-color heights and the reversed second-color heights. -/
def packedProduct (D : Nat) (L : List Int) : Nat :=
  pack packBase (heightsA D L) * pack packBase (heightsB D L).reverse

/-- `∑ λ_i (R_i + 4 R_{i+1} + R_{i+2})`, read off as the digit 191 of a packed product. -/
def multDot (P : Nat) (l : List Nat) : Nat :=
  P * (pack packBase l * pack packBase [1, 4, 1]) / packBase ^ 191 % packBase

/-- Positivity of `a s² + b s + c` on `[k, k+1]`, for `a ≥ 0`. -/
def quadPos (a b c k : Int) : Bool :=
  decide (b * b < 4 * a * c) ||
  (decide (0 ≤ 2 * a * k + b) && decide (0 < a * k * k + b * k + c)) ||
  (decide (2 * a * (k + 1) + b ≤ 0) && decide (0 < a * (k + 1) * (k + 1) + b * (k + 1) + c))

/-- The branch inequality with cleared denominators.  Here `p₁ + (1-u) z₁` and `p₂ + (1-u) z₂` are
the prefix masses, scaled by the common denominator `D`. -/
def branchCheck (D P : Nat) (p₁ z₁ p₂ z₂ : Int) (b : Branch) : Bool :=
  let σ : Int := if b.sign then 1 else -1
  let α₀ := σ * p₂
  let α₁ := p₁ - σ * p₂
  let β₀ := σ * z₂
  let β₁ := z₁ - σ * z₂
  let e : Int := 125 * (multDot P b.mult : Int) - (110016 * b.mult.sum + 25952256) * D * D
  quadPos (98304000 * (3 * α₁ * α₁ + 3 * α₁ * β₁ + β₁ * β₁))
    (98304000 * (6 * α₀ * α₁ + 3 * (α₀ * β₁ + α₁ * β₀) + 2 * β₀ * β₁) * 2 ^ b.d)
    ((98304000 * (3 * α₀ * α₀ + 3 * α₀ * β₀ + β₀ * β₀) + e) * 4 ^ b.d) b.k

/-- A bound for the total multiplier of a branch. -/
def maxMult : Nat := 2 ^ 20

/-- All finite checks for one profile and one color orientation. -/
def orientedCheck (D : Nat) (L : List Int) : Bool :=
  decide (0 < D) && decide (384 * D * (384 * D) * (6 * maxMult) < packBase) && decide (L.length = 192) &&
  L.all (fun x => decide (-(D : Int) ≤ x) && decide (x ≤ D)) &&
  coverBranches.all (fun b => decide (b.mult.sum ≤ maxMult ∧ b.mult.length ≤ 150)) &&
  coverBranches.all (branchCheck D (packedProduct D L) (L.take 32).sum (L.getD 32 0)
    (L.take 65).sum (L.getD 65 0))

/-- Both orientations of one profile. -/
def atomCheck (A : Atom) : Bool :=
  orientedCheck A.den (A.spins false) && orientedCheck A.den (A.spins true)

/-! ## The listed profiles -/

theorem atomsCeiling0_check : atomsCeiling0.all atomCheck = true := by decide +kernel

theorem atomsCeiling1_check : atomsCeiling1.all atomCheck = true := by decide +kernel

theorem atomsCeiling2_check : atomsCeiling2.all atomCheck = true := by decide +kernel

theorem atomsCeiling3_check : atomsCeiling3.all atomCheck = true := by decide +kernel

theorem atomsCeiling4_check : atomsCeiling4.all atomCheck = true := by decide +kernel

theorem atomsThree0_check : atomsThree0.all atomCheck = true := by decide +kernel

theorem atomsThree1_check : atomsThree1.all atomCheck = true := by decide +kernel

theorem atomsThree2_check : atomsThree2.all atomCheck = true := by decide +kernel

theorem atomsThree3_check : atomsThree3.all atomCheck = true := by decide +kernel

theorem atomsThree4_check : atomsThree4.all atomCheck = true := by decide +kernel

theorem atomsFour0_check : atomsFour0.all atomCheck = true := by decide +kernel

theorem atomsFour1_check : atomsFour1.all atomCheck = true := by decide +kernel

theorem atomsFour2_check : atomsFour2.all atomCheck = true := by decide +kernel

theorem atomsFour3_check : atomsFour3.all atomCheck = true := by decide +kernel

theorem atomsFour4_check : atomsFour4.all atomCheck = true := by decide +kernel

/-- Every listed profile passes the finite checks in both color orientations. -/
theorem atoms_checked : ∀ A ∈ atoms, atomCheck A = true := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := List.mem_flatten.1 hA
  simp only [atomBlocks, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.1 atomsCeiling0_check A hAB
  · exact List.all_eq_true.1 atomsCeiling1_check A hAB
  · exact List.all_eq_true.1 atomsCeiling2_check A hAB
  · exact List.all_eq_true.1 atomsCeiling3_check A hAB
  · exact List.all_eq_true.1 atomsCeiling4_check A hAB
  · exact List.all_eq_true.1 atomsThree0_check A hAB
  · exact List.all_eq_true.1 atomsThree1_check A hAB
  · exact List.all_eq_true.1 atomsThree2_check A hAB
  · exact List.all_eq_true.1 atomsThree3_check A hAB
  · exact List.all_eq_true.1 atomsThree4_check A hAB
  · exact List.all_eq_true.1 atomsFour0_check A hAB
  · exact List.all_eq_true.1 atomsFour1_check A hAB
  · exact List.all_eq_true.1 atomsFour2_check A hAB
  · exact List.all_eq_true.1 atomsFour3_check A hAB
  · exact List.all_eq_true.1 atomsFour4_check A hAB

/-- There are 262 listed profiles. -/
theorem atoms_length : atoms.length = 262 := by decide +kernel

end ErdosMinimumOverlapMoments
