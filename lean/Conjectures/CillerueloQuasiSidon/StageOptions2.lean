import Conjectures.CillerueloQuasiSidon.StageOptPos
import Conjectures.CillerueloQuasiSidon.OptionPairs
import Mathlib.Tactic

/-!
# A stage with a consolidation position

`Stage.addOptions` appends to a stage with three lower positions a position of radix `2 q` whose
choices `x < R` have the digits `optDigit q λ (a i) x` for label `i` (positions.md, "A position for
the retired coordinates"). The conditions of `Stage.addOptPos` on the digits are discharged:
`optDigit_lt` and `optDigit_inj` give the digit bound and the injectivity, and `option_hinc` gives
the proportion `η = (2R)^2 / n` of labels whose options cannot be decoded against a given one,
when the multipliers `a i` are distinct units modulo `q`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- **A stage with an options position.** See the module docstring. -/
noncomputable def addOptions (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 2) (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ)
    (hR : R ≤ q) (hRpos : 0 < R) (a : ℕ → ℕ) (hunit : ∀ j < s.n, (a j : ZMod q) ≠ 0)
    (hinj : ∀ i < s.n, ∀ j < s.n, (a i : ZMod q) = (a j : ZMod q) → i = j)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (2 * q) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (2 * q)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * R))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * R ≤ Cv * 2 ^ s.h) : Stage :=
  have : NeZero q := ⟨hq.out.ne_zero⟩
  s.addOptPos hT hL hA hS R (2 * q) hRpos (by have := hq.out.pos; omega)
    ((2 * R) ^ 2 / s.n) (by positivity) (fun i c => optDigit q lam (a i) c)
    (fun i _ c _ => by have := optDigit_lt q lam (a i) c; omega)
    (fun i hi c₁ hc₁ c₂ hc₂ h => optDigit_inj q hlam (hunit i hi) hR hc₁ hc₂ h)
    (option_hinc q hlam R s.n hR (by have := s.hn; omega) a hunit hinj)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

end Stage

end CillerueloQuasiSidon
