import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# The options radix of a consolidated position

A `ReadyStageOpt` stage of the generation with label prime `L`, plane prime `P` and options prime
`q'` has the lower modulus `16 * L ^ 2 * P ^ 2 * (2 * q')` (`optRad`). The last stage of
`exists_same_path_opt` (`LeaveLayoutOpt`) has the lower modulus
`16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * (2 * q)`, and every boundary of the construction
(`Stage.crs_inj_key`, `hUeq`) needs the two lower moduli to be equal, because a value is
`U₂ * (…) + lower`. `no_ready_after_leave` shows that these moduli are never equal: the consolidated
position has the radix `4 p² * 4 Q² * 2 q` of the three old ones, which is not twice a prime. A
consolidation into a stage of the next generation therefore needs an options position of a general
radix `Rd ≥ 2 q'` (with `2 q' ≤ Rd`), not `2 q'`.
-/

namespace CillerueloQuasiSidon

/-- The consolidated radix `4 p² * 4 Q² * 2 q` is not twice a prime. -/
theorem no_ready_after_leave {p Q q q' : ℕ} (hp : p.Prime) (hQ : 0 < Q) (hq : 0 < q)
    (hq' : q'.Prime) : 2 * q' ≠ 4 * p ^ 2 * (4 * Q ^ 2) * (2 * q) := by
  intro h
  have h1 : q' = 16 * p ^ 2 * Q ^ 2 * q := by
    have : 2 * q' = 2 * (16 * p ^ 2 * Q ^ 2 * q) := by rw [h]; ring
    omega
  have hdvd : p ∣ q' := by rw [h1]; exact ⟨16 * p * Q ^ 2 * q, by ring⟩
  have hp2 := hp.two_le
  rcases (Nat.dvd_prime hq').1 hdvd with e | e
  · omega
  · have hpos : 0 < p * Q ^ 2 * q := by positivity
    have : q' = p * (16 * p * Q ^ 2 * q) := by rw [h1]; ring
    have h4 : 0 < p * Q ^ 2 * q := hpos
    nlinarith

/-- The lower moduli of the last stage of a generation and of a `ReadyStageOpt` stage with the
same label and plane primes differ. -/
theorem no_ready_after_leave_modulus {p P Q L q q' : ℕ} (hp : p.Prime) (hP : 0 < P) (hL : 0 < L)
    (hQ : 0 < Q) (hq : 0 < q) (hq' : q'.Prime) :
    16 * L ^ 2 * P ^ 2 * (2 * q') ≠ 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * (2 * q) := by
  intro h
  refine no_ready_after_leave (Q := Q) hp hQ hq hq' ?_
  have hpos : 0 < 16 * L ^ 2 * P ^ 2 := by positivity
  have : 16 * L ^ 2 * P ^ 2 * (2 * q') =
      16 * L ^ 2 * P ^ 2 * (4 * p ^ 2 * (4 * Q ^ 2) * (2 * q)) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

end CillerueloQuasiSidon
