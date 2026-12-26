import Conjectures.CillerueloQuasiSidon.Options
import Mathlib.Tactic

/-!
# Digits of an options position

The facts about the digit `optDigit q λ a x` of a progression option that a stage with an options
position needs for its choice digits `dg k i c` (`Stage.hdg`, `Stage.hdg_inj`): the digit is below
`q`, and it determines the parameter `x < R ≤ q` when `λ a ≠ 0` modulo the prime `q`. The
consolidation (`exists_consolidation`) then makes every old-new pair of digits decodable. The
stages that carry such a position, and their boundary, are not constructed here.
-/

namespace CillerueloQuasiSidon

lemma optDigit_lt (q : ℕ) [NeZero q] (lam : ZMod q) (a x : ℕ) : optDigit q lam a x < q :=
  ZMod.val_lt _

lemma optDigit_inj (q : ℕ) [hq : Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0) {a : ℕ}
    (ha : (a : ZMod q) ≠ 0) {R : ℕ} (hR : R ≤ q) {x x' : ℕ} (hx : x < R) (hx' : x' < R)
    (h : optDigit q lam a x = optDigit q lam a x') : x = x' := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have h1 : lam * a * (x : ZMod q) = lam * a * (x' : ZMod q) := by
    have := congrArg (fun m : ℕ => (m : ZMod q)) h
    simpa [optDigit] using this
  have h2 : (x : ZMod q) = (x' : ZMod q) := mul_left_cancel₀ (mul_ne_zero hlam ha) h1
  have h3 := (ZMod.natCast_eq_natCast_iff' x x' q).1 h2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

end CillerueloQuasiSidon
