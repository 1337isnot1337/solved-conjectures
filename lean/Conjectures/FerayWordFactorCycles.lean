import Conjectures.FerayWordCycleFixedSubsets

/-! Cycle counts of the two factors in Féray’s original permutation word. -/

namespace FerayConjugatePowerWord.Cycles

/-- In a cycle of `g`, the even and odd powers of any member cover the cycle. -/
private theorem square_cycle_cases {n : ℕ} {g : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : g.SameCycle x y) :
    (g ^ 2).SameCycle x y ∨ (g ^ 2).SameCycle (g x) y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  by_cases he : k % 2 = 0
  · left
    refine ⟨(k / 2 : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, show 2 * (k / 2) = k by omega, hk]
  · right
    refine ⟨(k / 2 : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, ← Equiv.Perm.mul_apply, ← pow_succ,
      show 2 * (k / 2) + 1 = k by omega, hk]

/-- Each cycle has at most two cycles after squaring, including cycles of length one. -/
theorem cycleCount_square_le {n : ℕ} (g : Equiv.Perm (Fin n)) :
    cycleCount (g ^ 2) ≤ 2 * cycleCount g := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid g)
  let D := Quotient (Equiv.Perm.SameCycle.setoid (g ^ 2))
  let cover : Bool × C → D := fun (b, c) =>
    Quotient.mk _ (if b then g c.out else c.out)
  have onto : Function.Surjective cover := by
    intro d
    induction d using Quotient.inductionOn with
    | h x =>
      let c : C := Quotient.mk _ x
      have hx : g.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
      obtain hs | hs := square_cycle_cases hx
      · exact ⟨(false, c), Quotient.sound hs⟩
      · exact ⟨(true, c), Quotient.sound hs⟩
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  simpa only [Nat.card_prod, hbool, cycleCount, C, D] using Nat.card_le_card_of_surjective cover onto

/-- Conjugation carries each cycle bijectively to a cycle of the conjugate. -/
theorem cycleCount_conjugate {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    cycleCount (h⁻¹ * g * h) = cycleCount g := by
  apply Nat.card_congr
  refine Quotient.congr h fun x y => ?_
  change (h⁻¹ * g * h).SameCycle x y ↔ g.SameCycle (h x) (h y)
  simpa only [inv_inv] using
    (Equiv.Perm.sameCycle_conj (g := h⁻¹) (f := g) (x := x) (y := y))

/-- The two ordered factors have at most twice, and exactly, the cycle count of `σ * τ`. -/
theorem word_factor_cycleCounts {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    cycleCount ((σ * τ) ^ 2) ≤ 2 * cycleCount (σ * τ) ∧
      cycleCount (τ⁻¹ * (σ * τ) * τ) = cycleCount (σ * τ) :=
  ⟨cycleCount_square_le (σ * τ), cycleCount_conjugate (σ * τ) τ⟩

end FerayConjugatePowerWord.Cycles
