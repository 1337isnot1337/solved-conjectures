import Conjectures.ThinSubsetsAlephOne.Set
import Mathlib.GroupTheory.Perm.Fin

/-!
# Thin subsets of groups of cardinality `ℵ₁`: the exact form of (3.1)

The main argument needs the statement (3.1) of the written proof only up to finitely many points,
which is `quotient_finite`. This file proves (3.1) as it is written.
-/

open Set

namespace ThinSubsetsAlephOne

/-- (3.1) for `w = a η`. Exchanging the two points gives the case of the inverse. -/
theorem claim_3_1_a {η ζ ξ : Omega1} {i j : ℕ} (h : pw ζ j = fa η * pw ξ i) :
    ζ = ξ ∧ ξ = η ∧ j = i + 1 ∧ Even i := by
  classical
  have hp : ∀ g, ex g (pw ζ j) = ex g (fa η) + ex g (pw ξ i) := by
    intro g; rw [h, ex_mul]
  have h1 : ζ = ξ := by
    have := hp (.p ζ)
    simp only [ex_p_pw, ex_of, ite_true, reduceCtorEq, ite_false, zero_add] at this
    by_contra h2
    simp [Ne.symm h2] at this
  subst h1
  have h2 : ζ = η := by
    have := hp (.a η)
    simp only [ex_a_pw, ex_of, ite_true] at this
    by_contra h2
    simp [h2] at this
  subst h2
  have h3 := hp (.a ζ)
  have h4 := hp (.h (i / 2))
  have h5 := hp (.h (j / 2))
  simp only [ex_a_pw, ex_h_pw, ex_of, ite_true, reduceCtorEq, ite_false, zero_add] at h3 h4 h5
  have h6 : i / 2 = j / 2 := by split_ifs at h4 h5 <;> omega
  exact ⟨rfl, rfl, by omega, Nat.even_iff.mpr (by omega)⟩

/-- (3.1) for `w = h k`. Exchanging the two points gives the case of the inverse. -/
theorem claim_3_1_h {k : ℕ} {ζ ξ : Omega1} {i j : ℕ} (h : pw ζ j = fh k * pw ξ i) :
    ζ = ξ ∧ j = i + 1 ∧ i = 2 * k + 1 := by
  classical
  have hp : ∀ g, ex g (pw ζ j) = ex g (fh k) + ex g (pw ξ i) := by
    intro g; rw [h, ex_mul]
  have h1 : ζ = ξ := by
    have := hp (.p ζ)
    simp only [ex_p_pw, ex_of, ite_true, reduceCtorEq, ite_false, zero_add] at this
    by_contra h2
    simp [Ne.symm h2] at this
  subst h1
  have h3 := hp (.a ζ)
  have h4 := hp (.h (i / 2))
  have h5 := hp (.h k)
  have h6 := hp (.h (k + 1))
  simp only [ex_a_pw, ex_h_pw, ex_of, ite_true, reduceCtorEq, ite_false, zero_add,
    Gen.h.injEq] at h3 h4 h5 h6
  have h7 : i / 2 = k ∧ j / 2 = k + 1 := by split_ifs at h4 h5 h6 <;> omega
  exact ⟨rfl, by omega, by omega⟩

/-- A transposition; it does not commute with `sy`. -/
def sx : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- A transposition; it does not commute with `sx`. -/
def sy : Equiv.Perm (Fin 3) := Equiv.swap 0 2

open Classical in
/-- The homomorphism with `h k ↦ sx`, `p ζ ↦ sy` that sends the other generators to `1`. -/
noncomputable def psi (k : ℕ) (ζ : Omega1) : F →* Equiv.Perm (Fin 3) := FreeGroup.lift fun
  | .h l => if l = k then sx else 1
  | .p ξ => if ξ = ζ then sy else 1
  | _ => 1

open Classical in
theorem psi_pw (k : ℕ) (ζ ξ : Omega1) (i : ℕ) : psi k ζ (pw ξ i) =
    (if k < i / 2 then sx else 1) * (if ξ = ζ then sy else 1) := by
  induction i with
  | zero => simp [pw, psi]
  | succ i ih =>
    rw [pw, map_mul, ih, ← mul_assoc]
    congr 1
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1) / 2 = m := by omega
      simp [step_even, psi, h1]
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [step_odd, psi, FreeGroup.lift_apply_of, h1, h2]
      split_ifs <;> first | omega | simp

/-- The homomorphism with `a ξ ↦ sx` for all `ξ` and `h m ↦ sy` that sends the other generators
to `1`. -/
noncomputable def chi (m : ℕ) : F →* Equiv.Perm (Fin 3) := FreeGroup.lift fun
  | .a _ => sx
  | .h l => if l = m then sy else 1
  | _ => 1

theorem chi_pw_low (m : ℕ) (ξ : Omega1) (k : ℕ) (hk : k ≤ m) :
    chi m (pw ξ (2 * k)) = sx ^ k := by
  induction k with
  | zero => simp [pw, chi]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pw_even, pw_odd, map_mul, map_mul, ih (by omega)]
    simp [chi, show k ≠ m by omega, pow_succ']

theorem chi_pw_high (m : ℕ) (ξ : Omega1) (r : ℕ) :
    chi m (pw ξ (2 * (m + 1 + r))) = sx ^ r * sy * sx ^ (m + 1) := by
  induction r with
  | zero =>
    rw [show 2 * (m + 1 + 0) = 2 * m + 2 by ring, pw_even, pw_odd, map_mul, map_mul,
      chi_pw_low m ξ m le_rfl]
    simp [chi, pow_succ']
  | succ r ih =>
    rw [show 2 * (m + 1 + (r + 1)) = 2 * (m + 1 + r) + 2 by ring, pw_even, pw_odd, map_mul,
      map_mul, ih]
    simp [chi, pow_succ', mul_assoc, show m + 1 + r ≠ m by omega]

/-- The part of a path between two different even heights does not commute with `a ξ`. -/
theorem not_commute (ξ : Omega1) {m K : ℕ} (h : m < K) :
    ¬ Commute (fa ξ) (pw ξ (2 * K) * (pw ξ (2 * m))⁻¹) := by
  intro hc
  obtain ⟨r, rfl⟩ : ∃ r, K = m + 1 + r := ⟨K - (m + 1), by omega⟩
  have h1 := hc.map (chi m)
  rw [map_mul, map_inv, chi_pw_high, chi_pw_low m ξ m le_rfl, pow_succ', ← mul_assoc,
    mul_inv_cancel_right, show chi m (fa ξ) = sx by simp [chi]] at h1
  have h2 : Commute sx sy := by
    have h3 := ((Commute.refl sx).pow_right r).inv_right.mul_right
      (h1.mul_right (Commute.refl sx).inv_right)
    simpa [mul_assoc] using h3
  exact absurd h2.eq (by decide)

/-- (3.1) for the quotients that are not letters: such a quotient determines both points. -/
theorem claim_3_1 {w : F} (hw : w ≠ 1) (ha : ∀ ξ, w ≠ fa ξ ∧ w ≠ (fa ξ)⁻¹)
    (hh : ∀ k, w ≠ fh k ∧ w ≠ (fh k)⁻¹) {ζ ξ ζ' ξ' : Omega1} {j i j' i' : ℕ}
    (h : w = pw ζ j * (pw ξ i)⁻¹) (h' : w = pw ζ' j' * (pw ξ' i')⁻¹) :
    ζ = ζ' ∧ j = j' ∧ ξ = ξ' ∧ i = i' := by
  classical
  have hp : ∀ g, ex g (pw ζ j) - ex g (pw ξ i) = ex g (pw ζ' j') - ex g (pw ξ' i') := by
    intro g
    have := congrArg (ex g) (h.symm.trans h')
    simpa [sub_eq_add_neg] using this
  -- a quotient of neighbours is a letter
  have hadj : ∀ {ζ ξ : Omega1} {j i : ℕ}, w = pw ζ j * (pw ξ i)⁻¹ → ζ = ξ →
      i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1 := by
    rintro ζ ξ j i h rfl
    have h1 : pw ζ j = w * pw ζ i := by rw [h]; simp
    have h2 : ¬ (j = i + 1 ∨ i = j + 1) := by
      intro h2
      rcases quotient_of_adjacent h1 h2 with h3 | ⟨-, h3⟩
      · unfold aLetter at h3
        split_ifs at h3
        exacts [(ha _).1 h3, (ha _).2 h3]
      · unfold hLetter at h3
        split_ifs at h3
        exacts [(hh _).2 h3, (hh _).1 h3]
    exact ⟨by rintro rfl; exact hw (by simpa using h), by tauto, by tauto⟩
  by_cases h0 : ζ = ξ
  · subst h0
    have h1 : ζ' = ξ' := by
      have := hp (.p ζ')
      simp only [ex_p_pw, ite_true, sub_self] at this
      by_contra h2
      simp [Ne.symm h2] at this
    subst h1
    obtain ⟨n1, n2, n3⟩ := hadj h rfl
    obtain ⟨m1, m2, m3⟩ := hadj h' rfl
    have h1 : ζ = ζ' := by
      by_contra h2
      have := hp (.a ζ)
      simp only [ex_a_pw, ite_true, ite_eq_right (Ne.symm h2)] at this
      omega
    subst h1
    have e0 := hp (.a ζ)
    simp only [ex_a_pw, ite_true] at e0
    have hfl : i / 2 = i' / 2 ∧ j / 2 = j' / 2 := by
      have e1 := hp (.h (i / 2))
      have e2 := hp (.h (j / 2))
      have e3 := hp (.h (i' / 2))
      have e4 := hp (.h (j' / 2))
      have e5 := hp (.h (i / 2 - 1))
      have e6 := hp (.h (j / 2 - 1))
      have e7 := hp (.h (i' / 2 - 1))
      have e8 := hp (.h (j' / 2 - 1))
      simp only [ex_h_pw] at e1 e2 e3 e4 e5 e6 e7 e8
      clear hp hadj
      omega
    have hii : i = i' := by
      by_contra hne
      -- the two quotients are conjugate by `a ζ`
      have key : ∀ m K : ℕ, m ≠ K → w = pw ζ (2 * K) * (pw ζ (2 * m))⁻¹ →
          w = pw ζ (2 * K + 1) * (pw ζ (2 * m + 1))⁻¹ → False := by
        intro m K hmK e1 e2
        have hc : Commute (fa ζ) w := by
          rw [pw_odd, pw_odd, mul_inv_rev, ← mul_assoc, mul_assoc (fa ζ), ← e1] at e2
          exact (eq_mul_inv_iff_mul_eq.mp e2).symm
        rcases lt_or_gt_of_ne hmK with h2 | h2
        · exact not_commute ζ h2 (e1 ▸ hc)
        · refine not_commute ζ h2 ?_
          have := hc.inv_right
          rwa [e1, mul_inv_rev, inv_inv] at this
      have hmK : i / 2 ≠ j / 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · refine key (i / 2) (j / 2) hmK ?_ ?_
        · rw [show 2 * (j / 2) = j by omega, show 2 * (i / 2) = i by omega]; exact h
        · rw [show 2 * (j / 2) + 1 = j' by omega, show 2 * (i / 2) + 1 = i' by omega]; exact h'
      · refine key (i / 2) (j / 2) hmK ?_ ?_
        · rw [show 2 * (j / 2) = j' by omega, show 2 * (i / 2) = i' by omega]; exact h'
        · rw [show 2 * (j / 2) + 1 = j by omega, show 2 * (i / 2) + 1 = i by omega]; exact h
    exact ⟨rfl, by omega, rfl, hii⟩
  · have h1 : ζ' = ζ := by
      have := hp (.p ζ)
      simp only [ex_p_pw, ite_true, ite_eq_right (Ne.symm h0)] at this
      by_contra h2
      rw [ite_eq_right h2] at this
      split_ifs at this <;> omega
    subst h1
    have h1 : ξ' = ξ := by
      have := hp (.p ξ)
      simp only [ex_p_pw, ite_true, ite_eq_right h0] at this
      by_contra h2
      rw [ite_eq_right h2] at this
      omega
    subst h1
    have e1 := hp (.a ζ')
    have e2 := hp (.a ξ')
    simp only [ex_a_pw, ite_true, ite_eq_right h0, ite_eq_right (Ne.symm h0)] at e1 e2
    have key : ∀ k, (k < j / 2 ↔ k < j' / 2) ∧ (k < i / 2 ↔ k < i' / 2) := by
      intro k
      have h2 := congrArg (psi k ζ') (h.symm.trans h')
      simp only [map_mul, map_inv, psi_pw, ite_true, ite_eq_right (Ne.symm h0)] at h2
      split_ifs at h2 <;> tauto
    have k1 := key (j / 2)
    have k2 := key (j' / 2)
    have k3 := key (i / 2)
    have k4 := key (i' / 2)
    exact ⟨rfl, by omega, rfl, by omega⟩

end ThinSubsetsAlephOne
