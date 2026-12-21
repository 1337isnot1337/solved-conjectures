module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/SlopeQR.lean
-- Import paths adapted for the shared package.

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The auxiliary modulus for split radicals and the distinguished odd primes. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace Erdos66.Slope
variable {p : ℕ} [Fact p.Prime]

theorem reciprocal {r : ℕ} [Fact r.Prime] (h8 : p ≡ 1 [MOD 8]) (hr : r ≠ 2) :
    quadraticChar (ZMod p) (r : ZMod p) = quadraticChar (ZMod r) (p : ZMod r) := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  simpa only [legendreSym, Int.cast_natCast] using
    (legendreSym.quadratic_reciprocity_one_mod_four h4 hr).symm

theorem character_one (h8 : p ≡ 1 [MOD 8]) {n : ℕ} (hn : 0 < n)
    (he : p ≡ 1 [MOD n]) : quadraticChar (ZMod p) (n : ZMod p) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one, map_one]
    by_cases hp : n.Prime
    · by_cases he' : n = 2
      · subst n
        have h8' : p % 8 = 1 := h8
        have hp2 := (Fact.out : p.Prime).two_le
        have h2 : (2 : ZMod p) ≠ 0 := by
          have h : ¬ p ∣ 2 := fun h ↦ by
            have := Nat.le_of_dvd (by decide : 0 < 2) h
            omega
          simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
        rw [Nat.cast_ofNat, quadraticChar_one_iff_isSquare h2]
        exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl h8')
      · have : Fact n.Prime := ⟨hp⟩
        rw [reciprocal h8 he', (ZMod.natCast_eq_natCast_iff _ _ _).mpr he, Nat.cast_one, map_one]
    · obtain ⟨a,b,ha,hb,heq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
      subst n
      have ha' := Nat.pos_of_mul_pos_right hn
      have hb' := Nat.pos_of_mul_pos_left hn
      rw [Nat.cast_mul, map_mul, ih a ha (by positivity) (he.of_dvd (dvd_mul_right _ _)),
        ih b hb (by positivity) (he.of_dvd (dvd_mul_left _ _)), mul_one]

theorem split_of_progression (n : ℕ) (h : p ≡ 1 [MOD 8*n]) (hn : 0 < n) :
    IsSquare (n : ZMod p) := by
  have hχ := character_one (h.of_dvd (dvd_mul_right _ _)) hn (h.of_dvd (dvd_mul_left _ _))
  by_cases hz : (n : ZMod p) = 0
  · rw [hz]
    exact IsSquare.zero
  exact (quadraticChar_one_iff_isSquare hz).mp hχ

omit [Fact p.Prime] in
theorem choose_symbol (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    ∃ a : ℕ, a.Coprime p ∧ ∀ [Fact p.Prime], quadraticChar (ZMod p) (a : ZMod p) = ε := by
  have : Fact p.Prime := ⟨hp⟩
  rcases he with rfl | rfl
  · exact ⟨1,Nat.coprime_one_left _, by intro; rw [Nat.cast_one, map_one]⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hc
  refine ⟨(a : ZMod p).val, (ZMod.isUnit_iff_coprime _ _).mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact a.isUnit
  · intro
    rwa [ZMod.natCast_zmod_val]

end Erdos66.Slope
