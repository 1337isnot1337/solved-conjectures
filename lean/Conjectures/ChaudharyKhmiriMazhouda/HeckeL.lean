import Conjectures.ChaudharyKhmiriMazhouda.Character
import Conjectures.ChaudharyKhmiriMazhouda.Hecke
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# The L-function of a unitary Hecke character

For a unitary Hecke character we define the finite Euler product, the conductor, the archimedean
parameter and the completed function `Q^(s/2) Γ_ℝ(s + k) L(s)` of the source, in the case of `GL₁`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

namespace HeckeCharacter

variable (ψ : HeckeCharacter)

/-- `ψ` is unramified at `p` if it is trivial on the units of `ℤ_p`. -/
def Unramified (p : Nat.Primes) : Prop :=
  ∀ u : ℚ_[p]ˣ, ‖(u : ℚ_[p])‖ = 1 → ψ.padicComponent p u = 1

/-- The uniformizer `p` of `ℚ_p`. -/
noncomputable def uniformizer (p : Nat.Primes) : ℚ_[p]ˣ :=
  Units.mk0 ((p : ℕ) : ℚ_[p]) (by exact_mod_cast p.2.ne_zero)

open scoped Classical in
/-- The Satake parameter: the value at a uniformizer if `ψ` is unramified at `p`, and zero
otherwise. -/
noncomputable def satake (p : Nat.Primes) : ℂ :=
  if ψ.Unramified p then (ψ.padicComponent p (uniformizer p) : ℂ) else 0

/-- The finite L-function, as the Euler product over the primes. -/
noncomputable def finiteL (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (1 - ψ.satake p * ((p : ℕ) : ℂ) ^ (-s))⁻¹

/-- The exponent of the conductor at `p`: the least `m` such that `ψ` is trivial on the units
congruent to one modulo `p^m`. -/
noncomputable def conductorExponent (p : Nat.Primes) : ℕ :=
  sInf {m : ℕ | ∀ u : ℚ_[p]ˣ, ‖(u : ℚ_[p])‖ = 1 → ‖(u : ℚ_[p]) - 1‖ ≤ ((p : ℕ) : ℝ) ^ (-(m : ℤ)) →
    ψ.padicComponent p u = 1}

/-- The conductor. -/
noncomputable def conductor : ℕ := ∏ᶠ p : Nat.Primes, (p : ℕ) ^ ψ.conductorExponent p

/-- `k` is the archimedean parameter of `ψ`: `k = ε + it` with `ε ∈ {0, 1}`, where the component
at infinity is `x ↦ sign(x)^ε |x|^(it)`. -/
def IsArchimedeanParameter (k : ℂ) : Prop :=
  ∃ (ε : ℕ) (t : ℝ), ε ≤ 1 ∧ k = ε + t * I ∧ ∀ x : ℝˣ, (ψ.realComponent x : ℂ) =
    (if (x : ℝ) < 0 then (-1) ^ ε else 1) * exp (t * Real.log |(x : ℝ)| * I)

/-- `ξ` is the completed L-function of `ψ`, and it is entire: it continues
`Q^(s/2) Γ_ℝ(s + k) L(s, ψ)` from the half-plane `Re s > 1`. -/
structure IsCompletedL (ξ : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ ξ
  eq_product : ∃ k, ψ.IsArchimedeanParameter k ∧ ∀ s : ℂ, 1 < s.re →
    ξ s = (ψ.conductor : ℂ) ^ (s / 2) * Gammaℝ (s + k) * ψ.finiteL s

end HeckeCharacter

open HeckeCharacter

/-! ### The parameters of the twist -/

lemma unramified_twist {p : Nat.Primes} (hp : p ≠ three) : twistCharacter.Unramified p := by
  intro u hu
  rw [twist_padicComponent]
  exact localPart_unit (fun h => hp (Subtype.ext h)) hu

lemma exists_ramified : ∃ u : ℚ_[three]ˣ, ‖(u : ℚ_[three])‖ = 1 ∧
    twistCharacter.padicComponent three u ≠ 1 := by
  refine ⟨-1, by simp, ?_⟩
  rw [twist_padicComponent]
  have h3 := localPart_three_int (n := -1) (x := (-1 : ℚ_[three]ˣ)) (by simp; rfl) (by decide)
  rw [show localPart (three : ℕ) (-1 : ℚ_[three]ˣ) = _ from h3, ite_eq_left (by decide)]
  exact Circle.neg_ne_self 1

/-- The Satake parameters of `π₈` are `χ(p) p^(-8i)`. -/
theorem satake_twist (p : Nat.Primes) :
    twistCharacter.satake p = chi ((p : ℕ) : ZMod 3) * ((p : ℕ) : ℂ) ^ (-(8 * I)) := by
  by_cases hp : p = three
  · subst hp
    have h : ¬twistCharacter.Unramified three := by
      obtain ⟨u, hu, h1⟩ := exists_ramified
      exact fun h => h1 (h u hu)
    rw [satake, ite_eq_right h, chi_natCast, ite_eq_left (by simp [three]), zero_mul]
  · have h3 : ¬3 ∣ (p : ℕ) := fun h =>
      hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq Nat.prime_three p.2).1 h).symm)
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    rw [satake, ite_eq_left (unramified_twist hp), twist_padicComponent]
    rw [show localPart (p : ℕ) (uniformizer p) = weight p from localPart_p, weight, chi_natCast,
      ite_eq_right h3, Circle.coe_mul, Circle.coe_exp, cpow_def_of_ne_zero hp0, ← natCast_log]
    congr 1
    · unfold signAt
      have h4 : (p : ℕ) % 3 = 1 ∨ (p : ℕ) % 3 = 2 := by omega
      rcases h4 with h4 | h4 <;> simp [h4]
    · congr 1; push_cast; ring

/-- The conductor of `π₈` is three. -/
theorem conductor_twist : twistCharacter.conductor = 3 := by
  have h1 : ∀ p, p ≠ three → (p : ℕ) ^ twistCharacter.conductorExponent p = 1 := by
    intro p hp
    have : twistCharacter.conductorExponent p = 0 :=
      Nat.sInf_eq_zero.2 (Or.inl fun u hu _ => unramified_twist hp u hu)
    rw [this, pow_zero]
  have h2 : twistCharacter.conductorExponent three = 1 := by
    have hm : 1 ∈ {m : ℕ | ∀ u : ℚ_[three]ˣ, ‖(u : ℚ_[three])‖ = 1 →
        ‖(u : ℚ_[three]) - 1‖ ≤ ((three : ℕ) : ℝ) ^ (-(m : ℤ)) →
        twistCharacter.padicComponent three u = 1} := by
      intro u _ hu
      rw [twist_padicComponent]
      refine localPart_near (hu.trans_lt ?_)
      norm_num [three]
    refine le_antisymm (Nat.sInf_le hm) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    rcases Nat.sInf_eq_zero.1 h0 with h | h
    · obtain ⟨u, hu, hne⟩ := exists_ramified
      refine hne (h u hu ?_)
      have := Padic.nonarchimedean (p := three) (u : ℚ_[three]) (-1)
      rw [← sub_eq_add_neg, norm_neg, norm_one, hu, max_self] at this
      simpa using this
    · rw [h] at hm; exact hm
  rw [conductor, finprod_eq_single _ three h1, h2]; rfl

/-- The archimedean parameter of `π₈` is `1 + 8i`. -/
theorem archimedean_twist : twistCharacter.IsArchimedeanParameter (1 + 8 * I) := by
  refine ⟨1, 8, le_rfl, by push_cast; ring, fun x => ?_⟩
  rw [twist_realComponent, realPart_apply, Circle.coe_mul, Circle.coe_exp]
  push_cast
  split_ifs <;> simp

/-- The Euler product of `π₈` converges to `L(s + 8i, χ)`, as displayed in section 1. -/
theorem hasProd_twist {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - twistCharacter.satake p * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (Lchi (s + 8 * I)) := by
  have hs' : 1 < (s + 8 * I).re := by simpa using hs
  have h := DirichletCharacter.LSeries_eulerProduct_hasProd chi hs'
  rw [Lchi, DirichletCharacter.LFunction_eq_LSeries chi hs']
  refine h.congr_fun fun p => ?_
  rw [satake_twist, mul_assoc, ← cpow_add _ _ (by exact_mod_cast p.2.ne_zero)]
  ring_nf

theorem finiteL_twist {s : ℂ} (hs : 1 < s.re) : twistCharacter.finiteL s = Lchi (s + 8 * I) :=
  (hasProd_twist hs).tprod_eq

end ChaudharyKhmiriMazhouda
