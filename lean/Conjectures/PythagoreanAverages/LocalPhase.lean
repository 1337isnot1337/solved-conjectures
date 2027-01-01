import Conjectures.PythagoreanAverages.Scalar
import Conjectures.PythagoreanAverages.Inequivalent
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Pythagorean averages: phases supported at one prime

Restricting a ratio to a residue class of its valuations at finitely many primes is a finite
combination of twists by phases that are trivial at all other primes.  Scalar decay therefore
survives this restriction.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- The valuation at a prime as a homomorphism. -/
def valHom (p : ℕ) [Fact p.Prime] : PosRat →* Multiplicative ℤ where
  toFun r := Multiplicative.ofAdd (padicValRat p r.val)
  map_one' := by rw [PosRat.val_one, padicValRat.one]; rfl
  map_mul' r s := by
    rw [PosRat.val_mul, padicValRat.mul r.val_pos.ne' s.val_pos.ne', ofAdd_add]

/-- The phase with value `ω` at `p` and `1` at all other primes. -/
def locPhase (p : ℕ) [Fact p.Prime] (ω : Circle) : Phase where
  toMonoidHom := (zpowersHom Circle ω).comp (valHom p)
  continuous_toFun := continuous_of_discreteTopology

theorem locPhase_apply (p : ℕ) [Fact p.Prime] (ω : Circle) (r : PosRat) :
    locPhase p ω r = ω ^ padicValRat p r.val := rfl

theorem locPhase_pr (p : ℕ) [hp : Fact p.Prime] (ω : Circle) {a : ℕ} (ha : 0 < a) :
    locPhase p ω (pr a) = ω ^ (a.factorization p : ℤ) := by
  rw [locPhase_apply, val_pr ha, padicValRat.of_nat, Nat.factorization_def a hp.out]

theorem locPhase_div (p : ℕ) [Fact p.Prime] (ω : Circle) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    locPhase p ω (pr a / pr b) = ω ^ ((a.factorization p : ℤ) - b.factorization p) := by
  rw [map_div, locPhase_pr p ω ha, locPhase_pr p ω hb, zpow_sub, div_eq_mul_inv]

theorem locPhase_prime_ne (p : ℕ) [Fact p.Prime] (ω : Circle) {r : ℕ} (hr : r.Prime) (h : r ≠ p) :
    locPhase p ω (pr r) = 1 := by
  rw [locPhase_pr p ω hr.pos, hr.factorization, Finsupp.single_eq_of_ne h.symm]; simp

instance (M : ℕ) (p : Nat.primesLE M) : Fact (p : ℕ).Prime := ⟨(Nat.mem_primesLE.mp p.2).2⟩

/-- A phase with prescribed values at the primes up to `M`, trivial at the others. -/
def smallPhase (M : ℕ) (ω : Nat.primesLE M → Circle) : Phase :=
  ∏ p : Nat.primesLE M, locPhase p (ω p)

theorem phase_prod_apply {ι : Type*} (s : Finset ι) (ξ : ι → Phase) (r : PosRat) :
    (∏ i ∈ s, ξ i) r = ∏ i ∈ s, ξ i r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, ← ih]; rfl

theorem smallPhase_large (M : ℕ) (ω : Nat.primesLE M → Circle) {r : ℕ} (hr : r.Prime)
    (h : M < r) : smallPhase M ω (pr r) = 1 := by
  rw [smallPhase, phase_prod_apply]
  refine prod_eq_one fun p _ => locPhase_prime_ne p (ω p) hr ?_
  have := (Nat.mem_primesLE.mp p.2).1
  omega

theorem mul_smallPhase_not_pret {γ : Phase} (hγ : γ ∉ pretSet) (M : ℕ)
    (ω : Nat.primesLE M → Circle) : γ * smallPhase M ω ∉ pretSet := by
  refine fun h => hγ (pretSet_of_equi (equi_of_eq_off_finite M fun p hp hM => ?_) h)
  have : (γ * smallPhase M ω) (pr p) = γ (pr p) * smallPhase M ω (pr p) := rfl
  rw [this, smallPhase_large M ω hp hM, mul_one]

/-- The residues modulo `L` of the valuations of the first ratio at the primes up to `M`. -/
def valRes (q : Fin 3 → Quad) (M L : ℕ) (x : ℕ × ℕ) (p : Nat.primesLE M) : ZMod L :=
  (valDiff q 0 x p : ZMod L)

theorem indicator_expand {q : Fin 3 → Quad} {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {M L N : ℕ}
    [NeZero L] {x : ℕ × ℕ} (hx : x ∈ tri c N) (t : Nat.primesLE M → ZMod L) :
    (if valRes q M L x = t then (1 : ℂ) else 0) = ∑ j : Nat.primesLE M → ZMod L,
      ((L : ℂ)⁻¹ ^ (Nat.primesLE M).card * ∏ p, (ZMod.toCircle (-(j p * t p)) : ℂ)) *
        smallPhase M (fun p => ZMod.toCircle (j p)) (ratA q x) := by
  have hx' := mem_tri.mp hx
  have h1 := fun i => (q i).val_pos (hc i) hx'.2 hx'.1.2.1
  have h2 : ∀ j : Nat.primesLE M → ZMod L,
      (smallPhase M (fun p => ZMod.toCircle (j p)) (ratA q x) : ℂ) =
        ∏ p, (ZMod.toCircle (j p * valRes q M L x p) : ℂ) := by
    intro j
    rw [smallPhase, phase_prod_apply, coe_circle_prod]
    refine prod_congr rfl fun p _ => ?_
    rw [ratA, locPhase_div _ _ (h1 0) (h1 2), ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm]
    rfl
  have h3 : ∀ z : ZMod L, ∑ j : ZMod L, (ZMod.toCircle (j * z) : ℂ) = if z = 0 then (L : ℂ) else 0 := by
    intro z
    have := AddChar.sum_mulShift (R := ZMod L) (R' := ℂ) z (ZMod.isPrimitive_stdAddChar L)
    simpa [ZMod.stdAddChar_apply, ZMod.card] using this
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  calc _ = ∏ p, (if valRes q M L x p - t p = 0 then (1 : ℂ) else 0) := by
        rw [prod_ite_zero]
        simp only [prod_const_one, mem_univ, true_implies, funext_iff, sub_eq_zero]
    _ = ∏ p, ∑ j : ZMod L, (L : ℂ)⁻¹ * (ZMod.toCircle (j * (valRes q M L x p - t p)) : ℂ) := by
        refine prod_congr rfl fun p _ => ?_
        rw [← mul_sum, h3]; split_ifs
        · rw [inv_mul_cancel₀ hL]
        · rw [mul_zero]
    _ = _ := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
        refine sum_congr rfl fun j _ => ?_
        rw [h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, mul_assoc,
          ← prod_mul_distrib]
        congr 1
        refine prod_congr rfl fun p _ => ?_
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2; ring

/-- Scalar decay on a residue class of the valuations at small primes. -/
theorem scalar_decay_residue (hFKM : FKMTheorem) {q : Fin 3 → Quad} (hq : Function.Injective q)
    {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h0 : q 0 ≠ .add) {γ : Phase} (hγ : γ ∉ pretSet)
    (ψ : Phase) {M L : ℕ} [NeZero L] (t : Nat.primesLE M → ZMod L) :
    Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ tri c N,
      (if valRes q M L x = t then (1 : ℂ) else 0) * ((γ (ratA q x) : ℂ) * ψ (ratB q x)))
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (univ : Finset (Nat.primesLE M → ZMod L)) fun j _ =>
    (scalar_decay hFKM hq hc h0
      (mul_smallPhase_not_pret hγ M fun p => ZMod.toCircle (j p)) ψ).const_mul
      ((L : ℂ)⁻¹ ^ (Nat.primesLE M).card * ∏ p, (ZMod.toCircle (-(j p * t p)) : ℂ))
  simp only [mul_zero, sum_const_zero] at h
  refine h.congr fun N => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [indicator_expand hc hx t, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_mul]; ring

end PythagoreanAverages

end
