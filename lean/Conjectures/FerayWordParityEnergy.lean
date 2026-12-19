import Conjectures.FerayWordCharacterTransfer
import Conjectures.FerayWordCharacterBasis
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Free

/-! Remove the parity-coset energy hypothesis in the mixing reduction for
Féray's word. The family is indexed by distinct irreducible characters. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical
open Filter FerayConjugatePowerWord.Cycles
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ}

theorem classProduct_conj {G : Type} [Group G] [Fintype G] (q r : ConjClasses G)
    (t z : G) : classProductAtom q r (t * z * t⁻¹) = classProductAtom q r z := by
  let e := MulAut.conj t
  have he (x : G) : ConjClasses.mk (e x) = ConjClasses.mk x :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm
  let F : ClassProducts q r z ≃ ClassProducts q r (e z) :=
    Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (by
      intro ab
      change _ ↔ ConjClasses.mk (e ab.1) = q ∧ ConjClasses.mk (e ab.2) = r ∧
        e ab.1 * e ab.2 = e z
      rw [he, he, ← map_mul, e.injective.eq_iff])
  unfold classProductAtom
  rw [Nat.card_congr F]
  rfl

theorem same_inverse {A : Type*} (f : S n → A)
    (hf : ∀ t g, f (t * g * t⁻¹) = f g) (g : S n) : f g⁻¹ = f g := by
  have hg : IsConj g g⁻¹ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  obtain ⟨t, ht⟩ := isConj_iff.mp hg
  exact (congrArg f ht).symm.trans (hf t g)

/-- A one-dimensional character is multiplicative. -/
private def linearCharacter (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1) :
    S n →* ℂ where
  toFun := V.character
  map_one' := by simp [hd]
  map_mul' g h := by
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ g)
    change (Representation.character V.ρ) (g * h) = (Representation.character V.ρ) g * (Representation.character V.ρ) h
    simp only [Representation.character, map_mul, ha, show LinearMap.id = (1 : Module.End ℂ V)
      from rfl, Algebra.smul_mul_assoc, one_mul, map_smul, LinearMap.trace_one, hd,
      Nat.cast_one, smul_eq_mul, mul_one]

private theorem linearCharacter_square (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    (x : S n) : linearCharacter V hd (x ^ 2) = 1 := by
  let χ := linearCharacter V hd
  have hinv : χ x⁻¹ = χ x := same_inverse χ (fun t g => V.char_conj g t) x
  change χ (x ^ 2) = 1
  rw [sq, map_mul]
  exact (congrArg (χ x * ·) hinv).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one])

/-- Every three-cycle has order three, while its image under a linear character
has square one. Thus the character is constant on each sign fiber. -/
private theorem linearCharacter_sign (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    (z c : S n) (h : z.sign = c.sign) : V.character z = V.character c := by
  let χ := linearCharacter V hd
  have hker : alternatingGroup (Fin n) ≤ χ.ker := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro x hx
    change Equiv.Perm.IsThreeCycle x at hx
    have hcube : x ^ 3 = 1 := hx.orderOf ▸ pow_orderOf_eq_one x
    have he : χ (x ^ 2) = 1 := linearCharacter_square V hd x
    have hc : χ (x ^ 2 * x) = 1 := by rw [← pow_succ, hcube, map_one]
    rwa [map_mul, he, one_mul] at hc
  have hz : z * c⁻¹ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, h, mul_inv_cancel]
  have he : χ (z * c⁻¹) = 1 := hker hz
  change χ z = χ c
  calc
    _ = χ (z * c⁻¹ * c) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, he, one_mul]

/-- Identify either linear mode on the nose, to compare it with the
low-degree exceptions in the Féray sum. -/
theorem linearCharacter_formula (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    {x y : Fin n} (h : x ≠ y) :
    ∃ b : Bool, ∀ g : S n, V.character g = if b then ((g.sign : ℤ) : ℂ) else 1 := by
  have hs : V.character (Equiv.swap x y) ^ 2 = 1 := by
    have he := linearCharacter_square V hd (Equiv.swap x y)
    rw [map_pow] at he
    exact he
  have hp (g : S n) (hg : g.sign = 1) : V.character g = 1 := by
    rw [linearCharacter_sign V hd g 1 (by simp [hg]), FDRep.char_one, hd, Nat.cast_one]
  have hm (g : S n) (hg : g.sign = -1) : V.character g = V.character (Equiv.swap x y) :=
    linearCharacter_sign V hd _ _ (hg.trans (Equiv.Perm.sign_swap h).symm)
  rcases sq_eq_one_iff.mp hs with hs | hs
  · refine ⟨false, fun g => ?_⟩
    rcases Int.units_eq_one_or g.sign with hg | hg
    · exact hp g hg
    · exact (hm g hg).trans hs
  · refine ⟨true, fun g => ?_⟩
    rcases Int.units_eq_one_or g.sign with hg | hg
    · simp [hp g hg, hg]
    · simp [hm g hg, hg, hs]

local notation "P" c:arg z:arg => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z

theorem linearCharacter_centered (V : FDRep ℂ (S n))
    [Representation.IsIrreducible V.ρ] (hd : Module.finrank ℂ V = 1) (c : S n) :
    (∑ z, ((P c z : ℂ) - (parityAtom c z : ℂ)) * V.character z) = 0 := by
  have hq : (∑ z, (parityAtom c z : ℂ) * V.character z) = V.character c := by
    calc
      _ = ∑ z, (parityAtom c z : ℂ) * V.character c := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : z.sign = c.sign
        · rw [linearCharacter_sign V hd z c h]
        · simp [parityAtom, h]
      _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_parityAtom, Complex.ofReal_one, one_mul]
  have hp := classProductAtom_character V.ρ (c ^ 2) c
  have hs : (Representation.character V.ρ) (c ^ 2) = 1 := linearCharacter_square V hd c
  simp only [hs, hd, Nat.cast_one, one_mul, div_one] at hp
  simp only [sub_mul, Finset.sum_sub_distrib, hq]
  exact sub_eq_zero.mpr hp

/-- Exactly one representative per character of degree larger than one. -/
abbrev NonlinearChar (n : ℕ) :=
  {i : IrredChar (S n) // 1 < Module.finrank ℂ i.rep}

def nonlinearRep (n : ℕ) (i : NonlinearChar n) : FDRep ℂ (S n) := i.val.rep

instance (n : ℕ) (i : NonlinearChar n) :
    Representation.IsIrreducible (nonlinearRep n i).ρ := i.val.irreducible

/-- The parity-coset energy bound for the actual ordered factors of Féray's word.
It holds at every degree, including the singleton groups. -/
theorem parity_coset_energy (c : S n) :
    (Fintype.card (S n) : ℝ) * ∑ z, (P c z - parityAtom c z) ^ 2 ≤
      ∑ i : NonlinearChar n, ‖∑ z, (P c z : ℂ) * (nonlinearRep n i).character z‖ ^ 2 := by
  let f := fun z => P c z - parityAtom c z
  have hf (t g : S n) : f (t * g * t⁻¹) = f g := by
    have hsg : (t * g * t⁻¹).sign = g.sign := by
      rw [map_mul, map_mul, map_inv, mul_comm t.sign, mul_inv_cancel_right]
    simp only [f, classProduct_conj, parityAtom, hsg]
  refine (central_energy_le f hf (same_inverse f hf)).trans_eq ?_
  let b (i : IrredChar (S n)) := ‖∑ z, (f z : ℂ) * i.val z‖ ^ 2
  have hlo (i : IrredChar (S n)) (h : ¬ 1 < Module.finrank ℂ i.rep) : b i = 0 := by
    let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n)) (Representation.asModule i.rep.ρ)
    have hd : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm (not_lt.mp h) Module.finrank_pos
    simp only [b, f, Complex.ofReal_sub, ← i.character, linearCharacter_centered i.rep hd c,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  change ∑ i, b i = _
  rw [← Finset.sum_filter_of_ne (p := fun i : IrredChar (S n) => 1 < Module.finrank ℂ i.rep)
    (by intro i _ h; exact of_not_not fun hn => h (hlo i hn))]
  rw [Finset.sum_subtype _ (fun i => by simp : ∀ i, i ∈ Finset.univ.filter
      (fun j : IrredChar (S n) => 1 < Module.finrank ℂ j.rep) ↔ 1 < Module.finrank ℂ i.rep)]
  apply Finset.sum_congr rfl
  intro i _
  change b i.val = ‖∑ z, (P c z : ℂ) * i.val.rep.character z‖ ^ 2
  simp only [b, f, Complex.ofReal_sub, ← i.val.character, sub_mul, Finset.sum_sub_distrib]
  have hz := parityAtom_character_zero_of_one_lt_finrank i.val.rep.ρ c i.property
  change (∑ z, (parityAtom c z : ℂ) * i.val.rep.character z) = 0 at hz
  rw [hz, sub_zero]

/-- The remaining asymptotic inputs for the full nonlinear character family are
the uniform character estimate and the reciprocal-dimension bound. -/
theorem typicalClassMixing_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing :=
  typicalClassMixing_of_class_spectrum nonlinearRep A B
    (Filter.Eventually.of_forall fun _ => parity_coset_energy) hchar hzeta

end
end FerayConjugatePowerWord.Mixture
