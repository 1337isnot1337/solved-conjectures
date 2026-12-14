import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Finite character inversion for the central measures in Féray's word problem. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical MonoidAlgebra
noncomputable section

/-- One index for each distinct ordinary irreducible character, avoiding multiplicities
from the regular representation. -/
abbrev IrredChar (G : Type) [Group G] :=
  {χ : G → ℂ // ∃ V : FDRep ℂ G, Representation.IsIrreducible V.ρ ∧ V.character = χ}

variable {G : Type} [Group G]

def IrredChar.rep (i : IrredChar G) : FDRep ℂ G := i.property.choose

instance IrredChar.irreducible (i : IrredChar G) :
    Representation.IsIrreducible i.rep.ρ := i.property.choose_spec.1

theorem IrredChar.character (i : IrredChar G) : i.rep.character = i.val :=
  i.property.choose_spec.2

variable [Fintype G]

private theorem char_pairing (i j : IrredChar G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, i.val g * j.val g⁻¹ = if i = j then 1 else 0 := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  rw [← i.character, ← j.character]
  have h := Representation.char_orthonormal i.rep.ρ j.rep.ρ
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, (Representation.character i.rep.ρ) g * (Representation.character j.rep.ρ) g⁻¹ = _
  rw [h]
  by_cases he : i = j
  · subst j
    simp [show Nonempty (Representation.Equiv i.rep.ρ i.rep.ρ) from
      ⟨Representation.Equiv.refl _⟩]
  · have hn : ¬ Nonempty (Representation.Equiv j.rep.ρ i.rep.ρ) := by
      rintro ⟨e⟩
      apply he
      apply Subtype.ext
      exact i.character.symm.trans ((Representation.char_iso e).symm.trans j.character)
    simp [he, hn]

private def coefficient (i : IrredChar G) : Module.Dual ℂ (G → ℂ) where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g * i.val g⁻¹
  map_add' f h := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

instance : Finite (IrredChar G) := by
  have h : LinearIndependent ℂ (fun i : IrredChar G => i.val) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _ coefficient
    · intro i j hij
      exact (char_pairing j i).trans (ite_eq_right (Ne.symm hij))
    · intro i
      exact (char_pairing i i).trans (ite_eq_left rfl)
  exact h.finite

instance : Fintype (IrredChar G) := Fintype.ofFinite _

private def centralSum (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (V : FDRep ℂ G) : Representation.IntertwiningMap V.ρ V.ρ where
  toLinearMap := ∑ g, f g • V.ρ g
  isIntertwining' t := by
    change (∑ g, f g • V.ρ g) * V.ρ t = V.ρ t * ∑ g, f g • V.ρ g
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj t).symm.toEquiv _ _ ?_
    intro g
    change (f g • V.ρ g) * V.ρ t = V.ρ t * (f (t⁻¹ * g * t) • V.ρ (t⁻¹ * g * t))
    have e := hf t⁻¹ g
    rw [inv_inv] at e
    simp only [e, smul_mul_assoc, mul_smul_comm, ← map_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]

private theorem centralSum_zero (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (V : FDRep ℂ G) [Representation.IsIrreducible V.ρ]
    (hz : ∑ g, f g * V.character g = 0) :
    (∑ g, f g • V.ρ g) = 0 := by
  obtain ⟨s, hs⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := V.ρ)).surjective (centralSum f hf V)
  have h : (∑ g, f g • V.ρ g) = s • (1 : Module.End ℂ V) :=
    (congrArg Representation.IntertwiningMap.toLinearMap hs).symm
  have ht := congrArg (LinearMap.trace ℂ V) h
  simp only [map_sum, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  change (∑ g, f g * V.character g) = s * (Module.finrank ℂ V : ℂ) at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hs0 := (mul_eq_zero.mp (ht.symm.trans hz)).resolve_right hd
  rw [h, hs0, zero_smul]

private theorem simple_action_zero (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hz : ∀ i : IrredChar G, ∑ g, f g * i.val g = 0)
    (M : Type) [AddCommGroup M] [Module ℂ[G] M] [Module.Finite ℂ[G] M]
    (hs : IsSimpleModule ℂ[G] M) (x : M) :
    (∑ g : G, MonoidAlgebra.single g (f g) : ℂ[G]) • x = 0 := by
  let a : ℂ[G] := ∑ g : G, MonoidAlgebra.single g (f g)
  change a • x = 0
  let _ : Module ℂ[G] (RestrictScalars ℂ ℂ[G] M) := RestrictScalars.moduleOrig ℂ ℂ[G] M
  let ρ := Representation.ofModule (k := ℂ) (G := G) M
  have hirr := (Representation.isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := G) M).mp hs
  let _ : Module.Finite ℂ[G] (RestrictScalars ℂ ℂ[G] M) :=
    inferInstanceAs (Module.Finite ℂ[G] M)
  have hfin : Module.Finite ℂ (RestrictScalars ℂ ℂ[G] M) := Module.Finite.trans ℂ[G] _
  let V : FDRep ℂ G := @FDRep.of _ _ _ _ _ _ (RestrictScalars.module ℂ ℂ[G] M) hfin ρ
  have aux (W : FDRep ℂ G) [Representation.IsIrreducible W.ρ] : (∑ g, f g • W.ρ g) = 0 :=
    centralSum_zero f hf W (hz ⟨W.character, W, inferInstance, rfl⟩)
  have h : ρ.asAlgebraHom a = 0 := by
    simp only [a, map_sum, Representation.asAlgebraHom_single]
    exact @aux V hirr
  let e := RestrictScalars.addEquiv ℂ ℂ[G] M
  have hv := LinearMap.congr_fun h (e.symm x)
  change ((Representation.ofModule M).asAlgebraHom a) (e.symm x) = 0 at hv
  rw [Representation.ofModule_asAlgebraHom_apply_apply] at hv
  apply e.symm.injective
  simpa only [e, AddEquiv.apply_symm_apply, map_zero] using hv

/-- A class function is determined by its sums against irreducible characters.
On each simple left ideal the central element is a scalar of trace zero.
Maschke's theorem then shows that it annihilates the regular representation. -/
theorem central_zero_of_moments (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hz : ∀ i : IrredChar G, ∑ g, f g * i.val g = 0) (g : G) : f g = 0 := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let a : ℂ[G] := ∑ x : G, MonoidAlgebra.single x (f x)
  let ideals := {I : Submodule ℂ[G] ℂ[G] | IsSimpleModule ℂ[G] I}
  have hsimple (I : ideals) (x : ℂ[G]) (hx : x ∈ I.val) : a * x = 0 := by
    have hzero := simple_action_zero f hf hz I.val I.property ⟨x, hx⟩
    exact congrArg Subtype.val hzero
  have hone : (1 : ℂ[G]) ∈ ⨆ I : ideals, I.val := by
    have ht : sSup ideals = ⊤ := IsSemisimpleModule.sSup_simples_eq_top _ _
    rw [sSup_eq_iSup'] at ht
    rw [ht]
    exact Submodule.mem_top
  have ha : a * 1 = 0 := by
    refine Submodule.iSup_induction (fun I : ideals => I.val) (motive := fun x => a * x = 0)
      hone hsimple (mul_zero _) ?_
    intro x y h k
    rw [mul_add, h, k, add_zero]
  rw [mul_one] at ha
  have h := congrArg (fun b : ℂ[G] => b.coeff g) ha
  simpa [a, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using h

private theorem inverse_pairing (i j : IrredChar G) :
    (∑ g : G, i.val g⁻¹ * j.val g) = if i = j then (Nat.card G : ℂ) else 0 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h := (inv_mul_eq_iff_eq_mul₀ hc).mp (char_pairing j i)
  simp only [mul_comm (i.val _)]
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Finite Fourier inversion on class functions with ordinary, unnormalized characters. -/
theorem central_character_inversion (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g) (g : G) :
    (Nat.card G : ℂ) * f g =
      ∑ i : IrredChar G, (∑ x, f x * i.val x) * i.val g⁻¹ := by
  apply sub_eq_zero.mp
  refine central_zero_of_moments
    (fun y => (Nat.card G : ℂ) * f y - ∑ i : IrredChar G, (∑ x, f x * i.val x) * i.val y⁻¹)
    ?_ ?_ g
  · intro t y
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← i.character, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact congrArg (fun c => (∑ x, f x * i.rep.character x) * c)
      (i.rep.char_conj y⁻¹ t)
  · intro j
    let a (i : IrredChar G) := ∑ y, f y * i.val y
    change ∑ x, ((Nat.card G : ℂ) * f x - ∑ i, a i * i.val x⁻¹) * j.val x = 0
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (x : G) (i : IrredChar G) =>
      a i * (i.val x⁻¹ * j.val x))]
    simp_rw [← Finset.mul_sum, inverse_pairing]
    simp [a, mul_comm]

/-- For central, inversion-invariant real functions the bilinear Parseval identity
already yields the required inequality, without a choice of unitary structure. -/
theorem central_energy_le (f : G → ℝ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hi : ∀ g, f g⁻¹ = f g) :
    (Fintype.card G : ℝ) * ∑ x, f x ^ 2 ≤
      ∑ i : IrredChar G, ‖∑ x, (f x : ℂ) * i.val x‖ ^ 2 := by
  let a (i : IrredChar G) := ∑ y, (f y : ℂ) * i.val y
  have h : (((Fintype.card G : ℝ) * ∑ x, f x ^ 2 : ℝ) : ℂ) = ∑ i, a i ^ 2 := by
    push_cast
    rw [← Nat.card_eq_fintype_card, Finset.mul_sum]
    calc
      _ = ∑ x : G, ∑ i : IrredChar G, a i * ((f x : ℂ) * i.val x⁻¹) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sq, ← mul_assoc,
          central_character_inversion (fun g => (f g : ℂ)) (by intro t g; rw [hf]) x,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        change a i * i.val x⁻¹ * (f x : ℂ) = _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, sq]
        congr 1
        apply Fintype.sum_equiv (Equiv.inv G)
        intro x
        simp only [Equiv.inv_apply, hi]
  have hp : 0 ≤ (Fintype.card G : ℝ) * ∑ x, f x ^ 2 := by positivity
  have hnorm := congrArg norm h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at hnorm
  rw [hnorm]
  refine (norm_sum_le _ (fun i => a i ^ 2)).trans_eq ?_
  exact Finset.sum_congr rfl (fun i _ => Complex.norm_pow (a i) 2)

end
end FerayConjugatePowerWord.Mixture
