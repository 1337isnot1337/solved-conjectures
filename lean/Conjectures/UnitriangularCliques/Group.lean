import Conjectures.UnitriangularCliques.Top
import Conjectures.UnitriangularCliques.Small
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The upper unitriangular group

The map `g ↦ g - 1` identifies the upper unitriangular group with the strictly upper triangular
matrices and respects commutation.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {n : ℕ} {F : Type*} [Field F]

theorem exists_inverse {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) :
    ∃ Y, StrictUpper Y ∧ (1 + X) * (1 + Y) = 1 := by
  refine ⟨∑ i ∈ range n, (-X) ^ (i + 1),
    StrictUpper.sum _ _ fun i _ => hX.neg.pow (Nat.succ_ne_zero i), ?_⟩
  have h1 := mul_neg_geom_sum (-X) (n + 1)
  rw [pow_eq_zero_of_le hX.neg (Nat.le_succ n), sub_zero, sub_neg_eq_add, sum_range_succ',
    pow_zero, add_comm (∑ _ ∈ _, _)] at h1
  exact h1

/-- The group of upper triangular `n × n` matrices over `F` with ones on the diagonal. -/
def U (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g | (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1}
  one_mem' := ⟨fun i j h => by simp [h.ne'], fun i => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro i j hij
      rw [Units.val_mul, Matrix.mul_apply]
      refine sum_eq_zero fun l _ => ?_
      rcases lt_or_ge l i with h | h
      · rw [ha i l h, zero_mul]
      · rw [hb l j (hij.trans_le h), mul_zero]
    · intro i
      rw [Units.val_mul, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i), ha', hb', one_mul]
      intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [ha i l h, zero_mul]
      · rw [hb l i h, mul_zero]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have hX : StrictUpper (a.val - 1) := by
      intro i j hij
      rcases hij.lt_or_eq with h | rfl
      · simp [ha i j h, h.ne']
      · simp [ha']
    obtain ⟨Y, hY, h⟩ := exists_inverse hX
    rw [add_sub_cancel] at h
    have h2 : (a⁻¹).val = 1 + Y := by
      calc (a⁻¹).val = (a⁻¹).val * (a.val * (1 + Y)) := by rw [h, mul_one]
        _ = 1 + Y := by rw [← mul_assoc, Units.inv_mul, one_mul]
    constructor
    · intro i j hij
      rw [h2, Matrix.add_apply, hY i j hij.le, Matrix.one_apply_ne hij.ne', add_zero]
    · intro i
      rw [h2, Matrix.add_apply, hY i i le_rfl, Matrix.one_apply_eq, add_zero]

/-- The strictly upper triangular part `g - 1` of a unitriangular matrix. -/
def nil (g : U n F) : Matrix (Fin n) (Fin n) F := g.1.val - 1

theorem nil_strictUpper (g : U n F) : StrictUpper (nil g) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := g.2
  rw [nil, Matrix.sub_apply]
  rcases hij.lt_or_eq with h | rfl
  · rw [h1 i j h, Matrix.one_apply_ne h.ne', sub_zero]
  · rw [h2, Matrix.one_apply_eq, sub_self]

theorem nil_injective : Function.Injective (nil : U n F → _) := by
  intro g h e
  exact Subtype.ext (Units.ext (sub_left_injective e))

theorem nil_commute (g h : U n F) : Commute (nil g) (nil h) ↔ Commute g h := by
  have h1 : Commute g h ↔ Commute g.1.val h.1.val := by
    rw [Commute, SemiconjBy, Subtype.ext_iff, Units.ext_iff]
    rfl
  rw [h1]
  constructor
  · intro h2
    have h3 := ((h2.add_right (Commute.one_right _)).add_left (Commute.one_left (nil h + 1)))
    rwa [nil, nil, sub_add_cancel, sub_add_cancel] at h3
  · exact fun h2 => (h2.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)

theorem range_nil : Set.range (nil : U n F → _) = {X | StrictUpper X} := by
  ext X
  constructor
  · rintro ⟨g, rfl⟩; exact nil_strictUpper g
  · intro hX
    obtain ⟨Y, -, h⟩ := exists_inverse hX
    have hX : StrictUpper X := hX
    refine ⟨⟨⟨1 + X, 1 + Y, h, mul_eq_one_comm.1 h⟩, ?_, ?_⟩, ?_⟩
    · intro i j hij
      change (1 + X) i j = 0
      rw [Matrix.add_apply, hX i j hij.le, Matrix.one_apply_ne hij.ne', add_zero]
    · intro i
      change (1 + X) i i = 1
      rw [Matrix.add_apply, hX i i le_rfl, Matrix.one_apply_eq, add_zero]
    · exact add_sub_cancel_left _ _

/-- `ncMax` on the group agrees with `ncMax` on the strictly upper triangular matrices. -/
theorem ncMax_group (P : Matrix (Fin n) (Fin n) F → Prop) :
    ncMax {g : U n F | P (nil g)} = ncMax {X | StrictUpper X ∧ P X} := by
  rw [← ncMax_image nil nil_injective nil_commute]
  congr 1
  ext X
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨nil_strictUpper g, hg⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨g, rfl⟩ := range_nil.symm.subset h1
    exact ⟨g, h2, rfl⟩

/-- `ω_n(q)`: the largest number of pairwise noncommuting elements of the group `U n F`, for a
field `F` with `q` elements. -/
noncomputable def omega (n : ℕ) (F : Type*) [Field F] : ℕ := ncMax (Set.univ : Set (U n F))

theorem omega_eq (n : ℕ) (F : Type*) [Field F] :
    omega n F = ncMax {X : Matrix (Fin n) (Fin n) F | StrictUpper X} := by
  have h := ncMax_group (n := n) (F := F) fun _ => True
  simpa [omega] using h

instance [Finite F] : Finite (U n F) := Finite.of_injective _ nil_injective

/-- The elements `g` for which `g - 1` has nilpotency index `n` or `n - 1`. -/
def topSet (n : ℕ) (F : Type*) [Field F] : Set (U n F) :=
  {g | nilpotencyClass (nil g) = n ∨ nilpotencyClass (nil g) = n - 1}

theorem nilpotencyClass_top_iff {n : ℕ} (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) F}
    (hX : StrictUpper X) :
    (nilpotencyClass X = n ∨ nilpotencyClass X = n - 1) ↔ X ^ (n - 2) ≠ 0 := by
  have h0 : X ^ n = 0 := pow_eq_zero_of_le hX le_rfl
  have h1 : nilpotencyClass X ≤ n := csInf_le' h0
  have h2 : X ^ nilpotencyClass X = 0 := pow_nilpotencyClass ⟨n, h0⟩
  constructor
  · intro h h3
    have h4 : nilpotencyClass X ≤ n - 2 := csInf_le' h3
    omega
  · intro h
    by_contra hc
    apply h
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show nilpotencyClass X ≤ n - 2 by omega)
    rw [hs, pow_add, h2, zero_mul]

theorem ncMax_topSet {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ncMax (topSet n F) =
      ncMax {X : Matrix (Fin n) (Fin n) F | StrictUpper X ∧ X ^ (n - 2) ≠ 0} := by
  rw [topSet, ncMax_group fun X => nilpotencyClass X = n ∨ nilpotencyClass X = n - 1]
  congr 1
  ext X
  exact and_congr_right fun h => nilpotencyClass_top_iff hn h

end UnitriangularCliques
