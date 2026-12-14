import Conjectures.FerayConjugatePowerWordCounting
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact unconditional law of the original word as a mixture of class products. -/

namespace FerayConjugatePowerWord.Mixture

open Counting

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The permutations in a single Mathlib conjugacy class. -/
abbrev ClassMembers {G : Type*} [Group G] (q : ConjClasses G) :=
  {g : G // ConjClasses.mk g = q}

/-- Ordered pairs from the two classes whose product is the specified output. -/
abbrev ClassProducts {G : Type*} [Group G] (q r : ConjClasses G) (z : G) :=
  {ab : G × G // ConjClasses.mk ab.1 = q ∧ ConjClasses.mk ab.2 = r ∧ ab.1 * ab.2 = z}

/-- Atom of the product of independent uniform draws on `q` and `r`, in that order. -/
noncomputable def classProductAtom {G : Type*} [Group G] [Finite G]
    (q r : ConjClasses G) (z : G) : ℝ :=
  Nat.card (ClassProducts q r z) / ((Nat.card (ClassMembers q) : ℝ) * Nat.card (ClassMembers r))

/-- Conjugation commutes with squaring, so squaring determines a class on the quotient. -/
def squareClass {G : Type*} [Group G] : ConjClasses G → ConjClasses G :=
  Quotient.map (fun g : G => g ^ 2) (fun _ _ h => IsConj.pow 2 h)

/-- Original ordered inputs giving the literal word value `z`. -/
abbrev WordInputs (z : S n) :=
  {st : S n × S n // st.1 * st.2 * st.1 ^ 2 * st.2 ^ 2 = z}

private theorem class_iff_mk (x c : S n) : InConjugacyClass x c ↔ ConjClasses.mk x = ConjClasses.mk c := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [mul_assoc]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simp [← hy, mul_assoc]⟩

private theorem class_card (c : S n) : Nat.card (Class c) = Nat.card (ClassMembers (ConjClasses.mk c)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => class_iff_mk x c)

private theorem conditioned_card (c : S n) : Nat.card (ConditionedInputs c) =
    Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) := by
  let e : ConditionedInputs c ≃ Class c × S n :=
    { toFun := fun st => (⟨st.val.1 * st.val.2, st.property⟩, st.val.2)
      invFun := fun xy => ⟨(xy.1.val * xy.2⁻¹, xy.2), by simpa using xy.1.property⟩
      left_inv := fun st => Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun xy => Prod.ext (Subtype.ext (by simp)) rfl }
  rw [Nat.card_congr e, Nat.card_prod, class_card]

private abbrev InputClass (z : S n) (q : ConjClasses (S n)) :=
  {st : WordInputs z // ConjClasses.mk (st.val.1 * st.val.2) = q}

private def partitionOutputs (c z : S n) :
    (Σ ab : ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z,
      WordFiber c ab.val.1 ab.val.2) ≃ InputClass z (ConjClasses.mk c) where
  toFun u := by
    let st := u.2.val.val
    have hw := word_eq_factor_product st.1 st.2
    exact ⟨⟨st, hw.trans ((congrArg₂ (· * ·) u.2.property.1 u.2.property.2).trans u.1.property.2.2)⟩,
      (class_iff_mk _ c).mp u.2.val.property⟩
  invFun u := by
    let st := u.val.val
    let x := st.1 * st.2
    have hx := (class_iff_mk x c).mpr u.property
    let f : WordFiber c (x ^ 2) (st.2⁻¹ * x * st.2) := ⟨⟨st, hx⟩, rfl, rfl⟩
    obtain ⟨ha, hb⟩ := (wordFiber_nonempty_iff c _ _).mp ⟨f⟩
    exact ⟨⟨(_, _), (class_iff_mk _ _).mp ha, (class_iff_mk _ _).mp hb,
      (word_eq_factor_product st.1 st.2).symm.trans u.val.property⟩, f⟩
  left_inv := by
    rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨⟨σ, τ⟩, hx⟩, ha, hb⟩⟩
    change (σ * τ) ^ 2 = a at ha
    change τ⁻¹ * (σ * τ) * τ = b at hb
    subst a b
    rfl
  right_inv _ := rfl

private theorem classMembers_pos {G : Type*} [Group G] [Finite G] (q : ConjClasses G) :
    (0 : ℝ) < Nat.card (ClassMembers q) := by
  obtain ⟨c, rfl⟩ := q.exists_rep
  let : Nonempty (ClassMembers (ConjClasses.mk c)) := ⟨⟨c, rfl⟩⟩
  exact_mod_cast (Nat.card_pos (α := ClassMembers (ConjClasses.mk c)))

/-- Count each product fiber after conditioning only on the conjugacy class of στ. -/
private theorem count_in_class (c z : S n) :
    (Nat.card (InputClass z (ConjClasses.mk c)) : ℝ) =
      (Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) : ℝ) *
        classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z := by
  classical
  let A := ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z
  let := Fintype.ofFinite A
  let F := fun ab : A => WordFiber c ab.val.1 ab.val.2
  have count (ab : A) : (Nat.card (F ab) : ℝ) =
      (Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) : ℝ) /
      ((Nat.card (ClassMembers (ConjClasses.mk (c ^ 2))) : ℝ) * Nat.card (ClassMembers (ConjClasses.mk c))) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt (classMembers_pos (ConjClasses.mk (c ^ 2)))) (ne_of_gt (classMembers_pos (ConjClasses.mk c))))).mpr
    rw [mul_comm]
    have h := conditional_joint_count c ab.val.1 ab.val.2
      ((class_iff_mk _ _).mpr ab.property.1) ((class_iff_mk _ _).mpr ab.property.2.1)
    rw [class_card, class_card, conditioned_card] at h
    exact_mod_cast h
  rw [← Nat.card_congr (partitionOutputs c z)]
  change (Nat.card (Σ ab : A, F ab) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  simp_rw [count]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  unfold classProductAtom
  ring

/-- Class-product atom masses are nonnegative. -/
theorem classProductAtom_nonneg {G : Type*} [Group G] [Finite G] (q r : ConjClasses G) (z : G) :
    0 ≤ classProductAtom q r z := by
  unfold classProductAtom
  positivity

/-- Summing the atoms of a class product counts each ordered pair once. -/
theorem sum_classProductAtom {G : Type*} [Group G] [Fintype G] (q r : ConjClasses G) :
    ∑ z : G, classProductAtom q r z = 1 := by
  classical
  let e : (Σ z : G, ClassProducts q r z) ≃ ClassMembers q × ClassMembers r :=
    { toFun := fun p => (⟨p.2.val.1, p.2.property.1⟩, ⟨p.2.val.2, p.2.property.2.1⟩)
      invFun := fun ab => ⟨ab.1.val * ab.2.val, ⟨(ab.1.val, ab.2.val), ab.1.property, ab.2.property, rfl⟩⟩
      left_inv := by rintro ⟨z, ⟨⟨a, b⟩, ha, hb, rfl⟩⟩; rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_prod] at h
  simp only [classProductAtom, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h, Nat.cast_mul]
  exact mul_inv_cancel₀ (mul_ne_zero (ne_of_gt (classMembers_pos q)) (ne_of_gt (classMembers_pos r)))

/-- The word mass is the uniform average, over representatives, of class-product masses.
Each conjugacy class receives its size divided by the group order. -/
theorem word_representative_mixture (z : S n) :
    (Nat.card (WordInputs z) : ℝ) / (Nat.card (S n) : ℝ) ^ 2 =
      (∑ c : S n, classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z) /
        (Nat.card (S n) : ℝ) := by
  classical
  let := Fintype.ofSurjective (ConjClasses.mk : S n → _) ConjClasses.mk_surjective
  let Q := ConjClasses (S n)
  let w : Q → ℝ := fun q => classProductAtom (squareClass q) q z
  have card_inputs : (Nat.card (WordInputs z) : ℝ) = ∑ q : Q, (Nat.card (InputClass z q) : ℝ) := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv (fun st : WordInputs z => ConjClasses.mk (st.val.1 * st.val.2)))
    rw [Nat.card_sigma] at h
    exact_mod_cast h.symm
  have block (q : Q) : (Nat.card (InputClass z q) : ℝ) =
      (Nat.card (S n) : ℝ) * ((Nat.card (ClassMembers q) : ℝ) * w q) := by
    obtain ⟨c, rfl⟩ := q.exists_rep
    rw [count_in_class]
    change _ = _ * (_ * classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z)
    ring
  have regroup : (∑ q : Q, (Nat.card (ClassMembers q) : ℝ) * w q) = ∑ c : S n, w (ConjClasses.mk c) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] using
      (Fintype.sum_fiberwise' (ConjClasses.mk : S n → Q) w)
  rw [card_inputs]
  simp_rw [block]
  rw [← Finset.mul_sum, regroup]
  change _ = (∑ c : S n, w (ConjClasses.mk c)) / _
  have h : (Nat.card (S n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.card_pos (α := S n)))
  field_simp

end FerayConjugatePowerWord.Mixture
