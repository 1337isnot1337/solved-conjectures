import Conjectures.FerayConjugatePowerWordFibers
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! Finite counting for the conditional conjugacy-class product in Féray's word. -/

namespace FerayConjugatePowerWord.Counting

variable {α : Type*}

/-- Identify Mathlib permutations with the representation used in the fiber proof. -/
def toCore : Equiv.Perm α ≃ Permutation α where
  toFun p := ⟨p, p.symm, p.left_inv, p.right_inv⟩
  invFun p := ⟨p.forward, p.backward, p.left_inv, p.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toCore_mul (x y : Equiv.Perm α) :
    toCore (x * y) = Permutation.mul (toCore x) (toCore y) :=
  Permutation.ext fun _ => rfl

private theorem toCore_square (x : Equiv.Perm α) :
    toCore (x ^ 2) = Permutation.square (toCore x) := by
  simpa only [pow_two, Permutation.square] using toCore_mul x x

private theorem toCore_conj (y x : Equiv.Perm α) :
    toCore (y⁻¹ * x * y) = Permutation.conj (toCore y) (toCore x) :=
  Permutation.ext fun _ => rfl

def InConjugacyClass (x c : Equiv.Perm α) : Prop := ∃ y : Equiv.Perm α, x = y⁻¹ * c * y

private theorem class_iff (x c : Equiv.Perm α) :
    InConjugacyClass x c ↔ InClass (toCore x) (toCore c) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨toCore y, toCore_conj y c⟩
  · rintro ⟨y, h⟩
    refine ⟨toCore.symm y, toCore.injective ?_⟩
    simpa only [toCore_conj, Equiv.apply_symm_apply] using h

abbrev Class (c : Equiv.Perm α) := {x : Equiv.Perm α // InConjugacyClass x c}

abbrev Outputs (c : Equiv.Perm α) := Class (c ^ 2) × Class c

/-- In (X,Y) coordinates the two factors are X² and Y⁻¹XY. -/
abbrev JointFiber (c a b : Equiv.Perm α) :=
  {xy : Equiv.Perm α × Equiv.Perm α //
    InConjugacyClass xy.1 c ∧ xy.1 ^ 2 = a ∧ xy.2⁻¹ * xy.1 * xy.2 = b}

private def coreFiber (c a b : Equiv.Perm α) :
    JointFiber c a b ≃ Fiber (toCore c) (toCore a) (toCore b) where
  toFun p := ⟨(toCore p.val.1, toCore p.val.2),
    (class_iff _ _).mp p.property.1,
    (toCore_square _).symm.trans (congrArg toCore p.property.2.1),
    (toCore_conj _ _).symm.trans (congrArg toCore p.property.2.2)⟩
  invFun p := by
    refine ⟨(toCore.symm p.val.1, toCore.symm p.val.2), (class_iff _ _).mpr ?_,
      toCore.injective ?_, toCore.injective ?_⟩
    · simpa only [Equiv.apply_symm_apply] using p.property.1
    · simpa only [toCore_square, Equiv.apply_symm_apply] using p.property.2.1
    · simpa only [toCore_conj, Equiv.apply_symm_apply] using p.property.2.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem joint_support {c a b : Equiv.Perm α} (p : JointFiber c a b) :
    InConjugacyClass a (c ^ 2) ∧ InConjugacyClass b c := by
  obtain ⟨ha, hb⟩ := fiber_support (coreFiber c a b p)
  exact ⟨(class_iff _ _).mpr (by simpa only [toCore_square] using ha),
    (class_iff _ _).mpr hb⟩

private noncomputable def baseFiber (c : Equiv.Perm α) (t : Outputs c) :
    JointFiber c (c ^ 2) c ≃ JointFiber c t.1.val t.2.val := by
  have ha := (class_iff _ _).mp t.1.property
  have hb := (class_iff _ _).mp t.2.property
  let e := (fibers_equinumerous (c := toCore c) ha hb).some
  let e' : Fiber (toCore c) (toCore (c ^ 2)) (toCore c) ≃
      Fiber (toCore c) (toCore t.1.val) (toCore t.2.val) :=
    ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
  exact ((coreFiber c (c ^ 2) c).trans e').trans (coreFiber c t.1.val t.2.val).symm

/-- Partition the conditioned inputs by the values of their two factors. -/
private def splitDomain (c : Equiv.Perm α) :
    (Class c × Equiv.Perm α) ≃ Σ t : Outputs c, JointFiber c t.1.val t.2.val where
  toFun p := by
    let f : JointFiber c (p.1.val ^ 2) (p.2⁻¹ * p.1.val * p.2) :=
      ⟨(p.1.val,p.2), p.1.property, rfl, rfl⟩
    exact ⟨(⟨_,(joint_support f).1⟩, ⟨_,(joint_support f).2⟩), f⟩
  invFun p := (⟨p.2.val.1, p.2.property.1⟩, p.2.val.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨x,y⟩, hx, hxa, hyb⟩⟩
    change x ^ 2 = a at hxa
    change y⁻¹ * x * y = b at hyb
    subst a
    subst b
    rfl

private def constantSigma (A B : Type*) : (Σ _ : A, B) ≃ A × B where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ordered pairs of the original permutations, conditioned on στ being in the class of c. -/
abbrev ConditionedInputs (c : Equiv.Perm α) :=
  {st : Equiv.Perm α × Equiv.Perm α // InConjugacyClass (st.1 * st.2) c}

/-- The event (στ)² = a and τ⁻¹(στ)τ = b within the conditioned sample. -/
abbrev WordFiber (c a b : Equiv.Perm α) :=
  {st : ConditionedInputs c // (st.val.1 * st.val.2) ^ 2 = a ∧
    st.val.2⁻¹ * (st.val.1 * st.val.2) * st.val.2 = b}

private def changeInputs (c : Equiv.Perm α) :
    ConditionedInputs c ≃ Class c × Equiv.Perm α where
  toFun st := (⟨st.val.1 * st.val.2, st.property⟩, st.val.2)
  invFun xy := ⟨(xy.1.val * xy.2⁻¹, xy.2), by simpa using xy.1.property⟩
  left_inv st := by apply Subtype.ext; exact Prod.ext (by simp) rfl
  right_inv xy := by exact Prod.ext (Subtype.ext (by simp)) rfl

private def changeFiber (c a b : Equiv.Perm α) : WordFiber c a b ≃ JointFiber c a b where
  toFun st := ⟨(st.val.val.1 * st.val.val.2, st.val.val.2), st.val.property, st.property⟩
  invFun xy := ⟨⟨(xy.val.1 * xy.val.2⁻¹, xy.val.2), by simpa using xy.property.1⟩,
    by simpa using xy.property.2⟩
  left_inv st := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (by simp) rfl
  right_inv xy := by apply Subtype.ext; exact Prod.ext (by simp) rfl

/-- A pair occurs exactly when both of its coordinates belong to their specified classes. -/
theorem wordFiber_nonempty_iff (c a b : Equiv.Perm α) :
    Nonempty (WordFiber c a b) ↔ InConjugacyClass a (c ^ 2) ∧ InConjugacyClass b c := by
  constructor
  · rintro ⟨st⟩
    exact joint_support (changeFiber c a b st)
  · rintro ⟨ha, hb⟩
    have ha' : InClass (toCore a) (Permutation.square (toCore c)) := by
      simpa only [toCore_square] using (class_iff _ _).mp ha
    obtain ⟨p⟩ := fiber_nonempty ha' ((class_iff _ _).mp hb)
    exact ⟨(changeFiber c a b).symm ((coreFiber c a b).symm p)⟩

/-- The product of the counted factors is the specified word in its original generators. -/
theorem word_eq_factor_product (σ τ : Equiv.Perm α) :
    σ * τ * σ ^ 2 * τ ^ 2 = (σ * τ) ^ 2 * (τ⁻¹ * (σ * τ) * τ) := by
  simp [pow_two, mul_assoc]

/-- Under uniform ordered inputs conditioned on the class of στ, every supported pair
has probability exactly the reciprocal of the product of the two class sizes.
This counts the event and its sample space before division. -/
theorem conditional_joint_count {n : ℕ} (c a b : Equiv.Perm (Fin n))
    (ha : InConjugacyClass a (c ^ 2)) (hb : InConjugacyClass b c) :
    Nat.card (Class (c ^ 2)) * Nat.card (Class c) * Nat.card (WordFiber c a b) =
      Nat.card (ConditionedInputs c) := by
  let t : Outputs c := (⟨a,ha⟩, ⟨b,hb⟩)
  let uniformFibers : (Σ u : Outputs c, JointFiber c u.1.val u.2.val) ≃
      (Σ _ : Outputs c, WordFiber c a b) :=
    Equiv.sigmaCongrRight fun u =>
      ((baseFiber c u).symm.trans (baseFiber c t)).trans (changeFiber c a b).symm
  let e := (changeInputs c).trans ((splitDomain c).trans
    (uniformFibers.trans (constantSigma (Outputs c) (WordFiber c a b))))
  simpa only [Outputs, Nat.card_prod] using (Nat.card_congr e).symm

end FerayConjugatePowerWord.Counting
