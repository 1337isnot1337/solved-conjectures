import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Semidirect products with additive kernel, and monomial modules

`SD ρ` is the semidirect product `A ⋊ H` of an additive abelian group `A` with a group `H` that
acts on `A` through `ρ`.  `mono χ π σ hπ` is the monomial module of Section 1 of the written
proof: the functions `X → F`, on which `(t, h)` acts by `f ↦ χ (π x t) • f (h⁻¹ x)`.
-/

namespace JustInfiniteDenseNormalSubgroup

/-- The semidirect product `A ⋊ H`, with `A` written additively. -/
@[ext]
structure SD {H A : Type} [Group H] [AddCommGroup A] (ρ : H →* AddMonoid.End A) where
  /-- The component in the abelian normal subgroup. -/
  vec : A
  /-- The component in the acting group. -/
  grp : H

section Basic

variable {H A : Type} [Group H] [AddCommGroup A] (ρ : H →* AddMonoid.End A)

theorem act_mul (g h : H) (a : A) : ρ (g * h) a = ρ g (ρ h a) := by
  rw [map_mul]; rfl

theorem act_one (a : A) : ρ 1 a = a := by
  rw [map_one]; rfl

theorem act_inv_self (g : H) (a : A) : ρ g⁻¹ (ρ g a) = a := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_self_inv (g : H) (a : A) : ρ g (ρ g⁻¹ a) = a := by
  rw [← act_mul, mul_inv_cancel, act_one]

namespace SD

variable {ρ}

instance : Mul (SD ρ) := ⟨fun x y => ⟨x.vec + ρ x.grp y.vec, x.grp * y.grp⟩⟩
instance : One (SD ρ) := ⟨⟨0, 1⟩⟩
instance : Inv (SD ρ) := ⟨fun x => ⟨-ρ x.grp⁻¹ x.vec, x.grp⁻¹⟩⟩

@[simp] theorem mul_vec (x y : SD ρ) : (x * y).vec = x.vec + ρ x.grp y.vec := rfl
@[simp] theorem mul_grp (x y : SD ρ) : (x * y).grp = x.grp * y.grp := rfl
@[simp] theorem one_vec : (1 : SD ρ).vec = 0 := rfl
@[simp] theorem one_grp : (1 : SD ρ).grp = 1 := rfl
@[simp] theorem inv_vec (x : SD ρ) : (x⁻¹).vec = -ρ x.grp⁻¹ x.vec := rfl
@[simp] theorem inv_grp (x : SD ρ) : (x⁻¹).grp = x.grp⁻¹ := rfl

instance : Group (SD ρ) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · simp only [mul_vec, mul_grp, map_add, act_mul, add_assoc]
      · simp only [mul_grp, mul_assoc])
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

variable (ρ) in
/-- The projection `A ⋊ H → H`. -/
def proj : SD ρ →* H where
  toFun := SD.grp
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem proj_apply (x : SD ρ) : proj ρ x = x.grp := rfl

variable (ρ) in
/-- The inclusion of `A` into `A ⋊ H`. -/
def inl (a : A) : SD ρ := ⟨a, 1⟩

@[simp] theorem inl_vec (a : A) : (inl ρ a).vec = a := rfl
@[simp] theorem inl_grp (a : A) : (inl ρ a).grp = 1 := rfl

theorem inl_add (a b : A) : inl ρ (a + b) = inl ρ a * inl ρ b := by
  ext <;> simp

theorem inl_neg (a : A) : inl ρ (-a) = (inl ρ a)⁻¹ := by
  ext <;> simp

theorem eq_inl {x : SD ρ} (h : x.grp = 1) : x = inl ρ x.vec := by
  ext
  · rfl
  · exact h

/-- `A ⋊ H` is the product `A × H` as a set. -/
def equivProd : SD ρ ≃ A × H where
  toFun x := (x.vec, x.grp)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite A] [Finite H] : Finite (SD ρ) := Finite.of_equiv _ equivProd.symm

theorem card : Nat.card (SD ρ) = Nat.card A * Nat.card H := by
  rw [Nat.card_congr (equivProd (ρ := ρ)), Nat.card_prod]

theorem solvable (h : Group.IsSolvable H) : Group.IsSolvable (SD ρ) := by
  let i : Multiplicative A →* SD ρ :=
    { toFun := fun a => inl ρ a.toAdd
      map_one' := rfl
      map_mul' := fun a b => inl_add _ _ }
  refine Group.isSolvable_of_ker_le_range i (proj ρ) fun x hx => ?_
  exact ⟨Multiplicative.ofAdd x.vec, (eq_inl hx).symm⟩

/-- Conjugation of an element of `A` is the action. -/
theorem conj_inl (x : SD ρ) (a : A) : x * inl ρ a * x⁻¹ = inl ρ (ρ x.grp a) := by
  ext
  · simp [act_self_inv]
  · simp

/-- The commutator of an element of `A` with `d`. -/
theorem inl_conj_mul_inv (u : A) (d : SD ρ) :
    inl ρ u * d * (inl ρ u)⁻¹ * d⁻¹ = inl ρ (u - ρ d.grp u) := by
  ext
  · simp [act_self_inv]
    abel
  · simp

end SD

end Basic

/-! ### Actions on sets -/

/-- A homomorphism to the permutations of `X` from an action given by a function. -/
def mkPerm {H X : Type} [Group H] (f : H → X → X) (h1 : ∀ x, f 1 x = x)
    (hm : ∀ g h x, f (g * h) x = f g (f h x)) : H →* Equiv.Perm X where
  toFun g := ⟨f g, f g⁻¹, fun x => by rw [← hm, inv_mul_cancel, h1],
    fun x => by rw [← hm, mul_inv_cancel, h1]⟩
  map_one' := by ext x; exact h1 x
  map_mul' g h := by ext x; exact hm g h x

/-- Left multiplication on the first factor of `H × ι`. -/
def leftPerm (H ι : Type) [Group H] : H →* Equiv.Perm (H × ι) :=
  mkPerm (fun g x => (g * x.1, x.2)) (fun x => by simp) (fun g h x => by simp [mul_assoc])

@[simp] theorem leftPerm_apply {H ι : Type} [Group H] (g : H) (x : H × ι) :
    leftPerm H ι g x = (g * x.1, x.2) := rfl

section Actions

variable {H A : Type} [Group H] [AddCommGroup A] (ρ : H →* AddMonoid.End A)

/-- The action of `H` on the nonzero elements of the dual of `A`, `(h x) t = x (h⁻¹ t)`. -/
def dualPerm (p : ℕ) : H →* Equiv.Perm {x : A →+ ZMod p // x ≠ 0} :=
  mkPerm (fun g x => ⟨x.1.comp (ρ g⁻¹), fun h => x.2 (by
      ext a
      have := DFunLike.congr_fun h (ρ g a)
      change x.1 (ρ g⁻¹ (ρ g a)) = 0 at this
      rwa [act_inv_self] at this)⟩)
    (fun x => by
      ext a
      change x.1 (ρ 1⁻¹ a) = x.1 a
      rw [inv_one, act_one])
    (fun g h x => by
      ext a
      change x.1 (ρ (g * h)⁻¹ a) = x.1 (ρ h⁻¹ (ρ g⁻¹ a))
      rw [mul_inv_rev, act_mul])

@[simp] theorem dualPerm_apply (p : ℕ) (g : H) (x : {x : A →+ ZMod p // x ≠ 0}) (a : A) :
    (dualPerm ρ p g x).1 a = x.1 (ρ g⁻¹ a) := rfl

/-- The affine action of `A ⋊ H` on `A`. -/
def affPerm : SD ρ →* Equiv.Perm A :=
  mkPerm (fun g y => g.vec + ρ g.grp y) (fun y => by simp)
    (fun g h y => by simp [add_assoc])

@[simp] theorem affPerm_apply (g : SD ρ) (y : A) : affPerm ρ g y = g.vec + ρ g.grp y := rfl

/-- The diagonal action on a product. -/
def prodPerm {X Y : Type} (σ : H →* Equiv.Perm X) (τ : H →* Equiv.Perm Y) :
    H →* Equiv.Perm (X × Y) :=
  mkPerm (fun g x => (σ g x.1, τ g x.2)) (fun x => by simp) (fun g h x => by simp)

@[simp] theorem prodPerm_apply {X Y : Type} (σ : H →* Equiv.Perm X) (τ : H →* Equiv.Perm Y)
    (g : H) (x : X × Y) : prodPerm σ τ g x = (σ g x.1, τ g x.2) := rfl

end Actions

/-! ### Monomial modules -/

section Mono

variable {H A X F : Type} [Group H] [AddCommGroup A] {ρ : H →* AddMonoid.End A} [Field F] {p : ℕ}

/-- The monomial module on the functions `X → F`. -/
def mono (χ : AddChar (ZMod p) F) (π : X → A →+ ZMod p) (σ : H →* Equiv.Perm X)
    (hπ : ∀ h x a, π (σ h x) (ρ h a) = π x a) : SD ρ →* AddMonoid.End (X → F) where
  toFun g :=
    { toFun := fun f x => χ (π x g.vec) * f (σ g.grp⁻¹ x)
      map_zero' := by ext x; simp
      map_add' := fun f f' => by ext x; simp [mul_add] }
  map_one' := by
    ext f x
    change χ (π x 0) * f (σ 1⁻¹ x) = f x
    simp
  map_mul' g h := by
    ext f x
    have := hπ g.grp (σ g.grp⁻¹ x) h.vec
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at this
    change χ (π x (g.vec + ρ g.grp h.vec)) * f (σ (g.grp * h.grp)⁻¹ x) =
      χ (π x g.vec) * (χ (π (σ g.grp⁻¹ x) h.vec) * f (σ h.grp⁻¹ (σ g.grp⁻¹ x)))
    rw [map_add, AddChar.map_add_eq_mul, this, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
      mul_assoc]

variable {χ : AddChar (ZMod p) F} {π : X → A →+ ZMod p} {σ : H →* Equiv.Perm X}
  {hπ : ∀ h x a, π (σ h x) (ρ h a) = π x a}

@[simp] theorem mono_apply (g : SD ρ) (f : X → F) (x : X) :
    mono χ π σ hπ g f x = χ (π x g.vec) * f (σ g.grp⁻¹ x) := rfl

theorem mono_inl (t : A) (f : X → F) (x : X) :
    mono χ π σ hπ (SD.inl ρ t) f x = χ (π x t) * f x := by simp

/-- An element that acts trivially on a monomial module fixes the index set and is killed by all
characters. -/
theorem mono_faithful (hχ : ∀ z, χ z = 1 → z = 0) {g : SD ρ}
    (hg : ∀ f, mono χ π σ hπ g f = f) : (∀ x, σ g.grp x = x) ∧ ∀ x, π x g.vec = 0 := by
  classical
  have key : ∀ x, σ g.grp⁻¹ x = x := by
    intro x
    by_contra hne
    have := congrFun (hg (Pi.single x 1)) x
    rw [mono_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero] at this
    exact zero_ne_one this
  refine ⟨fun x => ?_, fun x => hχ _ ?_⟩
  · conv_lhs => rw [← key x]
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  · have := congrFun (hg 1) x
    simpa using this

/-- Equation (1) of the written proof, in the form used for equation (2) and for Step 2: a subgroup
`D` of `M ⋊ (A ⋊ H)` that is normalized by `M` contains `M`, if for every `x` it has an element
over some `t ∈ A` with `π x t ≠ 0`. -/
theorem inl_mem_of_normalized [Finite X] (hχ : ∀ z, χ z = 1 → z = 0)
    (D : Subgroup (SD (mono χ π σ hπ)))
    (hD : ∀ u, ∀ d ∈ D, SD.inl _ u * d * (SD.inl _ u)⁻¹ ∈ D)
    (hx : ∀ x, ∃ d ∈ D, ∃ t, d.grp = SD.inl ρ t ∧ π x t ≠ 0) (u : X → F) :
    SD.inl _ u ∈ D := by
  classical
  have := Fintype.ofFinite X
  have hs : ∀ x (c : F), SD.inl (mono χ π σ hπ) (Pi.single x c) ∈ D := by
    intro x c
    obtain ⟨d, hd, t, ht, hne⟩ := hx x
    have h1 : (1 : F) - χ (π x t) ≠ 0 := fun h => hne (hχ _ (sub_eq_zero.mp h).symm)
    have h2 := D.mul_mem (hD (Pi.single x ((1 - χ (π x t))⁻¹ * c)) d hd) (D.inv_mem hd)
    rw [SD.inl_conj_mul_inv, ht] at h2
    convert h2 using 2
    ext y
    rw [Pi.sub_apply, mono_inl]
    by_cases hy : y = x
    · subst hy
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne hy]
  rw [← Finset.univ_sum_single u]
  refine Finset.sum_induction _ (fun v => SD.inl (mono χ π σ hπ) v ∈ D) ?_ D.one_mem
    fun x _ => hs x _
  intro a b ha hb
  rw [SD.inl_add]
  exact D.mul_mem ha hb

end Mono

/-- A character of `ZMod p` with values in `ZMod q` that is `1` only at `0`, for `q ≡ 1 mod p`. -/
theorem exists_char (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (h : p ∣ q - 1) :
    ∃ χ : AddChar (ZMod p) (ZMod q), ∀ z, χ z = 1 → z = 0 := by
  have hc : p ∣ Nat.card (ZMod q)ˣ := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' p hc
  have hp : IsPrimitiveRoot (ζ : ZMod q) p :=
    IsPrimitiveRoot.coe_units_iff.mpr (hζ ▸ IsPrimitiveRoot.orderOf ζ)
  refine ⟨AddChar.zmodChar p hp.pow_eq_one, fun z hz => ?_⟩
  exact ((AddChar.zmodChar_primitive_of_primitive_root p hp).zmod_char_eq_one_iff p z).mp hz

end JustInfiniteDenseNormalSubgroup
