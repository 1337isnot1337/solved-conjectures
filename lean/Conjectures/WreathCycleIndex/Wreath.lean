import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.UpperLower.Basic

/-!
# Generalised wreath products

`I` is a finite partially ordered set and `G i` is a permutation group on a nonempty set `X i`, which
may be infinite. A family of arbitrary functions `f i : (∏ j > i, X j) → G i` moves the point `x` of
`∏ i, X i` to the point with coordinates `f i (x restricted to {j | i < j}) (x i)`. These maps are
permutations and form the generalised wreath product `genWreath G`.

Permutations act on the left here and on the right in the written proof.
-/

open Equiv Function

noncomputable section

namespace WreathCycleIndex

variable {I : Type*} [PartialOrder I] {X : I → Type*}

/-- The families `(f i)` of functions `f i : (∏ j > i, X j) → G i`. -/
abbrev Family (G : ∀ i, Subgroup (Perm (X i))) := ∀ i, (∀ j : Set.Ioi i, X j) → G i

/-- The coordinates of a point above `i`. -/
abbrev restr (x : ∀ i, X i) (i : I) : ∀ j : Set.Ioi i, X j := fun j => x j

variable {G : ∀ i, Subgroup (Perm (X i))}

/-- The action of a family on `∏ i, X i`: the coordinate `x i` is moved by the value of `f i` at the
coordinates of `x` above `i`. -/
def Family.act (f : Family G) (x : ∀ i, X i) : ∀ i, X i :=
  fun i => (f i (restr x i) : Perm (X i)) (x i)

variable [Finite I]

/-- If the images of two points agree on an up-set, then the points agree there. -/
theorem Family.agree (f : Family G) {x x' : ∀ i, X i} {J : Set I} (hJ : IsUpperSet J)
    (h : ∀ j ∈ J, f.act x j = f.act x' j) : ∀ j ∈ J, x j = x' j := by
  intro i
  induction i using WellFoundedGT.induction with
  | _ i ih =>
    intro hi
    have h1 := h i hi
    have h2 : restr x i = restr x' i := funext fun l => ih l l.2 (hJ (le_of_lt l.2) hi)
    rw [Family.act, Family.act, h2] at h1
    exact (Equiv.injective _) h1

theorem Family.act_bijective (f : Family G) : Bijective f.act := by
  refine ⟨fun x x' h => funext fun i =>
    f.agree isUpperSet_univ (fun j _ => congrFun h j) i trivial, fun y => ?_⟩
  let F : ∀ i, (∀ j, j > i → X j) → X i := fun i r =>
    ((f i fun j => r j j.2 : G i) : Perm (X i))⁻¹ (y i)
  have hwf : WellFounded ((· > ·) : I → I → Prop) := wellFounded_gt
  refine ⟨hwf.fix F, funext fun i => ?_⟩
  rw [Family.act]
  conv_lhs => rw [hwf.fix_eq F i]
  exact Equiv.apply_symm_apply _ _

/-- The permutation of `∏ i, X i` given by a family. -/
def Family.toPerm (f : Family G) : Perm (∀ i, X i) := Equiv.ofBijective f.act f.act_bijective

@[simp] theorem Family.coe_toPerm (f : Family G) : ⇑f.toPerm = f.act := rfl

variable [∀ i, Nonempty (X i)]

open scoped Classical in
/-- A point with prescribed coordinates above `i`. -/
def extend {i : I} (z : ∀ j : Set.Ioi i, X j) : ∀ j, X j :=
  fun j => if h : i < j then z ⟨j, h⟩ else Classical.arbitrary _

omit [Finite I] in
theorem extend_apply {i : I} (z : ∀ j : Set.Ioi i, X j) (j : Set.Ioi i) : extend z j = z j := by
  have : i < (j : I) := j.2
  simp [extend, this]

variable (G) in
/-- The **generalised wreath product** of the permutation groups `G i` over the partially ordered set
`I`, as a permutation group on `∏ i, X i`. It consists of all permutations of the form
`x ↦ (f i (x restricted to {j | i < j}) (x i))_i`, where the functions `f i` with values in `G i` are
arbitrary. -/
def genWreath : Subgroup (Perm (∀ i, X i)) where
  carrier := {σ | ∃ f : Family G, ∀ x, σ x = f.act x}
  one_mem' := ⟨fun _ _ => 1, fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨f, hf⟩ ⟨f', hf'⟩
    refine ⟨fun i z => f i (restr (f'.act (extend z)) i) * f' i z, fun x => ?_⟩
    rw [Perm.mul_apply, hf, hf']
    funext i
    have h : restr (f'.act (extend (restr x i))) i = restr (f'.act x) i := by
      funext j
      have h1 : ∀ l : I, i < l → extend (restr x i) l = x l := fun l hl =>
        extend_apply (restr x i) ⟨l, hl⟩
      have h2 : restr (extend (restr x i)) (j : I) = restr x j :=
        funext fun l => h1 l (lt_trans j.2 l.2)
      change (f' j (restr (extend (restr x i)) j) : Perm (X j)) (extend (restr x i) j) = _
      rw [h2, h1 j j.2]
      rfl
    change _ = ((f i (restr (f'.act (extend (restr x i))) i) * f' i (restr x i) : G i) :
      Perm (X i)) (x i)
    rw [h]
    rfl
  inv_mem' := by
    rintro σ ⟨f, hf⟩
    refine ⟨fun i z => (f i (restr (σ⁻¹ (extend z)) i))⁻¹, fun y => ?_⟩
    have hs : ∀ y, f.act (σ⁻¹ y) = y := fun y => by rw [← hf]; exact σ.apply_symm_apply y
    funext i
    have h : restr (σ⁻¹ (extend (restr y i))) i = restr (σ⁻¹ y) i := by
      funext j
      refine f.agree (isUpperSet_Ioi i) (fun l hl => ?_) j j.2
      rw [hs, hs]
      exact extend_apply (restr y i) ⟨l, hl⟩
    change _ = ((f i (restr (σ⁻¹ (extend (restr y i))) i) : Perm (X i)))⁻¹ (y i)
    rw [h, Perm.eq_inv_iff_eq]
    exact congrFun (hs y) i

theorem mem_genWreath {σ : Perm (∀ i, X i)} :
    σ ∈ genWreath G ↔ ∃ f : Family G, ∀ x, σ x = f.act x := Iff.rfl

theorem Family.toPerm_mem (f : Family G) : f.toPerm ∈ genWreath G := ⟨f, fun _ => rfl⟩

theorem Family.toPerm_injective : Injective (Family.toPerm : Family G → Perm (∀ i, X i)) := by
  classical
  intro f f' h
  funext i z
  apply Subtype.ext
  ext a
  let x : ∀ j, X j := Function.update (extend z) i a
  have hz : restr x i = z := by
    funext j
    have : (j : I) ≠ i := (ne_of_lt j.2).symm
    change Function.update (extend z) i a j = _
    rw [Function.update_of_ne this, extend_apply]
  have ha : x i = a := by simp [x]
  have := congrFun (congrArg (fun σ : Perm (∀ i, X i) => (σ : (∀ i, X i) → ∀ i, X i) x) h) i
  simpa only [Family.coe_toPerm, Family.act, hz, ha] using this

/-- Different families give different permutations, so the generalised wreath product is in bijection
with the families. -/
def familyEquiv : Family G ≃ genWreath G :=
  Equiv.ofBijective (fun f => ⟨f.toPerm, f.toPerm_mem⟩)
    ⟨fun _ _ h => Family.toPerm_injective (congrArg Subtype.val h), by
      rintro ⟨σ, f, hf⟩
      exact ⟨f, Subtype.ext (Equiv.ext fun x => (hf x).symm)⟩⟩

end WreathCycleIndex
