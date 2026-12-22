import Conjectures.TutteGrowth.Join
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Products over the classes of a partition

`cls r v` is the class of `v` as a finset and `classes r` is the finset of classes.  A class `X`
has the monomial `mono ζ X = ∏ x ∈ X, ζ x` and the factor `1 + c * mono ζ X`.  `rest c ζ r v` is the
product of the factors of all classes except that of `v`, and `rest₂ c ζ r v u` leaves out the
classes of `v` and `u`.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] {r r' : Setoid V} {v u x : V} {c : ℝ} {ζ ζ' : V → ℝ} {X : Finset V}

open scoped Classical in
/-- The class of `v`. -/
noncomputable def cls (r : Setoid V) (v : V) : Finset V := univ.filter (r v)

open scoped Classical in
/-- The classes of `r`. -/
noncomputable def classes (r : Setoid V) : Finset (Finset V) := univ.image (cls r)

/-- The product of the weights in `X`. -/
def mono (ζ : V → ℝ) (X : Finset V) : ℝ := ∏ x ∈ X, ζ x

/-- The factor of a class. -/
def fac (c : ℝ) (ζ : V → ℝ) (X : Finset V) : ℝ := 1 + c * mono ζ X

/-- The product of all factors. -/
noncomputable def full (c : ℝ) (ζ : V → ℝ) (r : Setoid V) : ℝ := ∏ X ∈ classes r, fac c ζ X

open scoped Classical in
/-- The product of the factors of the classes that do not contain `v`. -/
noncomputable def rest (c : ℝ) (ζ : V → ℝ) (r : Setoid V) (v : V) : ℝ :=
  ∏ X ∈ (classes r).erase (cls r v), fac c ζ X

open scoped Classical in
/-- The product of the factors of the classes that contain neither `v` nor `u`. -/
noncomputable def rest₂ (c : ℝ) (ζ : V → ℝ) (r : Setoid V) (v u : V) : ℝ :=
  ∏ X ∈ ((classes r).erase (cls r v)).erase (cls r u), fac c ζ X

@[simp] theorem mem_cls : x ∈ cls r v ↔ r v x := by simp [cls]

theorem ne_of_not_rel (h : ¬ r v x) : x ≠ v := by
  rintro rfl
  exact h (r.refl' _)

theorem self_mem_cls : v ∈ cls r v := mem_cls.2 (r.refl' v)

theorem cls_mem_classes : cls r v ∈ classes r := by simp [classes]

theorem mem_classes : X ∈ classes r ↔ ∃ v, cls r v = X := by simp [classes]

theorem cls_eq_iff : cls r v = cls r u ↔ r v u := by
  constructor
  · intro h
    exact mem_cls.1 (h ▸ self_mem_cls)
  · intro h
    ext x
    simp only [mem_cls]
    exact ⟨fun k => r.trans' (r.symm' h) k, fun k => r.trans' h k⟩

theorem cls_eq_of_mem (hX : X ∈ classes r) (hv : v ∈ X) : X = cls r v := by
  obtain ⟨u, rfl⟩ := mem_classes.1 hX
  exact cls_eq_iff.2 (mem_cls.1 hv)

theorem full_eq : full c ζ r = fac c ζ (cls r v) * rest c ζ r v := by
  classical
  exact (Finset.mul_prod_erase _ _ cls_mem_classes).symm

theorem rest_congr (h : r v u) : rest c ζ r v = rest c ζ r u := by
  rw [rest, rest, cls_eq_iff.2 h]

theorem rest₂_of_rel (h : r v u) : rest₂ c ζ r v u = rest c ζ r v := by
  classical
  rw [rest₂, ← cls_eq_iff.2 h, Finset.erase_eq_of_notMem (Finset.notMem_erase _ _), rest]

theorem rest₂_comm : rest₂ c ζ r v u = rest₂ c ζ r u v := by
  classical
  rw [rest₂, rest₂, Finset.erase_right_comm]

theorem rest_eq (h : ¬ r v u) : rest c ζ r v = fac c ζ (cls r u) * rest₂ c ζ r v u := by
  classical
  refine (Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨fun he => h ?_, cls_mem_classes⟩)).symm
  exact r.symm' (cls_eq_iff.1 he)

/-! ### Changing the weights -/

theorem mono_congr (h : ∀ x ∈ X, ζ x = ζ' x) : mono ζ X = mono ζ' X := Finset.prod_congr rfl h

theorem rest_congr_weight (h : ∀ x, ¬ r v x → ζ x = ζ' x) : rest c ζ r v = rest c ζ' r v := by
  classical
  refine Finset.prod_congr rfl fun X hX => ?_
  obtain ⟨hne, hX⟩ := Finset.mem_erase.1 hX
  rw [fac, fac, mono_congr fun x hx => h x fun hv => hne ?_]
  rw [cls_eq_of_mem hX hx]
  exact cls_eq_iff.2 (r.symm' hv)

theorem rest₂_congr_weight (h : ∀ x, ¬ r v x → ¬ r u x → ζ x = ζ' x) :
    rest₂ c ζ r v u = rest₂ c ζ' r v u := by
  classical
  refine Finset.prod_congr rfl fun X hX => ?_
  obtain ⟨hne, hX⟩ := Finset.mem_erase.1 hX
  obtain ⟨hne', hX⟩ := Finset.mem_erase.1 hX
  rw [fac, fac, mono_congr fun x hx => h x (fun hv => hne' ?_) fun hv => hne ?_] <;>
    rw [cls_eq_of_mem hX hx] <;> exact cls_eq_iff.2 (r.symm' hv)

variable [DecidableEq V]

theorem mono_update (hx : x ∈ X) (a : ℝ) :
    mono (Function.update ζ x (a * ζ x)) X = a * mono ζ X := by
  rw [mono, mono, ← Finset.mul_prod_erase _ _ hx, ← Finset.mul_prod_erase _ _ hx,
    Function.update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun y hy =>
    Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _

theorem mono_update_of_notMem (hx : x ∉ X) (a : ℝ) :
    mono (Function.update ζ x a) X = mono ζ X :=
  mono_congr fun _ hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _

theorem mono_update_zero (hx : x ∈ X) : mono (Function.update ζ x 0) X = 0 :=
  Finset.prod_eq_zero hx (Function.update_self ..)

/-! ### Gluing two classes -/

theorem cls_glue (h : r v x ∨ r u x) : cls (glue r v u) x = cls r v ∪ cls r u := by
  ext y
  simp only [mem_cls, Finset.mem_union]
  have hg : glue r v u v x := by
    rcases h with h | h
    · exact le_glue h
    · exact (glue r v u).trans' glue_rel (le_glue h)
  constructor
  · intro hy
    rcases glue_iff.1 ((glue r v u).trans' hg hy) with h | ⟨-, h⟩ | ⟨h, h'⟩
    · exact .inl h
    · exact .inr h
    · exact .inl h'
  · rintro (h' | h')
    · exact (glue r v u).trans' ((glue r v u).symm' hg) (le_glue h')
    · exact (glue r v u).trans' ((glue r v u).symm' hg)
        ((glue r v u).trans' glue_rel (le_glue h'))

theorem cls_glue_of_not (hv : ¬ r v x) (hu : ¬ r u x) : cls (glue r v u) x = cls r x := by
  ext y
  simp only [mem_cls]
  constructor
  · intro hy
    rcases glue_iff.1 hy with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (r.symm' h) hv
    · exact absurd (r.symm' h) hu
  · exact fun h => le_glue h

theorem mono_cls_glue (h : ¬ r v u) :
    mono ζ (cls (glue r v u) v) = mono ζ (cls r v) * mono ζ (cls r u) := by
  rw [cls_glue (.inl (r.refl' v)), mono, Finset.prod_union]
  · rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact h (r.trans' (mem_cls.1 hx) (r.symm' (mem_cls.1 hx')))

theorem rest_glue : rest c ζ (glue r v u) v = rest₂ c ζ r v u := by
  classical
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext X
  simp only [Finset.mem_erase, mem_classes]
  constructor
  · rintro ⟨hne, x, rfl⟩
    have hx : ¬ glue r v u v x := fun hx => hne (cls_eq_iff.2 ((glue r v u).symm' hx))
    have hv : ¬ r v x := fun h => hx (le_glue h)
    have hu : ¬ r u x := fun h => hx ((glue r v u).trans' glue_rel (le_glue h))
    rw [cls_glue_of_not hv hu]
    exact ⟨fun he => hu (r.symm' (cls_eq_iff.1 he)), fun he => hv (r.symm' (cls_eq_iff.1 he)), x, rfl⟩
  · rintro ⟨hu, hv, x, rfl⟩
    have hv' : ¬ r v x := fun h => hv (cls_eq_iff.2 (r.symm' h))
    have hu' : ¬ r u x := fun h => hu (cls_eq_iff.2 (r.symm' h))
    refine ⟨fun he => ?_, x, cls_glue_of_not hv' hu'⟩
    have hx : x ∈ cls (glue r v u) v := he ▸ self_mem_cls
    rw [cls_glue (.inl (r.refl' v)), Finset.mem_union, mem_cls, mem_cls] at hx
    exact hx.elim hv' hu'

end TutteGrowth
