import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.UpperLower.Basic
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# The wreath power along a linear order: algebra

Let `H` act on `Z`, let `o ∈ Z`, and let `U ≤ H` fix `o`.  For a linear order `Λ` the set `Ω` consists of
the functions `Λ → Z` that are `o` outside a finite set.  An index is a pair `(λ, s)`, where `s` is a
function of finite support on `{κ : κ > λ}`; we store `s` as an element of `Ω` with `s κ = o` for `κ ≤ λ`.
The group `N` consists of the families of labels `g : I → H` with `g i ∈ U` for all but finitely many
`i`.  It acts on `Ω` by `(g z) λ = g (λ, z|λ) (z λ)`.  This file contains Lemma 2 and the algebraic part
of Lemma 4 of the written proof.
-/

namespace SimpleElementaryGroupsRank

open Set

universe u

/-- The data of the wreath power: a faithful transitive action of `H` on a set `Z` with at least two
points, a point `o ∈ Z`, and a subgroup `U` that fixes `o`. -/
structure Base (H : Type u) [Group H] where
  Z : Type u
  [act : MulAction H Z]
  [faithful : FaithfulSMul H Z]
  [trans : MulAction.IsPretransitive H Z]
  [nontriv : Nontrivial Z]
  o : Z
  U : Subgroup H
  fix : ∀ u ∈ U, u • o = o

attribute [instance] Base.act Base.faithful Base.trans Base.nontriv

variable {H : Type u} [Group H] (Λ : Type) [LinearOrder Λ] (D : Base H)

/-- The set `Ω` of the functions `Λ → Z` of finite support. -/
structure Om : Type u where
  val : Λ → D.Z
  fin : {l | val l ≠ D.o}.Finite

variable {Λ D}

namespace Om

instance : CoeFun (Om Λ D) fun _ => Λ → D.Z := ⟨Om.val⟩

omit [LinearOrder Λ] in
@[ext] theorem ext {z w : Om Λ D} (h : ∀ l, z l = w l) : z = w := by
  cases z; cases w; congr; exact funext h

/-- The function with constant value `o`. -/
instance : Zero (Om Λ D) := ⟨⟨fun _ => D.o, by simp⟩⟩

omit [LinearOrder Λ] in
@[simp] theorem zero_apply (l : Λ) : (0 : Om Λ D) l = D.o := rfl

/-- The restriction `z|l` of `z` to `{k : k > l}`, extended by `o`. -/
def res (l : Λ) (z : Om Λ D) : Om Λ D :=
  ⟨fun k => if l < k then z k else D.o, z.2.subset fun k hk => by
    by_contra h
    exact hk (by rw [show z k = D.o from not_not.1 h, ite_self])⟩

theorem res_of_lt {l k : Λ} (h : l < k) (z : Om Λ D) : res l z k = z k := ite_eq_left h

theorem res_of_le {l k : Λ} (h : k ≤ l) (z : Om Λ D) : res l z k = D.o := ite_eq_right h.not_gt

/-- The function that agrees with `z` except for the value `c` at `l`. -/
def upd (z : Om Λ D) (l : Λ) (c : D.Z) : Om Λ D :=
  ⟨fun k => if k = l then c else z k, (z.2.union (finite_singleton l)).subset fun k hk => by
    by_cases h : k = l
    · exact .inr h
    · exact .inl fun h' => hk (by simp only [ite_eq_right h, h'])⟩

theorem upd_same (z : Om Λ D) (l : Λ) (c : D.Z) : upd z l c l = c := ite_eq_left rfl

theorem upd_ne (z : Om Λ D) {l k : Λ} (h : k ≠ l) (c : D.Z) : upd z l c k = z k := ite_eq_right h

end Om

variable (Λ D) in
/-- The set `I` of indices. -/
structure Idx : Type u where
  lev : Λ
  s : Om Λ D
  eq_o : ∀ k ≤ lev, s k = D.o

namespace Idx

/-- The index `(l, z|l)`. -/
def mk' (l : Λ) (z : Om Λ D) : Idx Λ D := ⟨l, Om.res l z, fun _ hk => Om.res_of_le hk z⟩

@[simp] theorem mk'_lev (l : Λ) (z : Om Λ D) : (mk' l z).lev = l := rfl

theorem mk'_eq {l : Λ} {z w : Om Λ D} : mk' l z = mk' l w ↔ ∀ k, l < k → z k = w k := by
  constructor
  · intro h k hk
    have := congrArg (fun i => i.s k) h
    simpa only [mk', Om.res_of_lt hk] using this
  · intro h
    have : Om.res l z = Om.res l w := by
      ext k
      rcases lt_or_ge l k with hk | hk
      · rw [Om.res_of_lt hk, Om.res_of_lt hk, h k hk]
      · rw [Om.res_of_le hk, Om.res_of_le hk]
    simp only [mk', this]

@[simp] theorem mk'_self (i : Idx Λ D) : mk' i.lev i.s = i := by
  obtain ⟨l, s, h⟩ := i
  have : Om.res l s = s := by
    ext k
    rcases lt_or_ge l k with hk | hk
    · rw [Om.res_of_lt hk]
    · rw [Om.res_of_le hk, h k hk]
  simp only [mk', this]

theorem mk'_res {l k : Λ} (h : l ≤ k) (z : Om Λ D) : mk' k (Om.res l z) = mk' k z :=
  mk'_eq.2 fun _ hm => Om.res_of_lt (h.trans_lt hm) z

theorem ne_of_lev {i j : Idx Λ D} (h : i.lev ≠ j.lev) : i ≠ j := fun h' => h (congrArg lev h')

/-- The cone of an index. -/
def cone (i : Idx Λ D) : Set (Om Λ D) := {z | mk' i.lev z = i}

theorem disjoint_cone {i j : Idx Λ D} (h : i ≠ j) (hl : i.lev = j.lev) :
    Disjoint i.cone j.cone := by
  refine disjoint_left.2 fun z hi hj => h ?_
  have hi : mk' i.lev z = i := hi
  have hj : mk' j.lev z = j := hj
  rw [← hi, ← hj, hl]

end Idx

variable (Λ D) in
/-- The set `N` of the families of labels. -/
structure NN : Type u where
  lab : Idx Λ D → H
  fin : {i | lab i ∉ D.U}.Finite

namespace NN

open Idx

instance : CoeFun (NN Λ D) fun _ => Idx Λ D → H := ⟨NN.lab⟩

@[ext] theorem ext {g h : NN Λ D} (w : ∀ i, g i = h i) : g = h := by
  cases g; cases h; congr; exact funext w

/-- The map `Ω → Ω` given by a family of labels. -/
def app (g : NN Λ D) (z : Om Λ D) : Om Λ D :=
  ⟨fun l => g (mk' l z) • z l, (z.2.union (g.2.image lev)).subset fun l hl => by
    by_contra h
    simp only [mem_union, not_or] at h
    have h1 : z l = D.o := not_not.1 h.1
    refine hl ?_
    rw [h1]
    exact D.fix _ (by_contra fun h' => h.2 ⟨mk' l z, h', rfl⟩)⟩

theorem app_apply (g : NN Λ D) (z : Om Λ D) (l : Λ) : app g z l = g (mk' l z) • z l := rfl

/-- The map `I → I` given by a family of labels. -/
def appI (g : NN Λ D) (i : Idx Λ D) : Idx Λ D := mk' i.lev (app g i.s)

@[simp] theorem appI_lev (g : NN Λ D) (i : Idx Λ D) : (appI g i).lev = i.lev := rfl

theorem appI_mk' (g : NN Λ D) (l : Λ) (z : Om Λ D) : appI g (mk' l z) = mk' l (app g z) := by
  refine mk'_eq.2 fun k hk => ?_
  have hk : l < k := hk
  change g (mk' k (Om.res l z)) • Om.res l z k = _
  rw [mk'_res hk.le, Om.res_of_lt hk]
  rfl

theorem eq_above_of_app {g : NN Λ D} {z w : Om Λ D} {S : Set Λ} (hS : IsUpperSet S)
    (h : ∀ l ∈ S, app g z l = app g w l) : ∀ l ∈ S, z l = w l := by
  by_contra hc
  push Not at hc
  obtain ⟨l₀, hl₀, hne⟩ := hc
  have hfin : {l | l ∈ S ∧ z l ≠ w l}.Finite := (z.2.union w.2).subset fun l hl => by
    by_contra h'
    simp only [mem_union, not_or] at h'
    exact hl.2 ((not_not.1 h'.1).trans (not_not.1 h'.2).symm)
  obtain ⟨l, hl, hmax⟩ := exists_max_image _ id hfin ⟨l₀, hl₀, hne⟩
  have h1 : mk' l z = mk' l w := mk'_eq.2 fun k hk => by
    by_contra h'
    exact absurd (hmax k ⟨hS hk.le hl.1, h'⟩) (not_le.2 hk)
  have h2 := h l hl.1
  rw [app_apply, app_apply, h1] at h2
  exact hl.2 (smul_left_cancel _ h2)

theorem app_surjective (g : NN Λ D) : Function.Surjective (app g) := by
  intro z'
  have key : ∀ F : Finset Λ, ∃ z : Om Λ D, (∀ l ∉ F, z l = D.o) ∧ ∀ l ∈ F, app g z l = z' l := by
    intro F
    induction F using Finset.induction_on_min with
    | empty => exact ⟨0, fun _ _ => rfl, by simp⟩
    | insert a F ha ih =>
      obtain ⟨z, hz, hz'⟩ := ih
      have haF : a ∉ F := fun h => lt_irrefl _ (ha a h)
      refine ⟨Om.upd z a ((g (mk' a z))⁻¹ • z' a), fun l hl => ?_, fun l hl => ?_⟩
      · rw [Finset.mem_insert, not_or] at hl
        rw [Om.upd_ne _ hl.1, hz l hl.2]
      · have hm : ∀ l ≥ a, mk' l (Om.upd z a ((g (mk' a z))⁻¹ • z' a)) = mk' l z := fun l hl =>
          mk'_eq.2 fun k hk => Om.upd_ne _ (hl.trans_lt hk).ne' _
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [app_apply, hm l le_rfl, Om.upd_same, smul_inv_smul]
        · rw [app_apply, hm l (ha l hl).le, Om.upd_ne _ (ha l hl).ne', ← hz' l hl]
          rfl
  let F := (z'.2.union (g.2.image lev)).toFinset
  obtain ⟨z, hz, hz'⟩ := key F
  refine ⟨z, Om.ext fun l => ?_⟩
  by_cases hl : l ∈ F
  · exact hz' l hl
  · rw [Finite.mem_toFinset, mem_union, not_or] at hl
    rw [app_apply, hz l (by rwa [Finite.mem_toFinset, mem_union, not_or]),
      show z' l = D.o from not_not.1 hl.1]
    exact D.fix _ (by_contra fun h' => hl.2 ⟨mk' l z, h', rfl⟩)

theorem appI_injective (g : NN Λ D) : Function.Injective (appI g) := by
  intro i j h
  have hl : i.lev = j.lev := by simpa using congrArg Idx.lev h
  rw [← mk'_self i, ← mk'_self j, appI_mk', appI_mk', hl, mk'_eq] at h
  rw [← mk'_self i, ← mk'_self j, hl]
  exact mk'_eq.2 (eq_above_of_app (isUpperSet_Ioi _) h)

theorem appI_surjective (g : NN Λ D) : Function.Surjective (appI g) := by
  intro i
  obtain ⟨z, hz⟩ := app_surjective g i.s
  exact ⟨mk' i.lev z, by rw [appI_mk', hz, mk'_self]⟩

/-- The permutation of `I` given by a family of labels. -/
noncomputable def permI (g : NN Λ D) : Equiv.Perm (Idx Λ D) :=
  .ofBijective (appI g) ⟨appI_injective g, appI_surjective g⟩

/-- Formula (1). -/
instance : Mul (NN Λ D) := ⟨fun g h => ⟨fun i => g (appI h i) * h i,
  ((g.2.preimage (appI_injective h).injOn).union h.2).subset fun i hi => by
    by_contra h'
    simp only [mem_union, not_or] at h'
    exact hi (D.U.mul_mem (not_not.1 h'.1) (not_not.1 h'.2))⟩⟩

instance : One (NN Λ D) := ⟨⟨fun _ => 1, by simp [D.U.one_mem]⟩⟩

noncomputable instance : Inv (NN Λ D) := ⟨fun g => ⟨fun i => (g ((permI g).symm i))⁻¹, by
  refine (g.2.preimage (permI g).symm.injective.injOn).subset fun i hi h => hi (D.U.inv_mem h)⟩⟩

theorem mul_lab (g h : NN Λ D) (i : Idx Λ D) : (g * h) i = g (appI h i) * h i := rfl

theorem app_mul (g h : NN Λ D) (z : Om Λ D) : app (g * h) z = app g (app h z) := by
  ext l
  rw [app_apply, app_apply, app_apply, mul_lab, mul_smul, appI_mk']

theorem appI_mul (g h : NN Λ D) (i : Idx Λ D) : appI (g * h) i = appI g (appI h i) := by
  conv_rhs => rw [← mk'_self i, appI_mk', appI_mk']
  rw [← app_mul]
  rfl

theorem app_one (z : Om Λ D) : app 1 z = z := Om.ext fun _ => one_smul H _

theorem appI_one (i : Idx Λ D) : appI 1 i = i := by rw [appI, app_one, mk'_self]

/-- **Lemma 2**, first part: `N` is a group. -/
noncomputable instance : Group (NN Λ D) := .ofLeftAxioms
  (fun g h k => by ext i; rw [mul_lab, mul_lab, mul_lab, mul_lab, appI_mul, mul_assoc])
  (fun g => by ext i; exact one_mul _)
  (fun g => by
    ext i
    rw [mul_lab]
    change (g ((permI g).symm (permI g i)))⁻¹ * g i = 1
    rw [Equiv.symm_apply_apply, inv_mul_cancel])

noncomputable instance : MulAction (NN Λ D) (Om Λ D) where
  smul := app
  one_smul := app_one
  mul_smul := app_mul

noncomputable instance : MulAction (NN Λ D) (Idx Λ D) where
  smul := appI
  one_smul := appI_one
  mul_smul := appI_mul

/-- The definition of the action on `Ω`. -/
theorem smul_apply (g : NN Λ D) (z : Om Λ D) (l : Λ) : (g • z) l = g (mk' l z) • z l := rfl

theorem smul_mk' (g : NN Λ D) (l : Λ) (z : Om Λ D) : g • mk' l z = mk' l (g • z) := appI_mk' g l z

@[simp] theorem smul_lev (g : NN Λ D) (i : Idx Λ D) : (g • i).lev = i.lev := rfl

/-- Formula (1), first part. -/
theorem mul_apply (g h : NN Λ D) (i : Idx Λ D) : (g * h) i = g (h • i) * h i := rfl

@[simp] theorem one_apply (i : Idx Λ D) : (1 : NN Λ D) i = 1 := rfl

/-- Formula (1), second part. -/
theorem inv_apply (g : NN Λ D) (i : Idx Λ D) : g⁻¹ i = (g (g⁻¹ • i))⁻¹ := by
  have h := mul_apply g g⁻¹ i
  rw [mul_inv_cancel, one_apply] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

/-- **Lemma 2**: `g Ω_i = Ω_{g i}`. -/
theorem smul_mem_cone (g : NN Λ D) (i : Idx Λ D) (z : Om Λ D) : g • z ∈ (g • i).cone ↔ z ∈ i.cone := by
  change mk' i.lev (g • z) = g • i ↔ mk' i.lev z = i
  rw [← smul_mk', smul_left_cancel_iff]

/-- The labels are determined by the permutation of `Ω`. -/
instance : FaithfulSMul (NN Λ D) (Om Λ D) := by
  refine ⟨fun {g h} hgh => ext fun i => FaithfulSMul.eq_of_smul_eq_smul (α := D.Z) fun c => ?_⟩
  have h1 : ∀ g : NN Λ D, (g • Om.upd i.s i.lev c) i.lev = g i • c := fun g => by
    rw [smul_apply, Om.upd_same]
    congr
    conv_rhs => rw [← mk'_self i]
    exact mk'_eq.2 fun k hk => Om.upd_ne _ hk.ne' _
  rw [← h1, ← h1, hgh]

theorem smul_eq_iff {g : NN Λ D} {i j : Idx Λ D} : g • i = j ↔
    i.lev = j.lev ∧ ∀ k, i.lev < k → g (mk' k i.s) • i.s k = j.s k := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun k hk => (Om.res_of_lt hk (g • i.s)).symm⟩
  · rintro ⟨h, h'⟩
    rw [← mk'_self j, ← h]
    exact mk'_eq.2 h'

theorem smul_eq_self {g : NN Λ D} {i : Idx Λ D} (h : ∀ k, i.lev < k → g (mk' k i.s) = 1) :
    g • i = i := smul_eq_iff.2 ⟨rfl, fun k hk => by rw [h k hk, one_smul]⟩

/-! ### Subgroups given by conditions on the labels at each level -/

/-- The subgroup of all `g` whose labels at level `l` lie in `V l`. -/
def lv (V : Λ → Subgroup H) : Subgroup (NN Λ D) where
  carrier := {g | ∀ i, g i ∈ V i.lev}
  one_mem' i := (V i.lev).one_mem
  mul_mem' {g h} hg hh i := by
    rw [mul_apply]
    exact (V i.lev).mul_mem (hg (h • i)) (hh i)
  inv_mem' {g} hg i := by
    rw [inv_apply]
    exact (V i.lev).inv_mem (hg (g⁻¹ • i))

/-- The subgroup `W` of all `g` with labels in `U`. -/
def wU (Λ : Type) [LinearOrder Λ] (D : Base H) : Subgroup (NN Λ D) := lv fun _ => D.U

/-- The homomorphism that keeps the labels at the levels above `l` and replaces all other labels by 1. -/
def above (l : Λ) : NN Λ D →* NN Λ D where
  toFun g := ⟨fun i => if l < i.lev then g i else 1, g.2.subset fun i hi h => hi (by
    split_ifs
    exacts [h, D.U.one_mem])⟩
  map_one' := by ext i; exact ite_self _
  map_mul' g h := by
    ext i
    rw [mul_apply]
    change (if l < i.lev then g (h • i) * h i else 1) = (if l < i.lev then g _ else 1) *
      (if l < i.lev then h i else 1)
    by_cases hi : l < i.lev
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      congr 2
      symm
      refine smul_eq_iff.2 ⟨rfl, fun k hk => ?_⟩
      change (if l < k then h (mk' k i.s) else 1) • i.s k = _
      rw [ite_eq_left (hi.trans hk)]
      exact (Om.res_of_lt hk (h • i.s)).symm
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, one_mul]

theorem above_apply (l : Λ) (g : NN Λ D) (i : Idx Λ D) :
    above l g i = if l < i.lev then g i else 1 := rfl

open Classical in
/-- The element with label `h` at `i` and label 1 elsewhere. -/
noncomputable def sgFun (i : Idx Λ D) (h : H) : NN Λ D :=
  ⟨fun j => if j = i then h else 1, (finite_singleton i).subset fun j hj => by
    by_contra h'
    exact hj (by rw [ite_eq_right (show ¬ j = i from h')]; exact D.U.one_mem)⟩

theorem sgFun_ne {i j : Idx Λ D} (hj : j ≠ i) (h : H) : sgFun i h j = 1 := ite_eq_right hj

theorem sgFun_same (i : Idx Λ D) (h : H) : sgFun i h i = h := ite_eq_left rfl

theorem sgFun_smul (i : Idx Λ D) (h : H) : sgFun i h • i = i :=
  smul_eq_self fun _ hk => sgFun_ne (ne_of_lev hk.ne') h

/-- The homomorphism `h ↦ h^[i]`, where `h^[i]` has label `h` at `i` and label 1 elsewhere. -/
noncomputable def sg (i : Idx Λ D) : H →* NN Λ D where
  toFun := sgFun i
  map_one' := by ext j; exact ite_self _
  map_mul' g h := by
    ext j
    rw [mul_apply]
    by_cases hj : j = i
    · subst hj
      rw [sgFun_smul, sgFun_same, sgFun_same, sgFun_same]
    · rw [sgFun_ne hj, sgFun_ne hj, sgFun_ne, one_mul]
      exact fun h' => hj (smul_left_cancel _ (h'.trans (sgFun_smul i h).symm))

theorem sg_same (i : Idx Λ D) (h : H) : sg i h i = h := sgFun_same i h

theorem sg_ne {i j : Idx Λ D} (hj : j ≠ i) (h : H) : sg i h j = 1 := sgFun_ne hj h

theorem sg_smul_self (i : Idx Λ D) (h : H) : sg i h • i = i :=
  smul_eq_self fun _ hk => sg_ne (ne_of_lev hk.ne') h

theorem sg_injective (i : Idx Λ D) : Function.Injective (sg i) := fun g h hgh => by
  rw [← sg_same i g, hgh, sg_same]

/-- Half of formula (2): `H^[i]` fixes the points outside the cone of `i`. -/
theorem sg_smul_of_notMem {i : Idx Λ D} {z : Om Λ D} (hz : z ∉ i.cone) (h : H) : sg i h • z = z := by
  ext l
  rw [smul_apply, sg_ne, one_smul]
  rintro rfl
  exact hz rfl

theorem sg_smul_apply {i : Idx Λ D} {z : Om Λ D} (hz : z ∈ i.cone) (h : H) :
    (sg i h • z) i.lev = h • z i.lev := by
  rw [smul_apply, show mk' i.lev z = i from hz, sg_same]

/-- Formula (2): `Ω_i` is the set of the points moved by `H^[i]`. -/
theorem mem_cone_iff {i : Idx Λ D} {z : Om Λ D} : z ∈ i.cone ↔ ∃ h, sg i h • z ≠ z := by
  refine ⟨fun hz => ?_, fun ⟨h, hh⟩ => by_contra fun hz => hh (sg_smul_of_notMem hz h)⟩
  obtain ⟨c, hc⟩ := exists_ne (z i.lev)
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H (z i.lev) c
  exact ⟨h, fun h' => hc (by rw [← sg_smul_apply hz, h'])⟩

/-- Formula (3), the label of a conjugate. -/
theorem conj_apply (g w : NN Λ D) (i : Idx Λ D) :
    (g * w * g⁻¹) (g • i) = g (w • i) * w i * (g i)⁻¹ := by
  rw [mul_apply, inv_apply, inv_smul_smul, mul_apply]

/-- Conjugation of `h^[k]` by an element whose labels at the levels up to that of `k` are 1. -/
theorem conj_sg {g : NN Λ D} {k : Idx Λ D} (hg : ∀ i : Idx Λ D, i.lev ≤ k.lev → g i = 1) (h : H) :
    g * sg k h * g⁻¹ = sg (g • k) h := by
  ext j
  obtain ⟨i, rfl⟩ := MulAction.surjective g j
  change (g * sg k h * g⁻¹) (g • i) = sg (g • k) h (g • i)
  rw [conj_apply]
  rcases lt_or_ge k.lev i.lev with hi | hi
  · have h1 : sg k h • i = i :=
      smul_eq_self fun m hm => sg_ne (ne_of_lev (hi.trans hm).ne') h
    rw [h1, sg_ne (ne_of_lev hi.ne'), mul_one, mul_inv_cancel, sg_ne]
    exact ne_of_lev hi.ne'
  · rw [hg (sg k h • i) hi, hg i hi, one_mul, inv_one, mul_one]
    by_cases hik : i = k
    · rw [hik, sg_same, sg_same]
    · rw [sg_ne hik, sg_ne fun h' => hik (smul_left_cancel _ h')]

/-! ### Lemma 4, algebraic part -/

/-- An element with prescribed value at a level `l` or at `0 ∈ Ω`, where `S` is a set of levels. -/
theorem exists_smul_zero (z : Om Λ D) (S : Set Λ) : ∃ g : NN Λ D, (∀ i, i.lev ∉ S → g i = 1) ∧
    ∀ l ∈ S, (g • (0 : Om Λ D)) l = z l := by
  classical
  choose h hh using fun l : Λ => MulAction.exists_smul_eq H D.o (z l)
  let a : Idx Λ D → H := fun i => if i.lev ∈ S ∧ z i.lev ≠ D.o ∧ i = mk' i.lev 0 then h i.lev else 1
  have ha : {i | a i ∉ D.U}.Finite := by
    refine (z.2.image fun l => mk' l (0 : Om Λ D)).subset fun i hi => ?_
    by_cases h' : i.lev ∈ S ∧ z i.lev ≠ D.o ∧ i = mk' i.lev 0
    · exact ⟨i.lev, h'.2.1, h'.2.2.symm⟩
    · exact absurd (by simp only [a, ite_eq_right h']; exact D.U.one_mem) hi
  refine ⟨⟨a, ha⟩, fun i hi => ite_eq_right fun h' => hi h'.1, fun l hl => ?_⟩
  rw [smul_apply]
  change a (mk' l 0) • D.o = z l
  by_cases hz : z l = D.o
  · rw [hz]
    simp [a, hz]
  · rw [show a (mk' l 0) = h l from ite_eq_left ⟨hl, hz, rfl⟩, hh]

/-- **Lemma 4 (1)**, first part. -/
instance : MulAction.IsPretransitive (NN Λ D) (Om Λ D) := by
  refine MulAction.isPretransitive_iff_base (0 : Om Λ D) |>.2 fun z => ?_
  obtain ⟨g, -, hg⟩ := exists_smul_zero z univ
  exact ⟨g, Om.ext fun l => hg l trivial⟩

/-- **Lemma 4 (1)**, second part. -/
theorem exists_smul_idx {i j : Idx Λ D} (h : i.lev = j.lev) :
    ∃ g : NN Λ D, g • i = j ∧ ∀ k : Idx Λ D, k.lev ≤ i.lev → g k = 1 := by
  have key : ∀ i : Idx Λ D, ∃ g : NN Λ D, g ∈ lv (fun l => if l ≤ i.lev then ⊥ else ⊤) ∧
      g • mk' i.lev (0 : Om Λ D) = i := by
    intro i
    obtain ⟨g, hg, hg'⟩ := exists_smul_zero i.s (Ioi i.lev)
    refine ⟨g, fun k => ?_, ?_⟩
    · change g k ∈ if k.lev ≤ i.lev then ⊥ else ⊤
      split_ifs with hk
      · exact hg k (not_lt.2 hk)
      · trivial
    · rw [smul_mk']
      conv_rhs => rw [← mk'_self i]
      exact mk'_eq.2 hg'
  obtain ⟨a, ha, ha'⟩ := key i
  obtain ⟨b, hb, hb'⟩ := key j
  rw [← h] at hb hb'
  refine ⟨b * a⁻¹, ?_, fun k hk => ?_⟩
  · rw [mul_smul, inv_smul_eq_iff.2 ha'.symm, hb']
  · have := mul_mem hb (inv_mem ha) k
    simpa [hk] using this

/-- An element with finitely many labels outside of `V`, where `V ≤ U`, is a product of an element with
labels in `V` and elements of the groups `H^[i]`. -/
theorem exists_mul_sg (V : Subgroup H) (g : NN Λ D) (hg : {i | g i ∉ V}.Finite) :
    ∃ w ∈ lv (fun _ => V), ∃ c ∈ ⨆ i : Idx Λ D, (sg i).range, g = w * c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, hg.toFinset.card ≤ n := ⟨_, le_rfl⟩
  induction n generalizing g with
  | zero =>
    refine ⟨g, fun i => ?_, 1, one_mem _, (mul_one g).symm⟩
    by_contra h
    exact Finset.card_ne_zero_of_mem (hg.mem_toFinset.2 h) (Nat.le_zero.1 hn)
  | succ n ih =>
    by_cases hne : hg.toFinset.Nonempty
    swap
    · refine ⟨g, fun i => ?_, 1, one_mem _, (mul_one g).symm⟩
      by_contra h
      exact hne ⟨i, hg.mem_toFinset.2 h⟩
    obtain ⟨i, hi⟩ := hne
    let k := sg i (g i)
    have hk : k • i = i := sg_smul_self i _
    have hk' : k⁻¹ • i = i := inv_smul_eq_iff.2 hk.symm
    have hlab : ∀ j, (g * k⁻¹) j ∉ V → k⁻¹ • j ∈ hg.toFinset.erase i := by
      intro j hj
      rw [Finset.mem_erase, Finite.mem_toFinset]
      have hij : k⁻¹ • j ≠ i := by
        intro h
        apply hj
        have : j = i := smul_left_cancel _ (h.trans hk'.symm)
        subst this
        rw [mul_apply, hk', inv_apply, hk', sg_same, mul_inv_cancel]
        exact V.one_mem
      refine ⟨hij, fun h => hj ?_⟩
      rw [mul_apply, inv_apply, sg_ne hij, inv_one, mul_one]
      exact h
    have hfin : {j | (g * k⁻¹) j ∉ V}.Finite :=
      ((hg.toFinset.erase i).finite_toSet.preimage (MulAction.injective k⁻¹).injOn).subset hlab
    have hle : hfin.toFinset.card ≤ n := by
      have h1 := Finset.card_le_card_of_injOn (s := hfin.toFinset) (t := hg.toFinset.erase i)
        (fun j => k⁻¹ • j) (fun j hj => hlab j (by simpa using hj)) (MulAction.injective k⁻¹).injOn
      rw [Finset.card_erase_of_mem hi] at h1
      omega
    obtain ⟨w, hw, c, hc, h⟩ := ih _ hfin hle
    exact ⟨w, hw, c * k, mul_mem hc (Subgroup.mem_iSup_of_mem i ⟨_, rfl⟩),
      by rw [← mul_assoc, ← h, inv_mul_cancel_right]⟩

end NN

end SimpleElementaryGroupsRank
