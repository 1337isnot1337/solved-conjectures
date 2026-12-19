import Conjectures.KomjathPeelRepair
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Data.Set.Card

/-!
The stable-core theorem for Komjáth's problem. The same assignment of
countable certificates works for all transfinite deletion stages.
-/

namespace KomjathPeel
open Set Cardinal OrdinalApprox
universe u
variable {X : Type u}

def through (F : Set (Set X)) (t : Set X) := {A ∈ F | t ⊆ A}

def peel : Set (Set X) →o Set (Set X) where
  toFun F := {A ∈ F | ∃ S ⊆ A, S.Infinite ∧
    ∀ t ⊆ S, t.Finite → ¬ (through F t).Countable}
  monotone' := by
    rintro F G h A ⟨ha, S, hs, hi, hw⟩
    exact ⟨h ha, S, hs, hi, fun t ht hf hc =>
      hw t ht hf (Set.Countable.mono (s₁ := through F t) (s₂ := through G t) (fun _ hb => ⟨h hb.1, hb.2⟩) hc)⟩

/-- Start at F. At a successor keep the edges with an infinite subset
whose finite pieces all have uncountable codegree. At limits intersect. -/
def remaining (F : Set (Set X)) : Ordinal.{u} → Set (Set X) := gfpApprox peel F

variable (F : Set (Set X))

theorem initial : remaining F 0 = F := gfpApprox_zero peel

theorem successor (a : Ordinal.{u}) : remaining F (a+1) = peel (remaining F a) :=
  gfpApprox_add_one peel (fun _ h => h.1) a

theorem limit {a : Ordinal.{u}} (ha : Order.IsSuccLimit a) :
    remaining F a = ⋂ b : Iio a, remaining F b := gfpApprox_of_isSuccLimit peel ha

theorem contained (a : Ordinal.{u}) : remaining F a ⊆ F := gfpApprox_le peel

/-- There is a stable stage strictly before the successor cardinal of the family. -/
theorem stabilizes :
    ∃ a < (Order.succ #F).ord, peel (remaining F a) = remaining F a := by
  classical
  let O := (Order.succ #F).ord
  let s := fun i : O.ToType => Ordinal.typein (α := O.ToType) LT.lt i
  by_contra h
  have pick : ∀ i, ∃ A : F, A.val ∈ remaining F (s i) ∧
      A.val ∉ peel (remaining F (s i)) := by
    intro i
    have hi : s i < O := by
      simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type (α := O.ToType) LT.lt i
    by_contra! hn
    exact h ⟨s i, hi, Set.Subset.antisymm (fun _ ha => ha.1)
      (fun A ha => hn ⟨A, contained F _ ha⟩ ha)⟩
  let f := fun i => (pick i).choose
  have diff {i j : O.ToType} (hij : i < j) : f i ≠ f j := by
    intro he
    have hi : (f i).val ∉ peel (remaining F (s i)) := (pick i).choose_spec.2
    have hj : (f j).val ∈ remaining F (s j) := (pick j).choose_spec.1
    rw [he] at hi
    exact hi (gfpApprox_le_apply_gfpApprox_of_lt peel (x := F)
      ((Ordinal.typein_lt_typein (α := O.ToType) LT.lt).mpr hij) hj)
  have hf : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => diff h he.symm) (le_of_not_gt fun h => diff h he)
  have hm := mk_le_of_injective hf
  rw [show #O.ToType = Order.succ #F from mk_ord_toType _] at hm
  exact (not_le_of_gt (Order.lt_succ #F)) hm

private theorem removal {A : Set X} {a : Ordinal.{u}} (ha : A ∈ F \ remaining F a) :
    ∃ b, A ∈ remaining F b ∧ A ∉ peel (remaining F b) := by
  classical
  obtain ⟨k, hk, hm⟩ := wellFounded_lt.has_min
    {k | A ∉ remaining F k} ⟨a, ha.2⟩
  by_contra h
  apply hk
  unfold remaining
  rw [gfpApprox]
  refine ⟨ha.1, ?_⟩
  apply Set.mem_iInter.mpr
  intro b
  apply Set.mem_iInter.mpr
  intro hb
  exact Classical.byContradiction fun hn =>
    h ⟨b, Classical.byContradiction fun h' => hm b h' hb, hn⟩

/-- Only the first stage at which the codegree becomes countable is used. -/
theorem certificates (a : Ordinal.{u}) : Nonempty (Certificates (F \ remaining F a)) := by
  classical
  let I := fun t => {b | (through (remaining F b) t).Countable}
  let D := fun t => if h : (I t).Nonempty then
    through (remaining F (wellFounded_lt.min (I t) h)) t else ∅
  refine ⟨⟨D, ?_, ?_⟩⟩
  · intro t
    unfold D
    split
    · exact wellFounded_lt.min_mem (I t) (by assumption)
    · exact Set.countable_empty
  intro A ha S hs hi
  obtain ⟨b, hb, hn⟩ := removal F ha
  have h : ∃ t ⊆ S, t.Finite ∧ (through (remaining F b) t).Countable := by
    by_contra! hh
    exact hn ⟨hb, S, hs, hi, hh⟩
  obtain ⟨t, ht, hf, hc⟩ := h
  refine ⟨t, ht, hf, ?_⟩
  have he : (I t).Nonempty := ⟨b, hc⟩
  have hl : wellFounded_lt.min (I t) he ≤ b :=
    le_of_not_gt (wellFounded_lt.not_lt_min (I t) (x := b) hc)
  simp only [D, dite_eq_left he]
  exact ⟨gfpApprox_anti_right peel hl hb, ht.trans hs⟩

theorem discarded_essential (ha : Almost F) (hc : ∀ A ∈ F, A.Countable) (a : Ordinal.{u}) :
    Essential (F \ remaining F a) :=
  disjointify (ordered (fun A hA B hB => ha A hA.1 B hB.1)
    (fun A hA => hc A hA.1) (certificates F a).some).some

/-- The equivalence holds through every stage, including the stable one. -/
theorem propertyB_iff (ha : Almost F) (hc : ∀ A ∈ F, A.Countable)
    (hi : ∀ A ∈ F, A.Infinite)
    (hn : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).ncard ≠ 1) (a : Ordinal.{u}) :
    Proper F ↔ Proper (remaining F a) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun A hA => hf A (contained F a hA)⟩
  intro hp
  have h : NoSingleton (remaining F a) (F \ remaining F a) := by
    intro A hA B hB x hx
    by_contra! hh
    have he : A ∩ B = {x} := Set.Subset.antisymm
      (fun y hy => Set.mem_singleton_iff.mpr (hh y hy)) (Set.singleton_subset_iff.mpr hx)
    apply hn A (contained F a hA) B hB.1 (fun e => hB.2 (e ▸ hA))
    rw [he, Set.ncard_singleton]
  obtain ⟨o⟩ := ordered (F := F \ remaining F a)
    (fun A hA B hB => ha A hA.1 B hB.1) (fun A hA => hc A hA.1) (certificates F a).some
  obtain ⟨f, hf⟩ := repair o (fun A hA => hi A hA.1) h hp
  refine ⟨f, fun A hA => hf A ?_⟩
  by_cases he : A ∈ remaining F a
  · exact Or.inl he
  exact Or.inr ⟨hA, he⟩

end KomjathPeel
