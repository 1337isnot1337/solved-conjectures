import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
A countable assignment to each finite point set. We close a set of edges under
the assignment by finite iteration. This replaces the elementary submodels
in the stable-core argument by an explicit hull, including at singular cardinals.
-/

namespace KomjathPeel

open Set Cardinal
universe u
variable {X : Type u}

/-- Only the finite inputs to the assignment are used. -/
structure Certificates (F : Set (Set X)) where
  D : Set X → Set (Set X)
  small : ∀ t, (D t).Countable
  witness : ∀ A ∈ F, ∀ S ⊆ A, S.Infinite → ∃ t ⊆ S, t.Finite ∧ A ∈ D t

def before (F : Set (Set X)) (r : Set X → Set X → Prop) (A : Set X) : Set X :=
  {x | ∃ B ∈ F, r B A ∧ x ∈ B}

structure Ordering (F : Set (Set X)) where
  r : Set X → Set X → Prop
  wf : WellFounded r
  cmp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → r A B ∨ r B A
  overlap : ∀ A ∈ F, (A ∩ before F r A).Finite

def Almost (F : Set (Set X)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Finite

variable {F : Set (Set X)} (c : Certificates F)

/-- Include only edges of the family, so each new edge has countably many points. -/
def grow (S : Set (Set X)) : Set (Set X) :=
  S ∪ {A | A ∈ F ∧ ∃ t ⊆ ⋃₀ S, t.Finite ∧ A ∈ c.D t}

def stage (S : Set (Set X)) : ℕ → Set (Set X)
  | 0 => S
  | n+1 => grow c (stage S n)

def hull (S : Set (Set X)) := ⋃ n, stage c S n

theorem stage_mono (S : Set (Set X)) : Monotone (stage c S) :=
  monotone_nat_of_le_succ fun _ _ ha => Or.inl ha

theorem hull_mono : Monotone (hull c) := by
  intro S T h
  apply iUnion_mono
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro A (ha | ⟨ha, t, ht, hf, hw⟩)
    · exact Or.inl (ih ha)
    · exact Or.inr ⟨ha, t, ht.trans (sUnion_mono ih), hf, hw⟩

theorem seed {S : Set (Set X)} : S ⊆ hull c S := subset_iUnion (stage c S) 0

/-- A finite subset of the union of increasing sets is in one set. -/
theorem bound {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {g : ι → Set X} (hg : Monotone g) {s : Set X} (hs : s.Finite)
    (h : ∀ x ∈ s, ∃ i, x ∈ g i) : ∃ i, s ⊆ g i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i, hi⟩ := ih fun x hx => h x (Or.inr hx)
    obtain ⟨j, hj⟩ := h a (mem_insert _ _)
    exact ⟨max i j, insert_subset (hg (le_max_right i j) hj)
      (hi.trans (hg (le_max_left i j)))⟩

theorem closed {S : Set (Set X)} {t A : Set X}
    (ht : t ⊆ ⋃₀ hull c S) (hf : t.Finite) (ha : A ∈ F) (hw : A ∈ c.D t) :
    A ∈ hull c S := by
  obtain ⟨n, hn⟩ := bound (g := fun n => ⋃₀ stage c S n)
    (fun _ _ h => sUnion_mono (stage_mono c S h)) hf (by
      intro x hx
      obtain ⟨B, hb, hxb⟩ := ht hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hb
      exact ⟨n, B, hn, hxb⟩)
  exact mem_iUnion.mpr ⟨n+1, Or.inr ⟨ha, t, hn, hf, hw⟩⟩

private theorem finite_pieces (S : Set X) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hs : #S ≤ κ) :
    #{t : Set X | t ⊆ S ∧ t.Finite} ≤ κ := by
  classical
  let f : Finset S → Set X := fun t => Subtype.val '' (t : Set S)
  have hsub : {t : Set X | t ⊆ S ∧ t.Finite} ⊆ range f := by
    rintro t ⟨ht, hf⟩
    have h := hf.preimage (Subtype.val_injective (p := (· ∈ S))).injOn
    refine ⟨h.toFinset, ?_⟩
    simpa only [f, Set.Finite.coe_toFinset] using
      (Set.image_preimage_eq_of_subset (f := @Subtype.val X (· ∈ S))
        (by simpa only [Subtype.range_val] using ht) : _ = t)
  refine (mk_le_mk_of_subset hsub).trans (mk_range_le.trans ?_)
  cases finite_or_infinite S with
  | inl h => exact mk_le_aleph0.trans hk
  | inr h => exact (mk_finset_of_infinite _).le.trans hs

theorem hull_small (hF : ∀ A ∈ F, A.Countable) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ)
    {S : Set (Set X)} (hS : S ⊆ F) (hs : #S ≤ κ) : #(hull c S) ≤ κ := by
  have h : ∀ n, stage c S n ⊆ F ∧ #(stage c S n) ≤ κ := by
    intro n
    induction n with
    | zero => exact ⟨hS, hs⟩
    | succ n ih =>
      let T := stage c S n
      have hu : #(⋃₀ T) ≤ κ :=
        (mk_sUnion_le T).trans <| (mul_le_mul' ih.2
          (ciSup_le' fun a : T => (le_aleph0_iff_set_countable.mpr
            (hF _ (ih.1 a.2))).trans hk)).trans (mul_eq_self hk).le
      let L := {t : Set X | t ⊆ ⋃₀ T ∧ t.Finite}
      have hw : #(⋃ t ∈ L, c.D t) ≤ κ := (mk_biUnion_le c.D L).trans <|
        (mul_le_mul' (finite_pieces _ κ hk hu)
          (ciSup_le' fun t : L => (le_aleph0_iff_set_countable.mpr
            (c.small t)).trans hk)).trans (mul_eq_self hk).le
      have hg : grow c T ⊆ T ∪ ⋃ t ∈ L, c.D t := by
        rintro A (ha | ⟨_, t, ht, hf, hd⟩)
        · exact Or.inl ha
        · exact Or.inr (mem_biUnion ⟨ht, hf⟩ hd)
      refine ⟨fun A ha => ha.elim (@ih.1 A) And.left, (mk_le_mk_of_subset hg).trans ?_⟩
      exact (mk_union_le _ _).trans ((add_le_add ih.2 hw).trans (add_eq_self hk).le)
  have hu : hull c S = ⋃ n : ULift.{u} ℕ, stage c S n.down := by
    ext A
    exact mem_iUnion.trans <| Iff.trans
      ⟨fun ⟨i, hi⟩ => ⟨⟨i⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i.down, hi⟩⟩ mem_iUnion.symm
  rw [hu]
  have hs' : #(ULift.{u} ℕ) ≤ κ := (mk_le_aleph0 (α := ULift.{u} ℕ)).trans hk
  have hc' : (⨆ i : ULift.{u} ℕ, #(stage c S i.down)) ≤ κ :=
    ciSup_le' fun i => (h i.down).2
  exact (mk_iUnion_le (fun n : ULift.{u} ℕ => stage c S n.down)).trans <|
    (mul_le_mul' hs' hc').trans (mul_eq_self hk).le

end KomjathPeel
