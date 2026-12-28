import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Disjointed
import Mathlib.Order.Interval.Finset.Fin

/-!
# Thin subsets of groups of cardinality `ℵ₁`: definitions and basic facts

`n`-thin subsets of a group, the reformulation (1.1) of the written proof, and the behaviour of
thin subsets under unions, inverses and injective homomorphisms.
-/

open Set

namespace ThinSubsetsAlephOne

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-- The subset `X` of a group is `n`-thin if for every finite `F` all but finitely many `x ∈ X`
satisfy `|({x} ∪ F x) ∩ X| ≤ n`. -/
def IsNThin (n : ℕ) (X : Set Γ) : Prop :=
  ∀ F : Finset Γ, {x | x ∈ X ∧ ¬ (({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ X).ncard ≤ n}.Finite

/-- `X` is a union of `n` thin subsets, that is, of `n` subsets that are `1`-thin. -/
def IsUnionOfThin (n : ℕ) (X : Set Γ) : Prop :=
  ∃ P : Fin n → Set Γ, (∀ i, IsNThin 1 (P i)) ∧ X = ⋃ i, P i

theorem orbit_finite (F : Finset Γ) (X : Set Γ) (x : Γ) :
    (({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ X).Finite :=
  ((finite_singleton x).union (F.finite_toSet.image _)).inter_of_left X

theorem IsNThin.mono {n : ℕ} {X Y : Set Γ} (h : IsNThin n Y) (hXY : X ⊆ Y) : IsNThin n X := by
  intro F
  refine (h F).subset ?_
  rintro x ⟨h1, h2⟩
  exact ⟨hXY h1, fun h3 => h2 ((ncard_le_ncard (inter_subset_inter_right _ hXY)
    (orbit_finite F Y x)).trans h3)⟩

/-- A union of `n` thin subsets is the same as a partition into `n` thin subsets, some of which
may be empty. -/
theorem isUnionOfThin_iff_partition {n : ℕ} {X : Set Γ} : IsUnionOfThin n X ↔
    ∃ P : Fin n → Set Γ, (∀ i, IsNThin 1 (P i)) ∧ X = ⋃ i, P i ∧
      Pairwise fun i j => Disjoint (P i) (P j) := by
  constructor
  · rintro ⟨P, h1, rfl⟩
    exact ⟨disjointed P, fun i => (h1 i).mono (disjointed_le P i), (iUnion_disjointed).symm,
      disjoint_disjointed P⟩
  · rintro ⟨P, h1, h2, -⟩
    exact ⟨P, h1, h2⟩

/-- (1.1) for thin sets. -/
theorem isNThin_one_iff {X : Set Γ} :
    IsNThin 1 X ↔ ∀ t : Γ, t ≠ 1 → {x | x ∈ X ∧ t * x ∈ X}.Finite := by
  constructor
  · intro h t ht
    refine (h {t}).subset ?_
    rintro x ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    have := (ncard_le_one (orbit_finite _ _ _)).mp h3 x ⟨.inl rfl, h1⟩ (t * x)
      ⟨.inr ⟨t, by simp, rfl⟩, h2⟩
    exact ht (right_eq_mul.mp this)
  · intro h F
    refine ((F.finite_toSet.subset (sep_subset _ fun t => t ≠ 1)).biUnion
      fun t ht => h t ht.2).subset ?_
    rintro x ⟨h1, h2⟩
    by_contra h3
    refine h2 ((ncard_le_one (orbit_finite _ _ _)).mpr ?_)
    have key : ∀ y ∈ ({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ X, y = x := by
      rintro _ ⟨rfl | ⟨t, ht, rfl⟩, hy⟩
      · rfl
      · by_contra hne
        exact h3 (mem_biUnion (show t ∈ {t ∈ (F : Set Γ) | t ≠ 1} from
          ⟨ht, by rintro rfl; simp at hne⟩) ⟨h1, hy⟩)
    exact fun a ha c hc => (key a ha).trans (key c hc).symm

/-- (1.1) for 2-thin sets. -/
theorem isNThin_two_iff {X : Set Γ} : IsNThin 2 X ↔ ∀ t t' : Γ, t ≠ 1 → t' ≠ 1 → t ≠ t' →
    ({x | x ∈ X ∧ t * x ∈ X} ∩ {x | x ∈ X ∧ t' * x ∈ X}).Finite := by
  classical
  constructor
  · intro h t t' ht ht' hne
    refine (h {t, t'}).subset ?_
    rintro x ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩
    refine ⟨h1, fun h4 => ?_⟩
    have h5 : ({x, t * x, t' * x} : Set Γ).ncard = 3 := by
      rw [ncard_eq_three]
      exact ⟨_, _, _, fun h => ht (right_eq_mul.mp h), fun h => ht' (right_eq_mul.mp h),
        fun h => hne (mul_right_cancel h), rfl⟩
    have h6 := ncard_le_ncard (s := {x, t * x, t' * x}) (by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨.inl rfl, h1⟩
      · exact ⟨.inr ⟨t, by simp, rfl⟩, h2⟩
      · exact ⟨.inr ⟨t', by simp, rfl⟩, h3⟩) (orbit_finite {t, t'} X x)
    omega
  · intro h F
    refine (((F ×ˢ F).finite_toSet.subset (sep_subset _
      fun p : Γ × Γ => p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2)).biUnion
      fun p hp => h p.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2).subset ?_
    rintro x ⟨h1, h2⟩
    by_contra h3
    apply h2
    by_cases h4 : ∃ t ∈ F, t ≠ 1 ∧ t * x ∈ X
    · obtain ⟨t, ht, ht1, htx⟩ := h4
      refine (ncard_le_ncard (t := {x, t * x}) ?_ (toFinite _)).trans (ncard_insert_le _ _ |>.trans (by simp))
      rintro _ ⟨rfl | ⟨t', ht', rfl⟩, hy⟩
      · exact .inl rfl
      · by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact h3 (mem_biUnion (x := (t, t')) ⟨by simpa using ⟨ht, ht'⟩, ht1,
          fun h => hne.1 (by simp only at h; simp [h]),
          fun h => hne.2 (by simp only at h; simp [h])⟩ ⟨⟨h1, htx⟩, ⟨h1, hy⟩⟩)
    · refine (ncard_le_ncard (t := {x}) ?_ (toFinite _)).trans (by simp)
      rintro _ ⟨rfl | ⟨t', ht', rfl⟩, hy⟩
      · rfl
      · by_contra hne
        exact h4 ⟨t', ht', by rintro rfl; simp at hne, hy⟩

/-- A union of `n` thin subsets is `n`-thin. -/
theorem IsUnionOfThin.isNThin {n : ℕ} {X : Set Γ} (h : IsUnionOfThin n X) : IsNThin n X := by
  classical
  obtain ⟨P, hP, rfl⟩ := h
  intro F
  let F' := insert 1 F
  have key : ∀ (i : Fin n) (p : Γ × Γ), p.1 ≠ p.2 →
      {x | p.1 * x ∈ P i ∧ p.2 * x ∈ P i}.Finite := by
    intro i p hp
    refine Set.Finite.of_finite_image ((isNThin_one_iff.mp (hP i) (p.2 * p.1⁻¹)
      (fun h => hp (mul_inv_eq_one.mp h).symm)).subset ?_) (mul_right_injective p.1).injOn
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, by simpa [mul_assoc] using h2⟩
  refine (finite_iUnion fun i => ((F' ×ˢ F').finite_toSet.subset
    (sep_subset _ fun p : Γ × Γ => p.1 ≠ p.2)).biUnion fun p hp => key i p hp.2).subset ?_
  rintro x ⟨-, h2⟩
  have hfin := orbit_finite F (⋃ i, P i) x
  have hc : ∀ y, ∃ i : Fin n, y ∈ ({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ ⋃ i, P i →
      y ∈ P i := by
    intro y
    by_cases hy : y ∈ ({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ ⋃ i, P i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy.2
      exact ⟨i, fun _ => hi⟩
    · have : n ≠ 0 := by
        rintro rfl
        simp at h2
      exact ⟨⟨0, Nat.pos_of_ne_zero this⟩, fun h => absurd h hy⟩
  choose c hc using hc
  rw [ncard_eq_toFinset_card _ hfin, not_le] at h2
  obtain ⟨y, hy, z, hz, hyz, hcc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.univ) (by rwa [Finset.card_univ, Fintype.card_fin]) (f := c) (fun _ _ => by simp)
  replace hy := (Finite.mem_toFinset _).mp hy
  replace hz := (Finite.mem_toFinset _).mp hz
  have key2 : ∀ y ∈ ({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ ⋃ i, P i, ∃ g ∈ F', y = g * x := by
    rintro _ ⟨rfl | ⟨t, ht, rfl⟩, -⟩
    · exact ⟨1, by simp [F'], by simp⟩
    · exact ⟨t, by simp only [F', Finset.mem_insert]; exact .inr ht, rfl⟩
  obtain ⟨g, hg, rfl⟩ := key2 y hy
  obtain ⟨g', hg', rfl⟩ := key2 z hz
  refine mem_iUnion.mpr ⟨c (g * x), mem_biUnion (x := (g, g'))
    ⟨by simpa using ⟨hg, hg'⟩, fun h => hyz (by simp only at h; rw [h])⟩
    ⟨hc _ hy, by rw [hcc]; exact hc _ hz⟩⟩

/-- Thinness is preserved and reflected by injective homomorphisms. -/
theorem isNThin_image_iff {n : ℕ} {X : Set Γ} (f : Γ →* Δ) (hf : Function.Injective f) :
    IsNThin n (f '' X) ↔ IsNThin n X := by
  classical
  constructor
  · intro h F
    refine Set.Finite.of_finite_image ((h (F.image f)).subset ?_) hf.injOn
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨x, h1, rfl⟩, fun h3 => h2 (le_trans (le_of_eq ?_) h3)⟩
    rw [← ncard_image_of_injective _ hf, image_inter hf, image_union, image_singleton]
    congr 3
    simp only [Finset.coe_image, image_image, map_mul]
  · intro h F
    refine ((h (F.preimage f hf.injOn)).image f).subset ?_
    rintro _ ⟨⟨x, h1, rfl⟩, h2⟩
    refine ⟨x, ⟨h1, fun h3 => h2 (le_trans (ncard_le_ncard (t := f '' _) ?_
      ((orbit_finite _ _ _).image f)) ((ncard_image_of_injective _ hf).trans_le h3))⟩, rfl⟩
    rintro _ ⟨h4 | ⟨t, ht, h4⟩, ⟨y, hy, rfl⟩⟩
    · exact ⟨x, ⟨.inl rfl, h1⟩, (h4 : f y = f x).symm⟩
    · refine ⟨y, ⟨.inr ⟨y * x⁻¹, ?_, by simp⟩, hy⟩, rfl⟩
      simp only at h4
      simpa [← h4] using ht

theorem isUnionOfThin_image {n : ℕ} {X : Set Γ} (f : Γ →* Δ) (hf : Function.Injective f)
    (h : IsUnionOfThin n X) : IsUnionOfThin n (f '' X) := by
  obtain ⟨P, h1, rfl⟩ := h
  exact ⟨fun i => f '' P i, fun i => (isNThin_image_iff f hf).mpr (h1 i), image_iUnion⟩

/-- The variant of `n`-thin sets with `x F` in place of `F x`. -/
def IsNThinRight (n : ℕ) (X : Set Γ) : Prop :=
  ∀ F : Finset Γ, {x | x ∈ X ∧ ¬ (({x} ∪ (fun g => x * g) '' (F : Set Γ)) ∩ X).ncard ≤ n}.Finite

open Pointwise in
/-- Passing from `F x` to `x F` replaces a set by the set of inverses. -/
theorem isNThinRight_inv_iff {n : ℕ} {X : Set Γ} : IsNThinRight n X⁻¹ ↔ IsNThin n X := by
  classical
  have key : ∀ (F : Finset Γ) (x : Γ),
      (({x⁻¹} ∪ (fun g => x⁻¹ * g) '' ((F.image (·⁻¹) : Finset Γ) : Set Γ)) ∩ X⁻¹) =
        (({x} ∪ (fun g => g * x) '' (F : Set Γ)) ∩ X)⁻¹ := by
    intro F x
    ext y
    simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_image, mem_inv, Finset.coe_image,
      exists_exists_and_eq_and, Finset.mem_coe]
    refine and_congr_left fun _ => or_congr (by rw [inv_eq_iff_eq_inv]) ?_
    refine exists_congr fun g => and_congr_right fun _ => ?_
    rw [← mul_inv_rev, inv_eq_iff_eq_inv]
  constructor
  · intro h F
    refine Set.Finite.of_finite_image ((h (F.image (·⁻¹))).subset ?_) inv_injective.injOn
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨by simpa using h1, ?_⟩
    rwa [key, ← image_inv_eq_inv, ncard_image_of_injective _ inv_injective]
  · intro h F
    refine Set.Finite.of_finite_image ((h (F.image (·⁻¹))).subset ?_) inv_injective.injOn
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1, ?_⟩
    have := key (F.image (·⁻¹)) x⁻¹
    rw [Finset.image_image] at this
    simp only [inv_inv, Function.comp_def, Finset.image_id'] at this
    rwa [this, ← image_inv_eq_inv, ncard_image_of_injective _ inv_injective] at h2

end ThinSubsetsAlephOne
