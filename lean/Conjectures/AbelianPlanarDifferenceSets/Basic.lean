import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Planar difference sets in finite abelian groups

Definitions (planar difference set, numerical multiplier group) and the elementary facts: the
order of the group, restriction to fixed subgroups, the coset bound, the parallelogram argument
and the translate preserved by every numerical multiplier.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

universe u

/-- `v x = x ^ 2 + x + 1`. -/
def v (x : ℕ) : ℕ := x ^ 2 + x + 1

variable {G : Type u} [AddCommGroup G]

/-- Every nonzero element has exactly one ordered representation as a difference from `D`. -/
def UniqueDifferences (D : Finset G) : Prop :=
  ∀ g : G, g ≠ 0 → ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g

/-- A planar difference set of order `n`: `n + 1` elements such that every nonzero element of the
group has exactly one ordered representation as a difference. -/
structure IsPlanarDifferenceSet (D : Finset G) (n : ℕ) : Prop where
  card_eq : #D = n + 1
  diff : UniqueDifferences D

/-- The numerical multiplier condition for a unit `t` modulo the exponent of `G`: the map
`x ↦ t x` takes `D` to a translate of `D`. -/
def IsMultiplier (D : Finset G) (t : (ZMod (AddMonoid.exponent G))ˣ) : Prop :=
  ∃ g : G, D.image (fun x => (t : ZMod (AddMonoid.exponent G)).val • x) = D.image (fun x => x + g)

theorem val_mul_smul (a b : ZMod (AddMonoid.exponent G)) (x : G) :
    (a * b).val • x = a.val • b.val • x := by
  rw [ZMod.val_mul, smul_smul]
  exact (AddMonoid.nsmul_eq_mod_exponent (n := a.val * b.val) x).symm

theorem val_one_smul (x : G) : (1 : ZMod (AddMonoid.exponent G)).val • x = x := by
  rcases eq_or_ne (AddMonoid.exponent G) 1 with h | h
  · have := AddMonoid.exp_eq_one_iff.1 h
    exact Subsingleton.elim _ _
  · rw [ZMod.val_one'' h, one_smul]

/-- The group of numerical multipliers of `D`, a subgroup of the units modulo the exponent. -/
def multiplierGroup (D : Finset G) : Subgroup (ZMod (AddMonoid.exponent G))ˣ where
  carrier := {t | IsMultiplier D t}
  one_mem' := ⟨0, by
    apply image_congr
    intro x _
    simp only [Units.val_one, val_one_smul, add_zero]⟩
  mul_mem' := by
    rintro a b ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g + (a : ZMod (AddMonoid.exponent G)).val • h, ?_⟩
    have e1 : D.image (fun x => ((a * b : (ZMod (AddMonoid.exponent G))ˣ) :
        ZMod (AddMonoid.exponent G)).val • x) =
        (D.image (fun x => (b : ZMod (AddMonoid.exponent G)).val • x)).image
          (fun x => (a : ZMod (AddMonoid.exponent G)).val • x) := by
      rw [image_image]
      apply image_congr
      intro x _
      simp only [Units.val_mul, val_mul_smul, Function.comp]
    have e2 : (D.image (fun x => x + h)).image
        (fun x => (a : ZMod (AddMonoid.exponent G)).val • x) =
        (D.image (fun x => (a : ZMod (AddMonoid.exponent G)).val • x)).image
          (fun x => x + (a : ZMod (AddMonoid.exponent G)).val • h) := by
      rw [image_image, image_image]
      apply image_congr
      intro x _
      simp only [Function.comp, smul_add]
    rw [e1, hh, e2, hg, image_image]
    apply image_congr
    intro x _
    simp only [Function.comp, add_assoc]
  inv_mem' := by
    rintro a ⟨g, hg⟩
    refine ⟨-(((a⁻¹ : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val • g), ?_⟩
    have h := congrArg (fun S => S.image (fun x =>
      ((a⁻¹ : (ZMod (AddMonoid.exponent G))ˣ) : ZMod (AddMonoid.exponent G)).val • x)) hg
    simp only [image_image] at h
    have e1 : D.image ((fun x => ((a⁻¹ : (ZMod (AddMonoid.exponent G))ˣ) :
        ZMod (AddMonoid.exponent G)).val • x) ∘
        fun x => (a : ZMod (AddMonoid.exponent G)).val • x) = D := by
      conv_rhs => rw [← image_id (s := D)]
      apply image_congr
      intro x _
      simp only [Function.comp, id, ← val_mul_smul, Units.inv_mul, val_one_smul]
    rw [e1] at h
    conv_rhs => rw [h, image_image]
    apply image_congr
    intro x _
    simp only [Function.comp, smul_add]
    abel

/-- `D` is mapped into itself by multiplication by `k`. -/
def Inv (D : Finset G) (k : ℕ) : Prop := ∀ d ∈ D, k • d ∈ D

theorem Inv.mul {D : Finset G} {a b : ℕ} (ha : Inv D a) (hb : Inv D b) : Inv D (a * b) :=
  fun d hd => by rw [mul_smul]; exact ha _ (hb d hd)

theorem Inv.one (D : Finset G) : Inv D 1 := fun d hd => by rwa [one_smul]

theorem Inv.pow {D : Finset G} {a : ℕ} (ha : Inv D a) (i : ℕ) : Inv D (a ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact Inv.one D
  | succ i ih => rw [pow_succ]; exact ih.mul ha

/-- The subgroup fixed by multiplication by `k`. -/
def Fix (G : Type u) [AddCommGroup G] (k : ℕ) : AddSubgroup G where
  carrier := {x | k • x = x}
  zero_mem' := smul_zero k
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [smul_add, ha, hb]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [smul_neg, ha]

theorem mem_Fix {k : ℕ} {x : G} : x ∈ Fix G k ↔ k • x = x := Iff.rfl

/-- A subgroup containing the two terms of every difference from `D` that it contains. -/
def Closed (D : Finset G) (F : AddSubgroup G) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → d - d' ∈ F → d ∈ F

theorem UniqueDifferences.eq {D : Finset G} (h : UniqueDifferences D) {a b c d : G} (ha : a ∈ D)
    (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) (hne : a ≠ b) (he : a - b = c - d) :
    a = c ∧ b = d := by
  have := (h (a - b) (sub_ne_zero.2 hne)).unique (y₁ := (a, b)) (y₂ := (c, d)) ⟨ha, hb, rfl⟩
    ⟨hc, hd, he.symm⟩
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem closed_Fix {D : Finset G} (h : UniqueDifferences D) {k : ℕ} (hk : Inv D k) :
    Closed D (Fix G k) := by
  intro d hd d' hd' hne hF
  rw [mem_Fix, smul_sub] at hF
  exact ((h.eq hd hd' (hk d hd) (hk d' hd') hne hF.symm).1).symm

theorem Closed.inf {D : Finset G} {E F : AddSubgroup G} (hE : Closed D E) (hF : Closed D F) :
    Closed D (E ⊓ F) := fun d hd d' hd' hne h => ⟨hE d hd d' hd' hne h.1, hF d hd d' hd' hne h.2⟩

/-- The part of `D` in the subgroup `F`. -/
noncomputable def res (F : AddSubgroup G) (D : Finset G) : Finset F := D.subtype (· ∈ F)

theorem mem_res {F : AddSubgroup G} {D : Finset G} {x : F} : x ∈ res F D ↔ (x : G) ∈ D :=
  mem_subtype

theorem card_res (F : AddSubgroup G) (D : Finset G) : #(res F D) = #(D.filter (· ∈ F)) :=
  card_subtype _ _

theorem UniqueDifferences.res {D : Finset G} (h : UniqueDifferences D) {F : AddSubgroup G}
    (hF : Closed D F) : UniqueDifferences (res F D) := by
  intro g hg
  have hg' : (g : G) ≠ 0 := fun h0 => hg (Subtype.ext h0)
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := h g hg'
  simp only at ha hb hab
  have hne : a ≠ b := fun e => hg' (by rw [← hab, e, sub_self])
  have hm : a - b ∈ F := hab ▸ g.2
  have haF := hF a ha b hb hne hm
  have hbF : b ∈ F := by
    have := F.sub_mem haF hm
    rwa [sub_sub_cancel] at this
  refine ⟨(⟨a, haF⟩, ⟨b, hbF⟩), ⟨mem_res.2 ha, mem_res.2 hb, Subtype.ext hab⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  have := huniq ((c : G), (d : G)) ⟨mem_res.1 hc, mem_res.1 hd, congrArg Subtype.val hcd⟩
  rw [Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

theorem Inv.res {D : Finset G} {k : ℕ} (h : Inv D k) (F : AddSubgroup G) : Inv (res F D) k :=
  fun d hd => mem_res.2 (by
    rw [AddSubgroup.coe_nsmul]
    exact h _ (mem_res.1 hd))

/-- Counting ordered differences. -/
theorem UniqueDifferences.card [Finite G] {D : Finset G} (h : UniqueDifferences D) :
    Nat.card G + #D = #D ^ 2 + 1 := by
  have := Fintype.ofFinite G
  have h1 : #(D.offDiag) = #(univ.erase (0 : G)) := by
    apply card_bij (fun p _ => p.1 - p.2)
    · rintro ⟨a, b⟩ hp
      rw [mem_offDiag] at hp
      exact mem_erase.2 ⟨sub_ne_zero.2 hp.2.2, mem_univ _⟩
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
      rw [mem_offDiag] at hp hq
      obtain ⟨h1, h2⟩ := h.eq hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 he
      exact Prod.ext h1 h2
    · intro g hg
      obtain ⟨p, ⟨h1, h2, h3⟩, -⟩ := h g (mem_erase.1 hg).1
      refine ⟨p, mem_offDiag.2 ⟨h1, h2, fun e => (mem_erase.1 hg).1 ?_⟩, h3⟩
      rw [← h3, e, sub_self]
  rw [offDiag_card, card_erase_of_mem (mem_univ _), card_univ] at h1
  rw [Nat.card_eq_fintype_card, sq]
  have h2 : 0 < Fintype.card G := Fintype.card_pos
  have h3 : #D ≤ #D * #D := Nat.le_mul_self _
  omega

theorem IsPlanarDifferenceSet.card_group [Finite G] {D : Finset G} {n : ℕ}
    (h : IsPlanarDifferenceSet D n) : Nat.card G = v n := by
  have := h.diff.card
  rw [h.card_eq] at this
  unfold v
  nlinarith

/-- A subgroup of order `v m` with `m ≥ 1` carries `m + 1` points. -/
theorem UniqueDifferences.card_eq_of_group [Finite G] {D : Finset G} (h : UniqueDifferences D)
    {m : ℕ} (hm : 1 ≤ m) (hG : Nat.card G = v m) : #D = m + 1 := by
  have h1 := h.card
  rw [hG] at h1
  unfold v at h1
  rcases lt_trichotomy #D (m + 1) with h2 | h2 | h2
  · rcases Nat.eq_zero_or_pos #D with h3 | h3
    · rw [h3] at h1; nlinarith
    · nlinarith
  · exact h2
  · nlinarith

/-- Each coset of a closed proper subgroup other than the subgroup contains at most one point. -/
theorem coset_bound [Finite G] {D : Finset G} {F : AddSubgroup G}
    (hF : Closed D F) : (#D - #(res F D) + 1) * Nat.card F ≤ Nat.card G := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ F)
  rw [card_res, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup F]
  apply Nat.mul_le_mul_right
  have h1 : #D - #(D.filter (· ∈ F)) = #(D.filter (· ∉ F)) := by
    have := card_filter_add_card_filter_not (s := D) (fun x => x ∈ F)
    omega
  have h2 : #(D.filter (· ∉ F)) ≤ #((univ : Finset (G ⧸ F)).erase 0) := by
    apply card_le_card_of_injOn (fun x : G => (x : G ⧸ F))
    · intro x hx
      have hx := (mem_filter.1 hx).2
      exact mem_coe.2 (mem_erase.2
        ⟨fun h => hx ((QuotientAddGroup.eq_zero_iff x).1 h), mem_univ _⟩)
    · intro x hx y hy hxy
      by_contra hne
      have hx := mem_filter.1 hx
      have hy := mem_filter.1 hy
      have h3 : x - y ∈ F := by
        have := (QuotientAddGroup.eq (s := F)).1 hxy
        have := F.neg_mem this
        convert this using 1
        abel
      exact hx.2 (hF x hx.1 y hy.1 hne h3)
  have h0 : 0 < Fintype.card (G ⧸ F) := Fintype.card_pos
  rw [card_erase_of_mem (mem_univ _), card_univ] at h2
  rw [Nat.card_eq_fintype_card]
  omega

/-- The parallelogram argument: if the points `d`, `s d`, `t d`, `s t d` form a parallelogram then
it is degenerate. -/
theorem parallelogram {D : Finset G} (h : UniqueDifferences D) {s t : ℕ} (hs : Inv D s)
    (ht : Inv D t) {d : G} (hd : d ∈ D) (he : s • t • d + d = s • d + t • d) :
    s • d = d ∨ t • d = d := by
  by_cases h1 : s • d = d
  · exact Or.inl h1
  · right
    have h2 : s • d - d = s • t • d - t • d := by
      rw [sub_eq_sub_iff_add_eq_add, he]
    exact (h.eq (hs d hd) hd (hs _ (ht d hd)) (ht d hd) h1 h2).2.symm

/-- Two planar orders with one dividing containment: `m ^ 2 ≤ n`. -/
theorem sq_le_of_closed [Finite G] {D : Finset G} {n m : ℕ} (h : IsPlanarDifferenceSet D n)
    {F : AddSubgroup G} (hF : Closed D F) (hm : 1 ≤ m) (hc : Nat.card F = v m)
    (hlt : m ≠ n) : m ^ 2 ≤ n := by
  have h1 := coset_bound hF
  have h2 := (h.diff.res hF).card_eq_of_group hm hc
  have h3 : #(res F D) ≤ #D := by rw [card_res]; exact card_filter_le _ _
  rw [h.card_group, hc, h2, h.card_eq] at h1
  rw [h2, h.card_eq] at h3
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [show m + k + 1 - (m + 1) + 1 = k + 1 by omega] at h1
  unfold v at h1
  have : k * m ^ 2 ≤ k * (m + k) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hk

section Translate

/-- Translation preserves unique differences. -/
theorem UniqueDifferences.translate {D : Finset G} (h : UniqueDifferences D) (g : G) :
    UniqueDifferences (D.image (fun x => x + g)) := by
  intro x hx
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := h x hx
  refine ⟨(a + g, b + g), ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · simpa using hab
  · rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hd
    have := huniq (c, d) ⟨by assumption, by assumption, by simpa using hcd⟩
    rw [Prod.mk.injEq] at this
    rw [this.1, this.2]

theorem IsPlanarDifferenceSet.translate {D : Finset G} {n : ℕ} (h : IsPlanarDifferenceSet D n)
    (g : G) : IsPlanarDifferenceSet (D.image (fun x => x + g)) n :=
  ⟨by rw [card_image_of_injective _ (add_left_injective g), h.card_eq], h.diff.translate g⟩

theorem isMultiplier_translate {D : Finset G} {t : (ZMod (AddMonoid.exponent G))ˣ} (g : G) :
    IsMultiplier (D.image (fun x => x + g)) t ↔ IsMultiplier D t := by
  have key : ∀ (D : Finset G) (g : G), IsMultiplier D t →
      IsMultiplier (D.image (fun x => x + g)) t := by
    rintro D g ⟨h, hh⟩
    refine ⟨h + (t : ZMod (AddMonoid.exponent G)).val • g - g, ?_⟩
    have e1 : (D.image (fun x => x + g)).image
        (fun x => (t : ZMod (AddMonoid.exponent G)).val • x) =
        (D.image (fun x => (t : ZMod (AddMonoid.exponent G)).val • x)).image
          (fun x => x + (t : ZMod (AddMonoid.exponent G)).val • g) := by
      rw [image_image, image_image]
      exact image_congr fun x _ => by simp only [Function.comp, smul_add]
    rw [e1, hh, image_image, image_image]
    apply image_congr
    intro x _
    simp only [Function.comp]
    abel
  refine ⟨fun h => ?_, key D g⟩
  have := key _ (-g) h
  rw [image_image] at this
  convert this using 1
  conv_lhs => rw [← image_id (s := D)]
  exact image_congr fun x _ => by simp

/-- Translates have the same numerical multipliers. -/
theorem multiplierGroup_translate (D : Finset G) (g : G) :
    multiplierGroup (D.image (fun x => x + g)) = multiplierGroup D := by
  ext t
  exact isMultiplier_translate g

/-- Some translate has elements with sum zero. -/
theorem exists_translate_sum_zero [Finite G] {D : Finset G} (h : UniqueDifferences D) :
    ∃ g : G, ∑ x ∈ D.image (fun x => x + g), x = 0 := by
  have h1 := h.card
  have hco : Nat.Coprime (Nat.card G) #D := by
    have : IsCoprime (Nat.card G : ℤ) (#D : ℤ) := by
      refine ⟨1, 1 - #D, ?_⟩
      have : (Nat.card G : ℤ) + #D = #D ^ 2 + 1 := by exact_mod_cast h1
      linear_combination this
    exact Nat.isCoprime_iff_coprime.1 this
  obtain ⟨g, hg⟩ := (nsmulCoprime hco).surjective (-∑ x ∈ D, x)
  refine ⟨g, ?_⟩
  rw [sum_image (fun a _ b _ hab => add_left_injective g hab), sum_add_distrib, sum_const]
  have : #D • g = -∑ x ∈ D, x := hg
  rw [this, add_neg_cancel]

/-- If the elements of `D` sum to zero, every numerical multiplier preserves `D`. -/
theorem inv_of_sum_zero [Finite G] {D : Finset G} (h : UniqueDifferences D)
    (hs : ∑ x ∈ D, x = 0) {t : (ZMod (AddMonoid.exponent G))ˣ} (ht : IsMultiplier D t) :
    Inv D (t : ZMod (AddMonoid.exponent G)).val := by
  obtain ⟨g, hg⟩ := ht
  have hinj : Function.Injective
      (fun x : G => (t : ZMod (AddMonoid.exponent G)).val • x) := by
    intro x y hxy
    have := congrArg (fun z => ((t⁻¹ : (ZMod (AddMonoid.exponent G))ˣ) :
      ZMod (AddMonoid.exponent G)).val • z) hxy
    simpa only [← val_mul_smul, Units.inv_mul, val_one_smul] using this
  have h1 : ∑ x ∈ D.image (fun x => (t : ZMod (AddMonoid.exponent G)).val • x), x = 0 := by
    rw [sum_image (fun a _ b _ hab => hinj hab), ← smul_sum, hs, smul_zero]
  rw [hg, sum_image (fun a _ b _ hab => add_left_injective g hab), sum_add_distrib, sum_const, hs,
    zero_add] at h1
  have h2 := h.card
  have hco : Nat.Coprime (Nat.card G) #D := by
    have : IsCoprime (Nat.card G : ℤ) (#D : ℤ) := by
      refine ⟨1, 1 - #D, ?_⟩
      have : (Nat.card G : ℤ) + #D = #D ^ 2 + 1 := by exact_mod_cast h2
      linear_combination this
    exact Nat.isCoprime_iff_coprime.1 this
  have hg0 : g = 0 := (nsmulCoprime hco).injective (by
    change #D • g = #D • (0 : G)
    rw [h1, smul_zero])
  intro d hd
  have := mem_image_of_mem (fun x => (t : ZMod (AddMonoid.exponent G)).val • x) hd
  rw [hg, hg0] at this
  simpa using this

/-- A single translate of `D` is preserved by all numerical multipliers. -/
theorem exists_normalized_translate [Finite G] {D : Finset G} (h : UniqueDifferences D) :
    ∃ g : G, ∀ t ∈ multiplierGroup D,
      Inv (D.image (fun x => x + g)) (t : ZMod (AddMonoid.exponent G)).val := by
  obtain ⟨g, hg⟩ := exists_translate_sum_zero h
  exact ⟨g, fun t ht => inv_of_sum_zero (h.translate g) hg ((isMultiplier_translate g).2 ht)⟩

end Translate

end AbelianPlanarDifferenceSets
