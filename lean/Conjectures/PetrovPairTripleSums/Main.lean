/-
Sums of two and of three different elements of a finite set of integers.

For a finite set `A` of integers, `S k A` is the set of sums of `k` different
members of `A` and `W k A` is its size.  For `6 ≤ |A|` we have `W 2 A ≤ W 3 A`
(`two_le_three`), with strict inequality from seven elements on (`two_lt_three`).
Equality holds exactly for the translates of `{0, i, i+j, 3i+j, 3i+2j, 4i+2j}`
with `i, j > 0` (`eq_iff`), and `family_counts` gives the two counts there.

The proof translates `A` to have endpoints `0` and `D` and reduces the sums of two
interior elements modulo `D`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PetrovPairTripleSums

open Finset

/-! ### Sums of distinct elements -/

/-- The set of sums of `k` different elements of `A`. -/
def S (k : ℕ) (A : Finset ℤ) : Finset ℤ := (A.powersetCard k).image (fun T => ∑ x ∈ T, x)

/-- The number of different sums of `k` different elements of `A`. -/
def W (k : ℕ) (A : Finset ℤ) : ℕ := (S k A).card

lemma mem_S {k : ℕ} {A : Finset ℤ} {s : ℤ} :
    s ∈ S k A ↔ ∃ T ⊆ A, T.card = k ∧ ∑ x ∈ T, x = s := by
  simp [S, mem_powersetCard, and_assoc]

lemma S_zero (A : Finset ℤ) : S 0 A = {0} := by simp [S]

lemma S_one (A : Finset ℤ) : S 1 A = A := by
  ext s
  simp only [mem_S, card_eq_one]
  constructor
  · rintro ⟨T, hT, ⟨a, rfl⟩, rfl⟩
    simpa using hT
  · intro h
    exact ⟨{s}, by simpa using h, ⟨s, rfl⟩, by simp⟩

lemma mem_S_two {A : Finset ℤ} {s : ℤ} :
    s ∈ S 2 A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  rw [mem_S]
  constructor
  · rintro ⟨T, hT, h2, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    exact ⟨x, hT (by simp), y, hT (by simp), hxy, (sum_pair (f := fun z : ℤ => z) hxy).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨{x, y}, ?_, card_pair hxy, sum_pair hxy⟩
    simp [insert_subset_iff, hx, hy]

lemma mem_S_three {A : Finset ℤ} {s : ℤ} :
    s ∈ S 3 A ↔ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y + z = s := by
  rw [mem_S]
  constructor
  · rintro ⟨T, hT, h3, rfl⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h3
    refine ⟨x, hT (by simp), y, hT (by simp), z, hT (by simp), hxy, hxz, hyz, ?_⟩
    rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz, add_assoc]
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    refine ⟨{x, y, z}, by simp [insert_subset_iff, hx, hy, hz], ?_, ?_⟩
    · exact card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    · rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz, add_assoc]

lemma S_succ_insert (k : ℕ) {a : ℤ} {A : Finset ℤ} (ha : a ∉ A) :
    S (k + 1) (insert a A) = S (k + 1) A ∪ (S k A).image (a + ·) := by
  unfold S
  rw [powersetCard_succ_insert ha, image_union, image_image, image_image]
  congr 1
  apply image_congr
  intro T hT
  have : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
  simp [sum_insert this]

lemma S_image (k : ℕ) (A : Finset ℤ) (f g : ℤ → ℤ) (hf : Function.Injective f)
    (hg : ∀ T ⊆ A, T.card = k → ∑ x ∈ T, f x = g (∑ x ∈ T, x)) :
    S k (A.image f) = (S k A).image g := by
  unfold S
  have h1 : A.image f = A.map ⟨f, hf⟩ := (map_eq_image ⟨f, hf⟩ A).symm
  rw [h1, powersetCard_map, map_eq_image, image_image, image_image]
  apply image_congr
  intro T hT
  rw [mem_coe, mem_powersetCard] at hT
  simp only [Function.comp, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, sum_map,
    Function.Embedding.coeFn_mk]
  exact hg T hT.1 hT.2

lemma S_translate (k : ℕ) (A : Finset ℤ) (c : ℤ) :
    S k (A.image (c + ·)) = (S k A).image ((k : ℤ) * c + ·) := by
  apply S_image k A _ _ (add_right_injective c)
  intro T _ hT
  rw [sum_add_distrib, sum_const, hT, nsmul_eq_mul]

lemma W_translate (k : ℕ) (A : Finset ℤ) (c : ℤ) : W k (A.image (c + ·)) = W k A := by
  rw [W, S_translate, card_image_of_injective _ (add_right_injective _), W]

lemma W_neg (k : ℕ) (A : Finset ℤ) : W k (A.image (- ·)) = W k A := by
  rw [W, S_image k A (- ·) (- ·) neg_injective (fun T _ _ => sum_neg_distrib _),
    card_image_of_injective _ neg_injective, W]

/-! ### Pair sums in a finite cyclic group -/

section Cyclic

variable {D : ℕ}

/-- The sums of two different elements. -/
def R (B : Finset (ZMod D)) : Finset (ZMod D) := B.offDiag.image (fun p => p.1 + p.2)

/-- The difference set. -/
def L (B : Finset (ZMod D)) : Finset (ZMod D) := (B ×ˢ B).image (fun p => p.1 - p.2)

/-- The number of representations of `t` as a difference. -/
def rho (B : Finset (ZMod D)) (t : ZMod D) : ℕ := (B.filter (fun x => x - t ∈ B)).card

variable {B : Finset (ZMod D)}

lemma mem_R {v : ZMod D} : v ∈ R B ↔ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x + y = v := by
  simp only [R, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, h⟩, rfl⟩
    exact ⟨x, hx, y, hy, h, rfl⟩
  · rintro ⟨x, hx, y, hy, h, rfl⟩
    exact ⟨x, y, ⟨hx, hy, h⟩, rfl⟩

lemma add_mem_R {x y : ZMod D} (hx : x ∈ B) (hy : y ∈ B) (h : x ≠ y) : x + y ∈ R B :=
  mem_R.2 ⟨x, hx, y, hy, h, rfl⟩

lemma mem_L {t : ZMod D} : t ∈ L B ↔ ∃ x ∈ B, ∃ y ∈ B, x - y = t := by
  simp only [L, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩

lemma sub_mem_L {x y : ZMod D} (hx : x ∈ B) (hy : y ∈ B) : x - y ∈ L B :=
  mem_L.2 ⟨x, hx, y, hy, rfl⟩

lemma neg_mem_L {t : ZMod D} (ht : t ∈ L B) : -t ∈ L B := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_L.1 ht
  rw [neg_sub]
  exact sub_mem_L hy hx

lemma rho_neg (t : ZMod D) : rho B (-t) = rho B t := by
  unfold rho
  apply card_bij' (fun x _ => x + t) (fun x _ => x - t)
  · intro x hx
    simp only [mem_filter, sub_neg_eq_add] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x hx
    simp only [mem_filter, sub_neg_eq_add] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x _; ring
  · intro x _; ring

lemma add_mem_L_of_rho {t u : ZMod D} (h : B.card < rho B t + rho B u) : t + u ∈ L B := by
  rw [← rho_neg t] at h
  unfold rho at h
  have hu := card_union_add_card_inter (B.filter (fun x => x - -t ∈ B))
    (B.filter (fun x => x - u ∈ B))
  have hsub : (B.filter (fun x => x - -t ∈ B)) ∪ (B.filter (fun x => x - u ∈ B)) ⊆ B :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card hsub
  obtain ⟨z, hz⟩ : ((B.filter (fun x => x - -t ∈ B)) ∩ (B.filter (fun x => x - u ∈ B))).Nonempty := by
    rw [← card_pos]; omega
  simp only [mem_inter, mem_filter, sub_neg_eq_add] at hz
  have := sub_mem_L hz.1.2 hz.2.2
  rwa [show z + t - (z - u) = t + u by ring] at this

/-- The sums `x + y` with `y ≠ x`. -/
def star (B : Finset (ZMod D)) (x : ZMod D) : Finset (ZMod D) := (B.erase x).image (x + ·)

lemma card_star {x : ZMod D} (hx : x ∈ B) : (star B x).card = B.card - 1 := by
  rw [star, card_image_of_injective _ (add_right_injective x), card_erase_of_mem hx]

lemma star_subset {x : ZMod D} (hx : x ∈ B) : star B x ⊆ R B := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
  exact add_mem_R hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm

lemma card_star_inter_le_rho (x y : ZMod D) : (star B x ∩ star B y).card ≤ rho B (x - y) := by
  apply card_le_card_of_injOn (fun v => v - y)
  · intro v hv
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, star, mem_image] at hv
    obtain ⟨⟨b, hb, rfl⟩, b', hb', h⟩ := hv
    simp only [coe_filter, Set.mem_ofPred_eq]
    have h1 : x + b - y = b' := by linear_combination -h
    have h2 : x + b - y - (x - y) = b := by ring
    rw [h2, h1]
    exact ⟨mem_of_mem_erase hb', mem_of_mem_erase hb⟩
  · intro a _ b _ h
    exact sub_left_injective h

lemma le_card_star_inter [NeZero D] {x y : ZMod D} (hx : x ∈ B) (hy : y ∈ B) :
    2 * B.card - 2 - (R B).card ≤ (star B x ∩ star B y).card := by
  have h1 := card_union_add_card_inter (star B x) (star B y)
  have h2 := card_le_card (union_subset (star_subset hx) (star_subset hy))
  rw [card_star hx, card_star hy] at h1
  omega

lemma le_rho [NeZero D] {t : ZMod D} (ht : t ∈ L B) : 2 * B.card - 2 - (R B).card ≤ rho B t := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_L.1 ht
  exact (le_card_star_inter hx hy).trans (card_star_inter_le_rho x y)

lemma sum_rho (B : Finset (ZMod D)) :
    ∑ t ∈ (L B).erase 0, rho B t = B.card * B.card - B.card := by
  rw [← offDiag_card, card_eq_sum_card_fiberwise (f := fun p => p.1 - p.2) (t := (L B).erase 0)]
  · refine sum_congr rfl fun t ht => ?_
    have ht0 := ne_of_mem_erase ht
    unfold rho
    refine card_bij' (fun x _ => (x, x - t)) (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx
      simp only [mem_filter, mem_offDiag]
      refine ⟨⟨hx.1, hx.2, fun h => ht0 ?_⟩, by ring⟩
      linear_combination h
    · intro p hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      rw [show p.1 - t = p.2 by linear_combination hp.2]
      exact hp.1.2.1
    · intro x _; rfl
    · intro p hp
      rw [mem_filter] at hp
      refine Prod.ext rfl ?_
      show p.1 - t = p.2
      linear_combination hp.2
  · intro p hp
    rw [mem_coe, mem_offDiag] at hp
    rw [mem_coe, mem_erase]
    exact ⟨sub_ne_zero.2 hp.2.2, sub_mem_L hp.1 hp.2.1⟩

/-- A difference set closed under addition, as a subgroup. -/
def subgroupL [NeZero D] (B : Finset (ZMod D)) (h0 : B.Nonempty)
    (hadd : ∀ t ∈ L B, ∀ u ∈ L B, t + u ∈ L B) : AddSubgroup (ZMod D) where
  carrier := L B
  add_mem' ha hb := hadd _ ha _ hb
  zero_mem' := by
    obtain ⟨x, hx⟩ := h0
    simpa using sub_mem_L hx hx
  neg_mem' ha := neg_mem_L ha

lemma card_torsion_le [NeZero D] {k : ℕ} (hk : 0 < k) (s : Finset (ZMod D))
    (hs : ∀ x ∈ s, (k : ZMod D) * x = 0) : s.card ≤ k := by
  classical
  refine le_trans (card_le_card fun x hx => ?_)
    (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod D) hk)
  simp [nsmul_eq_mul, hs x hx]

lemma two_torsion_unique [NeZero D] {x y : ZMod D} (hx : x + x = 0) (hy : y + y = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  by_contra h
  have h3 : ({0, x, y} : Finset (ZMod D)).card = 3 :=
    card_eq_three.2 ⟨0, x, y, hx0.symm, hy0.symm, h, rfl⟩
  have := card_torsion_le (D := D) two_pos {0, x, y} (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simp
    · push_cast; linear_combination hx
    · push_cast; linear_combination hy)
  omega

/-- When there are few pair sums, the set lies in a coset `b + H` and its pair sums fill
`2 b + H`. -/
lemma dense_structure [NeZero D] (hm : 4 ≤ B.card) (hr : 2 * (R B).card + 4 < 3 * B.card) :
    ∃ b ∈ B, ∃ H : AddSubgroup (ZMod D), (∀ x ∈ B, x - b ∈ H) ∧
      (∀ v, v ∈ R B ↔ v - (b + b) ∈ H) ∧ B.card ≤ (R B).card := by
  classical
  have hne : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb⟩ := hne
  have hrho : ∀ t ∈ L B, B.card < 2 * rho B t := by
    intro t ht
    have := le_rho ht
    omega
  have hadd : ∀ t ∈ L B, ∀ u ∈ L B, t + u ∈ L B := by
    intro t ht u hu
    apply add_mem_L_of_rho
    have := hrho t ht
    have := hrho u hu
    omega
  set H := subgroupL B ⟨b, hb⟩ hadd with hH
  have hmem : ∀ x, x ∈ H ↔ x ∈ L B := fun x => Iff.rfl
  have h0L : (0 : ZMod D) ∈ L B := (hmem 0).1 H.zero_mem
  have hsize : (L B).card + 3 ≤ 2 * B.card := by
    have h1 : ((L B).erase 0).card * (B.card / 2 + 1) ≤ B.card * B.card - B.card := by
      rw [← sum_rho B, ← smul_eq_mul]
      apply card_nsmul_le_sum
      intro t ht
      have := hrho t (mem_of_mem_erase ht)
      omega
    rw [card_erase_of_mem h0L] at h1
    by_contra hcon
    have h2 : (2 * B.card - 3) * (B.card / 2 + 1) ≤ B.card * B.card - B.card :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) h1
    have h3 : B.card + 1 ≤ 2 * (B.card / 2 + 1) := by omega
    have h4 : (2 * B.card - 3) * (B.card + 1) ≤ 2 * (B.card * B.card - B.card) :=
      calc (2 * B.card - 3) * (B.card + 1) ≤ (2 * B.card - 3) * (2 * (B.card / 2 + 1)) :=
            Nat.mul_le_mul_left _ h3
        _ = 2 * ((2 * B.card - 3) * (B.card / 2 + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h5 : B.card ≤ B.card * B.card := Nat.le_mul_self _
    have h6 : 3 ≤ 2 * B.card := by omega
    zify [h5, h6] at h4
    nlinarith
  have hcoset : ∀ x ∈ B, x - b ∈ H := fun x hx => sub_mem_L hx hb
  have hRH : ∀ v, v ∈ R B ↔ v - (b + b) ∈ H := by
    intro v
    constructor
    · intro hv
      obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_R.1 hv
      have := H.add_mem (hcoset x hx) (hcoset y hy)
      rwa [show x - b + (y - b) = x + y - (b + b) by ring] at this
    · intro hv
      set T := B.filter (fun x => v - x ∈ B) with hT
      have hT3 : 3 ≤ T.card := by
        have hsub : B ∪ B.image (v - ·) ⊆ (L B).image (b + ·) := by
          intro x hx
          rw [mem_image]
          refine ⟨x - b, ?_, by ring⟩
          rcases mem_union.1 hx with hx | hx
          · exact hcoset x hx
          · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
            have := H.sub_mem hv (hcoset y hy)
            rwa [show v - (b + b) - (y - b) = v - y - b by ring] at this
        have h1 := card_le_card hsub
        rw [card_image_of_injective _ (add_right_injective b)] at h1
        have h2 := card_union_add_card_inter B (B.image (v - ·))
        rw [card_image_of_injective _ (sub_right_injective (b := v))] at h2
        have h3 : B ∩ B.image (v - ·) = T := by
          ext x
          simp only [mem_inter, mem_image, hT, mem_filter]
          constructor
          · rintro ⟨hx, y, hy, rfl⟩
            exact ⟨hx, by rwa [sub_sub_cancel]⟩
          · rintro ⟨hx, h⟩
            exact ⟨hx, v - x, h, sub_sub_cancel _ _⟩
        rw [h3] at h2
        omega
      obtain ⟨x, hxT, hx2⟩ : ∃ x ∈ T, x + x ≠ v := by
        by_contra hcon
        push Not at hcon
        obtain ⟨x0, hx0⟩ : T.Nonempty := card_pos.1 (by omega)
        have := card_torsion_le (D := D) two_pos (T.image (· - x0)) (by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          push_cast
          linear_combination hcon x hx - hcon x0 hx0)
        rw [card_image_of_injective _ sub_left_injective] at this
        omega
      rw [hT, mem_filter] at hxT
      have := add_mem_R hxT.1 hxT.2 (fun h => hx2 (by linear_combination h))
      rwa [add_sub_cancel] at this
  refine ⟨b, hb, H, hcoset, hRH, ?_⟩
  calc B.card ≤ ((R B).image (· - b)).card := by
        apply card_le_card
        intro x hx
        rw [mem_image]
        refine ⟨x + b, (hRH _).2 ?_, by ring⟩
        rw [show x + b - (b + b) = x - b by ring]
        exact hcoset x hx
    _ ≤ _ := card_image_le

/-! ### The borderline residue counts -/

/-- With no zero pair sum and no triple sum outside `R ∪ B`, every subgroup containing all
differences has at least `2 |B| - 1` elements. -/
lemma big_group [NeZero D] (hm : 4 ≤ B.card) (hB0 : (0 : ZMod D) ∉ B)
    (h0 : (0 : ZMod D) ∉ R B)
    (htr : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z → x + y + z ∈ R B ∨ x + y + z ∈ B)
    (s : Finset (ZMod D)) (H : AddSubgroup (ZMod D)) (hH : (H : Set (ZMod D)) = s)
    (hL : ∀ t ∈ L B, t ∈ H) : 2 * B.card - 1 ≤ s.card := by
  classical
  have hmem : ∀ x, x ∈ H ↔ x ∈ s := fun x => by rw [← SetLike.mem_coe, hH, mem_coe]
  obtain ⟨b, hb⟩ : B.Nonempty := card_pos.1 (by omega)
  have hcoset : ∀ x ∈ B, x - b ∈ H := fun x hx => hL _ (sub_mem_L hx hb)
  have h2b : b + b ∈ H := by
    by_contra hcon
    obtain ⟨T, hT, h3⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h3
    have hx : x ∈ B := hT (by simp)
    have hy : y ∈ B := hT (by simp)
    have hz : z ∈ B := hT (by simp)
    have h3b : x + y + z - (b + b + b) ∈ H := by
      have := H.add_mem (H.add_mem (hcoset x hx) (hcoset y hy)) (hcoset z hz)
      rwa [show x - b + (y - b) + (z - b) = x + y + z - (b + b + b) by ring] at this
    rcases htr x hx y hy z hz hxy hxz hyz with h | h
    · obtain ⟨u, hu, v, hv, _, huv⟩ := mem_R.1 h
      have h1 := H.sub_mem (H.add_mem (hcoset u hu) (hcoset v hv)) h3b
      rw [show u - b + (v - b) - (x + y + z - (b + b + b)) = b + (u + v - (x + y + z)) by ring,
        huv, sub_self, add_zero] at h1
      exact hcon (H.add_mem h1 h1)
    · apply hcon
      have h1 := H.sub_mem h3b (hcoset _ h)
      rwa [show x + y + z - (b + b + b) - (x + y + z - b) = -(b + b) by ring, neg_mem_iff] at h1
  have hsub : B ∪ B.image (- ·) ⊆ s.image (b + ·) := by
    intro x hx
    rw [mem_image]
    refine ⟨x - b, (hmem _).1 ?_, by ring⟩
    rcases mem_union.1 hx with hx | hx
    · exact hcoset x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have := H.neg_mem (H.add_mem (hcoset y hy) h2b)
      rwa [show -(y - b + (b + b)) = -y - b by ring] at this
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (add_right_injective b)] at h1
  have h2 := card_union_add_card_inter B (B.image (- ·))
  rw [card_image_of_injective _ neg_injective] at h2
  have h3 : (B ∩ B.image (- ·)).card ≤ 1 := by
    rw [card_le_one]
    have key : ∀ x ∈ B ∩ B.image (- ·), x + x = 0 ∧ x ≠ 0 := by
      intro x hx
      rw [mem_inter, mem_image] at hx
      obtain ⟨hx, y, hy, rfl⟩ := hx
      have : -y = y := by
        by_contra hne
        exact h0 (mem_R.2 ⟨_, hx, y, hy, hne, neg_add_cancel y⟩)
      refine ⟨by linear_combination this, fun h => hB0 ?_⟩
      rwa [neg_eq_zero.1 h] at hy
    intro x hx y hy
    exact two_torsion_unique (key x hx).1 (key y hy).1 (key x hx).2 (key y hy).2
  omega

/-- Six interior elements cannot have seven pair-sum residues. -/
lemma six_case [NeZero D] (hm : B.card = 6) (hr : (R B).card = 7)
    (hbig : ∀ H : AddSubgroup (ZMod D), (∀ t ∈ L B, t ∈ H) →
      ∀ s : Finset (ZMod D), (H : Set (ZMod D)) = s → 11 ≤ s.card) : False := by
  classical
  obtain ⟨b, hb⟩ : B.Nonempty := card_pos.1 (by omega)
  have h0L : (0 : ZMod D) ∈ L B := by simpa using sub_mem_L hb hb
  have hrho : ∀ t ∈ L B, 3 ≤ rho B t := by
    intro t ht
    have := le_rho ht
    omega
  have hsum : ∑ t ∈ (L B).erase 0, rho B t = 30 := by
    rw [sum_rho B, hm]
  have hle : ((L B).erase 0).card ≤ 10 := by
    have h1 : ((L B).erase 0).card • 3 ≤ ∑ t ∈ (L B).erase 0, rho B t :=
      card_nsmul_le_sum _ _ _ fun t ht => hrho t (mem_of_mem_erase ht)
    rw [hsum, smul_eq_mul] at h1
    omega
  have hne10 : ((L B).erase 0).card ≠ 10 := by
    -- ten nonzero differences would give six disjoint two-element subsets of `R`
    intro h10
    have hall : ∀ t ∈ (L B).erase 0, rho B t = 3 := by
      intro t ht
      by_contra hne
      have : ∑ _t ∈ (L B).erase 0, 3 < ∑ t ∈ (L B).erase 0, rho B t :=
        sum_lt_sum (fun u hu => hrho u (mem_of_mem_erase hu))
          ⟨t, ht, lt_of_le_of_ne (hrho t (mem_of_mem_erase ht)) (Ne.symm hne)⟩
      rw [sum_const, h10, hsum, smul_eq_mul] at this
      omega
    have hdisj : (B : Set (ZMod D)).PairwiseDisjoint (fun x => R B \ star B x) := by
      intro x hx y hy hxy
      rw [Function.onFun, disjoint_left]
      intro v hv hv'
      rw [mem_sdiff] at hv hv'
      have h3 : rho B (x - y) = 3 :=
        hall _ (mem_erase.2 ⟨sub_ne_zero.2 hxy, sub_mem_L hx hy⟩)
      have h4 := card_star_inter_le_rho (B := B) x y
      have h5 := card_union_add_card_inter (star B x) (star B y)
      rw [card_star hx, card_star hy] at h5
      have h6 : star B x ∪ star B y = R B :=
        eq_of_subset_of_card_le (union_subset (star_subset hx) (star_subset hy)) (by omega)
      rw [← h6, mem_union] at hv
      rcases hv.1 with h | h
      · exact hv.2 h
      · exact hv'.2 h
    have h7 := card_le_card (show B.biUnion (fun x => R B \ star B x) ⊆ R B from
      biUnion_subset.2 fun x _ => sdiff_subset)
    rw [card_biUnion hdisj, sum_congr rfl (g := fun _ => 2) (fun x hx => by
      rw [card_sdiff_of_subset (star_subset hx), card_star hx, hr, hm]), sum_const, hm,
      hr, smul_eq_mul] at h7
    omega
  have hLcard : (L B).card ≤ 10 := by
    rw [card_erase_of_mem h0L] at hle hne10
    omega
  -- the periods of the difference set
  let P : AddSubgroup (ZMod D) :=
    { carrier := {t | ∀ u ∈ L B, u + t ∈ L B}
      zero_mem' := fun u hu => by simpa using hu
      add_mem' := fun {x y} hx hy u hu => by
        rw [← add_assoc]; exact hy _ (hx u hu)
      neg_mem' := fun {x} hx u hu => by
        have h1 : (L B).image (· + x) = L B :=
          eq_of_subset_of_card_le (image_subset_iff.2 hx)
            (card_image_of_injective _ (add_left_injective x)).ge
        rw [← h1, mem_image] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        rwa [add_neg_cancel_right] }
  have hP : ∀ t, t ∈ P ↔ ∀ u ∈ L B, u + t ∈ L B := fun t => Iff.rfl
  have hPL : ∀ t ∈ P, t ∈ L B := fun t ht => by simpa using (hP t).1 ht 0 h0L
  have hLP : ∀ u ∈ L B, ∀ t ∈ P, u + t ∈ L B := fun u hu t ht => (hP t).1 ht u hu
  have hbigt : ∀ t ∈ L B, 3 < rho B t → t ∈ P := by
    intro t ht h3
    rw [hP]
    intro u hu
    apply add_mem_L_of_rho
    have := hrho u hu
    omega
  obtain ⟨t0, ht0, ht3⟩ : ∃ t ∈ (L B).erase 0, 3 < rho B t := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ t ∈ (L B).erase 0, rho B t ≤ ((L B).erase 0).card • 3 :=
      sum_le_card_nsmul _ _ _ hcon
    rw [hsum, smul_eq_mul] at h1
    omega
  have ht0P : t0 ∈ P := hbigt t0 (mem_of_mem_erase ht0) ht3
  obtain ⟨t1, ht1, ht1P⟩ : ∃ t ∈ L B, t ∉ P := by
    by_contra hcon
    push Not at hcon
    have hPs : (P : Set (ZMod D)) = (L B : Set (ZMod D)) :=
      Set.ext fun t => ⟨fun h => hPL t h, fun h => hcon t h⟩
    have := hbig P (fun t ht => hcon t ht) (L B) hPs
    omega
  have h3 : rho B t1 = 3 := by
    have := hrho t1 ht1
    by_contra hne
    exact ht1P (hbigt t1 ht1 (by omega))
  -- the quotient by the periods
  let f : ZMod D →+ ZMod D ⧸ P := QuotientAddGroup.mk' P
  have hf : ∀ x y, f x = f y ↔ x - y ∈ P := by
    intro x y
    show (x : ZMod D ⧸ P) = (y : ZMod D ⧸ P) ↔ _
    rw [QuotientAddGroup.eq, ← P.neg_mem_iff (x := x - y), neg_sub, neg_add_eq_sub]
  set p := Nat.card P with hp
  have hp2 : 2 ≤ p := by
    have : Nontrivial P := ⟨⟨⟨t0, ht0P⟩, 0, fun h => ne_of_mem_erase ht0 (by
      simpa using congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hpre : ∀ s : Finset (ZMod D ⧸ P),
      (univ.filter (fun x => f x ∈ s)).card = p * s.card := by
    intro s
    set Pf := univ.filter (fun x => x ∈ P) with hPf
    have hPfc : Pf.card = p := by
      rw [hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfiber : ∀ c ∈ s, ((univ.filter (fun x => f x ∈ s)).filter (fun x => f x = c)).card
        = p := by
      intro c hc
      obtain ⟨x0, hx0⟩ := QuotientAddGroup.mk'_surjective P c
      have hx0' : f x0 = c := hx0
      have : (univ.filter (fun x => f x ∈ s)).filter (fun x => f x = c)
          = Pf.image (x0 + ·) := by
        ext x
        simp only [hPf, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨x - x0, (hf _ _).1 (h.trans hx0'.symm), add_sub_cancel _ _⟩
        · rintro ⟨y, hy, rfl⟩
          have h : f (x0 + y) = c := by
            rw [← hx0', hf, add_sub_cancel_left]; exact hy
          exact ⟨h ▸ hc, h⟩
      rw [this, card_image_of_injective _ (add_right_injective x0), hPfc]
    rw [card_eq_sum_card_fiberwise (s := univ.filter (fun x => f x ∈ s)) (f := f) (t := s)
        (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2),
      sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  set C := B.image f with hC
  set CC := (C ×ˢ C).image (fun q => q.1 - q.2) with hCC
  have hmemCC : ∀ z, z ∈ CC ↔ ∃ u ∈ C, ∃ v ∈ C, u - v = z := by
    intro z
    simp only [hCC, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
  have hCCL : ∀ x, f x ∈ CC ↔ x ∈ L B := by
    intro x
    rw [hmemCC]
    constructor
    · rintro ⟨u, hu, v, hv, h⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
      rw [← map_sub, hf] at h
      have := hLP x (by
        have := hLP (y - z) (sub_mem_L hy hz) (x - (y - z)) (by
          rw [← neg_sub]; exact P.neg_mem h)
        rwa [add_sub_cancel] at this) 0 P.zero_mem
      simpa using this
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_L.1 hx
      exact ⟨f y, mem_image_of_mem _ hy, f z, mem_image_of_mem _ hz, (map_sub f _ _).symm⟩
  have hLsize : (L B).card = p * CC.card := by
    rw [← hpre CC]
    congr 1
    ext x
    simp [hCCL]
  -- `C - C` has no period, so it is at least `3/2` times as large as `C`
  have hC2 : 1 < C.card := by
    rw [one_lt_card]
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_L.1 ht1
    exact ⟨f y, mem_image_of_mem _ hy, f z, mem_image_of_mem _ hz, fun h => ht1P ((hf _ _).1 h)⟩
  have hgrow : 3 * C.card ≤ 2 * CC.card := by
    by_contra hcon
    have hover : ∀ z ∈ CC, C.card < 2 * (C.filter (fun w => w - z ∈ C)).card := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := (hmemCC z).1 hz
      have h1 := card_union_add_card_inter (C.image (u - ·)) (C.image (v - ·))
      rw [card_image_of_injective _ (sub_right_injective (b := u)),
        card_image_of_injective _ (sub_right_injective (b := v))] at h1
      have h2 : (C.image (u - ·) ∪ C.image (v - ·)).card ≤ CC.card := by
        apply card_le_card
        intro w hw
        rcases mem_union.1 hw with h | h <;> obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        · exact (hmemCC _).2 ⟨u, hu, c, hc, rfl⟩
        · exact (hmemCC _).2 ⟨v, hv, c, hc, rfl⟩
      have h3 : (C.image (u - ·) ∩ C.image (v - ·)).card ≤
          (C.filter (fun w => w - (u - v) ∈ C)).card := by
        apply card_le_card_of_injOn (fun w => u - w)
        · intro w hw
          rw [mem_coe, mem_inter, mem_image, mem_image] at hw
          obtain ⟨⟨c, hc, rfl⟩, c', hc', h⟩ := hw
          rw [mem_coe, mem_filter]; dsimp only; rw [sub_sub_cancel]
          refine ⟨hc, ?_⟩
          rwa [show c - (u - v) = c' by rw [sub_eq_iff_eq_add] at h; rw [h]; abel]
        · exact (sub_right_injective (b := u)).injOn
      omega
    have hadd : ∀ z ∈ CC, ∀ z' ∈ CC, z + z' ∈ CC := by
      intro z hz z' hz'
      have h1 := hover (-z) (by
        obtain ⟨u, hu, v, hv, rfl⟩ := (hmemCC z).1 hz
        exact (hmemCC _).2 ⟨v, hv, u, hu, (neg_sub _ _).symm⟩)
      have h2 := hover z' hz'
      have h3 := card_union_add_card_inter (C.filter (fun w => w - -z ∈ C))
        (C.filter (fun w => w - z' ∈ C))
      have h4 := card_le_card (show C.filter (fun w => w - -z ∈ C) ∪
        C.filter (fun w => w - z' ∈ C) ⊆ C from
        union_subset (filter_subset _ _) (filter_subset _ _))
      obtain ⟨w, hw⟩ : (C.filter (fun w => w - -z ∈ C) ∩
          C.filter (fun w => w - z' ∈ C)).Nonempty := by
        rw [← card_pos]; omega
      simp only [mem_inter, mem_filter, sub_neg_eq_add] at hw
      exact (hmemCC _).2 ⟨_, hw.1.2, _, hw.2.2, by abel⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hC2
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective P (x - y)
    have hgL : g ∈ L B := by
      rw [← hCCL, show f g = x - y from hg, hmemCC]
      exact ⟨x, hx, y, hy, rfl⟩
    have hgP : g ∈ P := by
      rw [hP]
      intro u hu
      rw [← hCCL, map_add]
      refine hadd _ ((hCCL u).2 hu) _ ((hCCL g).2 hgL)
    apply hxy
    rw [← sub_eq_zero, ← hg]
    exact (QuotientAddGroup.eq_zero_iff g).2 hgP
  have hsubpre : B ⊆ univ.filter (fun x => f x ∈ C) := fun x hx =>
    mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hx⟩
  have h6 : 6 ≤ p * C.card := by
    rw [← hm, ← hpre C]
    exact card_le_card hsubpre
  have h9 : 3 * (p * C.card) ≤ 2 * (p * CC.card) := by
    have := Nat.mul_le_mul_left p hgrow
    linarith
  have hpa : p * C.card = 6 := by omega
  have hfull : B = univ.filter (fun x => f x ∈ C) :=
    eq_of_subset_of_card_le hsubpre (by rw [hpre, hpa, hm])
  have hBP : ∀ x ∈ B, ∀ t ∈ P, x + t ∈ B := by
    intro x hx t ht
    rw [hfull, mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [map_add, show f t = 0 from (QuotientAddGroup.eq_zero_iff t).2 ht, add_zero]
    exact hx.2
  have hdvd : p ∣ rho B t1 := by
    refine ⟨((B.filter (fun x => x - t1 ∈ B)).image f).card, ?_⟩
    rw [← hpre]
    unfold rho
    congr 1
    ext x
    rw [mem_filter (s := univ), mem_image]
    constructor
    · intro hx
      exact ⟨mem_univ _, x, hx, rfl⟩
    · rintro ⟨-, y, hy, h⟩
      rw [hf] at h
      rw [mem_filter] at hy ⊢
      have hxy : x - y ∈ P := by rw [← neg_sub]; exact P.neg_mem h
      constructor
      · simpa using hBP y hy.1 _ hxy
      · have := hBP _ hy.2 _ hxy
        rwa [show y - t1 + (x - y) = x - t1 by ring] at this
  have hp3 : p = 3 := by
    rw [h3] at hdvd
    exact (Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left (by omega)
  have ha : C.card = 2 := by rw [hp3] at hpa; omega
  obtain ⟨u, v, huv, hCuv⟩ := card_eq_two.1 ha
  -- three different cosets of pair sums, each filled
  have hne : u + u ≠ v + v := by
    intro h
    have h1 : CC ⊆ {0, u - v} := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := (hmemCC z).1 hz
      rw [hCuv, mem_insert, mem_singleton] at hx hy
      rw [mem_insert, mem_singleton]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (sub_self _)
      · exact Or.inr rfl
      · right; rw [sub_eq_sub_iff_add_eq_add]; exact h.symm
      · exact Or.inl (sub_self _)
    have := (card_le_card h1).trans card_le_two
    omega
  have hfib : ∀ c ∈ C, ∀ x, f x = c → x ∈ B := by
    intro c hc x hx
    rw [hfull, mem_filter]
    exact ⟨mem_univ _, hx ▸ hc⟩
  have huC : u ∈ C := by rw [hCuv]; simp
  have hvC : v ∈ C := by rw [hCuv]; simp
  have hR : univ.filter (fun z => f z ∈ ({u + u, v + v, u + v} : Finset _)) ⊆ R B := by
    have hsame : ∀ c ∈ C, ∀ z, f z = c + c → z ∈ R B := by
      intro c hc z hz
      set F := univ.filter (fun x => f x ∈ ({c} : Finset _)) with hF
      have hF3 : F.card = 3 := by rw [hF, hpre, hp3]; rfl
      have hFm : ∀ x, x ∈ F ↔ f x = c := fun x => by simp [hF]
      obtain ⟨x, hxF, hx2⟩ : ∃ x ∈ F, x + x ≠ z := by
        by_contra hcon
        push Not at hcon
        obtain ⟨x1, hx1, x2, hx2, h12⟩ := one_lt_card.1 (show 1 < F.card by omega)
        have h4 : (x1 - x2) + (x1 - x2) = 0 := by
          linear_combination hcon x1 hx1 - hcon x2 hx2
        have h5 : x1 - x2 ∈ P := (hf _ _).1 (by rw [(hFm _).1 hx1, (hFm _).1 hx2])
        have h7 := addOrderOf_dvd_natCard (⟨x1 - x2, h5⟩ : P)
        rw [← hp, hp3, AddSubgroup.addOrderOf_mk] at h7
        have h8 : addOrderOf (x1 - x2) ∣ 2 :=
          addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h4)
        have h9' := Nat.dvd_gcd h7 h8
        rw [show Nat.gcd 3 2 = 1 by rfl, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff,
          sub_eq_zero] at h9'
        exact h12 h9'
      have hx := (hFm x).1 hxF
      have hzx : f (z - x) = c := by rw [map_sub, hz, hx, add_sub_cancel_right]
      have := add_mem_R (hfib c hc x hx) (hfib c hc _ hzx) (fun h => hx2 (by
        linear_combination h))
      rwa [add_sub_cancel] at this
    intro z hz
    rw [mem_filter] at hz
    simp only [mem_univ, true_and, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz
    · exact hsame u huC z hz
    · exact hsame v hvC z hz
    · obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective P u
      have hx' : f x = u := hx
      have hzx : f (z - x) = v := by rw [map_sub, hz, hx', add_sub_cancel_left]
      have := add_mem_R (hfib u huC x hx') (hfib v hvC _ hzx) (fun h => huv (by
        rw [← hx', ← hzx, ← h]))
      rwa [add_sub_cancel] at this
  have h3set : ({u + u, v + v, u + v} : Finset (ZMod D ⧸ P)).card = 3 :=
    card_eq_three.2 ⟨_, _, _, hne, fun h => huv (add_left_cancel h),
      fun h => huv (add_right_cancel h).symm, rfl⟩
  have := card_le_card hR
  rw [hpre, h3set, hp3, hr] at this
  omega

/-! ### Representations of the pair sums, for four or five elements -/

lemma R_eq_image_powersetCard (B : Finset (ZMod D)) :
    R B = (B.powersetCard 2).image (fun T => ∑ x ∈ T, x) := by
  ext v
  rw [mem_R, mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨{x, y}, mem_powersetCard.2 ⟨by simp [insert_subset_iff, hx, hy], card_pair hxy⟩,
      sum_pair (f := fun z : ZMod D => z) hxy⟩
  · rintro ⟨T, hT, rfl⟩
    rw [mem_powersetCard] at hT
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT.2
    exact ⟨x, hT.1 (by simp), y, hT.1 (by simp), hxy,
      (sum_pair (f := fun z : ZMod D => z) hxy).symm⟩

/-- The two-element subsets with sum `v`. -/
def pairsWith (B : Finset (ZMod D)) (v : ZMod D) : Finset (Finset (ZMod D)) :=
  (B.powersetCard 2).filter (fun T => ∑ x ∈ T, x = v)

lemma pairs_disjoint {v : ZMod D} {T U : Finset (ZMod D)} (hT : T ∈ pairsWith B v)
    (hU : U ∈ pairsWith B v) (h : T ≠ U) : Disjoint T U := by
  rw [pairsWith, mem_filter, mem_powersetCard] at hT hU
  rw [disjoint_left]
  intro x hxT hxU
  apply h
  have key : ∀ T : Finset (ZMod D), T.card = 2 → x ∈ T → ∑ z ∈ T, z = v → T = {x, v - x} := by
    intro T h2 hx hs
    obtain ⟨y, hy⟩ := card_eq_one.1 (show (T.erase x).card = 1 by
      rw [card_erase_of_mem hx, h2])
    have hsum := add_sum_erase T (fun z => z) hx
    rw [hy, sum_singleton, hs] at hsum
    rw [← insert_erase hx, hy, show v - x = y by linear_combination -hsum]
  rw [key T hT.1.2 hxT hT.2, key U hU.1.2 hxU hU.2]

lemma card_pairsWith_le (hm : B.card ≤ 5) (v : ZMod D) : (pairsWith B v).card ≤ 2 := by
  by_contra hcon
  have h1 : ((pairsWith B v).biUnion id).card = ∑ _T ∈ pairsWith B v, 2 :=
    (card_biUnion fun T hT U hU h => pairs_disjoint hT hU h).trans
      (sum_congr rfl fun T hT => (mem_powersetCard.1 (mem_filter.1 hT).1).2)
  rw [sum_const, smul_eq_mul] at h1
  have h2 := card_le_card (show (pairsWith B v).biUnion id ⊆ B from
    biUnion_subset.2 fun T hT => (mem_powersetCard.1 (mem_filter.1 hT).1).1)
  omega

/-- The residues with two representations. -/
def doubled (B : Finset (ZMod D)) : Finset (ZMod D) :=
  (R B).filter (fun v => (pairsWith B v).card = 2)

lemma card_doubled (hm : B.card ≤ 5) : (doubled B).card + (R B).card = B.card.choose 2 := by
  have h1 : B.card.choose 2 = ∑ v ∈ R B, (pairsWith B v).card := by
    rw [← card_powersetCard, R_eq_image_powersetCard]
    exact card_eq_sum_card_image _ _
  have h2 : ∀ v ∈ R B, (pairsWith B v).card
      = 1 + (if (pairsWith B v).card = 2 then 1 else 0) := by
    intro v hv
    have h3 := card_pairsWith_le hm v
    have h4 : 0 < (pairsWith B v).card := by
      rw [R_eq_image_powersetCard, mem_image] at hv
      obtain ⟨T, hT, h⟩ := hv
      exact card_pos.2 ⟨T, mem_filter.2 ⟨hT, h⟩⟩
    split_ifs <;> omega
  rw [h1, sum_congr rfl h2, sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one,
    add_comm, doubled]

lemma exists_relation {v : ZMod D} (hv : v ∈ doubled B) :
    ∃ a b c d : ZMod D, ({a, b, c, d} : Finset (ZMod D)) ⊆ B ∧
      ({a, b, c, d} : Finset (ZMod D)).card = 4 ∧ a + b = v ∧ c + d = v := by
  obtain ⟨T, U, hTU, h⟩ := card_eq_two.1 (mem_filter.1 hv).2
  have hT : T ∈ pairsWith B v := by rw [h]; simp
  have hU : U ∈ pairsWith B v := by rw [h]; simp
  have hd := pairs_disjoint hT hU hTU
  rw [pairsWith, mem_filter, mem_powersetCard] at hT hU
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hT.1.2
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hU.1.2
  have e : ({a, b, c, d} : Finset (ZMod D)) = {a, b} ∪ {c, d} := by
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  refine ⟨a, b, c, d, e ▸ union_subset hT.1.1 hU.1.1, ?_,
    (sum_pair (f := fun z : ZMod D => z) hab) ▸ hT.2,
    (sum_pair (f := fun z : ZMod D => z) hcd) ▸ hU.2⟩
  rw [e, card_union_of_disjoint hd, card_pair hab, card_pair hcd]

lemma ne_of_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h' : [a, b, c, d].toFinset.card = [a, b, c, d].length := by simpa using h
  have := Multiset.toFinset_card_eq_card_iff_nodup.1 h'
  rw [Multiset.coe_nodup] at this
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  tauto

/-- Two different matchings of one four-element set give two cosets of the subgroup of
order two. -/
lemma two_cosets {a b c d : ZMod D} (h4 : ({a, b, c, d} : Finset (ZMod D)).card = 4)
    (h1 : a + b = c + d) (h2 : a + c = b + d) :
    ∃ h : ZMod D, h + h = 0 ∧ h ≠ 0 ∧ a ≠ b ∧ a + h ≠ b ∧
      ({a, b, c, d} : Finset (ZMod D)) = {a, a + h, b, b + h} := by
  obtain ⟨hab, -, -, hbc, hbd, -⟩ := ne_of_card_four h4
  have hc : c = b + (c - b) := by ring
  have hd : d = a + (c - b) := by linear_combination -h2
  refine ⟨c - b, by linear_combination h2 - h1, sub_ne_zero.2 hbc.symm, hab,
    fun h => hbd (h.symm.trans hd.symm), ?_⟩
  rw [← hc, ← hd]
  ext z
  simp only [mem_insert, mem_singleton]
  tauto

/-- Two different pair sums on the same four elements, relabelled. -/
lemma relabel {a b c d a' b' c' d' v v' : ZMod D}
    (h4 : ({a, b, c, d} : Finset (ZMod D)).card = 4)
    (h4' : ({a', b', c', d'} : Finset (ZMod D)).card = 4)
    (he : ({a', b', c', d'} : Finset (ZMod D)) = {a, b, c, d})
    (h1 : a + b = v) (h2 : c + d = v) (h1' : a' + b' = v') (h2' : c' + d' = v') (hv : v ≠ v') :
    ∃ p q r s : ZMod D, ({p, q, r, s} : Finset (ZMod D)) = {a, b, c, d} ∧
      p + q = r + s ∧ p + r = q + s := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h4
  have hsub : ∀ z ∈ ({a', b', c', d'} : Finset (ZMod D)), z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z hz
    simpa [he] using hz
  have ha : a ∈ ({a', b', c', d'} : Finset (ZMod D)) := by rw [he]; simp
  -- the partner `w` of `a` in the second matching
  have key : ∃ w y z : ZMod D, ({a', b', c', d'} : Finset (ZMod D)) = {a, w, y, z} ∧
      ({a, w, y, z} : Finset (ZMod D)).card = 4 ∧ a + w = v' ∧ y + z = v' := by
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨b', c', d', rfl, h4', h1', h2'⟩
    · have e : ({a', a, c', d'} : Finset (ZMod D)) = {a, a', c', d'} := Finset.insert_comm _ _ _
      exact ⟨a', c', d', e, e ▸ h4', by rw [add_comm]; exact h1', h2'⟩
    · have e : ({a', b', a, d'} : Finset (ZMod D)) = {a, d', a', b'} := by
        ext z; simp only [mem_insert, mem_singleton]; tauto
      exact ⟨d', a', b', e, e ▸ h4', h2', h1'⟩
    · have e : ({a', b', c', a} : Finset (ZMod D)) = {a, c', a', b'} := by
        ext z; simp only [mem_insert, mem_singleton]; tauto
      exact ⟨c', a', b', e, e ▸ h4', by rw [add_comm]; exact h2', h1'⟩
  obtain ⟨w, y, z, e, h4'', haw, hyz⟩ := key
  obtain ⟨haw', hay, haz, hwy, hwz, hyz'⟩ := ne_of_card_four h4''
  have hw : w = c ∨ w = d := by
    rcases hsub w (by rw [e]; simp) with h | h | h | h
    · exact absurd h.symm haw'
    · exact absurd (by rw [← h1, ← haw, h] : v = v') hv
    · exact Or.inl h
    · exact Or.inr h
  rcases hw with rfl | rfl
  · exact ⟨a, b, w, d, rfl, h1.trans h2.symm, by
      have : y + z = b + d := by
        have hsum : ({a, w, y, z} : Finset (ZMod D)) = {a, b, w, d} := e.symm.trans he
        have s1 := congrArg (fun s => ∑ x ∈ s, x) hsum
        rw [sum_insert, sum_insert, sum_pair, sum_insert, sum_insert, sum_pair] at s1
        · linear_combination s1
        all_goals simp [*]
      rw [haw, ← hyz, this]⟩
  · have e2 : ({a, b, w, c} : Finset (ZMod D)) = {a, b, c, w} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    refine ⟨a, b, w, c, e2, by rw [h1, ← h2, add_comm], ?_⟩
    have hsum : ({a, w, y, z} : Finset (ZMod D)) = {a, b, c, w} := e.symm.trans he
    have s1 := congrArg (fun s => ∑ x ∈ s, x) hsum
    rw [sum_insert, sum_insert, sum_pair, sum_insert, sum_insert, sum_pair] at s1
    · linear_combination s1 + haw - hyz
    all_goals simp [*]

/-- If every three elements of a four-element set contain one which is the sum of the other
two, the set is annihilated by `3` or by `5`. -/
lemma triples_torsion {Y : Finset (ZMod D)} (h4 : Y.card = 4) (h0 : (0 : ZMod D) ∉ Y)
    (h : ∀ w ∈ Y, ∃ p ∈ Y.erase w, p + p = ∑ x ∈ Y.erase w, x) :
    (∀ y ∈ Y, (3 : ZMod D) * y = 0) ∨ (∀ y ∈ Y, (5 : ZMod D) * y = 0) := by
  -- the normal form `u, v, u + v, w`
  obtain ⟨u, v, w, huv, huw, hvw, hsw, hsu, hsv, rfl⟩ :
      ∃ u v w : ZMod D, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u + v ≠ w ∧ u + v ≠ u ∧ u + v ≠ v ∧
        Y = {u, v, u + v, w} := by
    obtain ⟨w, hw⟩ : Y.Nonempty := card_pos.1 (by omega)
    obtain ⟨p, hp, hpp⟩ := h w hw
    have h3 : (Y.erase w).card = 3 := by rw [card_erase_of_mem hw, h4]
    obtain ⟨u, v, huv, he⟩ := card_eq_two.1 (show ((Y.erase w).erase p).card = 2 by
      rw [card_erase_of_mem hp, h3])
    have hsum := add_sum_erase (Y.erase w) (fun z => z) hp
    rw [he, sum_pair huv, ← hpp] at hsum
    have hpuv : p = u + v := by linear_combination -hsum
    have hu : u ∈ (Y.erase w).erase p := by rw [he]; simp
    have hv : v ∈ (Y.erase w).erase p := by rw [he]; simp
    rw [mem_erase, mem_erase] at hu hv
    rw [mem_erase] at hp
    refine ⟨u, v, w, huv, hu.2.1, hv.2.1, hpuv ▸ hp.1, hpuv ▸ hu.1.symm, hpuv ▸ hv.1.symm, ?_⟩
    rw [← insert_erase hw, ← insert_erase (mem_erase.2 hp), he, ← hpuv]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  have hu0 : u ≠ 0 := fun e => h0 (by simp [e])
  have hv0 : v ≠ 0 := fun e => h0 (by simp [e])
  have three : ∀ x ∈ ({u, v, u + v, w} : Finset (ZMod D)), ∀ a b c : ZMod D,
      a ≠ b → a ≠ c → b ≠ c → ({u, v, u + v, w} : Finset (ZMod D)).erase x = {a, b, c} →
      a + a = a + b + c ∨ b + b = a + b + c ∨ c + c = a + b + c := by
    intro x hx a b c hab hac hbc he
    obtain ⟨p, hp, hpp⟩ := h x hx
    rw [he] at hp hpp
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc, ← add_assoc] at hpp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl hpp
    · exact Or.inr (Or.inl hpp)
    · exact Or.inr (Or.inr hpp)
  have E1 : w = -u ∨ w = u + (v + v) := by
    have := three u (by simp) v (u + v) w hsv.symm hvw hsw (by
      ext z; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro (rfl | rfl | rfl)
        · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hsu, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨huw.symm, Or.inr (Or.inr (Or.inr rfl))⟩)
    rcases this with h | h | h
    · left; linear_combination -h
    · exact absurd (by linear_combination h : u = w) huw
    · right; linear_combination h
  have E2 : w = -v ∨ w = (u + u) + v := by
    have := three v (by simp) u (u + v) w hsu.symm huw hsw (by
      ext z; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2⟩
        · exact Or.inl h2
        · exact absurd h2 h1
        · exact Or.inr h2
      · rintro (rfl | rfl | rfl)
        · exact ⟨huv, Or.inl rfl⟩
        · exact ⟨hsv, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hvw.symm, Or.inr (Or.inr (Or.inr rfl))⟩)
    rcases this with h | h | h
    · left; linear_combination -h
    · exact absurd (by linear_combination h : v = w) hvw
    · right; linear_combination h
  have E3 : w = u - v ∨ w = v - u := by
    have := three (u + v) (by simp) u v w huv huw hvw (by
      ext z; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2 | h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact absurd h2 h1
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hsu.symm, Or.inl rfl⟩
        · exact ⟨hsv.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hsw.symm, Or.inr (Or.inr (Or.inr rfl))⟩)
    rcases this with h | h | h
    · left; linear_combination -h
    · right; linear_combination -h
    · exact absurd (by linear_combination -h : u + v = w) hsw
  have fin : ∀ x y : ZMod D, x ≠ 0 → w = x - y → (w = -x ∨ w = x + (y + y)) →
      (w = -y ∨ w = (x + x) + y) → ∃ k : ZMod D, (k = 3 ∨ k = 5) ∧ k * y = 0 ∧ x = -(y + y) := by
    intro x y hx h3 h1 h2
    have hxy : x = -(y + y) := by
      rcases h2 with h2 | h2
      · exact absurd (by linear_combination h2 - h3 : x = 0) hx
      · linear_combination h3 - h2
    rcases h1 with h1 | h1
    · exact ⟨5, Or.inr rfl, by linear_combination h3 - h1 + (2 : ZMod D) * hxy, hxy⟩
    · exact ⟨3, Or.inl rfl, by linear_combination h3 - h1, hxy⟩
  have all : ∀ k y : ZMod D, k * y = 0 → ∀ c z : ZMod D, z = c * y → k * z = 0 := by
    intro k y hk c z hz
    rw [hz, mul_left_comm, hk, mul_zero]
  have done : ∀ k : ZMod D, (k = 3 ∨ k = 5) →
      (∀ z ∈ ({u, v, u + v, w} : Finset (ZMod D)), k * z = 0) →
      (∀ y ∈ ({u, v, u + v, w} : Finset (ZMod D)), (3 : ZMod D) * y = 0) ∨
        (∀ y ∈ ({u, v, u + v, w} : Finset (ZMod D)), (5 : ZMod D) * y = 0) := by
    rintro k (rfl | rfl) hk
    · exact Or.inl hk
    · exact Or.inr hk
  rcases E3 with E3 | E3
  · obtain ⟨k, hk, hky, hx⟩ := fin u v hu0 E3 E1 (E2.imp id fun h => by linear_combination h)
    refine done k hk fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact all k v hky (-2) _ (by linear_combination hx)
    · exact hky
    · exact all k v hky (-1) _ (by linear_combination hx)
    · exact all k v hky (-3) _ (by linear_combination E3 + hx)
  · obtain ⟨k, hk, hky, hx⟩ := fin v u hv0 E3 (E2.imp id fun h => by linear_combination h)
      (E1.imp id fun h => by linear_combination h)
    refine done k hk fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hky
    · exact all k u hky (-2) _ (by linear_combination hx)
    · exact all k u hky (-1) _ (by linear_combination hx)
    · exact all k u hky (-3) _ (by linear_combination E3 + hx)

/-- Five interior elements cannot have six pair-sum residues. -/
lemma five_case [NeZero D] (hm : B.card = 5) (hr : (R B).card = 6)
    (hbig : ∀ H : AddSubgroup (ZMod D), (∀ t ∈ L B, t ∈ H) →
      ∀ s : Finset (ZMod D), (H : Set (ZMod D)) = s → 9 ≤ s.card) : False := by
  classical
  have ker : ∀ (k : ℕ), 0 < k → k < 9 → ∀ c : ZMod D, (∀ x ∈ B, (k : ZMod D) * (x - c) = 0) →
      False := by
    intro k hk hk9 c h
    let H : AddSubgroup (ZMod D) :=
      { carrier := {x | (k : ZMod D) * x = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at *
          rw [mul_add, hx, hy, add_zero]
        neg_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq] at *
          rw [mul_neg, hx, neg_zero] }
    set s := univ.filter (fun x : ZMod D => (k : ZMod D) * x = 0) with hs
    have h9 := hbig H (fun t ht => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_L.1 ht
      show (k : ZMod D) * (x - y) = 0
      linear_combination h x hx - h y hy) s (by ext x; simp [hs, H])
    have := card_torsion_le (D := D) hk s (fun x hx => (mem_filter.1 hx).2)
    omega
  have hdbl : (doubled B).card = 4 := by
    have := card_doubled (B := B) (by omega)
    rw [hm, hr, show Nat.choose 5 2 = 10 by rfl] at this
    omega
  by_cases hcase : ∃ a b c d : ZMod D, ({a, b, c, d} : Finset (ZMod D)) ⊆ B ∧
      ({a, b, c, d} : Finset (ZMod D)).card = 4 ∧ a + b = c + d ∧ a + c = b + d
  · obtain ⟨a, b, c, d, hsub, h4, h1, h2⟩ := hcase
    obtain ⟨h, hh, hh0, hab, habh, he⟩ := two_cosets h4 h1 h2
    rw [he] at hsub h4
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_card_four h4
    obtain ⟨e, he'⟩ := card_eq_one.1 (show (B \ {a, a + h, b, b + h}).card = 1 by
      rw [card_sdiff_of_subset hsub, h4, hm])
    have heB : e ∈ B \ {a, a + h, b, b + h} := by rw [he']; simp
    rw [mem_sdiff] at heB
    simp only [mem_insert, mem_singleton, not_or] at heB
    obtain ⟨heB, hea, heah, heb, hebh⟩ := heB
    have maB : a ∈ B := hsub (by simp)
    have mahB : a + h ∈ B := hsub (by simp)
    have mbB : b ∈ B := hsub (by simp)
    have mbhB : b + h ∈ B := hsub (by simp)
    have hne2 : ∀ x y : ZMod D, x ≠ y → x + h ≠ y → x + x ≠ y + y := by
      intro x y hxy hxyh e
      have h1 : (x - y) + (x - y) = 0 := by linear_combination e
      have := two_torsion_unique h1 hh (sub_ne_zero.2 hxy) hh0
      exact hxyh (by linear_combination h1 - this)
    set old : Finset (ZMod D) := {a + a + h, b + b + h, a + b, a + b + h} with hold
    set new : Finset (ZMod D) := {e + a, e + a + h, e + b, e + b + h} with hnew
    have hold4 : old.card = 4 := by
      have d1 : a + a + h ≠ b + b + h := fun e => hne2 a b hab habh (add_right_cancel e)
      have d2 : a + a + h ≠ a + b := fun e => habh (by linear_combination e)
      have d3 : a + a + h ≠ a + b + h := fun e => hab (by linear_combination e)
      have d4 : b + b + h ≠ a + b := fun e => habh (by linear_combination hh - e)
      have d5 : b + b + h ≠ a + b + h := fun e => hab (by linear_combination -e)
      have d6 : a + b ≠ a + b + h := fun e => hh0 (by linear_combination -e)
      rw [hold, card_insert_of_notMem, card_insert_of_notMem, card_pair d6]
      · simp [d4, d5]
      · simp [d1, d2, d3]
    have hnew4 : new.card = 4 := by
      have e1 : a ≠ b + h := fun e => n3 e
      have d1 : e + a ≠ e + a + h := fun x => hh0 (by linear_combination -x)
      have d2 : e + a ≠ e + b := fun x => hab (by linear_combination x)
      have d3 : e + a ≠ e + b + h := fun x => e1 (by linear_combination x)
      have d4 : e + a + h ≠ e + b := fun x => habh (by linear_combination x)
      have d5 : e + a + h ≠ e + b + h := fun x => hab (by linear_combination x)
      have d6 : e + b ≠ e + b + h := fun x => hh0 (by linear_combination -x)
      rw [hnew, card_insert_of_notMem, card_insert_of_notMem, card_pair d6]
      · simp [d4, d5]
      · simp [d1, d2, d3]
    have hsubR : old ∪ new ⊆ R B := by
      apply union_subset
      · intro z hz
        simp only [hold, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · rw [add_assoc]; exact add_mem_R maB mahB n1
        · rw [add_assoc]; exact add_mem_R mbB mbhB n6
        · exact add_mem_R maB mbB hab
        · rw [add_assoc]; exact add_mem_R maB mbhB n3
      · intro z hz
        simp only [hnew, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact add_mem_R heB maB hea
        · rw [add_assoc]; exact add_mem_R heB mahB heah
        · exact add_mem_R heB mbB heb
        · rw [add_assoc]; exact add_mem_R heB mbhB hebh
    have hint : 2 ≤ (old ∩ new).card := by
      have h1 := card_union_add_card_inter old new
      have h2 := card_le_card hsubR
      omega
    have hsub2 : old ∩ new ⊆ {a + a + h, b + b + h} := by
      intro z hz
      rw [mem_inter] at hz
      obtain ⟨z1, z2⟩ := hz
      simp only [hold, hnew, mem_insert, mem_singleton] at z1 z2 ⊢
      rcases z1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rcases z2 with z2 | z2 | z2 | z2
        · exact heb (by linear_combination -z2)
        · exact hebh (by linear_combination -z2 - hh)
        · exact hea (by linear_combination -z2)
        · exact heah (by linear_combination -z2 - hh)
      · exfalso
        rcases z2 with z2 | z2 | z2 | z2
        · exact hebh (by linear_combination -z2)
        · exact heb (by linear_combination -z2)
        · exact heah (by linear_combination -z2)
        · exact hea (by linear_combination -z2)
    have heq : old ∩ new = {a + a + h, b + b + h} :=
      eq_of_subset_of_card_le hsub2 (card_le_two.trans hint)
    have m1 : a + a + h ∈ new := (mem_inter.1 (heq ▸ mem_insert_self _ _ :
      a + a + h ∈ old ∩ new)).2
    have m2 : b + b + h ∈ new := (mem_inter.1 (heq ▸ mem_insert_of_mem (mem_singleton_self _) :
      b + b + h ∈ old ∩ new)).2
    simp only [hnew, mem_insert, mem_singleton] at m1 m2
    have q1 : a + a + h = e + b ∨ a + a + h = e + b + h := by
      rcases m1 with m | m | m | m
      · exact absurd (by linear_combination -m : e = a + h) heah
      · exact absurd (by linear_combination -m : e = a) hea
      · exact Or.inl m
      · exact Or.inr m
    have q2 : b + b + h = e + a ∨ b + b + h = e + a + h := by
      rcases m2 with m | m | m | m
      · exact Or.inl m
      · exact Or.inr m
      · exact absurd (by linear_combination -m : e = b + h) hebh
      · exact absurd (by linear_combination -m : e = b) heb
    have h6h : (6 : ZMod D) * h = 0 := by linear_combination (3 : ZMod D) * hh
    have h6ab : (6 : ZMod D) * (b - a) = 0 := by
      rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2
      · linear_combination (2 : ZMod D) * q2 - (2 : ZMod D) * q1
      · linear_combination (2 : ZMod D) * q2 - (2 : ZMod D) * q1 + hh
      · linear_combination (2 : ZMod D) * q2 - (2 : ZMod D) * q1 - hh
      · linear_combination (2 : ZMod D) * q2 - (2 : ZMod D) * q1
    have h6e : (6 : ZMod D) * (e - a) = 0 := by
      rcases q1 with q1 | q1
      · linear_combination (-6 : ZMod D) * q1 - h6ab + h6h
      · linear_combination (-6 : ZMod D) * q1 - h6ab
    refine ker 6 (by norm_num) (by norm_num) a fun x hx => ?_
    push_cast
    have hB : B = insert e {a, a + h, b, b + h} := by
      rw [insert_eq, ← he', sdiff_union_of_subset hsub]
    rw [hB] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h6e
    · rw [sub_self, mul_zero]
    · rw [add_sub_cancel_left]; exact h6h
    · exact h6ab
    · rw [show b + h - a = (b - a) + h by ring, mul_add, h6ab, h6h, add_zero]
  · -- at most one relation on each four-element subset
    have hrel : ∀ v ∈ doubled B, ∃ a b c d : ZMod D, ({a, b, c, d} : Finset (ZMod D)) ⊆ B ∧
        ({a, b, c, d} : Finset (ZMod D)).card = 4 ∧ a + b = v ∧ c + d = v :=
      fun v hv => exists_relation hv
    choose! a b c d hsub h4 h1 h2 using hrel
    set Q : ZMod D → Finset (ZMod D) := fun v => {a v, b v, c v, d v} with hQ
    have hinj : Set.InjOn Q (doubled B) := by
      intro v hv v' hv' he
      by_contra hne
      obtain ⟨p, q, r, s, e, r1, r2⟩ := relabel (h4 v hv) (h4 v' hv') he.symm
        (h1 v hv) (h2 v hv) (h1 v' hv') (h2 v' hv') hne
      exact hcase ⟨p, q, r, s, e ▸ hsub v hv, e ▸ h4 v hv, r1, r2⟩
    have himg : (doubled B).image Q ⊆ B.powersetCard 4 := by
      intro T hT
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hT
      exact mem_powersetCard.2 ⟨hsub v hv, h4 v hv⟩
    have hmiss : (B.powersetCard 4 \ (doubled B).image Q).card = 1 := by
      rw [card_sdiff_of_subset himg, card_powersetCard, card_image_of_injOn hinj, hm, hdbl]
      rfl
    obtain ⟨T0, hT0⟩ := card_eq_one.1 hmiss
    have hT0' : T0 ∈ B.powersetCard 4 := (mem_sdiff.1 (hT0 ▸ mem_singleton_self _ :
      T0 ∈ B.powersetCard 4 \ (doubled B).image Q)).1
    rw [mem_powersetCard] at hT0'
    obtain ⟨z, hz⟩ := card_eq_one.1 (show (B \ T0).card = 1 by
      rw [card_sdiff_of_subset hT0'.1, hm, hT0'.2])
    have hzB : z ∈ B \ T0 := by rw [hz]; simp
    rw [mem_sdiff] at hzB
    have hzT : T0 = B.erase z :=
      eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun h => hzB.2 (h ▸ hx), hT0'.1 hx⟩)
        (by rw [card_erase_of_mem hzB.1, hm, hT0'.2])
    set Y := (B.erase z).image (· - z) with hY
    have hY4 : Y.card = 4 := by
      rw [hY, card_image_of_injective _ sub_left_injective, card_erase_of_mem hzB.1, hm]
    have hY0 : (0 : ZMod D) ∉ Y := by
      intro h
      obtain ⟨x, hx, h⟩ := mem_image.1 h
      exact ne_of_mem_erase hx (sub_eq_zero.1 h)
    have htri := triples_torsion hY4 hY0 (by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      have hwB := mem_of_mem_erase hw
      have hwz := ne_of_mem_erase hw
      have hT : B.erase w ∈ (doubled B).image Q := by
        by_contra hcon
        have hmem : B.erase w ∈ B.powersetCard 4 \ (doubled B).image Q :=
          mem_sdiff.2 ⟨mem_powersetCard.2 ⟨erase_subset _ _, by
            rw [card_erase_of_mem hwB, hm]⟩, hcon⟩
        rw [hT0, mem_singleton, hzT] at hmem
        have : z ∈ B.erase w := mem_erase.2 ⟨hwz.symm, hzB.1⟩
        rw [hmem] at this
        exact notMem_erase _ _ this
      obtain ⟨v, hv, hQv⟩ := mem_image.1 hT
      have herase : Y.erase (w - z) = ((Q v).erase z).image (· - z) := by
        rw [hQv, erase_right_comm, image_erase sub_left_injective (B.erase z) w]
      have key : ∀ p q r s : ZMod D, ({p, q, r, s} : Finset (ZMod D)) = Q v → p + q = r + s →
          ({p, q, r, s} : Finset (ZMod D)).card = 4 → z = p →
          ∃ t ∈ Y.erase (w - z), t + t = ∑ x ∈ Y.erase (w - z), x := by
        intro p q r s he hrel hc hzp
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_card_four hc
        have h3 : (Q v).erase z = {q, r, s} := by
          rw [← he, hzp, erase_insert]
          simp [n1, n2, n3]
        refine ⟨q - z, ?_, ?_⟩
        · rw [herase, h3]
          exact mem_image_of_mem _ (mem_insert_self _ _)
        · rw [herase, h3, sum_image sub_left_injective.injOn, sum_insert (by simp [n4, n5]),
            sum_pair n6, hzp]
          linear_combination hrel
      have hzQ : z ∈ Q v := by rw [hQv]; exact mem_erase.2 ⟨hwz.symm, hzB.1⟩
      have r1 := h1 v hv
      have r2 := h2 v hv
      have hc := h4 v hv
      have hzQ' := hzQ
      simp only [hQ, mem_insert, mem_singleton] at hzQ'
      have perm : ∀ p q r s : ZMod D, (∀ t, (t = p ∨ t = q ∨ t = r ∨ t = s) ↔
          (t = a v ∨ t = b v ∨ t = c v ∨ t = d v)) → p + q = r + s → z = p →
          ∃ t ∈ Y.erase (w - z), t + t = ∑ x ∈ Y.erase (w - z), x := by
        intro p q r s hp hrel hzp
        have e : ({p, q, r, s} : Finset (ZMod D)) = Q v := by
          ext t; simpa [hQ] using hp t
        exact key p q r s e hrel (e ▸ hc) hzp
      rcases hzQ' with h | h | h | h
      · exact perm (a v) (b v) (c v) (d v) (fun t => Iff.rfl) (r1.trans r2.symm) h
      · exact perm (b v) (a v) (c v) (d v) (fun t => by tauto)
          (by rw [add_comm, r1, r2]) h
      · exact perm (c v) (d v) (a v) (b v) (fun t => by tauto) (r2.trans r1.symm) h
      · exact perm (d v) (c v) (a v) (b v) (fun t => by tauto)
          (by rw [add_comm, r2, r1]) h)
    have finish : ∀ k : ℕ, 0 < k → k < 9 → (∀ y ∈ Y, (k : ZMod D) * y = 0) → False := by
      intro k hk hk9 h
      refine ker k hk hk9 z fun x hx => ?_
      by_cases hxz : x = z
      · rw [hxz, sub_self, mul_zero]
      · exact h _ (mem_image_of_mem _ (mem_erase.2 ⟨hxz, hx⟩))
    rcases htri with h | h
    · exact finish 3 (by norm_num) (by norm_num) (by exact_mod_cast h)
    · exact finish 5 (by norm_num) (by norm_num) (by exact_mod_cast h)

/-- With four interior elements and four pair-sum residues, the set is a union of two
cosets of the subgroup of order two. -/
lemma four_case_four (hm : B.card = 4) (hr : (R B).card = 4) :
    ∃ a b h : ZMod D, h + h = 0 ∧ h ≠ 0 ∧ a ≠ b ∧ a + h ≠ b ∧ B = {a, a + h, b, b + h} := by
  have hdbl : (doubled B).card = 2 := by
    have := card_doubled (B := B) (by omega)
    rw [hm, hr, show Nat.choose 4 2 = 6 by rfl] at this
    omega
  obtain ⟨v, v', hne, he⟩ := card_eq_two.1 hdbl
  obtain ⟨a, b, c, d, hsub, h4, h1, h2⟩ := exists_relation
    (show v ∈ doubled B by rw [he]; simp)
  obtain ⟨a', b', c', d', hsub', h4', h1', h2'⟩ := exists_relation
    (show v' ∈ doubled B by rw [he]; simp)
  have hB : ({a, b, c, d} : Finset (ZMod D)) = B := eq_of_subset_of_card_le hsub (by omega)
  have hB' : ({a', b', c', d'} : Finset (ZMod D)) = B := eq_of_subset_of_card_le hsub' (by omega)
  obtain ⟨p, q, r, s, e, r1, r2⟩ := relabel h4 h4' (hB'.trans hB.symm) h1 h2 h1' h2' hne
  obtain ⟨h, hh, hh0, hpq, hpqh, he'⟩ := two_cosets (e ▸ h4) r1 r2
  exact ⟨p, q, h, hh, hh0, hpq, hpqh, hB.symm.trans (e.symm.trans he')⟩

/-- If four elements have five pair-sum residues, none of them zero, then some triple sum is
outside `R ∪ B`. -/
lemma four_case_five (hm : B.card = 4) (hr : (R B).card = 5) (hB0 : (0 : ZMod D) ∉ B)
    [NeZero D] (h0 : (0 : ZMod D) ∉ R B)
    (htr : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z → x + y + z ∈ R B ∨ x + y + z ∈ B) :
    False := by
  classical
  have hdbl : (doubled B).card = 1 := by
    have := card_doubled (B := B) (by omega)
    rw [hm, hr, show Nat.choose 4 2 = 6 by rfl] at this
    omega
  obtain ⟨S0, hS⟩ := card_eq_one.1 hdbl
  obtain ⟨x, y, z, t, hsub, h4, h1, h2⟩ := exists_relation
    (show S0 ∈ doubled B by rw [hS]; simp)
  have hB : ({x, y, z, t} : Finset (ZMod D)) = B := eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne_of_card_four h4
  have mx : x ∈ B := hsub (by simp)
  have my : y ∈ B := hsub (by simp)
  have mz : z ∈ B := hsub (by simp)
  have mt : t ∈ B := hsub (by simp)
  have mem4 : ∀ e ∈ B, e = x ∨ e = y ∨ e = z ∨ e = t := fun e he => by
    rw [← hB] at he; simpa using he
  have hR : ∀ w ∈ R B, w = S0 ∨ w = S0 + (z - x) ∨ w = S0 - (z - x) ∨ w = S0 + (t - x) ∨
      w = S0 - (t - x) := by
    intro w hw
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_R.1 hw
    have cases6 : ∀ p q : ZMod D, p = x ∨ p = y ∨ p = z ∨ p = t →
        q = x ∨ q = y ∨ q = z ∨ q = t → p ≠ q →
        p + q = S0 ∨ p + q = S0 + (z - x) ∨ p + q = S0 - (z - x) ∨ p + q = S0 + (t - x) ∨
          p + q = S0 - (t - x) := by
      have xz : x + z = S0 - (t - x) := by linear_combination h2
      have xt : x + t = S0 - (z - x) := by linear_combination h2
      have yz : y + z = S0 + (z - x) := by linear_combination h1
      have yt : y + t = S0 + (t - x) := by linear_combination h1
      rintro p q (hp | hp | hp | hp) (hq | hq | hq | hq) hpq <;> rw [hp, hq] at hpq ⊢ <;>
        first
          | exact absurd rfl hpq
          | simp only [h1, h2, xz, xt, yz, yt, add_comm y x, add_comm z x, add_comm t x,
              add_comm z y, add_comm t y, add_comm t z, true_or, or_true]
    exact cases6 p q (mem4 p hp) (mem4 q hq) hpq
  have hpartner : ∀ e ∈ B, S0 - e ∈ B := by
    intro e he
    rcases mem4 e he with rfl | rfl | rfl | rfl
    · rwa [show S0 - e = y by linear_combination -h1]
    · rwa [show S0 - e = x by linear_combination -h1]
    · rwa [show S0 - e = t by linear_combination -h2]
    · rwa [show S0 - e = z by linear_combination -h2]
  have hall : ∀ e ∈ B, S0 + e ∈ R B ∨ S0 + e ∈ B := by
    intro e he
    have hf := hpartner e he
    set f := S0 - e with hfdef
    have h3 : (B.erase f).card = 3 := by rw [card_erase_of_mem hf, hm]
    obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := card_eq_three.1 h3
    have hp : p ∈ B := mem_of_mem_erase (show p ∈ B.erase f by rw [hpqr]; simp)
    have hq : q ∈ B := mem_of_mem_erase (show q ∈ B.erase f by rw [hpqr]; simp)
    have hr' : r ∈ B := mem_of_mem_erase (show r ∈ B.erase f by rw [hpqr]; simp)
    have htot : ∑ w ∈ B, w = S0 + S0 := by
      rw [← hB, sum_insert (by simp [n1, n2, n3]), sum_insert (by simp [n4, n5]), sum_pair n6]
      linear_combination h1 + h2
    have hs := add_sum_erase B (fun w => w) hf
    rw [hpqr, sum_insert (by simp [hpq, hpr]), sum_pair hqr, htot] at hs
    have : p + q + r = S0 + e := by rw [hfdef] at hs; linear_combination hs
    rw [← this]
    exact htr p hp q hq r hr' hpq hpr hqr
  set E1 := B.filter (fun e => S0 + e ∈ R B) with hE1
  set E2 := B.filter (fun e => S0 + e ∈ B) with hE2
  have hcover : B ⊆ E1 ∪ E2 := by
    intro e he
    rw [mem_union, hE1, hE2, mem_filter, mem_filter]
    exact (hall e he).imp (fun h => ⟨he, h⟩) (fun h => ⟨he, h⟩)
  have opp : ∀ e ∈ B, -e ∈ B → -e = e := by
    intro e he hne
    by_contra h
    exact h0 (mem_R.2 ⟨_, hne, e, he, h, neg_add_cancel e⟩)
  have hE2card : E2.card ≤ 1 := by
    rw [card_le_one]
    have key : ∀ e ∈ E2, e + e = 0 ∧ e ≠ 0 := by
      intro e he
      rw [hE2, mem_filter] at he
      have h1 := hpartner _ he.2
      rw [show S0 - (S0 + e) = -e by ring] at h1
      refine ⟨by linear_combination -(opp e he.1 h1), fun h => hB0 (h ▸ he.1)⟩
    intro a ha b hb
    exact two_torsion_unique (key a ha).1 (key b hb).1 (key a ha).2 (key b hb).2
  have half : ∀ u : ZMod D, (B.filter (fun e => e = u ∨ e = -u)).card ≤ 1 := by
    intro u
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with h | h
    · exact h.symm
    · rw [h]
      exact (opp a ha.1 (h ▸ hb.1)).symm
    · rw [h]
      have := opp b hb.1 (h ▸ ha.1)
      rwa [h] at this
    · exact h.symm
  have hE1card : E1.card ≤ 2 := by
    have : E1 ⊆ B.filter (fun e => e = z - x ∨ e = -(z - x)) ∪
        B.filter (fun e => e = t - x ∨ e = -(t - x)) := by
      intro e he
      rw [hE1, mem_filter] at he
      rw [mem_union, mem_filter, mem_filter]
      rcases hR _ he.2 with h | h | h | h | h
      · exact absurd (show e = 0 by linear_combination h) (fun h => hB0 (h ▸ he.1))
      · exact Or.inl ⟨he.1, Or.inl (by linear_combination h)⟩
      · exact Or.inl ⟨he.1, Or.inr (by linear_combination h)⟩
      · exact Or.inr ⟨he.1, Or.inl (by linear_combination h)⟩
      · exact Or.inr ⟨he.1, Or.inr (by linear_combination h)⟩
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have := half (z - x)
    have := half (t - x)
    omega
  have := (card_le_card hcover).trans (card_union_le _ _)
  omega

end Cyclic

end PetrovPairTripleSums

namespace PetrovPairTripleSums

open Finset

/-! ### The exact count for a set with endpoints `0` and `D` -/

/-- Three-element sums of `m ≥ 3` integers take at least `3 m - 8` values. -/
lemma three_mul_le_card_S (B : Finset ℤ) (h : 3 ≤ B.card) : 3 * B.card ≤ (S 3 B).card + 8 := by
  induction B using Finset.induction_on_max with
  | empty => simp at h
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    rw [card_insert_of_notMem ha] at h ⊢
    rcases Nat.lt_or_ge s.card 3 with hs | hs
    · have hs2 : s.card = 2 := by omega
      have : (S 3 (insert a s)).Nonempty := by
        have h3 : (insert a s).card = 3 := by rw [card_insert_of_notMem ha, hs2]
        exact ⟨_, mem_S.2 ⟨insert a s, Subset.rfl, h3, rfl⟩⟩
      have := card_pos.2 this
      omega
    · have ih := ih hs
      set p := s.max' (card_pos.1 (by omega)) with hp
      have hpm : p ∈ s := max'_mem _ _
      have h2 : 2 ≤ (s.erase p).card := by rw [card_erase_of_mem hpm]; omega
      set q := (s.erase p).max' (card_pos.1 (by omega)) with hq
      have hqm : q ∈ s.erase p := max'_mem _ _
      have h3 : 1 ≤ ((s.erase p).erase q).card := by rw [card_erase_of_mem hqm]; omega
      set r := ((s.erase p).erase q).max' (card_pos.1 (by omega)) with hr
      have hrm : r ∈ (s.erase p).erase q := max'_mem _ _
      have hqp : q < p := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hqm)) (ne_of_mem_erase hqm)
      have hrq : r < q := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hrm)) (ne_of_mem_erase hrm)
      have hqs : q ∈ s := mem_of_mem_erase hqm
      have hrs : r ∈ s := mem_of_mem_erase (mem_of_mem_erase hrm)
      have hpa := hlt p hpm
      -- every old triple sum is at most `p + q + r`
      have hmax : ∀ v ∈ S 3 s, v ≤ p + q + r := by
        intro v hv
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩ := mem_S_three.1 hv
        have key : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → x + y + z ≤ p + q + r := by
          intro x hx y hy z hz h1 h2
          have hzp : z ≤ p := le_max' _ _ hz
          have hyq : y ≤ q := le_max' _ _ (mem_erase.2 ⟨by omega, hy⟩)
          have hxr : x ≤ r := le_max' _ _ (mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hx⟩⟩)
          omega
        rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
          rcases lt_or_gt_of_ne hyz with h3 | h3
        all_goals
          first
            | omega
            | (have := key x hx y hy z hz (by omega) (by omega); omega)
            | (have := key x hx z hz y hy (by omega) (by omega); omega)
            | (have := key y hy x hx z hz (by omega) (by omega); omega)
            | (have := key y hy z hz x hx (by omega) (by omega); omega)
            | (have := key z hz x hx y hy (by omega) (by omega); omega)
            | (have := key z hz y hy x hx (by omega) (by omega); omega)
      set N : Finset ℤ := {a + p + q, a + p + r, a + q + r} with hN
      have hN3 : N.card = 3 := card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩
      have hdisj : Disjoint (S 3 s) N := by
        rw [disjoint_right]
        intro v hv hv'
        have := hmax v hv'
        simp only [hN, mem_insert, mem_singleton] at hv
        omega
      have hsub : S 3 s ∪ N ⊆ S 3 (insert a s) := by
        rw [S_succ_insert 2 ha]
        apply union_subset_union Subset.rfl
        intro v hv
        simp only [hN, mem_insert, mem_singleton] at hv
        rw [mem_image]
        rcases hv with rfl | rfl | rfl
        · exact ⟨p + q, mem_S_two.2 ⟨p, hpm, q, hqs, by omega, rfl⟩, (add_assoc _ _ _).symm⟩
        · exact ⟨p + r, mem_S_two.2 ⟨p, hpm, r, hrs, by omega, rfl⟩, (add_assoc _ _ _).symm⟩
        · exact ⟨q + r, mem_S_two.2 ⟨q, hqs, r, hrs, by omega, rfl⟩, (add_assoc _ _ _).symm⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hN3] at this
      omega

section Count

variable {D : ℕ} {B : Finset ℤ}

/-- The triple sums that use an endpoint. -/
def old (D : ℕ) (B : Finset ℤ) : Finset ℤ :=
  S 2 B ∪ (S 2 B).image ((D : ℤ) + ·) ∪ B.image ((D : ℤ) + ·)

/-- The residues of `B` modulo `D`. -/
def res (D : ℕ) (B : Finset ℤ) : Finset (ZMod D) := B.image (fun x : ℤ => (x : ZMod D))

lemma cast_injOn (hB : ∀ x ∈ B, 0 < x ∧ x < D) :
    Set.InjOn (fun x : ℤ => (x : ZMod D)) B := by
  intro x hx y hy h
  have := hB x hx
  have := hB y hy
  have h' : ((y - x : ℤ) : ZMod D) = 0 := by push_cast; exact sub_eq_zero.2 h.symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.2 ⟨by omega, by omega⟩)
  omega

lemma card_res (hB : ∀ x ∈ B, 0 < x ∧ x < D) : (res D B).card = B.card :=
  card_image_of_injOn (cast_injOn hB)

lemma res_S_two (hB : ∀ x ∈ B, 0 < x ∧ x < D) :
    (S 2 B).image (fun x : ℤ => (x : ZMod D)) = R (res D B) := by
  ext v
  simp only [mem_image, mem_R, res]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_S_two.1 hu
    exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, fun h => hxy (cast_injOn hB hx hy h),
      (Int.cast_add _ _).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
    exact ⟨x + y, mem_S_two.2 ⟨x, hx, y, hy, fun h => hxy (by rw [h]), rfl⟩, Int.cast_add _ _⟩

lemma S_two_bounds (hB : ∀ x ∈ B, 0 < x ∧ x < D) : ∀ u ∈ S 2 B, 0 < u ∧ u < 2 * D := by
  intro u hu
  obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_S_two.1 hu
  have := hB x hx
  have := hB y hy
  omega

/-- The union of the pair sums and their translate by `D`. -/
lemma card_union_shift (hB : ∀ x ∈ B, 0 < x ∧ x < D) :
    (S 2 B ∪ (S 2 B).image ((D : ℤ) + ·)).card = (S 2 B).card + (R (res D B)).card := by
  set U := S 2 B with hU
  have hbd := S_two_bounds hB
  -- the largest lift of each residue
  set T := U.filter (fun u => (D : ℤ) + u ∉ U) with hT
  have h1 : (U ∪ U.image ((D : ℤ) + ·)) = U ∪ T.image ((D : ℤ) + ·) := by
    ext v
    simp only [mem_union, mem_image, hT, mem_filter]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · by_cases h : (D : ℤ) + u ∈ U
        · exact Or.inl h
        · exact Or.inr ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro (h | ⟨u, ⟨hu, _⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, rfl⟩
  have h2 : Disjoint U (T.image ((D : ℤ) + ·)) := by
    rw [disjoint_right]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 hu).2
  have h3 : T.image (fun x : ℤ => (x : ZMod D)) = R (res D B) := by
    rw [← res_S_two hB, ← hU]
    ext v
    simp only [mem_image, hT, mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, _⟩, h⟩
      exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases h : (D : ℤ) + u ∈ U
      · refine ⟨(D : ℤ) + u, ⟨h, fun h' => ?_⟩, by simp⟩
        have := hbd u hu
        have := hbd _ h'
        omega
      · exact ⟨u, ⟨hu, h⟩, rfl⟩
  have h4 : Set.InjOn (fun x : ℤ => (x : ZMod D)) T := by
    intro u hu v hv h
    rw [mem_coe, hT, mem_filter] at hu hv
    have h' : ((v - u : ℤ) : ZMod D) = 0 := by push_cast; exact sub_eq_zero.2 h.symm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    obtain ⟨k, hk⟩ := h'
    have := hbd u hu.1
    have := hbd v hv.1
    have hD : (0 : ℤ) < D := by omega
    have hk1 : k < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hD.le
      omega
    have hk2 : -2 < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hD.le
      omega
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · exact absurd (show (D : ℤ) + v ∈ U by
        rw [show (D : ℤ) + v = u by omega]; exact hu.1) hv.2
    · omega
    · exact absurd (show (D : ℤ) + u ∈ U by
        rw [show (D : ℤ) + u = v by omega]; exact hv.1) hu.2
  rw [h1, card_union_of_disjoint h2, card_image_of_injective _ (add_right_injective _), ← h3,
    card_image_of_injOn h4]

/-- The sets `2^A` and `3^A` in terms of the interior `B`. -/
lemma S_two_endpoints (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) :
    S 2 (insert 0 (insert (D : ℤ) B)) =
      S 2 B ∪ (B ∪ {(D : ℤ)} ∪ B.image ((D : ℤ) + ·)) := by
  have h1 : (D : ℤ) ∉ B := fun h => by have := hB _ h; omega
  have h2 : (0 : ℤ) ∉ insert (D : ℤ) B := by
    rw [mem_insert, not_or]
    exact ⟨by omega, fun h => by have := hB _ h; omega⟩
  rw [S_succ_insert 1 h2, S_succ_insert 1 h1, S_one, S_one]
  simp only [zero_add, image_id']
  ext v
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

lemma S_three_endpoints (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) :
    S 3 (insert 0 (insert (D : ℤ) B)) = old D B ∪ S 3 B := by
  have h1 : (D : ℤ) ∉ B := fun h => by have := hB _ h; omega
  have h2 : (0 : ℤ) ∉ insert (D : ℤ) B := by
    rw [mem_insert, not_or]
    exact ⟨by omega, fun h => by have := hB _ h; omega⟩
  rw [S_succ_insert 2 h2, S_succ_insert 2 h1, S_succ_insert 1 h1, S_one, old]
  simp only [zero_add, image_id']
  ext v
  simp only [mem_union]
  tauto

/-- The number of interior `x` with both `x` and `x + D` among the pair sums. -/
def qq (D : ℕ) (B : Finset ℤ) : ℕ :=
  (B.filter (fun x => x ∈ S 2 B ∧ (D : ℤ) + x ∈ S 2 B)).card

/-- The number of interior triple sums that are not obtained with an endpoint. -/
def EE (D : ℕ) (B : Finset ℤ) : ℕ := (S 3 B \ old D B).card

/-- The number `δ`: whether `D` is a pair sum. -/
def del (D : ℕ) (B : Finset ℤ) : ℕ := if (D : ℤ) ∈ S 2 B then 1 else 0

/-- The exact count `W₃ - W₂ = r - m - 1 + δ + q + E`. -/
lemma exact_count (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) :
    W 3 (insert 0 (insert (D : ℤ) B)) + B.card + 1 =
      W 2 (insert 0 (insert (D : ℤ) B)) + (R (res D B)).card + del D B + qq D B + EE D B := by
  set U := S 2 B with hU
  have hbd := S_two_bounds hB
  set V := B ∪ {(D : ℤ)} ∪ B.image ((D : ℤ) + ·) with hV
  have hVcard : V.card = 2 * B.card + 1 := by
    have d1 : Disjoint B {(D : ℤ)} := by
      rw [disjoint_singleton_right]
      intro h; have := hB _ h; omega
    have d2 : Disjoint (B ∪ {(D : ℤ)}) (B.image ((D : ℤ) + ·)) := by
      rw [disjoint_right]
      intro v hv h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      have := hB x hx
      rcases mem_union.1 h with h | h
      · have := hB _ h; omega
      · rw [mem_singleton] at h; omega
    rw [hV, card_union_of_disjoint d2, card_union_of_disjoint d1,
      card_image_of_injective _ (add_right_injective _), card_singleton]
    omega
  set P := B.filter (fun x => x ∈ U) with hP
  set Q := B.filter (fun x => (D : ℤ) + x ∈ U) with hQ
  have hUV : (U ∩ V).card = P.card + del D B + Q.card := by
    have e : U ∩ V = P ∪ (U ∩ {(D : ℤ)}) ∪ Q.image ((D : ℤ) + ·) := by
      ext v
      simp only [hV, hP, hQ, mem_inter, mem_union, mem_filter, mem_image, mem_singleton]
      constructor
      · rintro ⟨hv, (h | h) | ⟨x, hx, rfl⟩⟩
        · exact Or.inl (Or.inl ⟨h, hv⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨x, ⟨hx, hv⟩, rfl⟩
      · rintro ((⟨h, hv⟩ | ⟨hv, h⟩) | ⟨x, ⟨hx, hv⟩, rfl⟩)
        · exact ⟨hv, Or.inl (Or.inl h)⟩
        · exact ⟨hv, Or.inl (Or.inr h)⟩
        · exact ⟨hv, Or.inr ⟨x, hx, rfl⟩⟩
    have d1 : Disjoint P (U ∩ {(D : ℤ)}) := by
      rw [disjoint_left]
      intro x hx h
      rw [mem_inter, mem_singleton] at h
      have := hB x (mem_filter.1 hx).1
      omega
    have d2 : Disjoint (P ∪ (U ∩ {(D : ℤ)})) (Q.image ((D : ℤ) + ·)) := by
      rw [disjoint_right]
      intro v hv h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      have := hB x (mem_filter.1 hx).1
      rcases mem_union.1 h with h | h
      · have := hB _ (mem_filter.1 h).1; omega
      · rw [mem_inter, mem_singleton] at h; omega
    have hdel : (U ∩ {(D : ℤ)}).card = del D B := by
      unfold del
      rw [← hU]
      split_ifs with h
      · rw [inter_singleton_of_mem h, card_singleton]
      · rw [inter_singleton_of_notMem h, card_empty]
    rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1,
      card_image_of_injective _ (add_right_injective _), hdel]
  have h2 : W 2 (insert 0 (insert (D : ℤ) B)) + (U ∩ V).card = U.card + V.card := by
    rw [W, S_two_endpoints hB hD]
    exact card_union_add_card_inter U V
  -- the triple sums
  set U2 := U ∪ U.image ((D : ℤ) + ·) with hU2
  set H := B.filter (fun x => x ∈ U ∨ (D : ℤ) + x ∈ U) with hH
  have hold : (old D B).card + H.card = U2.card + B.card := by
    have h1 := card_union_add_card_inter U2 (B.image ((D : ℤ) + ·))
    rw [card_image_of_injective _ (add_right_injective _)] at h1
    have e : U2 ∩ B.image ((D : ℤ) + ·) = H.image ((D : ℤ) + ·) := by
      ext v
      simp only [hU2, hH, mem_inter, mem_union, mem_image, mem_filter]
      constructor
      · rintro ⟨h, x, hx, rfl⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rcases h with h | ⟨u, hu, h⟩
        · exact Or.inr h
        · rw [add_right_injective (D : ℤ) h] at hu
          exact Or.inl hu
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        refine ⟨?_, x, hx, rfl⟩
        rcases h with h | h
        · exact Or.inr ⟨x, h, rfl⟩
        · exact Or.inl h
    rw [e, card_image_of_injective _ (add_right_injective _)] at h1
    exact h1
  have h3 : W 3 (insert 0 (insert (D : ℤ) B)) = (old D B).card + EE D B := by
    rw [W, S_three_endpoints hB hD, EE, union_comm, ← card_sdiff_add_card, add_comm]
  have h4 : H.card + qq D B = P.card + Q.card := by
    have h1 := card_union_add_card_inter P Q
    have e1 : P ∪ Q = H := by rw [hP, hQ, hH, filter_or]
    have e2 : (P ∩ Q).card = qq D B := by
      unfold qq
      rw [hP, hQ, ← filter_and, hU]
    rw [e1, e2] at h1
    exact h1
  have h5 := card_union_shift hB
  rw [← hU, ← hU2] at h5
  omega

/-- If the pair sums occupy few residues and `|B| ≥ 5`, the inequality is strict. -/
lemma dense_strict (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) (hm : 5 ≤ B.card)
    (hr : 2 * (R (res D B)).card + 4 < 3 * B.card) :
    W 2 (insert 0 (insert (D : ℤ) B)) < W 3 (insert 0 (insert (D : ℤ) B)) := by
  have : NeZero D := ⟨hD.ne'⟩
  have hcard := card_res hB
  obtain ⟨b, hb, H, hcoset, hRH, hle⟩ := dense_structure (B := res D B) (by omega) (by omega)
  have hres : ∀ x ∈ B, (x : ZMod D) ∈ res D B := fun x hx => mem_image_of_mem _ hx
  have htri : ∀ s ∈ S 3 B, (s : ZMod D) - (b + b + b) ∈ H := by
    intro s hs
    obtain ⟨x, hx, y, hy, z, hz, _, _, _, rfl⟩ := mem_S_three.1 hs
    have := H.add_mem (H.add_mem (hcoset _ (hres x hx)) (hcoset _ (hres y hy)))
      (hcoset _ (hres z hz))
    rw [show (x : ZMod D) - b + ((y : ZMod D) - b) + ((z : ZMod D) - b)
      = (x : ZMod D) + y + z - (b + b + b) by ring] at this
    rwa [Int.cast_add, Int.cast_add]
  have hold : ∀ s ∈ old D B, (s : ZMod D) ∈ R (res D B) ∨ s ∈ B.image ((D : ℤ) + ·) := by
    intro s hs
    rw [old, mem_union, mem_union] at hs
    rcases hs with (h | h) | h
    · exact Or.inl (res_S_two hB ▸ mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
      refine Or.inl ?_
      rw [show (((D : ℤ) + u : ℤ) : ZMod D) = (u : ZMod D) by simp, ← res_S_two hB]
      exact mem_image_of_mem _ hu
    · exact Or.inr h
  have hcount := exact_count hB hD
  have h3 := three_mul_le_card_S B (by omega)
  have hdel : (0 : ZMod D) ∈ R (res D B) → del D B = 1 := by
    intro h
    rw [← res_S_two hB, mem_image] at h
    obtain ⟨u, hu, h⟩ := h
    have := S_two_bounds hB u hu
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    have hD' : (0 : ℤ) < D := by omega
    have hk1 : k < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hD'.le
      omega
    have hk2 : 0 < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hD'.le
      omega
    obtain rfl : k = 1 := by omega
    rw [mul_one] at hk
    rw [del, ← hk, ite_eq_left hu]
  by_cases h2b : (b + b : ZMod D) ∈ H
  · have h0R : (0 : ZMod D) ∈ R (res D B) := by
      rw [hRH, zero_sub]
      exact H.neg_mem h2b
    have := hdel h0R
    by_cases hbH : (b : ZMod D) ∈ H
    · have hsub : res D B ⊆ (R (res D B)).erase 0 := by
        intro x hx
        have hxH : x ∈ H := by
          have := H.add_mem (hcoset x hx) hbH
          rwa [sub_add_cancel] at this
        refine mem_erase.2 ⟨?_, (hRH _).2 (H.sub_mem hxH h2b)⟩
        rintro rfl
        obtain ⟨y, hy, h⟩ := mem_image.1 hx
        have := hB y hy
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
        have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
        omega
      have := card_le_card hsub
      rw [card_erase_of_mem h0R] at this
      have := card_pos.2 ⟨_, h0R⟩
      omega
    · have hE : (S 3 B).card ≤ EE D B + B.card := by
        have hsub : S 3 B ⊆ (S 3 B \ old D B) ∪ B.image ((D : ℤ) + ·) := by
          intro s hs
          rw [mem_union, mem_sdiff]
          by_cases h : s ∈ old D B
          · refine Or.inr ((hold s h).resolve_left fun hR => hbH ?_)
            have := H.sub_mem ((hRH _).1 hR) (htri s hs)
            rwa [show (s : ZMod D) - (b + b) - ((s : ZMod D) - (b + b + b)) = (b : ZMod D) by ring]
              at this
          · exact Or.inl ⟨hs, h⟩
        have := (card_le_card hsub).trans (card_union_le _ _)
        rwa [card_image_of_injective _ (add_right_injective _)] at this
      omega
  · have hbH : (b : ZMod D) ∉ H := fun h => h2b (H.add_mem h h)
    have hE : (S 3 B).card ≤ EE D B := by
      apply card_le_card
      intro s hs
      rw [mem_sdiff]
      refine ⟨hs, fun h => ?_⟩
      rcases hold s h with hR | h
      · apply hbH
        have := H.sub_mem ((hRH _).1 hR) (htri s hs)
        rwa [show (s : ZMod D) - (b + b) - ((s : ZMod D) - (b + b + b)) = (b : ZMod D) by ring]
          at this
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
        apply h2b
        have h1 := H.sub_mem (hcoset _ (hres x hx)) (htri _ hs)
        rwa [show (x : ZMod D) - b - ((((D : ℤ) + x : ℤ) : ZMod D) - (b + b + b)) = b + b by
          simp] at h1
    omega

/-- Membership in the set of pair sums of `{b, c, b + h, c + h}`. -/
lemma mem_four {b c h v : ℤ} (hb : 0 < b) (hbc : b < c) (hch : c < h) :
    v ∈ S 2 ({b, c, b + h, c + h} : Finset ℤ) ↔
      v = b + c ∨ v = b + c + h ∨ v = b + c + 2 * h ∨ v = 2 * b + h ∨ v = 2 * c + h := by
  rw [mem_S_two]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    simp only [mem_insert, mem_singleton] at hx hy
    omega
  · have m1 : b ∈ ({b, c, b + h, c + h} : Finset ℤ) := by simp
    have m2 : c ∈ ({b, c, b + h, c + h} : Finset ℤ) := by simp
    have m3 : b + h ∈ ({b, c, b + h, c + h} : Finset ℤ) := by simp
    have m4 : c + h ∈ ({b, c, b + h, c + h} : Finset ℤ) := by simp
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨b, m1, c, m2, by omega, rfl⟩
    · exact ⟨b, m1, c + h, m4, by omega, by ring⟩
    · exact ⟨b + h, m3, c + h, m4, by omega, by ring⟩
    · exact ⟨b, m1, b + h, m3, by omega, by ring⟩
    · exact ⟨c, m2, c + h, m4, by omega, by ring⟩

/-- Membership in the triple sums obtained with an endpoint. -/
lemma mem_old_four {b c h v : ℤ} (hD : (D : ℤ) = 2 * h) (hb : 0 < b) (hbc : b < c) (hch : c < h) :
    v ∈ old D ({b, c, b + h, c + h} : Finset ℤ) ↔
      (v = b + c ∨ v = b + c + h ∨ v = b + c + 2 * h ∨ v = 2 * b + h ∨ v = 2 * c + h) ∨
      (v - 2 * h = b + c ∨ v - 2 * h = b + c + h ∨ v - 2 * h = b + c + 2 * h ∨
        v - 2 * h = 2 * b + h ∨ v - 2 * h = 2 * c + h) ∨
      (v = b + 2 * h ∨ v = c + 2 * h ∨ v = b + 3 * h ∨ v = c + 3 * h) := by
  have e : ∀ (s : Finset ℤ), v ∈ s.image ((D : ℤ) + ·) ↔ v - 2 * h ∈ s := by
    intro s
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hD, add_sub_cancel_left]
    · intro hx
      exact ⟨_, hx, by rw [hD]; ring⟩
  rw [old, mem_union, mem_union, e, e, mem_four hb hbc hch, mem_four hb hbc hch, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  simp only [mem_insert, mem_singleton]
  omega

/-- The case of four interior elements `{b, c, b + h, c + h}` with `D = 2 h`. -/
lemma four_count {b c h : ℤ} (hD : (D : ℤ) = 2 * h) (hb : 0 < b) (hbc : b < c) (hch : c < h) :
    let B : Finset ℤ := {b, c, b + h, c + h}
    qq D B = 0 ∧ (del D B = 1 ↔ b + c = h ∨ 2 * b = h ∨ 2 * c = h) ∧
      (b + c = h → EE D B = 0) ∧ (b + c ≠ h → 1 ≤ EE D B) ∧
      (b + c ≠ h → del D B = 0 → 2 ≤ EE D B) := by
  intro B
  have mS := fun v => mem_four (v := v) hb hbc hch
  have mO := fun v => mem_old_four (D := D) (v := v) hD hb hbc hch
  have hB4 : ∀ v, v ∈ B ↔ v = b ∨ v = c ∨ v = b + h ∨ v = c + h := fun v => by
    simp only [B, mem_insert, mem_singleton]
  have hq : qq D B = 0 := by
    rw [qq, card_eq_zero, filter_eq_empty_iff]
    intro x hx ⟨h1, h2⟩
    rw [hB4] at hx
    rw [show S 2 B = S 2 {b, c, b + h, c + h} from rfl, mS] at h1 h2
    omega
  have hdel : (D : ℤ) ∈ S 2 B ↔ b + c = h ∨ 2 * b = h ∨ 2 * c = h := by
    rw [show S 2 B = S 2 {b, c, b + h, c + h} from rfl, mS, hD]
    omega
  have hS3 : ∀ v ∈ S 3 B, v = 2 * b + c + h ∨ v = 2 * b + c + 2 * h ∨
      v = b + 2 * c + h ∨ v = b + 2 * c + 2 * h := by
    intro v hv
    obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, rfl⟩ := mem_S_three.1 hv
    rw [hB4] at hx hy hz
    omega
  have hmem : ∀ x y z, x ∈ B → y ∈ B → z ∈ B → x ≠ y → x ≠ z → y ≠ z → x + y + z ∈ S 3 B :=
    fun x y z hx hy hz h1 h2 h3 => mem_S_three.2 ⟨x, hx, y, hy, z, hz, h1, h2, h3, rfl⟩
  have m1 : b ∈ B := (hB4 _).2 (Or.inl rfl)
  have m2 : c ∈ B := (hB4 _).2 (Or.inr (Or.inl rfl))
  have m3 : b + h ∈ B := (hB4 _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have m4 : c + h ∈ B := (hB4 _).2 (Or.inr (Or.inr (Or.inr rfl)))
  have X1 : 2 * b + c + h ∈ S 3 B := by
    have := hmem b c (b + h) m1 m2 m3 (by omega) (by omega) (by omega)
    rwa [show b + c + (b + h) = 2 * b + c + h by ring] at this
  have X2 : 2 * b + c + 2 * h ∈ S 3 B := by
    have := hmem b (b + h) (c + h) m1 m3 m4 (by omega) (by omega) (by omega)
    rwa [show b + (b + h) + (c + h) = 2 * b + c + 2 * h by ring] at this
  have Y1 : b + 2 * c + h ∈ S 3 B := by
    have := hmem b c (c + h) m1 m2 m4 (by omega) (by omega) (by omega)
    rwa [show b + c + (c + h) = b + 2 * c + h by ring] at this
  have Y2 : b + 2 * c + 2 * h ∈ S 3 B := by
    have := hmem c (b + h) (c + h) m2 m3 m4 (by omega) (by omega) (by omega)
    rwa [show c + (b + h) + (c + h) = b + 2 * c + 2 * h by ring] at this
  have hE : ∀ v ∈ S 3 B, v ∉ old D B → v ∈ S 3 B \ old D B := fun v h1 h2 =>
    mem_sdiff.2 ⟨h1, h2⟩
  have hX : ∀ v, v = 2 * b + c + h ∨ v = 2 * b + c + 2 * h → v ∈ old D B →
      b + c = h ∨ 2 * b = h ∨ 2 * b = c ∨ 2 * b = c + h := by
    intro v hv h1
    rw [show old D B = old D {b, c, b + h, c + h} from rfl, mO] at h1
    rcases hv with rfl | rfl <;> omega
  have hY : ∀ v, v = b + 2 * c + h ∨ v = b + 2 * c + 2 * h → v ∈ old D B →
      b + c = h ∨ 2 * c = h ∨ 2 * c = b + h := by
    intro v hv h1
    rw [show old D B = old D {b, c, b + h, c + h} from rfl, mO] at h1
    rcases hv with rfl | rfl <;> omega
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · rw [del, ← hdel]
    split_ifs with h <;> simp [h]
  · intro hbc'
    rw [EE, card_eq_zero, sdiff_eq_empty_iff_subset]
    intro v hv
    rw [show old D B = old D {b, c, b + h, c + h} from rfl, mO]
    have := hS3 v hv
    omega
  · intro hne
    rw [EE]
    apply card_pos.2
    by_cases h2b : 2 * b = h
    · by_cases h1 : b + 2 * c + h ∈ old D B
      · refine ⟨_, hE _ Y2 fun h2 => ?_⟩
        rw [show old D B = old D {b, c, b + h, c + h} from rfl, mO] at h1 h2
        omega
      · exact ⟨_, hE _ Y1 h1⟩
    · by_cases h2c : 2 * c = h
      · by_cases h1 : 2 * b + c + h ∈ old D B
        · refine ⟨_, hE _ X2 fun h2 => ?_⟩
          rw [show old D B = old D {b, c, b + h, c + h} from rfl, mO] at h1 h2
          omega
        · exact ⟨_, hE _ X1 h1⟩
      · by_cases h1 : 2 * b + c + h ∈ old D B
        · refine ⟨_, hE _ Y1 fun h2 => ?_⟩
          have := hX _ (Or.inl rfl) h1
          have := hY _ (Or.inl rfl) h2
          omega
        · exact ⟨_, hE _ X1 h1⟩
  · intro hne hd
    have hnd : ¬(b + c = h ∨ 2 * b = h ∨ 2 * c = h) := by
      rw [← hdel]
      intro h
      rw [del, ite_eq_left h] at hd
      exact one_ne_zero hd
    have key : (2 * b + c + h ∉ old D B ∧ 2 * b + c + 2 * h ∉ old D B) ∨
        (b + 2 * c + h ∉ old D B ∧ b + 2 * c + 2 * h ∉ old D B) := by
      by_contra hcon
      rw [not_or, not_and_or, not_and_or, not_not, not_not, not_not, not_not] at hcon
      have h1 : b + c = h ∨ 2 * b = h ∨ 2 * b = c ∨ 2 * b = c + h :=
        hcon.1.elim (hX _ (Or.inl rfl)) (hX _ (Or.inr rfl))
      have h2 : b + c = h ∨ 2 * c = h ∨ 2 * c = b + h :=
        hcon.2.elim (hY _ (Or.inl rfl)) (hY _ (Or.inr rfl))
      omega
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact one_lt_card.2 ⟨_, hE _ X1 h1, _, hE _ X2 h2, by omega⟩
    · exact one_lt_card.2 ⟨_, hE _ Y1 h1, _, hE _ Y2 h2, by omega⟩

/-- The shape of the interior in the equality case. -/
def Shape (D : ℕ) (B : Finset ℤ) : Prop :=
  ∃ b c : ℤ, 0 < b ∧ b < c ∧ (D : ℤ) = 2 * (b + c) ∧
    B = {b, c, b + (b + c), c + (b + c)}

/-- A four-element interior with four pair-sum residues. -/
lemma four_four (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) (hm : B.card = 4)
    (hr : (R (res D B)).card = 4) :
    ∃ b c h : ℤ, (D : ℤ) = 2 * h ∧ 0 < b ∧ b < c ∧ c < h ∧ B = {b, c, b + h, c + h} := by
  obtain ⟨a, a', g, hg, hg0, haa, hag, he⟩ :=
    four_case_four (B := res D B) (by rw [card_res hB, hm]) hr
  have lift : ∀ z ∈ ({a, a + g, a', a' + g} : Finset (ZMod D)), ∃ x ∈ B, (x : ZMod D) = z := by
    intro z hz
    rw [← he] at hz
    exact mem_image.1 hz
  -- two lifts differing by `g` are `D / 2` apart
  have half : ∀ x ∈ B, ∀ y ∈ B, (y : ZMod D) = x + g → 2 * (y - x) = D ∨ 2 * (x - y) = D := by
    intro x hx y hy h
    have h2 : ((2 * (y - x) : ℤ) : ZMod D) = 0 := by
      push_cast; rw [h]; linear_combination hg
    have h1 : ((y - x : ℤ) : ZMod D) ≠ 0 := by
      push_cast; rw [h, add_sub_cancel_left]; exact hg0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have := hB x hx
    have := hB y hy
    obtain ⟨k, hk⟩ := h2
    have hD' : (0 : ℤ) < D := by omega
    have hk1 : k < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hD'.le
      omega
    have hk2 : -2 < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hD'.le
      omega
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · right; omega
    · exact absurd (show (D : ℤ) ∣ y - x by rw [show y - x = 0 by omega]; exact dvd_zero _) h1
    · left; omega
  have pick : ∀ z : ZMod D, z ∈ ({a, a + g, a', a' + g} : Finset (ZMod D)) →
      z + g ∈ ({a, a + g, a', a' + g} : Finset (ZMod D)) →
      ∃ x h : ℤ, (D : ℤ) = 2 * h ∧ x ∈ B ∧ x + h ∈ B ∧
        ((x : ZMod D) = z ∨ (x : ZMod D) = z + g) ∧
        (((x + h : ℤ) : ZMod D) = z ∨ ((x + h : ℤ) : ZMod D) = z + g) := by
    intro z hz hzg
    obtain ⟨x, hx, ex⟩ := lift z hz
    obtain ⟨y, hy, ey⟩ := lift _ hzg
    have hxy : (y : ZMod D) = x + g := by rw [ex, ey]
    rcases half x hx y hy hxy with h | h
    · refine ⟨x, y - x, h.symm, hx, ?_, Or.inl ex, Or.inr ?_⟩
      · rwa [show x + (y - x) = y by ring]
      · rw [show x + (y - x) = y by ring]; exact ey
    · refine ⟨y, x - y, h.symm, hy, ?_, Or.inr ey, Or.inl ?_⟩
      · rwa [show y + (x - y) = x by ring]
      · rw [show y + (x - y) = x by ring]; exact ex
  obtain ⟨x, h, h1, hx, hxh, ex, exh⟩ := pick a (by simp) (by simp)
  obtain ⟨y, h', h2, hy, hyh, ey, eyh⟩ := pick a' (by simp) (by simp)
  obtain rfl : h' = h := by omega
  have hh : 0 < h' := by omega
  have d1 : a ≠ a' + g := fun e => hag (by rw [e, add_assoc, hg, add_zero])
  have d2 : a + g ≠ a' + g := fun e => haa (add_right_cancel e)
  have ne1 : x ≠ y := by
    rintro rfl
    rcases ex with ex | ex <;> rcases ey with ey | ey <;> rw [ex] at ey
    · exact haa ey
    · exact d1 ey
    · exact hag ey
    · exact d2 ey
  have ne2 : x ≠ y + h' := by
    intro e
    rw [e] at ex
    rcases ex with ex | ex <;> rcases eyh with ey | ey <;> rw [ex] at ey
    · exact haa ey
    · exact d1 ey
    · exact hag ey
    · exact d2 ey
  have ne3 : y ≠ x + h' := by
    intro e
    rw [← e] at exh
    rcases exh with ex | ex <;> rcases ey with ey | ey <;> rw [ex] at ey
    · exact haa ey
    · exact d1 ey
    · exact hag ey
    · exact d2 ey
  have hxr := (hB x hx).1
  have hyr := (hB y hy).1
  have hxr' := (hB _ hxh).2
  have hyr' := (hB _ hyh).2
  have hset : ∀ u v : ℤ, u ∈ B → v ∈ B → u + h' ∈ B → v + h' ∈ B → u < v → v < h' → 0 < u →
      B = {u, v, u + h', v + h'} := by
    intro u v hu hv huh hvh huv hvh' hu0
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, hu, hv, huh, hvh]
    · rw [hm, card_insert_of_notMem, card_insert_of_notMem, card_pair (by omega)]
      · simp only [mem_insert, mem_singleton]; omega
      · simp only [mem_insert, mem_singleton]; omega
  rcases lt_or_gt_of_ne ne1 with hlt | hlt
  · exact ⟨x, y, h', h1, hxr, hlt, by omega, hset x y hx hy hxh hyh hlt (by omega) hxr⟩
  · exact ⟨y, x, h', h1, hyr, hlt, by omega, hset y x hy hx hyh hxh hlt (by omega) hyr⟩

/-- The theorem for sets with endpoints `0` and `D`. -/
lemma core (hB : ∀ x ∈ B, 0 < x ∧ x < D) (hD : 0 < D) (hm : 4 ≤ B.card) :
    W 2 (insert 0 (insert (D : ℤ) B)) ≤ W 3 (insert 0 (insert (D : ℤ) B)) ∧
      (W 2 (insert 0 (insert (D : ℤ) B)) = W 3 (insert 0 (insert (D : ℤ) B)) → Shape D B) := by
  have : NeZero D := ⟨hD.ne'⟩
  have hcard := card_res hB
  have hcount := exact_count hB hD
  have strict : W 2 (insert 0 (insert (D : ℤ) B)) < W 3 (insert 0 (insert (D : ℤ) B)) →
      W 2 (insert 0 (insert (D : ℤ) B)) ≤ W 3 (insert 0 (insert (D : ℤ) B)) ∧
      (W 2 (insert 0 (insert (D : ℤ) B)) = W 3 (insert 0 (insert (D : ℤ) B)) → Shape D B) :=
    fun h => ⟨h.le, fun e => absurd e h.ne⟩
  have hB0 : (0 : ZMod D) ∉ res D B := by
    intro h
    obtain ⟨y, hy, h⟩ := mem_image.1 h
    have := hB y hy
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  -- consequences of `δ = E = 0`
  have h0R : del D B = 0 → (0 : ZMod D) ∉ R (res D B) := by
    intro hd h
    rw [← res_S_two hB, mem_image] at h
    obtain ⟨u, hu, h⟩ := h
    have := S_two_bounds hB u hu
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    have hD' : (0 : ℤ) < D := by omega
    have hk1 : k < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hD'.le
      omega
    have hk2 : 0 < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) hD'.le
      omega
    obtain rfl : k = 1 := by omega
    rw [mul_one] at hk
    rw [del, ← hk, ite_eq_left hu] at hd
    exact one_ne_zero hd
  have htr : EE D B = 0 → ∀ x ∈ res D B, ∀ y ∈ res D B, ∀ z ∈ res D B, x ≠ y → x ≠ z → y ≠ z →
      x + y + z ∈ R (res D B) ∨ x + y + z ∈ res D B := by
    intro hE x hx y hy z hz hxy hxz hyz
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    have h3 : x' + y' + z' ∈ S 3 B := mem_S_three.2 ⟨x', hx', y', hy', z', hz',
      fun h => hxy (by rw [h]), fun h => hxz (by rw [h]), fun h => hyz (by rw [h]), rfl⟩
    rw [EE, card_eq_zero, sdiff_eq_empty_iff_subset] at hE
    have h := hE h3
    rw [← Int.cast_add, ← Int.cast_add]
    rw [old, mem_union, mem_union] at h
    rcases h with (h | h) | h
    · exact Or.inl (res_S_two hB ▸ mem_image_of_mem _ h)
    · obtain ⟨u, hu, h⟩ := mem_image.1 h
      refine Or.inl ?_
      rw [← h, show (((D : ℤ) + u : ℤ) : ZMod D) = (u : ZMod D) by simp, ← res_S_two hB]
      exact mem_image_of_mem _ hu
    · obtain ⟨u, hu, h⟩ := mem_image.1 h
      refine Or.inr ?_
      rw [← h, show (((D : ℤ) + u : ℤ) : ZMod D) = (u : ZMod D) by simp]
      exact mem_image_of_mem _ hu
  by_cases hdense : 2 * (R (res D B)).card + 4 < 3 * B.card
  · rcases Nat.lt_or_ge B.card 5 with h4 | h5
    · obtain ⟨_, _, _, _, _, hle⟩ := dense_structure (B := res D B) (by omega) (by omega)
      omega
    · exact strict (dense_strict hB hD h5 hdense)
  by_cases hbig : B.card + 2 ≤ (R (res D B)).card
  · exact strict (by omega)
  have hm6 : B.card ≤ 6 := by omega
  by_cases h56 : 5 ≤ B.card
  · have hr : (R (res D B)).card = B.card + 1 := by omega
    refine strict ?_
    by_contra hcon
    have hd : del D B = 0 := by omega
    have hE : EE D B = 0 := by omega
    have hH : ∀ H : AddSubgroup (ZMod D), (∀ t ∈ L (res D B), t ∈ H) →
        ∀ s : Finset (ZMod D), (H : Set (ZMod D)) = s → 2 * B.card - 1 ≤ s.card := by
      intro H hL s hs
      have := big_group (B := res D B) (by omega) hB0 (h0R hd) (htr hE) s H hs hL
      rwa [hcard] at this
    rcases (show B.card = 5 ∨ B.card = 6 by omega) with h | h
    · refine five_case (B := res D B) (by rw [hcard, h]) (by rw [hr, h]) fun H hL s hs => ?_
      have := hH H hL s hs
      omega
    · refine six_case (B := res D B) (by rw [hcard, h]) (by rw [hr, h]) fun H hL s hs => ?_
      have := hH H hL s hs
      omega
  have hm4 : B.card = 4 := by omega
  have hr45 : (R (res D B)).card = 4 ∨ (R (res D B)).card = 5 := by omega
  rcases hr45 with hr | hr
  · obtain ⟨b, c, h, hDh, hb, hbc, hch, he⟩ := four_four hB hD hm4 hr
    obtain ⟨hq, hd, hE0, hE1, hE2⟩ := four_count (D := D) hDh hb hbc hch
    rw [← he] at hq hd hE0 hE1 hE2
    by_cases hbc' : b + c = h
    · have h1 := hd.2 (Or.inl hbc')
      have h2 := hE0 hbc'
      refine ⟨by omega, fun _ => ⟨b, c, hb, hbc, by omega, ?_⟩⟩
      rw [hbc']; exact he
    · refine strict ?_
      have h1 := hE1 hbc'
      have h3 : del D B = 0 ∨ del D B = 1 := by unfold del; split_ifs <;> simp
      rcases h3 with h3 | h3
      · have := hE2 hbc' h3
        omega
      · omega
  · refine strict ?_
    by_contra hcon
    have hd : del D B = 0 := by omega
    have hE : EE D B = 0 := by omega
    exact four_case_five (B := res D B) (by rw [hcard, hm4]) hr hB0 (h0R hd) (htr hE)

end Count

/-! ### The theorem -/

/-- The extremal six-element family, listed in increasing order when `i, j > 0`. -/
def family (i j : ℤ) : Finset ℤ :=
  {0, i, i + j, 3 * i + j, 3 * i + 2 * j, 4 * i + 2 * j}

lemma family_eq (b c : ℤ) :
    family b (c - b) = insert 0 (insert (2 * (b + c)) {b, c, b + (b + c), c + (b + c)}) := by
  unfold family
  rw [show b + (c - b) = c by ring, show 3 * b + (c - b) = b + (b + c) by ring,
    show 3 * b + 2 * (c - b) = c + (b + c) by ring,
    show 4 * b + 2 * (c - b) = 2 * (b + c) by ring]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- The sizes of `2^A` and `3^A` for the extremal family. -/
theorem family_counts {i j : ℤ} (hi : 0 < i) (hj : 0 < j) :
    W 2 (family i j) = (if i = j then 11 else 13) ∧
      W 3 (family i j) = (if i = j then 11 else 13) := by
  obtain ⟨c, rfl⟩ : ∃ c, j = c - i := ⟨i + j, by ring⟩
  have hbc : i < c := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = i + c := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = 2 * h := ⟨(2 * h).toNat, by omega⟩
  have hch : c < h := by omega
  set B : Finset ℤ := {i, c, i + h, c + h} with hBdef
  have hA : family i (c - i) = insert 0 (insert (D : ℤ) B) := by
    rw [family_eq, hD, hBdef, hh]
  have hB : ∀ x ∈ B, 0 < x ∧ x < D := by
    intro x hx
    simp only [hBdef, mem_insert, mem_singleton] at hx
    omega
  have hD0 : 0 < D := by omega
  have hBc : B.card = 4 := by
    rw [hBdef, card_insert_of_notMem, card_insert_of_notMem, card_pair (by omega)]
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  have mS := fun v => mem_four (v := v) hi hbc hch
  obtain ⟨hq, hd, hE0, -, -⟩ := four_count (D := D) hD hi hbc hch
  rw [← hBdef] at hq hd hE0 mS
  -- the pair sums
  have hU : (S 2 B).card = 5 := by
    have e : S 2 B = {i + c, i + c + h, i + c + 2 * h, 2 * i + h, 2 * c + h} := by
      ext v
      rw [mS]
      simp only [mem_insert, mem_singleton]
    rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_pair (by omega)]
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  have h2 : W 2 (family i (c - i)) = if i = c - i then 11 else 13 := by
    set V := B ∪ {(D : ℤ)} ∪ B.image ((D : ℤ) + ·) with hV
    have mV : ∀ v, v ∈ V ↔ v = i ∨ v = c ∨ v = i + h ∨ v = c + h ∨ v = 2 * h ∨
        v = i + 2 * h ∨ v = c + 2 * h ∨ v = i + 3 * h ∨ v = c + 3 * h := by
      intro v
      have e : v ∈ B.image ((D : ℤ) + ·) ↔ v - 2 * h ∈ B := by
        rw [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rwa [hD, add_sub_cancel_left]
        · intro hx
          exact ⟨_, hx, by rw [hD]; ring⟩
      simp only [hV, mem_union, e]
      simp only [hBdef, mem_insert, mem_singleton, hD]
      omega
    have hVc : V.card = 9 := by
      have e : V = {i, c, i + h, c + h, 2 * h, i + 2 * h, c + 2 * h, i + 3 * h, c + 3 * h} := by
        ext v
        rw [mV]
        simp only [mem_insert, mem_singleton]
      rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_pair (by omega)]
      all_goals simp only [mem_insert, mem_singleton]; omega
    have hI : S 2 B ∩ V = if i = c - i then {i + c + h, 2 * i + h, 2 * c + h} else {i + c + h} := by
      ext v
      rw [mem_inter, mS, mV]
      split_ifs with hij
      · simp only [mem_insert, mem_singleton]; omega
      · simp only [mem_singleton]; omega
    have hIc : (S 2 B ∩ V).card = if i = c - i then 3 else 1 := by
      rw [hI]
      split_ifs with hij
      · rw [card_insert_of_notMem, card_pair (by omega)]
        simp only [mem_insert, mem_singleton]; omega
      · rfl
    have := card_union_add_card_inter (S 2 B) V
    rw [hIc, hU, hVc, ← S_two_endpoints hB hD0, ← hA] at this
    rw [W]
    split_ifs at this ⊢ <;> omega
  have h3 : W 3 (family i (c - i)) = W 2 (family i (c - i)) := by
    have hcount := exact_count hB hD0
    have hr : (R (res D B)).card = 4 := by
      have h1 := card_union_shift hB
      have e : S 2 B ∪ (S 2 B).image ((D : ℤ) + ·) = S 2 B ∪ {2 * i + h + 2 * h, 2 * c + h + 2 * h,
          i + c + 3 * h, i + c + 4 * h} := by
        ext v
        have e' : v ∈ (S 2 B).image ((D : ℤ) + ·) ↔ v - 2 * h ∈ S 2 B := by
          rw [mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [hD, add_sub_cancel_left]
          · intro hx
            exact ⟨_, hx, by rw [hD]; ring⟩
        simp only [mem_union, e', mS, mem_insert, mem_singleton]
        omega
      have hN : ({2 * i + h + 2 * h, 2 * c + h + 2 * h, i + c + 3 * h, i + c + 4 * h}
          : Finset ℤ).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (by omega)]
        all_goals simp only [mem_insert, mem_singleton]; omega
      have hdisj : Disjoint (S 2 B) {2 * i + h + 2 * h, 2 * c + h + 2 * h, i + c + 3 * h,
          i + c + 4 * h} := by
        rw [disjoint_left]
        intro v hv hv'
        rw [mS] at hv
        simp only [mem_insert, mem_singleton] at hv'
        omega
      rw [e, card_union_of_disjoint hdisj, hN] at h1
      omega
    have h1 := hd.2 (Or.inl hh.symm)
    have h2 := hE0 hh.symm
    rw [hA]
    omega
  exact ⟨h2, h3.trans h2⟩

/-- A set with at least two elements is a translate of one with endpoints `0` and `D`. -/
lemma normalise (A : Finset ℤ) (hA : 2 ≤ A.card) :
    ∃ (c : ℤ) (D : ℕ) (B : Finset ℤ), 0 < D ∧ (∀ x ∈ B, 0 < x ∧ x < D) ∧ B.card + 2 = A.card ∧
      A = (insert 0 (insert (D : ℤ) B)).image (c + ·) := by
  have hne : A.Nonempty := card_pos.1 (by omega)
  set c := A.min' hne with hc
  set A' := A.image (fun x => x - c) with hA'
  have hA'c : A'.card = A.card := card_image_of_injective _ sub_left_injective
  have h0 : (0 : ℤ) ∈ A' := mem_image.2 ⟨c, min'_mem _ _, sub_self _⟩
  have hnonneg : ∀ x ∈ A', 0 ≤ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have : c ≤ y := min'_le _ _ hy
    omega
  have hne' : A'.Nonempty := ⟨0, h0⟩
  set d := A'.max' hne' with hd
  have hdA : d ∈ A' := max'_mem _ _
  have hd0 : 0 < d := by
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne (show 1 < A'.card by omega) 0
    have := hnonneg x hx
    have : x ≤ d := le_max' _ _ hx
    omega
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = d := ⟨d.toNat, by omega⟩
  set B := (A'.erase 0).erase d with hB
  have hdA0 : d ∈ A'.erase 0 := mem_erase.2 ⟨hd0.ne', hdA⟩
  refine ⟨c, D, B, by omega, ?_, ?_, ?_⟩
  · intro x hx
    rw [hB, mem_erase, mem_erase] at hx
    have := hnonneg x hx.2.2
    have : x ≤ d := le_max' _ _ hx.2.2
    omega
  · rw [hB, card_erase_of_mem hdA0, card_erase_of_mem h0]
    omega
  · rw [hD, hB, insert_erase hdA0, insert_erase h0, hA', image_image]
    conv_lhs => rw [← image_id (s := A)]
    apply image_congr
    intro x _
    simp

/-- **Petrov's question.** A set of at least six integers has at least as many sums of three
different elements as sums of two different elements. -/
theorem two_le_three (A : Finset ℤ) (hA : 6 ≤ A.card) : W 2 A ≤ W 3 A := by
  obtain ⟨c, D, B, hD, hB, hcard, he⟩ := normalise A (by omega)
  rw [he, W_translate, W_translate]
  exact (core hB hD (by omega)).1

/-- **The equality cases.** Equality holds exactly for translates of the family
`{0, i, i + j, 3i + j, 3i + 2j, 4i + 2j}` with `i, j > 0`. -/
theorem eq_iff (A : Finset ℤ) (hA : 6 ≤ A.card) :
    W 2 A = W 3 A ↔ ∃ c i j : ℤ, 0 < i ∧ 0 < j ∧ A = (family i j).image (c + ·) := by
  constructor
  · intro h
    obtain ⟨t, D, B, hD, hB, hcard, he⟩ := normalise A (by omega)
    rw [he, W_translate, W_translate] at h
    obtain ⟨b, c, hb, hbc, hDe, hBe⟩ := (core hB hD (by omega)).2 h
    refine ⟨t, b, c - b, hb, by omega, ?_⟩
    rw [family_eq, ← hDe, ← hBe]
    exact he
  · rintro ⟨c, i, j, hi, hj, rfl⟩
    rw [W_translate, W_translate, (family_counts hi hj).1, (family_counts hi hj).2]

/-- The inequality is strict from seven elements on. -/
theorem two_lt_three (A : Finset ℤ) (hA : 7 ≤ A.card) : W 2 A < W 3 A := by
  refine lt_of_le_of_ne (two_le_three A (by omega)) fun h => ?_
  obtain ⟨c, i, j, -, -, he⟩ := (eq_iff A (by omega)).1 h
  have h1 : (family i j).card ≤ 6 := by
    unfold family
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact card_le_three
  have h2 := card_image_le (s := family i j) (f := (c + ·))
  rw [← he] at h2
  omega

end PetrovPairTripleSums

