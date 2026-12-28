import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Restricted sums of a union of pairs

`P A j` is the number of distinct sums of `j` distinct elements of `A`, divided by the number of
`j`-element subsets. For a union of `N` pairs whose offsets are independent samples of one finite
law, the average of `P A j` is a weighted sum of the expected fractions `g s` of distinct subset
sums of `s` offsets.
-/

namespace GriffithsRestrictedSums

open Finset

/-- The number of distinct sums of `j` distinct elements of `A`. -/
def W (A : Finset ℤ) (j : ℕ) : ℕ := ((A.powersetCard j).image fun S => ∑ a ∈ S, a).card

/-- The number of distinct `j`-fold restricted sums divided by the number of `j`-subsets. -/
noncomputable def P (A : Finset ℤ) (j : ℕ) : ℝ := (W A j : ℝ) / (A.card.choose j : ℝ)

/-- The number of distinct subset sums of the family `d` over subsets of `I`. -/
def V {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (I : Finset ι) : ℕ :=
  (I.powerset.image fun T => ∑ i ∈ T, d i).card

lemma ternary_inj : ∀ (N : ℕ) (o o' : Fin N → ℕ), (∀ i, o i < 3) → (∀ i, o' i < 3) →
    ∑ i : Fin N, 3 ^ (i : ℕ) * o i = ∑ i : Fin N, 3 ^ (i : ℕ) * o' i → o = o'
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | N + 1, o, o', h, h', e => by
    have key : ∀ f : Fin (N + 1) → ℕ, ∑ i : Fin (N + 1), 3 ^ (i : ℕ) * f i =
        f 0 + 3 * ∑ i : Fin N, 3 ^ (i : ℕ) * f i.succ := by
      intro f
      rw [Fin.sum_univ_succ, mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [key o, key o'] at e
    have h0 := h 0
    have h0' := h' 0
    have e0 : o 0 = o' 0 := by omega
    have e1 := ternary_inj N (fun i => o i.succ) (fun i => o' i.succ) (fun i => h _)
      (fun i => h' _) (by omega)
    funext i
    refine Fin.cases e0 (fun i => ?_) i
    exact congrFun e1 i

section pairs

variable {N : ℕ} (d : Fin N → ℕ) (B : ℕ)

/-- The first elements of the pairs. -/
def lo (i : Fin N) : ℤ := (B * 3 ^ (i : ℕ) : ℕ)

/-- The second elements of the pairs. -/
def hi (i : Fin N) : ℤ := (B * 3 ^ (i : ℕ) + d i : ℕ)

/-- The union of the pairs. -/
def pairSet : Finset ℤ := univ.image (lo (N := N) B) ∪ univ.image (hi d B)

variable {d B}

lemma pow_pair_inj (hB : ∀ i, d i < B) {i j : Fin N} {x y : ℕ} (hx : x < B) (hy : y < B)
    (h : B * 3 ^ (i : ℕ) + x = B * 3 ^ (j : ℕ) + y) : i = j ∧ x = y := by
  have hB0 : 0 < B := (Nat.zero_le _).trans_lt (hB i)
  have h1 : (B * 3 ^ (i : ℕ) + x) / B = 3 ^ (i : ℕ) := by
    rw [Nat.mul_add_div hB0, Nat.div_eq_of_lt hx, add_zero]
  have h2 : (B * 3 ^ (j : ℕ) + y) / B = 3 ^ (j : ℕ) := by
    rw [Nat.mul_add_div hB0, Nat.div_eq_of_lt hy, add_zero]
  rw [h, h2] at h1
  have h3 : (j : ℕ) = i := Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) h1
  have h4 : i = j := Fin.ext h3.symm
  subst h4
  exact ⟨rfl, by omega⟩

lemma lo_inj (hB : ∀ i, d i < B) : Function.Injective (lo (N := N) B) := by
  intro i j h
  have hB0 : 0 < B := (Nat.zero_le _).trans_lt (hB i)
  have h' : B * 3 ^ (i : ℕ) + 0 = B * 3 ^ (j : ℕ) + 0 := by
    simpa [lo, hB0.ne'] using h
  exact (pow_pair_inj hB hB0 hB0 h').1

lemma hi_inj (hB : ∀ i, d i < B) : Function.Injective (hi d B) := by
  intro i j h
  have h' : B * 3 ^ (i : ℕ) + d i = B * 3 ^ (j : ℕ) + d j := by
    unfold hi at h; exact_mod_cast h
  exact (pow_pair_inj hB (hB i) (hB j) h').1

lemma lo_ne_hi (hd : ∀ i, 0 < d i) (hB : ∀ i, d i < B) (i j : Fin N) : lo B i ≠ hi d B j := by
  intro h
  have h' : B * 3 ^ (i : ℕ) + 0 = B * 3 ^ (j : ℕ) + d j := by
    unfold hi lo at h; exact_mod_cast h
  have := (pow_pair_inj hB ((Nat.zero_le _).trans_lt (hB i)) (hB j) h').2
  have := hd j
  omega

lemma disj (hd : ∀ i, 0 < d i) (hB : ∀ i, d i < B) (S S' : Finset (Fin N)) :
    Disjoint (S.image (lo B)) (S'.image (hi d B)) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i, _, rfl⟩ := mem_image.1 ha
  obtain ⟨j, _, h⟩ := mem_image.1 hb
  exact lo_ne_hi hd hB i j h.symm

lemma card_pairSet (hd : ∀ i, 0 < d i) (hB : ∀ i, d i < B) : (pairSet d B).card = 2 * N := by
  rw [pairSet, card_union_of_disjoint (disj hd hB _ _), card_image_of_injective _ (lo_inj hB),
    card_image_of_injective _ (hi_inj hB), card_univ, Fintype.card_fin]
  ring

lemma pairSet_pos (hd : ∀ i, 0 < d i) (hB : ∀ i, d i < B) : ∀ a ∈ pairSet d B, 0 < a := by
  intro a ha
  have hB0 : ∀ i : Fin N, 0 < B := fun i => (Nat.zero_le _).trans_lt (hB i)
  rcases mem_union.1 ha with h | h
  · obtain ⟨i, _, rfl⟩ := mem_image.1 h
    unfold lo
    have := hB0 i
    exact_mod_cast (by positivity : 0 < B * 3 ^ (i : ℕ))
  · obtain ⟨i, _, rfl⟩ := mem_image.1 h
    unfold hi
    have := hd i
    exact_mod_cast (by positivity : 0 < B * 3 ^ (i : ℕ) + d i)

/-- The sum of a selection with singleton pairs `I`, full pairs `F` and upper singletons `T`. -/
def selVal (d : Fin N → ℕ) (B : ℕ) (I F T : Finset (Fin N)) : ℕ :=
  B * ∑ i : Fin N, 3 ^ (i : ℕ) * ((if i ∈ I then 1 else 0) + if i ∈ F then 2 else 0) +
    (∑ i ∈ F, d i + ∑ i ∈ T, d i)

/-- The occupancy patterns of selections of `j` elements. -/
def pats (N j : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
  univ.filter fun p => Disjoint p.1 p.2 ∧ p.1.card + 2 * p.2.card = j

lemma sum_lo (S : Finset (Fin N)) :
    ∑ i ∈ S, lo B i = ((B * ∑ i : Fin N, 3 ^ (i : ℕ) * (if i ∈ S then 1 else 0) : ℕ) : ℤ) := by
  unfold lo
  rw [← Nat.cast_sum, mul_sum]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [sum_eq_zero (s := univ.filter (fun i => ¬ i ∈ S)) (by
    intro i hi; simp [(mem_filter.1 hi).2])]
  rw [add_zero]
  have : univ.filter (· ∈ S) = S := by ext; simp
  rw [this]
  exact sum_congr rfl fun i hi => by simp [hi]

lemma sumset_pairSet (hd : ∀ i, 0 < d i) (hB : ∀ i, d i < B) (j : ℕ) :
    ((pairSet d B).powersetCard j).image (fun S => ∑ a ∈ S, a) =
      (pats N j).biUnion fun p => (p.1.powerset.image (fun T => ∑ i ∈ T, d i)).image
        fun t => ((B * ∑ i : Fin N, 3 ^ (i : ℕ) * ((if i ∈ p.1 then 1 else 0) + if i ∈ p.2 then 2 else 0) +
          (∑ i ∈ p.2, d i + t) : ℕ) : ℤ) := by
  have key : ∀ S0 S1 : Finset (Fin N),
      ∑ a ∈ S0.image (lo B) ∪ S1.image (hi d B), a =
        (selVal d B (symmDiff S0 S1) (S0 ∩ S1) (S1 \ S0) : ℤ) := by
    intro S0 S1
    rw [sum_union (disj hd hB _ _), sum_image (lo_inj hB).injOn, sum_image (hi_inj hB).injOn]
    have : ∀ i, hi d B i = lo B i + d i := by intro i; unfold hi lo; push_cast; ring
    simp only [this, sum_add_distrib]
    rw [sum_lo, sum_lo, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    unfold selVal
    rw [← add_assoc, ← mul_add, ← sum_add_distrib]
    congr 1
    · congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases h0 : i ∈ S0 <;> by_cases h1 : i ∈ S1 <;> simp [h0, h1, mem_symmDiff]
      ring
    · rw [← sum_union (by
        rw [disjoint_left]; intro i; simp only [mem_inter, mem_sdiff]; tauto)]
      congr 1
      ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have cardkey : ∀ S0 S1 : Finset (Fin N),
      (S0.image (lo B) ∪ S1.image (hi d B)).card =
        (symmDiff S0 S1).card + 2 * (S0 ∩ S1).card := by
    intro S0 S1
    rw [card_union_of_disjoint (disj hd hB _ _), card_image_of_injective _ (lo_inj hB),
      card_image_of_injective _ (hi_inj hB)]
    have h1 := card_sdiff_add_card_inter S0 S1
    have h2 := card_sdiff_add_card_inter S1 S0
    rw [inter_comm] at h2
    have h3 : (symmDiff S0 S1).card = (S0 \ S1).card + (S1 \ S0).card := by
      rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
      rw [disjoint_left]; intro i; simp only [mem_sdiff]; tauto
    omega
  ext z
  simp only [mem_image, mem_biUnion, mem_powersetCard, mem_powerset]
  constructor
  · rintro ⟨S, ⟨hS, hc⟩, rfl⟩
    set S0 : Finset (Fin N) := univ.filter (fun i => lo B i ∈ S)
    set S1 : Finset (Fin N) := univ.filter (fun i => hi d B i ∈ S)
    have hSe : S = S0.image (lo B) ∪ S1.image (hi d B) := by
      ext a
      simp only [mem_union, mem_image, S0, S1, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        rcases mem_union.1 (hS ha) with h | h
        · obtain ⟨i, _, rfl⟩ := mem_image.1 h
          exact Or.inl ⟨i, ha, rfl⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.1 h
          exact Or.inr ⟨i, ha, rfl⟩
      · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩) <;> exact h
    refine ⟨(symmDiff S0 S1, S0 ∩ S1), ?_, _, ⟨S1 \ S0, ?_, rfl⟩, ?_⟩
    · simp only [pats, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]; intro i; simp only [mem_symmDiff, mem_inter]; tauto
      · rw [← cardkey, ← hSe, hc]
    · intro i; simp only [mem_symmDiff, mem_sdiff]; tauto
    · rw [hSe, key]; rfl
  · rintro ⟨⟨I, F⟩, hp, t, ⟨T, hT, rfl⟩, rfl⟩
    simp only [pats, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hdis, hcard⟩ := hp
    simp only at hT
    rw [disjoint_left] at hdis
    have e1 : symmDiff ((I \ T) ∪ F) (T ∪ F) = I := by
      ext i
      have a := @hdis i
      have b := @hT i
      simp only [mem_symmDiff, mem_union, mem_sdiff]; tauto
    have e2 : ((I \ T) ∪ F) ∩ (T ∪ F) = F := by
      ext i
      have a := @hdis i
      have b := @hT i
      simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have e3 : (T ∪ F) \ ((I \ T) ∪ F) = T := by
      ext i
      have a := @hdis i
      have b := @hT i
      simp only [mem_union, mem_sdiff]; tauto
    refine ⟨((I \ T) ∪ F).image (lo B) ∪ (T ∪ F).image (hi d B), ⟨?_, ?_⟩, ?_⟩
    · exact union_subset_union (image_subset_image (subset_univ _))
        (image_subset_image (subset_univ _))
    · rw [cardkey, e1, e2, hcard]
    · rw [key, e1, e2, e3]; rfl

lemma W_pairSet (hd : ∀ i, 0 < d i) (hB : 2 * ∑ i, d i < B) (j : ℕ) :
    W (pairSet d B) j = ∑ p ∈ pats N j, V d p.1 := by
  have hle : ∀ S : Finset (Fin N), ∑ i ∈ S, d i ≤ ∑ i, d i := fun S =>
    sum_le_sum_of_subset (subset_univ S)
  have hB' : ∀ i, d i < B := fun i => by
    have := hle {i}
    rw [sum_singleton] at this
    omega
  unfold W
  rw [sumset_pairSet hd hB' j, card_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injective]
    · rfl
    · intro a b h
      simp only [Nat.cast_inj] at h
      omega
  · intro p hp p' hp' hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    simp only [mem_image, mem_powerset] at hz hz'
    obtain ⟨_, ⟨T, hT, rfl⟩, rfl⟩ := hz
    obtain ⟨_, ⟨T', hT', rfl⟩, h⟩ := hz'
    rw [Nat.cast_inj] at h
    have hB0 : 0 < B := by omega
    have a1 := hle T; have a2 := hle T'; have a3 := hle p.2; have a4 := hle p'.2
    have h1 := congrArg (· / B) h
    rw [Nat.mul_add_div hB0, Nat.mul_add_div hB0, Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega), add_zero, add_zero] at h1
    have hd1 := (mem_filter.1 (mem_coe.1 hp)).2.1
    have hd2 := (mem_filter.1 (mem_coe.1 hp')).2.1
    rw [disjoint_left] at hd1 hd2
    have h2 := ternary_inj N _ _ (fun i => by
        have := @hd2 i; split_ifs <;> simp_all) (fun i => by
        have := @hd1 i; split_ifs <;> simp_all) h1
    apply hne
    refine Prod.ext ?_ ?_ <;> ext i <;> have h3 := congrFun h2 i <;> have := @hd1 i <;>
      have := @hd2 i <;> split_ifs at h3 <;> simp_all

end pairs

end GriffithsRestrictedSums
