import Conjectures.ErdosBarrierHeights.SharpSieve
import Conjectures.ErdosBarrierHeights.Esym

/-!
# Exact prime sets at one or two shifts

For a set `P` of primes, `hits P h n` is the set of `p ∈ P` with `n ≡ h` modulo `p`. The sieve gives
the number of `n` with one or two prescribed sets, and the excess from primes dividing the
difference of the shifts averages out over pairs of shifts.
-/

namespace ErdosBarrierHeights

open Finset
open HallTenenbaumMinimum (Classes classes_forall exp_neg_le_one_sub sum_inv_sq_le card_modEq_near)
open scoped Classical

/-- The primes of `P` dividing `n - h`. -/
noncomputable def hits (P : Finset ℕ) (h n : ℕ) : Finset ℕ := P.filter fun p => n ≡ h [MOD p]

/-- Comparison of filtered sets whose decision procedures may differ. -/
theorem card_filter_le_of_imp {S : Finset ℕ} {p q : ℕ → Prop} {i : DecidablePred p}
    {j : DecidablePred q} (h : ∀ n ∈ S, p n → q n) :
    (@Finset.filter ℕ p i S).card ≤ (@Finset.filter ℕ q j S).card := by
  refine card_le_card fun n hn => ?_
  rw [mem_filter] at hn ⊢
  exact ⟨hn.1, h n hn.1 hn.2⟩

theorem card_filter_eq_of_iff {S T : Finset ℕ} {p : ℕ → Prop} {i : DecidablePred p}
    (h : ∀ n, n ∈ S ∧ p n ↔ n ∈ T) : (@Finset.filter ℕ p i S).card = T.card := by
  congr 1
  ext n
  rw [mem_filter, h]

theorem classes_modEq (q h : ℕ) (hq : 0 < q) : Classes (fun n => n ≡ h [MOD q]) q 1 where
  pos := hq
  mod n := by unfold Nat.ModEq; rw [Nat.mod_mod]
  card := by
    rw [card_filter_eq_of_iff (T := {h % q}), card_singleton]
    intro n
    simp only [mem_range, mem_singleton, Nat.ModEq]
    constructor
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
    · rintro rfl; exact ⟨Nat.mod_lt _ hq, Nat.mod_mod _ _⟩

theorem classes_or (q h j : ℕ) (hq : 0 < q) :
    Classes (fun n => n ≡ h [MOD q] ∨ n ≡ j [MOD q]) q (if h ≡ j [MOD q] then 1 else 2) where
  pos := hq
  mod n := by unfold Nat.ModEq; rw [Nat.mod_mod]
  card := by
    rw [card_filter_eq_of_iff (T := {h % q, j % q})]
    swap
    · intro n
      simp only [mem_range, mem_insert, mem_singleton, Nat.ModEq]
      constructor
      · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
      · rintro (rfl | rfl)
        · exact ⟨Nat.mod_lt _ hq, Or.inl (Nat.mod_mod _ _)⟩
        · exact ⟨Nat.mod_lt _ hq, Or.inr (Nat.mod_mod _ _)⟩
    split_ifs with h1
    · rw [show h % q = j % q from h1]; simp
    · exact card_pair h1

theorem modEq_prod {U : Finset ℕ} {h j : ℕ} (hU : ∀ p ∈ U, p.Prime) (hm : ∀ p ∈ U, h ≡ j [MOD p]) :
    h ≡ j [MOD ∏ p ∈ U, p] := by
  induction U using Finset.induction_on with
  | empty => exact Nat.modEq_one
  | insert a U ha ih =>
    rw [prod_insert ha]
    refine (Nat.modEq_and_modEq_iff_modEq_mul ?_).1 ⟨hm a (mem_insert_self _ _),
      ih (fun p hp => hU p (mem_insert_of_mem hp)) fun p hp => hm p (mem_insert_of_mem hp)⟩
    exact Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes (hU a (mem_insert_self _ _))
      (hU p (mem_insert_of_mem hp))).2 fun h => ha (h ▸ hp)

section Counts

variable {P : Finset ℕ} {η : ℝ} {E z N X : ℕ}

/-- The conclusion of `sieve_sharp` for two excluded classes. -/
def SharpBound (η : ℝ) (E : ℕ) : Prop := ∀ z : ℕ, 2 ≤ z →
    ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ Nat.primesLE z → (∀ p ∈ 𝒬, 2 * 2 < p) → ∀ (H : ℕ → ℕ → Prop) (ρ : ℕ → ℕ),
    (∀ p ∈ 𝒬, Classes (H p) p (ρ p) ∧ ρ p ≤ 2) → ∀ (B : ℕ → Prop) (q r : ℕ), Classes B q r →
    (∀ p ∈ 𝒬, q.Coprime p) → ∀ u v : ℕ, u ≤ v →
    (1 - η) * ((r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p)) - r * (z : ℝ) ^ E ≤
      (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ∧
    (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ≤
      (1 + η) * ((r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p)) +
        r * (z : ℝ) ^ E

theorem coprime_prod_of_disjoint (hP : ∀ p ∈ P, p.Prime) {B : Finset ℕ} (hB : B ⊆ P) {p : ℕ}
    (hp : p ∈ P \ B) : (∏ q ∈ B, q).Coprime p := by
  rw [mem_sdiff] at hp
  refine Nat.Coprime.prod_left fun q hq => ?_
  exact (Nat.coprime_primes (hP q (hB hq)) (hP p hp.1)).2 fun h => hp.2 (h ▸ hq)

theorem single_count_ge (hE : SharpBound η E) (hη : η ≤ 1) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (h : ℕ) {B : Finset ℕ}
    (hB : B ⊆ P) :
    (1 - η) * (((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, 1 / (p : ℝ))) -
      (z : ℝ) ^ E ≤ (((Ioc N X).filter fun n => hits P h n = B).card : ℝ) := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hc := classes_forall B (H := fun p n => n ≡ h [MOD p]) (q := id) (r := fun _ => 1)
    (fun p hp => classes_modEq p h (hP p (hB hp)).pos) fun p hp q hq hpq =>
      (Nat.coprime_primes (hP p (hB hp)) (hP q (hB hq))).2 hpq
  have h1 := (hE z hz (P \ B) (sdiff_subset.trans hPz) (fun p hp => hP5 p (mem_sdiff.1 hp).1)
    (fun p n => n ≡ h [MOD p]) (fun _ => 1) (fun p hp => ⟨classes_modEq p h
      (hP p (mem_sdiff.1 hp).1).pos, by norm_num⟩) _ _ _ hc
    (fun p hp => coprime_prod_of_disjoint hP hB hp) N X hNX).1
  have hset : ∀ n, (∀ p ∈ B, n ≡ h [MOD p]) ∧ (∀ p ∈ P \ B, ¬ n ≡ h [MOD p]) → hits P h n = B := by
    rintro n ⟨h2, h3⟩
    unfold hits
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨h4, h5⟩
      by_contra h6
      exact h3 p (mem_sdiff.2 ⟨h4, h6⟩) h5
    · intro h4; exact ⟨hB h4, h2 p h4⟩
  refine le_trans (b := (((Ioc N X).filter fun n => (∀ p ∈ B, n ≡ h [MOD p]) ∧
    ∀ p ∈ P \ B, ¬ n ≡ h [MOD p]).card : ℝ)) ?_ (Nat.cast_le.2
      (card_filter_le_of_imp fun n _ hn => hset n hn))
  simp only [prod_const_one, Nat.cast_one, one_mul, id] at h1
  refine (sub_le_sub_right ?_ _).trans (h1.trans (Nat.cast_le.2 (card_filter_le_of_imp
    fun n _ hn => hn)))
  have h2 : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P \ B, (1 - 1 / (p : ℝ)) := by
    have h01 : ∀ p ∈ P, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
      have h3 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hp1
      have h4 : 0 ≤ 1 / (p : ℝ) := by positivity
      constructor <;> linarith
    rw [← prod_sdiff hB]
    exact mul_le_of_le_one_right (prod_nonneg fun p hp => (h01 p (mem_sdiff.1 hp).1).1)
      (prod_le_one₀ (fun p hp => (h01 p (hB hp)).1) fun p hp => (h01 p (hB hp)).2)
  have h3 : ((∏ p ∈ B, p : ℕ) : ℝ)⁻¹ = ∏ p ∈ B, 1 / (p : ℝ) := by
    push_cast; rw [← prod_inv_distrib]; simp_rw [one_div]
  have h4 : (0 : ℝ) ≤ X - N := by have : (N : ℝ) ≤ X := by exact_mod_cast hNX
                                  linarith
  have h5 : 0 ≤ ∏ p ∈ B, 1 / (p : ℝ) := prod_nonneg fun p _ => by positivity
  rw [div_eq_mul_inv, h3]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc ((X : ℝ) - N) * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, 1 / (p : ℝ))
      ≤ ((X : ℝ) - N) * ((∏ p ∈ P \ B, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, 1 / (p : ℝ)) := by gcongr
    _ = _ := by ring

theorem single_count_le (hE : SharpBound η E) (hη : 0 ≤ η) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (h : ℕ) {B : Finset ℕ}
    (hB : B ⊆ P) :
    (((Ioc N X).filter fun n => hits P h n = B).card : ℝ) ≤
      (1 + η) * (X * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) * ∏ p ∈ B, 1 / ((p : ℝ) - 1))) +
        (z : ℝ) ^ E := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hc := classes_forall B (H := fun p n => n ≡ h [MOD p]) (q := id) (r := fun _ => 1)
    (fun p hp => classes_modEq p h (hP p (hB hp)).pos) fun p hp q hq hpq =>
      (Nat.coprime_primes (hP p (hB hp)) (hP q (hB hq))).2 hpq
  have h1 := (hE z hz (P \ B) (sdiff_subset.trans hPz) (fun p hp => hP5 p (mem_sdiff.1 hp).1)
    (fun p n => n ≡ h [MOD p]) (fun _ => 1) (fun p hp => ⟨classes_modEq p h
      (hP p (mem_sdiff.1 hp).1).pos, by norm_num⟩) _ _ _ hc
    (fun p hp => coprime_prod_of_disjoint hP hB hp) N X hNX).2
  have hset : ∀ n, hits P h n = B → (∀ p ∈ B, n ≡ h [MOD p]) ∧ ∀ p ∈ P \ B, ¬ n ≡ h [MOD p] := by
    rintro n rfl
    refine ⟨fun p hp => (mem_filter.1 hp).2, fun p hp h4 => ?_⟩
    rw [mem_sdiff] at hp
    exact hp.2 (mem_filter.2 ⟨hp.1, h4⟩)
  refine (Nat.cast_le.2 (card_filter_le_of_imp fun n _ hn => hset n hn)).trans (h1.trans ?_)
  simp only [prod_const_one, Nat.cast_one, one_mul, id]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl
  have hp4 : ∀ p ∈ P, (4 : ℝ) < p := fun p hp => by exact_mod_cast hP5 p hp
  have hpos : ∀ p ∈ P, 0 < 1 - 1 / (p : ℝ) := fun p hp => by
    have := hp4 p hp
    have h3 : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have h3 : ((∏ p ∈ B, p : ℕ) : ℝ)⁻¹ * ∏ p ∈ P \ B, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, 1 / ((p : ℝ) - 1) := by
    rw [← prod_sdiff hB, mul_assoc, ← prod_mul_distrib, mul_comm]
    congr 1
    push_cast
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h4 := hp4 p (hB hp)
    have h5 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h6 : (p : ℝ) ≠ 0 := by linarith
    field_simp
  have h5 : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => (hpos p hp).le) fun p _ => by
      have := Real.add_one_le_exp (-(1 / (p : ℝ))); linarith
  have h6 : (X : ℝ) - N ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h7 : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => (hpos p hp).le
  have h8 : (0 : ℝ) ≤ X - N := by have : (N : ℝ) ≤ X := by exact_mod_cast hNX
                                  linarith
  have h9 : 0 ≤ ∏ p ∈ B, 1 / ((p : ℝ) - 1) := prod_nonneg fun p hp => by
    have := hp4 p (hB hp); exact one_div_nonneg.2 (by linarith)
  rw [div_eq_mul_inv, mul_assoc, h3]
  gcongr

/-- The sum of `1 / p` over the primes of `P` at which two shifts agree. -/
noncomputable def commonSum (P : Finset ℕ) (h j : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => h ≡ j [MOD p]), 1 / (p : ℝ)

theorem pair_count_le (hE : SharpBound η E) (hη : 0 ≤ η) (hz : 2 ≤ z)
    (hPz : P ⊆ Nat.primesLE z) (hP5 : ∀ p ∈ P, 2 * 2 < p) (hNX : N ≤ X) (h j : ℕ)
    {B B' : Finset ℕ} (hB : B ⊆ P) (hB' : B' ⊆ P) :
    (((Ioc N X).filter fun n => hits P h n = B ∧ hits P j n = B').card : ℝ) ≤
      if B ∩ B' ⊆ P.filter (fun p => h ≡ j [MOD p]) then
        (1 + η) * (X * (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ)) + commonSum P h j) *
          (((∏ p ∈ B ∩ B', 1 / ((p : ℝ) - 1)) * ∏ p ∈ B \ B', 1 / ((p : ℝ) - 2)) *
            ∏ p ∈ B' \ B, 1 / ((p : ℝ) - 2)))) + (z : ℝ) ^ E
      else 0 := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.1 (hPz hp)).2
  have hmem : ∀ n, hits P h n = B → hits P j n = B' → ∀ p ∈ P,
      (p ∈ B ↔ n ≡ h [MOD p]) ∧ (p ∈ B' ↔ n ≡ j [MOD p]) := by
    rintro n rfl rfl p hp
    simp [hits, hp]
  have hempty : ∀ p ∈ B ∪ B', ¬ (p ∈ B ∩ B' ↔ h ≡ j [MOD p]) →
      (Ioc N X).filter (fun n => hits P h n = B ∧ hits P j n = B') = ∅ := by
    intro p hp hnot
    rw [filter_eq_empty_iff]
    rintro n - ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hmem n h1 h2 p (union_subset hB hB' hp)
    apply hnot
    rw [mem_inter, h3, h4]
    rw [mem_union, h3, h4] at hp
    constructor
    · rintro ⟨h5, h6⟩; exact h5.symm.trans h6
    · intro h5
      rcases hp with h6 | h6
      · exact ⟨h6, h6.trans h5⟩
      · exact ⟨h6.trans h5.symm, h6⟩
  have hp4 : ∀ p ∈ P, (4 : ℝ) < p := fun p hp => by exact_mod_cast hP5 p hp
  have hnn : 0 ≤ (((∏ p ∈ B ∩ B', 1 / ((p : ℝ) - 1)) * ∏ p ∈ B \ B', 1 / ((p : ℝ) - 2)) *
      ∏ p ∈ B' \ B, 1 / ((p : ℝ) - 2)) := by
    refine mul_nonneg (mul_nonneg (prod_nonneg fun p hp => ?_) (prod_nonneg fun p hp => ?_))
      (prod_nonneg fun p hp => ?_)
    · have := hp4 p (hB (mem_inter.1 hp).1); exact one_div_nonneg.2 (by linarith)
    · have := hp4 p (hB (mem_sdiff.1 hp).1); exact one_div_nonneg.2 (by linarith)
    · have := hp4 p (hB' (mem_sdiff.1 hp).1); exact one_div_nonneg.2 (by linarith)
  have hRnn : 0 ≤ (1 + η) * (X * (Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ)) + commonSum P h j) *
      (((∏ p ∈ B ∩ B', 1 / ((p : ℝ) - 1)) * ∏ p ∈ B \ B', 1 / ((p : ℝ) - 2)) *
        ∏ p ∈ B' \ B, 1 / ((p : ℝ) - 2)))) + (z : ℝ) ^ E := by positivity
  by_cases hcons : ∀ p ∈ B ∪ B', (p ∈ B ∩ B' ↔ h ≡ j [MOD p])
  swap
  · push Not at hcons
    obtain ⟨p, hp, hnot⟩ := hcons
    rw [hempty p hp (by tauto), card_empty, Nat.cast_zero]
    split_ifs
    · exact hRnn
    · exact le_rfl
  have hsubs : B ∩ B' ⊆ P.filter (fun p => h ≡ j [MOD p]) := fun p hp =>
    mem_filter.2 ⟨hB (mem_inter.1 hp).1, (hcons p (mem_union_left _ (mem_inter.1 hp).1)).1 hp⟩
  rw [ite_eq_left hsubs]
  have hU : B ∪ B' ⊆ P := union_subset hB hB'
  have hc := classes_forall (B ∪ B') (H := fun p n => n ≡ (if p ∈ B then h else j) [MOD p])
    (q := id) (r := fun _ => 1)
    (fun p hp => classes_modEq p _ (hP p (hU hp)).pos) fun p hp q hq hpq =>
      (Nat.coprime_primes (hP p (hU hp)) (hP q (hU hq))).2 hpq
  set ρ : ℕ → ℕ := fun p => if h ≡ j [MOD p] then 1 else 2 with hρ
  have h1 := (hE z hz (P \ (B ∪ B')) (sdiff_subset.trans hPz)
    (fun p hp => hP5 p (mem_sdiff.1 hp).1) (fun p n => n ≡ h [MOD p] ∨ n ≡ j [MOD p]) ρ
    (fun p hp => ⟨classes_or p h j (hP p (mem_sdiff.1 hp).1).pos, by
      simp only [hρ]; split_ifs <;> norm_num⟩) _ _ _ hc
    (fun p hp => coprime_prod_of_disjoint hP hU hp) N X hNX).2
  have hset : ∀ n, hits P h n = B ∧ hits P j n = B' →
      (∀ p ∈ B ∪ B', n ≡ (if p ∈ B then h else j) [MOD p]) ∧
        ∀ p ∈ P \ (B ∪ B'), ¬ (n ≡ h [MOD p] ∨ n ≡ j [MOD p]) := by
    rintro n ⟨hn1, hn2⟩
    have h2 := hmem n hn1 hn2
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · split_ifs with h3
      · exact (h2 p (hU hp)).1.1 h3
      · exact (h2 p (hU hp)).2.1 ((mem_union.1 hp).resolve_left h3)
    · rw [mem_sdiff, mem_union] at hp
      rw [← (h2 p hp.1).1, ← (h2 p hp.1).2]
      exact hp.2
  refine (Nat.cast_le.2 (card_filter_le_of_imp fun n _ hn => hset n hn)).trans (h1.trans ?_)
  simp only [prod_const_one, Nat.cast_one, one_mul, id]
  refine add_le_add ?_ le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hρ2 : ∀ p, (ρ p : ℝ) ≤ 2 := fun p => by simp only [hρ]; split_ifs <;> norm_num
  have hpos : ∀ p ∈ P, 0 < 1 - (ρ p : ℝ) / p := fun p hp => by
    have := hp4 p hp
    have h3 : (ρ p : ℝ) / p < 1 := (div_lt_one (by linarith)).2 (by linarith [hρ2 p])
    linarith
  have h3 : ((∏ p ∈ B ∪ B', p : ℕ) : ℝ)⁻¹ * ∏ p ∈ P \ (B ∪ B'), (1 - (ρ p : ℝ) / p) =
      (∏ p ∈ P, (1 - (ρ p : ℝ) / p)) * ∏ p ∈ B ∪ B', 1 / ((p : ℝ) - ρ p) := by
    rw [← prod_sdiff hU, mul_assoc, ← prod_mul_distrib, mul_comm]
    congr 1
    push_cast
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h4 := hp4 p (hU hp)
    have h5 : (p : ℝ) - ρ p ≠ 0 := by have := hρ2 p; linarith
    have h6 : (p : ℝ) ≠ 0 := by linarith
    field_simp
  have h4 : ∏ p ∈ B ∪ B', 1 / ((p : ℝ) - ρ p) =
      ((∏ p ∈ B ∩ B', 1 / ((p : ℝ) - 1)) * ∏ p ∈ B \ B', 1 / ((p : ℝ) - 2)) *
        ∏ p ∈ B' \ B, 1 / ((p : ℝ) - 2) := by
    have e1 : B ∪ B' = B ∪ (B' \ B) := (union_sdiff_self_eq_union).symm
    rw [e1, prod_union disjoint_sdiff, ← sdiff_union_inter B B',
      prod_union (disjoint_sdiff_inter B B'), sdiff_union_inter, mul_comm (∏ p ∈ B \ B', _)]
    congr 1
    · congr 1
      · refine prod_congr rfl fun p hp => ?_
        have := (hcons p (mem_union_left _ (mem_inter.1 hp).1)).1 hp
        simp [hρ, this]
      · refine prod_congr rfl fun p hp => ?_
        rw [mem_sdiff] at hp
        have := (not_congr (hcons p (mem_union_left _ hp.1))).1 fun h => hp.2 (mem_inter.1 h).2
        simp [hρ, this]
    · refine prod_congr rfl fun p hp => ?_
      rw [mem_sdiff] at hp
      have := (not_congr (hcons p (mem_union_right _ hp.1))).1 fun h => hp.2 (mem_inter.1 h).1
      simp [hρ, this]
  have h5 : ∏ p ∈ P, (1 - (ρ p : ℝ) / p) ≤
      Real.exp (-(2 * ∑ p ∈ P, 1 / (p : ℝ)) + commonSum P h j) := by
    calc _ ≤ ∏ p ∈ P, Real.exp (-((ρ p : ℝ) / p)) :=
          prod_le_prod₀ (fun p hp => (hpos p hp).le) fun p _ => by
            have := Real.add_one_le_exp (-((ρ p : ℝ) / p)); linarith
      _ = _ := by
          rw [← Real.exp_sum]
          congr 1
          unfold commonSum
          rw [sum_filter, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun p _ => ?_
          simp only [hρ]
          split_ifs <;> push_cast <;> ring
  have h6 : (X : ℝ) - N ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h7 : 0 ≤ ∏ p ∈ P, (1 - (ρ p : ℝ) / p) := prod_nonneg fun p hp => (hpos p hp).le
  have h8 : (0 : ℝ) ≤ X - N := by have : (N : ℝ) ≤ X := by exact_mod_cast hNX
                                  linarith
  rw [div_eq_mul_inv, mul_assoc, h3, h4]
  gcongr

/-- Ordered pairs of distinct shifts in one class modulo `u`. -/
theorem pair_modEq_card_le (N u : ℕ) (hu : 0 < u) :
    ((((Icc 1 N) ×ˢ (Icc 1 N)).filter fun q => q.1 ≠ q.2 ∧ q.1 ≡ q.2 [MOD u]).card : ℝ) ≤
      (N : ℝ) ^ 2 * (1 / u) := by
  have h1 : ∀ h ∈ Icc 1 N, (((Icc 1 N).filter fun j => h ≠ j ∧ h ≡ j [MOD u]).card : ℝ) ≤
      N / u := by
    intro h hh
    have h2 := (abs_le.1 (card_modEq_near 0 N u h (Nat.zero_le _) hu)).2
    have h3 : (Icc 1 N).filter (fun j => h ≠ j ∧ h ≡ j [MOD u]) =
        ((Ioc 0 N).filter fun n => n ≡ h [MOD u]).erase h := by
      ext j
      simp only [mem_filter, mem_Icc, mem_erase, mem_Ioc]
      constructor
      · rintro ⟨h4, h5, h6⟩; exact ⟨h5.symm, ⟨by omega, h4.2⟩, h6.symm⟩
      · rintro ⟨h4, h5, h6⟩; exact ⟨⟨by omega, h5.2⟩, h4.symm, h6.symm⟩
    have h4 : h ∈ (Ioc 0 N).filter fun n => n ≡ h [MOD u] := by
      rw [mem_Icc] at hh
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, hh.2⟩, rfl⟩
    have h5 := card_erase_add_one h4
    rw [h3]
    have h6 : ((((Ioc 0 N).filter fun n => n ≡ h [MOD u]).erase h).card : ℝ) + 1 =
      ((Ioc 0 N).filter fun n => n ≡ h [MOD u]).card := by exact_mod_cast h5
    push_cast at h2
    rw [sub_zero] at h2
    linarith
  rw [card_filter, sum_product]
  push_cast
  calc _ = ∑ h ∈ Icc 1 N, (((Icc 1 N).filter fun j => h ≠ j ∧ h ≡ j [MOD u]).card : ℝ) := by
        refine sum_congr rfl fun h _ => ?_
        rw [card_filter]; push_cast; rfl
    _ ≤ ∑ h ∈ Icc 1 N, (N : ℝ) / u := sum_le_sum h1
    _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring

/-- The average over pairs of distinct shifts of an exponential in `commonSum`. -/
theorem pair_average_le (hP : ∀ p ∈ P, p.Prime) {P₀ : ℕ} (hP₀ : 1 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p)
    {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∑ q ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun q => q.1 ≠ q.2),
      Real.exp (c * commonSum P q.1 q.2) ≤ (N : ℝ) ^ 2 * Real.exp (c * Real.exp c / P₀) := by
  set w : ℕ → ℝ := fun p => Real.exp (c * (1 / (p : ℝ))) - 1 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    have := Real.one_le_exp (show 0 ≤ c * (1 / (p : ℝ)) by positivity)
    simp only [hw]; linarith
  have hexp : ∀ h j : ℕ, Real.exp (c * commonSum P h j) =
      ∑ U ∈ P.powerset, if h ≡ j [MOD ∏ p ∈ U, p] then ∏ p ∈ U, w p else 0 := by
    intro h j
    unfold commonSum
    rw [mul_sum, Real.exp_sum]
    have e1 : ∀ p ∈ P.filter (fun p => h ≡ j [MOD p]), Real.exp (c * (1 / (p : ℝ))) = 1 + w p :=
      fun p _ => by simp only [hw]; ring
    rw [prod_congr rfl e1, prod_one_add, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [mem_powerset, mem_filter]
    constructor
    · intro hU
      refine ⟨hU.trans (filter_subset _ _), ?_⟩
      exact modEq_prod (fun p hp => hP p (mem_filter.1 (hU hp)).1) fun p hp =>
        (mem_filter.1 (hU hp)).2
    · rintro ⟨hU, hm⟩ p hp
      exact mem_filter.2 ⟨hU hp, hm.of_dvd (dvd_prod_of_mem _ hp)⟩
  simp_rw [hexp]
  rw [sum_comm]
  calc _ ≤ ∑ U ∈ P.powerset, (N : ℝ) ^ 2 * ∏ p ∈ U, w p * (1 / (p : ℝ)) := by
        refine sum_le_sum fun U hU => ?_
        have hu : 0 < ∏ p ∈ U, p := prod_pos fun p hp => (hP p (mem_powerset.1 hU hp)).pos
        have h1 := pair_modEq_card_le N (∏ p ∈ U, p) hu
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, prod_mul_distrib]
        have h2 : (1 / ((∏ p ∈ U, p : ℕ) : ℝ)) = ∏ p ∈ U, 1 / (p : ℝ) := by
          push_cast; rw [prod_div_distrib, prod_const_one]
        rw [h2] at h1
        calc _ ≤ ((N : ℝ) ^ 2 * ∏ p ∈ U, 1 / (p : ℝ)) * ∏ p ∈ U, w p :=
              mul_le_mul_of_nonneg_right h1 (prod_nonneg fun p _ => hw0 p)
          _ = _ := by ring
    _ = (N : ℝ) ^ 2 * ∏ p ∈ P, (1 + w p * (1 / (p : ℝ))) := by rw [← mul_sum, ← prod_one_add]
    _ ≤ (N : ℝ) ^ 2 * Real.exp (∑ p ∈ P, c * Real.exp c * (1 / (p : ℝ) ^ 2)) := by
        rw [Real.exp_sum]
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => by
          have := hw0 p; positivity) fun p hp => ?_) (by positivity)
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
        have h3 : w p ≤ c * (1 / (p : ℝ)) * Real.exp c := by
          have h4 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hp1
          set y := c * (1 / (p : ℝ))
          have hy : 0 ≤ y := by positivity
          have hyc : y ≤ c := mul_le_of_le_one_right hc h4
          have h5 := Real.one_sub_le_exp_neg y
          have h6 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
          have h7 : Real.exp y - 1 ≤ y * Real.exp y := by nlinarith [Real.exp_pos y]
          exact h7.trans (by gcongr)
        have h8 := Real.add_one_le_exp (c * Real.exp c * (1 / (p : ℝ) ^ 2))
        refine le_trans ?_ h8
        have h9 : w p * (1 / (p : ℝ)) ≤ c * Real.exp c * (1 / (p : ℝ) ^ 2) := by
          calc _ ≤ c * (1 / (p : ℝ)) * Real.exp c * (1 / (p : ℝ)) := by gcongr
            _ = _ := by field_simp
        linarith
    _ ≤ _ := by
        rw [← mul_sum]
        have := sum_inv_sq_le hP₀ P hPP
        have h10 : c * Real.exp c * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ c * Real.exp c / P₀ := by
          rw [div_eq_mul_one_div]; gcongr
        gcongr

end Counts

end ErdosBarrierHeights
