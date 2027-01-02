import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested rectangles in an ordered array

Section 3 of `THINNING.md`: a zero-one array with many ones contains many rectangles, each spanned
by two ones, whose row intervals increase and whose column intervals decrease.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- A set of ones in a square of side `t` without an increasing pair has at most `2 t` elements. -/
private lemma card_of_no_pair {F : Finset (ℕ × ℕ)} {t : ℕ} {Q : ℕ × ℕ} (ht : 0 < t)
    (hQ : ∀ p ∈ F, (p.1 / t, p.2 / t) = Q)
    (hF : ∀ p ∈ F, ∀ p' ∈ F, p.1 < p'.1 → ¬ p.2 < p'.2) : #F ≤ 2 * t := by
  have h1 : #F ≤ #(range (2 * t)) := by
    refine card_le_card_of_injOn (fun p => p.1 % t + (t - p.2 % t)) (fun p _ => ?_) ?_
    · have h2 := Nat.mod_lt p.1 ht
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro p hp p' hp' he
      have h2 := Nat.mod_lt p.2 ht
      have h3 := Nat.mod_lt p'.2 ht
      have h4 := (hQ p hp).trans (hQ p' hp').symm
      simp only [Prod.mk.injEq] at h4
      simp only at he
      have e1 := Nat.div_add_mod p.1 t
      have e2 := Nat.div_add_mod p.2 t
      have e3 := Nat.div_add_mod p'.1 t
      have e4 := Nat.div_add_mod p'.2 t
      rw [h4.1] at e1
      rw [h4.2] at e2
      have h5 := hF p hp p' hp'
      have h6 := hF p' hp' p hp
      generalize t * (p'.1 / t) = X at *
      generalize t * (p'.2 / t) = Y at *
      exact Prod.ext (by omega) (by omega)
  simpa using h1

/-- **Nested rectangles** (`THINNING.md`, Section 3). If a zero-one array of side `2 ^ K` has more
than `(2 + 8 r K) 2 ^ K` ones, then it has `r` rectangles, each with ones at its two extreme
corners, such that the row intervals are disjoint and increasing and the column intervals are
disjoint and decreasing. -/
theorem nested_rectangles {K r : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < 2 ^ K ∧ p.2 < 2 ^ K)
    (hcard : (2 + 8 * r * K) * 2 ^ K < #E) :
    ∃ I : Finset ℕ, #I = r ∧ ∃ f g : ℕ → ℕ × ℕ,
      (∀ i ∈ I, f i ∈ E ∧ g i ∈ E ∧ (f i).1 < (g i).1 ∧ (f i).2 < (g i).2) ∧
      ∀ i ∈ I, ∀ j ∈ I, i < j → (g i).1 < (f j).1 ∧ (g j).2 < (f i).2 := by
  classical
  by_contra hcon
  let bl : ℕ → ℕ × ℕ → ℕ × ℕ := fun s p => (p.1 / 2 ^ s, p.2 / 2 ^ s)
  let Act : ℕ → ℕ × ℕ → Prop := fun s Q => ∃ p ∈ E, ∃ p' ∈ E, bl s p = Q ∧ bl s p' = Q ∧
    p.1 < p'.1 ∧ p.2 < p'.2
  have hpos : ∀ s, 0 < 2 ^ s := fun s => by positivity
  -- few active blocks
  have hact : ∀ s ≤ K, #((E.image (bl s)).filter (Act s)) ≤ 2 * 2 ^ (K - s) * r := by
    intro s hs
    have hz : 2 ^ K = 2 ^ (K - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    have h1 : ∀ Q ∈ (E.image (bl s)).filter (Act s), Q.1 + Q.2 ∈ range (2 * 2 ^ (K - s)) := by
      intro Q hQ
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_filter.1 hQ).1
      have h2 := hE p hp
      rw [hz] at h2
      have h3 := (Nat.div_lt_iff_lt_mul (hpos s)).2 h2.1
      have h4 := (Nat.div_lt_iff_lt_mul (hpos s)).2 h2.2
      rw [mem_range]
      simp only [bl]
      omega
    rw [card_eq_sum_card_fiberwise (fun Q hQ => h1 Q hQ)]
    refine (sum_le_card_nsmul _ _ r fun t _ => ?_).trans (by rw [card_range, smul_eq_mul])
    by_contra! h2
    set C := ((E.image (bl s)).filter (Act s)).filter fun Q => Q.1 + Q.2 = t with hC
    have hinj : Set.InjOn Prod.fst (C : Set (ℕ × ℕ)) := by
      intro Q hQ Q' hQ' he
      have h3 := (mem_filter.1 hQ).2
      have h4 := (mem_filter.1 hQ').2
      exact Prod.ext he (by omega)
    obtain ⟨I, hI, hIr⟩ := exists_subset_card_eq (s := C.image Prod.fst) (n := r) (by
      rw [card_image_of_injOn hinj]; exact h2.le)
    have h3 : ∀ i, ∃ p p' : ℕ × ℕ, i ∈ I → p ∈ E ∧ p' ∈ E ∧ bl s p = (i, t - i) ∧
        bl s p' = (i, t - i) ∧ p.1 < p'.1 ∧ p.2 < p'.2 ∧ i ≤ t := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨Q, hQ, rfl⟩ := mem_image.1 (hI hi)
        obtain ⟨h4, h5⟩ := mem_filter.1 hQ
        obtain ⟨p, hp, p', hp', h6, h7, h8, h9⟩ := (mem_filter.1 h4).2
        have h10 : Q = (Q.1, t - Q.1) := Prod.ext rfl (by simp only; omega)
        exact ⟨p, p', fun _ => ⟨hp, hp', h6.trans h10, h7.trans h10, h8, h9, by omega⟩⟩
      · exact ⟨0, 0, fun h => absurd h hi⟩
    choose f g hfg using h3
    refine hcon ⟨I, hIr, f, g, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · obtain ⟨a1, a2, -, -, a5, a6, -⟩ := hfg i hi
      exact ⟨a1, a2, a5, a6⟩
    · obtain ⟨-, -, a3, a4, -, -, a7⟩ := hfg i hi
      obtain ⟨-, -, b3, b4, -, -, b7⟩ := hfg j hj
      simp only [bl, Prod.mk.injEq] at a3 a4 b3 b4
      exact ⟨Nat.lt_of_div_lt_div (c := 2 ^ s) (by omega),
        Nat.lt_of_div_lt_div (c := 2 ^ s) (by omega)⟩
  by_cases htop : Act K (0, 0)
  swap
  · have h1 := card_of_no_pair (F := E) (t := 2 ^ K) (Q := (0, 0)) (hpos K)
      (fun p hp => by rw [Nat.div_eq_of_lt (hE p hp).1, Nat.div_eq_of_lt (hE p hp).2])
      fun p hp p' hp' h1 h2 => htop ⟨p, hp, p', hp', by
        simp only [bl]; rw [Nat.div_eq_of_lt (hE p hp).1, Nat.div_eq_of_lt (hE p hp).2], by
        simp only [bl]; rw [Nat.div_eq_of_lt (hE p' hp').1, Nat.div_eq_of_lt (hE p' hp').2], h1, h2⟩
    have : 2 * 2 ^ K ≤ (2 + 8 * r * K) * 2 ^ K := Nat.mul_le_mul_right _ (by omega)
    omega
  set Es : ℕ → Finset (ℕ × ℕ) := fun s =>
    E.filter fun p => ¬ Act s (bl s p) ∧ Act (s + 1) (bl (s + 1) p) with hEs
  have hcov : E ⊆ (range K).biUnion Es := by
    intro p hp
    have h1 : ∃ s, Act s (bl s p) := ⟨K, by
      have : bl K p = (0, 0) := by
        simp only [bl]; rw [Nat.div_eq_of_lt (hE p hp).1, Nat.div_eq_of_lt (hE p hp).2]
      rw [this]; exact htop⟩
    have h2 := Nat.find_spec h1
    have h3 : Nat.find h1 ≤ K := Nat.find_min' h1 (by
      have : bl K p = (0, 0) := by
        simp only [bl]; rw [Nat.div_eq_of_lt (hE p hp).1, Nat.div_eq_of_lt (hE p hp).2]
      rw [this]; exact htop)
    have h4 : Nat.find h1 ≠ 0 := by
      intro h5
      rw [h5] at h2
      obtain ⟨a, -, b, -, e1, e2, e3, -⟩ := h2
      have := e1.trans e2.symm
      simp only [bl, pow_zero, Nat.div_one, Prod.mk.injEq] at this
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h4
    refine mem_biUnion.2 ⟨s, mem_range.2 (by omega), mem_filter.2 ⟨hp, ?_, ?_⟩⟩
    · exact Nat.find_min h1 (by omega)
    · rw [Nat.succ_eq_add_one] at hs
      rwa [hs] at h2
  have hlev : ∀ s ∈ range K, #(Es s) ≤ 8 * r * 2 ^ K := by
    intro s hs
    rw [mem_range] at hs
    have h1 : ∀ p ∈ Es s, bl (s + 1) p ∈ (E.image (bl (s + 1))).filter (Act (s + 1)) := by
      intro p hp
      obtain ⟨h2, -, h3⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_image_of_mem _ h2, h3⟩
    rw [card_eq_sum_card_fiberwise (fun p hp => h1 p hp)]
    have h2 : ∀ Q ∈ (E.image (bl (s + 1))).filter (Act (s + 1)),
        #((Es s).filter fun p => bl (s + 1) p = Q) ≤ 4 * (2 * 2 ^ s) := by
      intro Q _
      have h3 : ∀ p ∈ (Es s).filter fun p => bl (s + 1) p = Q, bl s p ∈
          ({2 * Q.1, 2 * Q.1 + 1} : Finset ℕ) ×ˢ ({2 * Q.2, 2 * Q.2 + 1} : Finset ℕ) := by
        intro p hp
        obtain ⟨-, rfl⟩ := mem_filter.1 hp
        have e : ∀ x : ℕ, x / 2 ^ (s + 1) = x / 2 ^ s / 2 := fun x => by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        simp only [bl, e, mem_product, mem_insert, mem_singleton]
        omega
      rw [card_eq_sum_card_fiberwise (fun p hp => h3 p hp)]
      refine (sum_le_card_nsmul _ _ (2 * 2 ^ s) fun Q' _ => ?_).trans ?_
      · refine card_of_no_pair (Q := Q') (hpos s) (fun p hp => (mem_filter.1 hp).2) ?_
        intro p hp p' hp' h4 h5
        obtain ⟨h6, h7⟩ := mem_filter.1 hp
        obtain ⟨h8, h9⟩ := mem_filter.1 hp'
        have h10 := (mem_filter.1 (mem_filter.1 h6).1)
        refine h10.2.1 ⟨p, h10.1, p', (mem_filter.1 (mem_filter.1 h8).1).1, rfl, h9.trans h7.symm,
          h4, h5⟩
      · rw [smul_eq_mul, card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul card_le_two card_le_two)
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (hact (s + 1) (by omega))).trans (le_of_eq ?_)
    have hz : 2 ^ K = 2 ^ (K - (s + 1)) * 2 ^ (s + 1) := by rw [← pow_add]; congr 1; omega
    rw [hz, pow_succ]; ring
  have h1 := (card_le_card hcov).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hlev))
  rw [card_range, smul_eq_mul] at h1
  have : (2 + 8 * r * K) * 2 ^ K = 2 * 2 ^ K + K * (8 * r * 2 ^ K) := by ring
  omega

end Erdos84CycleSets
