import Conjectures.Erdos301Density.Sieve
import Mathlib.Data.Int.CardIntervalMod

/-!
# Hall–Tenenbaum minimum: counting integers in prescribed residue classes

`Classes E q r` says that the property `E` of natural numbers depends only on the residue
modulo `q` and holds on exactly `r` residues. An interval of `Y` integers contains
`Y r / q + O(r)` integers with such a property, and properties with coprime moduli combine
by the Chinese remainder theorem.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

/-- `E` is a union of exactly `r` residue classes modulo `q`. -/
structure Classes (E : ℕ → Prop) (q r : ℕ) : Prop where
  pos : 0 < q
  mod : ∀ n, E n ↔ E (n % q)
  card : ((range q).filter E).card = r

theorem Classes.congr {E E' : ℕ → Prop} {q r : ℕ} (h : Classes E q r) (hE : ∀ n, E' n ↔ E n) :
    Classes E' q r := by
  have : E' = E := funext fun n => propext (hE n)
  rwa [this]

theorem classes_true : Classes (fun _ => True) 1 1 := ⟨one_pos, by simp, by simp⟩

theorem card_modEq_near (u v q c : ℕ) (huv : u ≤ v) (hq : 0 < q) :
    |(((Ioc u v).filter (fun n => n ≡ c [MOD q])).card : ℝ) - ((v : ℝ) - u) / q| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card u v hq c
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hle : ⌊((u : ℚ) - c) / q⌋ ≤ ⌊((v : ℚ) - c) / q⌋ := by
    apply Int.floor_le_floor
    have : (u : ℚ) ≤ v := by exact_mod_cast huv
    gcongr
  rw [max_eq_left (by omega)] at h
  have a1 := Int.floor_le (((v : ℚ) - c) / q)
  have a2 := Int.lt_floor_add_one (((v : ℚ) - c) / q)
  have b1 := Int.floor_le (((u : ℚ) - c) / q)
  have b2 := Int.lt_floor_add_one (((u : ℚ) - c) / q)
  have e : ((v : ℚ) - u) / q = ((v : ℚ) - c) / q - ((u : ℚ) - c) / q := by ring
  have h' : (((Ioc u v).filter (fun n => n ≡ c [MOD q])).card : ℚ) =
      (⌊((v : ℚ) - c) / q⌋ : ℚ) - ⌊((u : ℚ) - c) / q⌋ := by exact_mod_cast h
  have key : |(((Ioc u v).filter (fun n => n ≡ c [MOD q])).card : ℚ) - ((v : ℚ) - u) / q| ≤ 1 := by
    rw [h', e, abs_le]; constructor <;> linarith
  have key' := (Rat.cast_le (K := ℝ)).2 key
  push_cast at key'
  exact key'

/-- An interval contains the expected number of integers in given classes, up to one per class. -/
theorem Classes.count_near {E : ℕ → Prop} {q r : ℕ} (h : Classes E q r) {u v : ℕ} (huv : u ≤ v) :
    |(((Ioc u v).filter E).card : ℝ) - (r : ℝ) * (((v : ℝ) - u) / q)| ≤ r := by
  have hs : (Ioc u v).filter E = ((range q).filter E).biUnion
      (fun c => (Ioc u v).filter (fun n => n ≡ c [MOD q])) := by
    ext n
    simp only [mem_filter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n % q, ⟨Nat.mod_lt _ h.pos, (h.mod n).1 h2⟩, h1, (Nat.mod_modEq n q).symm⟩
    · rintro ⟨c, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨h3, (h.mod n).2 ?_⟩
      have : n % q = c := by rw [← Nat.mod_eq_of_lt h1]; exact h4
      rwa [this]
  have hc : ((Ioc u v).filter E).card = ∑ c ∈ (range q).filter E,
      ((Ioc u v).filter (fun n => n ≡ c [MOD q])).card := by
    rw [hs]
    apply card_biUnion
    intro c hc d hd hcd
    refine disjoint_left.2 ?_
    intro n h1 h2
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_range] at h1 h2 hc hd
    apply hcd
    have := h1.2.symm.trans h2.2
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hc.1, Nat.mod_eq_of_lt hd.1] at this
  rw [hc]
  push_cast
  have hr : (r : ℝ) * (((v : ℝ) - u) / q) = ∑ _c ∈ (range q).filter E, ((v : ℝ) - u) / q := by
    rw [sum_const, h.card, nsmul_eq_mul]
  rw [hr, ← sum_sub_distrib]
  calc _ ≤ ∑ c ∈ (range q).filter E, |(((Ioc u v).filter (fun n => n ≡ c [MOD q])).card : ℝ)
          - ((v : ℝ) - u) / q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ (range q).filter E, (1 : ℝ) :=
        sum_le_sum fun c _ => card_modEq_near u v q c huv h.pos
    _ = r := by rw [sum_const, h.card]; simp

/-- Properties with coprime moduli are independent. -/
theorem Classes.and {E₁ E₂ : ℕ → Prop} {q₁ q₂ r₁ r₂ : ℕ} (h₁ : Classes E₁ q₁ r₁)
    (h₂ : Classes E₂ q₂ r₂) (hc : q₁.Coprime q₂) :
    Classes (fun n => E₁ n ∧ E₂ n) (q₁ * q₂) (r₁ * r₂) where
  pos := Nat.mul_pos h₁.pos h₂.pos
  mod n := by
    rw [h₁.mod n, h₂.mod n, h₁.mod (n % (q₁ * q₂)), h₂.mod (n % (q₁ * q₂)),
      Nat.mod_mul_right_mod, Nat.mod_mul_left_mod]
  card := by
    rw [← h₁.card, ← h₂.card, ← card_product]
    apply card_bij (fun n _ => (n % q₁, n % q₂))
    · intro n hn
      simp only [mem_filter, mem_product, mem_range] at hn ⊢
      exact ⟨⟨Nat.mod_lt _ h₁.pos, (h₁.mod n).1 hn.2.1⟩, Nat.mod_lt _ h₂.pos, (h₂.mod n).1 hn.2.2⟩
    · intro a ha b hb hab
      simp only [mem_filter, mem_range, Prod.mk.injEq] at ha hb hab
      have := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hab.1, hab.2⟩
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    · rintro ⟨a, b⟩ hab
      simp only [mem_filter, mem_product, mem_range] at hab
      have hx := (Nat.chineseRemainder hc a b).2
      have e1 : (Nat.chineseRemainder hc a b : ℕ) % q₁ = a := by
        rw [hx.1, Nat.mod_eq_of_lt hab.1.1]
      have e2 : (Nat.chineseRemainder hc a b : ℕ) % q₂ = b := by
        rw [hx.2, Nat.mod_eq_of_lt hab.2.1]
      refine ⟨Nat.chineseRemainder hc a b, ?_, by rw [e1, e2]⟩
      simp only [mem_filter, mem_range]
      refine ⟨Nat.chineseRemainder_lt_mul hc a b h₁.pos.ne' h₂.pos.ne', ?_, ?_⟩
      · rw [h₁.mod, e1]; exact hab.1.2
      · rw [h₂.mod, e2]; exact hab.2.2

/-- The Chinese remainder theorem for finitely many pairwise coprime moduli. -/
theorem classes_forall {α : Type*} (K : Finset α) {H : α → ℕ → Prop} {q r : α → ℕ}
    (hH : ∀ p ∈ K, Classes (H p) (q p) (r p))
    (hc : ∀ p ∈ K, ∀ p' ∈ K, p ≠ p' → (q p).Coprime (q p')) :
    Classes (fun n => ∀ p ∈ K, H p n) (∏ p ∈ K, q p) (∏ p ∈ K, r p) := by
  induction K using Finset.induction_on with
  | empty => simpa using classes_true
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have h1 := ih (fun p hp => hH p (mem_insert_of_mem hp))
      (fun p hp p' hp' => hc p (mem_insert_of_mem hp) p' (mem_insert_of_mem hp'))
    have hco : (q a).Coprime (∏ p ∈ s, q p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact hc a (mem_insert_self _ _) p (mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    exact ((hH a (mem_insert_self _ _)).and h1 hco).congr (fun n => by simp)

/-- Divisibility of a shift is one residue class. -/
theorem classes_dvd (q h : ℕ) (hq : 0 < q) : Classes (fun n => q ∣ n + h) q 1 where
  pos := hq
  mod n := by simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  card := by
    rw [card_eq_one]
    refine ⟨(q - h % q) % q, ?_⟩
    have hlt := Nat.mod_lt h hq
    ext n
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : q ∣ n + h % q := by
        have : n + h = n + h % q + q * (h / q) := by have := Nat.mod_add_div h q; omega
        rw [this] at h2
        exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 h2
      obtain ⟨c, hc⟩ := h3
      have hc2 : c < 2 := by
        by_contra hcon
        have : q * 2 ≤ q * c := Nat.mul_le_mul_left q (by omega)
        omega
      interval_cases c
      · have h0 : h % q = 0 := by omega
        have : n = 0 := by omega
        rw [h0, this]; simp
      · by_cases h0 : h % q = 0
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro rfl
      refine ⟨Nat.mod_lt _ hq, ?_⟩
      have h4 := Nat.mod_add_div h q
      by_cases h0 : h % q = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
        exact Nat.dvd_of_mod_eq_zero h0
      · rw [Nat.mod_eq_of_lt (by omega)]
        refine ⟨1 + h / q, ?_⟩
        rw [mul_add]; omega

end HallTenenbaumMinimum
