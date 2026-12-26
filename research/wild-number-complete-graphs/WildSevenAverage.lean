import WildSix
import WildFourIncidence

/-!
# Weights of all one-vertex extensions

For each colour, adjoining a vertex adds one matching edge precisely
when its mate is in the set. Count the new collisions first by colour.
Specialize to six- and seven-sets, then separate the ten ordinary vertices
from the six exceptions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] (F : Factorization V C)

private theorem extension_column {T : Finset V} (ht : 2 ≤ T.card) (c : C) :
    (∑ x ∈ Tᶜ, (F.ends (insert x T) c).card * ((F.ends (insert x T) c).card - 2)) +
       4 * ((F.ends T c).card * ((F.ends T c).card - 2)) =
    Tᶜ.card * ((F.ends T c).card * ((F.ends T c).card - 2)) +
       4 * (T.card - 2) * (F.ends T c).card := by
  let n := (F.ends T c).card
  have square : n * (n - 2) + 2 * n = n * n := by
    by_cases h : n = 0
    · simp [h]
    have even : n % 2 = 0 := F.endpoints_even T c
    rw [mul_comm 2, ← mul_add, Nat.sub_add_cancel (by omega)]
  have step (x : V) (hx : x ∈ Tᶜ) :
      (F.ends (insert x T) c).card * ((F.ends (insert x T) c).card - 2) =
        n * (n - 2) + (if F.mate c x ∈ T then 1 else 0) * (4 * n) := by
    rw [F.insert_count (mem_compl.mp hx)]
    split
    · rw [Nat.add_sub_cancel, one_mul]
      change (n + 2) * n = _
      nlinarith only [square]
    · rw [Nat.add_zero, zero_mul, Nat.add_zero]
  rw [sum_congr rfl step, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← sum_mul, ← card_filter]
  have cross := congrArg (· * n) (F.cross T c)
  have size := congrArg (· * n) (Nat.sub_add_cancel ht)
  unfold n at *
  nlinarith only [square, cross, size]

variable [Fintype C]

/-- Doubled to avoid division. Each old collision is counted once per
exterior vertex, and each internal matching edge pairs with every
crossing edge of its colour. -/
theorem extension_sum {T : Finset V} (ht : 2 ≤ T.card) :
    2 * (∑ x ∈ Tᶜ, (F.collisions (insert x T)).card) + 8 * (F.collisions T).card =
      2 * Tᶜ.card * (F.collisions T).card + (T.card - 2) * (T.card * (T.card - 1)) := by
  have h := sum_congr (s₁ := univ) rfl (fun c _ => F.extension_column ht c)
  rw [sum_add_distrib, sum_comm, ← mul_sum, ← F.collision_mass T,
    sum_add_distrib, ← mul_sum, ← F.collision_mass T, ← mul_sum, F.mass] at h
  simp_rw [← F.collision_mass] at h
  rw [← mul_sum] at h
  nlinarith only [h]

theorem extension_six_sum (nv : Fintype.card V = 16) {S : Finset V} (sz : S.card = 6) :
    ∑ x ∈ Sᶜ, (F.collisions (insert x S)).card = 60 + 6 * (F.collisions S).card := by
  have h := F.extension_sum (T := S) (by omega)
  rw [card_compl, nv, sz] at h
  omega

theorem extension_seven_sum (nv : Fintype.card V = 16) {B : Finset V} (sz : B.card = 7) :
    ∑ x ∈ Bᶜ, (F.collisions (insert x B)).card = 105 + 5 * (F.collisions B).card := by
  have h := F.extension_sum (T := B) (by omega)
  rw [card_compl, nv, sz] at h
  omega

omit [Fintype C] in
theorem exterior_roles (nv : Fintype.card V = 16) {O T : Finset V} (size : O.card = 10)
    (sub : T ⊆ O) (a b : ℕ) :
    (∑ x ∈ Tᶜ, if x ∈ O then a else b) = (10 - T.card) * a + 6 * b := by
  have ord : Tᶜ.filter (· ∈ O) = O \ T := by
    ext x
    simp [and_comm]
  have exc : Tᶜ.filter (· ∉ O) = Oᶜ := by
    ext x
    simp only [mem_filter, mem_compl]
    exact ⟨And.right, fun h => ⟨fun ht => h (sub ht), h⟩⟩
  rw [sum_ite, ord, exc, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset sub, card_compl, nv, size]
  rfl

omit [Fintype V] in
/-- Any seven vertices have at least six collisions. -/
theorem seven_minimum (nc : Fintype.card C = 15) {B : Finset V} (sz : B.card = 7) :
    6 ≤ (F.collisions B).card := by
  obtain ⟨usage, weight⟩ := F.seven_counts nc sz
  omega

variable {O S : Finset V}

private theorem extension_lower {a b : ℕ}
    (ord : ∀ B ⊆ O, B.card = 7 → a ≤ (F.collisions B).card)
    (sub : S ⊆ O) (sz : S.card = 6)
    (exc : ∀ x ∉ O, b ≤ (F.collisions (insert x S)).card) :
    ∀ x ∈ Sᶜ, (if x ∈ O then a else b) ≤ (F.collisions (insert x S)).card := by
  intro x hx
  split
  · rename_i h
    exact ord _ (insert_subset_iff.mpr ⟨h, sub⟩)
      (by rw [card_insert_of_notMem (mem_compl.mp hx), sz])
  · exact exc x (by assumption)

/-- The four ordinary and six exceptional extensions together account
for the whole weight. If all extensions by exceptions have weight at
least seven then the starting six-set has weight at least three. -/
theorem six_average (nv : Fintype.card V = 16) (size : O.card = 10)
    (ord : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card)
    (sub : S ⊆ O) (sz : S.card = 6) {b : ℕ}
    (exc : ∀ x ∉ O, b ≤ (F.collisions (insert x S)).card) :
    4 * 8 + 6 * b ≤ 60 + 6 * (F.collisions S).card := by
  have h := sum_le_sum (F.extension_lower ord sub sz exc)
  rw [exterior_roles nv size sub, F.extension_six_sum nv sz, sz] at h
  exact h

/-- All extensions attain their bounds, simultaneously for every
ordinary six-set with exactly three collisions. -/
theorem tight_extensions (nv : Fintype.card V = 16) (size : O.card = 10)
    (ord : ∀ B ⊆ O, B.card = 7 → 9 ≤ (F.collisions B).card)
    (one : ∀ T ⊆ O, T.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x T)).card) :
    ∀ T ⊆ O, T.card = 6 → (F.collisions T).card = 3 →
      ∀ x ∉ T, (F.collisions (insert x T)).card = if x ∈ O then 9 else 7 := by
  intro T sub sz tight x hx
  have lo := F.extension_lower ord sub sz (one T sub sz)
  have eq : (∑ y ∈ Tᶜ, if y ∈ O then 9 else 7) =
      ∑ y ∈ Tᶜ, (F.collisions (insert y T)).card := by
    rw [exterior_roles nv size sub, F.extension_six_sum nv sz, sz, tight]
  exact ((sum_eq_sum_iff_of_le lo).mp eq x (mem_compl.mpr hx)).symm

end WildFour.Factorization
