import GrekosDensityDefs

/-!
# Sparse reflections and adding a term

We use the omissions of `GrekosGrowthUniform` as in `GrekosGrowthReflect`
and `GrekosGrowthNegative`. Here we avoid a single prescribed element in
the representations of whole rows. Keeping half the rows makes the pool
size independent of the number of rows.
-/

namespace GrekosDensity

open GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums mem_sums_diff aeq sums_finite avoid_offsets)
open Finset

variable {H : Type*} [AddCommGroup H] [DecidableEq H]
variable {α : Type*} {m : ℕ} {pool : Finset H} {T A : Set H}

-- An omission forces one copy of c into the representation of n - y.
private theorem remove_one {n c y : H} {r k : ℕ}
    (hy : y ∈ Sums (A \ {c}) r) (hs : n - y ∈ Sums A (k + 1))
    (hbad : n ∉ Sums (A \ {c}) (k + 1 + r)) :
    n - (y + c) ∈ Sums A k := by
  obtain ⟨s, hcard, ha, hsum⟩ := hs
  have hc : c ∈ s := by
    by_contra h
    obtain ⟨t, ht, htA, hts⟩ := hy
    have hmem := mem_sums_diff (s := s + t) (A := A) (c := c) (k := k + 1 + r)
      (by rw [Multiset.card_add, hcard, ht])
      (fun a he => (Multiset.mem_add.mp he).elim (ha a) (fun hu => (htA a hu).1))
      (fun a he => (Multiset.mem_add.mp he).elim
        (fun hu e => h (e ▸ hu)) (fun hu => (htA a hu).2))
    rw [Multiset.sum_add, hsum, hts, sub_add_cancel] at hmem
    exact hbad hmem
  refine ⟨s.erase c, ?_, fun a hu => ha a (Multiset.mem_of_mem_erase hu), ?_⟩
  · rw [Multiset.card_erase_of_mem hc, hcard]
    rfl
  have e := Multiset.sum_erase hc
  rw [hsum] at e
  exact aeq e (by abel)

-- Average the number of rows avoiding a candidate over the whole pool.
private theorem avoid_half {β : Type*} [DecidableEq β] (U : Finset α)
    (C : Finset β) (ne : C.Nonempty) (F : α → Finset β)
    (hf : ∀ t ∈ U, 2 * (F t).card ≤ C.card) :
    ∃ c ∈ C, U.card ≤ 2 * (U.filter fun t => c ∉ F t).card := by
  apply exists_le_of_sum_le (f := fun _ => U.card)
    (g := fun c => 2 * (U.filter fun t => c ∉ F t).card) ne
  calc
    _ = ∑ _ ∈ U, C.card := by simp [mul_comm]
    _ ≤ ∑ t ∈ U, 2 * (C \ F t).card := by
      refine sum_le_sum fun t ht => ?_
      have hsmall := hf t ht
      have hleft := le_card_sdiff (F t) C
      omega
    _ = _ := by
      simp only [sdiff_eq_filter, card_filter, ← mul_sum]
      rw [sum_comm]

/-- Reflect the entries about one common translate, keeping every label
on at least half the rows and avoiding the sums from the guard. -/
theorem reflect_rows (hm : 2 ≤ m) (hyp : Hyp T A m pool) (size : 2*m*G m ≤ pool.card)
    (guard : Finset H) (U : Finset α) (M : α → Finset (Grid m)) (f : α → Grid m → H)
    (hf : ∀ t ∈ U, ∀ w ∈ M t, f t w ∈ Sums A m) :
    ∃ (z : H) (V : Finset α), V ⊆ U ∧ U.card ≤ 2*V.card ∧
      Valid guard A m V M (fun t w => z - f t w) := by
  classical
  choose! ρ hρ using hf
  let F (t : α) := (M t).biUnion fun w => (ρ t w).toFinset
  have ne : pool.Nonempty := by
    apply card_pos.mp
    refine lt_of_lt_of_le ?_ size
    unfold G
    positivity
  have small (t : α) (ht : t ∈ U) : 2 * (F t).card ≤ pool.card := by
    have hw := (card_le_univ (M t)).trans_eq (card_grid m)
    have hb : (F t).card ≤ (M t).card * m :=
      card_biUnion_le_card_mul _ _ _ (fun w h =>
        (Multiset.toFinset_card_le _).trans (hρ t ht w h).1.le)
    rw [mul_assoc, mul_comm m] at size
    exact (Nat.mul_le_mul_left 2 (hb.trans (Nat.mul_le_mul_right m hw))).trans size
  obtain ⟨c, hc, hsize⟩ := avoid_half U pool ne F small
  let I := U.sigma M
  let y (p : (t : α) × Grid m) := f p.1 p.2
  obtain ⟨X, hX, base⟩ := hyp.base_avoid I y
  obtain ⟨Y, hY, exc⟩ := avoid_offsets (sums_finite guard m) (I.image fun p => -c - y p)
  obtain ⟨n, hn, outside, hmiss⟩ := (hyp.bad c hc).omit (hX.union hY)
  refine ⟨n - c, _, filter_subset _ _, hsize, ?_⟩
  intro t ht w hw
  obtain ⟨htU, htF⟩ := mem_filter.mp ht
  have hi : (⟨t, w⟩ : (t : α) × Grid m) ∈ I := mem_sigma.mpr ⟨htU, hw⟩
  have hrep : f t w ∈ Sums (A \ {c}) m := by
    obtain ⟨hcard, ha, hsum⟩ := hρ t htU w hw
    refine ⟨ρ t w, hcard, fun a h => ⟨ha a h, ?_⟩, hsum⟩
    rintro rfl
    exact htF (mem_biUnion.mpr ⟨w, hw, Multiset.mem_toFinset.mpr h⟩)
  dsimp only
  constructor
  · have hsum := base n hn (fun h => outside (Or.inl h)) _ hi
    rw [show n - c - f t w = n - (f t w + c) by abel]
    exact remove_one hrep hsum (by rwa [show m + 1 + m = 2*m + 1 by omega])
  rw [show n - c - f t w = n + (-c - f t w) by abel]
  exact exc n (fun h => outside (Or.inr h)) _ (mem_image_of_mem (fun p => -c - y p) hi)

/-- Both available representations force a second copy of `c` in the
complementary sum. After removing both copies, insert the prescribed
term and reflect the resulting rows. -/
theorem add_rows (hm : 2 ≤ m) (hyp : Hyp T A m pool) (size : 2*m*G m ≤ pool.card)
    (guard : Finset H) (U : Finset α) (M : α → Finset (Grid m)) (f : α → Grid m → H)
    (v : α → Grid m → H) {c : H} (hc : Bad T A m c)
    (hf : ∀ t ∈ U, ∀ w ∈ M t, f t w ∈ Sums (A \ {c}) m ∧
      f t w + c ∈ Sums (A \ {c}) (m+1))
    (hv : ∀ t ∈ U, ∀ w ∈ M t, v t w ∈ A) :
    ∃ (z : H) (V : Finset α), V ⊆ U ∧ U.card ≤ 2*V.card ∧
      Valid guard A m V M (fun t w => z + f t w - v t w) := by
  let I := U.sigma M
  let y (p : (t : α) × Grid m) := f p.1 p.2
  obtain ⟨X, hX, base⟩ := hyp.base_avoid I y
  obtain ⟨n, hn, hno, hmiss⟩ := hc.omit hX
  let g (t : α) (w : Grid m) := v t w + (n - (f t w + c + c))
  have hg (t : α) (ht : t ∈ U) (w : Grid m) (hw : w ∈ M t) : g t w ∈ Sums A m := by
    have hi : (⟨t, w⟩ : (t : α) × Grid m) ∈ I := mem_sigma.mpr ⟨ht, hw⟩
    obtain ⟨h₁, h₂⟩ := hf t ht w hw
    have once : n - (f t w + c) ∈ Sums A m :=
      remove_one h₁ (base n hn hno _ hi) (by rwa [show m+1+m = 2*m+1 by omega])
    have twice : n - (f t w + c + c) ∈ Sums A (m-1) := by
      apply remove_one h₂
      · rwa [show m-1+1 = m by omega]
      rwa [show m-1+1+(m+1) = 2*m+1 by omega]
    obtain ⟨s, hcard, ha, hsum⟩ := twice
    refine ⟨v t w ::ₘ s, ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hcard]
      omega
    · intro a he
      rcases Multiset.mem_cons.mp he with rfl | he
      · exact hv t ht w hw
      exact ha a he
    rw [Multiset.sum_cons, hsum]
  obtain ⟨z, V, sub, count, valid⟩ := reflect_rows hm hyp size guard U M g hg
  refine ⟨z - (n - (c + c)), V, sub, count, ?_⟩
  intro t ht w hw
  dsimp only
  rw [show z - (n - (c + c)) + f t w - v t w = z - g t w by
    unfold g
    abel]
  exact valid t ht w hw

end GrekosDensity
