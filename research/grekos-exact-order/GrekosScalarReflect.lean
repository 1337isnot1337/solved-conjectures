import GrekosShortRepair

/-!
# Reflections on a finite set of individual entries

This adapts the omission argument of GrekosGrowthUniform and the averaging
in GrekosDensityReflect. Each index now carries one representation, so the
pool size for reflection is independent of the number of labels.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform Finset
open GrekosGroupOrders (Sums mem_sums_diff sums_finite avoid_offsets nsmul_eq_sums)
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m : ℕ}
    {T A : Set H} {pool : Finset H}

/-- The two representations in Good force two copies of c. Removing
both leaves room to insert any one term, separately at every entry. -/
theorem shrink {α : Type*} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    {c : H} (hc : Bad T A m c) (U : Finset α) (f : α → H)
    (hf : ∀ t ∈ U, Good A m (f t) c) :
    ∃ z : H, ∀ t ∈ U, ∀ v ∈ A, z - f t + v ∈ Sums A m := by
  have all (a : α) (ha : a ∈ U) : Joined A m 1 (f a) c := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · simpa using (hf a ha).1
    simpa using (hf a ha).2
  obtain ⟨z,hz⟩ := shrink_many (by omega : 1 ≤ m) hyp hc U f all
  exact ⟨z,fun a ha v hv => hz a ha v (by simpa [← nsmul_eq_sums] using hv)⟩

omit [AddCommGroup H] in
/-- Some mark avoids at least half of the forbidden sets. -/
theorem many_free {α : Type*} (pos : 0 < pool.card) (size : 2*m ≤ pool.card)
    (U : Finset α) (used : α → Finset H) (few : ∀ t ∈ U, (used t).card ≤ m) :
    ∃ c ∈ pool, U.card ≤ 2 * (U.filter fun t => c ∉ used t).card := by
  apply exists_le_of_sum_le (f := fun _ => U.card)
    (g := fun c => 2 * (U.filter fun t => c ∉ used t).card) (card_pos.mp pos)
  calc
    _ = ∑ _ ∈ U, pool.card := by simp [mul_comm]
    _ ≤ ∑ t ∈ U, 2 * (pool \ used t).card := by
      refine sum_le_sum fun t ht => ?_
      have := few t ht
      have := le_card_sdiff (used t) pool
      omega
    _ = _ := by
      simp only [sdiff_eq_filter, card_filter, ← mul_sum]
      rw [sum_comm]

/-- A single reflection works for all entries represented without c. -/
theorem reflect_away {α : Type*} (hyp : Hyp T A m pool) {c : H} (hc : c ∈ pool)
    (U : Finset α) (f : α → H) :
    ∃ z, ∀ t ∈ U, f t ∈ Sums (A \ {c}) m →
      z - f t ∈ Sums A m ∧ z - f t ∉ Sums (↑pool : Set H) m := by
  obtain ⟨X, hX, base⟩ := hyp.base_avoid U f
  obtain ⟨Y, hY, exc⟩ := avoid_offsets (sums_finite pool m) (U.image fun t => -c - f t)
  obtain ⟨n, hn, outside, miss⟩ := (hyp.bad c hc).omit (hX.union hY)
  refine ⟨n - c, ?_⟩
  intro t ht avoid
  constructor
  · rw [show n - c - f t = n - (f t + c) by abel]
    have zero : Joined A m 0 (f t) c := by
      intro j hj
      simpa [show j = 0 by omega] using avoid
    simpa using peel_copies (Nat.zero_le m) zero
      (base n hn (fun h => outside (.inl h)) t ht) miss 1 le_rfl
  rw [show n - c - f t = n + (-c - f t) by abel]
  exact exc n (fun h => outside (.inr h)) _ (mem_image_of_mem (fun t => -c - f t) ht)

/-- A common reflection preserves at least half the entries, and puts
every retained value outside the finite set of m-term pool sums. -/
theorem reflect {α : Type*} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : 2*m ≤ pool.card) (U : Finset α) (f : α → H)
    (hf : ∀ t ∈ U, f t ∈ Sums A m) :
    ∃ (z : H) (V : Finset α), V ⊆ U ∧ U.card ≤ 2*V.card ∧
      ∀ t ∈ V, z - f t ∈ Sums A m ∧ z - f t ∉ Sums (↑pool : Set H) m := by
  choose! ρ hρ using hf
  let used (t : α) := (ρ t).toFinset
  obtain ⟨c, hc, count⟩ := many_free (by omega : 0 < pool.card) size U used
    (fun t ht => (Multiset.toFinset_card_le _).trans (hρ t ht).1.le)
  obtain ⟨z, hz⟩ := reflect_away hyp hc U f
  refine ⟨z, _, filter_subset _ _, count, ?_⟩
  intro t ht
  obtain ⟨ht, free⟩ := mem_filter.mp ht
  obtain ⟨len, inside, sum⟩ := hρ t ht
  apply hz t ht
  rw [← sum]
  exact mem_sums_diff len inside fun _ hx eq => free (Multiset.mem_toFinset.mpr (eq ▸ hx))

end GrekosScalar
