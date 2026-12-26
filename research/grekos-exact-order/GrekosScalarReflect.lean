import GrekosScalarDefs

/-!
# Reflections on a finite set of individual entries

This adapts the omission argument of GrekosGrowthUniform and the averaging
in GrekosDensityReflect. Each index now carries one representation, so the
pool size for reflection is independent of the number of labels.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform Finset
open GrekosGroupOrders (Sums mem_sums_diff aeq sums_finite avoid_offsets nsmul_eq_sums)
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m : ℕ}
    {T A : Set H} {pool : Finset H}

/-- If y avoids c, a complementary representation of an omission must use c. -/
private theorem remove_one {n c y : H} {r k : ℕ}
    (hy : y ∈ Sums (A \ {c}) r) (hs : n - y ∈ Sums A (k+1))
    (miss : n ∉ Sums (A \ {c}) (k+1+r)) :
    n - (y+c) ∈ Sums A k := by
  obtain ⟨s, size, inside, sum⟩ := hs
  have hc : c ∈ s := by
    by_contra h
    have avoid := mem_sums_diff (c := c) size inside (fun _ hx e => h (e ▸ hx))
    rw [← nsmul_eq_sums] at avoid hy
    have both := Set.add_mem_add avoid hy
    rw [← add_smul, nsmul_eq_sums, sum, sub_add_cancel] at both
    exact miss both
  refine ⟨s.erase c, ?_, fun a ha => inside a (Multiset.mem_of_mem_erase ha), ?_⟩
  · rw [Multiset.card_erase_of_mem hc, size]
    rfl
  have eq := Multiset.sum_erase hc
  rw [sum] at eq
  exact aeq eq (by abel)

/-- The two representations in Good force two copies of c. Removing
both leaves room to insert any one term, separately at every entry. -/
theorem shrink {α : Type*} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    {c : H} (hc : Bad T A m c) (U : Finset α) (f : α → H)
    (hf : ∀ t ∈ U, Good A m (f t) c) :
    ∃ z : H, ∀ t ∈ U, ∀ v ∈ A, z - f t + v ∈ Sums A m := by
  obtain ⟨X, hX, base⟩ := hyp.base_avoid U f
  obtain ⟨n, hn, outside, miss⟩ := hc.omit hX
  refine ⟨n - (c+c), ?_⟩
  intro t ht v hv
  obtain ⟨first, second⟩ := hf t ht
  have once : n - (f t + c) ∈ Sums A m :=
    remove_one first (base n hn outside t ht) (by rwa [show m+1+m = 2*m+1 by omega])
  have twice : n - (f t + c + c) ∈ Sums A (m-1) := by
    apply remove_one second
    · rwa [show m-1+1 = m by omega]
    rwa [show m-1+1+(m+1) = 2*m+1 by omega]
  obtain ⟨s, size, inside, sum⟩ := twice
  refine ⟨v ::ₘ s, ?_, ?_, ?_⟩
  · rw [Multiset.card_cons, size]
    omega
  · intro x hx
    exact (Multiset.mem_cons.mp hx).elim (fun h => h.symm ▸ hv) (inside x)
  rw [Multiset.sum_cons, sum]
  abel

/-- A common reflection preserves at least half the entries, and puts
every retained value outside the finite set of m-term pool sums. -/
theorem reflect {α : Type*} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : 2*m ≤ pool.card) (U : Finset α) (f : α → H)
    (hf : ∀ t ∈ U, f t ∈ Sums A m) :
    ∃ (z : H) (V : Finset α), V ⊆ U ∧ U.card ≤ 2*V.card ∧
      ∀ t ∈ V, z - f t ∈ Sums A m ∧ z - f t ∉ Sums (↑pool : Set H) m := by
  choose! ρ hρ using hf
  let used (t : α) := (ρ t).toFinset
  have many : ∃ c ∈ pool, U.card ≤ 2 * (U.filter fun t => c ∉ used t).card := by
    apply exists_le_of_sum_le (f := fun _ => U.card)
      (g := fun c => 2 * (U.filter fun t => c ∉ used t).card) (card_pos.mp (by omega))
    calc
      _ = ∑ _ ∈ U, pool.card := by simp [mul_comm]
      _ ≤ ∑ t ∈ U, 2 * (pool \ used t).card := by
        refine sum_le_sum fun t ht => ?_
        have few : (used t).card ≤ m :=
          (Multiset.toFinset_card_le _).trans (hρ t ht).1.le
        have := le_card_sdiff (used t) pool
        omega
      _ = _ := by
        simp only [sdiff_eq_filter, card_filter, ← mul_sum]
        rw [sum_comm]
  obtain ⟨c, hc, count⟩ := many
  obtain ⟨X, hX, base⟩ := hyp.base_avoid U f
  obtain ⟨Y, hY, exc⟩ := avoid_offsets (sums_finite pool m) (U.image fun t => -c - f t)
  obtain ⟨n, hn, outside, miss⟩ := (hyp.bad c hc).omit (hX.union hY)
  refine ⟨n - c, _, filter_subset _ _, count, ?_⟩
  intro t ht
  obtain ⟨ht, free⟩ := mem_filter.mp ht
  obtain ⟨len, inside, sum⟩ := hρ t ht
  have avoid : f t ∈ Sums (A \ {c}) m := by
    rw [← sum]
    exact mem_sums_diff len inside fun _ hx eq => free (Multiset.mem_toFinset.mpr (eq ▸ hx))
  constructor
  · rw [show n - c - f t = n - (f t + c) by abel]
    exact remove_one avoid (base n hn (fun h => outside (.inl h)) t ht)
      (by rwa [show m+1+m = 2*m+1 by omega])
  rw [show n - c - f t = n + (-c - f t) by abel]
  exact exc n (fun h => outside (.inr h)) _ (mem_image_of_mem (fun t => -c - f t) ht)

end GrekosScalar
