import GrekosSegmentInsert

/-!
# Choosing the first pivot of a segment

Every active row omits at least one of its marks in a representation.
After choosing a frequent omitted position, keep fibers with many such
options. Counting all options in these fibers loses at most half the mass.
-/

namespace GrekosScalar
open GrekosGroupOrders GrekosOrderGrowth.Uniform Finset

variable {m n K : ℕ} {H Λ : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype Λ] [DecidableEq Λ] {A T : Set H} {pool : Finset H}
    {x : Fin m → Fin n → H} {v : Λ → H} {i : Fin m} {z : H}

private theorem segment_trim {X : Type*} [Fintype X] (d : X → ℕ)
    (mass : Fintype.card X*n ≤ K * ∑ t, d t) :
    Fintype.card X*n ≤ 2*K * ∑ t ∈ univ.filter (fun t => n ≤ 2*K*d t), d t := by
  have each (t : X) (_ : t ∈ univ) :
      2*K*d t ≤ n + 2*K*(if n ≤ 2*K*d t then d t else 0) := by
    split <;> omega
  have total := sum_le_sum each
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    ← mul_sum, ← sum_filter, mul_assoc] at total
  omega

/-- Exchanging the unused entry with the proposed pivot option is an
involution. Each target row is counted once per unused entry. -/
theorem segment_swap_count (i : Fin m) (S : Finset (Row Λ m n)) :
    (∑ t, (univ.filter fun b => swapIn t i b ∈ S).card) = S.card * n := by
  let flip (p : Row Λ m n × Fin n) := (swapIn p.1 i p.2, p.1.2 i)
  have invol : Function.Involutive flip := by
    rintro ⟨⟨l, u⟩, b⟩
    simp [flip, swapIn]
  have h := Equiv.sum_comp (invol.toPerm flip) (fun p => if p.1 ∈ S then (1 : ℕ) else 0)
  simp only [Fintype.sum_prod_type (α₁ := Row Λ m n) (α₂ := Fin n)] at h
  simp only [card_filter]
  refine h.trans ?_
  rw [sum_comm]
  simp [mul_comm]

omit [DecidableEq Λ] in
private theorem segment_pivot (hm : 2 ≤ m) (mem : ∀ j b, x j b ∈ pool)
    (act : Filled A pool x v K) :
    ∃ (i : Fin m) (z : H) (S : Finset (Row Λ m n)),
      Fintype.card (Row Λ m n) ≤ m*K*S.card ∧
        ∀ t ∈ S, z + total x t.2 - v t.1 ∈ Sums (A \ {x i (t.2 i)}) m := by
  classical
  obtain ⟨z, R, r, mass, _, rep, own⟩ := row_table x mem act
  let S (i : Fin m) :=
    R.filter fun t => z + total x t.2 - v t.1 ∈ Sums (A \ {x i (t.2 i)}) m
  have cover : R ⊆ univ.biUnion S := by
    intro t ht
    obtain ⟨i, free⟩ := own t ht
    obtain ⟨len, inside, sum⟩ := rep t ht
    have hi : z + total x t.2 - v t.1 ∈ Sums (A \ {x i (t.2 i)}) m := by
      rw [← sum]
      exact mem_sums_diff len inside fun _ hx eq => free (Multiset.mem_toFinset.mpr (eq ▸ hx))
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨ht, hi⟩⟩
  obtain ⟨i, _, best⟩ := exists_max_image univ (fun i => (S i).card)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have count : R.card ≤ m*(S i).card := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_sum best
  refine ⟨i, z, S i, ?_, fun _ ht => (mem_filter.mp ht).2⟩
  exact (mass.trans (Nat.mul_le_mul_left _ count)).trans_eq (by ring)

/-- Start a segment with one insertion. Both the fraction of retained
fibers and the fraction of options in each are at least 1/(8mK). -/
theorem segment_start (hm : 2 ≤ m) (hyp : Hyp T A m pool) (large : 4*m ≤ pool.card)
    (hn : 0 < n) (room : 4*(m+1)*(2*m*K) ≤ n)
    (mem : ∀ j b, x j b ∈ pool) (sep : Separated x) (act : Filled A pool x v K)
    (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    ∃ i, Segment A pool x (fun w => v w + u w) i (8*m*K) (8*m*K) := by
  obtain ⟨i, z, R, mass, safe⟩ := segment_pivot hm mem act
  let U (t : Row Λ m n) := univ.filter fun b => swapIn t i b ∈ R
  let S := univ.filter fun t => n ≤ 2*m*K*(U t).card
  have total : Fintype.card (Row Λ m n)*n ≤ m*K * ∑ t, (U t).card := by
    unfold U
    rw [segment_swap_count, ← mul_assoc]
    exact Nat.mul_le_mul_right n mass
  have kept : Fintype.card (Row Λ m n)*n ≤ 2*m*K * ∑ t ∈ S, (U t).card := by
    simpa only [S, ← mul_assoc] using segment_trim (fun t => (U t).card) total
  have absent (t) (_ : t ∈ S) (b) (hb : b ∈ U t) :
      rowValue x v z t i b ∈ Sums (A \ {x i b}) m := by
    simpa [rowValue, swapIn] using safe (swapIn t i b) (mem_filter.mp hb).2
  refine ⟨i, ?_⟩
  rw [show 8*m*K = 4*(2*m*K) by ring]
  exact segment_insert hm hyp large hn room mem sep S U kept
    (fun _ ht => (mem_filter.mp ht).2) absent u hu

end GrekosScalar
