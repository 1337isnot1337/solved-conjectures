import GrekosSegmentPairs
import GrekosShortStep

/-!
# One insertion with the pivot held fixed

Exchange the chosen mark with a retained mark in the same fiber. The
two representations avoiding the chosen mark give a simultaneous
insertion. Reflect once to restore the sign and exclude pool sums.
-/

namespace GrekosScalar
open GrekosGroupOrders GrekosOrderGrowth.Uniform Finset
open Pointwise

variable {m n P Q : ℕ} {H Λ : Type*} [AddCommGroup H]
    {A T : Set H} {pool : Finset H} {x : Fin m → Fin n → H}
    {v : Λ → H} {i : Fin m} {z : H}

/-- Only the pivot term changes when the option changes. -/
theorem row_exchange (x : Fin m → Fin n → H) (v : Λ → H) (z : H)
    (t : Row Λ m n) (i : Fin m) (a b : Fin n) :
    rowValue x v z t i a + x i b = rowValue x v z t i b + x i a := by
  have eq : total x (Function.update t.2 i a) + x i b =
      total x (Function.update t.2 i b) + x i a := by
    simpa using replace_total x (Function.update t.2 i b) i a
  simp only [rowValue, swapIn, sub_add_eq_add_sub, add_assoc, eq]

/-- The representation at c omits its own mark. Appending the
distinct mark at b gives the second avoiding representation for b. -/
private theorem segment_good {t : Row Λ m n} {b c : Fin n}
    (from_pool : x i b ∈ A) (ne : x i b ≠ x i c)
    (safe : rowValue x v z t i b ∈ Sums (A \ {x i c}) m)
    (own : rowValue x v z t i c ∈ Sums (A \ {x i c}) m) :
    Good A m (rowValue x v z t i b) (x i c) := by
  refine ⟨safe, ?_⟩
  rw [row_exchange, ← nsmul_eq_sums, succ_nsmul]
  exact Set.mem_add.mpr ⟨_, by rw [nsmul_eq_sums]; exact own, x i b, ⟨from_pool, ne⟩, rfl⟩

variable [DecidableEq H] [Fintype Λ]

/-- Fix one mark across the surviving fibers and insert one term of
each prescribed label. The row and option denominators each acquire
a factor two for pairing and a factor two for reflection. -/
theorem segment_insert (hm : 2 ≤ m) (hyp : Hyp T A m pool) (large : 4*m ≤ pool.card)
    (hn : 0 < n) (room : 4*(m+1)*Q ≤ n)
    (mem : ∀ j b, x j b ∈ pool) (sep : Separated x)
    (S : Finset (Row Λ m n)) (U : Row Λ m n → Finset (Fin n))
    (mass : Fintype.card (Row Λ m n) * n ≤ P * ∑ t ∈ S, (U t).card)
    (many : ∀ t ∈ S, n ≤ Q * (U t).card)
    (absent : ∀ t ∈ S, ∀ b ∈ U t, rowValue x v z t i b ∈ Sums (A \ {x i b}) m)
    (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    Segment A pool x (fun w => v w + u w) i (4*P) (4*Q) := by
  choose! r hr using absent
  let F (t : Row Λ m n) (b : Fin n) :=
    insert b (univ.filter fun c => x i c ∈ (r t b).toFinset)
  have inj : Function.Injective (x i) := fun a b h => (sep i a i b h).2
  have small (t) (ht : t ∈ S) (b) (hb : b ∈ U t) : (F t b).card ≤ m+1 := by
    have few : (univ.filter fun c => x i c ∈ (r t b).toFinset).card ≤ (r t b).toFinset.card :=
      card_le_card_of_injOn (x i) (fun _ h => (mem_filter.mp h).2) inj.injOn
    have le := few.trans ((Multiset.toFinset_card_le _).trans (hr t ht b hb).1.le)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right le 1)
  obtain ⟨c, V, sub, count, keep⟩ := segment_pairs hn room S U F mass many small
  let W (t : Row Λ m n) := (U t).filter fun b => c ∉ F t b
  let y (t : Row Λ m n) (b : Fin n) := rowValue x v z t i b
  have good (t) (ht : t ∈ V) (b) (hb : b ∈ W t) : Good A m (y t b) (x i c) := by
    obtain ⟨hbu, free⟩ := mem_filter.mp hb
    simp only [F, mem_insert, mem_filter, mem_univ, true_and, not_or] at free
    refine segment_good (hyp.bad _ (mem i b)).1 (fun h => free.1 (inj h.symm)) ?_
      ⟨r t c, hr t (sub ht) c (keep t ht).1⟩
    obtain ⟨len, inside, sum⟩ := hr t (sub ht) b hbu
    rw [← sum]
    exact mem_sums_diff len (fun a ha => (inside a ha).1)
      (fun _ ha eq => free.2 (Multiset.mem_toFinset.mpr (eq ▸ ha)))
  obtain ⟨w, hw⟩ := shrink hm hyp (hyp.bad _ (mem i c)) (V.sigma W)
    (fun p => y p.1 p.2)
    (fun p hp => good p.1 (mem_sigma.mp hp).1 p.2 (mem_sigma.mp hp).2)
  obtain ⟨z', R, B, rv, size, reflected⟩ := reflect_card hm hyp large V W
    (fun t b => w - y t b + u t.1)
    (fun t ht b hb => hw ⟨t, b⟩ (mem_sigma.mpr ⟨ht, hb⟩) _ (hu t.1))
  refine ⟨z' - w + z, R, count.trans ((Nat.mul_le_mul_left _ size).trans_eq (by ring)), ?_⟩
  intro t ht
  obtain ⟨_, left, active⟩ := reflected t ht
  have den : n ≤ 2 * Q * (W t).card := (keep t (rv ht)).2
  refine ⟨B t, den.trans ((Nat.mul_le_mul_left _ left).trans_eq (by ring)), ?_⟩
  intro b hb
  rw [show rowValue x (fun a => v a + u a) (z' - w + z) t i b =
    z' - (w - y t b + u t.1) by simp only [y, rowValue]; abel]
  exact active b hb

end GrekosScalar
