import GrekosSegmentEnd
import GrekosSegmentInsert

/-!
# Continue a segment or cancel its pivot

A single cancellable option suffices to release an entire fiber.
On fibers with no such option, every active option avoids its own mark.
-/

namespace GrekosScalar
open GrekosGroupOrders GrekosOrderGrowth.Uniform Finset

variable {m n P Q : ℕ} {H Λ : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype Λ] {A T : Set H} {pool : Finset H}
    {x : Fin m → Fin n → H} {v : Λ → H} {i : Fin m}

private theorem segment_omit {a c : H} (rep : a ∈ Sums A m)
    (no : a - c ∉ Sums A (m-1)) : a ∈ Sums (A \ {c}) m := by
  obtain ⟨r, len, inside, rfl⟩ := rep
  apply mem_sums_diff len inside
  intro b hb e
  subst b
  apply no
  refine ⟨r.erase c, ?_, fun y hy => inside y (Multiset.mem_of_mem_erase hy), ?_⟩
  · rw [Multiset.card_erase_of_mem hb, len, Nat.pred_eq_sub_one]
  rw [eq_sub_iff_add_eq, add_comm, Multiset.sum_erase hb]

/-- At least half the fibers can be released, or at least half can
be used for another insertion with the same pivot. -/
theorem segment_next (hm : 2 ≤ m) (hyp : Hyp T A m pool) (large : 4*m ≤ pool.card)
    (hn : 0 < n) (room : 4*(m+1)*Q ≤ n)
    (mem : ∀ j b, x j b ∈ pool) (sep : Separated x) (act : Segment A pool x v i P Q)
    (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    Filled A pool x v (8*P) ∨ Segment A pool x (fun w => v w + u w) i (8*P*Q) (4*Q) := by
  classical
  obtain ⟨z, S, den, fibers⟩ := act
  let present (t : Row Λ m n) := ∃ b, rowValue x v z t i b - x i b ∈ Sums A (m-1)
  by_cases h : S.card ≤ 2*(S.filter present).card
  · left
    have bound : Fintype.card (Row Λ m n) ≤ 2*P*(S.filter present).card :=
      den.trans ((Nat.mul_le_mul_left P h).trans_eq (by ring))
    rw [show 8*P = 4*(2*P) by ring]
    exact segment_release (z := z) (i := i) hm hyp large hn mem sep (S.filter present)
      bound (fun _ ht => (mem_filter.mp ht).2)
  right
  let V := S.filter fun t => ¬ present t
  have half : S.card ≤ 2*V.card := by
    have := card_filter_add_card_filter_not (s := S) present
    unfold V
    omega
  choose! U many active using fibers
  have enough (t) (ht : t ∈ V) : n ≤ Q*(U t).card := many t (mem_filter.mp ht).1
  have total := sum_le_sum enough
  rw [sum_const, smul_eq_mul, ← mul_sum] at total
  have mass : Fintype.card (Row Λ m n) * n ≤ 2*P*Q * ∑ t ∈ V, (U t).card := by
    calc
      _ ≤ P*(2*V.card)*n := Nat.mul_le_mul_right n (den.trans (Nat.mul_le_mul_left _ half))
      _ = 2*P*(V.card*n) := by ring
      _ ≤ 2*P*(Q * ∑ t ∈ V, (U t).card) := Nat.mul_le_mul_left _ total
      _ = _ := (mul_assoc ..).symm
  rw [show 8*P*Q = 4*(2*P*Q) by ring]
  refine segment_insert (z := z) hm hyp large hn room mem sep V U mass enough ?_ u hu
  intro t ht b hb
  obtain ⟨hs, no⟩ := mem_filter.mp ht
  exact segment_omit (active t hs b hb).1 (fun h => no ⟨b, h⟩)

end GrekosScalar
