import GrekosScalarBox
import GrekosShortRestart

/-!
# Choosing between an ordinary prefix and simultaneous insertions

If no short family exists at any of the early costs, every initial table
admits the broad step. Otherwise one such family restarts the proof at
length b, for arbitrary labels and offsets. Both paths finish by the same
ordinary steps and use the same box.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m b t : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]

private theorem prefix_pos (hb : 0 < b) (j : ℕ) : 0 < prefixCost b j := by
  induction j with
  | zero => exact (by decide : 0 < 4)
  | succ j ih => rw [prefixCost]; positivity

private theorem prepare_prefix (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t)
    (hn : m^2 ≤ 2^b) (hyp : Hyp T A m pool) (large : 2*m ≤ pool.card)
    (size : m*batchN m b ≤ pool.card)
    (none : ¬ ∃ j < t, Short A pool m (batchN m b) b (shortCost m (prefixCost b j)))
    (j : ℕ) (hj : j ≤ t) :
    Prepared A pool Λ m (batchN m b) j (prefixCost b j) := by
  have hm' : 2 ≤ m := by nlinarith
  have hb' : 0 < b := by omega
  induction j with
  | zero => exact start_rows hm' hyp large size
  | succ j ih =>
    intro v hv
    simp only [succ_nsmul] at hv
    choose y hy u hu eq using fun w => Set.mem_add.mp (hv w)
    obtain ⟨x,mem,inj,act⟩ := ih (by omega) y hy
    obtain ⟨r,s,_⟩ := prefix_ready hb hm ht hn (show j < t from hj)
    rcases early hm' hb' (prefix_pos hb' j) r s hyp large x mem inj act u hu with next | short
    · refine ⟨x,mem,inj,?_⟩
      rw [prefixCost]
      simpa only [eq] using next
    exact False.elim (none ⟨j,hj,short⟩)

/-- Both cases yield the same bound on the fraction represented after
a common translation, independent of the size of the label set. -/
theorem short_seed (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b)
    (hyp : Hyp T A m pool) (size : m*batchN m b ≤ pool.card) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ batchN m b*W.card ∧
      ∀ w ∈ W, z + u w ∈ Sums A m := by
  have bm : b ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans hm
  have hb' : 0 < b := by omega
  have hm' : 2 ≤ m := by omega
  have room : 2 ≤ batchN m b :=
    (show 2 ≤ 256*b^2 by nlinarith).trans (Nat.le_self_pow (by positivity) _)
  have pos : 0 < batchN m b := by omega
  have large : 2*m ≤ pool.card := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left m room).trans size
  by_cases found : ∃ j < t, Short A pool m (batchN m b) b (shortCost m (prefixCost b j))
  · obtain ⟨j,hj,short⟩ := found
    have space := (prefix_ready hb hm ht hn hj).2.2
    have init : Prepared A pool Λ m (batchN m b) b (restartCost b (shortCost m (prefixCost b j))) :=
      restart hm' bm pos hyp large space short
    have hK : 0 < restartCost b (shortCost m (prefixCost b j)) := by
      have := prefix_pos hb' j
      unfold restartCost shortCost compressed
      positivity
    exact seed_of_rows hm' hyp large pos hK (by omega) init (restart_end hb hm ht hn hj) u
  have tb : t < b := ht.symm ▸ Nat.lt_two_pow_self
  exact seed_of_rows hm' hyp large pos (prefix_pos hb' t) (by omega)
    (prepare_prefix hb hm ht hn hyp large size found t le_rfl) (prefix_end hb hm ht hn) u

/-- An exceptional pool cannot reach the size excluded by the box count. -/
theorem short_pool_lt (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b)
    (hyp : Hyp T A m pool) : pool.card < 6*m^2*batchN m b + 1 :=
  pool_of_seed (n := batchN m b) (by nlinarith)
    (by
      have : 0 < b := by omega
      unfold batchN
      positivity) hyp
    (fun _ _ _ _ size u => short_seed hb hm ht hn hyp size u)

end GrekosScalar
