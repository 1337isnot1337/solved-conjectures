import GrekosSegmentBudget
import GrekosSegmentLoop
import GrekosScalarBox

/-!
# Segments of consecutive insertions

After k+1 insertions at a pivot, keep the two exponents separate.
The exponent for options increases by two per insertion. The other
exponent is charged when cancellation releases that pivot. The last
segment pays for both exponents and is charged one extra insertion.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {m n j u k e : ℕ} {H Λ : Type*} [AddCommGroup H] [Fintype Λ]
    {T A : Set H} {pool : Finset H} {x : Fin m → Fin n → H} {v : Λ → H}

private def fibers (m e k : ℕ) := (k+1)*(e+segmentA m) + k*(k+2)
private def choices (m e k : ℕ) := e+segmentA m+2*k

/-- The index j means j+1 insertions have been made, the last k+1
of them in a segment starting after u terms. -/
private def Tracking (A : Set H) (pool : Finset H) (x : Fin m → Fin n → H)
    (v : Λ → H) (j : ℕ) : Prop :=
  ∃ u e k i, u+k = j ∧ SegBudget m u e ∧
    Segment A pool x v i (2^fibers m e k) (2^choices m e k)

private theorem loosen {P Q : ℕ} (h : Filled A pool x v P) (le : P ≤ Q) :
    Filled A pool x v Q := by
  obtain ⟨z,U,den,rows⟩ := h
  exact ⟨z,U,den.trans (Nat.mul_le_mul_right _ le),rows⟩

private theorem pay_cancel (m e k : ℕ) : 8*2^fibers m e k ≤ 2^segCost m e (k+1) := by
  rw [show 8 = (2:ℕ)^3 by rfl, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold fibers segCost
  nlinarith [Nat.zero_le (k^2*segmentA m), Nat.zero_le (k*segmentA m)]

private theorem pay_terminal (m e k : ℕ) :
    2^fibers m e k * 2^choices m e k ≤ 2^segCost m e (k+2) := by
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold fibers choices segCost
  nlinarith [Nat.zero_le (k^2*segmentA m), Nat.zero_le (k*segmentA m)]

variable [DecidableEq H] [DecidableEq Λ]

private theorem begin_segment (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 4*m ≤ pool.card) (hn : 0 < n) (side : segmentN m ≤ n)
    (mem : ∀ i a, x i a ∈ pool) (sep : Separated x)
    (hu : u ≤ m) (budget : SegBudget m u e) (act : Filled A pool x v (2^e))
    (a : Λ → H) (ha : ∀ l, a l ∈ A) :
    Tracking A pool x (fun l => v l + a l) u := by
  have cap : 8*m*2^e ≤ 2^(e+segmentA m) := by
    rw [Nat.add_comm, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
  have room := (budget.room hm (by omega) (Nat.zero_le _)).trans side
  rw [Nat.mul_zero, Nat.add_zero] at room
  have space : 4*(m+1)*(2*m*2^e) ≤ n :=
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))).trans cap)).trans room
  obtain ⟨i,z,S,den,usable⟩ := segment_start hm hyp large hn space mem sep act a ha
  refine ⟨u,e,0,i,rfl,budget,z,S,?_,?_⟩
  · simpa [fibers] using den.trans (Nat.mul_le_mul_right _ cap)
  intro t ht
  obtain ⟨U,count,valid⟩ := usable t ht
  exact ⟨U,by simpa [choices] using count.trans (Nat.mul_le_mul_right _ cap),valid⟩

private theorem tracking_succ (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 4*m ≤ pool.card) (hn : 0 < n) (side : segmentN m ≤ n)
    (mem : ∀ i a, x i a ∈ pool) (sep : Separated x)
    (hj : j+1 ≤ m) (track : Tracking A pool x v j)
    (a : Λ → H) (ha : ∀ l, a l ∈ A) :
    Tracking A pool x (fun l => v l + a l) (j+1) := by
  obtain ⟨u,e,k,i,len,budget,act⟩ := track
  have space : 4*(m+1)*2^choices m e k ≤ n := by
    refine le_trans ?_ ((budget.room hm (by omega)
      (show k ≤ m+1 by omega)).trans side)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold choices; omega))
  rcases segment_next hm hyp large hn space mem sep act a ha with done | more
  · have next := budget.update (show 1 ≤ k+1 by omega)
    rw [← Nat.add_assoc,len] at next
    exact begin_segment hm hyp large hn side mem sep hj next
      (loosen done (pay_cancel m e k)) a ha
  refine ⟨u,e,k+1,i,by omega,budget,?_⟩
  rw [show fibers m e (k+1) = 3+fibers m e k+choices m e k by
        unfold fibers choices; ring,
      show choices m e (k+1) = 2+choices m e k by unfold choices; omega,
      Nat.pow_add, Nat.pow_add, Nat.pow_add]
  exact more

private theorem tracking (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 4*m ≤ pool.card) (hn : 0 < n) (side : segmentN m ≤ n)
    (mem : ∀ i a, x i a ∈ pool) (sep : Separated x)
    (start : Filled A pool x (fun _ : Λ => 0) 4) (hj : j ≤ m)
    (hv : ∀ w, v w ∈ (j+1) • A) : Tracking A pool x v j := by
  induction j generalizing v with
  | zero =>
    have base : SegBudget m 0 2 := by simp only [SegBudget, pow_zero, one_mul, le_refl]
    simpa only [zero_add] using begin_segment hm hyp large hn side mem sep (Nat.zero_le _)
      base start v (fun w => by simpa using hv w)
  | succ j ih =>
    simp only [succ_nsmul] at hv
    choose y hy a ha eq using fun w => Set.mem_add.mp (hv w)
    simpa only [eq] using tracking_succ hm hyp large hn side mem sep hj (ih (by omega) hy) a ha

/-- One common translate places a fraction at least 1 / segmentN m of the
labels of any finite table into the m-term sumset. -/
theorem segment_seed (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : m*segmentN m ≤ pool.card) (a : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ segmentN m*W.card ∧
      ∀ w ∈ W, z + a w ∈ Sums A m := by
  have hn : 0 < segmentN m := lt_of_lt_of_le (by decide) (segment_side _)
  have large := (Nat.mul_le_mul_right m (segment_side m)).trans ((Nat.mul_comm ..).le.trans size)
  apply seed_of_rows (p := m+1) (K := segmentN m) hm hyp (by omega) hn hn le_rfl _ _ a
  · intro v hv
    obtain ⟨x,mem,sep,start⟩ := start_grid (Λ := Λ) hm hyp (by omega) size
    obtain ⟨u,e,k,i,len,budget,act⟩ :=
      tracking hm hyp large hn le_rfl mem sep start le_rfl hv
    have done := (budget.update (show 1 ≤ k+2 by omega)).finish (by omega)
    exact ⟨x,mem,fun i _ _ h => (sep i _ i _ h).2,
      loosen (segment_finish hn sep act) ((pay_terminal m e k).trans done)⟩
  · rw [Nat.sub_self,finalCost]

end GrekosScalar
