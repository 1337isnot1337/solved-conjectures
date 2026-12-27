import GrekosShortDefs

/-! # Simultaneous repairs and a complementary omission

Each short group can repair one copy of the common mark. Together the
groups repair all multiplicities through b. Peeling the mark from a
complementary representation then frees b slots at once. The ordinary
reflection and one-term insertion are the first two cases.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform Finset
open GrekosGroupOrders (Sums aeq mem_sums_diff nsmul_eq_sums)
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m b k : ℕ}
    {T A : Set H} {pool : Finset H}

omit [DecidableEq H] in
private theorem combine {v w : H} {r s : ℕ}
    (hv : v ∈ Sums A r) (hw : w ∈ Sums A s) : v+w ∈ Sums A (r+s) := by
  rw [← nsmul_eq_sums] at hv hw ⊢
  rw [add_smul]
  exact Set.add_mem_add hv hw

/-- Once j copies have been removed, the jth repair forces one more
copy. Otherwise the two avoiding representations would sum to n. -/
theorem peel_copies {n y c : H} (fit : b ≤ m) (rep : Joined A m b y c)
    (base : n - y ∈ Sums A (m+1)) (miss : n ∉ Sums (A \ {c}) (2*m+1))
    (j : ℕ) (hj : j ≤ b+1) :
    n - (y + j • c) ∈ Sums A (m+1-j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    obtain ⟨r,hcard,hA,hs⟩ := ih (by omega)
    have occurs : c ∈ r := by
      by_contra avoid
      have free := mem_sums_diff (c := c) hcard hA (fun _ h eq => avoid (eq ▸ h))
      have bad := combine free (rep j (by omega))
      rw [hs, sub_add_cancel, show m+1-j+(m+j) = 2*m+1 by omega] at bad
      exact miss bad
    refine ⟨r.erase c, ?_, fun a ha => hA a (Multiset.mem_of_mem_erase ha), ?_⟩
    · rw [Multiset.card_erase_of_mem occurs, hcard, Nat.pred_eq_sub_one]
      omega
    have eq := Multiset.sum_erase occurs
    rw [hs] at eq
    rw [succ_nsmul]
    exact aeq eq (by abel)

omit [DecidableEq H] in
/-- For j positive, spend one copy of c on the first group and repair
the remaining j-1 copies using the other groups. -/
private theorem groups {c : H} (y : Fin b → H) (hy : ∀ i, Good A k (y i) c) :
    Joined A (b*k) b (∑ i, y i) c := by
  induction b with
  | zero =>
    intro j hj
    have h : j = 0 := by omega
    simp [h, ← nsmul_eq_sums]
  | succ b ih =>
    have tail := ih (fun j => y j.succ) (fun j => hy j.succ)
    intro j hj
    rw [Nat.succ_mul, Fin.sum_univ_succ]
    cases j with
    | zero =>
      have joined := combine (hy 0).1 (tail 0 (by omega))
      simpa only [zero_smul, add_zero, Nat.add_zero, Nat.add_comm k] using joined
    | succ j =>
      have joined := combine (hy 0).2 (tail j (by omega))
      rw [show k+1+(b*k+j) = b*k+k+j.succ by omega] at joined
      rw [succ_nsmul]
      convert joined using 1
      abel

omit [DecidableEq H] in
/-- The same filler works for every multiplicity. -/
theorem join_blocks {c z : H} (bk : b*k ≤ m)
    (g : Fin b → H) (good : ∀ i, Good A k (g i) c)
    (fill : z ∈ Sums (A \ {c}) (m-b*k)) :
    Joined A m b ((∑ i, g i) + z) c := by
  intro j hj
  have joined := combine (groups g good j hj) fill
  rw [show b*k+j+(m-b*k) = m+j by omega] at joined
  rw [add_right_comm]
  exact joined

/-- Choose a single omission after fixing the whole list. Each complement
contains at least b+1 copies of c, leaving room for any b new terms. -/
theorem shrink_many {α : Type*} (hb : b ≤ m)
    (hyp : Hyp T A m pool) {c : H} (hc : Bad T A m c)
    (U : Finset α) (f : α → H) (good : ∀ a ∈ U, Joined A m b (f a) c) :
    ∃ t : H, ∀ a ∈ U, ∀ v ∈ Sums A b, t - f a + v ∈ Sums A m := by
  obtain ⟨X,hX,base⟩ := hyp.base_avoid U f
  obtain ⟨n,hn,out,miss⟩ := hc.omit hX
  refine ⟨n - (b+1) • c, ?_⟩
  intro a ha v hv
  have left := peel_copies hb (good a ha) (base n hn out a ha) miss (b+1) le_rfl
  have joined := combine left hv
  rw [show m+1-(b+1)+b = m by omega, show n - (f a + (b+1) • c) = n - (b+1) • c - f a by abel]
    at joined
  exact joined

end GrekosScalar
