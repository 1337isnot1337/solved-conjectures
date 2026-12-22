import Conjectures.CompoundTraceJSVAugment

/-!
# From a single cycle to arbitrary perfect matching pairs

Process columns in order, switching each alternating cycle at its first
column. At any fixed time the relabelling is still a weight-preserving
bijection of pairs.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset Equiv.Perm
noncomputable section

variable {n : ℕ}

private def seen (n t : ℕ) := univ.filter fun a : Fin n => a.val < t

private theorem seen_succ (a : Fin n) :
    seen n (a.val+1) = insert a (seen n a.val) := by
  ext j
  simp only [seen,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

private theorem add_column (s : Finset (Fin n)) (a : Fin n) (p : Duo n) :
    (exchange (insert a s) p).1 = (exchange s p).1 ∨
    (exchange (insert a s) p).1 = (exchange {a} (exchange s p)).1 := by
  have added (j : Fin n) : meet (insert a s) p j ↔ (next p).SameCycle a j ∨ meet s p j := by
    simp [meet]
  by_cases h : meet s p a
  · left
    apply Equiv.ext
    intro j
    by_cases e : meet s p j
    · exact (exchange_on ((added j).mpr (.inr e))).1.trans (exchange_on e).1.symm
    have no : ¬ meet (insert a s) p j := by
      intro hit
      obtain ⟨k,hk,ka⟩ := h
      exact e ⟨k,hk,ka.trans (((added j).mp hit).resolve_right e)⟩
    exact (exchange_off no).1.trans (exchange_off e).1.symm
  right
  apply Equiv.ext
  intro j
  have single : meet {a} (exchange s p) j ↔ (next p).SameCycle a j :=
    (meet_one _ _ _).trans (exchange_same _ _ _ _)
  by_cases hj : (next p).SameCycle a j
  · have no : ¬ meet s p j := by
      rintro ⟨k,hk,kj⟩
      exact h ⟨k,hk,kj.trans hj.symm⟩
    rw [(exchange_on ((added j).mpr (.inl hj))).1,(exchange_on (single.mpr hj)).1,
      (exchange_off no).2]
  rw [(exchange_off (mt single.mp hj)).1]
  by_cases e : meet s p j
  · exact (exchange_on ((added j).mpr (.inr e))).1.trans (exchange_on e).1.symm
  exact (exchange_off (mt (added j).mp (not_or.mpr ⟨hj,e⟩))).1.trans (exchange_off e).1.symm

variable (M : Input n) (g : State n → ℝ)

def complete (p : Duo n) :=
  full M p.1 * full M p.2 * (g (none,p.1) - g (none,p.2))^2

def cycleCost (a : Fin n) (p : Duo n) :=
  full M p.1 * full M p.2 * (g (none,p.1) - g (none,(exchange {a} p).1))^2

private theorem cycle_step (a : Fin n) (p : Duo n) :
    full M p.1 * full M p.2 *
      (g (none,(exchange (seen n (a.val+1)) p).1) - g (none,(exchange (seen n a.val) p).1))^2 ≤
      cycleCost M g a (exchange (seen n a.val) p) := by
  unfold cycleCost
  rw [exchange_full,seen_succ]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (full_nn M _) (full_nn M _))
  rcases add_column (seen n a.val) a p with e|e
  · rw [e,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [e,sub_sq_comm]

private theorem combine_pair (p : Duo n) :
    complete M g p ≤ n * ∑ a : Fin n, cycleCost M g a (exchange (seen n a.val) p) := by
  let f := fun i => g (none,(exchange (seen n i) p).1)
  have start : (exchange (seen n 0) p).1 = p.1 :=
    Equiv.ext fun j => (exchange_off (s:=seen n 0) (p:=p) (j:=j) (by simp [meet,seen])).1
  have last : (exchange (seen n n) p).1 = p.2 :=
    Equiv.ext fun j => (exchange_on (s:=seen n n) (p:=p) (j:=j)
      ⟨j,by simp [seen],SameCycle.rfl⟩).1
  have c := sq_sum_le_card_mul_sum_sq (s:=range n) (f:=fun i => f (i+1)-f i)
  rw [sum_range_sub,card_range,sub_sq_comm,← Fin.sum_univ_eq_sum_range] at c
  unfold f at c
  rw [start,last] at c
  refine (mul_le_mul_of_nonneg_left c (mul_nonneg (full_nn M p.1) (full_nn M p.2))).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun a _ => cycle_step _ _ _ _

theorem combine_cycles :
    ∑ p, complete M g p ≤ (n:ℝ) * ∑ a, ∑ p, cycleCost M g a p := by
  refine (sum_le_sum fun p _ => combine_pair M g p).trans_eq ?_
  rw [← mul_sum,sum_comm]
  exact congrArg ((n:ℝ) * ·) (sum_congr rfl fun a _ =>
    Equiv.sum_comp (trade (seen n a.val)) (cycleCost M g a))

end
end CompoundTrace.RandomTape.JSV
