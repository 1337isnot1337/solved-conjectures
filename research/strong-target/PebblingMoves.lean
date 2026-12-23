import PebblingBase

/-! Realise a nonnegative integer move count by legal pebbling steps.
Diagonal entries are allowed in the certificate and never need to be played. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {C D : V → ℕ} {x y : V}
variable [Fintype V]

def outCount (M : V → V → ℕ) (v : V) := ∑ w, M v w

def inCount (M : V → V → ℕ) (v : V) := ∑ w, M w v

structure Plan (G : SimpleGraph V) (C D : V → ℕ) (M : V → V → ℕ) : Prop where
  edge : ∀ x y, 0 < M x y → x = y ∨ G.Adj x y
  balance : ∀ x, D x + 2 * outCount M x ≤ C x + inCount M x

variable {M : V → V → ℕ}

/-- Unless done, some vertex has strictly more outgoing than incoming units.
It can pay for a non-diagonal step immediately. -/
theorem Plan.payable (h : Plan G C D M) (bad : ¬ D ≤ C) :
    ∃ x y, 2 ≤ C x ∧ 0 < M x y ∧ G.Adj x y := by
  have sc : ∑ v, outCount M v = ∑ v, inCount M v := by
    unfold outCount inCount
    exact sum_comm
  have ex : ∃ v, inCount M v < outCount M v := by
    by_contra! hn
    have he := (sum_eq_sum_iff_of_le (fun i _ => hn i)).mp sc
    apply bad
    intro i
    have k := h.balance i
    rw [he i (mem_univ i)] at k
    exact Nat.le_trans (Nat.le_add_right _ (inCount M i)) (by omega)
  obtain ⟨v, hv⟩ := ex
  have pay := h.balance v
  by_contra! hn
  have eq : outCount M v = M v v := by
    apply sum_eq_single v
    · intro w _ ne
      by_contra! nz
      exact hn v w (by omega) (by omega) ((h.edge _ _ (by omega)).resolve_left (Ne.symm ne))
    simp
  have le : M v v ≤ inCount M v :=
    single_le_sum (f := fun w => M w v) (fun _ _ => Nat.zero_le _) (mem_univ v)
  omega

def removeOne (M : V → V → ℕ) (x y : V) (i j : V) :=
  M i j - (if i = x then unitAt y j else 0)

theorem counts_remove (h : 0 < M x y) (v : V) :
    outCount (removeOne M x y) v + unitAt x v = outCount M v ∧
    inCount (removeOne M x y) v + unitAt y v = inCount M v := by
  have e (i j : V) : removeOne M x y i j + (if i = x then unitAt y j else 0) = M i j := by
    unfold removeOne unitAt
    split_ifs with a b
    · subst i j; omega
    all_goals simp
  have r := sum_congr (s₁ := univ) rfl (fun j _ => e v j)
  have c := sum_congr (s₁ := univ) rfl (fun i _ => e i v)
  rw [sum_add_distrib] at r
  rw [sum_add_distrib] at c
  have one : (∑ j, if v = x then unitAt y j else 0) = unitAt x v := by
    by_cases b : v = x <;> simp [b, unitAt]
  rw [one] at r
  simp only [sum_ite_eq', mem_univ, ite_true] at c
  exact ⟨r, c⟩

/-- The balance inequalities suffice, including when the proposed moves contain cycles. -/
theorem Plan.solves (h : Plan G C D M) : Solves G C D := by
  induction n : mass C using Nat.strong_induction_on generalizing C M with
  | h n ih =>
    by_cases f : D ≤ C
    · exact .done f
    obtain ⟨x, y, pay, pos, adj⟩ := h.payable f
    let A := fun i => C i - twice (unitAt x) i
    have e : C = A + twice (unitAt x) := by
      ext i
      by_cases b : i = x
      · subst i; simp [A]; omega
      simp [A, unitAt, b]
    have next : Plan G (A + unitAt y) D (removeOne M x y) := by
      constructor
      · intro i j p
        apply h.edge
        unfold removeOne at p
        omega
      intro i
      obtain ⟨r, c⟩ := counts_remove pos i
      have b := h.balance i
      rw [congrFun e i] at b
      simp only [Pi.add_apply, twice_apply] at b ⊢
      omega
    have m : mass (twice (unitAt x)) = 2 := by simp [mass, unitAt, mul_ite]
    rw [e, mass_add, m] at n
    rw [e]
    exact .step adj (ih _ (by rw [mass_add, mass_unit]; omega) next rfl)

end
end StrongTarget
