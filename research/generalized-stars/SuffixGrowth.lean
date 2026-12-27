import SuffixObstruction

/-!
# A degree condition making the first splitting level decisive

For consecutive active levels i and j write g = j - i, Q = D(i,r).
Under n^g ≤ d i * Q^g, both the next suffix volume and the power
alternative at i are bounded by n^i Q^(r-i). All comparisons are in ℕ.
-/

namespace Stars
open Finset

private theorem next_volume {n r i j Q T D : ℕ} (ij : i < j) (jr : j < r)
    (link : Q = D * T) (growth : n ^ (j - i) ≤ D * Q ^ (j - i)) :
    n ^ j * T ^ (r - j) ≤ n ^ i * Q ^ (r - i) := by
  have aux : D * T ^ (r - j) ≤ Q ^ (r - j) := by
    rw [link, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  calc
    _ = n ^ i * n ^ (j - i) * T ^ (r - j) := by
      rw [← pow_add, Nat.add_sub_cancel' ij.le]
    _ ≤ n ^ i * (D * Q ^ (j - i)) * T ^ (r - j) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ growth)
    _ = n ^ i * Q ^ (j - i) * (D * T ^ (r - j)) := by ac_rfl
    _ ≤ n ^ i * Q ^ (j - i) * Q ^ (r - j) := Nat.mul_le_mul_left _ aux
    _ = _ := by rw [mul_assoc, ← pow_add, show (j - i) + (r - j) = r - i by omega]

private theorem power_volume {M n r i g Q D : ℕ} (ir : i < r) (hg : g ≠ 0)
    (hd : 0 < D) (growth : n ^ g ≤ D * Q ^ g)
    (bound : M ^ g * D ^ (r - i - 1) ≤ (n ^ (r - 1) * Q) ^ g) :
    M ≤ n ^ i * Q ^ (r - i) := by
  let h := r - i - 1
  have p : (n ^ h) ^ g ≤ D ^ h * (Q ^ h) ^ g := by
    have aux := Nat.pow_le_pow_left growth h
    rw [mul_pow, ← pow_mul, ← pow_mul Q, Nat.mul_comm g h, pow_mul, pow_mul] at aux
    exact aux
  have upper : M ^ g ≤ (n ^ i * Q ^ (r - i)) ^ g := by
    refine Nat.le_of_mul_le_mul_right (bound.trans ?_) (Nat.pow_pos hd)
    rw [show r - 1 = i + h by omega, show r - i = h + 1 by omega,
      Nat.add_sub_cancel, pow_add, pow_succ Q, mul_assoc, mul_pow, mul_pow, mul_pow, mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)).trans_eq (by
      simp only [mul_left_comm, mul_comm])
  exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_left hlt hg).not_ge upper

private theorem head_dominates (f : ℕ → ℕ) (a : ℕ) (L : List ℕ)
    (step : ∀ i j, List.IsInfix [i,j] (a :: L) → f j ≤ f i) :
    ∀ i ∈ a :: L, f i ≤ f a := by
  induction L generalizing a with
  | nil => simp
  | cons b t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact le_rfl
    · exact (ih b (fun u v adj => step u v (List.infix_cons adj)) i mem).trans
        (step a b ⟨[], t, rfl⟩)

/-- Under the degree inequalities in suffix-entropy.md every obstructing
relation has size at most the first suffix volume. The hypotheses use
integer products and powers, and include the case of one active level. -/
theorem first_suffix_bound {V A : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq A] [Fintype A] (R : Finset (V → A)) (r n : ℕ) (d : ℕ → ℕ)
    (a : ℕ) (tail : List ℕ) (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r - a ≤ a + 1)
    (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      n ^ (j - i) ≤ d i * blockProduct d i r ^ (j - i)) (obs : Obstructing R d) :
    R.card ≤ n ^ a * blockProduct d a r ^ (r - a) := by
  have inc (i j : ℕ) (adj : List.IsInfix [i,j] (a :: tail)) : i < j :=
    (List.pairwise_cons.mp (sorted.sublist adj.sublist)).1 j (by simp)
  have dom := head_dominates (fun i => n ^ i * blockProduct d i r ^ (r - i)) a tail
    (fun i j adj => next_volume (inc i j adj) ((active j).mp (adj.subset (by simp))).2.1
      (adjacent_product pos sorted active adj) (growth i j adj))
  rcases obstruction_bound R r n d a tail hr size pos sorted active small obs with
    init | ⟨i, hi, bound⟩ | ⟨i, j, adj, bound⟩
  · have ha := ((active a).mp (by simp)).2.1
    rwa [min_eq_right late, show r - (r - a) = a by omega] at init
  · exact bound.trans (dom i hi)
  · have hi : i ∈ a :: tail := adj.subset (by simp)
    obtain ⟨_, ir, di⟩ := (active i).mp hi
    exact (power_volume ir (Nat.sub_ne_zero_of_lt (inc i j adj))
      (Nat.zero_lt_of_lt di) (growth i j adj) bound).trans (dom i hi)

end Stars
