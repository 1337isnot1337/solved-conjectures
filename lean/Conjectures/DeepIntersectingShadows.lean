import Conjectures.DeepIntersectingShadows.LiWu

/-!
# Two signed levels in the intersecting shadow problem

For `n = 2 r + t + 1`, `scores n r k` is the set of the differences between the size of an
intersecting family of `(r + 1)`-sets on `n` points and the number of `(r + 1 - k)`-sets contained in
its members, and `g n r k` is the largest one. The number `c t r k i` is the difference for the
family of all `(r + 1)`-sets with at most `i` points in a marked set of size `t + 2 i`.

* `theorem_one`: the full stars are the only optimal families when `2 r ≤ (t - 1) (k - 1)`.
* `theorem_two`: the general bounds, with `g_eq_of_unimodal` for a unimodal sequence of candidates.
* `theorem_three`: the value `c t r k I` with `I = ⌊(t - 1) (k - 1) / 2⌋` and all optimal families,
  for fixed `t`, `k` and all large `r`.
* `theorem_four`: the exact value for `k = 2` and `r ≥ 4 (t - 1)`, with the transfer lemma
  `qLe_transfer`.
* `li_wu`: the reduction of Li and Wu from families without long chains to the shadow problem.
* `odd_order_maximum`: for fixed `t`, `k` and all large `n` with `n + t` odd, the largest size of a
  `t`-intersecting family without chains of `k + 1` sets, with a family that attains it.

No published theorem is assumed. The proofs of the reduction of Li and Wu and of the theorem of Lehman
and Ron on disjoint chains are part of this development.
-/

open Finset

namespace DeepIntersectingShadows

/-- **The maximum for large odd `n + t`.** Fix `t ≥ 1` and `k ≥ 1`, and put
`I = (t - 1) (k - 1) / 2`, rounded down. For all large `n = 2 r + t + 1`, the largest size of a
`t`-intersecting `k`-Sperner family on `n` points is the sum of the binomial coefficients on the
levels `r + t + 1, …, r + t + k` plus `c t r k I`. For every marked set `B` of size `t + 2 I`, the
family `family n r t k I B` attains it. -/
theorem odd_order_maximum (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r,
    n = 2 * r + t + 1 →
    IsGreatest (sizes n t k)
      (∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + c t r k ((t - 1) * (k - 1) / 2)) ∧
    ∀ B : Finset (Fin n), #B = t + 2 * ((t - 1) * (k - 1) / 2) →
      KSperner k (family n r t k ((t - 1) * (k - 1) / 2) B) ∧
      (∀ A ∈ family n r t k ((t - 1) * (k - 1) / 2) B,
        ∀ A' ∈ family n r t k ((t - 1) * (k - 1) / 2) B, t ≤ #(A ∩ A')) ∧
      (#(family n r t k ((t - 1) * (k - 1) / 2) B) : ℤ) =
        ∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + c t r k ((t - 1) * (k - 1) / 2) := by
  obtain ⟨n₀, h⟩ := large_order t k ht hk
  exact ⟨n₀ + 2 * ((t - 1) * (k - 1) / 2 + k) + t + 1, fun n hn r hr =>
    ⟨h n (by omega) r hr, fun B hB => family_spec hk (by omega) (by omega) hr hB⟩⟩

/-- In a family with at least two members it is enough to compare distinct members. -/
theorem inter_of_distinct {n t : ℕ} {F : Finset (Finset (Fin n))} (hF : 2 ≤ #F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → t ≤ #(A ∩ B)) : ∀ A ∈ F, ∀ B ∈ F, t ≤ #(A ∩ B) := by
  intro A hA B hB
  rcases eq_or_ne A B with rfl | hne
  · obtain ⟨C, hC, hCA⟩ := exists_mem_ne (by omega : 1 < #F) A
    exact (h A hA C hC hCA.symm).trans (card_le_card (by rw [inter_self]; exact inter_subset_left))
  · exact h A hA B hB hne

/-- For `t = k = 2`, so that `n = 2 r + 3`, every full star is optimal in the shadow problem when `r`
is `3` or `4`. -/
theorem fullStar_optimal {r : ℕ} (hr : r = 3 ∨ r = 4) (x : Fin (2 * r + 3)) :
    IsGreatest (scores (2 * r + 3) r 2) (score (r + 1 - 2) (fullStar (2 * r + 3) r x)) := by
  have h1 := isGreatest_g (2 * r + 3) r 2
  have h2 : c 2 r 2 r = score (r + 1 - 2) (fullStar (2 * r + 3) r x) := by
    rw [c_last (by omega) (by omega), score_fullStar (by omega) (by omega) x]; rfl
  rwa [g_two_two (by omega), ite_eq_left (by omega), h2] at h1

/-- For `t = k = 2`, so that `n = 2 r + 3`, the family of all `(r + 1)`-subsets of any set of
`2 r + 1` points is optimal in the shadow problem when `r ≥ 5`. -/
theorem clique_optimal {r : ℕ} (hr : 5 ≤ r) {S : Finset (Fin (2 * r + 3))} (hS : #S = 2 * r + 1) :
    IsGreatest (scores (2 * r + 3) r 2) (score (r + 1 - 2) (powersetCard (r + 1) S)) := by
  have h1 := isGreatest_g (2 * r + 3) r 2
  have h2 : #Sᶜ = 2 + 2 * 0 := by rw [card_compl, Fintype.card_fin, hS]; omega
  have h3 : few (2 * r + 3) r 0 Sᶜ = powersetCard (r + 1) S := by
    ext A
    rw [mem_few, mem_powersetCard, Nat.le_zero, card_eq_zero, ← disjoint_iff_inter_eq_empty,
      ← subset_compl_iff_disjoint_right, compl_compl, and_comm]
  rwa [g_two_two (by omega), ite_eq_right (by omega),
    ← score_few (i := 0) (by omega) (by omega) rfl h2, h3] at h1

/-- The candidate with index zero has the closed form in the conjecture of Balogh, Linz and Patkós. -/
theorem c_index_zero (t r k : ℕ) :
    c t r k 0 = ((2 * r + 1).choose r : ℤ) - (2 * r + 1).choose (r + k) := by
  have h1 : (((r + t : ℕ) : ℤ) - (t : ℕ)) = (r : ℕ) := by push_cast; ring
  have h2 : (((r + t : ℕ) : ℤ) + k - (t : ℕ)) = (r + k : ℕ) := by push_cast; ring
  simp only [c, mul_zero, add_zero, Icc_self, sum_singleton, Nat.choose_self, Nat.sub_zero, h1, h2,
    ch_natCast, Nat.cast_one, one_mul]

/-- When `(t - 1) (k - 1) ≥ 2`, the candidate with index zero is beaten at every large order, not
only at infinitely many. -/
theorem index_zero_lt {t k r : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) (h : 2 ≤ (t - 1) * (k - 1))
    (hr : (t - 1) * (k - 1) / 2 + k ≤ r) : c t r k 0 < c t r k ((t - 1) * (k - 1) / 2) := by
  obtain ⟨I, hI⟩ : ∃ I, I = (t - 1) * (k - 1) / 2 := ⟨_, rfl⟩
  rw [← hI] at hr ⊢
  have h3 : ∀ j ≤ I, c t r k 0 + j ≤ c t r k j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h4 := ih (by omega)
      have h5 : c t r k j < c t r k (j + 1) := c_lt (by omega) hk ht (by
        have : 2 * I ≤ (t - 1) * (k - 1) := by omega
        omega)
      push_cast; omega
  have := h3 I le_rfl
  omega

/-- The largest size is the same when only distinct members are compared. -/
theorem isGreatest_distinct {n t k : ℕ} (htn : t ≤ n) (hk : 1 ≤ k) {v : ℤ}
    (h : IsGreatest (sizes n t k) v) :
    IsGreatest {x : ℤ | ∃ F : Finset (Finset (Fin n)), KSperner k F ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → t ≤ #(A ∩ B)) ∧ (#F : ℤ) = x} v := by
  obtain ⟨⟨F, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨F, h1, fun A hA B hB _ => h2 A hA B hB, h3⟩, ?_⟩
  rintro x ⟨G, h5, h6, rfl⟩
  by_cases hG : 2 ≤ #G
  · exact h4 ⟨G, h5, inter_of_distinct hG h6, rfl⟩
  · have h7 : (1 : ℤ) ≤ v := h4 ⟨{univ}, fun C hC _ => (card_le_card hC).trans (by simpa using hk),
      fun A hA B hB => by
        rw [mem_singleton] at hA hB
        subst hA; subst hB
        simpa using htn, by simp⟩
    have : #G ≤ 1 := by omega
    exact le_trans (by exact_mod_cast this) h7

/-- For `t = k = 2` and `r = 3, 4` the full star beats the candidate with index zero. -/
theorem small_orders : c 2 3 2 0 < c 2 3 2 3 ∧ c 2 4 2 0 = 42 ∧ c 2 4 2 4 = 45 := by decide +kernel

end DeepIntersectingShadows
