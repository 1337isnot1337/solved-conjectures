import Conjectures.OneIntersectionCocliques.Fano

/-!
# Maximum families with no intersection of size one

Let `k ≥ 4` and `n = k² - k + 1`. In the graph on the `k`-subsets of an `n`-set in which two sets
are adjacent when they have exactly one common element, the largest cocliques have
`C(n-2, k-2) = C(n, k) / n` members, they are exactly the 2-stars, and the chromatic number is at
least `n + 1`. This is Conjecture 6.1 of Aljohani, Bamberg and Cameron, without assuming that
`k - 1` is the order of a projective plane.

The proof has no unproved hypothesis. The ratio bound and its equality case are in `Scheme`. The
module `Cube` replaces the use of Wilson's theorem on 2-intersecting families in the written proof
by a direct exchange argument. The excluded case `k = 3`, `n = 7` is classified in
`isMaximumIndepSet_seven_three_iff`.
-/

namespace OneIntersectionCocliques

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Main theorem.** Let `k ≥ 4` and let `α` have `n = k² - k + 1` elements. The largest
cocliques of the one-intersection graph on the `k`-subsets of `α` have size
`C(n-2, k-2) = C(n, k) / n`, they are exactly the 2-stars, and the chromatic number is at least
`n + 1`. -/
theorem one_intersection_cocliques {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1) :
    (oneGraph α k).indepNum = (Fintype.card α - 2).choose (k - 2) ∧
    Fintype.card α * (Fintype.card α - 2).choose (k - 2) = (Fintype.card α).choose k ∧
    (∀ I : Finset (KSet α k), (oneGraph α k).IsMaximumIndepSet I ↔
      ∃ a b : α, a ≠ b ∧ I = twoStar k a b) ∧
    ((Fintype.card α + 1 : ℕ) : ℕ∞) ≤ (oneGraph α k).chromaticNumber := by
  refine ⟨indepNum_eq (by omega) hn, by rw [hn]; exact card_mul_choose (by omega),
    isMaximumIndepSet_iff hk hn, ?_⟩
  by_contra h
  rw [not_le] at h
  have h1 : (oneGraph α k).chromaticNumber ≤ ((Fintype.card α : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one] at h
    exact Order.le_of_lt_add_one h
  rw [SimpleGraph.chromaticNumber_le_iff_colorable, hn] at h1
  exact not_colorable hk hn h1

/-- Conjecture 6.1 of Aljohani, Bamberg and Cameron, for every integer `q ≥ 3`: a coclique of
largest size in the graph on the `(q+1)`-subsets of a set of `q² + q + 1` points is a 2-star, and
the chromatic number is larger than `q² + q + 1`. -/
theorem aljohani_bamberg_cameron {q : ℕ} (hq : 2 < q) :
    (∀ I : Finset (KSet (Fin (q ^ 2 + q + 1)) (q + 1)),
      (oneGraph (Fin (q ^ 2 + q + 1)) (q + 1)).IsMaximumIndepSet I →
        ∃ a b, a ≠ b ∧ I = twoStar (q + 1) a b) ∧
    ((q ^ 2 + q + 1 : ℕ) : ℕ∞) < (oneGraph (Fin (q ^ 2 + q + 1)) (q + 1)).chromaticNumber := by
  have e : Fintype.card (Fin (q ^ 2 + q + 1)) = (q + 1) ^ 2 - (q + 1) + 1 := by
    have : (q + 1) ^ 2 = q ^ 2 + q + (q + 1) := by ring
    rw [Fintype.card_fin]
    omega
  obtain ⟨_, _, h3, h4⟩ := one_intersection_cocliques (by omega) e
  refine ⟨fun I hI => (h3 I).1 hI, lt_of_lt_of_le ?_ h4⟩
  rw [Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self _

open Finset
open scoped InnerProductSpace

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On the orthogonal complement of `U j` in `U (j+1)`, the `(j+1)`-st common eigenspace of the
Johnson scheme, the adjacency operator is the scalar `eig q (j+1)`. -/
theorem adjOp_eigenspace (q : ℕ) (hn : Fintype.card α = q ^ 2 + q + 1) (j : ℕ) (hj : j < q + 1)
    {v : Fun α (q + 1)} (hv : v ∈ U α (q + 1) (j + 1)) (ho : v ∈ (U α (q + 1) j)ᗮ) :
    adjOp α (q + 1) v = eig q (j + 1) • v := by
  have hinv : ∀ z ∈ U α (q + 1) j, adjOp α (q + 1) z ∈ U α (q + 1) j := by
    intro z hz
    cases j with
    | zero => rw [adjOp_zero q hn z hz]; exact Submodule.smul_mem _ _ hz
    | succ i =>
      have h1 := U_step (α := α) (q + 1) i (by omega) (adjOp_step q hn i (by omega) z hz)
      simpa using Submodule.add_mem _ h1 (Submodule.smul_mem _ (eig q (i + 1)) hz)
  have h1 := adjOp_step q hn j hj v hv
  have h2 : adjOp α (q + 1) v - eig q (j + 1) • v ∈ (U α (q + 1) j)ᗮ := by
    apply Submodule.sub_mem _ _ (Submodule.smul_mem _ _ ho)
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← adjOp_symmetric (q + 1) z v]
    exact (Submodule.mem_orthogonal _ _).1 ho _ (hinv z hz)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 _ h1))

/-- Cameron's Problem 17: any two members of a largest coclique have at least two common points. -/
theorem two_le_card_inter {k : ℕ} (hk : 4 ≤ k) (hn : Fintype.card α = k ^ 2 - k + 1)
    {I : Finset (KSet α k)} (hI : (oneGraph α k).IsIndepSet (I : Set (KSet α k)))
    (hc : I.card * Fintype.card α = (Fintype.card α).choose k) {K L : KSet α k}
    (hK : K ∈ I) (hL : L ∈ I) : 2 ≤ (K.1 ∩ L.1).card := by
  have h1 := card_mul_choose (k := k) (by omega)
  rw [← hn] at h1
  have h2 : I.card = (Fintype.card α - 2).choose (k - 2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card α by omega)
    rw [h1, mul_comm, hc]
  obtain ⟨a, b, hab, rfl⟩ := eq_twoStar_of_card_eq hk hn hI h2
  rw [mem_twoStar] at hK hL
  rw [← card_pair hab]
  apply card_le_card
  intro x hx
  rw [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [hK, hL]

end OneIntersectionCocliques
