import StarTransfer
import SuffixGrowth
import StarConstruct

/-! # Two-sided bounds for the generalized-star extremal number

Both statements quantify over uniform families of subsets of a finite
vertex set. Neither takes a relation reduction as a hypothesis.
-/

namespace Stars
open Finset

theorem direct_upper {r n : ℕ} {A : Type*} [DecidableEq A] [Fintype A]
    (E : Finset (Finset A)) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (size : Fintype.card A ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r - a ≤ a + 1)
    (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      n ^ (j - i) ≤ d i * blockProduct d i r ^ (j - i))
    (uniform : Uniform E r) (free : ¬ HasStar E r d) :
    E.card ≤ upperFactor r * (n^a * blockProduct d a r^(r-a)) := by
  rcases E.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨S, bad, many⟩ := extract_relation E d (by
    have first := (active a).mp List.mem_cons_self
    omega) pos uniform free ne
  exact many.trans (Nat.mul_le_mul_left _ (first_suffix_bound S r n d a tail
    (Fintype.card_fin r) size pos sorted active small late growth bad))

theorem direct_bounds (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r - a ≤ a + 1)
    (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      n ^ (j - i) ≤ d i * blockProduct d i r ^ (j - i)) :
    (∀ E : Finset (Finset (Fin n)), Uniform E r → ¬ HasStar E r d →
      E.card ≤ upperFactor r * (n^a * blockProduct d a r^(r-a))) ∧
    (∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      n^a * blockProduct d a r^(r-a) ≤ (2*r)^r * r.choose a * E.card) := by
  obtain ⟨lo, hi, split⟩ := (active a).mp List.mem_cons_self
  have many : 1 < blockProduct d a r := by
    have bound : d a ≤ d a * blockProduct d (a+1) r :=
      Nat.le_mul_of_pos_right _ (blockProduct_pos pos (by omega) le_rfl)
    apply split.trans_le
    apply bound.trans_eq
    unfold blockProduct
    rw [← prod_Ico_consecutive d (Nat.le_succ a) hi]
    simp
  obtain ⟨E, uniform, free, volume⟩ := direct_lower d lo hi many pos room
  have minBound : blockProduct d a r ≤ min n (continuationSize d a r) :=
    le_min small ((Nat.le_add_left _ _).trans (continuation_lower lo hi pos))
  exact ⟨fun E => direct_upper E d a tail (Fintype.card_fin n).le pos sorted active small late growth,
    E, uniform, free, (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left minBound _)).trans volume⟩

end Stars

/-! # Direct upper bound for arbitrary active levels -/

namespace Stars
open Finset

/-- The initial, suffix and adjacent-gap alternatives for star-free uniform
families. They apply to early and late first splits alike, with no
additional growth condition between consecutive active levels. -/
theorem direct_any {A : Type*} [DecidableEq A] [Fintype A]
    (E : Finset (Finset A)) (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (size : Fintype.card A ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (uniform : Uniform E r) (free : ¬ HasStar E r d) :
    let p := min (a + 1) (r - a)
    E.card ≤ upperFactor r * (n ^ (r - p) * blockProduct d a r ^ p) ∨
    (∃ i ∈ a :: tail, E.card ≤ upperFactor r * (n ^ i * blockProduct d i r ^ (r - i))) ∨
    ∃ i j, List.IsInfix [i,j] (a :: tail) ∧
      E.card ^ (j - i) * d i ^ (r - i - 1) ≤
        (upperFactor r * n ^ (r - 1) * blockProduct d i r) ^ (j - i) := by
  rcases E.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨S,bad,many⟩ := extract_relation E d (by
    have first := (active a).mp List.mem_cons_self
    omega) pos uniform free ne
  rcases obstruction_bound S r n d a tail (Fintype.card_fin r) size pos sorted active
    small bad with init | ⟨i,hi,vol⟩ | ⟨i,j,adj,power⟩
  · exact .inl (many.trans (Nat.mul_le_mul_left _ init))
  · exact .inr (.inl ⟨i,hi,many.trans (Nat.mul_le_mul_left _ vol)⟩)
  refine .inr (.inr ⟨i,j,adj,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left many (j-i))).trans ?_⟩)
  rw [mul_pow, Nat.mul_assoc, Nat.mul_assoc (upperFactor r), mul_pow (upperFactor r)]
  exact Nat.mul_le_mul_left _ power

end Stars
