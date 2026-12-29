import StarExtraMax
import StarExtraCode
import SuffixBounds

/-!
# Matching lower bounds at two splitting levels

Restrict b+1 coordinates to the product alphabet, or place a code on
a+1 marked coordinates with one private symbol at each. The code uses
the polynomial construction of SuffixBounds.lean.
-/

namespace Stars.Extras
open Finset

variable {r n a b L : ℕ} {d : ℕ → ℕ}

theorem alphabet_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) :
    n^(r-b-1) * (d a * d b)^(b+1) ≤ relationMaximum r n d := by
  obtain ⟨lo,_,split⟩ := (active a).mp (by simp)
  have br := ((active b).mp (by simp)).2.1
  have low := marked_lower pos ab lo br split fit (p := b+1) (by omega) br
    univ (by omega)
  rwa [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.sub_sub] at low

/-- If one code symbol encodes the second degree up to a factor L,
the loss is at most L to the dimension of the code. -/
theorem code_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) (lp : 1 ≤ L)
    {K : Type*} [Fintype K] (room : Fintype.card K ≤ d b)
    (scale : d b ≤ L * Fintype.card K)
    (C : Finset (Fin (a+1) → K)) (code : Determines C (a+1-(b-a)))
    (size : C.card = (Fintype.card K)^(a+1-(b-a))) :
    target r n a b (d a) (d b) ≤ L^(a+1-(b-a)) * relationMaximum r n d := by
  obtain ⟨lo,_,split⟩ := (active a).mp (by simp)
  have br := ((active b).mp (by simp)).2.1
  have space : Fintype.card (K × Fin (d a)) ≤ Fintype.card (Fin (d a * d b)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left _ room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le space
  obtain ⟨R, count, cheap⟩ := tagged_relation C code e
  have lower := marked_lower pos ab lo br split fit (p := a+1) (by omega) (by omega)
    R (fun _ => cheap)
  rw [count, size, ← Nat.sub_sub] at lower
  apply max_le
  · exact (alphabet_lower pos ab active fit).trans (Nat.le_mul_of_pos_left _
      (pow_pos (show 0 < L from lp) _))
  apply le_trans _ (Nat.mul_le_mul_left _ lower)
  let k := a+1-(b-a)
  let t := min (a+1) (b-a)
  have dim : a+1-t = k := by unfold k t; omega
  have add : k+t = a+1 := by unfold k t; omega
  change n^(r-a-1) * (d a*d b)^(a+1-t) * d a^t ≤ _
  rw [dim, mul_pow]
  calc
    _ = n^(r-a-1) * (d b^k * d a^(a+1)) := by
      rw [← add, pow_add]
      ring
    _ ≤ n^(r-a-1) * ((L*Fintype.card K)^k * d a^(a+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale k))
    _ = _ := by rw [mul_pow]; unfold k; ring

/-- A field with at least a+1 evaluation points yields the scaled lower bound. -/
theorem field_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) (lp : 1 ≤ L)
    (K : Type*) [Field K] [Fintype K] (enough : a+1 ≤ Fintype.card K)
    (room : Fintype.card K ≤ d b) (scale : d b ≤ L * Fintype.card K) :
    target r n a b (d a) (d b) ≤ L^(a+1-(b-a)) * relationMaximum r n d := by
  obtain ⟨C,size,code⟩ := polynomial_code (B := K) (a+1-(b-a)) (Nat.sub_le _ _) enough
  exact code_lower pos ab active fit lp room scale C code size

end Stars.Extras
