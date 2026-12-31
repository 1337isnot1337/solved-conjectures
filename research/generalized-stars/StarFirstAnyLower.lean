import StarFirstAnyValue
import StarFirstAnyOdd
import StarFirstLower
import StarExtraLower
import StarFourTransferUpper
import SuffixSmallerBoundsLower

/-!
# The first split and one later split

Use the full product on at most b+1 positions, two marked positions
with a shared label, a suffix at b, and the paired construction in the
odd middle case. The first term is a suffix at 1 when r = b+1.
-/

namespace Stars.FirstAny
open Finset

def markedPair (r n b A B : ℕ) : ℕ :=
  if b = 2 then n^(r-2) * A * (A*B) else n^(r-2) * A^2

def paired (n b c A B : ℕ) : ℕ :=
  if c = b ∧ Odd b then n^b * (A*B) * B^(b-1) else 0

def prefixValue (r n b A B : ℕ) : ℕ :=
  let s := min (b+1) (r-1)
  n^(r-s) * (A*B)^s

def formula (r n b c A B : ℕ) : ℕ :=
  max (max (prefixValue r n b A B) (markedPair r n b A B))
    (max (n^b * B^c) (paired n b c A B))

variable {r n b c : ℕ} {d : ℕ → ℕ}

theorem pair_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    markedPair r n b (d 1) (d b) ≤ relationMaximum r n d := by
  obtain ⟨lo,hi,split⟩ := (active 1).mp (by simp)
  have br := ((active b).mp (by simp)).2.1
  have pd := (FourTail.two_products pos ab active).1
  have lower := (relationMaximum_isGreatest r n d ⟨1,mem_Ico.mpr ⟨lo,hi⟩,split⟩).2
    (first_marked_lower (k := 2) le_rfl (by omega) split pos (pd.le.trans fit))
  have first : blockProduct d 1 2 = d 1 := by
    rw [blockProduct, Nat.Ico_succ_singleton, prod_singleton]
  have next : blockProduct d 1 (2+1) = d 1 * d 2 :=
    (prod_Ico_succ_top (by decide : 1 ≤ 2) d).trans (congrArg (· * d 2) first)
  rw [markedTerm,first,next,show 2-1 = 1 by decide,pow_one] at lower
  by_cases eq : b = 2
  · simpa [markedPair,eq] using lower
  have alone : d 2 = 1 := by
    have p := pos 2 (mem_Ico.mpr (by omega))
    by_contra ne
    have hit := (active 2).mpr ⟨by omega, by omega, by omega⟩
    simp [Ne.symm eq] at hit
  simpa [markedPair,eq,alone,pow_two,mul_assoc] using lower

theorem paired_lower (size : r = b+c) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    paired n b c (d 1) (d b) ≤ relationMaximum r n d := by
  unfold paired
  split_ifs with ok
  · obtain ⟨eq,odd⟩ := ok
    subst c
    obtain ⟨lo,hi,split⟩ := (active 1).mp (by simp)
    have low : 3 ≤ b := by obtain ⟨k,hk⟩ := odd; omega
    exact (relationMaximum_isGreatest r n d ⟨1,mem_Ico.mpr ⟨lo,hi⟩,split⟩).2
      (odd_lower size low odd pos active fit)
  exact Nat.zero_le _

theorem prefix_lower (size : r = b+c) (two : 2 ≤ c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    prefixValue r n b (d 1) (d b) ≤ relationMaximum r n d := by
  simpa only [prefixValue,min_eq_left (show b+1 ≤ r-1 by omega),Nat.sub_sub] using
    Extras.alphabet_lower pos ab active fit

end Stars.FirstAny
