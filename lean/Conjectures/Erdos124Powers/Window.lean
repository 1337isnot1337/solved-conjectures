import Conjectures.Erdos124Powers.Covering
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finding shifts in a prescribed window (`window.md`, estimate (3))

`exists_dense_shift` is the finite combinatorial core of the window theorem: if all of the
first `n` labels are below `x`, `x (1-ε)^K < 1` and `u + K x ≤ S_n`, then some integer `y` in
the window `[u, u + x)` satisfies `|P_n ∩ [y, y+x)| ≥ (1-ε) |P_n ∩ [0, x)|`.

The proof is the greedy deletion of whole witnesses followed by averaging, as written.
-/

namespace Erdos124Powers

open Finset

/-- Number of subset sums of the index set `R` in the window `[u, u + x)`. -/
def winCount (a : ℕ → ℕ) (R : Finset ℕ) (u x : ℕ) : ℕ :=
  ((idxSums a R).filter fun y => u ≤ y ∧ y < u + x).card

lemma winCount_le (a : ℕ → ℕ) (R : Finset ℕ) (u x : ℕ) : winCount a R u x ≤ x := by
  unfold winCount
  calc _ ≤ (Ico u (u + x)).card :=
        card_le_card (by intro y hy; simp only [mem_filter] at hy; simp; omega)
    _ = x := by simp

/-- With labels below `x` and total at least `u`, some subset sum lies in `[u, u + x)`. -/
lemma exists_sum_in_window (a : ℕ → ℕ) (x u : ℕ) (hx0 : 0 < x) :
    ∀ R : Finset ℕ, (∀ i ∈ R, a i < x) → u ≤ ∑ i ∈ R, a i →
      ∃ J ⊆ R, u ≤ ∑ i ∈ J, a i ∧ ∑ i ∈ J, a i < u + x := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ h
    exact ⟨∅, subset_refl _, by simpa using h, by simp; omega⟩
  | insert i R hi ih =>
    intro hx hu
    by_cases h : u ≤ ∑ j ∈ R, a j
    · obtain ⟨J, hJ, h1, h2⟩ := ih (fun j hj => hx j (mem_insert_of_mem hj)) h
      exact ⟨J, hJ.trans (subset_insert _ _), h1, h2⟩
    · refine ⟨insert i R, subset_refl _, hu, ?_⟩
      rw [sum_insert hi] at hu ⊢
      have := hx i (mem_insert_self _ _)
      omega

lemma winCount_pos (a : ℕ → ℕ) (R : Finset ℕ) (u x : ℕ) (hx0 : 0 < x)
    (hR : ∀ i ∈ R, a i < x) (hu : u ≤ ∑ i ∈ R, a i) : 0 < winCount a R u x := by
  obtain ⟨J, hJ, h1, h2⟩ := exists_sum_in_window a x u hx0 R hR hu
  exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_idxSums.2 ⟨J, hJ, rfl⟩, h1, h2⟩⟩

lemma sum_le_sdiff_add (a : ℕ → ℕ) (R I : Finset ℕ) :
    ∑ i ∈ R, a i ≤ ∑ i ∈ R \ I, a i + ∑ i ∈ I, a i := by
  rw [← sum_union sdiff_disjoint]
  exact sum_le_sum_of_subset (fun i hi => by by_cases h : i ∈ I <;> simp [h, hi])

/-- **Estimate (3) of the window theorem.** -/
theorem exists_dense_shift (a : ℕ → ℕ) (n x : ℕ) (hx0 : 0 < x) (hx : ∀ i < n, a i < x)
    (ε : ℝ) (hε1 : ε < 1) (K : ℕ) (hK : (x : ℝ) * (1 - ε) ^ K < 1)
    (u : ℕ) (hu : u + K * x ≤ S a n) :
    ∃ y, u ≤ y ∧ y < u + x ∧
      (1 - ε) * (((prefixSums a n).filter (· < x)).card : ℝ) ≤
        (((prefixSums a n).filter fun m => y ≤ m ∧ m < y + x).card : ℝ) := by
  set V := (prefixSums a n).filter (· < x) with hVdef
  have hw : ∀ v, ∃ I : Finset ℕ, v ∈ V → I ⊆ range n ∧ ∑ i ∈ I, a i = v := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨I, hI, hs⟩ := mem_idxSums.1 (mem_filter.1 hv).1
      exact ⟨I, fun _ => ⟨hI, hs⟩⟩
    · exact ⟨∅, fun h => absurd h hv⟩
  choose I hI using hw
  have hRx : ∀ R ⊆ range n, ∀ i ∈ R, a i < x := fun R hR i hi => hx i (by simpa using hR hi)
  have h1ε : 0 ≤ 1 - ε := by linarith
  -- the greedy deletion, tracked for `j ≤ K` steps
  have key : ∀ j ≤ K, (∃ R ⊆ range n, 0 < winCount a R u x ∧
        ∀ v ∈ V, (1 - ε) * (winCount a R u x : ℝ) < winCount a (R \ I v) u x) ∨
      ∃ R ⊆ range n, S a n ≤ ∑ i ∈ R, a i + j * x ∧
        (winCount a R u x : ℝ) ≤ x * (1 - ε) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      right
      refine ⟨range n, subset_refl _, by simp [S], ?_⟩
      simpa using (show (winCount a (range n) u x : ℝ) ≤ x by
        exact_mod_cast winCount_le a _ u x)
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h | ⟨R, hR, hwt, hc⟩
      · exact Or.inl h
      have hjx : j * x + x ≤ K * x := by
        have := Nat.mul_le_mul_right x hj
        rwa [Nat.succ_mul] at this
      have hsumR : u ≤ ∑ i ∈ R, a i := by omega
      have hpos := winCount_pos a R u x hx0 (hRx R hR) hsumR
      by_cases hg : ∀ v ∈ V, (1 - ε) * (winCount a R u x : ℝ) < winCount a (R \ I v) u x
      · exact Or.inl ⟨R, hR, hpos, hg⟩
      · right
        push Not at hg
        obtain ⟨v, hv, hle⟩ := hg
        have hvx : v < x := (mem_filter.1 hv).2
        refine ⟨R \ I v, sdiff_subset.trans hR, ?_, ?_⟩
        · have h1 := sum_le_sdiff_add a R (I v)
          rw [(hI v hv).2] at h1
          rw [Nat.succ_mul]
          omega
        · calc (winCount a (R \ I v) u x : ℝ) ≤ (1 - ε) * winCount a R u x := hle
            _ ≤ (1 - ε) * (x * (1 - ε) ^ j) := mul_le_mul_of_nonneg_left hc h1ε
            _ = x * (1 - ε) ^ (j + 1) := by ring
  obtain ⟨R, hR, hpos, hgood⟩ : ∃ R ⊆ range n, 0 < winCount a R u x ∧
      ∀ v ∈ V, (1 - ε) * (winCount a R u x : ℝ) < winCount a (R \ I v) u x := by
    rcases key K le_rfl with h | ⟨R, hR, hwt, hc⟩
    · exact h
    exfalso
    have hpos := winCount_pos a R u x hx0 (hRx R hR) (by omega)
    have : (1 : ℝ) ≤ winCount a R u x := by exact_mod_cast hpos
    linarith
  -- averaging over the window
  set Y := (idxSums a R).filter fun y => u ≤ y ∧ y < u + x with hYdef
  have hYne : Y.Nonempty := card_pos.1 hpos
  have hdouble : ∑ y ∈ Y, ((V.filter fun v => y ∈ idxSums a (R \ I v)).card : ℝ) =
      ∑ v ∈ V, (winCount a (R \ I v) u x : ℝ) := by
    have : ∑ y ∈ Y, (V.filter fun v => y ∈ idxSums a (R \ I v)).card =
        ∑ v ∈ V, winCount a (R \ I v) u x := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, winCount]
      congr 1
      ext y
      simp only [hYdef, mem_filter]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨idxSums_mono sdiff_subset h', h⟩, h'⟩
    exact_mod_cast this
  have hle : ∑ _y ∈ Y, (1 - ε) * (V.card : ℝ) ≤
      ∑ y ∈ Y, ((V.filter fun v => y ∈ idxSums a (R \ I v)).card : ℝ) := by
    rw [hdouble, sum_const, nsmul_eq_mul]
    calc (Y.card : ℝ) * ((1 - ε) * V.card) = ∑ _v ∈ V, (1 - ε) * (winCount a R u x : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; simp only [hYdef, winCount]; ring
      _ ≤ _ := sum_le_sum fun v hv => (hgood v hv).le
  obtain ⟨y, hyY, hy⟩ := exists_le_of_sum_le hYne hle
  have hyW := (mem_filter.1 hyY).2
  refine ⟨y, hyW.1, hyW.2, hy.trans ?_⟩
  -- inject the successful witnesses into `P_n ∩ [y, y + x)`
  have hinj : (V.filter fun v => y ∈ idxSums a (R \ I v)).card ≤
      ((prefixSums a n).filter fun m => y ≤ m ∧ m < y + x).card := by
    refine card_le_card_of_injOn (fun v => y + v) ?_ ?_
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      obtain ⟨hvV, hyv⟩ := hv
      have hvx : v < x := (mem_filter.1 hvV).2
      obtain ⟨J, hJ, rfl⟩ := mem_idxSums.1 hyv
      have hdisj : Disjoint J (I v) := by
        rw [disjoint_left]; intro i hi hi'; exact (mem_sdiff.1 (hJ hi)).2 hi'
      simp only [coe_filter, Set.mem_ofPred_eq]
      refine ⟨mem_idxSums.2 ⟨J ∪ I v, union_subset ((hJ.trans sdiff_subset).trans hR)
        (hI v hvV).1, ?_⟩, by omega, by omega⟩
      rw [sum_union hdisj, (hI v hvV).2]
    · intro v₁ _ v₂ _ h
      simpa using h
  exact_mod_cast hinj

end Erdos124Powers
