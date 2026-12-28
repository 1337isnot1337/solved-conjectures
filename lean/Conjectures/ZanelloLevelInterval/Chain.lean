import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The numerical argument that fixes all dimensions

The step inequalities for the first derivatives and the common radicals, together with the
prescribed total dimensions, determine the dimensions for every subfamily.
-/

namespace ZanelloLevelInterval

variable {ι : Type*} [DecidableEq ι]

theorem le_of_insert_le {f : Finset ι → ℤ}
    (h : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s → f s ≤ f (insert i s)) {s u : Finset ι}
    (hs : s.Nonempty) (hu : s ⊆ u) : f s ≤ f u := by
  have : ∀ w : Finset ι, f s ≤ f (w ∪ s) := by
    intro w
    induction w using Finset.induction_on with
    | empty => simp
    | insert i w _ ih =>
      rw [Finset.insert_union]
      by_cases hi : i ∈ w ∪ s
      · rwa [Finset.insert_eq_of_mem hi]
      · exact ih.trans (h _ (hs.mono Finset.subset_union_right) i hi)
  have h1 := this u
  rwa [Finset.union_eq_left.2 hu] at h1

/-- Let `a s` and `n - κ s` be the dimensions of the first derivatives and of the support of a
subfamily `s` of `t` forms, all of rank `b`. If the totals are `p + t k` and `t p + k`, then `s` has
the corresponding values `p + |s| k` and `|s| p + k`. -/
theorem dimensions_of_steps [Fintype ι] [Nonempty ι] {a κ : Finset ι → ℕ} {N : ℕ → ℕ}
    {b n k p : ℕ} (hk : 0 < k)
    (hbase : ∀ i, a {i} = b ∧ b + κ {i} = n)
    (hstep : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s →
      κ s + a (insert i s) ≤ κ (insert i s) + b + a s)
    (hmon : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s → a s ≤ a (insert i s))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s →
      κ s ≤ κ (insert i s) + N (a (insert i s) - a s))
    (hNk : ∀ α, α < k → k * N α ≤ p * α) (ht : k * Fintype.card ι < k + p)
    (ha : a Finset.univ = p + Fintype.card ι * k)
    (hκ : Fintype.card ι * p + k + κ Finset.univ = n) :
    ∀ s : Finset ι, s.Nonempty → a s = p + s.card * k ∧ s.card * p + k + κ s = n := by
  classical
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  set δ : ℤ := (b : ℤ) - p - k with hδ
  let S : Finset ι → ℤ := fun s => (s.card + 1) * b - a s - (n - κ s)
  let E : Finset ι → ℤ := fun s => (s.card - 1) * k - a s + b
  have hS1 : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s → S s ≤ S (insert i s) := by
    intro s hs i hi
    have := hstep s hs i hi
    simp only [S, Finset.card_insert_of_notMem hi]
    push_cast
    zify at this
    linarith
  have hS2 : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s → E s < E (insert i s) →
      k * S s + k * δ + (k + p) * (E (insert i s) - E s) ≤ k * S (insert i s) := by
    intro s hs i hi hE
    have h1 := hN s hs i hi
    have h2 := hmon s hs i hi
    obtain ⟨α, hα⟩ := Nat.exists_eq_add_of_le h2
    rw [hα, Nat.add_sub_cancel_left] at h1
    simp only [E, Finset.card_insert_of_notMem hi, hα] at hE
    have h3 : α < k := by
      push_cast at hE
      have : (α : ℤ) < k := by linarith
      exact_mod_cast this
    have h4 := hNk α h3
    simp only [S, E, Finset.card_insert_of_notMem hi, hα, hδ]
    push_cast
    zify at h1 h4
    have h5 : (k : ℤ) * κ s ≤ k * (κ (insert i s) + N α) :=
      mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
    linarith
  have hS0 : ∀ i, S {i} = 0 := by
    intro i
    obtain ⟨h1, h2⟩ := hbase i
    simp only [S, Finset.card_singleton, h1]
    zify at h2
    push_cast
    linarith
  have hE0 : ∀ i, E {i} = 0 := by
    intro i
    simp only [E, Finset.card_singleton, (hbase i).1]
    push_cast
    ring
  have hSnn : ∀ s : Finset ι, s.Nonempty → 0 ≤ S s := by
    rintro s ⟨i, hi⟩
    rw [← hS0 i]
    exact le_of_insert_le hS1 (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.2 hi)
  have hSu : S Finset.univ = (Fintype.card ι + 1) * δ := by
    simp only [S, Finset.card_univ, ha, hδ]
    zify at hκ
    push_cast
    linarith
  have hEu : E Finset.univ = δ := by
    simp only [E, Finset.card_univ, ha, hδ]
    push_cast
    ring
  have hδ0 : 0 ≤ δ := by
    have := hSnn _ huniv
    rw [hSu] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hmain : ∀ s : Finset ι, s.Nonempty →
      (k + p) * E s ≤ k * S s ∧ (0 < E s → k * δ + (k + p) * E s ≤ k * S s) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => rw [hS0, hE0]; simp
    | cons i s hi hs ih =>
      rw [Finset.cons_eq_insert]
      by_cases hE : E s < E (insert i s)
      · have h1 := hS2 s hs i hi hE
        have h2 : (0 : ℤ) ≤ k * δ := by positivity
        constructor
        · linarith [ih.1]
        · intro _; linarith [ih.1]
      · have h1 := mul_le_mul_of_nonneg_left (hS1 s hs i hi) hk'.le
        have h2 : ((k : ℤ) + p) * E (insert i s) ≤ (k + p) * E s :=
          mul_le_mul_of_nonneg_left (not_lt.1 hE) (by positivity)
        exact ⟨by linarith [ih.1], fun h => by linarith [ih.2 (h.trans_le (not_lt.1 hE))]⟩
  have hδ1 : δ = 0 := by
    by_contra h
    have hpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h)
    have h1 := (hmain _ huniv).2 (hEu ▸ hpos)
    rw [hSu, hEu] at h1
    have h2 : (k * Fintype.card ι : ℤ) < k + p := by exact_mod_cast ht
    have h3 := mul_lt_mul_of_pos_right h2 hpos
    linarith
  have hSz : ∀ s : Finset ι, s.Nonempty → S s = 0 := by
    intro s hs
    refine le_antisymm ?_ (hSnn s hs)
    have := le_of_insert_le hS1 hs (Finset.subset_univ s)
    rwa [hSu, hδ1, mul_zero] at this
  have hEz : ∀ s : Finset ι, s.Nonempty → E s = 0 := by
    intro s hs
    have h1 := (hmain s hs).1
    rw [hSz s hs, mul_zero] at h1
    have h2 : E s ≤ 0 := by
      by_contra h
      have : 0 < ((k : ℤ) + p) * E s := mul_pos (by positivity) (not_le.1 h)
      linarith
    have h3 : -E s ≤ -E Finset.univ := by
      refine le_of_insert_le (f := fun s => -E s) (fun s hs i hi => ?_) hs (Finset.subset_univ s)
      by_contra h
      have hE : E s < E (insert i s) := by simpa using h
      have h4 := hS2 s hs i hi hE
      rw [hSz s hs, hSz _ (Finset.insert_nonempty i s), hδ1] at h4
      have : 0 < ((k : ℤ) + p) * (E (insert i s) - E s) :=
        mul_pos (by positivity) (sub_pos.2 hE)
      linarith
    rw [hEu, hδ1] at h3
    linarith
  intro s hs
  have h1 := hSz s hs
  have h2 := hEz s hs
  have hb : (b : ℤ) = p + k := by linarith
  simp only [S, E, hb] at h1 h2
  constructor
  · zify; linarith
  · zify; linarith

/-- The same conclusion for two forms, under a different numerical condition. -/
theorem dimensions_of_steps_two [Fintype ι] {a κ : Finset ι → ℕ} {N : ℕ → ℕ} {b n k p : ℕ}
    (hcard : Fintype.card ι = 2) (hbase : ∀ i, a {i} = b ∧ b + κ {i} = n)
    (hstep : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s →
      κ s + a (insert i s) ≤ κ (insert i s) + b + a s)
    (hmon : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s → a s ≤ a (insert i s))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ i, i ∉ s →
      κ s ≤ κ (insert i s) + N (a (insert i s) - a s))
    (hNk : ∀ α, α < k → N α + k < p + α)
    (ha : a Finset.univ = p + Fintype.card ι * k)
    (hκ : Fintype.card ι * p + k + κ Finset.univ = n) :
    ∀ s : Finset ι, s.Nonempty → a s = p + s.card * k ∧ s.card * p + k + κ s = n := by
  classical
  have huniv : ∀ i j : ι, i ≠ j → insert j {i} = (Finset.univ : Finset ι) := by
    intro i j hij
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simpa using hij.symm), Finset.card_singleton, hcard]
  have hb : b = p + k := by
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (hcard ▸ one_lt_two : 1 < Fintype.card ι)
    have hni : j ∉ ({i} : Finset ι) := by simpa using hij.symm
    have h1 := hstep {i} (Finset.singleton_nonempty i) j hni
    have h2 := hN {i} (Finset.singleton_nonempty i) j hni
    have h3 := hmon {i} (Finset.singleton_nonempty i) j hni
    obtain ⟨h4, h5⟩ := hbase i
    rw [huniv i j hij, h4] at h1 h2 h3
    rw [ha, hcard] at h1 h2 h3
    rw [hcard] at hκ
    by_cases hα : p + 2 * k - b < k
    · have := hNk _ hα
      omega
    · omega
  intro s hs
  obtain ⟨i, hi⟩ := hs
  by_cases hsu : s = Finset.univ
  · subst hsu
    rw [Finset.card_univ]
    exact ⟨ha, hκ⟩
  · have h1 : s = {i} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
      by_contra hij
      refine hsu (Finset.eq_univ_iff_forall.2 fun x => ?_)
      have : x ∈ insert j ({i} : Finset ι) := by
        rw [huniv i j (Ne.symm hij)]; exact Finset.mem_univ x
      rcases Finset.mem_insert.1 this with rfl | h
      · exact hj
      · rw [Finset.mem_singleton.1 h]; exact hi
    obtain ⟨h4, h5⟩ := hbase i
    rw [h1, Finset.card_singleton]
    omega

end ZanelloLevelInterval
