import GapSetup

/-! Advancing to a new partner unit using only the translated matrices
at earlier units. This is the first assertion in gap-excess.md. -/

namespace LetacGapExcess.Setup

open Finset

private theorem binary_int {x : ℝ} (h : Binary x) : ∃ z : ℤ, x = z := by
  rcases h with rfl | rfl
  · exact ⟨0, Int.cast_zero.symm⟩
  · exact ⟨1, Int.cast_one.symm⟩

private theorem binary_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, Binary (f i)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz⟩ := binary_int (hf a (mem_insert_self a _))
    obtain ⟨y, hy⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    exact ⟨z + y, by rw [sum_insert ha, hz, hy, Int.cast_add]⟩

variable (S : Setup)

/-- Subtract the integral tail from a normalized convolution equation.
What remains consists of the equally spaced run and the lighter term. -/
private theorem run_integer (x : ℤ)
    (htail : ∀ i, S.p < i → i ≤ S.m → Binary (S.b (S.t + x - S.u i))) :
    ∃ z : ℤ, (∑ k ∈ range (S.p + 1), S.b (S.t + x - k * (S.r : ℤ))) +
      S.a * S.b x = z := by
  let f (i : ℕ) := S.b (S.t + x - S.u i)
  have hsub : range (S.p + 1) ⊆ range (S.m + 1) :=
    range_subset_range.mpr (Nat.succ_le_succ S.hpm)
  have hrun : (∑ k ∈ range (S.p + 1), S.b (S.t + x - k * (S.r : ℤ))) =
      ∑ k ∈ range (S.p + 1), f k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [f, S.hrun k (Nat.le_of_lt_succ (mem_range.mp hk)), Nat.cast_mul]
  have htail' : ∀ i ∈ range (S.m + 1) \ range (S.p + 1), Binary (f i) := by
    intro i hi
    rw [mem_sdiff, mem_range, mem_range] at hi
    exact htail i (by omega) (by omega)
  obtain ⟨y, hy⟩ := binary_sum _ f htail'
  obtain ⟨z, hz⟩ := binary_int (S.hconv (S.t + x))
  change (∑ i ∈ range (S.m + 1), f i) + S.a * S.b (S.t + x - S.t) = _ at hz
  rw [← sum_sdiff hsub, hy, show (S.t : ℤ) + x - S.t = x by omega] at hz
  exact ⟨z - y, by rw [Int.cast_sub, ← hz, hrun]; ring⟩

/-- Every positive unit samples an index below t at these totals. -/
private theorem low (v : ℤ) (hv : v < S.r) :
    Binary (S.b (S.t + v)) ∨ (S.b v = 1 ∧ S.b (S.t + v) = 1 - S.a) := by
  have hu : ∀ i, 0 < i → i ≤ S.m → Binary (S.b (S.t + v - S.u i)) := by
    intro i hi him
    have := S.r_le_u i hi him
    exact S.below _ (by omega)
  have htv : (S.t : ℤ) + v - S.t = v := by omega
  rcases S.below v (by have := S.r_lt_t; omega) with h | h
  · exact Or.inl (S.solve_zero _ (by rwa [htv]) hu)
  · exact Or.inr ⟨h, S.solve_one _ (by rwa [htv]) hu⟩

/-- A later unit would give an entry strictly below the first subdiagonal
of an earlier matrix if its low input were a unit. -/
private theorem later_binary (j : ℕ) (hj : j < (S.p + 1) * S.r)
    (ha : ∀ w < j, S.IsUnit w → S.Anchor w)
    (hy : S.b (S.t + ((j : ℤ) + S.r)) = S.a)
    (i : ℕ) (hpi : S.p < i) (him : i ≤ S.m) :
    Binary (S.b (S.t + ((j : ℤ) + S.r) - S.u i)) := by
  let v := (j : ℤ) + S.r - S.u i
  have hbig := S.hlater i hpi him
  have hgap : S.r < S.u i := by
    rw [Nat.succ_mul] at hbig
    omega
  rw [add_sub_assoc]
  rcases S.low v (by omega) with h | ⟨hv, _⟩
  · exact h
  have hv0 : 0 ≤ v := by
    by_contra! hn
    rw [S.hneg v hn] at hv
    exact zero_ne_one hv
  have hnat := Int.toNat_of_nonneg hv0
  have hvu : S.IsUnit v.toNat := by unfold IsUnit; rwa [hnat]
  have anch := ha v.toNat (by omega) hvu
  have hz := anch.2 i 0 (by omega) him
  rw [ite_eq_right (by have := S.hp; omega), S.u_zero, Nat.cast_zero, sub_zero, hnat,
    show (S.t : ℤ) + v + S.u i = S.t + ((j : ℤ) + S.r) by omega, hy] at hz
  exact (S.ha.ne' hz).elim

/-- The uncancelled boundary term is either binary, or comes from a
partner unit at distance p r and forces the new weight to vanish. -/
private theorem boundary (j : ℕ) (hj : j < (S.p + 1) * S.r) :
    let q := S.b (S.t + ((j : ℤ) + S.r) - ((S.p : ℤ) + 1) * S.r)
    q = 0 ∨ q = 1 ∨ (q = 1 - S.a ∧ S.b j = 0) := by
  let v := (j : ℤ) - ↑(S.p * S.r)
  have hb : (S.t : ℤ) + (j + (S.r : ℤ)) - ((S.p : ℤ) + 1) * S.r = S.t + v := by
    simp only [v, Nat.cast_mul]
    ring
  dsimp only
  rw [hb]
  rw [Nat.succ_mul] at hj
  rcases S.low v (by omega) with (h | h) | ⟨hv, heq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have h := S.overfill v hv S.p 0 S.hpm (Nat.zero_le _) S.hp.ne'
  rw [S.u_zero, Nat.cast_zero, sub_zero, S.hrun _ le_rfl,
    show v + ↑(S.p * S.r) = (j : ℤ) by omega] at h
  exact Or.inr (Or.inr ⟨heq, h⟩)

/-- Adding the positive excess of any consecutive gap to a partner
unit gives another unit, as long as the new index is below the cutoff. -/
theorem advance (j : ℕ) (hj : j < (S.p + 1) * S.r)
    (ha : ∀ w < j, S.IsUnit w → S.Anchor w) : Step S.D S.IsUnit j := by
  intro w e hed he heq hw
  obtain ⟨i, hi, hgap⟩ := hed
  have hw' := ha w (by omega) hw
  have hy := hw'.2 (i+1) i (Nat.lt_succ_self i) hi
  rw [ite_eq_left rfl, show (S.t : ℤ) + w + S.u (i+1) - S.u i =
    S.t + ((j : ℤ) + S.r) by omega] at hy
  have hy0 := S.overfill w hw (i+1) i hi hi.le (by omega)
  rw [show (w : ℤ) + S.u (i+1) - S.u i = (j : ℤ) + S.r by omega] at hy0
  apply integer_step S.ha S.ha' S.hhalf (S.hb _) (S.hb' _) (S.boundary j hj)
  obtain ⟨zy, hzy⟩ := S.run_integer (j + (S.r : ℤ)) (S.later_binary j hj ha hy)
  obtain ⟨zj, hzj⟩ := S.run_integer j (by
    intro k hk hkm
    have := S.hlater k hk hkm
    exact S.below _ (by omega))
  have htel := telescope S.b S.t j S.r S.p
  rw [hy] at htel
  refine ⟨zy - zj, ?_⟩
  rw [Int.cast_sub, ← hzy, ← hzj, hy0]
  linarith only [htel]

end LetacGapExcess.Setup
