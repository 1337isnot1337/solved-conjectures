import GapExcess

/-!
# Normalized data for the gap excess argument

The first die has equally likely labels indexed from 0 through m and one
lighter label t. The partner weights vanish at negative indices. The equations
allow arbitrary representation counts. Symmetry, the minimal first gap and
the exclusion of weight one half are inputs from twinheterodox, *One lighter
label in Letac’s dice problem*. Reflecting both dice allows t > p r.
-/

namespace LetacGapExcess

open Finset

/-- A coefficient of a polynomial with coefficients zero or one. -/
def Binary (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- Normalized convolution equations and the structural hypotheses used below. -/
structure Setup where
  m : ℕ
  p : ℕ
  r : ℕ
  t : ℕ
  u : ℕ → ℕ
  b : ℤ → ℝ
  a : ℝ
  hp : 0 < p
  hpm : p ≤ m
  hr : 0 < r
  ht : p * r < t
  hmin : ∀ i < m, u i + r ≤ u (i + 1)
  hrun : ∀ i ≤ p, u i = i * r
  hlater : ∀ i, p < i → i ≤ m → (p + 1) * r < u i
  hsym : ∀ i ≤ m, u (m - i) + u i = u m
  ha : 0 < a
  ha' : a < 1
  hhalf : 2 * a ≠ 1
  hzero : b 0 = 1
  hneg : ∀ x < 0, b x = 0
  hb : ∀ x, 0 ≤ b x
  hb' : ∀ x, b x ≤ 1
  hconv : ∀ x : ℤ, Binary ((∑ k ∈ range (m + 1), b (x - u k)) + a * b (x - t))

namespace Setup

variable (S : Setup)

/-- Excesses of consecutive gaps over the minimum, including zero. -/
def D : Set ℕ := {e | ∃ i < S.m, S.u (i + 1) = S.u i + S.r + e}

/-- A partner unit label. -/
def IsUnit (j : ℕ) : Prop := S.b j = 1

/-- The diagonal and lower part of the matrix at a partner unit j. -/
def Anchor (j : ℕ) : Prop :=
  S.b (S.t + (j : ℤ)) = 1 - S.a ∧
  ∀ i k : ℕ, k < i → i ≤ S.m →
    S.b (S.t + (j : ℤ) + S.u i - S.u k) = if i = k + 1 then S.a else 0

/-- All sums below the cutoff formed from gap excesses. -/
def W (j : ℕ) : Prop := j < (S.p + 1) * S.r ∧ Generated S.D j

@[simp] theorem u_zero : S.u 0 = 0 := by simpa using S.hrun 0 (Nat.zero_le _)

theorem r_lt_t : S.r < S.t := by
  have := Nat.mul_le_mul_right S.r S.hp
  change 1 * S.r ≤ _ at this
  rw [one_mul] at this
  exact this.trans_lt S.ht

theorem r_le_u (i : ℕ) (hi : 0 < i) (him : i ≤ S.m) : S.r ≤ S.u i := by
  obtain _ | i := i
  · omega
  exact le_trans (Nat.le_add_left _ _) (S.hmin i him)

private theorem full (v : ℤ) (hv : S.b v = 1) (i : ℕ) (hi : i ≤ S.m) :
    S.b (v + S.u i - S.t) = 0 ∧
    ∀ k : ℕ, k ≤ S.m → i ≠ k → S.b (v + S.u i - S.u k) = 0 := by
  let f (k : ℕ) := S.b (v + S.u i - S.u k)
  let T := (range (S.m + 1)).erase i
  have hfi : f i = 1 := by simp [f, hv]
  have hconv : Binary ((∑ k ∈ range (S.m + 1), f k) + S.a * S.b (v + S.u i - S.t)) :=
    S.hconv _
  have hi' := mem_range.mpr (show i < S.m + 1 by omega)
  rw [← add_sum_erase _ f hi', hfi] at hconv
  have hf : ∀ k ∈ T, 0 ≤ f k := fun _ _ => S.hb _
  have hs := sum_nonneg hf
  have ha := mul_nonneg S.ha.le (S.hb (v + S.u i - S.t))
  change Binary (1 + (∑ k ∈ T, f k) + _) at hconv
  rcases hconv with hz | hz
  · linarith
  constructor
  · apply (mul_eq_zero.mp (show S.a * S.b (v + S.u i - S.t) = 0 by linarith)).resolve_left
    exact S.ha.ne'
  · have heq : ∑ k ∈ T, f k = 0 := by linarith
    intro k hk hne
    exact (sum_eq_zero_iff_of_nonneg hf).mp heq k
      (mem_erase.mpr ⟨Ne.symm hne, mem_range.mpr (by omega)⟩)

/-- A unit pair leaves no room for the lighter term. -/
theorem light_zero (v : ℤ) (hv : S.b v = 1) (i : ℕ) (hi : i ≤ S.m) :
    S.b (v + S.u i - S.t) = 0 :=
  (S.full v hv i hi).1

/-- A pair of units leaves no room for any other pair. -/
theorem overfill (v : ℤ) (hv : S.b v = 1) (i k : ℕ)
    (hi : i ≤ S.m) (hk : k ≤ S.m) (hne : i ≠ k) :
    S.b (v + S.u i - S.u k) = 0 :=
  (S.full v hv i hi).2 k hk hne

private theorem at_zero (x : ℤ)
    (hu : ∀ i : ℕ, 0 < i → i ≤ S.m → Binary (S.b (x - S.u i))) :
    (S.b x = 0 ∧ S.b (x - S.t) = 0) ∨ Binary (S.b x + S.a * S.b (x - S.t)) := by
  by_cases h : ∃ i : ℕ, 0 < i ∧ i ≤ S.m ∧ S.b (x - S.u i) = 1
  · obtain ⟨i, hi, him, hb⟩ := h
    left
    constructor
    · simpa using S.overfill _ hb i 0 him (Nat.zero_le _) hi.ne'
    · simpa using S.light_zero _ hb i him
  right
  have heq : ∑ k ∈ range (S.m + 1), S.b (x - S.u k) = S.b x := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos S.m))]
    · simp
    intro k hk hk0
    have hk' : k ≤ S.m := Nat.le_of_lt_succ (mem_range.mp hk)
    exact (hu k (Nat.pos_of_ne_zero hk0) hk').resolve_right
      (fun hb => h ⟨k, Nat.pos_of_ne_zero hk0, hk', hb⟩)
  simpa only [heq] using S.hconv x

theorem solve_zero (x : ℤ) (hl : S.b (x - S.t) = 0)
    (hu : ∀ i : ℕ, 0 < i → i ≤ S.m → Binary (S.b (x - S.u i))) : Binary (S.b x) := by
  rcases S.at_zero x hu with h | h
  · exact Or.inl h.1
  · simpa [hl] using h

theorem solve_one (x : ℤ) (hl : S.b (x - S.t) = 1)
    (hu : ∀ i : ℕ, 0 < i → i ≤ S.m → Binary (S.b (x - S.u i))) : S.b x = 1 - S.a := by
  rcases S.at_zero x hu with h | h
  · linarith [h.2]
  rw [hl, mul_one] at h
  rcases h with h | h
  · linarith [S.hb x, S.ha]
  · linarith

theorem below (x : ℤ) (hx : x < S.t) : Binary (S.b x) := by
  have aux : ∀ n : ℕ, ∀ y : ℤ, y < n → y < S.t → Binary (S.b y) := by
    intro n
    induction n with
    | zero =>
      intro y hy _
      exact Or.inl (S.hneg y (by omega))
    | succ n ih =>
      intro y hy hyt
      apply S.solve_zero y (S.hneg _ (by omega))
      intro i hi him
      have := S.r_le_u i hi him
      have := S.hr
      exact ih _ (by omega) (by omega)
  exact aux S.t x hx hx

/-- Each positive distance is a multiple of the minimum gap plus
a sum of gap excesses. -/
theorem gap_sum (k i : ℕ) (hki : k < i) (him : i ≤ S.m) :
    ∃ z : ℕ, Generated S.D z ∧ S.u i = S.u k + z + (i - k) * S.r := by
  have aux : ∀ n : ℕ, k + n ≤ S.m →
      ∃ z : ℕ, Generated S.D z ∧ S.u (k + n) = S.u k + z + n * S.r := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, ⟨[], by simp, by simp⟩, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, ⟨l, hl, hs⟩, hz⟩ := ih (by omega)
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (S.hmin (k+n) (by omega))
      have hd : e ∈ S.D := ⟨k+n, by omega, he⟩
      refine ⟨e + z, ⟨e :: l, ?_, by simp [hs]⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact hd
        · exact hl x h
      rw [← Nat.add_assoc, he, hz, Nat.succ_mul]
      omega
  have h := aux (i - k) (by omega)
  rwa [show k + (i - k) = i by omega] at h

end Setup

end LetacGapExcess
