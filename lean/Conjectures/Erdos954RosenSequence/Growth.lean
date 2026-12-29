import Conjectures.Erdos954RosenSequence.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Elementary growth bounds

The triangular bounds for the terms, superadditivity, and the first bounds for the number of
terms up to `t`. The pair count is used through its rows: `O n` is the number of ordered pairs of
positive terms with sum at most `n`, and `two_mul_R_eq` writes `2 R(n)` with it.
-/

namespace Erdos954RosenSequence

open Finset

theorem A_mono : Monotone A := fun n m h => card_le_card fun x hx => by
  rw [mem_T] at hx ⊢
  obtain ⟨k, hk, e, h'⟩ := hx
  exact ⟨k, hk, e, h'.trans h⟩

theorem le_A_iff {k n : ℕ} : k ≤ A n ↔ rosen k ≤ n := by
  obtain ⟨m, h1, h2⟩ := exists_last n
  have e : A n = m := by
    rw [A, T_eq_image h1 h2, card_image_of_injective _ rosen_strictMono.injective]; simp
  rw [e]
  refine ⟨fun h => (rosen_strictMono.monotone h).trans h1, fun h => ?_⟩
  have := rosen_strictMono.lt_iff_lt.mp (h.trans_lt h2)
  omega

theorem rosen_A_le (n : ℕ) : rosen (A n) ≤ n := le_A_iff.mp le_rfl

theorem lt_rosen_A (n : ℕ) : n < rosen (A n + 1) := by
  by_contra h
  have := le_A_iff.mpr (not_lt.mp h)
  omega

theorem T_filter {n m : ℕ} (h : m ≤ n) : {y ∈ T n | y ≤ m} = T m := by
  ext y
  simp only [mem_filter, mem_T]
  constructor
  · rintro ⟨⟨k, hk, e, -⟩, h'⟩; exact ⟨k, hk, e, h'⟩
  · rintro ⟨k, hk, e, h'⟩; exact ⟨⟨k, hk, e, h'.trans h⟩, h'⟩

theorem T_subset {n m : ℕ} (h : m ≤ n) : T m ⊆ T n := by
  rw [← T_filter h]; exact filter_subset _ _

/-- The number of ordered pairs of positive terms with sum at most `n`. -/
noncomputable def O (n : ℕ) : ℕ := #{p ∈ T n ×ˢ T n | p.1 + p.2 ≤ n}

theorem two_mul_R_eq (n : ℕ) : 2 * R n = O n + A (n / 2) + 2 * A n := by
  have h1 : #{x ∈ T n | 2 * x ≤ n} = A (n / 2) := by
    rw [A, ← T_filter (Nat.div_le_self n 2)]
    congr 1
    exact filter_congr fun x _ => by omega
  have h2 : #{x ∈ T n | x ≤ n} = A n := by rw [A, T_filter le_rfl]
  rw [two_mul_R, cnt2, h1, h2, O]

theorem O_eq (n : ℕ) : O n = ∑ x ∈ T n, A (n - x) := by
  rw [O, card_filter, sum_product]
  refine sum_congr rfl fun x hx => ?_
  have hx := (T_bounds hx).2
  rw [← card_filter, A, ← T_filter (Nat.sub_le n x)]
  congr 1
  exact filter_congr fun y _ => by dsimp only; omega

theorem sum_T_rosen {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ x ∈ T (rosen k), f x = ∑ i ∈ range k, f (rosen (i + 1)) := by
  rw [T_rosen, sum_image rosen_strictMono.injective.injOn, range_eq_Ico,
    sum_Ico_add' (fun i => f (rosen i)) 0 k 1]
  rfl

theorem O_rosen (k : ℕ) : O (rosen k) = ∑ i ∈ range k, A (rosen k - rosen (i + 1)) := by
  rw [O_eq, sum_T_rosen (fun x => A (rosen k - x))]

theorem two_mul_rosen (k : ℕ) : 2 * rosen k = O (rosen k) + A (rosen k / 2) + 2 * k := by
  have := two_mul_R_eq (rosen k)
  rwa [R_rosen, A_rosen] at this

/-- `a_j ≤ j (j + 1) / 2`. -/
theorem two_mul_rosen_le (j : ℕ) : 2 * rosen j ≤ j * (j + 1) := by
  rcases j with _ | j
  · simp [rosen_zero]
  have hp := rosen_pos (show 1 ≤ j + 1 by omega)
  have h1 : A (rosen (j + 1) / 2) ≤ j := by
    by_contra h
    have := le_A_iff.mp (show j + 1 ≤ A (rosen (j + 1) / 2) by omega)
    omega
  have h2 : O (rosen (j + 1)) ≤ j * j := by
    rw [O_rosen, sum_range_succ, Nat.sub_self]
    have h0 : A 0 = 0 := by simpa [rosen_zero] using A_rosen 0
    rw [h0, add_zero]
    calc _ ≤ ∑ i ∈ range j, j := sum_le_sum fun i _ => by
          by_contra h
          have h3 := le_A_iff.mp (show j + 1 ≤ A (rosen (j + 1) - rosen (i + 1)) by omega)
          have h4 := rosen_pos (show 1 ≤ i + 1 by omega)
          omega
      _ = j * j := by simp
  rw [two_mul_rosen]
  nlinarith

theorem sum_tri (h : ℕ) : 2 * ∑ i ∈ range h, (h - (i + 1)) = h * (h - 1) := by
  have := sum_range_reflect (fun i => i) h
  simp only [Nat.sub_sub, add_comm 1] at this
  rw [this, mul_comm, sum_range_id_mul_two]

/-- `a_k - a_{k-h} ≥ h (h + 1) / 2` when `2 h ≤ k + 1`, written with `k = m + h`. -/
theorem increment (h : ℕ) : ∀ m, h ≤ m + 1 →
    h * (h + 1) + 2 * rosen m ≤ 2 * rosen (m + h) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro m hm
    have key : ∀ t < h, rosen (m + h - t) + rosen t ≤ rosen (m + h) := fun t ht => by
      have h1 := ih t ht (m + h - t) (by omega)
      rw [show m + h - t + t = m + h by omega] at h1
      have h2 := two_mul_rosen_le t
      omega
    have hO : O (rosen m) + ∑ i ∈ range h, (h - (i + 1)) + ∑ i ∈ range h, (h - (i + 1)) ≤
        O (rosen (m + h)) := by
      rw [O_rosen, O_rosen, sum_range_add]
      refine Nat.add_le_add ?_ ?_
      · have h1 : ∑ i ∈ range h, (h - (i + 1)) ≤ ∑ i ∈ range m, (h - (i + 1)) := by
          rcases h with _ | h
          · simp
          · rw [sum_range_succ, Nat.sub_self, add_zero]
            exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))
        refine (Nat.add_le_add_left h1 _).trans ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hi := mem_range.mp hi
        have h3 : A (rosen m - rosen (i + 1)) ≤ m := by
          rw [← Nat.lt_succ_iff, ← not_le, le_A_iff, not_le]
          have := rosen_strictMono (Nat.lt_succ_self m)
          exact lt_of_le_of_lt (Nat.sub_le _ _) this
        rcases Nat.lt_or_ge (i + 1) h with h4 | h4
        · have h5 : m + h - (i + 1) ≤ A (rosen (m + h) - rosen (i + 1)) := by
            rw [le_A_iff]; have := key (i + 1) h4; omega
          omega
        · rw [Nat.sub_eq_zero_of_le h4, add_zero]
          refine A_mono (Nat.sub_le_sub_right ?_ _)
          exact rosen_strictMono.monotone (by omega)
      · refine sum_le_sum fun i hi => ?_
        have hi := mem_range.mp hi
        rw [le_A_iff]
        have := key (h - (i + 1)) (by omega)
        rw [show m + h - (h - (i + 1)) = m + i + 1 by omega] at this
        omega
    have h2 := sum_tri h
    have h3 := two_mul_rosen m
    have h4 := two_mul_rosen (m + h)
    have h5 : A (rosen m / 2) ≤ A (rosen (m + h) / 2) :=
      A_mono (Nat.div_le_div_right (rosen_strictMono.monotone (by omega)))
    have h6 : h * (h + 1) = h * (h - 1) + 2 * h := by
      rcases h with _ | h
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    omega

/-- The sequence is superadditive. -/
theorem rosen_superadd (i j : ℕ) : rosen i + rosen j ≤ rosen (i + j) := by
  wlog h : i ≤ j generalizing i j
  · rw [add_comm, add_comm i]; exact this j i (by omega)
  have h1 := increment i j (by omega)
  have h2 := two_mul_rosen_le i
  rw [add_comm j i] at h1
  omega

/-- `a_k ≥ k ^ 2 / 4`. -/
theorem sq_le_four_rosen (k : ℕ) : k * k ≤ 4 * rosen k := by
  have h1 : ∑ i ∈ range k, (k - (i + 1)) ≤ O (rosen k) := by
    rw [O_rosen]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.mp hi
    rw [le_A_iff]
    have := rosen_superadd (i + 1) (k - (i + 1))
    rw [show i + 1 + (k - (i + 1)) = k by omega] at this
    omega
  have h2 := sum_tri k
  have h3 := two_mul_rosen k
  have h4 : k * k = k * (k - 1) + k := by
    rcases k with _ | k
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  omega

theorem A_sq_le (n : ℕ) : A n * A n ≤ 4 * n := by
  have h1 := sq_le_four_rosen (A n)
  have h2 := rosen_A_le n
  omega

theorem lt_A_tri (n : ℕ) : 2 * (n + 1) ≤ (A n + 1) * (A n + 2) := by
  have h1 := two_mul_rosen_le (A n + 1)
  rw [show A n + 1 + 1 = A n + 2 by omega] at h1
  have h2 := lt_rosen_A n
  omega

/-- The upper bound in `(3)`, at every real `t ≥ 0`. -/
theorem A_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) : (A ⌊t⌋₊ : ℝ) ≤ 2 * √t := by
  have h1 : (A ⌊t⌋₊ : ℝ) * A ⌊t⌋₊ ≤ 4 * ⌊t⌋₊ := by exact_mod_cast A_sq_le ⌊t⌋₊
  have h2 := Nat.floor_le ht
  have h3 := Real.sq_sqrt ht
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith

/-- The lower bound in `(3)`, at every real `t ≥ 0`. -/
theorem sqrt_le_A (t : ℝ) : √(2 * t) - 3 / 2 ≤ A ⌊t⌋₊ := by
  have h1 : 2 * ((⌊t⌋₊ : ℝ) + 1) ≤ (A ⌊t⌋₊ + 1) * (A ⌊t⌋₊ + 2) := by
    exact_mod_cast lt_A_tri ⌊t⌋₊
  have h2 := Nat.lt_floor_add_one t
  have : √(2 * t) ≤ A ⌊t⌋₊ + 3 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  linarith

end Erdos954RosenSequence
