import Conjectures.ErdosRevesOccupationCounts.Walk

/-! # Edge crossings and the deterministic part of the Ray–Knight representation

For the edge `{a, a+1}` write `c_n(a)` for the number of its crossings during the first `n` steps,
`up_n(a)` for the crossings from `a` to `a+1` and `down_n(a)` for those from `a+1` to `a`
(`down_n(a)` is the `D_a` of PROOF §1). `B(n)` is the number of edges crossed exactly once.

The identities proved here are the path-by-path facts behind PROOF §1, equation (4), and §10:

* `2 L_n(a) = c_n(a-1) + c_n(a) + [a = 0] + [a = S_n]`;
* `up_n(a) - down_n(a) = [0 ≤ a < S_n] - [S_n ≤ a < 0]` (net flow);
* `∑_a c_n(a) = n`;
* at a positive endpoint `x = S_n`, `B(n) = #{0 ≤ a < x : D_a = 0}` and
  `L_n(a) = 1 + D_a + D_{a-1}` for `0 ≤ a ≤ x`, equation (4);
* at a return to zero, `L_n(a) = Z_{a-1} + Z_a` on each side and `n = 2 ∑ (Z⁺ + Z⁻)`, §10. -/

open Finset

namespace ErdosRevesOccupationCounts

/-- The number `c_n(a)` of crossings of the edge `{a, a+1}` during the first `n` steps. -/
def c (ω : Steps) (n : ℕ) (a : ℤ) : ℕ :=
  ((range n).filter fun i => min (S ω i) (S ω (i + 1)) = a).card

/-- The number of crossings from `a` to `a + 1` during the first `n` steps. -/
def up (ω : Steps) (n : ℕ) (a : ℤ) : ℕ :=
  ((range n).filter fun i => S ω i = a ∧ S ω (i + 1) = a + 1).card

/-- The number `D_a` of crossings from `a + 1` to `a` during the first `n` steps. -/
def down (ω : Steps) (n : ℕ) (a : ℤ) : ℕ :=
  ((range n).filter fun i => S ω i = a + 1 ∧ S ω (i + 1) = a).card

/-- `B(n)`: the number of undirected edges crossed exactly once in the first `n` steps. -/
noncomputable def B (ω : Steps) (n : ℕ) : ℕ := {a : ℤ | c ω n a = 1}.ncard

lemma card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n + 1)).filter p).card = ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma L_succ (ω : Steps) (n : ℕ) (x : ℤ) :
    L ω (n + 1) x = L ω n x + if S ω (n + 1) = x then 1 else 0 :=
  card_filter_range_succ _ _

lemma c_succ (ω : Steps) (n : ℕ) (a : ℤ) :
    c ω (n + 1) a = c ω n a + if min (S ω n) (S ω (n + 1)) = a then 1 else 0 :=
  card_filter_range_succ _ _

lemma up_succ (ω : Steps) (n : ℕ) (a : ℤ) :
    up ω (n + 1) a = up ω n a + if S ω n = a ∧ S ω (n + 1) = a + 1 then 1 else 0 :=
  card_filter_range_succ _ _

lemma down_succ (ω : Steps) (n : ℕ) (a : ℤ) :
    down ω (n + 1) a = down ω n a + if S ω n = a + 1 ∧ S ω (n + 1) = a then 1 else 0 :=
  card_filter_range_succ _ _

@[simp] lemma L_zero (ω : Steps) (x : ℤ) : L ω 0 x = if x = 0 then 1 else 0 := by
  simp only [L, zero_add, range_one]
  split_ifs with h <;> simp [filter_singleton, h, eq_comm]

/-- **Local time from crossings**: `2 L_n(a) = c_n(a-1) + c_n(a) + [a = 0] + [a = S_n]`. -/
theorem two_L_eq (ω : Steps) (n : ℕ) (a : ℤ) :
    (2 * L ω n a : ℤ) = c ω n (a - 1) + c ω n a + (if a = 0 then 1 else 0) +
      (if a = S ω n then 1 else 0) := by
  induction n with
  | zero => simp [c]; split_ifs <;> omega
  | succ n ih =>
    rw [L_succ, c_succ, c_succ]
    rcases S_succ_cases ω n with h | h <;> rw [h] at * <;> push_cast <;>
      [rw [min_eq_left (by omega)]; rw [min_eq_right (by omega)]] <;> split_ifs at * <;> omega

/-- `c = up + down`. -/
theorem c_eq (ω : Steps) (n : ℕ) (a : ℤ) : c ω n a = up ω n a + down ω n a := by
  induction n with
  | zero => simp [c, up, down]
  | succ n ih =>
    rw [c_succ, up_succ, down_succ]
    rcases S_succ_cases ω n with h | h <;> rw [h] <;>
      [rw [min_eq_left (by omega)]; rw [min_eq_right (by omega)]] <;> split_ifs <;> omega

/-- **Net flow**: `up_n(a) - down_n(a) = [0 ≤ a < S_n] - [S_n ≤ a < 0]`. -/
theorem up_sub_down (ω : Steps) (n : ℕ) (a : ℤ) :
    (up ω n a : ℤ) - down ω n a =
      (if 0 ≤ a ∧ a < S ω n then 1 else 0) - (if S ω n ≤ a ∧ a < 0 then 1 else 0) := by
  induction n with
  | zero => simp [up, down]
  | succ n ih =>
    rw [up_succ, down_succ]
    rcases S_succ_cases ω n with h | h <;> rw [h] <;> push_cast <;> split_ifs at * <;> omega

/-- Every step crosses exactly one edge: `∑_a c_n(a) = n`. -/
theorem sum_c (ω : Steps) (n : ℕ) : ∑ a ∈ sites n, c ω n a = n := by
  unfold c
  rw [← card_eq_sum_card_fiberwise]
  · simp
  · intro i hi
    have h1 := S_mem_sites ω (t := i) (n := n) (by simp at hi; omega)
    show min (S ω i) (S ω (i + 1)) ∈ sites n
    rcases S_succ_cases ω i with h | h
    · rwa [h, min_eq_left (by omega)]
    · have h2 := S_mem_sites ω (t := i + 1) (n := n) (by simp at hi; omega)
      rwa [min_eq_right (by omega)]

lemma c_eq_zero_of_not_mem (ω : Steps) {n : ℕ} {a : ℤ} (ha : a ∉ sites n) : c ω n a = 0 := by
  rw [c, card_eq_zero, filter_eq_empty_iff]
  intro i hi h
  apply ha
  have h1 := S_mem_sites ω (t := i) (n := n) (by simp at hi; omega)
  rcases S_succ_cases ω i with h' | h'
  · rwa [← h, h', min_eq_left (by omega)]
  · have h2 := S_mem_sites ω (t := i + 1) (n := n) (by simp at hi; omega)
    rwa [← h, min_eq_right (by omega)]

lemma setOf_c_eq_one (ω : Steps) (n : ℕ) :
    {a : ℤ | c ω n a = 1} = ((sites n).filter fun a => c ω n a = 1 : Finset ℤ) := by
  ext a
  rw [coe_filter]
  change c ω n a = 1 ↔ a ∈ sites n ∧ c ω n a = 1
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra ha
  rw [c_eq_zero_of_not_mem ω ha] at h
  exact absurd h (by decide)

/-- The parity of `c_n(a)`: an edge is crossed an odd number of times exactly when it lies between
`0` and `S_n`. -/
theorem c_odd_iff (ω : Steps) (n : ℕ) (a : ℤ) :
    c ω n a % 2 = 1 ↔ (0 ≤ a ∧ a < S ω n) ∨ (S ω n ≤ a ∧ a < 0) := by
  have h1 := c_eq ω n a
  have h2 := up_sub_down ω n a
  split_ifs at h2 <;> omega

/-- **Equation (4), edge form.** If `S_n = x > 0` then `B(n) = #{0 ≤ a < x : D_a = 0}`. -/
theorem B_eq_of_pos (ω : Steps) (n : ℕ) (hx : 0 < S ω n) :
    B ω n = ((Ico 0 (S ω n)).filter fun a => down ω n a = 0).card := by
  rw [B, setOf_c_eq_one, Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [mem_filter, mem_Ico]
  have h1 := c_eq ω n a
  have h2 := up_sub_down ω n a
  constructor
  · rintro ⟨-, h⟩
    split_ifs at h2 <;> omega
  · rintro ⟨⟨ha0, hax⟩, hd⟩
    refine ⟨?_, ?_⟩
    · have := abs_S_le ω n
      rw [abs_le] at this
      simp only [sites, mem_Icc]; constructor <;> omega
    · split_ifs at h2 <;> omega

/-- **Local times in the middle (PROOF §1).** If `S_n = x ≥ 0`, then for `0 ≤ a ≤ x`,
`L_n(a) = 1 + D_a + D_{a-1}`; each transition `D_a → D_{a-1}` of the middle chain contributes one
site to level `1 + D_a + D_{a-1}`. -/
theorem L_eq_middle (ω : Steps) (n : ℕ) {a : ℤ} (ha0 : 0 ≤ a) (hax : a ≤ S ω n) :
    L ω n a = 1 + down ω n a + down ω n (a - 1) := by
  have h := two_L_eq ω n a
  have h1 := c_eq ω n a
  have h2 := up_sub_down ω n a
  have h3 := c_eq ω n (a - 1)
  have h4 := up_sub_down ω n (a - 1)
  split_ifs at h h2 h4 <;> omega

/-- **Local times outside the middle (PROOF §1).** If `a` lies outside the closed interval between
`0` and `S_n`, then `L_n(a) = D_{a-1} + D_a`. -/
theorem L_eq_outer (ω : Steps) (n : ℕ) {a : ℤ}
    (ha : (0 < a ∧ S ω n < a) ∨ (a < 0 ∧ a < S ω n)) :
    L ω n a = down ω n (a - 1) + down ω n a := by
  have h := two_L_eq ω n a
  have h1 := c_eq ω n a
  have h2 := up_sub_down ω n a
  have h3 := c_eq ω n (a - 1)
  have h4 := up_sub_down ω n (a - 1)
  split_ifs at h h2 h4 <;> omega

/-- **The populations at a return to zero (PROOF §10).** If `S_n = 0`, write `Z⁺_s = up_n(s)` and
`Z⁻_s = down_n(-s-1)` for the crossings away from zero across the edges at distance `s`. Then
`L_n(a) = Z⁺_{a-1} + Z⁺_a` and `L_n(-a) = Z⁻_{a-1} + Z⁻_a` for `a ≥ 1`, and
`L_n(0) = 1 + Z⁺_0 + Z⁻_0`. -/
theorem L_at_return (ω : Steps) (n : ℕ) (h0 : S ω n = 0) :
    (∀ a : ℤ, 1 ≤ a → L ω n a = up ω n (a - 1) + up ω n a) ∧
    (∀ a : ℤ, 1 ≤ a → L ω n (-a) = down ω n (-(a - 1) - 1) + down ω n (-a - 1)) ∧
    L ω n 0 = 1 + up ω n 0 + down ω n (-1) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have h := two_L_eq ω n a
    have h1 := c_eq ω n a
    have h2 := up_sub_down ω n a
    have h3 := c_eq ω n (a - 1)
    have h4 := up_sub_down ω n (a - 1)
    rw [h0] at h h2 h4
    split_ifs at h h2 h4 <;> omega
  · have h := two_L_eq ω n (-a)
    have h1 := c_eq ω n (-a)
    have h2 := up_sub_down ω n (-a)
    have h3 := c_eq ω n (-a - 1)
    have h4 := up_sub_down ω n (-a - 1)
    rw [h0] at h h2 h4
    have e : -(a - 1) - 1 = -a := by ring
    rw [e]
    split_ifs at h h2 h4 <;> omega
  · have h := two_L_eq ω n 0
    have h1 := c_eq ω n 0
    have h2 := up_sub_down ω n 0
    have h3 := c_eq ω n (0 - 1)
    have h4 := up_sub_down ω n (0 - 1)
    rw [h0] at h h2 h4
    norm_num at h h2 h4 h3 ⊢
    omega

/-- **The duration at a return to zero (PROOF §10)**: `n = 2 ∑_a up_n(a)`, i.e. the time is twice the
total population `∑_s (Z⁺_s + Z⁻_s)`. -/
theorem time_at_return (ω : Steps) (n : ℕ) (h0 : S ω n = 0) :
    n = 2 * ∑ a ∈ sites n, up ω n a := by
  have : ∀ a, c ω n a = 2 * up ω n a := by
    intro a
    have h1 := c_eq ω n a
    have h2 := up_sub_down ω n a
    rw [h0] at h2
    split_ifs at h2 <;> omega
  conv_lhs => rw [← sum_c ω n]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => this a

end ErdosRevesOccupationCounts
