import Conjectures.BscReliability.Binom

/-!
# Ties (Section 2 of the proof)

`tieMass p C = T` is the total weight of outputs equidistant from two distinct codewords,
`T = (1/M) ∑_{x ≠ x'} ∑_{y : d(x,y) = d(x',y)} W_x(y)`.  For a code with all pair distances
even, `T ≥ S(C)/√(2n)`.  With `k(x,y)` the size of the shell of codewords at distance `d(x,y)`
from `y`, the charged mass `T α = (1/M) ∑_{x ≠ x'} ∑_{tie} W_x(y)/k(x,y)` is at most the average
error of every deterministic decoder, which is inequality (2).
-/

namespace BscReliability

open Finset

variable {n : ℕ}

/-- Probability, given input `x`, that the output is equidistant from `x` and `x'`: it equals
`C(2m,m) (p(1-p))^m = cb m · z^{2m}` when `d(x,x') = 2m` and vanishes for odd distance. -/
theorem tie_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x x' : Word n) :
    ∑ y ∈ univ.filter (fun y => hammingDist x y = hammingDist x' y), W p x y =
      if Even (hammingDist x x') then cb (hammingDist x x' / 2) * z p ^ hammingDist x x'
      else 0 := by
  set l := hammingDist x x' with hl
  have h1 : ∀ y, (hammingDist x y = hammingDist x' y) ↔ 2 * kf x x' y = l := by
    intro y; have := dist_sub_dist x x' y; omega
  have hrw : ∑ y ∈ univ.filter (fun y => hammingDist x y = hammingDist x' y), W p x y =
      ∑ y, W p x y * (if 2 * kf x x' y = l then (1 : ℝ) else 0) := by
    rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
    by_cases h : hammingDist x y = hammingDist x' y
    · simp [h, (h1 y).1 h]
    · have : ¬ 2 * kf x x' y = l := fun h' => h ((h1 y).2 h')
      simp [h, this]
  rw [hrw, sum_W_mul_kf hp0.ne' x x' (fun j => if 2 * j = l then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← hl]
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have hm2 : l = 2 * m := by omega
    rw [sum_eq_single m (fun j _ hj => by simp [show ¬ 2 * j = l by omega])
      (fun h => absurd (mem_range.2 (by omega)) h)]
    simp only [show 2 * m = l by omega, ↓reduceIte]
    · rw [hm2, show 2 * m / 2 = m by omega, show 2 * m - m = m by omega]
      have hz2 := z_sq p hp0.le hp1
      rw [pow_mul, hz2]
      unfold cb
      field_simp
      rw [mul_pow, mul_pow]; ring
  · refine sum_eq_zero fun j _ => ?_
    have : ¬ 2 * j = l := fun h => he ⟨j, by omega⟩
    simp [this]

/-- The tie mass `T`. -/
noncomputable def tieMass (p : ℝ) (C : Finset (Word n)) : ℝ :=
  (∑ x ∈ C, ∑ x' ∈ C.erase x,
    ∑ y ∈ univ.filter (fun y => hammingDist x y = hammingDist x' y), W p x y) / C.card

/-- For a code all of whose pair distances are even, `T ≥ S(C)/√(2n)`. -/
theorem tieMass_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {C : Finset (Word n)}
    (heven : ∀ x ∈ C, ∀ x' ∈ C, Even (hammingDist x x')) :
    energy p C / Real.sqrt (2 * n) ≤ tieMass p C := by
  unfold tieMass energy pairSum
  rw [div_div, mul_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_div]
  refine sum_le_sum fun x hx => ?_
  rw [sum_div]
  refine sum_le_sum fun x' hx' => ?_
  rw [tie_prob hp0 hp1]
  simp only [heven x hx x' (mem_erase.1 hx').2, ↓reduceIte]
  have hne : x' ≠ x := (mem_erase.1 hx').1
  obtain ⟨m, hm⟩ := heven x hx x' (mem_erase.1 hx').2
  have hl1 : 1 ≤ hammingDist x x' := hammingDist_pos.2 (Ne.symm hne)
  have hln : hammingDist x x' ≤ n := by
    simpa using hammingDist_le_card_fintype (x := x) (y := x')
  rw [hm, show (m + m) / 2 = m by omega]
  have hm1 : 1 ≤ m := by omega
  have hmn : (2 * m : ℝ) ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
  have hlow := cb_lower hm1
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm1)
  have h2 : 2 * Real.sqrt m ≤ Real.sqrt (2 * n) := by
    rw [show (2 : ℝ) * Real.sqrt m = Real.sqrt (4 * m) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hz := pow_nonneg (z_nonneg p) (m + m)
  calc z p ^ (m + m) / Real.sqrt (2 * n) = z p ^ (m + m) * (1 / Real.sqrt (2 * n)) := by ring
    _ ≤ z p ^ (m + m) * (1 / (2 * Real.sqrt m)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h2) hz
    _ ≤ z p ^ (m + m) * cb m := mul_le_mul_of_nonneg_left hlow hz
    _ = cb m * z p ^ (m + m) := mul_comm _ _

/-- Size of the shell of codewords at the same distance from `y` as `x`. -/
def shell (C : Finset (Word n)) (x y : Word n) : Finset (Word n) :=
  C.filter (fun c => hammingDist c y = hammingDist x y)

/-- The charged tie mass `T α = (1/M) ∑_{x ≠ x'} ∑_{y : tie} W_x(y)/k(x,y)`, where
`k(x,y) = #shell`. -/
noncomputable def chargedTie (p : ℝ) (C : Finset (Word n)) : ℝ :=
  (∑ x ∈ C, ∑ x' ∈ C.erase x,
    ∑ y ∈ univ.filter (fun y => hammingDist x y = hammingDist x' y),
      W p x y / #(shell C x y)) / C.card

lemma W_eq_of_dist_eq {p : ℝ} {x x' y : Word n} (h : hammingDist x y = hammingDist x' y) :
    W p x y = W p x' y := by unfold W; rw [h]

lemma mem_shell_self {C : Finset (Word n)} {x : Word n} (hx : x ∈ C) (y : Word n) :
    x ∈ shell C x y := mem_filter.2 ⟨hx, rfl⟩

lemma shell_eq {C : Finset (Word n)} {x c y : Word n} (hc : c ∈ shell C x y) :
    shell C c y = shell C x y := by
  have := (mem_filter.1 hc).2
  unfold shell; rw [this]

/-- The per-output inequality: whichever codeword the decoder picks, the shell weights `1/k`
cover its likelihood. -/
lemma dec_le_sum_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : Finset (Word n)) (y x0 : Word n) :
    (if x0 ∈ C then W p x0 y else 0) ≤ ∑ x ∈ C, W p x y / #(shell C x y) := by
  split_ifs with hx0
  · have hsub : shell C x0 y ⊆ C := filter_subset _ _
    have hk : 0 < #(shell C x0 y) := card_pos.2 ⟨x0, mem_shell_self hx0 y⟩
    calc W p x0 y = ∑ x ∈ shell C x0 y, W p x0 y / #(shell C x0 y) := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ = ∑ x ∈ shell C x0 y, W p x y / #(shell C x y) := by
          refine sum_congr rfl fun x hx => ?_
          rw [shell_eq hx, W_eq_of_dist_eq (mem_filter.1 hx).2]
      _ ≤ ∑ x ∈ C, W p x y / #(shell C x y) :=
          sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => div_nonneg (W_nonneg hp0 hp1 x y) (Nat.cast_nonneg _))
  · exact sum_nonneg fun x _ => div_nonneg (W_nonneg hp0 hp1 x y) (Nat.cast_nonneg _)

/-- **Inequality (2).** For every code and every deterministic decoder, `T α ≤ P`. Each shell of
`k ≥ 2` tied codewords of common likelihood `w` contributes `(k-1)w/M` to `T α` and at least
that much to the average error, even below the maximum likelihood. -/
theorem chargedTie_le_avgErr {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : Finset (Word n))
    (dec : Word n → Word n) : chargedTie p C ≤ avgErr p C dec := by
  unfold chargedTie avgErr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcount : ∀ x ∈ C, ∀ y : Word n,
      ∑ x' ∈ C.erase x, (if hammingDist x y = hammingDist x' y then
        W p x y / #(shell C x y) else 0) =
      W p x y / #(shell C x y) * ((#(shell C x y) : ℝ) - 1) := by
    intro x hx y
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hf : (C.erase x).filter (fun x' => hammingDist x y = hammingDist x' y) =
        (shell C x y).erase x := by
      ext c; simp only [shell, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
    have hk : 1 ≤ #(shell C x y) := card_pos.2 ⟨x, mem_shell_self hx y⟩
    rw [hf, card_erase_of_mem (mem_shell_self hx y), Nat.cast_sub hk, Nat.cast_one]
  have hL : ∑ x ∈ C, ∑ x' ∈ C.erase x,
      ∑ y ∈ univ.filter (fun y => hammingDist x y = hammingDist x' y), W p x y / #(shell C x y)
      = ∑ y, ∑ x ∈ C, W p x y / #(shell C x y) * ((#(shell C x y) : ℝ) - 1) := by
    simp_rw [sum_filter]
    rw [← sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => hcount x hx y
  have hR : ∑ x ∈ C, condErr p dec x = ∑ y, ∑ x ∈ C, (if dec y ≠ x then W p x y else 0) := by
    unfold condErr; simp_rw [sum_filter]; rw [sum_comm]
  rw [hL, hR]
  refine sum_le_sum fun y _ => ?_
  have h1 : ∑ x ∈ C, W p x y / #(shell C x y) * ((#(shell C x y) : ℝ) - 1) =
      ∑ x ∈ C, W p x y - ∑ x ∈ C, W p x y / #(shell C x y) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hk : (0 : ℝ) < #(shell C x y) := by
      exact_mod_cast card_pos.2 ⟨x, mem_shell_self hx y⟩
    field_simp
  have h2 : ∑ x ∈ C, (if dec y ≠ x then W p x y else 0) =
      ∑ x ∈ C, W p x y - (if dec y ∈ C then W p (dec y) y else 0) := by
    rw [← sum_ite_eq C (dec y) (fun x => W p x y), ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : dec y = x <;> simp [h]
  rw [h1, h2]
  linarith [dec_le_sum_div hp0 hp1 C y (dec y)]

/-- The counting identity behind (3): within a shell `s` of size `k`, choosing `a` and then two
members `b, c` other than `a` (possibly equal) gives total distance `(k-2)` times the ordered
pair sum, for any `d` vanishing on the diagonal.  Dividing by `k(k-1)²` gives
`E[d(X',X'')] = (k-2)/(k-1) · E[d(X,X')]`, i.e. `E[d(X,X') - d(X',X'')] = E[d(X,X')]/(k-1)`. -/
theorem shell_triple {α : Type*} [DecidableEq α] (s : Finset α) (d : α → α → ℝ)
    (hd : ∀ a, d a a = 0) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, d b c =
      ((s.card : ℝ) - 2) * ∑ a ∈ s, ∑ b ∈ s.erase a, d a b := by
  have h1 : ∀ a ∈ s, ∑ b ∈ s.erase a, ∑ c ∈ s.erase a, d b c =
      ∑ b ∈ s, ∑ c ∈ s, if a ≠ b ∧ a ≠ c then d b c else 0 := by
    intro a _
    rw [← filter_ne' s a]
    simp only [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = a
    · subst hb; simp
    · simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c = a
      · subst hc; simp
      · simp [hc, Ne.symm hb, Ne.symm hc]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ b ∈ s, ∑ a ∈ s, ∑ c ∈ s, (if a ≠ b ∧ a ≠ c then d b c else 0) =
      ((s.card : ℝ) - 2) * ∑ c ∈ s.erase b, d b c := by
    intro b hb
    rw [sum_comm, mul_sum, ← filter_ne' s b, sum_filter]
    refine sum_congr rfl fun c hc => ?_
    by_cases hcb : c = b
    · subst hcb; simp [hd]
    · simp only [ne_eq, hcb, not_false_eq_true, ↓reduceIte]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have : s.filter (fun a => ¬ a = b ∧ ¬ a = c) = (s.erase b).erase c := by
        ext a; simp only [mem_filter, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_erase.2 ⟨hcb, hc⟩), card_erase_of_mem hb]
      have : 2 ≤ s.card := by
        have := card_le_card (show ({b, c} : Finset α) ⊆ s by
          intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)
        rwa [card_pair (Ne.symm hcb)] at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [sum_congr rfl h2, mul_sum]

end BscReliability
