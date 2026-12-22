import Conjectures.SpanningCubeClocks

/-! # Shared sample indices

The scores of the centers are rounded to initial intervals of indices. Nearby
words then share most of their indices, a word on a settled scale has enough
of them, and each index is used by an exponentially small fraction of words.

This follows Section 5 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ}

/-- Indices used near a word at the given or an adjacent level. -/
def win {I : Type*} [Fintype I] (F : ℕ → W n → Finset I) (i : ℕ) (y : W n) : Finset I :=
  {a | ∃ j x, hammingDist y x ≤ 2 ∧ j ≤ i + 1 ∧ i ≤ j + 1 ∧ a ∈ F j x}

section count
variable {κ : ℕ}

private lemma cnt_eq {x : ℝ} (hx : x ≤ κ) :
    #{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} = ⌊x⌋₊ := by
  have e : ({k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : Finset (Fin κ)) =
      ({k : Fin κ | (k : ℕ) < ⌊x⌋₊} : Finset (Fin κ)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero _)]
    push_cast; rfl
  rw [e, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.floor_le_of_le hx)

private lemma cnt_le {x : ℝ} (hx : 0 ≤ x) : (#{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : ℝ) ≤ x := by
  have e : ({k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} : Finset (Fin κ)) ⊆
      ({k : Fin κ | (k : ℕ) < ⌊x⌋₊} : Finset (Fin κ)) := by
    intro k
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero _)]
    push_cast; exact id
  have := card_le_card e
  rw [Fin.card_filter_val_lt] at this
  exact (by exact_mod_cast this.trans (min_le_right _ _) : _ ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)

private lemma cnt_ge {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ κ) :
    x - √x ≤ #{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x} := by
  rw [cnt_eq hx]
  have f := (Nat.lt_floor_add_one x).le
  rcases le_total 1 x with h | h
  · have := one_le_sqrt.mpr h
    linarith
  · have : x ≤ √x := le_sqrt_of_sq_le (by nlinarith)
    have : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
    linarith

private lemma cnt_prod {C : Type*} [Fintype C] (x : C → ℝ) :
    (#{a : C × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ x a.1} : ℝ) =
      ∑ c, (#{k : Fin κ | ((k : ℕ) : ℝ) + 1 ≤ x c} : ℝ) := by
  rw [← sum_ind, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_ind _ _

end count

section scores
variable (U : W n → ℕ)

private def mass (y : W n) : ℝ := ∑ c, score U y c ^ 2
private def share (y c : W n) : ℝ := score U y c ^ 2 / mass U y
private def spread (y : W n) : ℝ := (∑ c, score U y c) ^ 2 / mass U y

variable {U} (hU : ∀ c, 0 < U c)
include hU

private lemma score_pos (y c : W n) : 0 < score U y c := by
  have a : (0 : ℝ) < agree 16 y c := by exact_mod_cast agree_pos (by norm_num) y c
  have b : (0 : ℝ) < U c := by exact_mod_cast hU c
  unfold score; positivity

private lemma mass_pos (y : W n) : 0 < mass U y :=
  sum_pos (fun c _ => pow_pos (score_pos hU y c) 2) univ_nonempty

private lemma share_nonneg (y c : W n) : 0 ≤ share U y c :=
  div_nonneg (sq_nonneg _) (mass_pos hU y).le

private lemma share_sum (y : W n) : ∑ c, share U y c = 1 := by
  simp only [share]
  rw [← sum_div]; exact div_self (mass_pos hU y).ne'

private lemma share_le (y c : W n) : share U y c ≤ 1 := by
  rw [← share_sum hU y]
  exact single_le_sum (fun c _ => share_nonneg hU y c) (mem_univ c)

private lemma score_ratio (x y c : W n) :
    score U x c ≤ (256 : ℝ) ^ hammingDist x y * score U y c := by
  have a : (agree 16 x c : ℝ) ≤ (16 : ℝ) ^ hammingDist x y * agree 16 y c := by
    exact_mod_cast agree_ratio (by norm_num) x y c
  have b : (0 : ℝ) < U c := by exact_mod_cast hU c
  have e : (256 : ℝ) ^ hammingDist x y = ((16 : ℝ) ^ hammingDist x y) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [score, score, e, ← mul_pow, ← mul_div_assoc]
  gcongr

private lemma mass_ratio (x y : W n) :
    mass U x ≤ ((256 : ℝ) ^ hammingDist x y) ^ 2 * mass U y := by
  rw [mass, mass, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (score_pos hU x c).le (score_ratio hU x y c) 2

private lemma share_ratio (x y c : W n) :
    share U x c ≤ ((256 : ℝ) ^ hammingDist x y) ^ 4 * share U y c := by
  have a := pow_le_pow_left₀ (score_pos hU x c).le (score_ratio hU x y c) 2
  have b := mass_ratio hU y x
  rw [hammingDist_comm y x] at b
  have mx := mass_pos hU x
  have my := mass_pos hU y
  set r := (256 : ℝ) ^ hammingDist x y
  have r0 : 0 < r := by positivity
  rw [share, share, ← mul_div_assoc, div_le_div_iff₀ mx my]
  calc
    _ ≤ (r * score U y c) ^ 2 * (r ^ 2 * mass U x) := by gcongr
    _ = _ := by ring

private lemma spread_ratio (x y : W n) :
    spread U x ≤ ((256 : ℝ) ^ hammingDist x y) ^ 4 * spread U y := by
  have a : ∑ c, score U x c ≤ (256 : ℝ) ^ hammingDist x y * ∑ c, score U y c := by
    rw [mul_sum]; exact sum_le_sum fun c _ => score_ratio hU x y c
  have a := pow_le_pow_left₀ (sum_nonneg fun c _ => (score_pos hU x c).le) a 2
  have b := mass_ratio hU y x
  rw [hammingDist_comm y x] at b
  have mx := mass_pos hU x
  have my := mass_pos hU y
  set r := (256 : ℝ) ^ hammingDist x y
  have r0 : 0 < r := by positivity
  rw [spread, spread, ← mul_div_assoc, div_le_div_iff₀ mx my]
  calc
    _ ≤ (r * ∑ c, score U y c) ^ 2 * (r ^ 2 * mass U x) := by gcongr
    _ = _ := by ring

private lemma sqrt_sum (y : W n) {a : ℝ} (ha : 0 ≤ a) :
    ∑ c, √(a * share U y c) = √(a * spread U y) := by
  have h (c : W n) : √(a * share U y c) = √(a / mass U y) * score U y c := by
    rw [share, ← mul_div_assoc, mul_div_right_comm,
      sqrt_mul (div_nonneg ha (mass_pos hU y).le), sqrt_sq (score_pos hU y c).le]
  simp only [h]
  rw [← mul_sum, spread, ← mul_div_assoc, mul_div_right_comm,
    sqrt_mul (div_nonneg ha (mass_pos hU y).le),
    sqrt_sq (sum_nonneg fun c _ => (score_pos hU y c).le)]

end scores

private lemma small_ball (c : W n) :
    (#{y : W n | (7 : ℝ) ^ n ≤ agree 16 y c} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n := by
  have total : ∑ y : W n, (agree 4 y c : ℝ) = 5 ^ n := by
    have := agree_sum 4 c
    simp only [agree_comm 4 c] at this
    exact_mod_cast this
  have each : ∀ y ∈ ({y : W n | (7 : ℝ) ^ n ≤ agree 16 y c} : Finset (W n)),
      ((13 / 5 : ℝ)) ^ n ≤ agree 4 y c := by
    intro y hy
    have hy := (mem_filter.mp hy).2
    have e : (agree 16 y c : ℝ) = (agree 4 y c : ℝ) ^ 2 := by exact_mod_cast agree_sq 4 y c
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [← e, ← pow_mul, mul_comm, pow_mul]
    refine le_trans ?_ hy
    gcongr
    norm_num
  have := card_nsmul_le_sum _ _ _ each
  rw [nsmul_eq_mul] at this
  have := this.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun y _ _ => Nat.cast_nonneg _).trans_eq total)
  have p : (0 : ℝ) < (13 / 5) ^ n := by positivity
  rw [← mul_pow]
  refine le_of_mul_le_mul_right (this.trans_eq ?_) p
  rw [← mul_pow]; norm_num

/-- The exceptional fraction at the top level is less than one word. -/
lemma xi_top {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL' : n < D ^ (L + 1)) (n0 : 0 < n) :
    xi D L * 2 ^ n < 1 := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have c : xi D L ≤ exp (-(n : ℝ)) := by
    refine exp_le_exp.mpr (neg_le_neg ?_)
    have : (n : ℝ) ≤ D * D ^ L := by
      have : (n : ℝ) < D ^ (L + 1) := by exact_mod_cast hL'
      rw [pow_succ] at this; linarith
    have : (D : ℝ) * D ^ L ≤ D ^ 2 * D ^ L := by gcongr; nlinarith
    linarith
  have e : (2 : ℝ) ^ n < exp n := by
    have : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]
    rw [this]
    exact pow_lt_pow_left₀ (by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      (by norm_num) n0.ne'
  have : xi D L * 2 ^ n < exp (-(n : ℝ)) * exp n :=
    mul_lt_mul' c e (by positivity) (exp_pos _)
  rw [← exp_add] at this
  simpa using this

/-- The index sets used for all levels. `le n` starts a word at a settled level. -/
theorem exists_design {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL : D ^ L ≤ n) (hL' : n < D ^ (L + 1))
    (h17 : D ^ 3 * n * 16 ^ n ≤ 17 ^ n) (h16 : 10 * 16 ^ n < 17 ^ n)
    (h78 : 32 * D ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4) :
    ∃ (κ : ℕ) (F : ℕ → W n → Finset (Fin (L + 1) × W n × Fin κ)) (l : W n → ℕ),
      (∀ y, l y ≤ L) ∧
      (∀ y z, hammingDist y z ≤ 2 → l y ≤ l z + 1) ∧
      (∀ i, (#{y | i < l y} : ℝ) ≤ xi D i * 2 ^ n) ∧
      (∀ i y, ∀ a ∈ F i y, (a.1 : ℕ) = i) ∧
      (∀ i ≤ L, ∀ y, l y ≤ i → 4 * (D : ℝ) ^ 4 * D ^ i ≤ #(F i y)) ∧
      (∀ i s y, (#{a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} : ℝ) ≤
        (D : ℝ) ^ 7 * D ^ i * D ^ s) ∧
      ∀ i a, (#{y | a ∈ win F i y} : ℝ) ≤ (25 / 26) ^ n * 2 ^ n := by
  obtain ⟨U, hU8, hset⟩ := exists_clocks hD hL h17 h16
  have hU (c) : 0 < U c := (Nat.zero_le _).trans_lt (hU8 c)
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  have n0 : 0 < n := (Nat.pow_pos (by omega)).trans_le hL
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have tn {i : ℕ} (hi : i ≤ L) : (D : ℝ) ^ i ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hi).trans hL
  have settled_spread {i : ℕ} {y : W n} (h : Settled U ((D : ℝ) ^ 3 * D ^ i) y) :
      spread U y ≤ (D : ℝ) ^ 4 * D ^ i := by
    rw [spread, div_le_iff₀ (mass_pos hU y)]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ (mass_pos hU y).le)
    have : (0 : ℝ) < D ^ 3 * D ^ i := by positivity
    nlinarith
  have top (y : W n) : Settled U ((D : ℝ) ^ 3 * D ^ L) y := by
    by_contra hn
    have a := hset L le_rfl
    have b : 1 ≤ #{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ L) y} :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have b : (1 : ℝ) ≤ #{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ L) y} := by exact_mod_cast b
    linarith [xi_top hD hL' n0]
  have ex (y : W n) : ∃ i, spread U y ≤ (D : ℝ) ^ 4 * D ^ i := ⟨L, settled_spread (top y)⟩
  let l (y : W n) : ℕ := Nat.find (ex y)
  let x (i : ℕ) (y c : W n) : ℝ := 16 * (D : ℝ) ^ 4 * D ^ i * share U y c
  have x0 (i y c) : 0 ≤ x i y c := mul_nonneg (by positivity) (share_nonneg hU y c)
  let κ := 16 * D ^ 4 * n
  let F (i : ℕ) (y : W n) : Finset (Fin (L + 1) × W n × Fin κ) :=
    {a | (a.1 : ℕ) = i ∧ ((a.2.2 : ℕ) : ℝ) + 1 ≤ x i y a.2.1}
  have r256 {s : ℕ} {a b : W n} (h : hammingDist a b ≤ 2 * s) :
      ((256 : ℝ) ^ hammingDist a b) ^ 4 ≤ (D : ℝ) ^ s := by
    calc
      _ ≤ ((256 : ℝ) ^ (2 * s)) ^ 4 := by gcongr; norm_num
      _ = ((256 : ℝ) ^ 8) ^ s := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := by gcongr; norm_num at D1 ⊢; linarith
  refine ⟨κ, F, l, fun y => Nat.find_min' (ex _) (settled_spread (top y)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z h
    refine Nat.find_min' (ex y) ?_
    have a := spread_ratio hU y z
    have b := r256 (s := 1) (by omega : hammingDist y z ≤ 2 * 1)
    have c := Nat.find_spec (ex z)
    have d : 0 ≤ spread U z := div_nonneg (sq_nonneg _) (mass_pos hU z).le
    calc
      _ ≤ _ := a
      _ ≤ (D : ℝ) ^ 1 * ((D : ℝ) ^ 4 * D ^ l z) := by gcongr
      _ = _ := by ring
  · intro i
    by_cases hi : i ≤ L
    · refine le_trans ?_ (hset i hi)
      refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        intro h
        exact absurd (Nat.find_min' (ex y) (settled_spread h)) (not_le.mpr hy)
    · have : ({y | i < l y} : Finset (W n)) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have : l y ≤ L := Nat.find_min' (ex _) (settled_spread (top y))
        omega
      rw [this]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (exp_pos _).le (by positivity)
  · exact fun i y a ha => (mem_filter.mp ha).2.1
  · intro i hi y hy
    have sp : spread U y ≤ (D : ℝ) ^ 4 * D ^ i :=
      (Nat.find_spec (ex y)).trans (by gcongr; linarith)
    have e : #{a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ x i y a.1} ≤ #(F i y) := by
      refine card_le_card_of_injOn (fun a => (⟨i, by omega⟩, a)) (fun a ha => ?_) ?_
      · simpa [F] using ha
      · intro a _ b _ h; simpa using h
    refine le_trans ?_ (Nat.cast_le.mpr e : ((_ : ℕ) : ℝ) ≤ (#(F i y) : ℝ))
    rw [cnt_prod]
    have xk (c : W n) : x i y c ≤ κ := by
      have a := share_le hU y c
      have b := tn hi
      have s0 := share_nonneg hU y c
      calc x i y c ≤ 16 * (D : ℝ) ^ 4 * n * 1 := by simp only [x]; gcongr
        _ = _ := by simp [κ]
    calc
      _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i - 4 * ((D : ℝ) ^ 4 * D ^ i) := by
        have : (0 : ℝ) < D ^ 4 * D ^ i := by positivity
        linarith
      _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i - √(16 * (D : ℝ) ^ 4 * D ^ i * spread U y) := by
        gcongr
        refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc _ ≤ 16 * (D : ℝ) ^ 4 * D ^ i * ((D : ℝ) ^ 4 * D ^ i) := by gcongr
          _ = _ := by ring
      _ = ∑ c, (x i y c - √(x i y c)) := by
        rw [sum_sub_distrib, sqrt_sum hU y (by positivity)]
        congr 1
        simp only [x]
        rw [← mul_sum, share_sum hU, mul_one]
      _ ≤ _ := sum_le_sum fun c _ => cnt_ge (x0 i y c) (xk c)
  · intro i s y
    let X (c : W n) : ℝ := 16 * (D : ℝ) ^ 4 * D ^ (i + 1) * (D ^ (s + 1) * share U y c)
    let J : Finset (Fin (L + 1)) := {j | (j : ℕ) ≤ i + 1 ∧ i ≤ j + 1}
    have sub : ({a | ∃ z, hammingDist y z ≤ 2 * s ∧ a ∈ win F i z} :
        Finset (Fin (L + 1) × W n × Fin κ)) ⊆
        J ×ˢ ({a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ X a.1} : Finset _) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and, win] at ha
      obtain ⟨z, hz, j, u, hu, h1, h2, haF⟩ := ha
      obtain ⟨rfl, h3⟩ := (mem_filter.mp haF).2
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_univ _, h1, h2⟩, mem_filter.mpr ⟨mem_univ _, h3.trans ?_⟩⟩
      have dis : hammingDist u y ≤ 2 * (s + 1) := by
        have := hammingDist_triangle u z y
        rw [hammingDist_comm u z, hammingDist_comm z y] at this
        omega
      have r := (share_ratio hU u y a.2.1).trans
        (mul_le_mul_of_nonneg_right (r256 dis) (share_nonneg hU y _))
      simp only [x, X]
      have : (1 : ℝ) ≤ D := by linarith
      have := share_nonneg hU u a.2.1
      gcongr
    have hJ : #J ≤ 3 := by
      have : #J ≤ #(Icc (i - 1) (i + 1)) := card_le_card_of_injOn (fun j => (j : ℕ))
        (fun j hj => by
          have := (mem_filter.mp hj).2
          simp only [coe_Icc, Set.mem_Icc]; omega) fun a _ b _ h => Fin.ext h
      refine this.trans ?_
      rw [Nat.card_Icc]; omega
    have hc := card_le_card sub
    rw [card_product] at hc
    have X0 (c) : 0 ≤ X c := by
      have := share_nonneg hU y c
      simp only [X]; positivity
    calc
      _ ≤ (#J : ℝ) * #{a : W n × Fin κ | ((a.2 : ℕ) : ℝ) + 1 ≤ X a.1} := by exact_mod_cast hc
      _ ≤ 3 * ∑ c, X c := by
        rw [cnt_prod]
        refine mul_le_mul (by exact_mod_cast hJ) (sum_le_sum fun c _ => cnt_le (X0 c))
          (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
      _ = 48 * ((D : ℝ) ^ 6 * D ^ i * D ^ s) := by
        simp only [X]
        rw [← mul_sum, ← mul_sum, share_sum hU]; ring
      _ ≤ D * ((D : ℝ) ^ 6 * D ^ i * D ^ s) := by gcongr; linarith
      _ = _ := by ring
  · intro i a
    refine le_trans ?_ (small_ball a.2.1)
    exact_mod_cast card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and, win] at hy ⊢
      obtain ⟨j, u, hu, _, _, haF⟩ := hy
      obtain ⟨hj, h3⟩ := (mem_filter.mp haF).2
      have hjL : j ≤ L := by have := a.1.isLt; omega
      by_contra hn
      push Not at hn
      have m0 := mass_pos hU u
      have big : 1 ≤ 2 * ((D : ℝ) ^ 3 * n) ^ 3 * mass U u := by
        refine (top u).1.trans ?_
        have := tn (le_refl L)
        change 2 * ((D : ℝ) ^ 3 * D ^ L) ^ 3 * mass U u ≤ _
        gcongr
      have one : 1 ≤ 16 * (D : ℝ) ^ 4 * n * share U u a.2.1 := by
        refine le_trans ?_ (h3.trans ?_)
        · linarith [(Nat.cast_nonneg (a.2.2 : ℕ) : (0 : ℝ) ≤ _)]
        · have := share_nonneg hU u a.2.1
          have := tn hjL
          simp only [x]; gcongr
      have U8 : (8 : ℝ) ^ n < U a.2.1 := by exact_mod_cast hU8 a.2.1
      have ag : (agree 16 u a.2.1 : ℝ) ≤ 256 * 7 ^ n := by
        have h1 : (agree 16 u a.2.1 : ℝ) ≤ 16 ^ hammingDist u y * agree 16 y a.2.1 := by
          exact_mod_cast agree_ratio (by norm_num) u y a.2.1
        rw [hammingDist_comm] at h1
        have h3 : (agree 16 y a.2.1 : ℝ) ≤ 7 ^ n := by exact_mod_cast hn.le
        have h2 : (16 : ℝ) ^ hammingDist y u ≤ 16 ^ 2 := by gcongr; norm_num
        calc _ ≤ _ := h1
          _ ≤ (16 : ℝ) ^ 2 * 7 ^ n := by gcongr
          _ = _ := by norm_num
      have sc : score U u a.2.1 ^ 2 ≤ (256 * 7 ^ n) ^ 4 / (8 ^ n) ^ 4 := by
        rw [score, ← pow_mul, div_pow]
        gcongr
      have sh : share U u a.2.1 ≤ score U u a.2.1 ^ 2 * (2 * ((D : ℝ) ^ 3 * n) ^ 3) := by
        rw [share, div_le_iff₀ m0]
        have := sq_nonneg (score U u a.2.1)
        nlinarith
      have h78' : 32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4 < (8 ^ n) ^ 4 := by
        exact_mod_cast h78
      have fin : 16 * (D : ℝ) ^ 4 * n * share U u a.2.1 < 1 := by
        calc
          _ ≤ 16 * (D : ℝ) ^ 4 * n * ((256 * 7 ^ n) ^ 4 / (8 ^ n) ^ 4 *
              (2 * ((D : ℝ) ^ 3 * n) ^ 3)) := by
            gcongr
            exact sh.trans (by gcongr)
          _ = (32 * (D : ℝ) ^ 13 * n ^ 4 * 256 ^ 4 * (7 ^ n) ^ 4) / (8 ^ n) ^ 4 := by
            field_simp; ring
          _ < 1 := by rwa [div_lt_one (by positivity)]
      linarith

end SpanningCube
