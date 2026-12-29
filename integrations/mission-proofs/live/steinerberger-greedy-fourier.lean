-- Archive notice added by solved-conjectures. Prove2Me accepted the following adaptation on 28 December 2026.
-- https://prove2.me/submissions/001f107f-8ff3-4f75-929a-2e4a3c2b99ed
-- @garyholm extended Jaaaayden’s exact frequency formula with dyadic sum
-- estimates to prove the sharp limsup for every greedy sequence.
-- https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/exact_frequency.lean
-- The inherited header refers to the original contribution.
-- End of archive notice.
-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeGreedyFourier.Proof_exact_frequency.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeGreedyFourier

open Prove2MeGreedyFourier

open scoped BigOperators

namespace Prove2MeGreedyFourier.Proof_exact_frequency

lemma bern_add_int (t : ℝ) (k : ℤ) : Prove2MeGreedyFourier.bernoulli (t + k) = Prove2MeGreedyFourier.bernoulli t := by
  simp [Prove2MeGreedyFourier.bernoulli]

lemma bern_double (t : ℝ) : Prove2MeGreedyFourier.bernoulli t + Prove2MeGreedyFourier.bernoulli (t - 1/2) = 1/2 * Prove2MeGreedyFourier.bernoulli (2*t) := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  have ht := Int.floor_add_fract t
  rcases lt_or_ge (Int.fract t) (1/2) with h | h
  · have a : Int.fract (t - 1/2) = Int.fract t + 1/2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊t⌋ - 1, by push_cast; linarith⟩
    have b : Int.fract (2*t) = 2 * Int.fract t := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 2*⌊t⌋, by push_cast; linarith⟩
    simp only [Prove2MeGreedyFourier.bernoulli, a, b]; ring
  · have a : Int.fract (t - 1/2) = Int.fract t - 1/2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⌊t⌋, by linarith⟩
    have b : Int.fract (2*t) = 2 * Int.fract t - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 2*⌊t⌋+1, by push_cast; linarith⟩
    simp only [Prove2MeGreedyFourier.bernoulli, a, b]; ring

lemma energy_double (x : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, ∃ k : ℤ, x (2*i+1) = x (2*i) + 1/2 + k) (t : ℝ) :
    energy x (2*m) t = 1/2 * energy (fun i => 2 * x (2*i)) m (2*t) := by
  induction m with
  | zero => simp [energy]
  | succ m ih =>
    have ih' := ih (fun i hi => h i (by omega))
    obtain ⟨k, hk⟩ := h m (by omega)
    have e : 2 * (m+1) = 2*m+1+1 := by ring
    unfold energy at ih' ⊢
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih', Finset.sum_range_succ, hk]
    have h1 := bern_double (t - x (2*m))
    have h2 := bern_add_int (t - x (2*m) - 1/2) (-k)
    have h3 : t - (x (2*m) + 1/2 + k) = t - x (2*m) - 1/2 + ((-k : ℤ) : ℝ) := by
      push_cast; ring
    have h4 : 2 * t - 2 * x (2*m) = 2 * (t - x (2*m)) := by ring
    rw [h3, h2, h4]
    linarith

lemma pair (x : ℕ → ℝ) (hx : Greedy x) (m : ℕ) :
    ∃ k : ℤ, x (2*m+1) = x (2*m) + 1/2 + k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hE := energy_double x m ih
    have h1 := hx (2*m+1) (by omega) (x (2*m) + 1/2)
    have h2 : energy x (2*m) (x (2*m)) ≤ energy x (2*m) (x (2*m+1)) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp [energy]
      · exact hx (2*m) (by omega) _
    have h3 : energy x (2*m) (x (2*m) + 1/2) = energy x (2*m) (x (2*m)) := by
      rw [hE, hE]
      congr 1
      unfold energy
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← bern_add_int (2 * x (2*m) - 2 * x (2*i)) 1]
      congr 1; push_cast; ring
    have h4 : ∀ t, energy x (2*m+1) t = energy x (2*m) t + Prove2MeGreedyFourier.bernoulli (t - x (2*m)) := by
      intro t; unfold energy; rw [Finset.sum_range_succ]
    rw [h4, h4, h3] at h1
    have h5 : Prove2MeGreedyFourier.bernoulli (x (2*m) + 1/2 - x (2*m)) = -1/12 := by
      have : Int.fract (x (2*m) + 1/2 - x (2*m)) = 1/2 := by
        rw [Int.fract_eq_iff]
        exact ⟨by norm_num, by norm_num, 0, by push_cast; ring⟩
      simp only [Prove2MeGreedyFourier.bernoulli, this]; norm_num
    have h6 : Prove2MeGreedyFourier.bernoulli (x (2*m+1) - x (2*m)) ≤ -1/12 := by linarith
    have h7 : Int.fract (x (2*m+1) - x (2*m)) = 1/2 := by
      simp only [Prove2MeGreedyFourier.bernoulli] at h6
      have : (Int.fract (x (2*m+1) - x (2*m)) - 1/2)^2 = 0 :=
        le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    refine ⟨⌊x (2*m+1) - x (2*m)⌋, ?_⟩
    have := Int.floor_add_fract (x (2*m+1) - x (2*m))
    linarith

lemma greedy_double (x : ℕ → ℝ) (hx : Greedy x) : Greedy (fun i => 2 * x (2*i)) := by
  intro n hn t
  have h := hx (2*n) (by omega) (t/2)
  rw [energy_double x n (fun i _ => pair x hx i), energy_double x n (fun i _ => pair x hx i)] at h
  have e : 2 * (t/2) = t := by ring
  rw [e] at h
  simp only
  linarith

noncomputable def ee (l : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ))

lemma fs_succ (x : ℕ → ℝ) (n l : ℕ) :
    fourierSum x (n+1) l = fourierSum x n l + ee l (x n) := by
  unfold fourierSum ee; rw [Finset.sum_range_succ]

lemma ee_norm (l : ℕ) (t : ℝ) : ‖ee l t‖ = 1 := by
  have : ee l t = Complex.exp (((2 * Real.pi * l * t : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma ee_two (l : ℕ) (t : ℝ) : ee (2*l) t = ee l (2*t) := by
  unfold ee; congr 1; push_cast; ring

lemma ee_int (l : ℕ) (t : ℝ) (k : ℤ) : ee l (t + k) = ee l t := by
  unfold ee
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨l * k, by push_cast; ring⟩

lemma ee_odd (q : ℕ) (t : ℝ) : ee (2*q+1) (t + 1/2) = - ee (2*q+1) t := by
  have : ee (2*q+1) (t+1/2) = Complex.exp (2 * Real.pi * Complex.I * ((2*q+1 : ℕ) : ℂ) * (t : ℂ)
      + Real.pi * Complex.I + (q : ℤ) * (2 * Real.pi * Complex.I)) := by
    unfold ee; congr 1; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_add,
    Complex.exp_pi_mul_I]
  unfold ee; ring

lemma fs_odd (x : ℕ → ℝ) (hx : Greedy x) (q m : ℕ) : fourierSum x (2*m) (2*q+1) = 0 := by
  induction m with
  | zero => simp [fourierSum]
  | succ m ih =>
    obtain ⟨k, hk⟩ := pair x hx m
    have e : 2 * (m+1) = 2*m+1+1 := by ring
    rw [e, fs_succ, fs_succ, ih, hk, ee_int, ee_odd]; ring

lemma fs_even (x : ℕ → ℝ) (hx : Greedy x) (l m : ℕ) :
    fourierSum x (2*m) (2*l) = 2 * fourierSum (fun i => 2 * x (2*i)) m l := by
  induction m with
  | zero => simp [fourierSum]
  | succ m ih =>
    obtain ⟨k, hk⟩ := pair x hx m
    have e : 2 * (m+1) = 2*m+1+1 := by ring
    have e2 : 2 * (x (2*m) + 1/2 + k) = 2 * x (2*m) + ((1 + 2*k : ℤ) : ℝ) := by push_cast; ring
    rw [e, fs_succ, fs_succ, ih, hk, fs_succ, ee_two, ee_two, e2, ee_int]; ring

lemma fs_even' (x : ℕ → ℝ) (hx : Greedy x) (l m : ℕ) :
    fourierSum x (2*m+1) (2*l) = fourierSum (fun i => 2 * x (2*i)) m l
      + fourierSum (fun i => 2 * x (2*i)) (m+1) l := by
  rw [fs_succ, fs_even x hx, fs_succ, ee_two]; ring

def gg (D n : ℕ) : ℕ := min (n % D) (D - n % D)

lemma gg_eq (D n : ℕ) (hD : 0 < D) : (D : ℝ) * distToInteger ((n : ℝ)/D) = gg D n := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hlt := (Nat.mod_lt n hD).le
  unfold distToInteger gg
  rw [Int.fract_div_natCast_eq_div_natCast_mod, mul_min_of_nonneg _ _ hD'.le, Nat.cast_min,
    Nat.cast_sub hlt]
  congr 1 <;> field_simp

lemma gg_even (D m : ℕ) : gg (2*D) (2*m) = 2 * gg D m := by
  unfold gg
  rw [Nat.mul_mod_mul_left]
  omega

lemma gg_odd (E m : ℕ) (hE : 0 < E) :
    gg (2*(2*E)) (2*m+1) = gg (2*E) m + gg (2*E) (m+1) := by
  have hr := Nat.mod_lt m (show 0 < 2*E by omega)
  have h1 : (2*m+1) % (2*(2*E)) = 2 * (m % (2*E)) + 1 := by
    have := Nat.mul_mod_mul_left 2 m (2*E)
    rw [Nat.add_mod, this, Nat.mod_eq_of_lt (show 1 < 2*(2*E) by omega), Nat.mod_eq_of_lt]
    omega
  have h2 : (m+1) % (2*E) = if m % (2*E) + 1 = 2*E then 0 else m % (2*E) + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2*E by omega)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold gg
  rw [h1, h2]
  split_ifs <;> omega

lemma main_aux (l : ℕ) (hl : 0 < l) : ∀ x : ℕ → ℝ, Greedy x → ∀ n : ℕ,
    SameRay ℝ (fourierSum x n l) (fourierSum x (n+1) l) ∧
    ‖fourierSum x n l‖ = gg (2^(padicValNat 2 l+1)) n := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro x hx n
    rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
    · have hq : 0 < q := by omega
      have IH := ih q (by omega) hq _ (greedy_double x hx)
      have hv : padicValNat 2 (2*q) = padicValNat 2 q + 1 := by
        rw [padicValNat.mul (by norm_num) (by omega)]
        simp [add_comm]
      have hp : 2^(padicValNat 2 (2*q)+1) = 2 * (2 * 2^(padicValNat 2 q)) := by
        rw [hv]; ring
      have hp' : 2^(padicValNat 2 q+1) = 2 * 2^(padicValNat 2 q) := by ring
      have hpos : 0 < 2^(padicValNat 2 q) := by positivity
      have two : ∀ z : ℂ, 2 * z = z + z := fun z => by ring
      rw [hp]
      rw [hp'] at IH
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · obtain ⟨r, e⟩ := IH m
        rw [fs_even x hx, fs_even' x hx, gg_even]
        refine ⟨?_, ?_⟩
        · rw [two]
          have := (SameRay.refl (R := ℝ) (fourierSum (fun i => 2 * x (2*i)) m q)).add_right r
          exact this.add_left this
        · rw [norm_mul, e]; simp
      · obtain ⟨r, e⟩ := IH m
        obtain ⟨_, e'⟩ := IH (m+1)
        have h2 : 2*m+1+1 = 2*(m+1) := by ring
        rw [h2, fs_even x hx, fs_even' x hx, gg_odd _ _ hpos]
        refine ⟨?_, ?_⟩
        · rw [two]
          have := r.add_left (SameRay.refl (R := ℝ) (fourierSum (fun i => 2 * x (2*i)) (m+1) q))
          exact this.add_right this
        · rw [r.norm_add, e, e']; push_cast; rfl
    · have hv : padicValNat 2 (2*q+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hv]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [fs_odd x hx]
        refine ⟨SameRay.zero_left _, ?_⟩
        have : gg (2^(0+1)) (2*m) = 0 := by unfold gg; omega
        rw [this]; simp
      · have h2 : 2*m+1+1 = 2*(m+1) := by ring
        rw [h2, fs_odd x hx]
        refine ⟨SameRay.zero_right _, ?_⟩
        have : gg (2^(0+1)) (2*m+1) = 1 := by unfold gg; omega
        rw [this, fs_succ, fs_odd x hx, zero_add, ee_norm]; simp

end Prove2MeGreedyFourier.Proof_exact_frequency

open Prove2MeGreedyFourier.Proof_exact_frequency

theorem Prove2MeGreedyFourier.exact_frequency (x : ℕ → ℝ) (hx : Greedy x) (n l : ℕ) (hl : 0 < l) :
    let d := (2 : ℝ)^(padicValNat 2 l+1)
    ‖fourierSum x n l‖ = d * distToInteger ((n : ℝ)/d) := by
  intro d
  have hd : d = ((2^(padicValNat 2 l+1) : ℕ) : ℝ) := by simp [d]
  rw [hd, gg_eq _ _ (by positivity)]
  exact (main_aux l hl x hx n).2

namespace S263G
open Prove2MeGreedyFourier

noncomputable def aa (n j : ℕ) : ℝ := distToInteger ((n : ℝ) / 2 ^ j)

lemma fract_eq_self_of_lt_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : Int.fract u = u :=
  Int.fract_eq_self.2 ⟨h0, h1⟩

lemma dist_bounds (t : ℝ) : 0 ≤ distToInteger t ∧ distToInteger t ≤ 1/2 := by
  unfold distToInteger
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  constructor
  · exact le_min h0 (by linarith)
  · rcases le_or_gt (Int.fract t) (1/2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)

lemma aa_bounds (n j : ℕ) : 0 ≤ aa n j ∧ aa n j ≤ 1/2 := dist_bounds _

lemma aa_zero (n : ℕ) : aa n 0 = 0 := by
  unfold aa distToInteger
  simp [Int.fract_natCast]

lemma fract_two_mul (u : ℝ) : Int.fract (2 * u) = if Int.fract u < 1/2 then 2 * Int.fract u else 2 * Int.fract u - 1 := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  have hu : 2 * u = Int.fract u * 2 + ((2 * ⌊u⌋ : ℤ) : ℝ) := by
    have := Int.floor_add_fract u
    push_cast
    linarith
  rw [hu, Int.fract_add_intCast]
  split_ifs with h
  · rw [mul_comm (Int.fract u) 2]
    exact fract_eq_self_of_lt_one (u := 2 * Int.fract u) (by linarith) (by linarith)
  · have hh : 1/2 ≤ Int.fract u := not_lt.1 h
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, 1, ?_⟩
    push_cast; ring

lemma aa_rel (n j : ℕ) : aa n j = min (2 * aa n (j+1)) (1 - 2 * aa n (j+1)) := by
  set u := Int.fract ((n : ℝ) / 2 ^ (j+1)) with hu
  have h0 : 0 ≤ u := Int.fract_nonneg _
  have h1 : u < 1 := Int.fract_lt_one _
  have hdiv : (n : ℝ) / 2 ^ j = 2 * ((n : ℝ) / 2 ^ (j+1)) := by
    rw [pow_succ]; field_simp
  have hf : Int.fract ((n : ℝ) / 2 ^ j) = Int.fract (2 * u) := by
    rw [hdiv, hu]
    conv_lhs => rw [show 2 * ((n : ℝ) / 2 ^ (j+1)) = 2 * Int.fract ((n : ℝ) / 2 ^ (j+1)) + ((2 * ⌊(n : ℝ) / 2 ^ (j+1)⌋ : ℤ) : ℝ) by
      have := Int.floor_add_fract ((n : ℝ) / 2 ^ (j+1)); push_cast; linarith]
    rw [Int.fract_add_intCast]
  have L : aa n j = min (Int.fract (2 * u)) (1 - Int.fract (2 * u)) := by
    unfold aa distToInteger; rw [hf]
  have R : aa n (j+1) = min u (1 - u) := by
    unfold aa distToInteger; rw [← hu]
  have hfu : Int.fract u = u := fract_eq_self_of_lt_one h0 h1
  rw [L, R, fract_two_mul, hfu]
  split_ifs with h
  · rw [min_eq_left (by linarith : u ≤ 1 - u)]
  · have h' : 1/2 ≤ u := not_lt.1 h
    rw [min_eq_right (by linarith : 1 - u ≤ u)]
    apply le_antisymm
    · apply le_min
      · have := min_le_right (2 * u - 1) (1 - (2 * u - 1)); linarith
      · have := min_le_left (2 * u - 1) (1 - (2 * u - 1)); linarith
    · apply le_min
      · have := min_le_right (2 * (1 - u)) (1 - 2 * (1 - u)); linarith
      · have := min_le_left (2 * (1 - u)) (1 - 2 * (1 - u)); linarith

lemma aa_step (n j : ℕ) : 2 * aa n (j+1) + aa n j ≤ 1 := by
  rw [aa_rel n j]
  have := min_le_right (2 * aa n (j+1)) (1 - 2 * aa n (j+1))
  linarith

lemma aa_sum_le_aux (n K : ℕ) : 3 * ∑ j ∈ Finset.Icc 1 K, aa n j ≤ K + aa n K := by
  induction K with
  | zero => simp [aa_zero]
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := aa_step n K
    push_cast
    linarith

lemma aa_sum_le (n K : ℕ) : ∑ j ∈ Finset.Icc 1 K, aa n j ≤ K / 3 + 1/6 := by
  have h := aa_sum_le_aux n K
  have hb := (aa_bounds n K).2
  linarith

end S263G

namespace S263G
open Prove2MeGreedyFourier

lemma ws_eq (x : ℕ → ℝ) (hx : Greedy x) (n : ℕ) :
    weightedSum x n = ∑ l ∈ Finset.Icc 1 n, 2 * aa n (padicValNat 2 l + 1) / ((l / 2 ^ padicValNat 2 l : ℕ) : ℝ) := by
  unfold weightedSum
  have hI : ∑ l ∈ Finset.Icc 1 n, 2 * aa n (padicValNat 2 l + 1) / ((l / 2 ^ padicValNat 2 l : ℕ) : ℝ)
      = ∑ j ∈ Finset.range n, 2 * aa n (padicValNat 2 (j+1) + 1) / (((j+1) / 2 ^ padicValNat 2 (j+1) : ℕ) : ℝ) := by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) by ext i; simp [Finset.mem_Icc, Finset.mem_Ico]]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
  rw [hI]
  apply Finset.sum_congr rfl
  intro j _
  set l := j + 1
  have hl : 0 < l := by omega
  have hex := Prove2MeGreedyFourier.exact_frequency x hx n l hl
  simp only at hex
  rw [hex]
  set k := padicValNat 2 l
  have hdvd : 2 ^ k ∣ l := pow_padicValNat_dvd
  have hq : l = 2 ^ k * (l / 2 ^ k) := (Nat.mul_div_cancel' hdvd).symm
  have hqpos : 0 < l / 2 ^ k := Nat.div_pos (Nat.le_of_dvd hl hdvd) (by positivity)
  unfold aa
  have hcast : ((l : ℕ) : ℝ) = (2 : ℝ) ^ k * ((l / 2 ^ k : ℕ) : ℝ) := by
    conv_lhs => rw [hq]
    push_cast; ring
  rw [hcast]
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [h2]
  have hq' : ((l / 2 ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

end S263G

namespace S263G

lemma padic_le (l : ℕ) (hl : 0 < l) : padicValNat 2 l ≤ l :=
  (Nat.lt_two_pow_self (n := padicValNat 2 l)).le.trans (Nat.le_of_dvd hl pow_padicValNat_dvd)

lemma group (n : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ Finset.Icc 1 n, 2 * aa n (padicValNat 2 l + 1) / ((l / 2 ^ padicValNat 2 l : ℕ) : ℝ) =
    ∑ k ∈ Finset.range (n+1), 2 * aa n (k+1) * ∑ q ∈ (Finset.Icc 1 (n / 2 ^ k)).filter (fun q => ¬ 2 ∣ q), ((q : ℝ))⁻¹ := by
  have hmaps : ∀ l ∈ Finset.Icc 1 n, padicValNat 2 l ∈ Finset.range (n+1) := by
    intro l hl
    have h1 := (Finset.mem_Icc.1 hl).1
    have h2 := (Finset.mem_Icc.1 hl).2
    have := padic_le l (by omega)
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  -- bijection with odd q
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun l => l / 2 ^ k) (fun q => 2 ^ k * q) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
    obtain ⟨hl', hk⟩ := hl
    obtain ⟨hl1, hl2⟩ := hl'
    have hdvd : 2 ^ k ∣ l := by rw [← hk]; exact pow_padicValNat_dvd
    have hqpos : 1 ≤ l / 2 ^ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
    refine ⟨⟨hqpos, Nat.div_le_div_right hl2⟩, ?_⟩
    intro hd
    have : 2 ^ (k+1) ∣ l := by
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_⟩
      rw [pow_succ]
      have := Nat.mul_div_cancel' hdvd
      calc l = 2 ^ k * (l / 2 ^ k) := this.symm
        _ = 2 ^ k * (2 * c) := by rw [hc]
        _ = 2 ^ k * 2 * c := by ring
    have hl0 : l ≠ 0 := by omega
    have := (padicValNat_dvd_iff_le hl0).1 this
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨hq', hodd⟩ := hq
    obtain ⟨hq1, hq2⟩ := hq'
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hle : 2 ^ k * q ≤ n := by
      have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).1 hq2
      rw [mul_comm] at this
      exact this
    refine ⟨⟨?_, hle⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (by positivity)
    · rw [padicValNat.mul (by positivity) (by omega)]
      rw [padicValNat.prime_pow]
      have : padicValNat 2 q = 0 := padicValNat.eq_zero_of_not_dvd hodd
      omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨hl', hk⟩ := hl
    obtain ⟨hl1, hl2⟩ := hl'
    have hdvd : 2 ^ k ∣ l := by rw [← hk]; exact pow_padicValNat_dvd
    exact Nat.mul_div_cancel' hdvd
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    exact Nat.mul_div_cancel_left q (by positivity)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [hl.2]
    rw [div_eq_mul_inv]

end S263G

namespace S263G

noncomputable def oddH (m : ℕ) : ℝ := ∑ q ∈ (Finset.Icc 1 m).filter (fun q => ¬ 2 ∣ q), ((q : ℝ))⁻¹

lemma oddH_eq (m : ℕ) : oddH m = (harmonic m : ℝ) - (1/2) * (harmonic (m / 2) : ℝ) := by
  unfold oddH
  have hsplit : ∑ q ∈ Finset.Icc 1 m, ((q : ℝ))⁻¹ =
      ∑ q ∈ (Finset.Icc 1 m).filter (fun q => ¬ 2 ∣ q), ((q : ℝ))⁻¹ +
      ∑ q ∈ (Finset.Icc 1 m).filter (fun q => 2 ∣ q), ((q : ℝ))⁻¹ := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun q => 2 ∣ q) (fun q => ((q : ℝ))⁻¹)
    linarith
  have heven : ∑ q ∈ (Finset.Icc 1 m).filter (fun q => 2 ∣ q), ((q : ℝ))⁻¹ = (1/2) * (harmonic (m/2) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun q => q / 2) (fun i => 2 * i) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨h1, h2⟩, hd⟩ := hq
      have : 1 ≤ q / 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by norm_num)
      exact ⟨this, Nat.div_le_div_right h2⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      refine ⟨⟨by omega, ?_⟩, ⟨i, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 hi.2
      omega
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact Nat.mul_div_cancel' hq.2
    · intro i hi
      exact Nat.mul_div_cancel_left i (by norm_num)
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨c, hc⟩ := hq.2
      have : q / 2 = c := by omega
      rw [this]
      have hq2 : (q : ℝ) = 2 * c := by exact_mod_cast hc
      rw [hq2]
      ring
  have hall : ∑ q ∈ Finset.Icc 1 m, ((q : ℝ))⁻¹ = (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  linarith [hsplit, heven, hall]

end S263G

namespace S263G

lemma oddH_nonneg (m : ℕ) : 0 ≤ oddH m := by
  unfold oddH
  apply Finset.sum_nonneg
  intro q _
  positivity

lemma harmonic_real_le (m : ℕ) : (harmonic m : ℝ) ≤ 1 + Real.log m := by
  exact_mod_cast harmonic_le_one_add_log m

lemma log_le_harmonic_real (m : ℕ) : Real.log (m + 1) ≤ (harmonic m : ℝ) := by
  have := log_add_one_le_harmonic m
  push_cast at this
  exact this

lemma oddH_upper (m : ℕ) (hm : 1 ≤ m) : oddH m ≤ (1/2) * Real.log m + 2 := by
  rw [oddH_eq]
  have h1 := harmonic_real_le m
  -- lower bound on harmonic (m/2)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  rcases Nat.eq_zero_or_pos (m / 2) with hz | hp
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [hz, harmonic_zero]
    have hh : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
    norm_num
  · have h2 := log_le_harmonic_real (m / 2)
    have hfloor : (m : ℝ) / 2 ≤ ((m / 2 : ℕ) : ℝ) + 1 := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog : Real.log m - Real.log 2 ≤ Real.log (((m / 2 : ℕ) : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      apply Real.log_le_log (by positivity)
      linarith
    have hhalf : 0 ≤ (harmonic (m/2) : ℝ) := by
      have : (0 : ℚ) ≤ harmonic (m/2) := by
        rw [harmonic_eq_sum_Icc]
        apply Finset.sum_nonneg
        intro i _
        positivity
      exact_mod_cast this
    push_cast at h2
    nlinarith

end S263G

namespace S263G
open Prove2MeGreedyFourier

lemma floor_log_bound (n k : ℕ) (h : 1 ≤ n / 2 ^ k) :
    Real.log ((n / 2 ^ k : ℕ) : ℝ) ≤ Real.log n - k * Real.log 2 := by
  have hpos : 0 < n / 2 ^ k := h
  have hn : 0 < n := by
    by_contra hc
    push Not at hc
    have : n = 0 := by omega
    subst this
    simp at h
  have hle : ((n / 2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) / 2 ^ k := by
    have := (Nat.cast_div_le (m := n) (n := 2 ^ k) (α := ℝ))
    push_cast at this
    exact this
  have h1 : Real.log ((n / 2 ^ k : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 2 ^ k) :=
    Real.log_le_log (by exact_mod_cast hpos) hle
  rw [Real.log_div (by exact_mod_cast hn.ne') (by positivity), Real.log_pow] at h1
  exact h1

lemma two_oddH_upper (n k : ℕ) (h : 1 ≤ n / 2 ^ k) :
    2 * oddH (n / 2 ^ k) ≤ Real.log n - k * Real.log 2 + 4 := by
  have := oddH_upper (n / 2 ^ k) h
  have := floor_log_bound n k h
  linarith

lemma W_upper_sum (x : ℕ → ℝ) (hx : Greedy x) (n : ℕ) (hn : 1 ≤ n) :
    weightedSum x n ≤ ∑ k ∈ Finset.range (n+1),
      aa n (k+1) * (if 1 ≤ n / 2 ^ k then Real.log n - k * Real.log 2 + 4 else 0) := by
  rw [ws_eq x hx n, group n hn]
  apply Finset.sum_le_sum
  intro k _
  change 2 * aa n (k+1) * oddH (n / 2 ^ k) ≤ _
  have ha := (aa_bounds n (k+1)).1
  by_cases h : 1 ≤ n / 2 ^ k
  · rw [if_pos h]
    have := two_oddH_upper n k h
    nlinarith
  · rw [if_neg h]
    have hz : n / 2 ^ k = 0 := Nat.lt_one_iff.1 (Nat.lt_of_not_ge h)
    rw [hz]
    simp [oddH]

end S263G

namespace S263G

lemma active_iff (n k : ℕ) (hn : 1 ≤ n) : 1 ≤ n / 2 ^ k ↔ 2 ^ k ≤ n := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  simp

lemma active_range (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n+1),
      aa n (k+1) * (if 1 ≤ n / 2 ^ k then Real.log n - k * Real.log 2 + 4 else 0) =
    ∑ k ∈ Finset.range (Nat.log 2 n + 1),
      aa n (k+1) * (Real.log n - k * Real.log 2 + 4) := by
  have hsub : Finset.range (Nat.log 2 n + 1) ⊆ Finset.range (n+1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ Nat.log 2 n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    have hpow : 2 ^ k ≤ n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).1 hk'
    rw [if_pos ((active_iff n k hn).2 hpow)]
  · intro k hk hk'
    have hk1 : ¬ k < Nat.log 2 n + 1 := by simpa [Finset.mem_range] using hk'
    have hk2 : Nat.log 2 n < k := by omega
    have : ¬ 2 ^ k ≤ n := by
      intro h
      have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h
      omega
    rw [if_neg (fun h => this ((active_iff n k hn).1 h))]
    ring

end S263G
namespace S263G

lemma abel_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (Nat.log 2 n + 1), aa n (k+1) * (Real.log n - k * Real.log 2) ≤
      (Real.log n) ^ 2 / (6 * Real.log 2) + Real.log n + 1 := by
  set L := Nat.log 2 n
  set M := L + 1
  -- reindex j = k+1
  have hre : ∑ k ∈ Finset.range M, aa n (k+1) * (Real.log n - k * Real.log 2) =
      ∑ j ∈ Finset.Icc 1 M, aa n j * (Real.log n - (j - 1) * Real.log 2) := by
    rw [show Finset.Icc 1 M = Finset.Ico 1 (M+1) by ext i; simp [Finset.mem_Icc, Finset.mem_Ico]]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
    simp
  rw [hre]
  -- weights
  let w : ℕ → ℝ := fun j => Real.log n - ((j : ℝ) - 1) * Real.log 2
  have hw : ∀ j ∈ Finset.Icc 1 M, (Real.log n - ((j - 1 : ℕ) : ℝ) * Real.log 2) = w j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    simp only [w]
    rw [Nat.cast_sub hj1]
    push_cast
    ring
  -- partial sums
  let A : ℕ → ℝ := fun j => ∑ i ∈ Finset.Icc 1 j, aa n i
  have hA : ∀ j, A j ≤ (j : ℝ) / 3 + 1/6 := fun j => aa_sum_le n j
  have hA0 : A 0 = 0 := by simp [A]
  have hAnn : ∀ j, 0 ≤ A j := by
    intro j
    apply Finset.sum_nonneg
    intro i _
    exact (aa_bounds n i).1
  -- summation by parts
  have habel : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, aa n j * w j =
      A M * w M + ∑ j ∈ Finset.Icc 1 (M-1), A j * (w j - w (j+1)) := by
    intro M
    induction M with
    | zero => simp [hA0]
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        simp [hA0]
        have : A 1 = aa n 1 := by simp [A]
        rw [this]
        left; rfl
      · rw [ih]
        have hAM : A (M+1) = A M + aa n (M+1) := by
          simp only [A]
          rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hAM]
        have hsub : M + 1 - 1 = M := by omega
        rw [hsub]
        have hsub2 : M - 1 + 1 = M := by omega
        have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M-1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega)]
        ring
  rw [habel M]
  -- differences
  have hwd : ∀ j, w j - w (j+1) = Real.log 2 := by
    intro j
    simp only [w]
    push_cast
    ring
  simp_rw [hwd]
  rw [← Finset.sum_mul]
  -- bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have : Real.log ((2 : ℝ) ^ L) ≤ Real.log n := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpow
    rwa [Real.log_pow] at this
  have hwM : 0 ≤ w M := by
    simp only [w, M]
    push_cast
    have : ((L : ℝ) + 1 - 1) * Real.log 2 = L * Real.log 2 := by ring
    rw [this]
    linarith
  have hAM := hA M
  have hsumA : ∑ j ∈ Finset.Icc 1 (M-1), A j ≤ ∑ j ∈ Finset.Icc 1 (M-1), ((j : ℝ) / 3 + 1/6) :=
    Finset.sum_le_sum fun j _ => hA j
  have hmain : A M * w M + (∑ j ∈ Finset.Icc 1 (M-1), A j) * Real.log 2 ≤
      ((M : ℝ) / 3 + 1/6) * w M + (∑ j ∈ Finset.Icc 1 (M-1), ((j : ℝ) / 3 + 1/6)) * Real.log 2 := by
    have h1 : A M * w M ≤ ((M : ℝ) / 3 + 1/6) * w M := mul_le_mul_of_nonneg_right hAM hwM
    have h2 : (∑ j ∈ Finset.Icc 1 (M-1), A j) * Real.log 2 ≤ (∑ j ∈ Finset.Icc 1 (M-1), ((j : ℝ) / 3 + 1/6)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsumA hlog2.le
    linarith
  refine le_trans hmain ?_
  -- compute the comparison sum
  have hM1 : M - 1 = L := by omega
  rw [hM1]
  have hsumj : ∑ j ∈ Finset.Icc 1 L, ((j : ℝ) / 3 + 1/6) = (L : ℝ) * (L + 1) / 6 + (L : ℝ) / 6 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    have hs : ∑ j ∈ Finset.Icc 1 L, (j : ℝ) = (L : ℝ) * (L + 1) / 2 := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    rw [hs]
    simp [Nat.card_Icc]
    ring
  rw [hsumj]
  simp only [w, M]
  push_cast
  have hwM' : Real.log n - ((L : ℝ) + 1 - 1) * Real.log 2 = Real.log n - L * Real.log 2 := by ring
  rw [hwM']
  set t := Real.log n
  set l2 := Real.log 2
  have hL' : (L : ℝ) * l2 ≤ t := hL
  have hL0 : (0 : ℝ) ≤ L := by positivity
  -- ((L+1)/3 + 1/6) * (t - L l2) + (L(L+1)/6 + L/6) * l2
  have hgap : 0 ≤ t - L * l2 := by linarith
  have hup : t < (L + 1) * l2 := by
    have hpow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have : Real.log n < Real.log ((2 : ℝ) ^ (L+1)) := by
      apply Real.log_lt_log (by exact_mod_cast hn)
      exact_mod_cast hpow
    rw [Real.log_pow] at this; simpa [t, l2] using this
  have hl2 : l2 ≠ 0 := hlog2.ne'
  have key : 6 * l2 * (((↑L + 1) / 3 + 1 / 6) * (t - ↑L * l2) + (↑L * (↑L + 1) / 6 + ↑L / 6) * l2) ≤
      6 * l2 * (t ^ 2 / (6 * l2) + t + 1) := by
    field_simp
    nlinarith [hgap, hlog2, hlogn, hL0, sq_nonneg (t - ↑L * l2), mul_nonneg hlog2.le hlogn, mul_nonneg hlog2.le hL0]
  nlinarith [key, hlog2]

end S263G

namespace S264G
open Prove2MeGreedyFourier S263G

def nn (m : ℕ) : ℕ := ∑ i ∈ Finset.range (m+1), 4^i

lemma three_nn (m : ℕ) : 3 * nn m + 1 = 4^(m+1) := by
  induction m with
  | zero => simp [nn]
  | succ m ih =>
    unfold nn at ih ⊢
    rw [Finset.sum_range_succ]
    ring_nf
    ring_nf at ih
    linarith

lemma nn_pos (m : ℕ) : 1 ≤ nn m := by
  unfold nn
  calc 1 = 4^0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i => 4^i) (fun i _ => by positivity) (by simp)

lemma nn_bounds (m : ℕ) : 2^(2*m) ≤ nn m ∧ nn m < 2^(2*m+1) := by
  have h := three_nn m
  have e1 : 4^(m+1) = 4 * 2^(2*m) := by rw [pow_succ, mul_comm, pow_mul]; norm_num
  have e2 : 2^(2*m+1) = 2 * 2^(2*m) := by ring
  have p : 1 ≤ 2^(2*m) := Nat.one_le_two_pow
  rw [e1] at h
  omega

lemma log_nn (m : ℕ) : Nat.log 2 (nn m) = 2*m := by
  obtain ⟨h1, h2⟩ := nn_bounds m
  apply Nat.le_antisymm
  · have := (Nat.log_lt_iff_lt_pow (by norm_num) (by have := nn_pos m; omega)).2 h2
    omega
  · exact (Nat.le_log_iff_pow_le (by norm_num) (by have := nn_pos m; omega)).2 h1

lemma nn_mod (m j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2*m+1) : nn m % 2^j = ∑ i ∈ Finset.range ((j+1)/2), 4^i := by
  unfold nn
  have hsub : Finset.range ((j+1)/2) ⊆ Finset.range (m+1) := by
    intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  rw [← Finset.sum_sdiff hsub]
  have hdvd : 2^j ∣ ∑ i ∈ Finset.range (m+1) \ Finset.range ((j+1)/2), 4^i := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
    have : 4^i = 2^(2*i) := by rw [pow_mul]; norm_num
    rw [this]
    exact pow_dvd_pow 2 (by omega)
  have hlt : ∑ i ∈ Finset.range ((j+1)/2), 4^i < 2^j := by
    have h3 : 3 * ∑ i ∈ Finset.range ((j+1)/2), 4^i + 1 = 4^((j+1)/2) := by
      have := three_nn ((j+1)/2 - 1)
      unfold nn at this
      rwa [show (j+1)/2 - 1 + 1 = (j+1)/2 by omega] at this
    have e : 4^((j+1)/2) ≤ 2^(j+1) := by
      have : 4^((j+1)/2) = 2^(2*((j+1)/2)) := by rw [pow_mul]; norm_num
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2^(j+1) = 2 * 2^j := by ring
    have p : 1 ≤ 2^j := Nat.one_le_two_pow
    by_contra hc
    push Not at hc
    have h4 := Nat.mul_le_mul_left 3 hc
    generalize ∑ i ∈ Finset.range ((j+1)/2), 4^i = S at h3 h4 ⊢
    generalize 4^((j+1)/2) = A at h3 e
    generalize 2^j = B at e2 p h4 hc
    omega
  rw [add_comm, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma fract_div_pow (n j : ℕ) : Int.fract ((n : ℝ) / 2^j) = ((n % 2^j : ℕ) : ℝ) / 2^j := by
  have h : (n : ℝ) / 2^j = ((n % 2^j : ℕ) : ℝ) / 2^j + ((n / 2^j : ℕ) : ℝ) := by
    have := Nat.div_add_mod n (2^j)
    have h' : (n : ℝ) = ((2^j : ℕ) : ℝ) * ((n / 2^j : ℕ) : ℝ) + ((n % 2^j : ℕ) : ℝ) := by
      exact_mod_cast this.symm
    have hp : ((2^j : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h']
    push_cast
    field_simp
    ring
  rw [h, Int.fract_add_natCast]
  apply Int.fract_eq_self.2
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    have := Nat.mod_lt n (show 0 < 2^j by positivity)
    exact_mod_cast this

lemma sum4_even (t : ℕ) : ((∑ i ∈ Finset.range t, 4^i : ℕ) : ℝ) = ((4:ℝ)^t - 1)/3 := by
  have h := three_nn (t - 1)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · unfold nn at h
    rw [show t - 1 + 1 = t by omega] at h
    have h' : 3 * ((∑ i ∈ Finset.range t, 4^i : ℕ) : ℝ) + 1 = (4:ℝ)^t := by exact_mod_cast h
    nlinarith

lemma aa_nn_even (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    aa (nn m) (2*t) = (1 - 1/2^(2*t))/3 := by
  unfold aa distToInteger
  rw [fract_div_pow, nn_mod m (2*t) (by omega) (by omega)]
  rw [show (2*t+1)/2 = t by omega, sum4_even]
  have h4 : (4:ℝ)^t = 2^(2*t) := by rw [pow_mul]; norm_num
  have hp : (1:ℝ) ≤ 2^(2*t) := one_le_pow₀ (by norm_num)
  have hp0 : (0:ℝ) < 2^(2*t) := by positivity
  have hfr : (((4:ℝ)^t - 1)/3) / 2^(2*t) = (1 - 1/2^(2*t))/3 := by
    rw [h4]; field_simp
  rw [hfr]
  have hle : ((1:ℝ) - 1/2^(2*t))/3 ≤ 1/2 := by
    have : 0 ≤ 1/2^(2*t) := by positivity
    have h2 : (1:ℝ)/2^(2*t) ≤ 1 := (div_le_one hp0).2 hp
    rw [div_le_iff₀ (show (0:ℝ) < 3 by norm_num)]
    have hinv : (0:ℝ) ≤ (2^(2*t))⁻¹ := by positivity
    have e : (1:ℝ)/2^(2*t) = (2^(2*t))⁻¹ := one_div _
    linarith
  have hnn : (0:ℝ) ≤ ((1:ℝ) - 1/2^(2*t))/3 := by
    have h2 : (1:ℝ)/2^(2*t) ≤ 1 := (div_le_one hp0).2 hp
    exact div_nonneg (by linarith) (by norm_num)
  rw [min_eq_left (by linarith)]

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma aa_nn_odd (m t : ℕ) (htm : t ≤ m) :
    aa (nn m) (2*t+1) = (1 + 1/2^(2*t+1))/3 := by
  unfold aa distToInteger
  rw [fract_div_pow, nn_mod m (2*t+1) (by omega) (by omega)]
  rw [show (2*t+1+1)/2 = t+1 by omega, sum4_even]
  have h4 : (4:ℝ)^(t+1) = 2 * 2^(2*t+1) := by
    have : (4:ℝ)^t = 2^(2*t) := by rw [pow_mul]; norm_num
    rw [pow_succ', this, pow_succ]; ring
  have hp0 : (0:ℝ) < 2^(2*t+1) := by positivity
  have hfr : (((4:ℝ)^(t+1) - 1)/3) / 2^(2*t+1) = (2 - 1/2^(2*t+1))/3 := by
    rw [h4]; field_simp
  rw [hfr]
  have hinv0 : (0:ℝ) < 1/2^(2*t+1) := by positivity
  have hinv1 : (1:ℝ)/2^(2*t+1) ≤ 1/2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]
    have : (2:ℝ)^1 ≤ 2^(2*t+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hhalf : (1:ℝ)/2 ≤ (2 - 1/2^(2*t+1))/3 := by
    rw [le_div_iff₀ (show (0:ℝ) < 3 by norm_num)]
    have hinv : (0:ℝ) ≤ (2^(2*t+1))⁻¹ := by positivity
    have e : (1:ℝ)/2^(2*t+1) = (2^(2*t+1))⁻¹ := one_div _
    have e2 : (1:ℝ)/2 * 3 = 3/2 := by norm_num
    linarith [e2]
  rw [min_eq_right (by linarith)]
  ring

lemma aa_nn_lower (m j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2*m+1) :
    (1:ℝ)/3 - 1/(3 * 2^j) ≤ aa (nn m) j := by
  have hp0 : (0:ℝ) < 2^j := by positivity
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hjt : j = 2*t := by omega
    subst hjt
    rw [aa_nn_even m t (by omega) (by omega)]
    have : (1:ℝ)/(3 * 2^(2*t)) = (1/2^(2*t))/3 := by field_simp
    rw [this]
    linarith
  · subst ht
    rw [aa_nn_odd m t (by omega)]
    have : (0:ℝ) ≤ 1/(3 * 2^(2*t+1)) := by positivity
    have : (0:ℝ) ≤ 1/2^(2*t+1) := by positivity
    linarith

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma oddH_lower (M : ℕ) (hM : 1 ≤ M) : (1/2) * Real.log M - 1 ≤ oddH M := by
  rw [oddH_eq]
  have h1 : Real.log ((M : ℝ) + 1) ≤ (harmonic M : ℝ) := log_le_harmonic_real M
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : Real.log M ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log hM0 (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  rcases Nat.eq_zero_or_pos (M / 2) with hz | hp
  · rw [hz, harmonic_zero]
    have hM1 : M = 1 := by omega
    subst hM1
    simp
  · have h2 : (harmonic (M/2) : ℝ) ≤ 1 + Real.log ((M/2 : ℕ) : ℝ) := harmonic_real_le _
    have hle : ((M/2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : ((M/2 : ℕ) : ℝ) ≤ ((M : ℝ) / ((2:ℕ) : ℝ)) := Nat.cast_div_le
      simpa using this
    have hpos : (0:ℝ) < ((M/2 : ℕ) : ℝ) := by exact_mod_cast hp
    have hlog : Real.log ((M/2 : ℕ) : ℝ) ≤ Real.log M - Real.log 2 := by
      rw [← Real.log_div hM0.ne' (by norm_num)]
      exact Real.log_le_log hpos hle
    have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith

lemma floor_lower (n k : ℕ) (h : 2 ≤ n / 2^k) :
    Real.log n - k * Real.log 2 - Real.log 2 ≤ Real.log ((n / 2^k : ℕ) : ℝ) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at h
    · exact h
  have hfl : (n : ℝ) / 2^k < ((n / 2^k : ℕ) : ℝ) + 1 := by
    have := Nat.lt_mul_div_succ n (show 0 < 2^k by positivity)
    have h' : (n : ℝ) < ((2^k : ℕ) : ℝ) * (((n / 2^k : ℕ) : ℝ) + 1) := by exact_mod_cast this
    rw [div_lt_iff₀ (by positivity)]
    push_cast at h'
    linarith
  have hM2 : (2:ℝ) ≤ ((n / 2^k : ℕ) : ℝ) := by exact_mod_cast h
  have hhalf : (n : ℝ) / 2^k / 2 ≤ ((n / 2^k : ℕ) : ℝ) := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log ((n : ℝ) / 2^k / 2) ≤ Real.log ((n / 2^k : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hhalf
  rw [Real.log_div (by positivity) (by norm_num), Real.log_div hnpos.ne' (by positivity), Real.log_pow] at h1
  linarith

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma ws_group (x : ℕ → ℝ) (hx : Greedy x) (n : ℕ) (hn : 1 ≤ n) :
    weightedSum x n = ∑ k ∈ Finset.range (n+1), 2 * aa n (k+1) * oddH (n / 2^k) := by
  rw [ws_eq x hx n, group n hn]
  rfl

lemma term_nonneg (n k : ℕ) : 0 ≤ 2 * aa n (k+1) * oddH (n / 2^k) := by
  have := (aa_bounds n (k+1)).1
  have := oddH_nonneg (n / 2^k)
  positivity

lemma nn_div_ge_two (m k : ℕ) (hm : 1 ≤ m) (hk : k + 1 ≤ 2*m) : 2 ≤ nn m / 2^k := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have h1 := (nn_bounds m).1
  have h2 : 2 * 2^k ≤ 2^(2*m) := by
    calc 2 * 2^k = 2^(k+1) := by ring
      _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by norm_num) hk
  omega

lemma term_lower (m k : ℕ) (hm : 1 ≤ m) (hk : k + 1 ≤ 2*m) :
    (1/3) * (Real.log (nn m) - k * Real.log 2) - 1 - (Real.log (nn m) + 4) / 2^(k+1)
      ≤ 2 * aa (nn m) (k+1) * oddH (nn m / 2^k) := by
  set n := nn m with hndef
  have hM2 : 2 ≤ n / 2^k := nn_div_ge_two m k hm hk
  have hM1 : 1 ≤ n / 2^k := by omega
  have hnpos : 1 ≤ n := nn_pos m
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- a lower bound
  have ha : (1:ℝ)/3 - 1/(3 * 2^(k+1)) ≤ aa n (k+1) := by
    have := aa_nn_lower m (k+1) (by omega) (by omega)
    push_cast at this
    exact this
  have hO_lo : (1/2) * Real.log ((n / 2^k : ℕ) : ℝ) - 1 ≤ oddH (n / 2^k) := oddH_lower _ hM1
  have hfl := floor_lower n k hM2
  have hO_hi : oddH (n / 2^k) ≤ (1/2) * Real.log n + 2 := by
    have h1 := oddH_upper (n / 2^k) hM1
    have h2 := floor_log_bound n k hM1
    have : (0:ℝ) ≤ k * Real.log 2 := by positivity
    linarith
  have hO0 := oddH_nonneg (n / 2^k)
  set a := aa n (k+1)
  set O := oddH (n / 2^k)
  have hpow : (0:ℝ) < 2^(k+1) := by positivity
  -- main
  have hmain : (2/3) * O - (2/3) * (1 / 2^(k+1)) * O ≤ 2 * a * O := by
    have hcoef : (2:ℝ)/3 - (2/3) * (1/2^(k+1)) ≤ 2 * a := by
      have : (1:ℝ)/(3 * 2^(k+1)) = (1/3) * (1/2^(k+1)) := by field_simp
      rw [this] at ha
      linarith
    nlinarith
  have hOlo2 : (1/2) * (Real.log n - k * Real.log 2 - Real.log 2) - 1 ≤ O := by linarith
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hstep : (1/3) * (Real.log n - k * Real.log 2) - 1 ≤ (2/3) * O := by
    have hk0 : (0:ℝ) ≤ k := by positivity
    nlinarith
  have herr : (2/3) * (1 / 2^(k+1)) * O ≤ (Real.log n + 4) / 2^(k+1) := by
    have hc : (0:ℝ) ≤ (2/3) * (1 / 2^(k+1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hO_hi hc
    have h2 : (2/3) * (1 / 2^(k+1)) * ((1/2) * Real.log n + 2) ≤ (Real.log n + 4) / 2^(k+1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv : (0:ℝ) ≤ ((2:ℝ)^(k+1))⁻¹ := by positivity
      have e : (1:ℝ)/2^(k+1) = ((2:ℝ)^(k+1))⁻¹ := one_div _
      have h3 : (3:ℝ)⁻¹ = 1/3 := by norm_num
      rw [h3]
      ring_nf
      generalize hu_def : (2:ℝ)⁻¹ ^ k = u at *
      have hu : 0 ≤ u := by rw [← hu_def]; positivity
      nlinarith [mul_nonneg hu hlogn, hu]
    linarith
  linarith

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma geom_half_sum (K : ℕ) : ∑ k ∈ Finset.range K, (1:ℝ) / 2^(k+1) ≤ 1 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1:ℝ) / 2^(k+1) = 1 - 1/2^K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [h]
  have : (0:ℝ) < 1/2^K := by positivity
  linarith

lemma sum_arith (K : ℕ) : ∑ k ∈ Finset.range K, (k : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma ws_nn_lower (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (hx : Greedy x) :
    (Real.log (nn m))^2 / (6 * Real.log 2) - (1/(6*Real.log 2) + 1/(2*Real.log 2) + 1) * Real.log (nn m)
      - Real.log (nn m) / Real.log 2 - 4 - 1
      ≤ weightedSum x (nn m) := by
  set n := nn m with hndef
  have hn1 : 1 ≤ n := nn_pos m
  have hL : Nat.log 2 n = 2*m := log_nn m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [ws_group x hx n hn1]
  -- restrict to k < 2m
  have hsub : Finset.range (2*m) ⊆ Finset.range (n+1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    have := (nn_bounds m).1
    have : 2*m < 2^(2*m) := Nat.lt_two_pow_self
    omega
  have hpart : ∑ k ∈ Finset.range (2*m), 2 * aa n (k+1) * oddH (n / 2^k)
      ≤ ∑ k ∈ Finset.range (n+1), 2 * aa n (k+1) * oddH (n / 2^k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k _ _
    exact term_nonneg n k
  have hlow : ∑ k ∈ Finset.range (2*m),
      ((1/3) * (Real.log n - k * Real.log 2) - 1 - (Real.log n + 4) / 2^(k+1))
      ≤ ∑ k ∈ Finset.range (2*m), 2 * aa n (k+1) * oddH (n / 2^k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k + 1 ≤ 2*m := by simp only [Finset.mem_range] at hk; omega
    exact term_lower m k hm hk'
  -- evaluate the comparison sum
  set L := 2*m with hLdef
  set t := Real.log n
  set l2 := Real.log 2
  have hLt : (L : ℝ) * l2 ≤ t := by
    have hpow : 2^L ≤ n := by rw [← hL]; exact Nat.pow_log_le_self 2 (by omega)
    have : Real.log ((2 : ℝ) ^ L) ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    rwa [Real.log_pow] at this
  have htL : t ≤ ((L : ℝ) + 1) * l2 := by
    have hpow : n < 2^(L+1) := by
      have := (nn_bounds m).2
      rw [show L + 1 = 2*m+1 by omega]
      exact this
    have : Real.log n ≤ Real.log ((2 : ℝ) ^ (L+1)) := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hpow.le)
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hsum : ∑ k ∈ Finset.range L,
      ((1/3) * (t - k * l2) - 1 - (t + 4) / 2^(k+1))
      = (1/3) * ((L : ℝ) * t - l2 * ((L : ℝ) * ((L : ℝ) - 1) / 2)) - L - (t + 4) * ∑ k ∈ Finset.range L, (1:ℝ)/2^(k+1) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_arith]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hs4 : ∑ x ∈ Finset.range L, (t + 4) / 2^(x+1) = (t+4) * ∑ k ∈ Finset.range L, (1:ℝ)/2^(k+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hs4]
    ring
  have hgeo := geom_half_sum L
  have hgeo0 : 0 ≤ ∑ k ∈ Finset.range L, (1:ℝ)/2^(k+1) := Finset.sum_nonneg (fun k _ => by positivity)
  have hL0 : (0:ℝ) ≤ L := by positivity
  -- main comparison
  have hcmp : t^2 / (6 * l2) - (1/(6*l2) + 1/(2*l2) + 1) * t - t / l2 - 4 - 1
      ≤ ∑ k ∈ Finset.range L, ((1/3) * (t - k * l2) - 1 - (t + 4) / 2^(k+1)) := by
    rw [hsum]
    have hg : (t + 4) * ∑ k ∈ Finset.range L, (1:ℝ)/2^(k+1) ≤ t + 4 := by
      nlinarith
    -- L ≥ t/l2 - 1
    have hLge : t / l2 - 1 ≤ L := by
      rw [sub_le_iff_le_add, div_le_iff₀ hlog2]
      linarith
    have hLle : (L : ℝ) ≤ t / l2 := by
      rw [le_div_iff₀ hlog2]; exact hLt
    have hmain : t^2 / (6 * l2) - l2 / 6 ≤ (1/3) * ((L : ℝ) * t - l2 * ((L : ℝ) * ((L : ℝ) - 1) / 2)) := by
      have hA : (L : ℝ) / 6 * (t + l2) ≤ (1/3) * ((L : ℝ) * t - l2 * ((L : ℝ) * ((L : ℝ) - 1) / 2)) := by
        nlinarith [hLt, hL0, hlog2]
      have hB : (t / l2 - 1) / 6 * (t + l2) ≤ (L : ℝ) / 6 * (t + l2) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      have hC : (t / l2 - 1) / 6 * (t + l2) = t^2 / (6 * l2) - l2 / 6 := by
        field_simp
        ring
      linarith
    have hLL : (L : ℝ) ≤ t / l2 := hLle
    have hl2le : l2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      simp only [l2]
      linarith
    have e1 : t / (6 * l2) = (1/(6*l2)) * t := by ring
    have e2 : t / (2 * l2) = (1/(2*l2)) * t := by ring
    have p1 : 0 ≤ (1/(6*l2)) * t := by positivity
    have p2 : 0 ≤ (1/(2*l2)) * t := by positivity
    have p3 : 0 ≤ t / l2 := by positivity
    linarith
  linarith [hpart, hlow, hcmp]

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G

lemma ws_upper (x : ℕ → ℝ) (hx : Greedy x) (n : ℕ) (hn : 1 ≤ n) :
    weightedSum x n ≤ (Real.log n)^2 / (6 * Real.log 2) + (1 + 2 / Real.log 2) * Real.log n + 3 := by
  have h1 := W_upper_sum x hx n hn
  rw [active_range n hn] at h1
  have h2 := abel_bound n hn
  set L := Nat.log 2 n
  have hsplit : ∑ k ∈ Finset.range (L + 1), aa n (k+1) * (Real.log n - k * Real.log 2 + 4)
      = ∑ k ∈ Finset.range (L + 1), aa n (k+1) * (Real.log n - k * Real.log 2)
        + 4 * ∑ k ∈ Finset.range (L + 1), aa n (k+1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit] at h1
  have hsum_a : ∑ k ∈ Finset.range (L + 1), aa n (k+1) ≤ ((L : ℝ) + 1) / 3 + 1/6 := by
    have := aa_sum_le n (L+1)
    have hre : ∑ j ∈ Finset.Icc 1 (L+1), aa n j = ∑ k ∈ Finset.range (L + 1), aa n (k+1) := by
      rw [show Finset.Icc 1 (L+1) = Finset.Ico 1 (L+1+1) by ext i; simp [Finset.mem_Icc, Finset.mem_Ico]]
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_comm]
    rw [← hre]
    push_cast at this
    exact this
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL : ((L : ℝ) + 1) * Real.log 2 ≤ Real.log n + Real.log 2 := by
    have hpow : 2^L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : Real.log ((2 : ℝ) ^ L) ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    rw [Real.log_pow] at hlt
    linarith
  have hL' : ((L : ℝ) + 1) ≤ Real.log n / Real.log 2 + 1 := by
    have e : Real.log n / Real.log 2 + 1 = (Real.log n + Real.log 2) / Real.log 2 := by
      field_simp
    rw [e, le_div_iff₀ hlog2]
    exact hL
  have hL0 : (0:ℝ) ≤ L := by positivity
  have hdiv : Real.log n / Real.log 2 = (1 / Real.log 2) * Real.log n := by ring
  have hgoal : 4 * ∑ k ∈ Finset.range (L + 1), aa n (k+1) ≤ (2 / Real.log 2) * Real.log n + 2 := by
    have : ((L : ℝ) + 1) / 3 + 1/6 ≤ ((L : ℝ) + 1) / 2 := by linarith
    have h4 : 4 * (((L : ℝ) + 1) / 2) = 2 * ((L : ℝ) + 1) := by ring
    have h5 : 2 * ((L : ℝ) + 1) ≤ 2 * (Real.log n / Real.log 2 + 1) := by linarith
    have h6 : 2 * (Real.log n / Real.log 2 + 1) = 2 / Real.log 2 * Real.log n + 2 := by ring
    linarith [hsum_a]
  linarith

end S264G

namespace S264G
open Prove2MeGreedyFourier S263G Filter

noncomputable def Bconst : ℝ := 1/(6*Real.log 2) + 1/(2*Real.log 2) + 1 + 1/Real.log 2

lemma ws_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ weightedSum x n := by
  unfold weightedSum
  apply Finset.sum_nonneg
  intro j _
  positivity

lemma nn_ge (m : ℕ) : m ≤ nn m := by
  have h1 := (nn_bounds m).1
  have h2 : m < 2^m := Nat.lt_two_pow_self
  have h3 : 2^m ≤ 2^(2*m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma one_le_log_of_three_le (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  linarith

theorem _root_.Prove2MeGreedyFourier.quadratic_log_limsup (x : ℕ → ℝ) (hx : Greedy x) :
    Filter.limsup (fun n : ℕ => weightedSum x n / (Real.log (n : ℝ))^2)
      Filter.atTop = 1/(6*Real.log 2) := by
  set f : ℕ → ℝ := fun n => weightedSum x n / (Real.log (n : ℝ))^2
  set c : ℝ := 1/(6*Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by positivity
  set A : ℝ := 1 + 2 / Real.log 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    simp only [f]
    have := ws_nonneg x n
    positivity
  have hupper : ∀ n : ℕ, 3 ≤ n → f n ≤ c + (A + 3) / Real.log n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hlogn := one_le_log_of_three_le n hn
    have hlogpos : 0 < Real.log n := by linarith
    have hu := ws_upper x hx n hn1
    have hsq : 0 < (Real.log n)^2 := by positivity
    simp only [f]
    rw [div_le_iff₀ hsq]
    have e : (c + (A + 3) / Real.log n) * (Real.log n)^2
        = (Real.log n)^2 / (6 * Real.log 2) + (A + 3) * Real.log n := by
      simp only [c]
      field_simp
    rw [e]
    have hsq1 : Real.log n ≤ (Real.log n)^2 := by nlinarith
    nlinarith
  have hbddUnder : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨c + (A + 3), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have h := hupper n hn
    have hlogn := one_le_log_of_three_le n hn
    have : (A + 3) / Real.log n ≤ A + 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop hf0
  apply le_antisymm
  · -- limsup ≤ c
    by_contra hlt
    push Not at hlt
    set ε := (limsup f atTop - c) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hev : ∀ᶠ n : ℕ in atTop, f n ≤ c + ε := by
      have htend : Tendsto (fun n : ℕ => (A + 3) / Real.log n) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop h1
      have hev2 : ∀ᶠ n : ℕ in atTop, (A + 3) / Real.log n < ε :=
        htend.eventually (eventually_lt_nhds hε0)
      filter_upwards [hev2, eventually_ge_atTop 3] with n h1 h2
      have := hupper n h2
      linarith
    have := limsup_le_of_le hcob hev
    linarith
  · -- c ≤ limsup
    by_contra hlt
    push Not at hlt
    set ε := (c - limsup f atTop) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    -- subsequence lower bound
    have hlow : ∀ m : ℕ, 1 ≤ m → 3 ≤ nn m →
        c - (Bconst * Real.log (nn m) + 5) / (Real.log (nn m))^2 ≤ f (nn m) := by
      intro m hm h3
      have hl := ws_nn_lower m hm x hx
      have hlogn := one_le_log_of_three_le (nn m) h3
      have hlogpos : 0 < Real.log (nn m) := by linarith
      have hsq : 0 < (Real.log (nn m))^2 := by positivity
      simp only [f]
      rw [le_div_iff₀ hsq]
      have e : (c - (Bconst * Real.log (nn m) + 5) / (Real.log (nn m))^2) * (Real.log (nn m))^2
          = (Real.log (nn m))^2 / (6 * Real.log 2) - (Bconst * Real.log (nn m) + 5) := by
        simp only [c]
        field_simp
      rw [e]
      have hB : Bconst * Real.log (nn m) = (1/(6*Real.log 2) + 1/(2*Real.log 2) + 1) * Real.log (nn m)
          + Real.log (nn m) / Real.log 2 := by
        simp only [Bconst]
        field_simp
      linarith
    have hev : ∀ᶠ m : ℕ in atTop, c - ε ≤ f (nn m) := by
      have htend : Tendsto (fun m : ℕ => (Bconst * Real.log (nn m) + 5) / (Real.log (nn m))^2) atTop (nhds 0) := by
        have hnn : Tendsto (fun m : ℕ => nn m) atTop atTop :=
          tendsto_atTop_mono nn_ge tendsto_id
        have hlog : Tendsto (fun m : ℕ => Real.log (nn m)) atTop atTop :=
          Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hnn)
        have h1 : Tendsto (fun m : ℕ => Bconst / Real.log (nn m)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlog
        have h2 : Tendsto (fun m : ℕ => 5 / (Real.log (nn m))^2) atTop (nhds 0) := by
          apply tendsto_const_nhds.div_atTop
          exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hlog
        have := h1.add h2
        simp only [add_zero] at this
        refine this.congr' ?_
        filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with m hm
        field_simp
      have hev2 : ∀ᶠ m : ℕ in atTop, (Bconst * Real.log (nn m) + 5) / (Real.log (nn m))^2 < ε :=
        htend.eventually (eventually_lt_nhds hε0)
      have hnn3 : ∀ᶠ m : ℕ in atTop, 3 ≤ nn m :=
        (tendsto_atTop_mono nn_ge tendsto_id).eventually (Filter.eventually_ge_atTop 3)
      filter_upwards [hev2, hnn3, Filter.eventually_ge_atTop 1] with m h1 h2 h3
      have := hlow m h3 h2
      linarith
    have hfreq : ∃ᶠ m : ℕ in atTop, c - ε ≤ f (nn m) := hev.frequently
    have hfreq' : ∃ᶠ n : ℕ in atTop, c - ε ≤ f n := by
      rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨m, hm, hle⟩ := hfreq (N)
      exact ⟨nn m, le_trans hm (nn_ge m), hle⟩
    have := le_limsup_of_frequently_le hfreq' hbddUnder
    linarith

end S264G

theorem solution (x : ℕ → ℝ) (hx : Greedy x) :
    Filter.limsup (fun n : ℕ => weightedSum x n / (Real.log (n : ℝ))^2)
      Filter.atTop = 1/(6*Real.log 2) :=
  Prove2MeGreedyFourier.quadratic_log_limsup x hx
