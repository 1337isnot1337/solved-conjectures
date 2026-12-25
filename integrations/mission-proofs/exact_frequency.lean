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
