-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLebesgueLengths.Proof_exact_uniform_length.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLebesgueLengths

open Prove2MeLebesgueLengths

namespace Prove2MeLebesgueLengths.Proof_exact_uniform_length

noncomputable def lg : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => v
  | (n+2), v => ((2*(n:ℝ)+3)*v*lg (n+1) v - ((n:ℝ)+1)*lg n v)/((n:ℝ)+2)

noncomputable def dlg : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | (n+2), v => dlg n v + (2*(n:ℝ)+3)*lg (n+1) v

noncomputable def slg : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | (n+2), x, y => slg n x y + (2*(n:ℝ)+3)*(lg (n+1) x * lg (n+1) y)

lemma lg_rec (n : ℕ) (v : ℝ) : ((n:ℝ)+2) * lg (n+2) v = (2*(n:ℝ)+3)*v*lg (n+1) v - ((n:ℝ)+1)*lg n v := by
  rw [lg]; field_simp

lemma lg_R (n : ℕ) (v : ℝ) : v * dlg (n+1) v - dlg n v = ((n:ℝ)+1)*lg (n+1) v ∧
    dlg (n+1) v - v * dlg n v = ((n:ℝ)+1)*lg n v := by
  induction n with
  | zero => simp [lg, dlg]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := lg_rec n v
    have h4 : dlg (n+1+1) v = dlg n v + (2*(n:ℝ)+3)*lg (n+1) v := by rw [dlg]
    rw [h4]
    push_cast
    constructor
    · linear_combination (-1:ℝ) * h2 - h3
    · linear_combination (-1:ℝ) * h1

lemma lg_R2 (n : ℕ) (v : ℝ) : (1 - v^2) * dlg (n+1) v = ((n:ℝ)+1)*(lg n v - v * lg (n+1) v) := by
  obtain ⟨h1, h2⟩ := lg_R n v
  linear_combination h2 - v * h1

lemma lg_deriv (n : ℕ) (v : ℝ) : HasDerivAt (lg n) (dlg n v) v ∧ HasDerivAt (lg (n+1)) (dlg (n+1) v) v := by
  induction n with
  | zero =>
    constructor
    · have : lg 0 = fun _ => (1:ℝ) := by funext x; simp [lg]
      rw [this]; simpa [dlg] using hasDerivAt_const v (1:ℝ)
    · have : lg (0+1) = fun x => x := by funext x; simp [lg]
      rw [this, show dlg (0+1) v = 1 by simp [dlg]]; exact hasDerivAt_id' v
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : lg (n+1+1) = fun v => ((2*(n:ℝ)+3)*v*lg (n+1) v - ((n:ℝ)+1)*lg n v)/((n:ℝ)+2) := by
      funext x; rw [lg]
    rw [h]
    have h5 := ((((hasDerivAt_id v).const_mul (2*(n:ℝ)+3)).mul ih.2).sub (ih.1.const_mul ((n:ℝ)+1))).div_const ((n:ℝ)+2)
    refine h5.congr_deriv ?_
    have h4 : dlg (n+1+1) v = dlg n v + (2*(n:ℝ)+3)*lg (n+1) v := by rw [dlg]
    rw [h4]
    obtain ⟨h1, h2⟩ := lg_R n v
    have : (n:ℝ)+2 ≠ 0 := by positivity
    rw [div_eq_iff this]
    simp only [id]
    linear_combination (2*(n:ℝ)+3) * h1

lemma lg_cont (n : ℕ) : Continuous (lg n) :=
  continuous_iff_continuousAt.2 fun v => (lg_deriv n v).1.continuousAt

lemma dlg_cont (n : ℕ) : Continuous (dlg n) ∧ Continuous (dlg (n+1)) := by
  induction n with
  | zero =>
    constructor
    · have : dlg 0 = fun _ => (0:ℝ) := by funext x; simp [dlg]
      rw [this]; exact continuous_const
    · have : dlg (0+1) = fun _ => (1:ℝ) := by funext x; simp [dlg]
      rw [this]; exact continuous_const
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : dlg (n+1+1) = fun v => dlg n v + (2*(n:ℝ)+3)*lg (n+1) v := by
      funext x; rw [dlg]
    rw [h]
    exact ih.1.add (continuous_const.mul (lg_cont _))

lemma slg_ZY (n : ℕ) (x y : ℝ) :
    (x^2+y^2)*slg (n+1) x y - 2*x*y*slg n x y = ((n:ℝ)+1)*(y*lg n x*lg (n+1) y + x*lg (n+1) x*lg n y) ∧
    (x^2+y^2)*slg n x y - 2*x*y*slg (n+1) x y = -((n:ℝ)+1)*(x*lg n x*lg (n+1) y + y*lg (n+1) x*lg n y) := by
  induction n with
  | zero => simp [slg, lg]; constructor <;> ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hx := lg_rec n x
    have hy := lg_rec n y
    have h4 : slg (n+1+1) x y = slg n x y + (2*(n:ℝ)+3)*(lg (n+1) x * lg (n+1) y) := by rw [slg]
    rw [h4]
    push_cast
    constructor
    · linear_combination h2 - y * lg (n+1) x * hy - x * lg (n+1) y * hx
    · linear_combination h1 + x * lg (n+1) x * hy + y * lg (n+1) y * hx

lemma lg_avg (x y R : ℝ) (hR : R^2 = (1-x^2)*(1-y^2)) (n : ℕ) :
    ((∫ s in (0:ℝ)..Real.pi, lg n (x*y+R*Real.cos s)) = Real.pi * (lg n x * lg n y) ∧
     (∫ s in (0:ℝ)..Real.pi, dlg n (x*y+R*Real.cos s)) = Real.pi * slg n x y) ∧
    ((∫ s in (0:ℝ)..Real.pi, lg (n+1) (x*y+R*Real.cos s)) = Real.pi * (lg (n+1) x * lg (n+1) y) ∧
     (∫ s in (0:ℝ)..Real.pi, dlg (n+1) (x*y+R*Real.cos s)) = Real.pi * slg (n+1) x y) := by
  have hv : Continuous fun s : ℝ => x*y+R*Real.cos s := by fun_prop
  have hi : ∀ k, IntervalIntegrable (fun s => lg k (x*y+R*Real.cos s)) MeasureTheory.volume 0 Real.pi :=
    fun k => ((lg_cont k).comp hv).intervalIntegrable _ _
  have hd : ∀ k, IntervalIntegrable (fun s => dlg k (x*y+R*Real.cos s)) MeasureTheory.volume 0 Real.pi :=
    fun k => ((dlg_cont k).1.comp hv).intervalIntegrable _ _
  induction n with
  | zero =>
    refine ⟨⟨by simp [lg], by simp [dlg, slg]⟩, ⟨?_, by simp [dlg, slg]⟩⟩
    simp only [lg]
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp; try ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := ih
    have key : (∫ s in (0:ℝ)..Real.pi, (((n:ℝ)+2)^2/(2*(n:ℝ)+3) * lg (n+2) (x*y+R*Real.cos s)
        + (((n:ℝ)+2)*((n:ℝ)+1)/(2*(n:ℝ)+3) - ((n:ℝ)+1)) * lg n (x*y+R*Real.cos s)
        + (-(x*y*(2*(n:ℝ)+3))) * lg (n+1) (x*y+R*Real.cos s)
        + (x^2+y^2) * dlg (n+1) (x*y+R*Real.cos s)
        + (-(2*x*y)) * dlg n (x*y+R*Real.cos s))) = 0 := by
      have hF : ∀ s ∈ Set.uIcc (0:ℝ) Real.pi, HasDerivAt (fun s => R * Real.sin s * lg (n+1) (x*y+R*Real.cos s))
          (((n:ℝ)+2)^2/(2*(n:ℝ)+3) * lg (n+2) (x*y+R*Real.cos s)
        + (((n:ℝ)+2)*((n:ℝ)+1)/(2*(n:ℝ)+3) - ((n:ℝ)+1)) * lg n (x*y+R*Real.cos s)
        + (-(x*y*(2*(n:ℝ)+3))) * lg (n+1) (x*y+R*Real.cos s)
        + (x^2+y^2) * dlg (n+1) (x*y+R*Real.cos s)
        + (-(2*x*y)) * dlg n (x*y+R*Real.cos s)) s := by
        intro s _
        have e1 : HasDerivAt (fun s => x*y+R*Real.cos s) (R * (-Real.sin s)) s :=
          ((Real.hasDerivAt_cos s).const_mul R).const_add _
        have e2 := (lg_deriv n (x*y+R*Real.cos s)).2.comp s e1
        have e3 := ((Real.hasDerivAt_sin s).const_mul R).mul e2
        refine e3.congr_deriv ?_
        have r1 := (lg_R n (x*y+R*Real.cos s)).1
        have r2 := lg_R2 n (x*y+R*Real.cos s)
        have r3 := lg_rec n (x*y+R*Real.cos s)
        have hsc := Real.sin_sq_add_cos_sq s
        simp only [Function.comp]
        have h0 : (2*(n:ℝ)+3) ≠ 0 := by positivity
        have r4 : lg (n+2) (x*y+R*Real.cos s) = ((2*(n:ℝ)+3)*(x*y+R*Real.cos s)*lg (n+1) (x*y+R*Real.cos s) - ((n:ℝ)+1)*lg n (x*y+R*Real.cos s))/((n:ℝ)+2) := by
          rw [lg]
        rw [r4]
        have h2 : ((n:ℝ)+2) ≠ 0 := by positivity
        generalize lg (n+1) (x*y+R*Real.cos s) = p1 at *
        generalize lg n (x*y+R*Real.cos s) = p0 at *
        generalize dlg (n+1) (x*y+R*Real.cos s) = q1 at *
        generalize dlg n (x*y+R*Real.cos s) = q0 at *
        have e : R * Real.cos s * p1 + R * Real.sin s * (q1 * (R * -Real.sin s)) =
          ((n:ℝ)+2)*((x*y+R*Real.cos s)*p1) - ((n:ℝ)+1)*p0 + (-(x*y*(2*(n:ℝ)+3)))*p1 + (x^2+y^2)*q1 + (-(2*x*y))*q0 := by
          linear_combination (-R^2*q1) * hsc - q1 * hR - r2 - 2*x*y*r1
        rw [e]; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
      · simp
      · exact ((((((hi (n+2)).const_mul _).add ((hi n).const_mul _)).add ((hi (n+1)).const_mul _)).add ((hd (n+1)).const_mul _)).add ((hd n).const_mul _))
    rw [intervalIntegral.integral_add ((((((hi (n+2)).const_mul _).add ((hi n).const_mul _)).add ((hi (n+1)).const_mul _)).add ((hd (n+1)).const_mul _))) ((hd n).const_mul _),
      intervalIntegral.integral_add (((((hi (n+2)).const_mul _).add ((hi n).const_mul _)).add ((hi (n+1)).const_mul _))) ((hd (n+1)).const_mul _),
      intervalIntegral.integral_add ((((hi (n+2)).const_mul _).add ((hi n).const_mul _))) ((hi (n+1)).const_mul _),
      intervalIntegral.integral_add (((hi (n+2)).const_mul _)) ((hi n).const_mul _)] at key
    simp only [intervalIntegral.integral_const_mul] at key
    rw [a1, a2, a3, a4] at key
    constructor
    · have z := (slg_ZY n x y).1
      have hx := lg_rec n x
      have hy := lg_rec n y
      have h0 : (2*(n:ℝ)+3) ≠ 0 := by positivity
      have h2 : ((n:ℝ)+2) ≠ 0 := by positivity
      have h3 : ((n:ℝ)+2)^2 * (∫ s in (0:ℝ)..Real.pi, lg (n+2) (x*y+R*Real.cos s)) = ((n:ℝ)+2)^2 * (Real.pi * (lg (n+2) x * lg (n+2) y)) := by
        have h6 : ((n:ℝ)+2)^2 * (Real.pi * (lg (n+2) x * lg (n+2) y)) = Real.pi * ((((n:ℝ)+2) * lg (n+2) x) * (((n:ℝ)+2) * lg (n+2) y)) := by ring
        rw [h6, hx, hy]
        field_simp at key
        linear_combination key - Real.pi * (2*(n:ℝ)+3) * z
      exact mul_left_cancel₀ (pow_ne_zero 2 h2) h3
    · have h : ∀ v, dlg (n+1+1) v = dlg n v + (2*(n:ℝ)+3)*lg (n+1) v := fun v => by rw [dlg]
      simp only [h]
      rw [intervalIntegral.integral_add (hd n) ((hi (n+1)).const_mul _), intervalIntegral.integral_const_mul, a2, a3, slg]
      ring

noncomputable def ch2 : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 2*v
  | (n+2), v => 2*v*ch2 (n+1) v - ch2 n v

noncomputable def rhoc : ℕ → ℝ
  | 0 => 1
  | (n+1) => rhoc n * ((n:ℝ)+1)/((n:ℝ)+3/2)
noncomputable def gc : ℕ → ℝ
  | 0 => 1
  | (n+1) => gc n * ((n:ℝ)+1/2)/((n:ℝ)+1)
noncomputable def dc (n a : ℕ) : ℝ := if a ≤ n ∧ (n+a)%2 = 0 then rhoc ((n+a)/2) * gc ((n-a)/2) else 0

lemma rhoc_pos (n) : 0 < rhoc n := by
  induction n with
  | zero => simp [rhoc]
  | succ n ih => rw [rhoc]; positivity
lemma gc_pos (n) : 0 < gc n := by
  induction n with
  | zero => simp [gc]
  | succ n ih => rw [gc]; positivity
lemma dc_nonneg (n a) : 0 ≤ dc n a := by
  unfold dc; split_ifs
  · exact (mul_pos (rhoc_pos _) (gc_pos _)).le
  · exact le_rfl
lemma dc_even (k a : ℕ) : dc (a+2*k) a = rhoc (a+k) * gc k := by
  unfold dc
  rw [if_pos (by omega)]
  congr 2 <;> omega
lemma rg (k : ℕ) : rhoc k * gc k = 1/(2*(k:ℝ)+1) := by
  induction k with
  | zero => simp [rhoc, gc]
  | succ k ih =>
    rw [rhoc, gc]
    have : rhoc k * (↑k + 1) / (↑k + 3 / 2) * (gc k * (↑k + 1 / 2) / (↑k + 1)) = (rhoc k * gc k) * ((k:ℝ)+1/2)/((k:ℝ)+3/2) := by field_simp
    rw [this, ih]; push_cast; field_simp; ring
lemma dc_rec (n a : ℕ) : (2*(a:ℝ)+1)*(dc (n+2) a + dc n a) = 2*((a:ℝ)*dc (n+1) (a-1) + ((a:ℝ)+1)*dc (n+1) (a+1)) := by
  by_cases hp : (n+a)%2 = 0
  · by_cases h1 : a ≤ n
    · obtain ⟨k, hk⟩ : ∃ k, n = a + 2*k := ⟨(n-a)/2, by omega⟩
      subst hk
      have e1 : dc (a+2*k+2) a = rhoc (a+k+1) * gc (k+1) := by
        have := dc_even (k+1) a; rw [show a+2*(k+1) = a+2*k+2 by ring] at this; rw [this]; rfl
      have e2 := dc_even k a
      have e3 : dc (a+2*k+1) (a+1) = rhoc (a+k+1) * gc k := by
        have := dc_even k (a+1); rw [show a+1+2*k = a+2*k+1 by ring] at this; rw [this]; congr 2; ring
      have e4 : (a:ℝ) * dc (a+2*k+1) (a-1) = a * (rhoc (a+k) * gc (k+1)) := by
        rcases a with _ | a
        · simp
        · have := dc_even (k+1) a
          rw [show a+1-1 = a by omega, show a+1+2*k+1 = a + 2*(k+1) by ring, this]
          congr 3; ring
      rw [e1, e2, e3, e4, rhoc, gc]
      push_cast
      field_simp
      ring
    · by_cases h2 : a = n+2
      · subst h2
        have e1 : dc (n+2) (n+2) = rhoc (n+2) := by have := dc_even 0 (n+2); simpa [gc] using this
        have e2 : dc n (n+2) = 0 := by unfold dc; rw [if_neg (by omega)]
        have e3 : dc (n+1) (n+2+1) = 0 := by unfold dc; rw [if_neg (by omega)]
        have e4 : dc (n+1) (n+2-1) = rhoc (n+1) := by have := dc_even 0 (n+1); simpa [gc] using this
        rw [e1,e2,e3,e4, rhoc]
        push_cast; field_simp; ring
      · have e1 : dc (n+2) a = 0 := by unfold dc; rw [if_neg (by omega)]
        have e2 : dc n a = 0 := by unfold dc; rw [if_neg (by omega)]
        have e3 : dc (n+1) (a+1) = 0 := by unfold dc; rw [if_neg (by omega)]
        have e4 : dc (n+1) (a-1) = 0 := by unfold dc; rw [if_neg (by omega)]
        rw [e1,e2,e3,e4]; ring
  · have e1 : dc (n+2) a = 0 := by unfold dc; rw [if_neg (by omega)]
    have e2 : dc n a = 0 := by unfold dc; rw [if_neg (by omega)]
    have e3 : dc (n+1) (a+1) = 0 := by unfold dc; rw [if_neg (by omega)]
    have e4 : (a:ℝ) * dc (n+1) (a-1) = 0 := by
      rcases a with _ | a
      · simp
      · unfold dc; rw [if_neg (by omega)]; simp
    rw [e1,e2,e3]; linear_combination (-2:ℝ)*e4

lemma lg_shift (d : ℕ → ℝ) (v : ℝ) (N : ℕ) :
    ∑ a ∈ Finset.range (N+1), d a * ((2*(a:ℝ)+1) * (v * lg a v)) =
    ∑ a ∈ Finset.range (N+1), lg a v * ((a:ℝ)*d (a-1) + ((a:ℝ)+1)*d (a+1)) +
      ((N:ℝ)+1) * d N * lg (N+1) v - ((N:ℝ)+1) * d (N+1) * lg N v := by
  induction N with
  | zero => simp [lg]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N+1)]
    have h := lg_rec N v
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination (-d (N+1)) * h

lemma ch2_exp (v : ℝ) (n N : ℕ) (h : n ≤ N) :
    ch2 n v = ∑ a ∈ Finset.range (N+1), (2*(a:ℝ)+1) * dc n a * lg a v := by
  have dz : ∀ n a, n < a → dc n a = 0 := fun n a h => by unfold dc; rw [if_neg (by omega)]
  suffices ∀ n, (∀ N, n ≤ N → ch2 n v = ∑ a ∈ Finset.range (N+1), (2*(a:ℝ)+1) * dc n a * lg a v) ∧
     (∀ N, n+1 ≤ N → ch2 (n+1) v = ∑ a ∈ Finset.range (N+1), (2*(a:ℝ)+1) * dc (n+1) a * lg a v) from (this n).1 N h
  intro n
  induction n with
  | zero =>
    constructor
    · intro N _
      rw [Finset.sum_eq_single 0]
      · simp [ch2, dc, rhoc, gc, lg]
      · intro b _ hb; rw [dz 0 b (by omega)]; ring
      · simp
    · intro N hN
      rw [Finset.sum_eq_single 1]
      · have h1 : dc (0+1) 1 = 2/3 := by norm_num [dc, rhoc, gc]
        rw [h1]
        simp only [zero_add, ch2, lg, Nat.cast_one]; ring
      · intro b _ hb
        have : dc (0+1) b = 0 := by unfold dc; rw [if_neg (by omega)]
        rw [this]; ring
      · intro h; simp at h; omega
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro N hN
    have h1 := ih.1 N (by omega)
    have h2 := ih.2 N (by omega)
    have h3 := lg_shift (dc (n+1)) v N
    rw [dz (n+1) N (by omega), dz (n+1) (N+1) (by omega)] at h3
    have h4 : ch2 (n+1+1) v = 2*v*ch2 (n+1) v - ch2 n v := by rw [ch2]
    have h5 : v * ch2 (n+1) v = ∑ a ∈ Finset.range (N+1), dc (n+1) a * ((2*(a:ℝ)+1) * (v * lg a v)) := by
      rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h4, mul_assoc, h5, h3, h1]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := dc_rec n a
    linear_combination (- lg a v) * this

lemma dc_zero (j : ℕ) : dc j 0 = if j % 2 = 0 then 1/((j:ℝ)+1) else 0 := by
  by_cases h : j % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k := ⟨j/2, by omega⟩
    have := dc_even k 0
    simp only [zero_add] at this
    rw [this, rg, if_pos h]; push_cast; rfl
  · unfold dc; rw [if_neg (by omega), if_neg h]

lemma conv_rec (a : ℕ → ℝ) (v : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m+2), a (m+2-j) * ch2 j v = a (m+2) + 2*v*∑ j ∈ Finset.range (m+1), a (m+1-j) * ch2 j v
      - ∑ j ∈ Finset.range m, a (m-j) * ch2 j v := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ' _ m]
  simp only [Nat.sub_zero, zero_add]
  have : ∀ j, ch2 (j+1+1) v = 2*v*ch2 (j+1) v - ch2 j v := fun j => by rw [ch2]
  simp only [this]
  have e1 : ∀ j, m+2-(j+1+1) = m-j := fun j => by omega
  have e2 : ∀ j, m+1-(j+1) = m-j := fun j => by omega
  simp only [e1, e2, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  have e3 : m+2-1 = m+1 := by omega
  rw [e3]
  have e4 : ∑ x ∈ Finset.range m, a (m - x) * (2 * v * ch2 (x + 1) v) = ∑ x ∈ Finset.range m, 2 * v * (a (m - x) * ch2 (x + 1) v) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e4]
  simp [ch2]; ring

lemma B_ident (e v : ℝ) (T : ℕ → ℝ) (hT0 : T 0 = 1) (hT1 : T 1 = v) (hT : ∀ n, T (n+2) = 2*v*T (n+1) - T n) (m : ℕ) :
    (Real.cosh e - v)*(1-v)*∑ j ∈ Finset.range m, (2*(Real.cosh (((m-j:ℕ):ℝ)*e) - 1)) * ch2 j v =
    (Real.cosh (((m:ℝ)+1)*e) - 1)*(1-v) - (Real.cosh e - 1)*(1 - T (m+1)) := by
  have hc : ∀ t : ℝ, Real.cosh ((t+2)*e) = 2*Real.cosh e*Real.cosh ((t+1)*e) - Real.cosh (t*e) := by
    intro t
    have h1 := Real.cosh_add ((t+1)*e) e
    have h2 := Real.cosh_sub ((t+1)*e) e
    rw [show (t+1)*e+e = (t+2)*e by ring] at h1
    rw [show (t+1)*e-e = t*e by ring] at h2
    linear_combination h1 + h2
  suffices ∀ m : ℕ, ((Real.cosh e - v)*(1-v)*∑ j ∈ Finset.range m, (2*(Real.cosh (((m-j:ℕ):ℝ)*e) - 1)) * ch2 j v =
    (Real.cosh (((m:ℝ)+1)*e) - 1)*(1-v) - (Real.cosh e - 1)*(1 - T (m+1))) ∧
    ((Real.cosh e - v)*(1-v)*∑ j ∈ Finset.range (m+1), (2*(Real.cosh (((m+1-j:ℕ):ℝ)*e) - 1)) * ch2 j v =
    (Real.cosh (((m:ℝ)+2)*e) - 1)*(1-v) - (Real.cosh e - 1)*(1 - T (m+2))) from (this m).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [hT1]
    · have := hc 0
      simp [ch2, hT, hT1, hT0] at this ⊢
      rw [this]; ring
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨by rw [i2]; push_cast; ring_nf, ?_⟩
    have := conv_rec (fun i => 2*(Real.cosh ((i:ℝ)*e) - 1)) v m
    rw [show m+1+1 = m+2 by ring, this]
    have h3 := hc ((m:ℝ)+1)
    have h4 := hT (m+1)
    rw [show m+1+2 = m+3 by ring, show m+1+1 = m+2 by ring] at h4
    rw [show m+1+2 = m+3 by ring, h4]
    push_cast at *
    rw [show (m:ℝ)+1+2 = m+3 by ring, show (m:ℝ)+1+1 = m+2 by ring] at h3
    rw [show (m:ℝ)+1+2 = m+3 by ring, h3]
    linear_combination 2*v*i2 - i1


lemma lag_interp {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (p : Polynomial ℝ) (hp : p.degree < n) (x : ℝ) :
    p.eval x = ∑ i, p.eval (X i) * ∏ j ∈ Finset.univ.erase i, (x - X j)/(X i - X j) := by
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := X) (f := p) hX.injOn (by simpa using hp)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor]; ring

lemma poly_fac {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (R : Polynomial ℝ) (hR : R.natDegree ≤ n)
    (h0 : ∀ i, R.eval (X i) = 0) : ∃ c : ℝ, R = Polynomial.C c * Lagrange.nodal Finset.univ X := by
  have hdvd : Lagrange.nodal Finset.univ X ∣ R := by
    rw [Lagrange.nodal]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hX hab
    · intro a _
      exact Polynomial.dvd_iff_isRoot.2 (h0 a)
  obtain ⟨q, hq⟩ := hdvd
  by_cases hz : R = 0
  · exact ⟨0, by simp [hz]⟩
  have hm : (Lagrange.nodal Finset.univ X).Monic := Lagrange.nodal_monic
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hz hq
  have hd : R.natDegree = n + q.natDegree := by
    rw [hq, hm.natDegree_mul' hq0, Lagrange.natDegree_nodal]; simp
  have : q.natDegree = 0 := by omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 this
  exact ⟨c, by rw [hq, ← hc]; ring⟩

lemma lag_node {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (R : Polynomial ℝ) (hR : R.natDegree ≤ n)
    (h0 : ∀ i, R.eval (X i) = 0) (i : Fin n) (x : ℝ) :
    R.eval x = (x - X i) * R.derivative.eval (X i) * ∏ j ∈ Finset.univ.erase i, (x - X j)/(X i - X j) := by
  obtain ⟨c, hc⟩ := poly_fac X hX R hR h0
  rw [hc]
  simp only [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal, Lagrange.eval_nodal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finset.prod_div_distrib]
  have : ∏ j ∈ Finset.univ.erase i, (X i - X j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hX h).symm
  field_simp

lemma leb_ge_one {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ℝ) (hX : Function.Injective X) (x : ℝ) : 1 ≤ lebesgueFunction X x := by
  have h := lag_interp X hX 1 (by rw [Polynomial.degree_one]; exact_mod_cast hn) x
  simp only [Polynomial.eval_one, one_mul] at h
  rw [lebesgueFunction]
  calc (1:ℝ) = |1| := by simp
    _ ≤ _ := by rw [h]; exact Finset.abs_sum_le_sum_abs _ _

lemma pois_int (A R : ℝ) (hR : 0 ≤ R) (hA : R < A) :
    (∫ s in (0:ℝ)..Real.pi, 1/(A - R*Real.cos s)) = Real.pi/Real.sqrt (A^2-R^2) := by
  set q := Real.sqrt (A^2-R^2) with hq
  have hpos : 0 < A^2-R^2 := by nlinarith
  have hq0 : 0 < q := Real.sqrt_pos.2 hpos
  have hq2 : q^2 = A^2-R^2 := Real.sq_sqrt hpos.le
  have hAq : 0 < A + q := by linarith
  have hden : ∀ s, 0 < A + q - R*Real.cos s := fun s => by nlinarith [Real.cos_le_one s, Real.neg_one_le_cos s]
  have hden2 : ∀ s, 0 < A - R*Real.cos s := fun s => by nlinarith [Real.cos_le_one s, Real.neg_one_le_cos s]
  have hF : ∀ s ∈ Set.uIcc (0:ℝ) Real.pi, HasDerivAt (fun s => (s + 2*Real.arctan (R*Real.sin s/(A+q-R*Real.cos s)))/q)
      (1/(A - R*Real.cos s)) s := by
    intro s _
    have e1 := (Real.hasDerivAt_sin s).const_mul R
    have e2 := ((Real.hasDerivAt_cos s).const_mul R).const_sub (A+q)
    have e3 := ((e1.div e2 (hden s).ne').arctan).const_mul 2
    have e4 := ((hasDerivAt_id s).add e3).div_const q
    refine e4.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq s
    have h1 := (hden s).ne'
    have h2 := (hden2 s).ne'
    have h3 : (A+q-R*Real.cos s)^2 + (R*Real.sin s)^2 = 2*(A+q)*(A-R*Real.cos s) := by
      linear_combination R^2*hsc + hq2
    have h4 : (1:ℝ) + (R*Real.sin s/(A+q-R*Real.cos s))^2 = 2*(A+q)*(A-R*Real.cos s)/(A+q-R*Real.cos s)^2 := by
      rw [← h3]; field_simp
    simp only [Pi.div_apply] at *
    rw [h4]
    field_simp
    linear_combination -R^2*hsc - hq2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) fun s => (hden2 s).ne'


lemma compact_hull {n : ℕ} (S : Set ((Fin n → ℝ) × ℝ)) (hS : IsCompact S) (hne : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  classical
  obtain ⟨s0, hs0⟩ := hne
  set N := Module.finrank ℝ ((Fin n → ℝ) × ℝ) + 1 with hN
  have hK : IsCompact ((stdSimplex ℝ (Fin N)) ×ˢ (Set.pi Set.univ fun _ : Fin N => S)) :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hS)
  have hc : Continuous fun q : (Fin N → ℝ) × (Fin N → (Fin n → ℝ) × ℝ) => ∑ i, q.1 i • q.2 i := by fun_prop
  have := hK.image hc
  convert this using 1
  ext x
  constructor
  · intro hx
    obtain ⟨ι, hι, z, w, hz, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      exact haff.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨(Function.extend e w 0, Function.extend e z fun _ => s0), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h
        simp only [e.injective.extend_apply]; exact (hw i).le
      · simp only [Function.extend_apply' _ _ _ h]; simp
    · rw [← hw1]
      symm
      refine Finset.sum_of_injOn e e.injective.injOn (by simp) ?_ ?_
      · intro k _ hk
        have h : ¬ ∃ i, e i = k := by simpa using hk
        simp only [Function.extend_apply' _ _ _ h]; simp
      · intro i _; simp only [e.injective.extend_apply]
    · intro k _
      by_cases h : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := h
        simp only [e.injective.extend_apply]; exact hz ⟨i, rfl⟩
      · simp only [Function.extend_apply' _ _ _ h]; exact hs0
    · rw [← hsum]
      symm
      refine Finset.sum_of_injOn e e.injective.injOn (by simp) ?_ ?_
      · intro k _ hk
        have h : ¬ ∃ i, e i = k := by simpa using hk
        simp only [Function.extend_apply' _ _ _ h]; simp
      · intro i _; simp only [e.injective.extend_apply]
  · rintro ⟨⟨w, z⟩, ⟨⟨hw, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw i) hw1 fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i))

lemma dual_poly {n : ℕ} (hn : 1 ≤ n) (X ν : Fin n → ℝ) (hXm : ∀ i, X i ∈ Set.Icc (-1:ℝ) 1) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1) 1)) (M : ℝ)
    (hM : ∀ (ι : Type) (_ : Fintype ι) (z w : ι → ℝ), (∀ i, z i ∈ Set.Icc (-1:ℝ) 1) → (∀ i, 0 ≤ w i) →
      (∀ p : Polynomial ℝ, p.degree < n → ∑ i, w i * p.eval (z i) = ∑ i, ν i * p.eval (X i)) → ∑ i, w i * f (z i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Polynomial ℝ, Q.degree < n ∧ (∀ x ∈ Set.Icc (-1:ℝ) 1, f x ≤ Q.eval x) ∧ ∑ i, ν i * Q.eval (X i) ≤ M + ε := by
  classical
  let φ : ℝ → (Fin n → ℝ) × ℝ := fun x => (fun k => x^(k:ℕ), f x)
  have hφ : ContinuousOn φ (Set.Icc (-1) 1) := by
    refine ContinuousOn.prodMk ?_ hf
    exact (continuous_pi fun k => continuous_pow _).continuousOn
  set S := φ '' Set.Icc (-1:ℝ) 1 with hS
  have hSc : IsCompact S := isCompact_Icc.image_of_continuousOn hφ
  have hCc : IsCompact (convexHull ℝ S) := compact_hull S hSc ⟨φ 0, 0, by norm_num, rfl⟩
  let a : Fin n → ℝ := fun k => ∑ i, ν i * X i^(k:ℕ)
  have hpoly : ∀ p : Polynomial ℝ, p.degree < n → ∀ x, p.eval x = ∑ k : Fin n, p.coeff k * x^(k:ℕ) := by
    intro p hp x
    have : p.natDegree < n := by
      rcases eq_or_ne p 0 with h | h
      · simp [h]; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h).2 hp
    rw [Polynomial.eval_eq_sum_range' this, Finset.sum_range]
  have hnot : (a, M+ε) ∉ convexHull ℝ S := by
    intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨ι, hι, w, z, hw, hw1, hz, hsum⟩ := hmem
    choose t ht htz using hz
    have h1 : ∀ k : Fin n, ∑ i, w i * t i^(k:ℕ) = a k := by
      intro k
      have := congrArg (fun q => q.1 k) hsum
      simp only [Prod.fst_sum, Finset.sum_apply, ← htz] at this
      simpa [φ] using this
    have h2 : ∑ i, w i * f (t i) = M + ε := by
      have := congrArg (fun q => q.2) hsum
      simp only [Prod.snd_sum, ← htz] at this
      simpa [φ] using this
    have h3 := hM ι hι t w ht hw (by
      intro p hp
      simp only [hpoly p hp, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := h1 k
      calc ∑ i, w i * (p.coeff k * t i^(k:ℕ)) = p.coeff k * ∑ i, w i * t i^(k:ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = p.coeff k * ∑ i, ν i * X i^(k:ℕ) := by rw [this]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    exact absurd (h2.symm.le.trans h3) (by linarith)
  obtain ⟨L, u, hL1, hL2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hCc.isClosed hnot
  let c := L (0, 1)
  let l : Fin n → ℝ := fun k => L (Pi.single k 1, 0)
  have hLe : ∀ (m : Fin n → ℝ) (s : ℝ), L (m, s) = ∑ k, m k * l k + s * c := by
    intro m s
    have : (m, s) = ∑ k, m k • ((Pi.single k (1:ℝ) : Fin n → ℝ), (0:ℝ)) + s • ((0 : Fin n → ℝ), (1:ℝ)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [this, map_add, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl
  have hin : (a, ∑ i, ν i * f (X i)) ∈ convexHull ℝ S := by
    have : (a, ∑ i, ν i * f (X i)) = ∑ i, ν i • φ (X i) := by
      ext j
      · simp [a, φ, Prod.fst_sum, Finset.sum_apply]
      · simp [φ, Prod.snd_sum]
    rw [this]
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hν i) hν1 fun i _ => subset_convexHull ℝ S ⟨X i, hXm i, rfl⟩
  have h5 := hL1 _ hin
  rw [hLe] at h5 hL2
  have h6 : ∑ i, ν i * f (X i) ≤ M := hM (Fin n) _ X ν hXm hν (fun _ _ => rfl)
  have hc : 0 < c := by
    by_contra hc
    have hc := not_lt.1 hc
    nlinarith
  refine ⟨Polynomial.C (u/c) - ∑ k : Fin n, Polynomial.C (l k / c) * Polynomial.X^(k:ℕ), ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)]
      intro k _
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast k.2)
  · intro x hx
    have := hL1 _ (subset_convexHull ℝ S ⟨x, hx, rfl⟩)
    simp only [φ] at this
    rw [hLe] at this
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have e : u/c - ∑ k : Fin n, l k / c * x^(k:ℕ) = (u - ∑ k : Fin n, x^(k:ℕ) * l k)/c := by
      rw [sub_div, Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, le_div_iff₀ hc]; linarith
  · simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have e : ∑ i, ν i * (u/c - ∑ k : Fin n, l k / c * X i^(k:ℕ)) = (u - ∑ k, a k * l k)/c := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν1, one_mul, sub_div, Finset.sum_div, a]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, div_le_iff₀ hc]; linarith


lemma log_int (A r : ℝ) : ∫ x in (-A)..A, Real.log |x - r| = (A-r)*Real.log (A-r) + (A+r)*Real.log (A+r) - 2*A := by
  simp only [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right (fun x => Real.log x) r, integral_log]
  rw [show -A - r = -(A+r) by ring, Real.log_neg_eq_log]
  ring

lemma log_lin (A r : ℝ) (hA : 0 < A) (hr : 2*|r| ≤ A) :
    0 ≤ (A-r)*Real.log (A-r) + (A+r)*Real.log (A+r) - 2*A*Real.log A ∧
    (A-r)*Real.log (A-r) + (A+r)*Real.log (A+r) - 2*A*Real.log A ≤ 2*r^2/A := by
  have h1 := abs_le.1 (show |r| ≤ A/2 by linarith)
  set u := r/A with hu
  have hru : r = u*A := by rw [hu]; field_simp
  have hu1 : u ≤ 1/2 := by rw [hu, div_le_iff₀ hA]; linarith
  have hu2 : -(1/2) ≤ u := by rw [hu, le_div_iff₀ hA]; linarith
  have e1 : A - r = A*(1-u) := by rw [hru]; ring
  have e2 : A + r = A*(1+u) := by rw [hru]; ring
  have p1 : 0 < 1-u := by linarith
  have p2 : 0 < 1+u := by linarith
  rw [e1, e2, Real.log_mul hA.ne' p1.ne', Real.log_mul hA.ne' p2.ne']
  have l1 := Real.log_le_sub_one_of_pos p1
  have l2 := Real.log_le_sub_one_of_pos p2
  have l3 := Real.one_sub_inv_le_log_of_pos p1
  have l4 := Real.one_sub_inv_le_log_of_pos p2
  have m3 : -u ≤ (1-u)*Real.log (1-u) := by
    have := mul_le_mul_of_nonneg_left l3 p1.le
    rw [mul_sub, mul_inv_cancel₀ p1.ne'] at this; linarith
  have m4 : u ≤ (1+u)*Real.log (1+u) := by
    have := mul_le_mul_of_nonneg_left l4 p2.le
    rw [mul_sub, mul_inv_cancel₀ p2.ne'] at this; linarith
  have m1 := mul_le_mul_of_nonneg_left l1 p1.le
  have m2 := mul_le_mul_of_nonneg_left l2 p2.le
  have e : A*(1-u)*(Real.log A + Real.log (1-u)) + A*(1+u)*(Real.log A + Real.log (1+u)) - 2*A*Real.log A
    = A*((1-u)*Real.log (1-u) + (1+u)*Real.log (1+u)) := by ring
  rw [e]
  constructor
  · apply mul_nonneg hA.le; linarith
  · have : 2*r^2/A = A*(2*u^2) := by rw [hru]; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hA.le
    nlinarith

lemma monic_lower (n : ℕ) (N : Polynomial ℝ) (hN : N.Monic) (hd : N.natDegree = n) :
    ∃ r : Fin n → ℝ, ∀ x : ℝ, ∏ k, |x - r k| ≤ |N.eval x| := by
  set M := N.map (algebraMap ℝ ℂ) with hM
  have hMm : M.Monic := hN.map _
  have hsp : M.Splits := IsAlgClosed.splits M
  have hcard : M.roots.card = n := by
    rw [← hd, ← Polynomial.natDegree_map (algebraMap ℝ ℂ) (p := N)]
    exact hsp.natDegree_eq_card_roots.symm
  have hl : M.roots.toList.length = n := by simpa using hcard
  subst hl
  refine ⟨fun k => (M.roots.toList[k]).re, fun x => ?_⟩
  have h1 : M.eval (x:ℂ) = ∏ k : Fin M.roots.toList.length, ((x:ℂ) - M.roots.toList[k]) := by
    have h2 := hsp.eq_prod_roots_of_monic hMm
    conv_lhs => rw [h2]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    show _ = ∏ k : Fin _, ((x:ℂ) - M.roots.toList[(k:ℕ)])
    rw [Fin.prod_univ_fun_getElem M.roots.toList (fun z => (x:ℂ) - z)]
    conv_lhs => rw [← Multiset.coe_toList M.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
    simp
  have h3 : |N.eval x| = ‖M.eval (x:ℂ)‖ := by
    have : M.eval (x:ℂ) = ((N.eval x : ℝ) : ℂ) := by
      rw [hM]
      exact Polynomial.eval_map_algebraMap N (x:ℂ) |>.trans (by
        simpa using (Polynomial.aeval_algebraMap_apply ℂ x N))
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [h3, h1, norm_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_
  have := Complex.abs_re_le_norm ((x:ℂ) - M.roots.toList[k])
  simpa using this

noncomputable def arcf (c y : ℝ) : ℝ := Real.log (c + Real.sqrt (c^2-y^2)) - Real.log y

lemma arcf_int (c : ℝ) (hc : 0 < c) : IntervalIntegrable (arcf c) MeasureTheory.volume (-c) c ∧
    ∫ y in (-c)..c, arcf c y = Real.pi*c := by
  let Φ : ℝ → ℝ := fun y => y*Real.log (c + Real.sqrt (c^2-y^2)) - y*Real.log y + c*Real.arcsin (y/c)
  have hcont : Continuous Φ := by
    have h1 : Continuous fun y : ℝ => Real.log (c + Real.sqrt (c^2-y^2)) :=
      Continuous.log (by fun_prop) fun y => (by positivity)
    exact ((continuous_id.mul h1).sub Real.continuous_mul_log).add (continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop)))
  have hder : ∀ y, |y| < c → y ≠ 0 → HasDerivAt Φ (arcf c y) y := by
    intro y hy hy0
    have hp : 0 < c^2-y^2 := by have := sq_lt_sq' (by linarith [(abs_lt.1 hy).1]) (abs_lt.1 hy).2; linarith
    set q := Real.sqrt (c^2-y^2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hp
    have hq2 : q^2 = c^2-y^2 := Real.sq_sqrt hp.le
    have e1 : HasDerivAt (fun y : ℝ => c^2-y^2) (-(2*y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_sub (c^2))
    have e2 := (e1.sqrt hp.ne').const_add c
    have e3 := e2.log (by positivity)
    have e4 := (hasDerivAt_id y).mul e3
    have e5 := Real.hasDerivAt_mul_log hy0
    have hyc : y/c ≠ -1 ∧ y/c ≠ 1 := by
      have := abs_lt.1 hy
      constructor
      · intro h; rw [div_eq_iff hc.ne'] at h; linarith
      · intro h; rw [div_eq_iff hc.ne'] at h; linarith
    have e6 := ((Real.hasDerivAt_arcsin hyc.1 hyc.2).comp y ((hasDerivAt_id y).div_const c)).const_mul c
    have e7 := (e4.sub e5).add e6
    refine e7.congr_deriv ?_
    have h8 : Real.sqrt (1 - (y/c)^2) = q/c := by
      rw [show 1-(y/c)^2 = (c^2-y^2)/c^2 by field_simp, Real.sqrt_div hp.le, Real.sqrt_sq hc.le]
    simp only [id, arcf, ← hq, h8]
    have : c + q ≠ 0 := by positivity
    field_simp
    linear_combination (-1:ℝ)*hq2
  have hpos : ∀ y, |y| < c → y ≠ 0 → 0 ≤ arcf c y := by
    intro y hy hy0
    have := Real.log_le_log (abs_pos.2 hy0) (show |y| ≤ c + Real.sqrt (c^2-y^2) by linarith [Real.sqrt_nonneg (c^2-y^2)])
    rw [Real.log_abs] at this
    unfold arcf; linarith
  have i1 : IntervalIntegrable (arcf c) MeasureTheory.volume (-c) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn (fun y hy => hder y ?_ hy.2.ne) (fun y hy => hpos y ?_ hy.2.ne)
    · rw [abs_of_neg hy.2]; linarith [hy.1]
    · rw [abs_of_neg hy.2]; linarith [hy.1]
  have i2 : IntervalIntegrable (arcf c) MeasureTheory.volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn (fun y hy => hder y ?_ hy.1.ne') (fun y hy => hpos y ?_ hy.1.ne')
    · rw [abs_of_pos hy.1]; exact hy.2
    · rw [abs_of_pos hy.1]; exact hy.2
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont.continuousOn (fun y hy => hder y (by rw [abs_of_neg hy.2]; linarith [hy.1]) hy.2.ne) i1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont.continuousOn (fun y hy => hder y (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne') i2]
  simp [Φ, hc.ne', neg_div]
  ring

lemma arcf_eq (c y : ℝ) (hc : 0 < c) (hy : y ≠ 0) : arcf c y = Real.arcosh (c/|y|) := by
  have hy' := abs_pos.2 hy
  rw [Real.arcosh, arcf, ← Real.log_abs y, ← Real.log_div (by positivity) hy'.ne']
  congr 1
  have : (c/|y|)^2 - 1 = (c^2-y^2)/|y|^2 := by rw [sq_abs]; field_simp; rw [sq_abs]; ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hy'.le]
  ring

lemma dom_pole {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (a : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T0 : ℝ, ∀ x, T0 < |∑ i, a i/(x - X i)| → ∃ j, |∑ i, a i/(x - X i)| ≤ (1+ε)*(|a j|/|x - X j|) := by
  classical
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ i j, i ≠ j → 2*δ ≤ |X i - X j| := by
    have : ∀ s : Finset (Fin n × Fin n), ∃ δ > 0, ∀ p ∈ s, p.1 ≠ p.2 → 2*δ ≤ |X p.1 - X p.2| := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert p s hp ih =>
        obtain ⟨δ, hδ, h⟩ := ih
        by_cases hpp : p.1 = p.2
        · refine ⟨δ, hδ, fun q hq hne => ?_⟩
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact absurd hpp hne
          · exact h q hq hne
        · have h0 : 0 < |X p.1 - X p.2| := abs_pos.2 (sub_ne_zero.2 fun h => hpp (hX h))
          refine ⟨min δ (|X p.1 - X p.2|/2), lt_min hδ (by positivity), fun q hq hne => ?_⟩
          rcases Finset.mem_insert.1 hq with rfl | hq
          · linarith [min_le_right δ (|X q.1 - X q.2|/2)]
          · linarith [min_le_left δ (|X p.1 - X p.2|/2), h q hq hne]
    obtain ⟨δ, hδ, h⟩ := this Finset.univ
    exact ⟨δ, hδ, fun i j hij => h (i,j) (Finset.mem_univ _) hij⟩
  set S := ∑ i, |a i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨S/δ*(1+1/ε), fun x hx => ?_⟩
  have hfar : ∀ (s : Finset (Fin n)), (∀ i ∈ s, δ ≤ |x - X i|) → |∑ i ∈ s, a i/(x - X i)| ≤ S/δ := by
    intro s hs
    calc |∑ i ∈ s, a i/(x - X i)| ≤ ∑ i ∈ s, |a i/(x - X i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, |a i|/δ := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hs i hi)
      _ = (∑ i ∈ s, |a i|)/δ := by rw [Finset.sum_div]
      _ ≤ S/δ := by
          apply div_le_div_of_nonneg_right _ hδ.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => abs_nonneg _
  have hSd : 0 ≤ S/δ := by positivity
  have hSe : 0 ≤ S/δ*(1/ε) := by positivity
  by_cases h : ∃ j, |x - X j| < δ
  · obtain ⟨j, hj⟩ := h
    refine ⟨j, ?_⟩
    have h1 := hfar (Finset.univ.erase j) (by
      intro i hi
      have h2 := hsep i j (Finset.ne_of_mem_erase hi)
      have h3 := abs_sub_le (X i) x (X j)
      rw [abs_sub_comm (X i) x] at h3
      linarith)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hx ⊢
    have h4 := abs_add_le (a j/(x - X j)) (∑ i ∈ Finset.univ.erase j, a i/(x - X i))
    rw [abs_div (a j)] at h4
    have h5 : S/δ*(1/ε) ≤ |a j|/|x - X j| := by linarith
    have h6 : S/δ ≤ ε*(|a j|/|x - X j|) := by
      have := mul_le_mul_of_nonneg_left h5 hε.le
      have e : ε*(S/δ*(1/ε)) = S/δ := by field_simp
      linarith
    linarith
  · have h := not_exists.1 h
    have := hfar Finset.univ (fun i _ => not_lt.1 (h i))
    linarith



lemma pert_monic (n : ℕ) (X : Fin n → ℝ) (a : Fin n → ℝ) (s : ℝ) : (Lagrange.nodal Finset.univ X - ∑ i, Polynomial.C (s * a i) * Lagrange.nodal (Finset.univ.erase i) X).Monic ∧ (Lagrange.nodal Finset.univ X - ∑ i, Polynomial.C (s * a i) * Lagrange.nodal (Finset.univ.erase i) X).natDegree = n := by
  have hm : (Lagrange.nodal Finset.univ X).Monic := Lagrange.nodal_monic
  have hd : (Lagrange.nodal Finset.univ X).degree = n := by rw [Lagrange.degree_nodal]; simp
  have hlt : (∑ i, Polynomial.C (s * a i) * Lagrange.nodal (Finset.univ.erase i) X).degree < (Lagrange.nodal Finset.univ X).degree := by
    rw [hd]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)).2 ?_
    intro i _
    refine (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_C_mul_le _ _)).trans_lt ?_
    rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have := i.2
    exact_mod_cast (by omega : n - 1 < n)
  refine ⟨hm.sub_of_left hlt, ?_⟩
  exact Polynomial.natDegree_eq_of_degree_eq_some ((Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans hd)

lemma log_lower {n : ℕ} (X : Fin n → ℝ) (a : Fin n → ℝ) (s : ℝ) :
    (∀ A, IntervalIntegrable (fun x => Real.log |1 - s * ∑ i, a i/(x - X i)|) MeasureTheory.volume (-A) A) ∧
    (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 1 - s * ∑ i, a i/(x - X i) ≠ 0) ∧
    ∃ C A0 : ℝ, ∀ A, A0 ≤ A → 0 < A → -(C/A) ≤ ∫ x in (-A)..A, Real.log |1 - s * ∑ i, a i/(x - X i)| := by
  classical
  have hint : ∀ A, IntervalIntegrable (fun x => Real.log |1 - s * ∑ i, a i/(x - X i)|) MeasureTheory.volume (-A) A := by
    intro A
    have : MeromorphicOn (fun x => 1 - s * ∑ i, a i/(x - X i)) (Set.uIcc (-A) A) := by
      intro x _
      fun_prop
    simpa [Real.norm_eq_abs] using this.intervalIntegrable_log_norm
  obtain ⟨hNm, hNd⟩ := pert_monic n X a s
  set N := Lagrange.nodal Finset.univ X - ∑ i, Polynomial.C (s * a i) * Lagrange.nodal (Finset.univ.erase i) X with hN
  obtain ⟨r, hr⟩ := monic_lower n N hNm hNd
  have hval : ∀ x, (∀ i, x ≠ X i) → N.eval x = (∏ i, (x - X i)) * (1 - s * ∑ i, a i/(x - X i)) := by
    intro x hx
    rw [hN, Polynomial.eval_sub, Polynomial.eval_finsetSum, Lagrange.eval_nodal, mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have := sub_ne_zero.2 (hx i)
    field_simp
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), (∀ i, x ≠ X i) ∧ (∀ i, x ≠ r i) ∧ N.eval x ≠ 0 := by
    have h1 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ∀ i, x ≠ X i :=
      MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.Measure.ae_ne _ _
    have h2 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), ∀ i, x ≠ r i :=
      MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.Measure.ae_ne _ _
    have h3 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), N.eval x ≠ 0 := by
      have hf : (N.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      filter_upwards [hf.countable.ae_notMem MeasureTheory.volume] with x hx h0
      apply hx
      simp [Polynomial.mem_roots hNm.ne_zero, h0]
    filter_upwards [h1, h2, h3] with x a b c using ⟨a, b, c⟩
  refine ⟨hint, ?_, ?_⟩
  · filter_upwards [hae] with x hx h0
    apply hx.2.2; rw [hval x hx.1, h0, mul_zero]
  refine ⟨2*∑ k, (X k)^2, 1 + 2*∑ k, |X k| + 2*∑ k, |r k|, fun A hA0 hA => ?_⟩
  have hXk : ∀ k, 2*|X k| ≤ A := fun k => by
    have h1 : |X k| ≤ ∑ k, |X k| := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ k, |r k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hrk : ∀ k, 2*|r k| ≤ A := fun k => by
    have h1 : |r k| ≤ ∑ k, |r k| := Finset.single_le_sum (f := fun k => |r k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ k, |X k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hli : ∀ y : ℝ, IntervalIntegrable (fun x => Real.log |x - y|) MeasureTheory.volume (-A) A := by
    intro y
    have : MeromorphicOn (fun x : ℝ => x - y) (Set.uIcc (-A) A) := by
      intro x _; fun_prop
    simpa [Real.norm_eq_abs] using this.intervalIntegrable_log_norm
  have hmono := intervalIntegral.integral_mono_ae (μ := MeasureTheory.volume) (a := -A) (b := A)
    (f := fun x => ∑ k, (Real.log |x - r k| - Real.log |x - X k|)) (g := fun x => Real.log |1 - s * ∑ i, a i/(x - X i)|)
    (by linarith) (by
      have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := -A) (b := A) Finset.univ (f := fun k x => (Real.log |x - r k| - Real.log |x - X k|)) (fun k _ => (hli (r k)).sub (hli (X k)))
      have e : (fun x => ∑ k, (Real.log |x - r k| - Real.log |x - X k|)) = ∑ k, fun x => (Real.log |x - r k| - Real.log |x - X k|) := by
        funext x; simp
      rw [e]; exact this) (hint A) (by
      filter_upwards [hae] with x hx
      obtain ⟨h1, h2, h3⟩ := hx
      have h4 := hval x h1
      have h5 := hr x
      have hp : 0 < ∏ i, |x - X i| := Finset.prod_pos fun i _ => abs_pos.2 (sub_ne_zero.2 (h1 i))
      have hp2 : 0 < ∏ i, |x - r i| := Finset.prod_pos fun i _ => abs_pos.2 (sub_ne_zero.2 (h2 i))
      have hn0 : 1 - s * ∑ i, a i/(x - X i) ≠ 0 := by
        intro h; apply h3; rw [h4, h, mul_zero]
      rw [h4, abs_mul, Finset.abs_prod] at h5
      have h6 := Real.log_le_log hp2 h5
      rw [Real.log_mul hp.ne' (abs_pos.2 hn0).ne', Real.log_prod (fun i _ => (abs_pos.2 (sub_ne_zero.2 (h2 i))).ne'),
        Real.log_prod (fun i _ => (abs_pos.2 (sub_ne_zero.2 (h1 i))).ne')] at h6
      simp only [Finset.sum_sub_distrib]; linarith)
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hli (r k)).sub (hli (X k)))]
  have : ∀ k, -(2*(X k)^2/A) ≤ ∫ x in (-A)..A, (Real.log |x - r k| - Real.log |x - X k|) := by
    intro k
    rw [intervalIntegral.integral_sub (hli _) (hli _), log_int, log_int]
    have h1 := (log_lin A (r k) hA (hrk k)).1
    have h2 := (log_lin A (X k) hA (hXk k)).2
    linarith
  calc -(2*(∑ k, (X k)^2)/A) = ∑ k, -(2*(X k)^2/A) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => this k

lemma cheb_fac (M : ℕ) (T : ℝ) (hT : 1 < T) : ∃ s : Fin M → ℝ, ∀ w : ℝ,
    |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| =
      |(Polynomial.Chebyshev.T ℝ M).eval (-(T^2+1)/(T^2-1))| * ∏ k, (|1 - s k * w| * |1 - (-s k) * w|) := by
  classical
  have hT2 : 0 < T^2-1 := by nlinarith
  let v : Fin M → ℝ := fun k => Real.cos ((2 * (k:ℕ) + 1) * Real.pi / (2 * M))
  have hroot := Polynomial.Chebyshev.roots_T_real M
  have hcard : (Finset.image (fun k : ℕ => Real.cos ((2 * k + 1) * Real.pi / (2 * M))) (Finset.range M)).card = M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hb : ∀ i : ℕ, i < M → (2 * (i:ℝ) + 1) * Real.pi / (2 * M) ∈ Set.Icc 0 Real.pi := by
      intro i hi
      have : (i:ℝ) + 1 ≤ M := by exact_mod_cast hi
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have := Real.injOn_cos (hb i hi) (hb j hj) hij
    field_simp at this
    have h2 : (i:ℝ) = j := by linarith
    exact_mod_cast h2
  have hvinj : Function.Injective v := by
    intro i j hij
    have := Finset.card_image_iff.1 (hcard.trans (Finset.card_range M).symm)
    exact Fin.ext (this (Finset.mem_coe.2 (Finset.mem_range.2 i.2)) (Finset.mem_coe.2 (Finset.mem_range.2 j.2)) hij)
  have hv0 : ∀ i, (Polynomial.Chebyshev.T ℝ M).eval (v i) = 0 := by
    intro i
    have : v i ∈ (Polynomial.Chebyshev.T ℝ M).roots := by
      rw [hroot, Finset.mem_val]
      exact Finset.mem_image.2 ⟨(i:ℕ), Finset.mem_range.2 i.2, rfl⟩
    exact (Polynomial.mem_roots'.1 this).2
  obtain ⟨c, hc⟩ := poly_fac v hvinj (Polynomial.Chebyshev.T ℝ M) (by rw [Polynomial.Chebyshev.natDegree_T]; simp) hv0
  have hvk : ∀ k, 0 < v k + (T^2+1)/(T^2-1) := by
    intro k
    have h1 : -1 ≤ v k := Real.neg_one_le_cos _
    have h2 : 1 < (T^2+1)/(T^2-1) := by rw [lt_div_iff₀ hT2]; linarith
    linarith
  refine ⟨fun k => Real.sqrt (2/((T^2-1)*(v k + (T^2+1)/(T^2-1)))), fun w => ?_⟩
  rw [hc]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal, abs_mul, Finset.abs_prod]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← abs_mul, ← abs_mul]
  congr 1
  have hs := Real.sq_sqrt (show 0 ≤ 2/((T^2-1)*(v k + (T^2+1)/(T^2-1))) from (div_pos two_pos (mul_pos hT2 (hvk k))).le)
  set S := Real.sqrt (2/((T^2-1)*(v k + (T^2+1)/(T^2-1)))) with hSdef
  have e : (1 - S*w)*(1 - (-S)*w) = 1 - S^2*w^2 := by ring
  rw [e, hs]
  have h1 := (hvk k).ne'
  have h2 := hT2.ne'
  have h3 : (T^2-1)*(v k + (T^2+1)/(T^2-1)) = (T^2-1)*v k + (T^2+1) := by field_simp
  have h4 : (T^2-1)*v k + (T^2+1) ≠ 0 := by rw [← h3]; exact mul_ne_zero h2 h1
  rw [h3]
  field_simp
  ring


lemma cheb_abs (M : ℕ) (x : ℝ) : (|x| ≤ 1 → |(Polynomial.Chebyshev.T ℝ M).eval x| ≤ 1) ∧
    (∀ t, 0 ≤ t → |x| = Real.cosh t → |(Polynomial.Chebyshev.T ℝ M).eval x| = Real.cosh (M*t)) := by
  constructor
  · intro h
    have h := abs_le.1 h
    rw [← Real.cos_arccos h.1 h.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  · intro t ht h
    have hneg : ∀ M : ℕ, ∀ y : ℝ, (Polynomial.Chebyshev.T ℝ M).eval (-y) = (-1)^M * (Polynomial.Chebyshev.T ℝ M).eval y := by
      intro M y
      have : ∀ M : ℕ, (Polynomial.Chebyshev.T ℝ M).eval (-y) = (-1)^M * (Polynomial.Chebyshev.T ℝ M).eval y ∧
        (Polynomial.Chebyshev.T ℝ (M+1:ℕ)).eval (-y) = (-1)^(M+1) * (Polynomial.Chebyshev.T ℝ (M+1:ℕ)).eval y := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          refine ⟨ih.2, ?_⟩
          have := Polynomial.Chebyshev.T_add_two ℝ (M:ℤ)
          have e : (Polynomial.Chebyshev.T ℝ ((M+1+1:ℕ):ℤ)) = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((M+1:ℕ):ℤ) - Polynomial.Chebyshev.T ℝ (M:ℤ) := by
            push_cast at this ⊢
            rw [show (M:ℤ)+1+1 = M+2 by ring]; exact this
          rw [e]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2, Polynomial.eval_ofNat]
          ring
      exact (this M).1
    rcases abs_choice x with h' | h'
    · rw [h'] at h
      rw [h, Polynomial.Chebyshev.T_real_cosh, abs_of_pos (Real.cosh_pos _)]; simp
    · have : x = -Real.cosh t := by linarith
      rw [this, hneg, Polynomial.Chebyshev.T_real_cosh, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.cosh_pos _)]; simp

lemma res_point (M : ℕ) (T w : ℝ) (hT : 1 < T) :
    (Real.log |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| - Real.log |(Polynomial.Chebyshev.T ℝ M).eval (-(T^2+1)/(T^2-1))|
      ≤ (if 1 ≤ |w| then -(M*(2/T) - Real.log 2) else 0) + (if T < |w| then M*(2*Real.arcosh (|w|/Real.sqrt (T^2-1))) else 0)) := by
  have hT2 : 0 < T^2-1 := by nlinarith
  set η := Real.log ((T+1)/(T-1)) with hη
  have hT1 : 0 < T - 1 := by linarith
  have hη0 : 0 ≤ η := Real.log_nonneg (by rw [le_div_iff₀ hT1]; linarith)
  have hch : Real.cosh η = (T^2+1)/(T^2-1) := by
    rw [hη, Real.cosh_log (by positivity)]
    have : T^2-1 = (T+1)*(T-1) := by ring
    rw [this]; field_simp; ring
  have hη2 : 2/T ≤ η := by
    have := Real.le_log_one_add_of_nonneg (show 0 ≤ 2/(T-1) by positivity)
    have e1 : 1 + 2/(T-1) = (T+1)/(T-1) := by field_simp; ring
    have e2 : 2*(2/(T-1))/(2/(T-1)+2) = 2/T := by field_simp; ring
    rw [e1, e2] at this; exact this
  have h0 := (cheb_abs M (-(T^2+1)/(T^2-1))).2 η hη0 (by rw [hch, neg_div, abs_neg, abs_of_pos (by positivity)])
  rw [h0]
  have hlc : M*(2/T) - Real.log 2 ≤ Real.log (Real.cosh (M*η)) := by
    have h1 : Real.exp (M*η)/2 ≤ Real.cosh (M*η) := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-(M*η)); linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2
    have : (M:ℝ)*(2/T) ≤ M*η := mul_le_mul_of_nonneg_left hη2 (Nat.cast_nonneg _)
    linarith
  have hlc0 : 0 ≤ Real.log (Real.cosh (M*η)) := Real.log_nonneg (Real.one_le_cosh _)
  have hw2 : w^2 = |w|^2 := (sq_abs w).symm
  by_cases hwT : T < |w|
  · rw [if_pos hwT, if_pos (by linarith)]
    have hs : 0 < Real.sqrt (T^2-1) := Real.sqrt_pos.2 hT2
    have hs2 : Real.sqrt (T^2-1)^2 = T^2-1 := Real.sq_sqrt hT2.le
    have hl1 : 1 ≤ (2*w^2-T^2-1)/(T^2-1) := by
      rw [le_div_iff₀ hT2, hw2]; nlinarith
    have hr1 : 1 ≤ |w|/Real.sqrt (T^2-1) := by
      rw [le_div_iff₀ hs, one_mul]
      apply le_of_sq_le_sq _ (abs_nonneg _); rw [hs2]; nlinarith
    set u := Real.arcosh ((2*w^2-T^2-1)/(T^2-1)) with hu
    have hu0 : 0 ≤ u := Real.arcosh_nonneg hl1
    have h1 := (cheb_abs M ((2*w^2-T^2-1)/(T^2-1))).2 u hu0 (by rw [hu, Real.cosh_arcosh hl1, abs_of_nonneg (by linarith)])
    rw [h1]
    have h2 : Real.log (Real.cosh (M*u)) ≤ M*u := by
      have : Real.cosh (M*u) ≤ Real.exp (M*u) := by
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.2 (show -(M*u) ≤ M*u by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hu0])
        linarith
      have := Real.log_le_log (Real.cosh_pos _) this
      rwa [Real.log_exp] at this
    have h3 : u ≤ 2*Real.arcosh (|w|/Real.sqrt (T^2-1)) := by
      have e : Real.cosh (2*Real.arcosh (|w|/Real.sqrt (T^2-1))) = 2*(|w|/Real.sqrt (T^2-1))^2 - 1 := by
        rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh hr1]; ring
      have h4 : 0 ≤ 2*Real.arcosh (|w|/Real.sqrt (T^2-1)) := by have := Real.arcosh_nonneg hr1; linarith
      rw [← Real.arcosh_cosh h4, e, hu]
      rw [Real.arcosh_le_arcosh (by linarith) (by nlinarith)]
      rw [div_pow, hs2, ← hw2]
      rw [div_le_iff₀ hT2]
      field_simp
      nlinarith
    have : (M:ℝ)*u ≤ M*(2*Real.arcosh (|w|/Real.sqrt (T^2-1))) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    linarith
  · rw [if_neg hwT, add_zero]
    have hwT := not_lt.1 hwT
    have hle : w^2 ≤ T^2 := by rw [hw2]; exact pow_le_pow_left₀ (abs_nonneg _) hwT 2
    split_ifs with h1w
    · have h1 : 1 ≤ w^2 := by rw [hw2]; nlinarith
      have h2 := (cheb_abs M ((2*w^2-T^2-1)/(T^2-1))).1 (by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ hT2]; linarith
        · rw [div_le_iff₀ hT2]; linarith)
      have := Real.log_nonpos (abs_nonneg _) h2
      linarith
    · have h2 : |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| ≤ Real.cosh (M*η) := by
        by_cases hx : |(2*w^2-T^2-1)/(T^2-1)| ≤ 1
        · exact ((cheb_abs M _).1 hx).trans (Real.one_le_cosh _)
        · have hx := (not_le.1 hx).le
          rw [(cheb_abs M _).2 (Real.arcosh _) (Real.arcosh_nonneg hx) (Real.cosh_arcosh hx).symm]
          rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Real.arcosh_nonneg hx)), abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hη0)]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [← Real.arcosh_cosh hη0, Real.arcosh_le_arcosh (by linarith) (Real.cosh_pos _), hch, abs_le]
          constructor
          · rw [← neg_div]; apply div_le_div_of_nonneg_right _ hT2.le; nlinarith [sq_nonneg w]
          · apply div_le_div_of_nonneg_right _ hT2.le; nlinarith [sq_nonneg w]
      by_cases hz : |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| = 0
      · rw [hz, Real.log_zero]; linarith
      · have := Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) h2
        linarith

lemma res_point_neg (M : ℕ) (T w : ℝ) (hT : 1 < T) :
    (Real.log |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| - Real.log |(Polynomial.Chebyshev.T ℝ M).eval (-(T^2+1)/(T^2-1))|
      ≤ (0:ℝ) + (if T < |w| then M*(2*Real.arcosh (|w|/Real.sqrt (T^2-1))) else 0)) := by
  have hT2 : 0 < T^2-1 := by nlinarith
  set η := Real.log ((T+1)/(T-1)) with hη
  have hT1 : 0 < T - 1 := by linarith
  have hη0 : 0 ≤ η := Real.log_nonneg (by rw [le_div_iff₀ hT1]; linarith)
  have hch : Real.cosh η = (T^2+1)/(T^2-1) := by
    rw [hη, Real.cosh_log (by positivity)]
    have : T^2-1 = (T+1)*(T-1) := by ring
    rw [this]; field_simp; ring
  have hη2 : 2/T ≤ η := by
    have := Real.le_log_one_add_of_nonneg (show 0 ≤ 2/(T-1) by positivity)
    have e1 : 1 + 2/(T-1) = (T+1)/(T-1) := by field_simp; ring
    have e2 : 2*(2/(T-1))/(2/(T-1)+2) = 2/T := by field_simp; ring
    rw [e1, e2] at this; exact this
  have h0 := (cheb_abs M (-(T^2+1)/(T^2-1))).2 η hη0 (by rw [hch, neg_div, abs_neg, abs_of_pos (by positivity)])
  rw [h0]
  have hlc : M*(2/T) - Real.log 2 ≤ Real.log (Real.cosh (M*η)) := by
    have h1 : Real.exp (M*η)/2 ≤ Real.cosh (M*η) := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-(M*η)); linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2
    have : (M:ℝ)*(2/T) ≤ M*η := mul_le_mul_of_nonneg_left hη2 (Nat.cast_nonneg _)
    linarith
  have hlc0 : 0 ≤ Real.log (Real.cosh (M*η)) := Real.log_nonneg (Real.one_le_cosh _)
  have hw2 : w^2 = |w|^2 := (sq_abs w).symm
  by_cases hwT : T < |w|
  · rw [if_pos hwT]
    have hs : 0 < Real.sqrt (T^2-1) := Real.sqrt_pos.2 hT2
    have hs2 : Real.sqrt (T^2-1)^2 = T^2-1 := Real.sq_sqrt hT2.le
    have hl1 : 1 ≤ (2*w^2-T^2-1)/(T^2-1) := by
      rw [le_div_iff₀ hT2, hw2]; nlinarith
    have hr1 : 1 ≤ |w|/Real.sqrt (T^2-1) := by
      rw [le_div_iff₀ hs, one_mul]
      apply le_of_sq_le_sq _ (abs_nonneg _); rw [hs2]; nlinarith
    set u := Real.arcosh ((2*w^2-T^2-1)/(T^2-1)) with hu
    have hu0 : 0 ≤ u := Real.arcosh_nonneg hl1
    have h1 := (cheb_abs M ((2*w^2-T^2-1)/(T^2-1))).2 u hu0 (by rw [hu, Real.cosh_arcosh hl1, abs_of_nonneg (by linarith)])
    rw [h1]
    have h2 : Real.log (Real.cosh (M*u)) ≤ M*u := by
      have : Real.cosh (M*u) ≤ Real.exp (M*u) := by
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.2 (show -(M*u) ≤ M*u by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hu0])
        linarith
      have := Real.log_le_log (Real.cosh_pos _) this
      rwa [Real.log_exp] at this
    have h3 : u ≤ 2*Real.arcosh (|w|/Real.sqrt (T^2-1)) := by
      have e : Real.cosh (2*Real.arcosh (|w|/Real.sqrt (T^2-1))) = 2*(|w|/Real.sqrt (T^2-1))^2 - 1 := by
        rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh hr1]; ring
      have h4 : 0 ≤ 2*Real.arcosh (|w|/Real.sqrt (T^2-1)) := by have := Real.arcosh_nonneg hr1; linarith
      rw [← Real.arcosh_cosh h4, e, hu]
      rw [Real.arcosh_le_arcosh (by linarith) (by nlinarith)]
      rw [div_pow, hs2, ← hw2]
      rw [div_le_iff₀ hT2]
      field_simp
      nlinarith
    have : (M:ℝ)*u ≤ M*(2*Real.arcosh (|w|/Real.sqrt (T^2-1))) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    linarith
  · rw [if_neg hwT, add_zero]
    have hwT := not_lt.1 hwT
    have hle : w^2 ≤ T^2 := by rw [hw2]; exact pow_le_pow_left₀ (abs_nonneg _) hwT 2
    by_cases h1w : 1 ≤ |w|
    · have h1 : 1 ≤ w^2 := by rw [hw2]; nlinarith
      have h2 := (cheb_abs M ((2*w^2-T^2-1)/(T^2-1))).1 (by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ hT2]; linarith
        · rw [div_le_iff₀ hT2]; linarith)
      have := Real.log_nonpos (abs_nonneg _) h2
      linarith
    · have h2 : |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| ≤ Real.cosh (M*η) := by
        by_cases hx : |(2*w^2-T^2-1)/(T^2-1)| ≤ 1
        · exact ((cheb_abs M _).1 hx).trans (Real.one_le_cosh _)
        · have hx := (not_le.1 hx).le
          rw [(cheb_abs M _).2 (Real.arcosh _) (Real.arcosh_nonneg hx) (Real.cosh_arcosh hx).symm]
          rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Real.arcosh_nonneg hx)), abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hη0)]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [← Real.arcosh_cosh hη0, Real.arcosh_le_arcosh (by linarith) (Real.cosh_pos _), hch, abs_le]
          constructor
          · rw [← neg_div]; apply div_le_div_of_nonneg_right _ hT2.le; nlinarith [sq_nonneg w]
          · apply div_le_div_of_nonneg_right _ hT2.le; nlinarith [sq_nonneg w]
      by_cases hz : |(Polynomial.Chebyshev.T ℝ M).eval ((2*w^2-T^2-1)/(T^2-1))| = 0
      · rw [hz, Real.log_zero]; linarith
      · have := Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) h2
        linarith

open MeasureTheory in
lemma res_core {n : ℕ} (X : Fin n → ℝ) (a : Fin n → ℝ) (E : Set ℝ) (hEm : MeasurableSet E)
    (hEb : E ⊆ Set.Icc (-1) 1) (hE : ∀ y ∈ E, 1 ≤ |∑ i, a i/(y - X i)|) (T : ℝ) (hT : 1 < T) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hdom : ∀ x, (∀ i, x ≠ X i) → T < |∑ i, a i/(x - X i)| → ∃ j, |∑ i, a i/(x - X i)|/Real.sqrt (T^2-1) ≤ c j/|x - X j|) (M : ℕ) :
    (M*(2/T) - Real.log 2) * (volume E).toReal ≤ M*(2*∑ j, Real.pi*c j) := by
  classical
  set κ := M*(2/T) - Real.log 2 with hκ
  obtain ⟨s, hs⟩ := cheb_fac M T hT
  have hlow := fun k => log_lower X a (s k)
  have hlow2 := fun k => log_lower X a (-s k)
  choose i1 n1 C1 A1 b1 using hlow
  choose i2 n2 C2 A2 b2 using hlow2
  set G : ℝ → ℝ := fun x => ∑ i, a i/(x - X i) with hG
  let Arc : Fin n → ℝ → ℝ := fun j => Set.indicator (Set.Icc (X j - c j) (X j + c j)) (fun x => arcf (c j) (x - X j))
  have hArcI : ∀ j, Integrable (Arc j) ∧ ∫ x, Arc j x = Real.pi*c j := by
    intro j
    obtain ⟨h1, h2⟩ := arcf_int (c j) (hc j)
    have hle : X j - c j ≤ X j + c j := by linarith [hc j]
    have h3 := h1.comp_sub_right (X j)
    rw [show -c j + X j = X j - c j by ring, show c j + X j = X j + c j by ring] at h3
    constructor
    · rw [integrable_indicator_iff measurableSet_Icc, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 h3
    · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_comp_sub_right (fun x => arcf (c j) x) (X j)]
      rw [show X j - c j - X j = -c j by ring, show X j + c j - X j = c j by ring, h2]
  have hArc0 : ∀ j x, x ≠ X j → 0 ≤ Arc j x := by
    intro j x hx
    apply Set.indicator_apply_nonneg
    intro hx2
    rw [arcf_eq _ _ (hc j) (sub_ne_zero.2 hx)]
    apply Real.arcosh_nonneg
    rw [le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 hx)), one_mul, abs_le]
    constructor <;> linarith [hx2.1, hx2.2]
  have hEfin : volume E ≠ ⊤ := ((measure_mono hEb).trans_lt (by simp)).ne
  let g : ℝ → ℝ := fun x => Set.indicator E (fun _ => -κ) x + M*(2*∑ j, Arc j x)
  have hgE : Integrable (Set.indicator E (fun _ => -κ)) := (integrable_indicator_iff hEm).2 (integrableOn_const hEfin)
  have hgS : Integrable (fun x => (M:ℝ)*(2*∑ j, Arc j x)) :=
    ((integrable_finsetSum _ fun j _ => (hArcI j).1).const_mul 2).const_mul _
  have hgI : Integrable g := hgE.add hgS
  have hgint : ∫ x, g x = -κ*(volume E).toReal + M*(2*∑ j, Real.pi*c j) := by
    rw [integral_add hgE hgS, integral_indicator hEm, setIntegral_const, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => (hArcI j).1]
    simp only [(hArcI _).2, smul_eq_mul, Measure.real]
    ring
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ), ∑ k, (Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|) ≤ g x := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, x ≠ X i := ae_all_iff.2 fun i => Measure.ae_ne _ _
    filter_upwards [h1, ae_all_iff.2 n1, ae_all_iff.2 n2] with x hx hn1 hn2
    have hp := res_point M T (G x) hT
    have hfac := hs (G x)
    have hT2 : 0 < T^2-1 := by nlinarith
    have hprod : ∏ k, (|1 - s k * G x| * |1 - (-s k) * G x|) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero (abs_ne_zero.2 (hn1 k)) (abs_ne_zero.2 (hn2 k))
    have hT0 : |(Polynomial.Chebyshev.T ℝ M).eval (-(T^2+1)/(T^2-1))| ≠ 0 := by
      have h2 : 1 ≤ |(-(T^2+1)/(T^2-1))| := by
        rw [neg_div, abs_neg, abs_of_pos (by positivity), le_div_iff₀ hT2]; linarith
      rw [(cheb_abs M _).2 (Real.arcosh _) (Real.arcosh_nonneg h2) (Real.cosh_arcosh h2).symm]
      exact (Real.cosh_pos _).ne'
    rw [hfac, Real.log_mul hT0 hprod, Real.log_prod (fun k _ => mul_ne_zero (abs_ne_zero.2 (hn1 k)) (abs_ne_zero.2 (hn2 k)))] at hp
    have e : ∀ k, Real.log (|1 - s k * G x| * |1 - (-s k) * G x|) = Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x| :=
      fun k => Real.log_mul (abs_ne_zero.2 (hn1 k)) (abs_ne_zero.2 (hn2 k))
    rw [Finset.sum_congr rfl (fun k _ => e k)] at hp
    have hS0 : 0 ≤ ∑ j, Arc j x := Finset.sum_nonneg fun j _ => hArc0 j x (hx j)
    have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
    have hbig : (if T < |G x| then (M:ℝ)*(2*Real.arcosh (|G x|/Real.sqrt (T^2-1))) else 0) ≤ M*(2*∑ j, Arc j x) := by
      split_ifs with hTG
      · obtain ⟨j, hj⟩ := hdom x hx hTG
        have hxj := abs_pos.2 (sub_ne_zero.2 (hx j))
        have hsq : 0 < Real.sqrt (T^2-1) := Real.sqrt_pos.2 hT2
        have h3 : 1 ≤ |G x|/Real.sqrt (T^2-1) := by
          rw [le_div_iff₀ hsq, one_mul]
          apply le_of_sq_le_sq _ (abs_nonneg _); rw [Real.sq_sqrt hT2.le]; nlinarith
        have h4 : |x - X j| ≤ c j := by
          have := h3.trans hj
          rwa [le_div_iff₀ hxj, one_mul] at this
        have h5 : Arc j x = Real.arcosh (c j/|x - X j|) := by
          have h4 := abs_le.1 h4
          have : x ∈ Set.Icc (X j - c j) (X j + c j) := ⟨by linarith [h4.1], by linarith [h4.2]⟩
          simp only [Arc, Set.indicator_of_mem this]
          exact arcf_eq _ _ (hc j) (sub_ne_zero.2 (hx j))
        have h6 : Real.arcosh (|G x|/Real.sqrt (T^2-1)) ≤ Arc j x := by
          rw [h5, Real.arcosh_le_arcosh (by linarith) (by have := h3.trans hj; linarith)]; exact hj
        have h7 : Arc j x ≤ ∑ j, Arc j x := Finset.single_le_sum (f := fun j => Arc j x) (fun j _ => hArc0 j x (hx j)) (Finset.mem_univ j)
        apply mul_le_mul_of_nonneg_left _ hM0
        linarith
      · positivity
    have hE1 : (if 1 ≤ |G x| then -(M*(2/T) - Real.log 2) else 0) + (if T < |G x| then (M:ℝ)*(2*Real.arcosh (|G x|/Real.sqrt (T^2-1))) else 0) ≤ g x ∨
        (x ∉ E ∧ κ < 0) ∨ (x ∉ E ∧ 0 ≤ κ) := by
      by_cases hxE : x ∈ E
      · left
        rw [if_pos (hE x hxE)]
        simp only [g, Set.indicator_of_mem hxE]
        rw [hκ]; linarith
      · right; rcases lt_or_ge κ 0 with h | h
        · exact Or.inl ⟨hxE, h⟩
        · exact Or.inr ⟨hxE, h⟩
    rcases hE1 with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · linarith
    · -- small M : bound log|T| directly
      have h8 := res_point_neg M T (G x) hT
      rw [hfac, Real.log_mul hT0 hprod, Real.log_prod (fun k _ => mul_ne_zero (abs_ne_zero.2 (hn1 k)) (abs_ne_zero.2 (hn2 k)))] at h8
      rw [Finset.sum_congr rfl (fun k _ => e k)] at h8
      simp only [g, Set.indicator_of_notMem h]
      linarith
    · have : (if 1 ≤ |G x| then -(M*(2/T) - Real.log 2) else 0) ≤ 0 := by
        split_ifs
        · rw [← hκ]; linarith
        · exact le_rfl
      simp only [g, Set.indicator_of_notMem h]
      linarith
  -- integrate
  have hfin : ∀ A, 0 < A → (∀ k, A1 k ≤ A) → (∀ k, A2 k ≤ A) → 1 < A → (∀ j, |X j| + c j < A) →
      -((∑ k, (C1 k + C2 k))/A) ≤ -κ*(volume E).toReal + M*(2*∑ j, Real.pi*c j) := by
    intro A hA h1 h2 h3 h4
    have hint : ∀ k, IntervalIntegrable (fun x => Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|) volume (-A) A :=
      fun k => (i1 k A).add (i2 k A)
    have hm := intervalIntegral.integral_mono_ae (μ := volume) (a := -A) (b := A)
      (f := fun x => ∑ k, (Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|)) (g := g) (by linarith)
      (by
        have := IntervalIntegrable.sum (μ := volume) (a := -A) (b := A) Finset.univ (f := fun k x => (Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|)) (fun k _ => hint k)
        have e : (fun x => ∑ k, (Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|)) = ∑ k, fun x => (Real.log |1 - s k * G x| + Real.log |1 - (-s k) * G x|) := by
          funext x; simp
        rw [e]; exact this) hgI.intervalIntegrable hpt
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)] at hm
    have hg2 : ∫ x in (-A)..A, g x = ∫ x, g x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxE : x ∉ E := fun h => hx ⟨by linarith [(hEb h).1], by linarith [(hEb h).2]⟩
      have hxA : ∀ j, Arc j x = 0 := by
        intro j
        apply Set.indicator_of_notMem
        intro h
        apply hx
        have := h4 j
        have h5 := abs_le.1 (le_refl |X j|)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [g, Set.indicator_of_notMem hxE, hxA]
    rw [hg2, hgint] at hm
    refine le_trans ?_ hm
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [intervalIntegral.integral_add (i1 k A) (i2 k A)]
    have := b1 k A (h1 k) hA
    have := b2 k A (h2 k) hA
    rw [add_div]; linarith
  by_contra hcon
  have hcon := not_le.1 hcon
  set δ := κ*(volume E).toReal - M*(2*∑ j, Real.pi*c j) with hδ
  have hδ0 : 0 < δ := by linarith
  set CC := ∑ k, (C1 k + C2 k) with hCC
  set A := 2 + ∑ k, |A1 k| + ∑ k, |A2 k| + ∑ j, (|X j| + c j) + |CC|/δ with hA
  have p1 : 0 ≤ ∑ k, |A1 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∑ k, |A2 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p3' : ∀ j, 0 ≤ |X j| + c j := fun j => add_nonneg (abs_nonneg _) (hc j).le
  have p3 : 0 ≤ ∑ j, (|X j| + c j) := Finset.sum_nonneg fun j _ => p3' j
  have p4 : 0 ≤ |CC|/δ := by positivity
  have hA0 : 0 < A := by linarith
  have := hfin A hA0 (fun k => by
      have h := Finset.single_le_sum (f := fun k => |A1 k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
      have h' := le_abs_self (A1 k)
      have h : |A1 k| ≤ ∑ k, |A1 k| := h
      linarith) (fun k => by
      have h := Finset.single_le_sum (f := fun k => |A2 k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
      have h' := le_abs_self (A2 k)
      have h : |A2 k| ≤ ∑ k, |A2 k| := h
      linarith) (by linarith) (fun j => by
      have h : |X j| + c j ≤ ∑ j, (|X j| + c j) := Finset.single_le_sum (f := fun j => |X j| + c j) (fun i _ => p3' i) (Finset.mem_univ j)
      linarith)
  have h9 : CC/A < δ := by
    rw [div_lt_iff₀ hA0]
    have : |CC| = δ*(|CC|/δ) := by field_simp
    have h10 := le_abs_self CC
    nlinarith
  linarith

open MeasureTheory in
lemma weak_res {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (E : Set ℝ) (hEm : MeasurableSet E)
    (hEb : E ⊆ Set.Icc (-1) 1) (hE : ∀ y ∈ E, 1 ≤ |∑ i, a i/(y - X i)|) :
    (volume E).toReal ≤ Real.pi * ∑ i, |a i| := by
  set S := ∑ i, |a i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → (volume E).toReal ≤ Real.pi*((1+ε)^2*S) := by
    intro ε hε
    obtain ⟨T0, hT0⟩ := dom_pole X hX a ε hε
    set T := max (T0+1) (max 2 ((1+ε)^2/ε)) with hT
    have t1 : T0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have t2 : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have t3 : (1+ε)^2/ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have hT2 : 0 < T^2-1 := by nlinarith
    have hsq : 0 < Real.sqrt (T^2-1) := Real.sqrt_pos.2 hT2
    have hrat : T ≤ (1+ε)*Real.sqrt (T^2-1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hT2.le]
      rw [div_le_iff₀ hε] at t3
      nlinarith [mul_nonneg hε.le (sq_nonneg T), mul_nonneg (mul_nonneg hε.le hε.le) (sq_nonneg T), mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ T*ε)]
    let c : Fin n → ℝ := fun j => (1+ε)*|a j|/Real.sqrt (T^2-1)
    have hc : ∀ j, 0 < c j := fun j => by have := abs_pos.2 (ha j); positivity
    have hM := res_core X a E hEm hEb hE T (by linarith) c hc (by
      intro x hx hTG
      obtain ⟨j, hj⟩ := hT0 x (t1.trans hTG)
      refine ⟨j, ?_⟩
      have := div_le_div_of_nonneg_right hj hsq.le
      refine this.trans (le_of_eq ?_)
      simp only [c]; ring)
    set μE := (volume E).toReal with hμ
    have hμ0 : 0 ≤ μE := ENNReal.toReal_nonneg
    have hsum : ∑ j, Real.pi*c j = Real.pi*((1+ε)*S/Real.sqrt (T^2-1)) := by
      rw [← Finset.mul_sum]; congr 1
      simp only [c]; rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum] at hM
    have h1 : 2/T*μE ≤ 2*(Real.pi*((1+ε)*S/Real.sqrt (T^2-1))) := by
      by_contra hcon
      have hcon := not_le.1 hcon
      obtain ⟨M, hMM⟩ := exists_nat_gt (Real.log 2*μE/(2/T*μE - 2*(Real.pi*((1+ε)*S/Real.sqrt (T^2-1)))))
      rw [div_lt_iff₀ (by linarith)] at hMM
      have := hM M
      nlinarith
    have hTp : 0 < T := by linarith
    have h2 : μE ≤ T*(Real.pi*((1+ε)*S/Real.sqrt (T^2-1))) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ T/2 by positivity)
      have e : T/2*(2/T*μE) = μE := by field_simp
      rw [e] at this; linarith
    refine h2.trans ?_
    have e : T*(Real.pi*((1+ε)*S/Real.sqrt (T^2-1))) = T/Real.sqrt (T^2-1)*(Real.pi*((1+ε)*S)) := by ring
    have h3 : T/Real.sqrt (T^2-1) ≤ 1+ε := by rw [div_le_iff₀ hsq]; exact hrat
    rw [e]
    calc _ ≤ (1+ε)*(Real.pi*((1+ε)*S)) := mul_le_mul_of_nonneg_right h3 (by have := Real.pi_pos; positivity)
      _ = _ := by ring
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.pi*((1+ε)^2*S)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi*((1+0)^2*S))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (Continuous.tendsto (by fun_prop) 0)
  have := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  simpa using this


/-- bounds on J -/
lemma kern_gain (bb x y R B : ℝ) (hb : 1 < bb) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (hxy : x ≠ y)
    (hR : 0 ≤ R) (hR2 : R^2 = (1-x^2)*(1-y^2)) (hB : B ≤ 1/Real.sqrt ((bb-x*y)^2-R^2)) :
    ((bb-1)/(bb-(x*y+R)) + (bb-1)/(bb-(x*y-R)))/2 ≤ 1 - |x-y| * B ∧ x*y+R ≤ 1 ∧ -1 ≤ x*y-R := by
  have hx2 : 0 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have hy2 : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
  have hxy1 : x*y ≤ 1 := by nlinarith [sq_nonneg (x-y)]
  have hxy2 : -1 ≤ x*y := by nlinarith [sq_nonneg (x+y)]
  have h1 : x*y+R ≤ 1 := by
    have : R ≤ 1 - x*y := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [hR2]; nlinarith [sq_nonneg (x-y)]
    linarith
  have h2 : -1 ≤ x*y-R := by
    have : R ≤ 1 + x*y := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [hR2]; nlinarith [sq_nonneg (x+y)]
    linarith
  refine ⟨?_, h1, h2⟩
  set p := bb-(x*y+R) with hp
  set q := bb-(x*y-R) with hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have e1 : (bb-x*y)^2-R^2 = p*q := by rw [hp, hq]; ring
  rw [e1] at hB
  have hs : 0 < Real.sqrt (p*q) := Real.sqrt_pos.2 (mul_pos hp0 hq0)
  have h3 : |x-y| * B ≤ |x-y|/Real.sqrt (p*q) := by
    calc |x-y| * B ≤ |x-y| * (1/Real.sqrt (p*q)) := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
      _ = _ := by ring
  have e2 : (x-y)^2 = (p-(bb-1))*(q-(bb-1)) := by
    rw [hp, hq]; linear_combination hR2
  have h4 : |x-y|/Real.sqrt (p*q) ≤ ((p-(bb-1))/p + (q-(bb-1))/q)/2 := by
    apply le_of_sq_le_sq
    · rw [div_pow, Real.sq_sqrt (mul_pos hp0 hq0).le, sq_abs, e2]
      have : (p-(bb-1))*(q-(bb-1))/(p*q) = ((p-(bb-1))/p)*((q-(bb-1))/q) := by field_simp
      rw [this]
      nlinarith [sq_nonneg ((p-(bb-1))/p - (q-(bb-1))/q)]
    · have : 0 ≤ (p-(bb-1))/p := div_nonneg (by linarith) hp0.le
      have : 0 ≤ (q-(bb-1))/q := div_nonneg (by linarith) hq0.le
      positivity
  have e3 : (p-(bb-1))/p = 1 - (bb-1)/p := by field_simp
  have e4 : (q-(bb-1))/q = 1 - (bb-1)/q := by field_simp
  rw [e3, e4] at h4
  linarith

lemma sym_poly (p : Polynomial ℝ) (n : ℕ) (hp : p.degree < n) (x : ℝ) : ∃ S : Polynomial ℝ, S.degree < n ∧
    ∀ y R : ℝ, R^2 = (1-x^2)*(1-y^2) → S.eval y = p.eval (x*y+R) + p.eval (x*y-R) := by
  have hm : ∀ m : ℕ, (∃ S : Polynomial ℝ, S.natDegree ≤ m ∧ ∀ y R : ℝ, R^2 = (1-x^2)*(1-y^2) → S.eval y = (x*y+R)^m + (x*y-R)^m) ∧
     (∃ S : Polynomial ℝ, S.natDegree ≤ m+1 ∧ ∀ y R : ℝ, R^2 = (1-x^2)*(1-y^2) → S.eval y = (x*y+R)^(m+1) + (x*y-R)^(m+1)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨Polynomial.C 2, by simp, fun y R _ => by simp; norm_num⟩, ⟨Polynomial.C (2*x) * Polynomial.X, ?_, fun y R _ => by simp; ring⟩⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    | succ m ih =>
      obtain ⟨⟨S0, d0, h0⟩, ⟨S1, d1, h1⟩⟩ := ih
      refine ⟨⟨S1, d1, h1⟩, ⟨Polynomial.C (2*x) * Polynomial.X * S1 - (Polynomial.X^2 + Polynomial.C (x^2-1)) * S0, ?_, ?_⟩⟩
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine Polynomial.natDegree_mul_le.trans ?_
          have : (Polynomial.C (2*x) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          omega
        · refine Polynomial.natDegree_mul_le.trans ?_
          have : (Polynomial.X^2 + Polynomial.C (x^2-1)).natDegree ≤ 2 := by compute_degree
          omega
      · intro y R hR
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h0 y R hR, h1 y R hR]
        have : y^2 + (x^2-1) = (x*y+R)*(x*y-R) := by linear_combination hR
        rw [this]; ring
  choose S hSd hS using fun m => (hm m).1
  refine ⟨∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * S k, ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)).2 ?_
    intro k hk
    refine (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_C_mul_le _ _)).trans_lt ?_
    have := hSd k; have := Finset.mem_range.1 hk
    exact_mod_cast (by omega : (S k).natDegree < n)
  · intro y R hR
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : p = 0 := by
        by_contra h0
        rw [Polynomial.degree_eq_natDegree h0] at hp
        simp at hp
      simp [this]
    have hd : p.natDegree < n := by
      rcases eq_or_ne p 0 with h' | h'
      · simp [h']; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h').2 hp
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' hd, Polynomial.eval_eq_sum_range' hd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hS k y R hR]; ring


lemma cosh_ge4 (z : ℝ) : 1 + z^2/2 + z^4/24 ≤ Real.cosh z := by
  have h := sum_le_hasSum (Finset.range 3) (fun i _ => by
    have : z^(2*i) = (z^i)^2 := by ring
    rw [this]; positivity) (Real.hasSum_cosh z)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp52 : 5.1322 ≤ Real.cosh (5/2) - 1 ∧ Real.cosh (5/2) ≤ 6.1323 ∧ Real.sinh (5/2) ≤ 6.0503 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  set E := Real.exp (5/2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h3 : E^2 = (Real.exp 1)^5 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h4 : (2.7182818283:ℝ)^5 ≤ (Real.exp 1)^5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  have h5 : (Real.exp 1)^5 ≤ (2.7182818286:ℝ)^5 := pow_le_pow_left₀ (Real.exp_pos _).le h2.le 5
  have l : 12.1824 ≤ E := by
    apply le_of_sq_le_sq _ hE0.le; rw [h3]; refine le_trans ?_ h4; norm_num
  have u : E ≤ 12.1825 := by
    apply le_of_sq_le_sq _ (by norm_num); rw [h3]; refine le_trans h5 ?_; norm_num
  have hi1 : E⁻¹ ≤ 0.082086 := by
    rw [inv_le_comm₀ hE0 (by norm_num)]; refine le_trans ?_ l; norm_num
  have hi2 : 0.082084 ≤ E⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hE0]; refine le_trans u ?_; norm_num
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ← hE]
  refine ⟨by linarith, by linarith, by linarith⟩

lemma cosh_tail (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.cosh (5/2) - Real.cosh (5/2*x) ≤ 25/8*(1-x^2) + 625/384*(1-x^4) + 15625/46080*(1-x^6) + 0.331*(1-x) := by
  let ψ : ℝ → ℝ := fun x => 5/2*Real.sinh (5/2*x) - 25/4*x - 625/96*x^3 - 15625/7680*x^5
  have hψd : ∀ x, HasDerivAt ψ (5/2*(Real.cosh (5/2*x)*(5/2)) - 25/4 - 625/96*(3*x^2) - 15625/7680*(5*x^4)) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => 5/2*x) (5/2) x := by simpa using (hasDerivAt_id x).const_mul (5/2:ℝ)
    have e2 := (e1.sinh).const_mul (5/2:ℝ)
    have e3 := (hasDerivAt_id x).const_mul (25/4:ℝ)
    have e4 := (hasDerivAt_pow 3 x).const_mul (625/96:ℝ)
    have e5 := (hasDerivAt_pow 5 x).const_mul (15625/7680:ℝ)
    have := ((e2.sub e3).sub e4).sub e5
    refine (this.congr_deriv ?_)
    norm_num
  have hψ : Monotone ψ := monotone_of_deriv_nonneg (fun x => (hψd x).differentiableAt) (fun x => by
    rw [(hψd x).deriv]
    have := cosh_ge4 (5/2*x)
    nlinarith)
  have hψ1 : ψ 1 ≤ 0.331 := by
    have := exp52.2.2
    simp only [ψ, mul_one]; norm_num at this ⊢; linarith
  let φ : ℝ → ℝ := fun x => Real.cosh (5/2*x) - 25/8*x^2 - 625/384*x^4 - 15625/46080*x^6 - 0.331*x
  have hφd : ∀ x, HasDerivAt φ (ψ x - 0.331) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => 5/2*x) (5/2) x := by simpa using (hasDerivAt_id x).const_mul (5/2:ℝ)
    have e2 := (e1.cosh)
    have e3 := (hasDerivAt_pow 2 x).const_mul (25/8:ℝ)
    have e4 := (hasDerivAt_pow 4 x).const_mul (625/384:ℝ)
    have e5 := (hasDerivAt_pow 6 x).const_mul (15625/46080:ℝ)
    have e6 := (hasDerivAt_id x).const_mul (0.331:ℝ)
    have := (((e2.sub e3).sub e4).sub e5).sub e6
    refine (this.congr_deriv ?_)
    simp only [ψ]; norm_num; ring
  have hφ : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun x _ => (hφd x).continuousAt.continuousWithinAt) (fun x _ => (hφd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hφd x).deriv]
    have := hψ hx.2.le
    linarith
  have := hφ ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
  simp only [φ, mul_one] at this
  linarith

noncomputable def PP (s : ℝ) : ℝ := 25/8*(2*s-s^2/2) + 625/384*(4*s-3*s^2+4*s^3/3-s^4/4) + 15625/46080*(6*s-15/2*s^2+20/3*s^3-15/4*s^4+6/5*s^5-s^6/6) + 0.331*s
noncomputable def pp (s : ℝ) : ℝ := 25/8*(2-s) + 625/384*(4-6*s+4*s^2-s^3) + 15625/46080*(6-15*s+20*s^2-15*s^3+6*s^4-s^5) + 0.331

lemma PP_cell (s d : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1) (hd : 0 ≤ d) : 2*d*pp s ≤ PP (s+d) - PP (s-d) := by
  have e : PP (s+d) - PP (s-d) - 2*d*pp s = d^3/3*(625/384*(8-6*s) + 15625/46080*(40-90*s+72*s^2-20*s^3)) + d^5/60*(15625/46080*(144-120*s)) := by
    unfold PP pp; ring
  have h1 : 0 ≤ 40-90*s+72*s^2-20*s^3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (s-1)), mul_nonneg (sub_nonneg.2 hs) hs0, sq_nonneg (s-1)]
  have h2 : 0 ≤ d^3/3*(625/384*(8-6*s) + 15625/46080*(40-90*s+72*s^2-20*s^3)) := by
    apply mul_nonneg (by positivity); nlinarith
  have h3 : 0 ≤ d^5/60*(15625/46080*(144-120*s)) := by
    apply mul_nonneg (by positivity); nlinarith
  linarith

lemma odd_sum (n m : ℕ) (hn : 0 < n) (hm : 2*m ≤ n) :
    2*∑ i ∈ Finset.range m, 1/(2*(i:ℝ)+1) - PP (2*m/n)/(Real.cosh (5/2) - 1) ≤
    ∑ i ∈ Finset.range m, 2*((Real.cosh (5/2*(1-(2*(i:ℝ)+1)/n)) - 1)/(Real.cosh (5/2) - 1))*(1/(2*(i:ℝ)+1)) := by
  have hC : 0 < Real.cosh (5/2) - 1 := by have := exp52.1; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  induction m with
  | zero => simp [PP]
  | succ m ih =>
    have ih := ih (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hk : (2*(m:ℝ)+1)/n ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast (by omega : 2*m+1 ≤ n)
    have hk0 : 0 < (2*(m:ℝ)+1)/n := by positivity
    have c := PP_cell ((2*(m:ℝ)+1)/n) (1/n) hk0.le hk (by positivity)
    have t := cosh_tail (1-(2*(m:ℝ)+1)/n) (by linarith) (by linarith)
    set s := (2*(m:ℝ)+1)/n with hs
    have e1 : s + 1/n = 2*((m+1:ℕ):ℝ)/n := by rw [hs]; push_cast; field_simp; ring
    have e2 : s - 1/n = 2*(m:ℝ)/n := by rw [hs]; field_simp; ring
    rw [e1, e2] at c
    have t2 : Real.cosh (5/2) - Real.cosh (5/2*(1-s)) ≤ s*pp s := by
      refine t.trans (le_of_eq ?_); unfold pp; ring
    have hms : 1/(2*(m:ℝ)+1) = (1/n)/s := by rw [hs]; field_simp
    have key : 2*(1/(2*(m:ℝ)+1)) - 2*(1/n)*pp s/(Real.cosh (5/2) - 1) ≤ 2*((Real.cosh (5/2*(1-s)) - 1)/(Real.cosh (5/2) - 1))*(1/(2*(m:ℝ)+1)) := by
      rw [hms]
      have : 2*((Real.cosh (5/2*(1-s)) - 1)/(Real.cosh (5/2) - 1))*((1/n)/s) - (2*((1/n)/s) - 2*(1/n)*pp s/(Real.cosh (5/2) - 1))
        = 2*(1/n)/(s*(Real.cosh (5/2) - 1))*(s*pp s - (Real.cosh (5/2) - Real.cosh (5/2*(1-s)))) := by
        field_simp; ring
      have h2 : 0 ≤ 2*(1/(n:ℝ))/(s*(Real.cosh (5/2) - 1))*(s*pp s - (Real.cosh (5/2) - Real.cosh (5/2*(1-s)))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have c2 := div_le_div_of_nonneg_right c hC.le
    rw [sub_div] at c2
    linarith

lemma log_ratio (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) : Real.log (1+u) - Real.log (1-u) ≤ 2*u + 2/3*u^3/(1-u^2) := by
  let g : ℝ → ℝ := fun u => 2*u + 2/3*u^3/(1-u^2) - (Real.log (1+u) - Real.log (1-u))
  have hd : ∀ x ∈ Set.Ico (0:ℝ) 1, HasDerivAt g (2 + (2/3*(3*x^2)*(1-x^2) - 2/3*x^3*(-(2*x)))/(1-x^2)^2 - (1/(1+x) - (-1)/(1-x))) x := by
    intro x hx
    have p : 1-x^2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have e1 : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*x)) x := by simpa using (hasDerivAt_pow 2 x).const_sub (1:ℝ)
    have e2 : HasDerivAt (fun x : ℝ => 2/3*x^3) (2/3*(3*x^2)) x := by simpa using (hasDerivAt_pow 3 x).const_mul (2/3:ℝ)
    have e3 : HasDerivAt (fun x : ℝ => 2*x) 2 x := by simpa using (hasDerivAt_id x).const_mul (2:ℝ)
    have e4 := ((hasDerivAt_id x).const_add (1:ℝ)).log (by have := hx.1; simp; linarith)
    have e5 := ((hasDerivAt_id x).const_sub (1:ℝ)).log (by have := hx.2; simp; linarith)
    exact (e3.add (e2.div e1 p)).sub (e4.sub e5)
  have hm : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx := interior_subset hx
    rw [(hd x hx).deriv]
    have p : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
    have p1 : 0 < 1+x := by linarith [hx.1]
    have p2 : 0 < 1-x := by linarith [hx.2]
    have : 2 + (2/3*(3*x^2)*(1-x^2) - 2/3*x^3*(-(2*x)))/(1-x^2)^2 - (1/(1+x) - (-1)/(1-x)) = 4/3*x^4/(1-x^2)^2 := by
      have e : 1-x^2 = (1+x)*(1-x) := by ring
      rw [e]; field_simp; ring
    rw [this]; positivity
  have := hm ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  simp [g] at this
  linarith

lemma harm_lower (m : ℕ) (hm : 2 ≤ m) : Real.log (2*m) + 1.2699 ≤ 2*∑ i ∈ Finset.range m, 1/(2*(i:ℝ)+1) := by
  have : Real.log (2*m) + 1.2699 + 1/(6*(2*(m:ℝ))^2) ≤ 2*∑ i ∈ Finset.range m, 1/(2*(i:ℝ)+1) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have h2 : Real.log (2*(2:ℕ)) = 2*Real.log 2 := by
        rw [show (2*((2:ℕ):ℝ)) = 2^2 by norm_num, Real.log_pow]; norm_num
      rw [h2]
      have := Real.log_two_lt_d9
      norm_num [Finset.sum_range_succ] at *
      linarith
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
      have hk : 0 < 2*(m:ℝ)+1 := by positivity
      have l := log_ratio (1/(2*(m:ℝ)+1)) (by positivity) (by rw [div_lt_one hk]; linarith)
      have e1 : 1 + 1/(2*(m:ℝ)+1) = 2*((m+1:ℕ):ℝ)/(2*(m:ℝ)+1) := by push_cast; field_simp; ring
      have e2 : 1 - 1/(2*(m:ℝ)+1) = 2*(m:ℝ)/(2*(m:ℝ)+1) := by field_simp; ring
      rw [e1, e2, Real.log_div (by positivity) hk.ne', Real.log_div (by positivity) hk.ne'] at l
      have e3 : 2/3*(1/(2*(m:ℝ)+1))^3/(1-(1/(2*(m:ℝ)+1))^2) + 1/(6*(2*((m+1:ℕ):ℝ))^2) ≤ 1/(6*(2*(m:ℝ))^2) := by
        have e4 : 1-(1/(2*(m:ℝ)+1))^2 = 4*m*(m+1)/(2*(m:ℝ)+1)^2 := by field_simp; ring
        rw [e4]; push_cast
        have : 1/(6*(2*(m:ℝ))^2) - (2/3*(1/(2*(m:ℝ)+1))^3/(4*m*(m+1)/(2*(m:ℝ)+1)^2) + 1/(6*(2*((m:ℝ)+1))^2)) = 1/(24*m^2*(m+1)^2*(2*m+1)) := by
          field_simp; ring
        have h : 0 ≤ 1/(24*(m:ℝ)^2*(m+1)^2*(2*m+1)) := by positivity
        linarith
      linarith
  have h : 0 ≤ 1/(6*(2*(m:ℝ))^2) := by positivity
  linarith

lemma D_num (n : ℕ) (hn : 5 ≤ n) (D : ℝ) (hD : D = ∑ i ∈ Finset.range (n/2), 2*((Real.cosh (5/2*(1-(2*(i:ℝ)+1)/n)) - 1)/(Real.cosh (5/2) - 1))*(1/(2*(i:ℝ)+1))) :
    Real.log n - D ≤ 0.556 := by
  obtain ⟨c1, c2, c3⟩ := exp52
  have hC : 0 < Real.cosh (5/2) - 1 := by linarith
  have h1 := odd_sum n (n/2) (by omega) (by omega)
  rw [← hD] at h1
  have h2 := harm_lower (n/2) (by omega)
  have hP1 : PP 1/(Real.cosh (5/2) - 1) ≤ 1.80045 := by
    rw [div_le_iff₀ hC]; unfold PP; norm_num at c1 ⊢; linarith
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · have hm2 : n/2 = m := by omega
    rw [hm2] at h1 h2
    have e : (n:ℝ) = 2*m := by rw [hm]; push_cast; ring
    have e2 : 2*(m:ℝ)/n = 1 := by rw [← e]; field_simp
    rw [e2] at h1
    rw [← e] at h2
    linarith
  · have hm2 : n/2 = m := by omega
    rw [hm2] at h1 h2
    have e : (n:ℝ) = 2*m+1 := by rw [hm]; push_cast; ring
    have hm0 : (2:ℝ) ≤ m := by linarith
    have e2 : 2*(m:ℝ)/n = 1 - 1/n := by rw [e]; field_simp; ring
    rw [e2] at h1
    have h3 : PP (1-1/n) ≤ PP 1 - 1/n*(Real.cosh (5/2) - 1) := by
      set d := 1/(n:ℝ) with hd
      have hd0 : 0 < d := by positivity
      have hd1 : d ≤ 1/5 := by rw [hd]; exact one_div_le_one_div_of_le (by norm_num) hn'
      have e3 : PP 1 - PP (1-d) = d*(25/8*(1+d/2) + 625/384*(1+d+d^2+d^3/4-d^2+d/2*0+(PP 0)*0) + 15625/46080*(1+0) + 0.331) + (PP 1 - PP (1-d) - d*(25/8*(1+d/2) + 625/384*(1+d+d^2+d^3/4-d^2+d/2*0+(PP 0)*0) + 15625/46080*(1+0) + 0.331)) := by ring
      have h5 : d*5.1323 ≤ PP 1 - PP (1-d) := by
        have : PP 1 - PP (1-d) - d*5.1323 = d*((25/8+625/384+15625/46080+0.331-5.1323) + 25/16*d + 625/384*(1/2*d + d^2/3+d^3/4) + 15625/46080*(1/2*d+d^2/3+d^3/4+d^4/5+d^5/6)) + (PP 1 - PP (1-d) - d*5.1323 - d*((25/8+625/384+15625/46080+0.331-5.1323) + 25/16*d + 625/384*(1/2*d + d^2/3+d^3/4) + 15625/46080*(1/2*d+d^2/3+d^3/4+d^4/5+d^5/6))) := by ring
        have z : PP 1 - PP (1-d) - d*5.1323 - d*((25/8+625/384+15625/46080+0.331-5.1323) + 25/16*d + 625/384*(1/2*d + d^2/3+d^3/4) + 15625/46080*(1/2*d+d^2/3+d^3/4+d^4/5+d^5/6)) = 0 := by
          unfold PP; ring
        rw [z] at this
        have : 0 ≤ d*((25/8+625/384+15625/46080+0.331-5.1323) + 25/16*d + 625/384*(1/2*d + d^2/3+d^3/4) + 15625/46080*(1/2*d+d^2/3+d^3/4+d^4/5+d^5/6)) := by
          apply mul_nonneg hd0.le
          have : (0:ℝ) ≤ 25/8+625/384+15625/46080+0.331-5.1323 := by norm_num
          positivity
        linarith
      have : d*(Real.cosh (5/2) - 1) ≤ d*5.1323 := mul_le_mul_of_nonneg_left (by linarith) hd0.le
      linarith
    have h4 : PP (1-1/n)/(Real.cosh (5/2) - 1) ≤ 1.80045 - 1/n := by
      have := div_le_div_of_nonneg_right h3 hC.le
      rw [sub_div, mul_div_assoc, div_self hC.ne', mul_one] at this
      linarith
    have h5 : Real.log n ≤ Real.log (2*m) + 1/n + 0.025 := by
      set z := (n:ℝ)/(2*m) with hz
      have hz0 : 0 < z := by positivity
      have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ (by positivity)]; linarith
      have h6 : Real.log z ≤ (z - z⁻¹)/2 := by
        have := (Real.self_le_sinh_iff).2 (Real.log_nonneg hz1)
        rwa [Real.sinh_log hz0] at this
      have h7 : Real.log z = Real.log n - Real.log (2*m) := by rw [hz, Real.log_div (by positivity) (by positivity)]
      have h8 : (z - z⁻¹)/2 ≤ 1/n + 0.025 := by
        rw [hz, e]
        have : 1/(2*(m:ℝ)+1) + 0.025 - ((2*(m:ℝ)+1)/(2*m) - ((2*(m:ℝ)+1)/(2*m))⁻¹)/2 = (0.1*m*(2*m+1) - 1)/(4*m*(2*m+1)) := by
          field_simp; ring
        have h9 : 0 ≤ (0.1*(m:ℝ)*(2*m+1) - 1)/(4*m*(2*m+1)) := by
          apply div_nonneg _ (by positivity); nlinarith
        linarith
      linarith
    linarith


lemma moment_bound {n : ℕ} (K : ℝ → ℝ → ℝ) (hsym : ∀ x y, K x y = K y x)
    (hpoly : ∀ x, ∃ p : Polynomial ℝ, p.degree < n ∧ ∀ y, K x y = p.eval y) (D : ℝ) (hD : 0 < D)
    (hpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 < K x y)
    (hen : ∀ (ι : Type) (_ : Fintype ι) (z w : ι → ℝ), D*(∑ i, w i)^2 ≤ ∑ i, ∑ k, w i * w k * K (z i) (z k))
    (X ν : Fin n → ℝ) (hXm : ∀ i, X i ∈ Set.Icc (-1:ℝ) 1) (hKν : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 < ∑ j, ν j * K x (X j))
    (ι : Type) (hι : Fintype ι) (z w : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1:ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ p : Polynomial ℝ, p.degree < n → ∑ i, w i * p.eval (z i) = ∑ i, ν i * p.eval (X i)) :
    ∑ i, w i * (1/∑ j, ν j * K (z i) (X j)) ≤ 1/D := by
  set f : ι → ℝ := fun i => 1/∑ j, ν j * K (z i) (X j) with hf
  have hf0 : ∀ i, 0 < f i := fun i => one_div_pos.2 (hKν _ (hz i))
  have hmK : ∀ i, ∑ k, w k * K (z i) (z k) = ∑ j, ν j * K (z i) (X j) := by
    intro i
    obtain ⟨p, hp, hpe⟩ := hpoly (z i)
    simp only [hpe]; exact hm p hp
  have h1 := hen ι hι z (fun i => w i * f i)
  have h2 : ∑ i, ∑ k, (w i * f i) * (w k * f k) * K (z i) (z k) ≤ ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * ((f i)^2 + (f k)^2)/2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    have h3 : 0 ≤ w i * w k * K (z i) (z k) := mul_nonneg (mul_nonneg (hw i) (hw k)) (hpos _ (hz i) _ (hz k)).le
    have h4 : f i * f k ≤ ((f i)^2 + (f k)^2)/2 := by nlinarith [sq_nonneg (f i - f k)]
    calc _ = (w i * w k * K (z i) (z k)) * (f i * f k) := by ring
      _ ≤ (w i * w k * K (z i) (z k)) * (((f i)^2 + (f k)^2)/2) := mul_le_mul_of_nonneg_left h4 h3
      _ = _ := by ring
  have h5 : ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * (f i)^2 = ∑ i, w i * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ k, (w i * w k * K (z i) (z k)) * (f i)^2 = w i * (f i)^2 * ∑ k, w k * K (z i) (z k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hmK]
    have h6 := (hKν _ (hz i)).ne'
    simp only [hf]; field_simp
  have h7 : ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * (f k)^2 = ∑ i, w i * f i := by
    rw [Finset.sum_comm, ← h5]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym (z k) (z i)]; ring
  have h8 : ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * ((f i)^2 + (f k)^2)/2 = ∑ i, w i * f i := by
    have : ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * ((f i)^2 + (f k)^2)/2 = (∑ i, ∑ k, (w i * w k * K (z i) (z k)) * (f i)^2 + ∑ i, ∑ k, (w i * w k * K (z i) (z k)) * (f k)^2)/2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, h5, h7]; ring
  rw [h8] at h2
  set t := ∑ i, w i * f i with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf0 i).le
  have h9 : D*t^2 ≤ t := h1.trans h2
  rw [le_div_iff₀ hD]
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; norm_num
  · by_contra hc
    have hc := not_le.1 hc
    nlinarith

open MeasureTheory in
lemma final_abs {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ℝ) (hX : IsRow X) (K : ℝ → ℝ → ℝ) (hsym : ∀ x y, K x y = K y x)
    (hpoly : ∀ x, ∃ p : Polynomial ℝ, p.degree < n ∧ ∀ y, K x y = p.eval y) (D : ℝ) (hD : 0 < D)
    (hpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 < K x y)
    (hen : ∀ (ι : Type) (_ : Fintype ι) (z w : ι → ℝ), D*(∑ i, w i)^2 ≤ ∑ i, ∑ k, w i * w k * K (z i) (z k))
    (τ u : ℝ) (hu : τ < u)
    (hgain : ∀ x ∈ Set.Icc (-1:ℝ) 1, (∀ i, x ≠ X i) → τ ≤ ∑ i, |∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j)| * (1 - |x - X i| * K x (X i))) :
    (volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u}).toReal ≤ Real.pi*(u-τ)/D := by
  classical
  obtain ⟨hXi, hXm⟩ := hX
  let W : Fin n → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (X i - X j)
  have hW : ∀ i, W i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hXi h).symm
  let lam : Fin n → ℝ := fun i => 1/|W i|
  have hlam : ∀ i, 0 < lam i := fun i => one_div_pos.2 (abs_pos.2 (hW i))
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set Λ := ∑ i, lam i with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun i _ => hlam i) Finset.univ_nonempty
  let ν : Fin n → ℝ := fun i => lam i/Λ
  have hν : ∀ i, 0 < ν i := fun i => div_pos (hlam i) hΛ0
  have hν1 : ∑ i, ν i = 1 := by simp only [ν]; rw [← Finset.sum_div]; exact div_self hΛ0.ne'
  have hKν : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 < ∑ j, ν j * K x (X j) := fun x hx =>
    Finset.sum_pos (fun j _ => mul_pos (hν j) (hpos x hx _ (hXm j))) Finset.univ_nonempty
  have hKc : ∀ y, Continuous fun x => K x y := by
    intro y
    obtain ⟨p, _, hp⟩ := hpoly y
    have : (fun x => K x y) = fun x => p.eval x := by funext x; rw [hsym, hp]
    rw [this]; exact p.continuous
  have hfc : ContinuousOn (fun x => 1/∑ j, ν j * K x (X j)) (Set.Icc (-1) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ fun x hx => (hKν x hx).ne'
    exact (continuous_finset_sum _ fun j _ => continuous_const.mul (hKc _)).continuousOn
  set μE := (volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u}).toReal with hμE
  have key : ∀ ε : ℝ, 0 < ε → μE ≤ Real.pi*((u-τ)*(1/D+ε)) := by
    intro ε hε
    obtain ⟨Q, hQd, hQf, hQs⟩ := dual_poly hn X ν hXm (fun i => (hν i).le) hν1 _ hfc (1/D)
      (fun ι hι z w hz hw hm => moment_bound K hsym hpoly D hD hpos hen X ν hXm hKν ι hι z w hz hw hm) ε hε
    have hQpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 < Q.eval x := fun x hx => lt_of_lt_of_le (one_div_pos.2 (hKν x hx)) (hQf x hx)
    have hut : 0 < u - τ := by linarith
    let a : Fin n → ℝ := fun i => (u-τ)/Λ*(Q.eval (X i)/W i)
    have ha : ∀ i, a i ≠ 0 := fun i => mul_ne_zero (div_pos hut hΛ0).ne' (div_ne_zero (hQpos _ (hXm i)).ne' (hW i))
    let E : Set ℝ := {x : ℝ | (x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u) ∧ ∀ i, x ≠ X i}
    have hLc : Continuous (lebesgueFunction X) := by
      unfold lebesgueFunction
      refine continuous_finset_sum _ fun i _ => ?_
      exact (continuous_finset_prod _ fun j _ => by fun_prop).abs
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u} :=
        measurableSet_Icc.inter (measurableSet_le hLc.measurable measurable_const)
      have h2 : MeasurableSet {x : ℝ | ∀ i, x ≠ X i} := by
        have : {x : ℝ | ∀ i, x ≠ X i} = (Set.range X)ᶜ := by ext x; simp [eq_comm]
        rw [this]; exact (Set.finite_range X).measurableSet.compl
      exact h1.inter h2
    have hEe : volume E = volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u} := by
      apply measure_congr
      have h1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, x ≠ X i := ae_all_iff.2 fun i => Measure.ae_ne _ _
      filter_upwards [h1] with x hx
      apply propext
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    have hres := weak_res X hXi a ha E hEm (fun x hx => hx.1.1) (by
      rintro x ⟨⟨hxI, hxL⟩, hxX⟩
      set Pn := ∏ j, (x - X j) with hPn
      have hPn0 : Pn ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hxX j)
      have hell : ∀ i, ∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j) = Pn/((x - X i)*W i) := by
        intro i
        rw [Finset.prod_div_distrib, hPn, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have := sub_ne_zero.2 (hxX i)
        have := hW i
        simp only [W] at *
        field_simp
      have hsum : ∑ i, a i/(x - X i) = (u-τ)/Λ*(Q.eval x/Pn) := by
        rw [lag_interp X hXi Q hQd x, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hell]
        have := sub_ne_zero.2 (hxX i)
        have := hW i
        simp only [a]; field_simp
      have hg := hgain x hxI hxX
      have h1 : ∑ i, |∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j)| * (1 - |x - X i| * K x (X i)) =
          lebesgueFunction X x - |Pn| * Λ * ∑ j, ν j * K x (X j) := by
        unfold lebesgueFunction
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hell, abs_div, abs_mul]
        have h2 := (abs_pos.2 (sub_ne_zero.2 (hxX i))).ne'
        have h3 := (abs_pos.2 (hW i)).ne'
        simp only [ν, lam]; field_simp
      rw [h1] at hg
      have hk := hKν x hxI
      have h4 : |Pn| * Λ * ∑ j, ν j * K x (X j) ≤ u - τ := by linarith
      have h5 := hQf x hxI
      rw [div_le_iff₀ hk] at h5
      rw [hsum, abs_mul, abs_of_pos (div_pos hut hΛ0), abs_div, abs_of_pos (hQpos x hxI)]
      have hP := abs_pos.2 hPn0
      have e : (u-τ)/Λ*(Q.eval x/|Pn|) = (u-τ)*Q.eval x/(Λ * |Pn|) := by field_simp
      rw [e, le_div_iff₀ (by positivity), one_mul]
      have h6 := mul_le_mul_of_nonneg_left h4 (hQpos x hxI).le
      have h7 : Λ * |Pn| * 1 ≤ Λ * |Pn| * (Q.eval x*∑ j, ν j * K x (X j)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith)
    rw [hEe] at hres
    refine hres.trans ?_
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    have h1 : ∑ i, |a i| = (u-τ)*∑ i, ν i * Q.eval (X i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, ν, lam]
      rw [abs_mul, abs_of_pos (div_pos hut hΛ0), abs_div, abs_of_pos (hQpos _ (hXm i))]
      have h3 := (abs_pos.2 (hW i)).ne'
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hQs hut.le
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.pi*((u-τ)*(1/D+ε))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi*((u-τ)*(1/D+0)))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (Continuous.tendsto (by fun_prop) 0)
  have := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  refine this.trans (le_of_eq ?_)
  field_simp; ring


lemma sin_nat (n : ℕ) (x : ℝ) : |Real.sin (n*x)| ≤ n*|Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n+1:ℕ):ℝ)*x = n*x + x := by push_cast; ring
    rw [e, Real.sin_add]
    have h1 := abs_add_le (Real.sin (n*x)*Real.cos x) (Real.cos (n*x)*Real.sin x)
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg (Real.sin (n*x)))
    have h3 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (n*x)) (abs_nonneg (Real.sin x))
    push_cast; linarith

lemma sinh_nat (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 0 < x) : n*Real.sinh x < Real.sinh (n*x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    rw [Real.sinh_two_mul]
    have h1 := Real.one_lt_cosh.2 hx.ne'
    have h2 := Real.sinh_pos_iff.2 hx
    nlinarith
  | succ n hn ih =>
    have e : ((n+1:ℕ):ℝ)*x = n*x + x := by push_cast; ring
    rw [e, Real.sinh_add]
    have h1 := Real.one_le_cosh x
    have h2 := Real.sinh_pos_iff.2 hx
    have h3 := Real.one_le_cosh (n*x)
    have h4 : 0 ≤ Real.sinh (n*x) := Real.sinh_nonneg_iff.2 (by positivity)
    push_cast; nlinarith

lemma one_sub_cheb (n : ℕ) (v : ℝ) (h1 : -1 ≤ v) (h2 : v ≤ 1) :
    0 ≤ 1 - (Polynomial.Chebyshev.T ℝ n).eval v ∧ 1 - (Polynomial.Chebyshev.T ℝ n).eval v ≤ 2 ∧
    1 - (Polynomial.Chebyshev.T ℝ n).eval v ≤ n^2*(1-v) := by
  rw [← Real.cos_arccos h1 h2, Polynomial.Chebyshev.T_real_cos]
  set θ := Real.arccos v
  have a1 := Real.cos_le_one ((n:ℤ)*θ)
  have a2 := Real.neg_one_le_cos ((n:ℤ)*θ)
  refine ⟨by linarith, by linarith, ?_⟩
  have h := sin_nat n (θ/2)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at h3
  have e1 : Real.cos ((n:ℤ)*θ) = 1 - 2*Real.sin (n*(θ/2))^2 := by
    rw [show ((n:ℤ):ℝ)*θ = 2*(n*(θ/2)) by push_cast; ring, Real.cos_two_mul, Real.sin_sq]; ring
  have e2 : Real.cos θ = 1 - 2*Real.sin (θ/2)^2 := by
    rw [show θ = 2*(θ/2) by ring, Real.cos_two_mul, Real.sin_sq]; ring_nf
  rw [e1]
  have e3 : (n:ℝ)^2*(1 - Real.cos θ) = 2*(n^2*Real.sin (θ/2)^2) := by rw [e2]; ring
  rw [e3]; linarith

lemma cosh_nat (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : 0 < x) : n^2*(Real.cosh x - 1) < Real.cosh (n*x) - 1 := by
  have h := sinh_nat n hn (x/2) (by linarith)
  have h2 : 0 ≤ n*Real.sinh (x/2) := mul_nonneg (Nat.cast_nonneg _) (Real.sinh_nonneg_iff.2 (by linarith))
  have h3 := pow_lt_pow_left₀ h h2 two_ne_zero
  have e1 : Real.cosh (n*x) = 1 + 2*Real.sinh (n*(x/2))^2 := by
    rw [show (n:ℝ)*x = 2*(n*(x/2)) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have e2 : Real.cosh x = 1 + 2*Real.sinh (x/2)^2 := by
    conv_lhs => rw [show x = 2*(x/2) by ring]
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  rw [e1, e2]; nlinarith

lemma lg_poly (n : ℕ) : (∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ y, lg n y = p.eval y) ∧ (∃ p : Polynomial ℝ, p.natDegree ≤ n+1 ∧ ∀ y, lg (n+1) y = p.eval y) := by
  induction n with
  | zero => exact ⟨⟨1, by simp, by simp [lg]⟩, ⟨Polynomial.X, by simp, by simp [lg]⟩⟩
  | succ n ih =>
    obtain ⟨⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩ := ih
    refine ⟨⟨q, hq, hqe⟩, ⟨Polynomial.C (1/((n:ℝ)+2)) * (Polynomial.C (2*(n:ℝ)+3) * Polynomial.X * q - Polynomial.C ((n:ℝ)+1) * p), ?_, ?_⟩⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · have : (Polynomial.C (2*(n:ℝ)+3) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        refine Polynomial.natDegree_mul_le.trans ?_; omega
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; omega
    · intro y
      rw [lg]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, ← hpe, ← hqe]
      ring

lemma ch2_cont (n : ℕ) : Continuous (ch2 n) := by
  have : ch2 n = fun v => ∑ a ∈ Finset.range (n+1), (2*(a:ℝ)+1) * dc n a * lg a v := by
    funext v; exact ch2_exp v n n le_rfl
  rw [this]; exact continuous_finset_sum _ fun a _ => continuous_const.mul (lg_cont a)

lemma ch2_one (n : ℕ) : ch2 n 1 = n+1 ∧ ch2 (n+1) 1 = n+2 := by
  induction n with
  | zero => simp [ch2]
  | succ n ih => refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩; rw [ch2, ih.1, ih.2]; push_cast; ring

lemma even_sum (F : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Finset.range m, (if j % 2 = 0 then F j else 0) = ∑ i ∈ Finset.range ((m+1)/2), F (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨k, h | h⟩
    · rw [show (m+1+1)/2 = k+1 by omega, show (m+1)/2 = k by omega, Finset.sum_range_succ, if_pos (by omega), h]
    · rw [show (m+1+1)/2 = (m+1)/2 by omega, if_neg (by omega), add_zero]

noncomputable def bet (n j : ℕ) : ℝ := 2*(Real.cosh (((n-1-j:ℕ):ℝ)*(5/2/n)) - 1)/(Real.cosh (5/2) - 1)
noncomputable def BB (n : ℕ) (v : ℝ) : ℝ := ∑ j ∈ Finset.range (n-1), bet n j * ch2 j v
noncomputable def kap (n l : ℕ) : ℝ := ∑ j ∈ Finset.range (n-1), bet n j * ((2*(l:ℝ)+1) * dc j l)
noncomputable def KK (n : ℕ) (x y : ℝ) : ℝ := ∑ l ∈ Finset.range (n-1), kap n l * (lg l x * lg l y)

lemma bet_nonneg (n j : ℕ) : 0 ≤ bet n j := by
  unfold bet
  have := Real.one_le_cosh (((n-1-j:ℕ):ℝ)*(5/2/n))
  have := Real.one_le_cosh (5/2)
  apply div_nonneg <;> linarith

lemma BB_ident (n : ℕ) (hn : 5 ≤ n) (v : ℝ) :
    (Real.cosh (5/2/n) - v)*(1-v)*((Real.cosh (5/2) - 1)*BB n v) = (Real.cosh (5/2) - 1)*(1-v) - (Real.cosh (5/2/n) - 1)*(1 - (Polynomial.Chebyshev.T ℝ n).eval v) := by
  have hC : Real.cosh (5/2) - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_cosh.2 (by norm_num))).ne'
  have h := B_ident (5/2/n) v (fun k => (Polynomial.Chebyshev.T ℝ (k:ℕ)).eval v) (by simp) (by simp) (by
    intro k
    have h := Polynomial.Chebyshev.T_add_two ℝ (k:ℤ)
    push_cast
    rw [h]; simp) (n-1)
  have hn1 : ((n-1:ℕ):ℝ)+1 = n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [hn1, show n-1+1 = n by omega, show (n:ℝ)*(5/2/n) = 5/2 by field_simp] at h
  rw [← h]
  congr 1
  unfold BB; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold bet; field_simp

lemma BB_props (n : ℕ) (hn : 5 ≤ n) (v : ℝ) (h1 : -1 ≤ v) (h2 : v ≤ 1) :
    0 < BB n v ∧ BB n v ≤ 1/(Real.cosh (5/2/n) - v) ∧
    (Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - v) ≤ 1 - (1-v)*BB n v ∧
    1 - (1-v)*BB n v ≤ (Real.cosh (5/2) + 1)/(Real.cosh (5/2) - 1)*((Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - v)) := by
  have hn0 : (0:ℝ) < n := by positivity
  have hC : 0 < Real.cosh (5/2) - 1 := (sub_pos.2 (Real.one_lt_cosh.2 (by norm_num)))
  have hb : 0 < Real.cosh (5/2/n) - 1 := (sub_pos.2 (Real.one_lt_cosh.2 (by positivity)))
  have hcn := cosh_nat n (by omega) (5/2/n) (by positivity)
  rw [show (n:ℝ)*(5/2/n) = 5/2 by field_simp] at hcn
  have hcont : Continuous (BB n) := continuous_finset_sum _ fun j _ => continuous_const.mul (ch2_cont j)
  have hupper : ∀ v ∈ Set.Icc (-1:ℝ) 1, BB n v * (Real.cosh (5/2/n) - v) ≤ 1 := by
    have hcl : IsClosed {v : ℝ | BB n v * (Real.cosh (5/2/n) - v) ≤ 1} :=
      isClosed_le (hcont.mul (by fun_prop)) continuous_const
    have hsub : Set.Ico (-1:ℝ) 1 ⊆ {v : ℝ | BB n v * (Real.cosh (5/2/n) - v) ≤ 1} := by
      intro v hv
      have hi := BB_ident n hn v
      obtain ⟨t1, t2, t3⟩ := one_sub_cheb n v hv.1 hv.2.le
      have hv1 : 0 < 1 - v := by linarith [hv.2]
      have h3 : ((Real.cosh (5/2) - 1)*(1-v))*(BB n v * (Real.cosh (5/2/n) - v)) ≤ ((Real.cosh (5/2) - 1)*(1-v))*1 := by
        nlinarith [mul_nonneg hb.le t1]
      exact le_of_mul_le_mul_left h3 (mul_pos hC hv1)
    have := (hcl.closure_subset_iff).2 hsub
    rw [closure_Ico (by norm_num)] at this
    exact this
  have hbv : 0 < Real.cosh (5/2/n) - v := by linarith
  have hi := BB_ident n hn v
  obtain ⟨t1, t2, t3⟩ := one_sub_cheb n v h1 h2
  have hJ : 1 - (1-v)*BB n v = (Real.cosh (5/2/n) - 1)*((Real.cosh (5/2) - 1) + (1 - (Polynomial.Chebyshev.T ℝ n).eval v))/((Real.cosh (5/2) - 1)*(Real.cosh (5/2/n) - v)) := by
    rw [eq_div_iff (mul_pos hC hbv).ne']
    linear_combination (-1:ℝ)*hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le h2 with h | h
    · subst h
      unfold BB
      apply Finset.sum_pos'
      · intro j _; rw [(ch2_one j).1]; exact mul_nonneg (bet_nonneg n j) (by positivity)
      · refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
        rw [(ch2_one 0).1]
        apply mul_pos _ (by norm_num)
        unfold bet
        have : 0 < ((n-1-0:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-1-0)
        have := Real.one_lt_cosh.2 (show ((n-1-0:ℕ):ℝ)*(5/2/n) ≠ 0 by positivity)
        apply div_pos _ hC; linarith
    · have hv1 : 0 < 1 - v := by linarith
      have h3 : 0 < (Real.cosh (5/2/n) - v)*(1-v)*((Real.cosh (5/2) - 1)*BB n v) := by
        rw [hi]
        have := mul_le_mul_of_nonneg_left t3 hb.le
        have := mul_lt_mul_of_pos_right hcn hv1
        nlinarith
      have h4 := (pos_iff_pos_of_mul_pos h3).1 (mul_pos hbv hv1)
      exact (pos_iff_pos_of_mul_pos h4).1 hC
  · rw [le_div_iff₀ hbv]; exact hupper v ⟨h1, h2⟩
  · rw [hJ, div_le_div_iff₀ hbv (mul_pos hC hbv)]
    have := mul_nonneg (mul_nonneg hb.le t1) hbv.le
    nlinarith
  · rw [hJ]
    have e : (Real.cosh (5/2) + 1)/(Real.cosh (5/2) - 1)*((Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - v)) = (Real.cosh (5/2/n) - 1)*(Real.cosh (5/2) + 1)/((Real.cosh (5/2) - 1)*(Real.cosh (5/2/n) - v)) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (mul_pos hC hbv).le
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith

lemma KK_avg (n : ℕ) (hn : 5 ≤ n) (x y R : ℝ) (hR : R^2 = (1-x^2)*(1-y^2)) :
    Real.pi * KK n x y = ∫ s in (0:ℝ)..Real.pi, BB n (x*y+R*Real.cos s) := by
  have hB : ∀ v, BB n v = ∑ l ∈ Finset.range (n-1), kap n l * lg l v := by
    intro v
    unfold BB kap
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [ch2_exp v j (n-2) (by omega), show n-2+1 = n-1 by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hB]
  rw [intervalIntegral.integral_finsetSum]
  · unfold KK; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, (lg_avg x y R hR l).1.1]; ring
  · intro l _
    exact ((continuous_const.mul ((lg_cont l).comp (by fun_prop)))).intervalIntegrable _ _

lemma lower_bound (n : ℕ) (hn : 5 ≤ n) (X : Fin n → ℝ) (hX : IsRow X) (u : ℝ) (hu : 1 ≤ u) (hu2 : u ≤ 2/Real.pi*Real.log n) :
    (MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u}).toReal ≤ Real.pi*u/Real.log n := by
  obtain ⟨c1, c2, c3⟩ := exp52
  have hC : 0 < Real.cosh (5/2) - 1 := by linarith
  have hkap : ∀ l, 0 ≤ kap n l := fun l => Finset.sum_nonneg fun j _ => mul_nonneg (bet_nonneg n j) (mul_nonneg (by positivity) (dc_nonneg _ _))
  set τ := (Real.cosh (5/2) - 1)/(2*(Real.cosh (5/2) + 1)) with hτ
  have hbb : 1 < Real.cosh (5/2/n) := Real.one_lt_cosh.2 (by positivity)
  have hR : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ (1-x^2)*(1-y^2) := fun x hx y hy =>
    mul_nonneg (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])
  have hvr : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, ∀ s, -1 ≤ x*y + Real.sqrt ((1-x^2)*(1-y^2))*Real.cos s ∧ x*y + Real.sqrt ((1-x^2)*(1-y^2))*Real.cos s ≤ 1 := by
    intro x hx y hy s
    set R := Real.sqrt ((1-x^2)*(1-y^2)) with hRd
    have r0 : 0 ≤ R := Real.sqrt_nonneg _
    have r2 : R^2 = (1-x^2)*(1-y^2) := Real.sq_sqrt (hR x hx y hy)
    have b1 : R ≤ 1 - x*y := by
      apply le_of_sq_le_sq _ (by nlinarith [sq_nonneg (x-y), hx.1, hx.2, hy.1, hy.2]); rw [r2]; nlinarith [sq_nonneg (x-y)]
    have b2 : R ≤ 1 + x*y := by
      apply le_of_sq_le_sq _ (by nlinarith [sq_nonneg (x+y), hx.1, hx.2, hy.1, hy.2]); rw [r2]; nlinarith [sq_nonneg (x+y)]
    have s1 := Real.cos_le_one s
    have s2 := Real.neg_one_le_cos s
    constructor <;> nlinarith
  have hBc : Continuous (BB n) := continuous_finset_sum _ fun j _ => continuous_const.mul (ch2_cont j)
  have hpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 < KK n x y := by
    intro x hx y hy
    have h := KK_avg n hn x y (Real.sqrt ((1-x^2)*(1-y^2))) (Real.sq_sqrt (hR x hx y hy))
    have h2 : 0 < Real.pi * KK n x y := by
      rw [h]
      apply intervalIntegral.intervalIntegral_pos_of_pos_on ((hBc.comp (by fun_prop)).intervalIntegrable _ _) _ Real.pi_pos
      intro s _
      exact (BB_props n hn _ (hvr x hx y hy s).1 (hvr x hx y hy s).2).1
    exact (pos_iff_pos_of_mul_pos h2).1 Real.pi_pos
  set D := kap n 0 with hD
  have hDnum : D = ∑ i ∈ Finset.range (n/2), 2*((Real.cosh (5/2*(1-(2*(i:ℝ)+1)/n)) - 1)/(Real.cosh (5/2) - 1))*(1/(2*(i:ℝ)+1)) := by
    rw [hD]; unfold kap
    have e : ∀ j, bet n j * ((2*((0:ℕ):ℝ)+1) * dc j 0) = if j % 2 = 0 then bet n j * (1/((j:ℝ)+1)) else 0 := by
      intro j; rw [dc_zero]; split_ifs <;> simp
    simp only [e]
    rw [even_sum (fun j => bet n j * (1/((j:ℝ)+1))), show (n-1+1)/2 = n/2 by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    unfold bet
    have : ((n-1-2*i:ℕ):ℝ)*(5/2/n) = 5/2*(1-(2*(i:ℝ)+1)/n) := by
      rw [show n-1-2*i = n-(2*i+1) by omega, Nat.cast_sub (by omega)]; push_cast; field_simp
    rw [this]; push_cast; ring
  have hDb := D_num n hn D hDnum
  have hlog : 1.6 ≤ Real.log n := by
    have h5 : Real.log 5 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have : 1.6 ≤ Real.log 5 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 := Real.exp_one_lt_d9
      have h3 : (Real.exp 1.6)^5 = (Real.exp 1)^8 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h4 : (Real.exp 1)^8 ≤ (2.7182818286:ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 8
      apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
      rw [h3]; refine h4.trans ?_; norm_num
    linarith
  have hD0 : 0 < D := by linarith
  have hen : ∀ (ι : Type) (_ : Fintype ι) (z w : ι → ℝ), D*(∑ i, w i)^2 ≤ ∑ i, ∑ k, w i * w k * KK n (z i) (z k) := by
    intro ι _ z w
    have e : ∑ i, ∑ k, w i * w k * KK n (z i) (z k) = ∑ l ∈ Finset.range (n-1), kap n l * (∑ i, w i * lg l (z i))^2 := by
      unfold KK
      simp only [Finset.mul_sum]
      have : ∀ i, ∑ k, ∑ l ∈ Finset.range (n-1), w i * w k * (kap n l * (lg l (z i) * lg l (z k))) = ∑ l ∈ Finset.range (n-1), ∑ k, w i * w k * (kap n l * (lg l (z i) * lg l (z k))) := fun i => Finset.sum_comm
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have h1 := Finset.single_le_sum (f := fun l => kap n l * (∑ i, w i * lg l (z i))^2) (fun l _ => mul_nonneg (hkap l) (sq_nonneg _)) (Finset.mem_range.2 (by omega : 0 < n-1))
    simpa [lg] using h1
  have hpoly : ∀ x, ∃ p : Polynomial ℝ, p.degree < n ∧ ∀ y, KK n x y = p.eval y := by
    intro x
    choose p hp hpe using fun l => (lg_poly l).1
    refine ⟨∑ l ∈ Finset.range (n-1), Polynomial.C (kap n l * lg l x) * p l, ?_, ?_⟩
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)).2 ?_
      intro l hl
      refine (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_C_mul_le _ _)).trans_lt ?_
      have := hp l; have := Finset.mem_range.1 hl
      exact_mod_cast (by omega : (p l).natDegree < n)
    · intro y; unfold KK; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← hpe]; ring
  have hsym : ∀ x y, KK n x y = KK n y x := fun x y => Finset.sum_congr rfl fun l _ => by ring
  have hJpoly : ∃ p : Polynomial ℝ, p.degree < n ∧ ∀ v, 1 - (1-v)*BB n v = p.eval v := by
    choose p hp hpe using fun l => (lg_poly l).1
    have hch : ∀ j, ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ v, ch2 j v = q.eval v := by
      intro j
      refine ⟨∑ a ∈ Finset.range (j+1), Polynomial.C ((2*(a:ℝ)+1) * dc j a) * p a, ?_, ?_⟩
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
        have := Finset.mem_range.1 ha
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((hp a).trans (by omega))
      · intro v; rw [ch2_exp v j j le_rfl, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, hpe]
    choose q hq hqe using hch
    have hd : (1 - (1 - Polynomial.X) * ∑ j ∈ Finset.range (n-1), Polynomial.C (bet n j) * q j : Polynomial ℝ).natDegree ≤ n-1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree
      have h2 : (∑ j ∈ Finset.range (n-1), Polynomial.C (bet n j) * q j).natDegree ≤ n-2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
        have := Finset.mem_range.1 ha
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((hq a).trans (by omega))
      omega
    refine ⟨_, (Polynomial.degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast (by omega : n-1 < n)), ?_⟩
    intro v
    simp [BB, Polynomial.eval_finsetSum, ← hqe]
  obtain ⟨pJ, hpJd, hpJ⟩ := hJpoly
  have hgain : ∀ x ∈ Set.Icc (-1:ℝ) 1, (∀ i, x ≠ X i) → τ ≤ ∑ i, |∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j)| * (1 - |x - X i| * KK n x (X i)) := by
    intro x hx hxX
    obtain ⟨S, hSd, hS⟩ := sym_poly pJ n hpJd x
    have hSx := lag_interp X hX.1 S hSd x
    have hR1 : (1-x^2)^2 = (1-x^2)*(1-x^2) := by ring
    have h1 : 1 ≤ S.eval x := by
      rw [hS x (1-x^2) hR1, ← hpJ, ← hpJ]
      have h2 := (BB_props n hn (x*x-(1-x^2)) (by nlinarith) (by nlinarith [hx.1, hx.2])).2.2.1
      have h3 : 0 ≤ (Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - (x*x-(1-x^2))) := by
        apply div_nonneg (by linarith); nlinarith [hx.1, hx.2]
      have e : x*x+(1-x^2) = 1 := by ring
      rw [e]; linarith
    have h4 : ∀ i, τ*S.eval (X i) ≤ 1 - |x - X i| * KK n x (X i) ∧ 0 ≤ S.eval (X i) := by
      intro i
      have hy := hX.2 i
      set y := X i
      set R := Real.sqrt ((1-x^2)*(1-y^2)) with hRd
      have r0 : 0 ≤ R := Real.sqrt_nonneg _
      have r2 : R^2 = (1-x^2)*(1-y^2) := Real.sq_sqrt (hR x hx y hy)
      have hKb : KK n x y ≤ 1/Real.sqrt ((Real.cosh (5/2/n)-x*y)^2-R^2) := by
        have hv := hvr x hx y hy
        have hv0 := (hv 0).2
        rw [Real.cos_zero, mul_one] at hv0
        have hint := pois_int (Real.cosh (5/2/n) - x*y) R r0 (by linarith)
        have hav := KK_avg n hn x y R r2
        have hle : (∫ s in (0:ℝ)..Real.pi, BB n (x*y+R*Real.cos s)) ≤ ∫ s in (0:ℝ)..Real.pi, 1/(Real.cosh (5/2/n) - x*y - R*Real.cos s) := by
          apply intervalIntegral.integral_mono_on Real.pi_pos.le ((hBc.comp (by fun_prop)).intervalIntegrable _ _)
          · apply Continuous.intervalIntegrable
            refine continuous_const.div (by fun_prop) fun s => ?_
            have := (hv s).2
            apply ne_of_gt; linarith
          · intro s _
            have := (BB_props n hn _ (hv s).1 (hv s).2).2.1
            rw [show Real.cosh (5/2/n) - x*y - R*Real.cos s = Real.cosh (5/2/n) - (x*y + R*Real.cos s) by ring]; exact this
        rw [← hav, hint] at hle
        have : Real.pi*(1/Real.sqrt ((Real.cosh (5/2/n)-x*y)^2-R^2)) = Real.pi/Real.sqrt ((Real.cosh (5/2/n)-x*y)^2-R^2) := by ring
        rw [← this] at hle
        exact le_of_mul_le_mul_left hle Real.pi_pos
      obtain ⟨g1, g2, g3⟩ := kern_gain _ x y R _ hbb hx hy (hxX i) r0 r2 hKb
      have p1 := (BB_props n hn (x*y+R) (by linarith) g2).2.2
      have p2 := (BB_props n hn (x*y-R) g3 (by linarith)).2.2
      rw [hS y R r2, ← hpJ, ← hpJ]
      set m1 := (Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - (x*y+R))
      set m2 := (Real.cosh (5/2/n) - 1)/(Real.cosh (5/2/n) - (x*y-R))
      have m10 : 0 ≤ m1 := div_nonneg (by linarith) (by linarith)
      have m20 : 0 ≤ m2 := div_nonneg (by linarith) (by linarith)
      have hτ0 : 0 ≤ τ := by rw [hτ]; apply div_nonneg <;> linarith
      constructor
      · have h5 := mul_le_mul_of_nonneg_left (add_le_add p1.2 p2.2) hτ0
        have h6 : τ*((Real.cosh (5/2) + 1)/(Real.cosh (5/2) - 1)*m1 + (Real.cosh (5/2) + 1)/(Real.cosh (5/2) - 1)*m2) = (m1+m2)/2 := by
          rw [hτ]
          have h7 : Real.cosh (5/2) + 1 ≠ 0 := by linarith
          have h8 := hC.ne'
          field_simp
        linarith
      · linarith [p1.1, p2.1]
    calc τ ≤ τ*S.eval x := by
          have hτ0 : 0 ≤ τ := by rw [hτ]; apply div_nonneg <;> linarith
          nlinarith
      _ ≤ ∑ i, |∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j)| * (τ*S.eval (X i)) := by
          rw [hSx, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hτ0 : 0 ≤ τ := by rw [hτ]; apply div_nonneg <;> linarith
          have := mul_le_mul_of_nonneg_left (le_abs_self (∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j))) (mul_nonneg hτ0 (h4 i).2)
          linarith
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h4 i).1 (abs_nonneg _)
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one (by linarith)]; linarith
  have hfin := final_abs (by omega) X hX (KK n) hsym hpoly D hD0 hpos hen τ u (by linarith) hgain
  refine hfin.trans ?_
  have hL0 : 0 < Real.log n := by linarith
  rw [div_le_div_iff₀ hD0 hL0]
  have hτ2 : 0.3597 ≤ τ := by
    rw [hτ, le_div_iff₀ (by linarith)]; linarith
  have hp3 := Real.pi_gt_d2
  have k1 : (Real.log n - D)*u ≤ τ*Real.log n := by
    have h1 : (Real.log n - D)*u ≤ 0.556*u := mul_le_mul_of_nonneg_right hDb (by linarith)
    have h2 : 0.556*(2/Real.pi) ≤ 0.3597 := by
      rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos]; linarith
    have h3 : 0.556*u ≤ 0.556*(2/Real.pi*Real.log n) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 hL0.le
    have h5 := mul_le_mul_of_nonneg_right hτ2 hL0.le
    linarith
  have : Real.pi*(u*D) - Real.pi*((u-τ)*Real.log n) = Real.pi*(τ*Real.log n - (Real.log n - D)*u) := by ring
  have h9 : 0 ≤ Real.pi*(τ*Real.log n - (Real.log n - D)*u) := mul_nonneg Real.pi_pos.le (by linarith)
  linarith


lemma riem (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 ≤ k ∧
    (∑ i ∈ Finset.range k, β*Real.sin ((2*(i:ℝ)+1)*Real.pi/(2*k))/Real.sqrt (1-(β*Real.cos ((2*(i:ℝ)+1)*Real.pi/(2*k)))^2))/k ≤ 2/Real.pi*Real.arcsin β + ε := by
  let g : ℝ → ℝ := fun s => β*Real.sin s/Real.sqrt (1-(β*Real.cos s)^2)
  have hd : ∀ s, 0 < 1-(β*Real.cos s)^2 := by
    intro s
    have h2 := Real.cos_sq_le_one s
    have : (β*Real.cos s)^2 ≤ β^2 := by rw [mul_pow]; nlinarith [sq_nonneg β]
    nlinarith
  have hgc : Continuous g := (by fun_prop : Continuous fun s => β*Real.sin s).div (by fun_prop) fun s => (Real.sqrt_pos.2 (hd s)).ne'
  have hder : ∀ s, HasDerivAt (fun s => -Real.arcsin (β*Real.cos s)) (g s) s := by
    intro s
    have hh := hd s
    have a1 : β*Real.cos s ≠ -1 := by intro h; rw [h] at hh; norm_num at hh
    have a2 : β*Real.cos s ≠ 1 := by intro h; rw [h] at hh; norm_num at hh
    have := ((Real.hasDerivAt_arcsin a1 a2).comp s ((Real.hasDerivAt_cos s).const_mul β)).neg
    refine this.congr_deriv ?_
    simp only [g]; ring
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 Real.pi) hgc.continuousOn
  obtain ⟨d, hd0, hdd⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi/d)
  have hpi := Real.pi_pos
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  refine ⟨k, hk1, ?_⟩
  have hkd : Real.pi/k < d := by rw [div_lt_iff₀ hd0] at hk; rw [div_lt_iff₀ hk0]; linarith
  have hstep : ∀ m : ℕ, m ≤ k → Real.pi/k*∑ i ∈ Finset.range m, g ((2*(i:ℝ)+1)*Real.pi/(2*k)) ≤
      -Real.arcsin (β*Real.cos (m*Real.pi/k)) - -Real.arcsin (β*Real.cos 0) + m*(Real.pi/k*ε) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      rw [Finset.sum_range_succ, mul_add]
      have hlt : (m:ℝ)*Real.pi/k < ((m+1:ℕ):ℝ)*Real.pi/k := by
        apply div_lt_div_of_pos_right _ hk0; push_cast; nlinarith
      obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun s => -Real.arcsin (β*Real.cos s)) g hlt
        (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
      have hw : ((m+1:ℕ):ℝ)*Real.pi/k - m*Real.pi/k = Real.pi/k := by push_cast; ring
      rw [hw, eq_div_iff (by positivity)] at hξe
      have hmk : ((m+1:ℕ):ℝ) ≤ k := by exact_mod_cast hm
      have hup : ((m+1:ℕ):ℝ)*Real.pi/k ≤ Real.pi := by rw [div_le_iff₀ hk0]; nlinarith
      have hlo : 0 ≤ (m:ℝ)*Real.pi/k := by positivity
      have hmid : (2*(m:ℝ)+1)*Real.pi/(2*k) = m*Real.pi/k + Real.pi/k/2 := by field_simp
      have hpk : 0 < Real.pi/k := by positivity
      have hdist := hdd ((2*(m:ℝ)+1)*Real.pi/(2*k)) ⟨by positivity, by rw [hmid]; linarith⟩ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ (by
        rw [Real.dist_eq, hmid, abs_lt]; constructor <;> linarith [hξ.1, hξ.2])
      rw [Real.dist_eq] at hdist
      have h3 := (abs_lt.1 hdist).2
      have h4 := mul_le_mul_of_nonneg_left h3.le hpk.le
      push_cast at *
      linarith
  have h2 := hstep k le_rfl
  rw [show (k:ℝ)*Real.pi/k = Real.pi by field_simp, Real.cos_pi, Real.cos_zero, mul_neg, mul_one, Real.arcsin_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1/Real.pi by positivity)
  have e1 : 1/Real.pi*(Real.pi/k*∑ i ∈ Finset.range k, g ((2*(i:ℝ)+1)*Real.pi/(2*k))) = (∑ i ∈ Finset.range k, g ((2*(i:ℝ)+1)*Real.pi/(2*k)))/k := by field_simp
  have e2 : 1/Real.pi*(- -Real.arcsin β - -Real.arcsin β + k*(Real.pi/k*ε)) = 2/Real.pi*Real.arcsin β + ε := by field_simp; ring
  rw [e1, e2] at h3
  exact h3

lemma cot_bd (a : ℝ) (h1 : |a| ≤ Real.pi/2) (h0 : a ≠ 0) : |Real.cos a| / |Real.sin a| ≤ 1/|a| := by
  have hp : 0 < |a| := abs_pos.2 h0
  have hs : 0 < Real.sin |a| := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have e1 : |Real.sin a| = Real.sin |a| := by
    rcases abs_choice a with h | h
    · rw [h] at hs ⊢; exact abs_of_pos hs
    · rw [h] at hs ⊢; rw [Real.sin_neg] at hs ⊢; exact abs_of_neg (by linarith)
  have e2 : |Real.cos a| = Real.cos |a| := by
    rw [Real.cos_abs]; apply abs_of_nonneg
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  rw [e1, e2, div_le_div_iff₀ hs hp, one_mul]
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · have hc : 0 < Real.cos |a| := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have := (Real.lt_tan hp h).le
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    linarith

lemma cauchy_bd (δ θ ψ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ Real.pi - δ) (h3 : 0 ≤ ψ) (h4 : ψ ≤ Real.pi) (hne : θ ≠ ψ) :
    Real.sin ψ ≤ (1/|θ-ψ| + 1/δ) * |Real.cos θ - Real.cos ψ| ∧ 0 < |Real.cos θ - Real.cos ψ| := by
  have hpi := Real.pi_pos
  set a := (θ-ψ)/2 with ha
  set b := (θ+ψ)/2 with hb
  have ha0 : a ≠ 0 := by rw [ha]; exact div_ne_zero (sub_ne_zero.2 hne) two_ne_zero
  have ha1 : |a| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> linarith
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsa : 0 < |Real.sin a| := by
    apply abs_pos.2; intro h
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_le.1 ha1).1]) (by linarith [(abs_le.1 ha1).2])).1 h
    exact ha0 this
  have hcb : |Real.cos b| / |Real.sin b| ≤ 2/δ := by
    rcases le_total b (Real.pi/2) with h | h
    · have hb0 : 0 < b := by linarith
      refine (cot_bd b (by rw [abs_of_pos hb0]; exact h) hb0.ne').trans ?_
      rw [abs_of_pos hb0, div_le_div_iff₀ hb0 hδ]; linarith
    · have hb0 : 0 < Real.pi - b := by linarith
      have := cot_bd (Real.pi - b) (by rw [abs_of_pos hb0]; linarith) hb0.ne'
      rw [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] at this
      refine this.trans ?_
      rw [abs_of_pos hb0, div_le_div_iff₀ hb0 hδ]; linarith
  have hca := cot_bd a ha1 ha0
  have e1 : Real.cos θ - Real.cos ψ = -2*Real.sin b*Real.sin a := by
    rw [Real.cos_sub_cos]
  have e2 : Real.sin ψ = Real.sin b*Real.cos a - Real.cos b*Real.sin a := by
    rw [← Real.sin_sub]; congr 1; rw [ha, hb]; ring
  have e3 : |Real.cos θ - Real.cos ψ| = 2*Real.sin b*|Real.sin a| := by
    rw [e1, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hsb]
  have e4 : 1/|θ-ψ| = 1/(2*|a|) := by
    congr 1; rw [ha, abs_div, abs_two]; ring
  constructor
  · rw [e3, e4]
    rw [abs_of_pos hsb, div_le_iff₀ hsb] at hcb
    rw [div_le_iff₀ hsa] at hca
    have h5 : Real.sin b*Real.cos a ≤ Real.sin b*(1/|a| * |Real.sin a|) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hca) hsb.le
    have h6 : -(Real.cos b*Real.sin a) ≤ 2/δ*Real.sin b*|Real.sin a| := by
      calc -(Real.cos b*Real.sin a) ≤ |Real.cos b*Real.sin a| := neg_le_abs _
        _ = |Real.cos b| * |Real.sin a| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hcb hsa.le
    have ha' := abs_pos.2 ha0
    have e5 : (1/(2*|a|) + 1/δ)*(2*Real.sin b*|Real.sin a|) = Real.sin b*(1/|a| * |Real.sin a|) + 2/δ*Real.sin b*|Real.sin a| := by
      field_simp
    rw [e5, e2]; linarith
  · rw [e3]; positivity

lemma dist_sum (F : ℕ → ℝ) (hF : ∀ r, 0 ≤ F r) (m j0 : ℕ) (hj : j0 ≤ m) :
    ∑ j ∈ Finset.range m, F (max j j0 - min j j0) ≤ 2*∑ r ∈ Finset.range (m+1), F r := by
  have h1 : ∑ j ∈ Finset.range m, F (max j j0 - min j j0) ≤ ∑ j ∈ Finset.range j0, F (j0 - j) + ∑ j ∈ Finset.range (m-j0), F j := by
    have : m = j0 + (m-j0) := by omega
    conv_lhs => rw [this]
    rw [Finset.sum_range_add]
    apply add_le_add
    · apply le_of_eq; refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj; congr 1; omega
    · apply le_of_eq; refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; omega
  have h2 : ∑ j ∈ Finset.range j0, F (j0 - j) ≤ ∑ r ∈ Finset.range (m+1), F r := by
    have e : ∑ j ∈ Finset.range j0, F (j0 - j) = ∑ j ∈ Finset.range j0, F (j+1) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj; congr 1; omega
    rw [e]
    calc _ ≤ ∑ j ∈ Finset.range (j0+1), F j := by rw [Finset.sum_range_succ' F]; linarith [hF 0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hF _
  have h3 : ∑ j ∈ Finset.range (m-j0), F j ≤ ∑ r ∈ Finset.range (m+1), F r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hF _
  linarith

lemma sin_sum (m : ℕ) (hm : 1 ≤ m) : ∑ j ∈ Finset.range (m+1), Real.sin (j*(Real.pi/m)) ≤ 2*m/Real.pi := by
  have hpi := Real.pi_pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set h := Real.pi/m with hh
  have h0 : 0 < h := by positivity
  have hhm : h ≤ Real.pi := by rw [hh, div_le_iff₀ hm0]; nlinarith [(by exact_mod_cast hm : (1:ℝ) ≤ m)]
  have tel : ∀ N : ℕ, 2*Real.sin (h/2)*∑ j ∈ Finset.range (N+1), Real.sin (j*h) = Real.cos (h/2) - Real.cos ((N+1/2)*h) := by
    intro N
    induction N with
    | zero => simp; ring_nf
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have e1 := Real.cos_sub (((N+1:ℕ):ℝ)*h) (h/2)
      have e2 := Real.cos_add (((N+1:ℕ):ℝ)*h) (h/2)
      rw [show ((N+1:ℕ):ℝ)*h - h/2 = (N+1/2)*h by push_cast; ring] at e1
      rw [show ((N+1:ℕ):ℝ)*h + h/2 = (((N+1:ℕ):ℝ)+1/2)*h by push_cast; ring] at e2
      rw [e1, e2]; ring
  have t := tel m
  have e : ((m:ℝ)+1/2)*h = Real.pi + h/2 := by rw [hh]; field_simp
  rw [e, add_comm Real.pi, Real.cos_add_pi] at t
  have hs : 0 < Real.sin (h/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc := cot_bd (h/2) (by rw [abs_of_pos (by linarith)]; linarith) (by positivity)
  rw [abs_of_pos hs, abs_of_pos (show 0 < h/2 by linarith), div_le_iff₀ hs] at hc
  have hc := (le_abs_self _).trans hc
  have e2 : 1/(h/2) = 2*m/Real.pi := by rw [hh]; field_simp
  rw [e2] at hc
  have : Real.sin (h/2)*(∑ j ∈ Finset.range (m+1), Real.sin (j*h)) ≤ Real.sin (h/2)*(2*m/Real.pi) := by linarith
  exact le_of_mul_le_mul_left this hs

open MeasureTheory in
lemma bad_meas (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (m : ℕ) (hm : 1 ≤ m) :
    volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ β < |(Polynomial.Chebyshev.T ℝ m).eval x|} ≤
      ENNReal.ofReal (4*Real.arccos β/Real.pi + 2*(Real.arccos β)^2/m) := by
  have hpi := Real.pi_pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set α := Real.arccos β with hα
  have hα0 : 0 ≤ α := Real.arccos_nonneg β
  set h := Real.pi/m with hh
  let r : ℕ → ℝ := fun j => (α/m)^2/2 + (α/m)*Real.sin (j*h)
  have hsin : ∀ j ∈ Finset.range (m+1), 0 ≤ Real.sin (j*h) := by
    intro j hj
    have := Finset.mem_range.1 hj
    have hjm : (j:ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [hh, ← mul_div_assoc, div_le_iff₀ hm0]; nlinarith
  have hsub : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ β < |(Polynomial.Chebyshev.T ℝ m).eval x|} ⊆
      ⋃ j ∈ Finset.range (m+1), Set.Icc (Real.cos (j*h) - r j) (Real.cos (j*h) + r j) := by
    rintro x ⟨hx, hb⟩
    rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos] at hb
    set θ := Real.arccos x with hθ
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
    have hθ1 : θ ≤ Real.pi := Real.arccos_le_pi x
    push_cast at hb
    -- nearest multiple
    set j := round ((m:ℝ)*θ/Real.pi) with hj
    have hr := abs_sub_round ((m:ℝ)*θ/Real.pi)
    rw [← hj] at hr
    have hj0 : 0 ≤ j := by
      have h2 := (abs_le.1 hr).2
      have h3 : 0 ≤ (m:ℝ)*θ/Real.pi := by positivity
      have : (-1:ℝ) < j := by linarith
      have : (-1:ℤ) < j := by exact_mod_cast this
      omega
    have hjm : j ≤ m := by
      have h2 := (abs_le.1 hr).1
      have h3 : (m:ℝ)*θ/Real.pi ≤ m := by rw [div_le_iff₀ hpi]; nlinarith
      have : (j:ℝ) < m + 1 := by linarith
      have : j < (m:ℤ) + 1 := by exact_mod_cast this
      omega
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hj0
    have hir : (j:ℝ) = (i:ℝ) := by rw [hi]; simp
    set t := (m:ℝ)*θ - i*Real.pi with ht
    have ht1 : |t| ≤ Real.pi/2 := by
      have : t = ((m:ℝ)*θ/Real.pi - j)*Real.pi := by rw [ht, hir]; field_simp
      rw [this, abs_mul, abs_of_pos hpi]; nlinarith
    have hct : |Real.cos ((m:ℝ)*θ)| = Real.cos |t| := by
      rw [show (m:ℝ)*θ = t + i*Real.pi by rw [ht]; ring, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.cos_abs]
      exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.1 ht1).1]) (abs_le.1 ht1).2)
    rw [hct] at hb
    have htα : |t| < α := by
      by_contra hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith) (not_lt.1 hc)
      rw [hα, Real.cos_arccos (by linarith) h1.le] at this
      linarith
    simp only [Set.mem_iUnion]
    refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
    have hxc : x = Real.cos θ := (Real.cos_arccos hx.1 hx.2).symm
    have hθt : θ = i*h + t/m := by rw [ht, hh]; field_simp; ring
    have htm : |t/m| ≤ α/m := by rw [abs_div, abs_of_pos hm0]; exact div_le_div_of_nonneg_right htα.le hm0.le
    have hs0 := hsin i (Finset.mem_range.2 (by omega))
    have key : |x - Real.cos (i*h)| ≤ r i := by
      rw [hxc, hθt, Real.cos_add]
      have e : Real.cos (i*h)*Real.cos (t/m) - Real.sin (i*h)*Real.sin (t/m) - Real.cos (i*h) = -(Real.cos (i*h)*(1 - Real.cos (t/m))) - Real.sin (i*h)*Real.sin (t/m) := by ring
      rw [e]
      have b1 := abs_sub (-(Real.cos (i*h)*(1 - Real.cos (t/m)))) (Real.sin (i*h)*Real.sin (t/m))
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs0] at b1
      have b2 : |1 - Real.cos (t/m)| ≤ (α/m)^2/2 := by
        rw [abs_of_nonneg (by linarith [Real.cos_le_one (t/m)])]
        have := Real.one_sub_sq_div_two_le_cos (x := t/m)
        have : (t/m)^2 ≤ (α/m)^2 := by rw [← sq_abs (t/m)]; exact pow_le_pow_left₀ (abs_nonneg _) htm 2
        linarith
      have b3 : |Real.sin (t/m)| ≤ α/m := Real.abs_sin_le_abs.trans htm
      have b4 := mul_le_mul (Real.abs_cos_le_one (i*h)) b2 (abs_nonneg _) zero_le_one
      have b5 := mul_le_mul_of_nonneg_left b3 hs0
      simp only [r]; linarith
    have := abs_le.1 key
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    have e : ∀ j : ℕ, Real.cos (j*h) + r j - (Real.cos (j*h) - r j) = (α/m)^2 + 2*(α/m)*Real.sin (j*h) := by intro j; simp only [r]; ring
    have : ∑ j ∈ Finset.range (m+1), (Real.cos (j*h) + r j - (Real.cos (j*h) - r j)) = ((m:ℝ)+1)*(α/m)^2 + 2*(α/m)*∑ j ∈ Finset.range (m+1), Real.sin (j*h) := by
      rw [Finset.sum_congr rfl fun (j:ℕ) _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    rw [this]
    have s := mul_le_mul_of_nonneg_left (sin_sum m hm) (show 0 ≤ 2*(α/m) by positivity)
    have e2 : 2*(α/m)*(2*m/Real.pi) = 4*α/Real.pi := by field_simp; ring
    have e3 : ((m:ℝ)+1)*(α/m)^2 ≤ 2*α^2/m := by
      have : 2*α^2/m - ((m:ℝ)+1)*(α/m)^2 = (m-1)*α^2/m^2 := by field_simp; ring
      have : 0 ≤ ((m:ℝ)-1)*α^2/m^2 := by
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        apply div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
      linarith
    linarith
  · intro j hj
    have := hsin j hj
    have : 0 ≤ r j := by simp only [r]; positivity
    linarith


open Polynomial Polynomial.Chebyshev in
lemma nodeR (k m : ℕ) (β : ℝ) :
    ∃ R : Polynomial ℝ, R.natDegree ≤ m*k ∧ (∀ x, R.eval x = (Polynomial.Chebyshev.T ℝ k).eval ((Polynomial.Chebyshev.T ℝ m).eval x/β)) ∧
      ∀ x, R.derivative.eval x = (k:ℝ) * (U ℝ ((k:ℤ)-1)).eval ((Polynomial.Chebyshev.T ℝ m).eval x/β) * ((m:ℝ) * (U ℝ ((m:ℤ)-1)).eval x) / β := by
  have he : ∀ x, (C (1/β) * T ℝ m).eval x = (Polynomial.Chebyshev.T ℝ m).eval x/β := by
    intro x; simp; ring
  refine ⟨(T ℝ k).comp (C (1/β) * T ℝ m), ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have h2 := Polynomial.natDegree_C_mul_le (1/β) (T ℝ m)
    rw [natDegree_T] at h2 ⊢
    simp only [Int.natAbs_natCast] at h2 ⊢
    rw [mul_comm m k]; exact Nat.mul_le_mul_left k h2
  · intro x; rw [Polynomial.eval_comp, he]
  · intro x
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, he, T_derivative_eq_U, Polynomial.derivative_C_mul, T_derivative_eq_U]
    simp; ring

open Polynomial Polynomial.Chebyshev in
lemma node_facts (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (i j : ℕ) (hi : i < k) (hj : j < m)
    (s φ θ : ℝ) (hs : s = (2*(i:ℝ)+1)*Real.pi/(2*k)) (hφ : φ = Real.arccos (β*Real.cos s)) (hθ : θ = (j*Real.pi + φ)/m) :
    (0 < Real.sin s ∧ 0 < s ∧ s < Real.pi) ∧ 0 < φ ∧ φ < Real.pi ∧ 0 < θ ∧ θ < Real.pi ∧
    (T ℝ m).eval (Real.cos θ) = (-1)^j*(β*Real.cos s) ∧
    (T ℝ k).eval ((-1)^j*(β*Real.cos s)/β) = 0 ∧
    |(U ℝ ((m:ℤ)-1)).eval (Real.cos θ)| * Real.sin θ = Real.sqrt (1-(β*Real.cos s)^2) ∧
    |(U ℝ ((k:ℤ)-1)).eval ((-1)^j*(β*Real.cos s)/β)| * Real.sin s = 1 ∧ -1 < β*Real.cos s ∧ β*Real.cos s < 1 := by
  have hpi := Real.pi_pos
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hik : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  have hjm : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s < Real.pi := by rw [hs, div_lt_iff₀ (by positivity)]; nlinarith
  have hss := Real.sin_pos_of_pos_of_lt_pi hs0 hs1
  have hc1 := Real.neg_one_le_cos s
  have hc2 := Real.cos_le_one s
  have b1 : β*Real.cos s < 1 := by nlinarith
  have b2 : -1 < β*Real.cos s := by nlinarith
  have hφ0 : 0 < φ := by rw [hφ]; exact Real.arccos_pos.2 b1
  have hφ1 : φ < Real.pi := by
    rw [hφ]; refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    have := Real.arccos_eq_pi.1 h; linarith
  have hcφ : Real.cos φ = β*Real.cos s := by rw [hφ, Real.cos_arccos b2.le b1.le]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < Real.pi := by rw [hθ, div_lt_iff₀ hm0]; nlinarith
  have hmθ : (m:ℝ)*θ = φ + j*Real.pi := by rw [hθ]; field_simp; ring
  have hsθ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hks : (k:ℝ)*s = i*Real.pi + Real.pi/2 := by rw [hs]; field_simp
  have hdiv : (-1)^j*(β*Real.cos s)/β = (-1)^j*Real.cos s := by field_simp
  have hcs : (-1)^j*Real.cos s = Real.cos (s + j*Real.pi) := by rw [Real.cos_add_nat_mul_pi]
  have hks2 : (k:ℝ)*(s + j*Real.pi) = Real.pi/2 + ((i + k*j : ℕ):ℝ)*Real.pi := by push_cast; linear_combination hks
  have habs : ∀ n : ℕ, |(-1:ℝ)^n| = 1 := fun n => by simp
  have hin : ∀ a : ℝ, |a| * Real.sin θ = |a * Real.sin θ| := fun a => by rw [abs_mul, abs_of_pos hsθ]
  refine ⟨⟨hss, hs0, hs1⟩, hφ0, hφ1, hθ0, hθ1, ?_, ?_, ?_, ?_, b2, b1⟩
  · rw [T_real_cos]; push_cast; rw [hmθ, Real.cos_add_nat_mul_pi, hcφ]
  · rw [hdiv, hcs, T_real_cos]; push_cast; rw [hks2, Real.cos_add_nat_mul_pi]; simp
  · rw [hin, U_real_cos]
    push_cast
    rw [show ((m:ℝ)-1+1)*θ = φ + j*Real.pi by rw [← hmθ]; ring, Real.sin_add_nat_mul_pi, abs_mul, habs, one_mul,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1), hφ, Real.sin_arccos]
  · have e : Real.sin s = |Real.sin (s + j*Real.pi)| := by
      rw [Real.sin_add_nat_mul_pi, abs_mul, habs, one_mul, abs_of_pos hss]
    rw [hdiv, hcs, e, ← abs_mul, U_real_cos]
    push_cast
    rw [show ((k:ℝ)-1+1)*(s + j*Real.pi) = Real.pi/2 + ((i + k*j : ℕ):ℝ)*Real.pi by rw [← hks2]; ring, Real.sin_add_nat_mul_pi]
    simp

lemma cheb_lip (k : ℕ) (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, |u| ≤ r → |v| ≤ r →
    |(Polynomial.Chebyshev.T ℝ k).eval u - (Polynomial.Chebyshev.T ℝ k).eval v| ≤ C*|u-v| := by
  set p := Polynomial.Chebyshev.T ℝ (k:ℤ)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn (p.derivative.continuous.continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun u v hu hv => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => p.eval x) (C := max C 0) (s := Set.Icc (-r) r) (x := v) (y := u)
    (fun x _ => p.differentiable.differentiableAt) (fun x hx => by rw [Polynomial.deriv]; exact (hC x hx).trans (le_max_left _ _))
    (convex_Icc _ _) (abs_le.1 hv) (abs_le.1 hu)
  simpa [Real.norm_eq_abs] using h

noncomputable def GG (G0 : ℝ) (r : ℕ) : ℝ := if r ≤ 1 then G0 else 1/(Real.pi*((r:ℝ)-1))

lemma GG_nonneg (G0 : ℝ) (h : 0 ≤ G0) (r : ℕ) : 0 ≤ GG G0 r := by
  unfold GG; split_ifs with h1
  · exact h
  · have : (1:ℝ) < r := by exact_mod_cast (not_le.1 h1)
    have := Real.pi_pos
    apply div_nonneg zero_le_one (mul_nonneg this.le (by linarith))

lemma GG_sum (G0 : ℝ) (m : ℕ) (hm : 1 ≤ m) : ∑ r ∈ Finset.range (m+1), GG G0 r ≤ 2*G0 + 1/Real.pi*(1+Real.log m) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t+1 := ⟨m-1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h1 : ∑ r ∈ Finset.range t, GG G0 (r+1+1) = 1/Real.pi*((harmonic t : ℚ) : ℝ) := by
    rw [harmonic]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold GG; rw [if_neg (by omega)]; push_cast
    rw [show (r:ℝ)+1+1-1 = r+1 by ring]
    have := Real.pi_pos
    field_simp
  rw [h1]
  have h2 := harmonic_le_one_add_log t
  have h3 : Real.log t ≤ Real.log ((t+1:ℕ):ℝ) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact Real.log_le_log (by exact_mod_cast ht) (by push_cast; linarith)
  have h4 : 1/Real.pi*((harmonic t : ℚ) : ℝ) ≤ 1/Real.pi*(1+Real.log ((t+1:ℕ):ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by have := Real.pi_pos; positivity)
  have h5 : GG G0 (0+1) = G0 := by simp [GG]
  have h6 : GG G0 0 = G0 := by simp [GG]
  rw [h5, h6]; linarith

lemma term_bd (m j : ℕ) (hm : 1 ≤ m) (δ θ0 θ φ β CL w k : ℝ) (hδ : 0 < δ) (hβ : 0 < β) (hCL : 0 ≤ CL) (hw : 0 ≤ w) (hk : 0 < k)
    (h1 : δ ≤ θ0) (h2 : θ0 ≤ Real.pi - δ) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) (hθ : θ = (j*Real.pi+φ)/m) (ht0 : 0 < θ) (ht1 : θ < Real.pi)
    (r l : ℝ) (hr1 : |r| ≤ 1) (hr2 : |r| ≤ CL*(m*|θ0-θ|/β)) (hne : θ0 ≠ θ)
    (hl : l * (k*m) ≤ |r| * (w * (1/|θ0-θ| + 1/δ))) :
    l ≤ w/k*(GG (CL/β*(1+Real.pi/δ)) (max j ⌊m*θ0/Real.pi⌋₊ - min j ⌊m*θ0/Real.pi⌋₊) + 1/(δ*m)) := by
  have hpi := Real.pi_pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set j0 := ⌊m*θ0/Real.pi⌋₊ with hj0
  have f1 : (j0:ℝ)*Real.pi ≤ m*θ0 := by
    have := Nat.floor_le (show 0 ≤ m*θ0/Real.pi by have : 0 < θ0 := by linarith
                                                   positivity)
    rwa [le_div_iff₀ hpi] at this
  have f2 : m*θ0 < ((j0:ℝ)+1)*Real.pi := by
    have := Nat.lt_floor_add_one (m*θ0/Real.pi)
    rwa [div_lt_iff₀ hpi] at this
  have f3 : m*θ = j*Real.pi+φ := by rw [hθ]; field_simp
  set d := |θ0-θ| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  have hd1 : d ≤ Real.pi := by rw [hd, abs_le]; constructor <;> linarith
  have hl2 : l ≤ |r| * (w * (1/d + 1/δ))/(k*m) := by rw [le_div_iff₀ (by positivity)]; exact hl
  refine hl2.trans ?_
  unfold GG
  split_ifs with hc
  · calc |r| * (w * (1/d + 1/δ))/(k*m) ≤ (CL*(m*d/β)) * (w * (1/d + 1/δ))/(k*m) := by gcongr
      _ = w/k*(CL/β*(1+d/δ)) := by field_simp
      _ ≤ w/k*(CL/β*(1+Real.pi/δ)) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ 1/(δ*m) := by positivity
        linarith
  · have hr : (1:ℝ) < ((max j j0 - min j j0 : ℕ):ℝ) := by exact_mod_cast (not_le.1 hc)
    set rr := ((max j j0 - min j j0 : ℕ):ℝ) with hrr
    have hdist : (rr-1)*Real.pi ≤ m*d := by
      have hmd : m*d = |m*θ0 - m*θ| := by rw [← mul_sub, abs_mul, abs_of_pos hm0]
      rw [hmd]
      rcases le_total j j0 with h | h
      · have : rr = (j0:ℝ) - j := by rw [hrr, max_eq_right h, min_eq_left h, Nat.cast_sub h]
        rw [this]; refine le_trans ?_ (le_abs_self _); rw [f3]; nlinarith
      · have : rr = (j:ℝ) - j0 := by rw [hrr, max_eq_left h, min_eq_right h, Nat.cast_sub h]
        rw [this]; refine le_trans ?_ (neg_le_abs _); rw [f3]; nlinarith
    have hp : 0 < (rr-1)*Real.pi := mul_pos (by linarith) hpi
    have e1 : 1/(m*d) ≤ 1/(Real.pi*(rr-1)) := by rw [mul_comm Real.pi]; exact one_div_le_one_div_of_le hp hdist
    calc |r| * (w * (1/d + 1/δ))/(k*m) ≤ 1 * (w * (1/d + 1/δ))/(k*m) := by gcongr
      _ = w/k*(1/(m*d) + 1/(δ*m)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

lemma term_alg (A B S Q Y σ β k m l0 t : ℝ) (h0 : 0 < β) (hk : 0 < k) (hm : 0 < m) (hS : 0 < S) (hl0 : 0 ≤ l0) (hB : 0 ≤ B)
    (a9 : B*t = S) (a10 : A*σ = 1) (c1 : t ≤ Y*Q) :
    l0*(k*m) ≤ Q*(k*A*(m*B)/β)*l0*(β*σ/S*Y) := by
  have e1 : Q*(k*A*(m*B)/β)*l0*(β*σ/S*Y) = l0*(k*m)*((B*(Y*Q))/S)*(A*σ) := by field_simp
  rw [e1, a10, mul_one]
  have e2 : 1 ≤ B*(Y*Q)/S := by
    rw [le_div_iff₀ hS, one_mul, ← a9]; exact mul_le_mul_of_nonneg_left c1 hB
  have e3 : 0 ≤ l0*(k*m) := by positivity
  exact le_mul_of_one_le_right e3 e2

set_option maxHeartbeats 1600000 in
lemma row_bound (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) (W : ℝ)
    (hW : W = (∑ i ∈ Finset.range k, β*Real.sin ((2*(i:ℝ)+1)*Real.pi/(2*k))/Real.sqrt (1-(β*Real.cos ((2*(i:ℝ)+1)*Real.pi/(2*k)))^2))/k) :
    0 ≤ W ∧ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ X : Fin (m*k) → ℝ, IsRow X ∧ ∀ θ : ℝ, δ ≤ θ → θ ≤ Real.pi - δ →
      |(Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ)| ≤ β → (∀ a, Real.cos θ ≠ X a) →
      lebesgueFunction X (Real.cos θ) ≤ W*(2/Real.pi*Real.log m + C) := by
  have hpi := Real.pi_pos
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨CL, hCL, hlip⟩ := cheb_lip k (1/β)
  set G0 := CL/β*(1+Real.pi/δ) with hG0
  have hG00 : 0 ≤ G0 := by positivity
  let s : ℕ → ℝ := fun i => (2*(i:ℝ)+1)*Real.pi/(2*k)
  let w : ℕ → ℝ := fun i => β*Real.sin (s i)/Real.sqrt (1-(β*Real.cos (s i))^2)
  have hW' : W = ∑ i : Fin k, w i/k := by
    rw [hW, Finset.sum_div, Finset.sum_range]
  have hw : ∀ i, i < k → 0 ≤ w i := fun i hi => by
    have := (node_facts k 1 hk le_rfl β h0 h1 i 0 hi (by omega) (s i) _ _ rfl rfl rfl).1.1
    exact div_nonneg (mul_nonneg h0.le this.le) (Real.sqrt_nonneg _)
  have hW0 : 0 ≤ W := by
    rw [hW']; exact Finset.sum_nonneg fun i _ => div_nonneg (hw i i.2) hk0.le
  refine ⟨hW0, 4*G0 + 2/Real.pi + 1/δ, fun m hm => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let th : ℕ → ℕ → ℝ := fun j i => (j*Real.pi + Real.arccos (β*Real.cos (s i)))/m
  have nf := fun i j hi hj => node_facts k m hk hm β h0 h1 i j hi hj (s i) _ (th j i) rfl rfl rfl
  let e := (finProdFinEquiv (m := m) (n := k)).symm
  let X : Fin (m*k) → ℝ := fun q => Real.cos (th (e q).1 (e q).2)
  have hXi : Function.Injective X := by
    intro a b hab
    apply e.injective
    generalize ha : e a = p at *
    generalize hb : e b = p' at *
    obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := p
    obtain ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ := p'
    have hab : Real.cos (th j i) = Real.cos (th j' i') := by
      have : Real.cos (th (e a).1 (e a).2) = Real.cos (th (e b).1 (e b).2) := hab
      rw [ha, hb] at this; exact this
    obtain ⟨⟨_, a1, a2⟩, a3, a4, a5, a6, _, _, _, _, a7, a8⟩ := nf i j hi hj
    obtain ⟨⟨_, b1, b2⟩, b3, b4, b5, b6, _, _, _, _, b7, b8⟩ := nf i' j' hi' hj'
    have h2 := Real.injOn_cos ⟨a5.le, a6.le⟩ ⟨b5.le, b6.le⟩ hab
    have h3 : j*Real.pi + Real.arccos (β*Real.cos (s i)) = j'*Real.pi + Real.arccos (β*Real.cos (s i')) := by
      simp only [th] at h2
      rwa [div_left_inj' hm0.ne'] at h2
    have hjj : j = j' := by
      rcases lt_trichotomy j j' with h | h | h
      · have : (j:ℝ)+1 ≤ j' := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right this hpi.le
        linarith
      · exact h
      · have : (j':ℝ)+1 ≤ j := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right this hpi.le
        linarith
    subst hjj
    have h4 := congrArg Real.cos (add_left_cancel h3)
    rw [Real.cos_arccos a7.le a8.le, Real.cos_arccos b7.le b8.le] at h4
    have h5 := Real.injOn_cos ⟨a1.le, a2.le⟩ ⟨b1.le, b2.le⟩ (mul_left_cancel₀ h0.ne' h4)
    have h6 : (i:ℝ) = i' := by
      simp only [s] at h5
      rw [div_left_inj' (by positivity)] at h5
      have := mul_right_cancel₀ hpi.ne' h5
      linarith
    have : i = i' := by exact_mod_cast h6
    subst this; rfl
  refine ⟨X, ⟨hXi, fun a => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩, fun θ hθ1 hθ2 hT hne => ?_⟩
  obtain ⟨R, hRd, hRe, hR'⟩ := nodeR k m β
  have hz : ∀ q, R.eval (X q) = 0 := by
    intro q
    obtain ⟨_, _, _, _, _, a1, a2, _⟩ := nf (e q).2 (e q).1 (e q).2.2 (e q).1.2
    rw [hRe]; simp only [X]; rw [a1, a2]
  set j0 := ⌊m*θ/Real.pi⌋₊ with hj0
  have hterm : ∀ q, |∏ j ∈ Finset.univ.erase q, (Real.cos θ - X j)/(X q - X j)| ≤
      (w (e q).2/k)*(GG G0 (max ((e q).1:ℕ) j0 - min ((e q).1:ℕ) j0) + 1/(δ*m)) := by
    intro q
    obtain ⟨⟨a1, _, _⟩, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := nf (e q).2 (e q).1 (e q).2.2 (e q).1.2
    have hnq := hne q
    have hXq : X q = Real.cos (th (e q).1 (e q).2) := rfl
    have hneq : θ ≠ th (e q).1 (e q).2 := fun h => hnq (by rw [hXq, ← h])
    have hln := lag_node X hXi R hRd hz q (Real.cos θ)
    obtain ⟨c1, c2⟩ := cauchy_bd δ θ (th (e q).1 (e q).2) hδ hθ1 hθ2 a5.le a6.le hneq
    refine term_bd m (e q).1 hm δ θ (th (e q).1 (e q).2) _ β CL (w (e q).2) k hδ h0 hCL (hw _ (e q).2.2) hk0 hθ1 hθ2 a3 a4 rfl a5 a6 (R.eval (Real.cos θ)) _ ?_ ?_ hneq ?_
    · rw [hRe]; apply (cheb_abs k _).1
      rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hT
    · have e1 : R.eval (Real.cos θ) = R.eval (Real.cos θ) - R.eval (X q) := by rw [hz]; ring
      rw [e1, hRe, hRe, hXq]
      have hb : ∀ t, |(Polynomial.Chebyshev.T ℝ m).eval (Real.cos t)/β| ≤ 1/β := by
        intro t
        rw [Polynomial.Chebyshev.T_real_cos, abs_div, abs_of_pos h0]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) h0.le
      refine (hlip _ _ (hb _) (hb _)).trans (mul_le_mul_of_nonneg_left ?_ hCL)
      rw [Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos, ← sub_div, abs_div, abs_of_pos h0]
      refine div_le_div_of_nonneg_right ?_ h0.le
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      push_cast
      rw [← mul_sub, abs_mul, abs_of_pos hm0]
    · have hln2 := congrArg abs hln
      rw [abs_mul, abs_mul] at hln2
      rw [hln2, hR', hXq, a7]
      have hS : 0 < Real.sqrt (1-(β*Real.cos (s (e q).2))^2) := Real.sqrt_pos.2 (by nlinarith)
      have hww : w (e q).2 = β*Real.sin (s (e q).2)/Real.sqrt (1-(β*Real.cos (s (e q).2))^2) := rfl
      rw [hww]
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hk0, abs_of_pos hm0]
      exact term_alg _ _ _ _ _ _ _ _ _ _ _ h0 hk0 hm0 hS (abs_nonneg _) (abs_nonneg _) a9 a10 c1
  unfold lebesgueFunction
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [e.sum_comp (fun p : Fin m × Fin k => (w p.2/k)*(GG G0 (max (p.1:ℕ) j0 - min (p.1:ℕ) j0) + 1/(δ*m))), Fintype.sum_prod_type]
  simp only [← Finset.sum_mul]
  rw [← hW', ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hW0
  rw [Finset.sum_add_distrib, ← Finset.sum_range (fun j => GG G0 (max j j0 - min j j0))]
  have hj0m : j0 ≤ m := by
    have h3 : j0 ≤ ⌊(m:ℝ)⌋₊ := Nat.floor_le_floor (by rw [div_le_iff₀ hpi]; exact mul_le_mul_of_nonneg_left (by linarith) hm0.le)
    simpa using h3
  have g1 := dist_sum (GG G0) (GG_nonneg G0 hG00) m j0 hj0m
  have g2 := GG_sum G0 m hm
  have g3 : ∑ _j : Fin m, 1/(δ*m) = 1/δ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [g3]
  have g4 : 2*(2*G0 + 1/Real.pi*(1+Real.log m)) = 2/Real.pi*Real.log m + 4*G0 + 2/Real.pi := by ring
  linarith

lemma fwd (c b : ℝ) (hc : (2 - b) / Real.pi < c) (hb : 0 < b) (hb' : b ≤ 2) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ X : Fin n → ℝ, IsRow X ∧ superlevelLength X (c * Real.log (n : ℝ)) < b := by
  have hpi := Real.pi_pos
  have hcp : 2 - b < c*Real.pi := by rwa [div_lt_iff₀ hpi] at hc
  obtain ⟨p, hp1, hp2⟩ := exists_between (show max 0 (1-b/2) < min 1 (Real.pi*c/2) from
    max_lt (lt_min one_pos (by nlinarith)) (lt_min (by linarith) (by linarith)))
  have p0 := (max_lt_iff.1 hp1).1
  have p1 := (max_lt_iff.1 hp1).2
  have p2 := (lt_min_iff.1 hp2).1
  have p3 := (lt_min_iff.1 hp2).2
  set β := Real.sin (Real.pi*p/2) with hβ
  have hx0 : 0 < Real.pi*p/2 := by positivity
  have hx1 : Real.pi*p/2 < Real.pi/2 := by nlinarith
  have h0 : 0 < β := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have has : Real.arcsin β = Real.pi*p/2 := Real.arcsin_sin (by linarith) hx1.le
  have h1 : β < 1 := Real.arcsin_lt_pi_div_two.1 (by rw [has]; exact hx1)
  have hac : Real.arccos β = Real.pi/2 - Real.pi*p/2 := by rw [Real.arccos, has]
  obtain ⟨k, hk, hr⟩ := riem β h0 h1 ((Real.pi*c/2 - p)/2) (by linarith)
  rw [has, show 2/Real.pi*(Real.pi*p/2) = p by field_simp] at hr
  set W := (∑ i ∈ Finset.range k, β*Real.sin ((2*(i:ℝ)+1)*Real.pi/(2*k))/Real.sqrt (1-(β*Real.cos ((2*(i:ℝ)+1)*Real.pi/(2*k)))^2))/k with hW
  set κ := b - (2-2*p) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set η := min (κ/8) (1/2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ κ/8 := min_le_left _ _
  have hη2 : η ≤ 1/2 := min_le_right _ _
  have hδ : 0 < Real.arccos (1-η) := Real.arccos_pos.2 (by linarith)
  obtain ⟨hW0, C, hC⟩ := row_bound β h0 h1 k hk _ hδ W hW
  have hgap : 0 < c - W*(2/Real.pi) := by
    have : W*(2/Real.pi) < c := by
      rw [mul_div_assoc', div_lt_iff₀ hpi]; linarith
    linarith
  have t1 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (W*C/(c - W*(2/Real.pi)))
  have t2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8*(Real.arccos β)^2/κ)
  obtain ⟨m, ⟨m1, m2⟩, m3⟩ := ((t1.and t2).and (Filter.eventually_ge_atTop 1)).exists
  have m3 : 1 ≤ m := m3
  have hm0 : (0:ℝ) < m := by exact_mod_cast m3
  have hc0 : 0 ≤ c := by nlinarith
  obtain ⟨X, hX, hL⟩ := hC m m3
  refine ⟨m*k, Nat.mul_pos m3 hk, X, hX, ?_⟩
  have hlog : W*(2/Real.pi*Real.log m + C) ≤ c*Real.log ((m*k:ℕ):ℝ) := by
    have l1 : Real.log m ≤ Real.log ((m*k:ℕ):ℝ) := Real.log_le_log hm0 (by exact_mod_cast Nat.le_mul_of_pos_right m hk)
    have l2 := mul_le_mul_of_nonneg_left l1 hc0
    simp only [Function.comp] at m1
    rw [div_le_iff₀ hgap] at m1
    nlinarith
  have hsub : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ c*Real.log ((m*k:ℕ):ℝ) < lebesgueFunction X x} ⊆
      (({x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ β < |(Polynomial.Chebyshev.T ℝ m).eval x|} ∪ Set.Icc (-1) (-1+η)) ∪ Set.Icc (1-η) 1) ∪ Set.range X := by
    rintro x ⟨hx, hxL⟩
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hn
    have n1 : |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ β := not_lt.1 fun h => n1 ⟨hx, h⟩
    have n2 : -1+η < x := not_le.1 fun h => n2 ⟨hx.1, h⟩
    have n3 : x < 1-η := not_le.1 fun h => n3 ⟨h, hx.2⟩
    have hcx := Real.cos_arccos hx.1 hx.2
    have := hL (Real.arccos x) (Real.antitone_arccos n3.le) (by
      rw [← Real.arccos_neg]; exact Real.antitone_arccos (by linarith)) (by rw [hcx]; exact n1) (by
      intro a h; exact n4 ⟨a, by rw [← h, hcx]⟩)
    rw [hcx] at this
    linarith
  have hbad := bad_meas β h0 h1 m m3
  have hα : 2*(Real.arccos β)^2/m ≤ κ/4 := by
    rw [div_le_iff₀ hκ0] at m2
    rw [div_le_iff₀ hm0]; linarith
  have hα0 : 0 ≤ 2*(Real.arccos β)^2/m := by positivity
  have h4 : 4*Real.arccos β/Real.pi = 2-2*p := by rw [hac]; field_simp; ring
  rw [h4] at hbad
  have hvol : MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ c*Real.log ((m*k:ℕ):ℝ) < lebesgueFunction X x} ≤
      ENNReal.ofReal ((2-2*p + 2*(Real.arccos β)^2/m) + η + η) := by
    refine (MeasureTheory.measure_mono hsub).trans ?_
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    rw [(Set.finite_range X).measure_zero, add_zero]
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by linarith) hη0.le, ENNReal.ofReal_add (by linarith) hη0.le]
    refine add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add hbad ?_)) ?_
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  unfold superlevelLength
  linarith

lemma leb_cont {n : ℕ} (X : Fin n → ℝ) : Continuous (lebesgueFunction X) := by
  unfold lebesgueFunction
  fun_prop

end Prove2MeLebesgueLengths.Proof_exact_uniform_length

open Prove2MeLebesgueLengths.Proof_exact_uniform_length

theorem Prove2MeLebesgueLengths.exact_uniform_length (c b : ℝ)
    (hc : 0 ≤ c) (hb : 0 < b) (hb' : b ≤ 2) :
    (∀ n : ℕ, 1 ≤ n → ∀ X : Fin n → ℝ, IsRow X →
      b ≤ superlevelLength X (c * Real.log (n : ℝ))) ↔
    c ≤ (2 - b) / Real.pi := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨n, hn, X, hX, hlen⟩ := fwd c b (not_le.1 hlt) hb hb'
    exact absurd (h n hn X hX) (not_le.2 hlen)
  · intro h n hn X hX
    have hpi := Real.pi_pos
    have hcp : c * Real.pi ≤ 2 - b := (le_div_iff₀ hpi).1 h
    have hI : MeasureTheory.volume (Set.Icc (-1:ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_Icc]; norm_num
    have hm : MeasurableSet {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n} :=
      measurableSet_Icc.inter ((leb_cont X).measurable measurableSet_Iic)
    have hsplit : superlevelLength X (c * Real.log n) =
        2 - (MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n}).toReal := by
      have he : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ c * Real.log n < lebesgueFunction X x} =
          Set.Icc (-1:ℝ) 1 \ {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_diff, not_and, not_le]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
      have hsub : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n} ⊆ Set.Icc (-1:ℝ) 1 := fun x hx => hx.1
      have hfin : MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n} ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hI]; exact ENNReal.ofReal_ne_top) (MeasureTheory.measure_mono hsub)
      rw [superlevelLength, he, MeasureTheory.measure_diff hsub hm.nullMeasurableSet hfin,
        ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub) (by rw [hI]; exact ENNReal.ofReal_ne_top), hI,
        ENNReal.toReal_ofReal (by norm_num)]
    rw [hsplit]
    by_cases hu : c * Real.log n < 1
    · have : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ c * Real.log n} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; exact hu.trans_le (leb_ge_one hn X hX.1 x)
      rw [this]; simpa using hb'
    · have hu := not_lt.1 hu
      have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hlpos : 0 < Real.log n := by
        rcases hl0.eq_or_lt with h0 | h0
        · rw [← h0] at hu; norm_num at hu
        · exact h0
      have hc2 : c ≤ 2/Real.pi := by rw [le_div_iff₀ hpi]; linarith
      have hu2 : c * Real.log n ≤ 2/Real.pi*Real.log n := mul_le_mul_of_nonneg_right hc2 hl0
      have hlog : 3/2 < Real.log n := by
        have h1 : 1 ≤ 2/Real.pi*Real.log n := hu.trans hu2
        rw [div_mul_eq_mul_div, le_div_iff₀ hpi] at h1
        linarith [Real.pi_gt_three]
      have hn5 : 5 ≤ n := by
        by_contra hlt
        have h4 : (n:ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
        have h5 := Real.log_le_log (by exact_mod_cast hn) h4
        have h6 : Real.log 4 = 2*Real.log 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h7 := lower_bound n hn5 X hX (c*Real.log n) hu hu2
      have h8 : Real.pi*(c*Real.log n)/Real.log n = c*Real.pi := by field_simp
      rw [h8] at h7
      linarith
