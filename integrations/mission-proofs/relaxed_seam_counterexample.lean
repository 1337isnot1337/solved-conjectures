-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeFMPCylindricOrderPolynomials.Proof_relaxed_seam_counterexample.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeFMPCylindricOrderPolynomials

open Prove2MeFMPCylindricOrderPolynomials

open scoped BigOperators

namespace Prove2MeFMPCylindricOrderPolynomials.Proof_relaxed_seam_counterexample

def cylPot (u : Cell exampleShape) : ℕ := 5 * u.val.2.val + 6 * u.val.1.val

theorem cyl_pot_lt (u v : Cell exampleShape) (h : Step exampleShape u v) : cylPot u < cylPot v := by
  have hu := u.val.1.isLt
  have hr : exampleShape.rows = 5 := rfl
  have hs : exampleShape.shift = 6 := rfl
  unfold cylPot
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1]; omega
  · rw [h2]; omega
  · omega

theorem cyl_acyclic : Acyclic exampleShape := by
  rintro ⟨d, hd, w, hw, hs⟩
  have hm : StrictMono (fun i => cylPot (w i)) :=
    Fin.strictMono_iff_lt_succ.2 (fun i => cyl_pot_lt _ _ (hs i))
  have h0 : (0 : Fin (d+1)) < Fin.last d := by
    rw [Fin.lt_def]; simpa using hd
  have := hm h0
  simp only [hw] at this
  exact lt_irrefl _ this

theorem cyl_relaxed : Relaxed exampleShape := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, ?_⟩
  · have : ∀ i j : Fin exampleShape.rows, i ≤ j → exampleShape.outer j ≤ exampleShape.outer i := by decide
    exact fun i j h => this i j h
  · have : ∀ i j : Fin exampleShape.rows, i ≤ j → exampleShape.inner j ≤ exampleShape.inner i := by decide
    exact fun i j h => this i j h
  · have : ∀ i : Fin exampleShape.rows, exampleShape.inner i ≤ exampleShape.outer i := by decide
    exact this
  · have : ∀ i j : Fin exampleShape.rows, i.val = 0 → j.val+1 = 5 →
      exampleShape.outer i ≤ exampleShape.outer j+6+1 ∧ exampleShape.inner i ≤ exampleShape.inner j+6+1 := by decide
    exact this

def k42 : Cell exampleShape := ⟨(⟨4, by decide⟩, ⟨2, by decide⟩), by decide⟩
def k41 : Cell exampleShape := ⟨(⟨4, by decide⟩, ⟨1, by decide⟩), by decide⟩
def k32 : Cell exampleShape := ⟨(⟨3, by decide⟩, ⟨2, by decide⟩), by decide⟩
def k33 : Cell exampleShape := ⟨(⟨3, by decide⟩, ⟨3, by decide⟩), by decide⟩
def k34 : Cell exampleShape := ⟨(⟨3, by decide⟩, ⟨4, by decide⟩), by decide⟩
def k35 : Cell exampleShape := ⟨(⟨3, by decide⟩, ⟨5, by decide⟩), by decide⟩
def k36 : Cell exampleShape := ⟨(⟨3, by decide⟩, ⟨6, by decide⟩), by decide⟩
def k08 : Cell exampleShape := ⟨(⟨0, by decide⟩, ⟨8, by decide⟩), by decide⟩
def k18 : Cell exampleShape := ⟨(⟨1, by decide⟩, ⟨8, by decide⟩), by decide⟩
def k19 : Cell exampleShape := ⟨(⟨1, by decide⟩, ⟨9, by decide⟩), by decide⟩
def k09 : Cell exampleShape := ⟨(⟨0, by decide⟩, ⟨9, by decide⟩), by decide⟩
def k28 : Cell exampleShape := ⟨(⟨2, by decide⟩, ⟨8, by decide⟩), by decide⟩
def k27 : Cell exampleShape := ⟨(⟨2, by decide⟩, ⟨7, by decide⟩), by decide⟩

theorem cyl_cases (u : Cell exampleShape) : u = k42 ∨ u = k41 ∨ u = k32 ∨ u = k33 ∨ u = k34 ∨ u = k35 ∨ u = k36 ∨ u = k08 ∨ u = k18 ∨ u = k19 ∨ u = k09 ∨ u = k28 ∨ u = k27 := by
  revert u; decide

theorem cyl_card : Fintype.card (Cell exampleShape) = 13 := by decide

def cylDec (u v : Cell exampleShape) : Decidable (Step exampleShape u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def cylE : List (Cell exampleShape × Cell exampleShape) := [(k42, k08), (k41, k42), (k32, k42), (k32, k33), (k33, k34), (k34, k35), (k35, k36), (k08, k18), (k08, k09), (k18, k19), (k18, k28), (k09, k19), (k27, k28)]

theorem cyl_mem : ∀ u v : Cell exampleShape, Step exampleShape u v → (u, v) ∈ cylE := by
  have h : ∀ u v : Cell exampleShape, @decide (Step exampleShape u v) (cylDec u v) = true → (u, v) ∈ cylE := by
    decide
  intro u v huv
  exact h u v (@decide_eq_true _ (cylDec u v) huv)

theorem cyl_step (u v : Cell exampleShape) (h : Step exampleShape u v) :
    (u = k42 ∧ v = k08) ∨ (u = k41 ∧ v = k42) ∨ (u = k32 ∧ v = k42) ∨ (u = k32 ∧ v = k33) ∨ (u = k33 ∧ v = k34) ∨ (u = k34 ∧ v = k35) ∨ (u = k35 ∧ v = k36) ∨ (u = k08 ∧ v = k18) ∨ (u = k08 ∧ v = k09) ∨ (u = k18 ∧ v = k19) ∨ (u = k18 ∧ v = k28) ∨ (u = k09 ∧ v = k19) ∨ (u = k27 ∧ v = k28) := by
  have h := cyl_mem u v h
  simpa only [cylE, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using h

theorem cyl_mono {t : ℕ} (f : Cell exampleShape → Fin t) :
    (∀ u v, Step exampleShape u v → f v ≤ f u) ↔
    ((f k08).val ≤ (f k42).val ∧ (f k42).val ≤ (f k41).val ∧ (f k42).val ≤ (f k32).val ∧ (f k33).val ≤ (f k32).val ∧ (f k34).val ≤ (f k33).val ∧ (f k35).val ≤ (f k34).val ∧ (f k36).val ≤ (f k35).val ∧ (f k18).val ≤ (f k08).val ∧ (f k09).val ≤ (f k08).val ∧ (f k19).val ≤ (f k18).val ∧ (f k28).val ≤ (f k18).val ∧ (f k19).val ≤ (f k09).val ∧ (f k28).val ≤ (f k27).val) := by
  constructor
  · intro h
    refine ⟨h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_⟩ <;> (unfold Step; decide)
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ u v h
    rcases cyl_step u v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

theorem alg_Z (T : ℚ) (n : ℕ) : ∑ i ∈ Finset.range n, (T - i) = n * T - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_c1 (n : ℕ) : ∑ i ∈ Finset.range n, ((i:ℚ) + 1) = n * (n+1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_c2 (n : ℕ) : ∑ i ∈ Finset.range n, ((i:ℚ) + 1) * (i+2) / 2 = n * (n+1) * (n+2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_c3 (n : ℕ) : ∑ i ∈ Finset.range n, ((i:ℚ) + 1) * (i+2) * (i+3) / 6 = n * (n+1) * (n+2) * (n+3) / 24 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_c4 (n : ℕ) : ∑ i ∈ Finset.range n, ((i:ℚ) + 1) * (i+2) * (i+3) * (i+4) / 24 = n * (n+1) * (n+2) * (n+3) * (n+4) / 120 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_H (T x : ℚ) (n : ℕ) : ∑ y ∈ Finset.range n, (x*y + x - y^2/2 + y/2 + 1) * (T*y + T - y^2/2 - y/2) = -T*n^4/8 + T*n^3*x/3 + T*n^3/4 + T*n^2*x/2 + 5*T*n^2/8 + T*n*x/6 + T*n/4 + n^5/20 - n^4*x/8 - n^4/8 - n^3*x/12 - n^3/6 + n^2*x/8 + n^2/8 + n*x/12 + 7*n/60 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_G (T : ℚ) (n : ℕ) : ∑ x ∈ Finset.range n, (5*T*x^4/24 + 5*T*x^3/4 + 67*T*x^2/24 + 11*T*x/4 + T - 3*x^5/40 - 11*x^4/24 - 25*x^3/24 - 25*x^2/24 - 23*x/60) = T*n^5/24 + 5*T*n^4/24 + 3*T*n^3/8 + 7*T*n^2/24 + T*n/12 - n^6/80 - 13*n^5/240 - n^4/16 + n^3/48 + 3*n^2/40 + n/30 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem alg_Q (T : ℚ) (n : ℕ) : ∑ b ∈ Finset.range n, (T - b) * (T*(T+1)*(T+2)*(T+3)*(T+4)/120 - b*(b+1)*(b+2)*(b+3)*(b+4)/120) * (T*b^5/24 + 5*T*b^4/12 + 13*T*b^3/8 + 37*T*b^2/12 + 17*T*b/6 + T - b^6/80 - 31*b^5/240 - 25*b^4/48 - 49*b^3/48 - 29*b^2/30 - 7*b/20) = T^7*n^6/17280 + T^7*n^5/1920 + 31*T^7*n^4/17280 + 17*T^7*n^3/5760 + T^7*n^2/432 + T^7*n/1440 - 13*T^6*n^7/201600 + T^6*n^6/21600 + 53*T^6*n^5/14400 + 71*T^6*n^4/4320 + 869*T^6*n^3/28800 + 17*T^6*n^2/675 + 397*T^6*n/50400 + T^5*n^8/76800 - 73*T^5*n^7/134400 - 211*T^5*n^6/69120 + 29*T^5*n^5/9600 + 32681*T^5*n^4/691200 + 6307*T^5*n^3/57600 + 3511*T^5*n^2/34560 + 3413*T^5*n/100800 + T^4*n^8/7680 - 5*T^4*n^7/4032 - 17*T^4*n^6/1280 - 77*T^4*n^5/2880 + 83*T^4*n^4/2560 + T^4*n^3/6 + 121*T^4*n^2/640 + 39*T^4*n/560 + 7*T^3*n^8/15360 + 3*T^3*n^7/8960 - 383*T^3*n^6/23040 - 59*T^3*n^5/960 - 2227*T^3*n^4/46080 + 23*T^3*n^3/256 + 379*T^3*n^2/2304 + 479*T^3*n/6720 - T^2*n^11/31680 - T^2*n^10/1920 - 61*T^2*n^9/17280 - 91*T^2*n^8/7680 - 581*T^2*n^7/28800 - 3413*T^2*n^6/172800 - 731*T^2*n^5/28800 - 2147*T^2*n^4/69120 + 1343*T^2*n^3/86400 + 5459*T^2*n^2/86400 + 2659*T^2*n/79200 + 13*T*n^12/345600 + 379*T*n^11/633600 + 1313*T*n^10/345600 + 409*T*n^9/34560 + 1889*T*n^8/115200 - 467*T*n^7/403200 - 10621*T*n^6/345600 - 191*T*n^5/6400 - 5*T*n^4/3456 + 589*T*n^3/43200 + 43*T*n^2/3600 + 19*T*n/3850 - n^13/124800 - 43*n^12/345600 - 19*n^11/25344 - 707*n^10/345600 - 263*n^9/172800 + 517*n^8/115200 + 109*n^7/11520 + 199*n^6/345600 - 73*n^5/6400 - 251*n^4/43200 + 37*n^3/8640 + 7*n^2/2400 - n/17160 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

noncomputable def cylP : Polynomial ℚ := Polynomial.C ((-1/17160:ℚ)) * Polynomial.X^1 + Polynomial.C ((1451/184800:ℚ)) * Polynomial.X^2 + Polynomial.C ((4733/95040:ℚ)) * Polynomial.X^3 + Polynomial.C ((5737/40320:ℚ)) * Polynomial.X^4 + Polynomial.C ((1061/4480:ℚ)) * Polynomial.X^5 + Polynomial.C ((50891/201600:ℚ)) * Polynomial.X^6 + Polynomial.C ((58433/322560:ℚ)) * Polynomial.X^7 + Polynomial.C ((2417/26880:ℚ)) * Polynomial.X^8 + Polynomial.C ((4301/138240:ℚ)) * Polynomial.X^9 + Polynomial.C ((373/50400:ℚ)) * Polynomial.X^10 + Polynomial.C ((821/709632:ℚ)) * Polynomial.X^11 + Polynomial.C ((19/177408:ℚ)) * Polynomial.X^12 + Polynomial.C ((41/9225216:ℚ)) * Polynomial.X^13

theorem cylP_coeff : cylP.coeff 1 = -(1:ℚ)/17160 := by
  unfold cylP
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  norm_num

def cylT (t : ℕ) : Finset ((_ : ℕ) × (ℕ × ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) × ((_ : ℕ) × (_ : ℕ) × (((_ : ℕ) × ℕ) × ((_ : ℕ) × ℕ))))) :=
  (Finset.range t).sigma fun b =>
    (Finset.Ico b t) ×ˢ
    ((Finset.Ico b t).sigma fun c2 => (Finset.range (c2+1)).sigma fun c3 =>
      (Finset.range (c3+1)).sigma fun c4 => (Finset.range (c4+1)).sigma fun c5 => Finset.range (c5+1)) ×ˢ
    ((Finset.range (b+1)).sigma fun x => (Finset.range (x+1)).sigma fun y =>
      ((Finset.range (y+1)).sigma fun y9 => Finset.Ico y9 (x+1)) ×ˢ
      ((Finset.range (y+1)).sigma fun z8 => Finset.Ico z8 t))

theorem cyl_ex (b a c2 c3 c4 c5 c6 x y y9 x9 z8 z7 : ℕ) : ∃ g : Cell exampleShape → ℕ,
    g k42 = b ∧ g k41 = a ∧ g k32 = c2 ∧ g k33 = c3 ∧ g k34 = c4 ∧ g k35 = c5 ∧ g k36 = c6 ∧ g k08 = x ∧ g k18 = y ∧ g k19 = y9 ∧ g k09 = x9 ∧ g k28 = z8 ∧ g k27 = z7 :=
  ⟨fun u => if u = k42 then b else if u = k41 then a else if u = k32 then c2 else if u = k33 then c3 else if u = k34 then c4 else if u = k35 then c5 else if u = k36 then c6 else if u = k08 then x else if u = k18 then y else if u = k19 then y9 else if u = k09 then x9 else if u = k28 then z8 else z7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cyl_count (t : ℕ) : fillCount exampleShape t = (cylT t).card := by
  classical
  unfold fillCount
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun f _ => ⟨(f k42).val, (f k41).val, ⟨(f k32).val, (f k33).val, (f k34).val, (f k35).val, (f k36).val⟩,
    ⟨(f k08).val, (f k18).val, ⟨(f k19).val, (f k09).val⟩, ⟨(f k28).val, (f k27).val⟩⟩⟩) ?_ ?_ ?_
  · intro f hf
    rw [Set.mem_toFinset, Set.mem_setOf_eq, cyl_mono] at hf
    simp only [cylT, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have h1 := (f k42).isLt
    have h2 := (f k41).isLt
    have h3 := (f k32).isLt
    have h4 := (f k27).isLt
    omega
  · intro f _ g _ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    funext u
    apply Fin.ext
    rcases cyl_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h]
  · rintro ⟨b, a, ⟨c2, c3, c4, c5, c6⟩, ⟨x, y, ⟨y9, x9⟩, ⟨z8, z7⟩⟩⟩ h
    simp only [cylT, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h
    obtain ⟨g, gk42, gk41, gk32, gk33, gk34, gk35, gk36, gk08, gk18, gk19, gk09, gk28, gk27⟩ := cyl_ex b a c2 c3 c4 c5 c6 x y y9 x9 z8 z7
    have hg : ∀ u, g u < t := by
      intro u
      rcases cyl_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [gk42]; omega
      · rw [gk41]; omega
      · rw [gk32]; omega
      · rw [gk33]; omega
      · rw [gk34]; omega
      · rw [gk35]; omega
      · rw [gk36]; omega
      · rw [gk08]; omega
      · rw [gk18]; omega
      · rw [gk19]; omega
      · rw [gk09]; omega
      · rw [gk28]; omega
      · rw [gk27]; omega
    refine ⟨fun u => ⟨g u, hg u⟩, ?_, ?_⟩
    · rw [Set.mem_toFinset, Set.mem_setOf_eq, cyl_mono]
      simp only [gk42, gk41, gk32, gk33, gk34, gk35, gk36, gk08, gk18, gk19, gk09, gk28, gk27]
      omega
    · simp only [gk42, gk41, gk32, gk33, gk34, gk35, gk36, gk08, gk18, gk19, gk09, gk28, gk27]

theorem sum_Ico_one (b t : ℕ) (h : b ≤ t) : ((Finset.Ico b t).card : ℚ) = t - b := by
  rw [Nat.card_Ico, Nat.cast_sub h]

theorem cyl_low (t b : ℕ) (hb : b < t) :
    ((((Finset.range (b+1)).sigma fun x => (Finset.range (x+1)).sigma fun y =>
      ((Finset.range (y+1)).sigma fun y9 => Finset.Ico y9 (x+1)) ×ˢ
      ((Finset.range (y+1)).sigma fun z8 => Finset.Ico z8 t)).card : ℕ) : ℚ) =
    ((t:ℚ)*b^5/24 + 5*(t:ℚ)*b^4/12 + 13*(t:ℚ)*b^3/8 + 37*(t:ℚ)*b^2/12 + 17*(t:ℚ)*b/6 + (t:ℚ) - b^6/80 - 31*b^5/240 - 25*b^4/48 - 49*b^3/48 - 29*b^2/30 - 7*b/20) := by
  have h1 : ∀ x ∈ Finset.range (b+1), (((((Finset.range (x+1)).sigma fun y =>
      ((Finset.range (y+1)).sigma fun y9 => Finset.Ico y9 (x+1)) ×ˢ
      ((Finset.range (y+1)).sigma fun z8 => Finset.Ico z8 t)).card : ℕ)) : ℚ) =
      (5*(t:ℚ)*x^4/24 + 5*(t:ℚ)*x^3/4 + 67*(t:ℚ)*x^2/24 + 11*(t:ℚ)*x/4 + (t:ℚ) - 3*x^5/40 - 11*x^4/24 - 25*x^3/24 - 25*x^2/24 - 23*x/60) := by
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.card_sigma, Nat.cast_sum]
    have h2 : ∀ y ∈ Finset.range (x+1), (((((Finset.range (y+1)).sigma fun y9 => Finset.Ico y9 (x+1)) ×ˢ
      ((Finset.range (y+1)).sigma fun z8 => Finset.Ico z8 t)).card : ℕ) : ℚ) =
      (x*y + x - y^2/2 + y/2 + 1) * ((t:ℚ)*y + (t:ℚ) - y^2/2 - y/2) := by
      intro y hy
      rw [Finset.mem_range] at hy
      rw [Finset.card_product, Finset.card_sigma, Finset.card_sigma, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum]
      have ha : ∑ i ∈ Finset.range (y+1), ((Finset.Ico i (x+1)).card : ℚ) =
          ∑ i ∈ Finset.range (y+1), (((x+1 : ℕ) : ℚ) - i) :=
        Finset.sum_congr rfl (fun i hi => by
          rw [Finset.mem_range] at hi
          exact sum_Ico_one i (x+1) (by omega))
      have hb : ∑ i ∈ Finset.range (y+1), ((Finset.Ico i t).card : ℚ) =
          ∑ i ∈ Finset.range (y+1), ((t : ℚ) - i) :=
        Finset.sum_congr rfl (fun i hi => by
          rw [Finset.mem_range] at hi
          exact sum_Ico_one i t (by omega))
      rw [ha, hb]
      rw [alg_Z, alg_Z]
      push_cast
      ring
    rw [Finset.sum_congr rfl h2, alg_H]
    push_cast
    ring
  rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_congr rfl h1, alg_G]
  push_cast
  ring

theorem cyl_chain (t b : ℕ) (hb : b ≤ t) :
    ((((Finset.Ico b t).sigma fun c2 => (Finset.range (c2+1)).sigma fun c3 =>
      (Finset.range (c3+1)).sigma fun c4 => (Finset.range (c4+1)).sigma fun c5 => Finset.range (c5+1)).card : ℕ) : ℚ) =
    ((t:ℚ)*(t+1)*(t+2)*(t+3)*(t+4)/120 - b*(b+1)*(b+2)*(b+3)*(b+4)/120) := by
  have e1 : ∀ n : ℕ, ∑ i ∈ Finset.range (n+1), ((i:ℚ) + 1) = ((n:ℚ)+1)*(n+2)/2 := by
    intro n; rw [alg_c1]; push_cast; ring
  have e2 : ∀ n : ℕ, ∑ i ∈ Finset.range (n+1), ((i:ℚ) + 1) * (i+2) / 2 = ((n:ℚ)+1)*(n+2)*(n+3)/6 := by
    intro n; rw [alg_c2]; push_cast; ring
  have e3 : ∀ n : ℕ, ∑ i ∈ Finset.range (n+1), ((i:ℚ) + 1) * (i+2) * (i+3) / 6 = ((n:ℚ)+1)*(n+2)*(n+3)*(n+4)/24 := by
    intro n; rw [alg_c3]; push_cast; ring
  simp only [Finset.card_sigma, Finset.card_range, Nat.cast_sum, Nat.cast_add, Nat.cast_one, e1, e2, e3]
  rw [Finset.sum_Ico_eq_sub _ hb, alg_c4, alg_c4]

theorem cyl_counts : Counts exampleShape cylP := by
  intro t _
  symm
  rw [cyl_count, cylT, Finset.card_sigma, Nat.cast_sum]
  refine (Finset.sum_congr rfl (fun b hb => ?_)).trans ((alg_Q (t:ℚ) t).trans ?_)
  · rw [Finset.mem_range] at hb
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul, sum_Ico_one b t hb.le,
      cyl_chain t b hb.le, cyl_low t b hb, ← mul_assoc]
  unfold cylP
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end Prove2MeFMPCylindricOrderPolynomials.Proof_relaxed_seam_counterexample

open Prove2MeFMPCylindricOrderPolynomials.Proof_relaxed_seam_counterexample

theorem Prove2MeFMPCylindricOrderPolynomials.relaxed_seam_counterexample :
    Relaxed exampleShape ∧ Acyclic exampleShape ∧ Fintype.card (Cell exampleShape)=13 ∧
    ∃ p : Polynomial ℚ, Counts exampleShape p ∧ p.coeff 1=-(1 : ℚ)/17160 := by
  exact ⟨cyl_relaxed, cyl_acyclic, cyl_card, cylP, cyl_counts, cylP_coeff⟩
