import Conjectures.Erdos467TwoPrimeCovers.Repair
import Conjectures.Erdos467TwoPrimeCovers.Average
import Conjectures.Erdos450DivisorWindows.Sieve
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The smooth split, counted exactly

Give the primes `p ≤ z` the colour blue with classes chosen by the averaging lemma, and every
prime `p > z` the colour red and the zero class.  Using the primes up to `N ≥ max(y, z)`:

* at most `y ∏_{p ≤ z} (1 - 1/p) ≤ e y / log z` integers of `[1,y]` are missed by blue
  (Mertens' upper bound, proved in `Erdos450DivisorWindows.dprod_le`);
* every integer of `[1,y]` missed by red is `z`-smooth.

We also show that `H x` is well defined: no colouring of the primes up to `x` covers
`[1, ∏_{p ≤ x} p]` even in one colour (Chinese remainder theorem).
-/

namespace Erdos467TwoPrimeCovers

open Finset Function

/-- The number `Ψ(x, w)` of integers `1 ≤ n ≤ x` all of whose prime factors are at most `w`. -/
noncomputable def smoothCount (x w : ℝ) : ℕ := by
  classical exact ((Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ w)).card

theorem smoothCount_mono {x x' w w' : ℝ} (hx : x ≤ x') (hw : w ≤ w') :
    smoothCount x w ≤ smoothCount x' w' := by
  classical
  unfold smoothCount
  apply card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor hx)⟩, fun p hp => (hn.2 p hp).trans hw⟩

/-- The split system: blue below `z` with classes `r`, red with the zero class above `z`. -/
def splitSystem (z : ℕ) (r : ℕ → ℤ) : System where
  colour p := decide (z < p)
  res p := if p ≤ z then r p else 0

theorem blue_miss_subset (z N y : ℕ) (hz : z ≤ N) (r : ℕ → ℤ) :
    missSet (splitSystem z r) (Nat.primesLE N) false y ⊆
      (Icc 1 y).filter (fun n : ℕ => ∀ p ∈ Nat.primesLE z, ¬ (n : ℤ) ≡ r p [ZMOD p]) := by
  classical
  intro n hn
  rw [mem_missSet] at hn
  simp only [mem_filter, mem_Icc]
  refine ⟨hn.1, fun p hp hmod => hn.2 ⟨p, ?_, ?_, ?_⟩⟩
  · rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hz, hp.2⟩
  · have := (Nat.mem_primesLE.1 hp).1
    simp [splitSystem]; omega
  · have := (Nat.mem_primesLE.1 hp).1
    simp only [splitSystem, this, ↓reduceIte]; exact hmod

theorem red_miss_subset (z N y : ℕ) (hy : y ≤ N) (r : ℕ → ℤ) :
    missSet (splitSystem z r) (Nat.primesLE N) true y ⊆
      (Icc 1 y).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ z) := by
  classical
  intro n hn
  rw [mem_missSet] at hn
  simp only [mem_filter, mem_Icc]
  refine ⟨hn.1, fun p hp => ?_⟩
  by_contra hlt
  have hzp : z < p := by exact_mod_cast (not_le.1 hlt)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  apply hn.2
  refine ⟨p, Nat.mem_primesLE.2 ⟨by omega, hpr⟩, by simp [splitSystem, hzp], ?_⟩
  have hnz : ¬ p ≤ z := by omega
  simp only [splitSystem, hnz, ↓reduceIte]
  exact Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hdvd)

/-- **The split construction.**  For `2 ≤ z` and `y, z ≤ N` some split system has at most
`e y / log z + Ψ(y, z)` missed colour hits on `[1,y]` using the primes up to `N`. -/
theorem exists_split (z N y : ℕ) (hz2 : 2 ≤ z) (hz : z ≤ N) (hy : y ≤ N) :
    ∃ r : ℕ → ℤ, (missIn (splitSystem z r) (Nat.primesLE N) y : ℝ) ≤
      y * (Real.exp 1 / Real.log z) + smoothCount y z := by
  classical
  obtain ⟨r, hr⟩ := exists_res_avoid_le (Nat.primesLE z)
    (fun p hp => (Nat.prime_of_mem_primesLE hp).pos) y
  refine ⟨r, ?_⟩
  have hb := card_le_card (blue_miss_subset z N y hz r)
  have hred := card_le_card (red_miss_subset z N y hy r)
  have hsm : ((Icc 1 y).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ z)).card =
      smoothCount y z := by
    unfold smoothCount; rw [Nat.floor_natCast (R := ℝ)]
  have hd := Erdos450DivisorWindows.dprod_le hz2
  unfold Erdos301Density.dprod at hd
  unfold missIn
  push_cast
  have hb' : ((missSet (splitSystem z r) (Nat.primesLE N) false y).card : ℝ) ≤
      y * (Real.exp 1 / Real.log z) := by
    refine (Nat.cast_le.2 hb).trans (hr.trans ?_)
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have hr' : ((missSet (splitSystem z r) (Nat.primesLE N) true y).card : ℝ) ≤ smoothCount y z := by
    rw [← hsm]; exact_mod_cast hred
  linarith

/-- No system covers `[1, ∏_{p ≤ x} p]` in a single colour with the primes up to `x`. -/
theorem lt_primorial_of_coverableBoth {x y : ℕ} (h : CoverableBoth x y) :
    y < ∏ p ∈ Nat.primesLE x, p := by
  classical
  obtain ⟨S, hS⟩ := h
  set P := Nat.primesLE x
  have hne : ∀ p ∈ P, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).2 hpq
  let a : ℕ → ℕ := fun p => ((S.res p + 1) % p).toNat
  let k := Nat.chineseRemainderOfFinset a id P hne hcop
  have hk : (k : ℕ) < ∏ p ∈ P, p := by
    have := Nat.chineseRemainderOfFinset_lt_prod a id hne hcop
    simpa only [id] using this
  have hprod : 0 < ∏ p ∈ P, p := prod_pos fun p hp => (Nat.prime_of_mem_primesLE hp).pos
  set n : ℕ := if (k : ℕ) = 0 then ∏ p ∈ P, p else k with hn
  have hn1 : 1 ≤ n := by rw [hn]; split_ifs <;> omega
  have hnle : n ≤ ∏ p ∈ P, p := by
    rw [hn]; split_ifs
    · exact le_rfl
    · omega
  have hnmod : ∀ p ∈ P, n ≡ a p [MOD p] := by
    intro p hp
    have hkp : (k : ℕ) ≡ a p [MOD p] := k.2 p hp
    rw [hn]; split_ifs with h0
    · rw [h0] at hkp
      exact (Nat.modEq_zero_iff_dvd.2 (dvd_prod_of_mem _ hp)).trans hkp
    · exact hkp
  by_contra hy
  replace hy := not_lt.1 hy
  obtain ⟨p, hp, -, hres⟩ := hS n hn1 (hnle.trans hy) true
  have hpp := Nat.prime_of_mem_primesLE hp
  have h1 : (n : ℤ) ≡ (a p : ℤ) [ZMOD p] := Int.natCast_modEq_iff.2 (hnmod p hp)
  have h2 : ((a p : ℕ) : ℤ) = (S.res p + 1) % p := by
    simp only [a]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpp.ne_zero))
  have h3 : (n : ℤ) ≡ S.res p + 1 [ZMOD p] := by
    rw [h2] at h1; exact h1.trans (Int.mod_modEq _ _)
  have h4 : S.res p + 1 ≡ S.res p + 0 [ZMOD p] := by simpa using h3.symm.trans hres
  have h5 := Int.ModEq.add_left_cancel' (S.res p) h4
  have h6 : (p : ℤ) ∣ 1 := by
    have := (Int.modEq_iff_dvd.1 h5.symm); simpa using this
  have : p ∣ 1 := by exact_mod_cast h6
  exact hpp.one_lt.ne' (Nat.dvd_one.1 this)

theorem bddAbove_coverable (x : ℕ) : BddAbove {y : ℕ | CoverableBoth x y} :=
  ⟨∏ p ∈ Nat.primesLE x, p, fun _ hy => (lt_primorial_of_coverableBoth hy).le⟩

/-- `CoverableBoth x y` is the statement `y ≤ H x`. -/
theorem le_H_iff {x y : ℕ} : y ≤ H x ↔ CoverableBoth x y := by
  constructor
  · intro h
    have hne : ({y : ℕ | CoverableBoth x y}).Nonempty :=
      ⟨0, ⟨⟨fun _ => true, fun _ => 0⟩, fun n h1 h2 => by omega⟩⟩
    have hmem := Nat.sSup_mem hne (bddAbove_coverable x)
    obtain ⟨S, hS⟩ := hmem
    exact ⟨S, fun n h1 h2 c => hS n h1 (h2.trans h) c⟩
  · intro h
    exact le_csSup (bddAbove_coverable x) h

/-- Erdős 467 asks exactly for `H(x) ≥ x - 1` for all large `x`. -/
theorem erdos467_iff_H : Erdos467 ↔ ∀ᶠ x : ℕ in Filter.atTop, x - 1 ≤ H x := by
  simp only [Erdos467, le_H_iff]

end Erdos467TwoPrimeCovers
