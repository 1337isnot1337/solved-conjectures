import Mathlib
import Definitions.Def_Prove2MeLurothDiameterThreshold

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/GravgaardLeeLargeLuroth.lean, GravgaardLeeMixedLuroth.lean,
GravgaardLeeUpperLowerBasic.lean, GravgaardLeeDiameterDigits.lean, GravgaardLeeDiameterCover.lean,
GravgaardLeeDiameterGreedy.lean, GravgaardLeeDiameterTails.lean and GravgaardLeeDiameter.lean,
curated by OpenAI Codex and Cinna Davis. The mathematical resolution is credited to Cinna Davis
(discovery issue #468); the Lean formalization of the diameter condition was contributed by
AlexisFimeyer (PR #596), building on the repository's Luroth modules (issues #455, #457, #458).
The question follows Theorem 2.3 of J. Gravgaard and J. Lee, arXiv:2506.12513. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports removed and each module wrapped in a `section`. Backport edit for
Mathlib 0df444a: `Finset.prod_le_prod₀` written `Finset.prod_le_prod`. No other change to the
source. The namespace `LurothBridge` and the final theorem `solution` are new: they identify the
platform's `lowerDigitSet` with the repository's `largeDigitSet` (through `value_hasSum`),
`familySum` with `sumSet`, and `totalDiameter` with the sum of `endpoint`, then apply
`all_residues_iff`.
-/

-- ===== from lean/Conjectures/GravgaardLeeLargeLuroth.lean =====
section
/-! The large-digit Lüroth sumset theorem of Gravgaard–Lee, Conjecture 2.12.
The witnesses have strictly increasing interleaved digits. -/

open Filter Finset
open scoped Topology Pointwise

namespace GravgaardLeeLargeLuroth

noncomputable section

/-- Scale of a Lüroth cylinder relative to its parent cylinder. -/
def width (d : ℕ) : ℝ := 1 / ((d : ℝ) * ((d : ℝ) - 1))

theorem width_pos {d : ℕ} (hd : 2 ≤ d) : 0 < width d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  unfold width
  positivity

theorem digitTop {d : ℕ} (hd : 2 ≤ d) :
    1 / (d : ℝ) + width d = 1 / ((d : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold width
  field_simp [hd0, hd1]
  ring

/-- Truncated version of the source's Lüroth series. -/
def truncation (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (∏ j ∈ range i, width (a j)) / (a i : ℝ)

theorem prefix_succ (a : ℕ → ℕ) (n : ℕ) :
    truncation a (n + 1) = truncation a n + (∏ j ∈ range n, width (a j)) / (a n : ℝ) := by
  simp [truncation, sum_range_succ]

theorem prefix_head (a : ℕ → ℕ) (n : ℕ) :
    truncation a (n + 1) = 1 / (a 0 : ℝ) + width (a 0) * truncation (fun i => a (i + 1)) n := by
  unfold truncation
  rw [sum_range_succ']
  simp only [range_zero, prod_empty]
  rw [mul_sum, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prod_range_succ']
  ring

theorem prefix_mem (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) : truncation a n ∈ Set.Icc 0 1 := by
  induction n generalizing a with
  | zero => simp [truncation]
  | succ n ih =>
    have h := ih (fun i => a (i + 1)) (fun i => ha (i + 1))
    have hd : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
    have hw := width_pos (ha 0)
    rw [prefix_head]
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg hw.le h.1)
    · calc
        _ ≤ 1 / (a 0 : ℝ) + width (a 0) * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left h.2 hw.le) _
        _ = 1 / ((a 0 : ℝ) - 1) := by rw [mul_one, digitTop (ha 0)]
        _ ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)

/-- The series value of a Lüroth digit string. -/
def value (a : ℕ → ℕ) : ℝ := ⨆ n, truncation a n

theorem prefix_le_value (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    truncation a n ≤ value a :=
  le_ciSup ⟨1, by rintro _ ⟨i, rfl⟩; exact (prefix_mem a ha i).2⟩ n

theorem value_mem (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) : value a ∈ Set.Ioc 0 1 := by
  constructor
  · have hd : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
    have hp : truncation a 1 = 1 / (a 0 : ℝ) := by simp [truncation]
    exact lt_of_lt_of_le (show 0 < truncation a 1 by rw [hp]; positivity) (prefix_le_value a ha 1)
  · exact ciSup_le (fun n => (prefix_mem a ha n).2)

theorem tendsto_prefix (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    Tendsto (truncation a) atTop (𝓝 (value a)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ ?_)
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (prefix_mem a ha i).2⟩
  intro n
  rw [prefix_succ]
  have hd : (2 : ℝ) ≤ a n := by exact_mod_cast ha n
  exact le_add_of_nonneg_right
    (div_nonneg (prod_nonneg fun j _ => (width_pos (ha j)).le) (by linarith))

theorem value_head (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    value a = 1 / (a 0 : ℝ) + width (a 0) * value (fun i => a (i + 1)) := by
  apply tendsto_nhds_unique ((tendsto_prefix a ha).comp (tendsto_add_atTop_nat 1))
  have h := (tendsto_const_nhds (x := 1 / (a 0 : ℝ))).add
    ((tendsto_prefix (fun i => a (i + 1)) (fun i => ha (i + 1))).const_mul (width (a 0)))
  change Tendsto (fun n => truncation a (n + 1)) atTop _
  simpa only [prefix_head] using h

/-- The digit and affine tail recursion on the half-open source cylinders. -/
def IsExpansion (a : ℕ → ℕ) (y : ℝ) : Prop :=
  ∃ tails : ℕ → ℝ, tails 0 = y ∧ ∀ i,
    tails i ∈ Set.Ioc (1 / (a i : ℝ)) (1 / ((a i : ℝ) - 1)) ∧
      tails i = 1 / (a i : ℝ) + width (a i) * tails (i + 1)

theorem value_isExpansion (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    IsExpansion a (value a) := by
  refine ⟨fun i => value (fun j => a (i + j)), by simp, ?_⟩
  intro i
  have htail := value_mem (fun j => a ((i + 1) + j)) (fun j => ha ((i + 1) + j))
  have heq : value (fun j => a (i + j)) =
      1 / (a i : ℝ) + width (a i) * value (fun j => a ((i + 1) + j)) := by
    have hshift : (fun j => a (i + (j + 1))) = fun j => a ((i + 1) + j) := by
      funext j
      congr 1
      omega
    simpa only [Nat.add_zero, hshift] using
      value_head (fun j => a (i + j)) (fun j => ha (i + j))
  refine ⟨?_, heq⟩
  change value (fun j => a (i + j)) ∈ _
  rw [heq]
  exact ⟨lt_add_of_pos_right _ (mul_pos (width_pos (ha i)) htail.1),
    (add_le_add_right (mul_le_of_le_one_right (width_pos (ha i)).le htail.2) _).trans_eq
      (digitTop (ha i))⟩

private structure State where
  residual : ℝ
  active : ℝ
  waiting : ℝ

private def State.valid (s : State) : Prop :=
  0 < s.residual ∧ s.residual ≤ s.active ∧ s.residual ≤ s.waiting

private def digit (s : State) : ℕ := ⌊s.active / s.residual⌋₊ + 1

private def step (s : State) : State :=
  ⟨s.residual - s.active / (digit s : ℝ), s.waiting, s.active * width (digit s)⟩

private theorem floor_bounds {s : State} (hs : s.valid) :
    2 ≤ digit s ∧
    ((digit s : ℝ) - 1) * s.residual ≤ s.active ∧
    s.active < (digit s : ℝ) * s.residual := by
  obtain ⟨hz, hp, _⟩ := hs
  have hratio : (1 : ℝ) ≤ s.active / s.residual := by
    exact (le_div_iff₀ hz).2 (by simpa using hp)
  have hnonneg := zero_le_one.trans hratio
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one (s.active / s.residual)
  have hd : 1 ≤ ⌊s.active / s.residual⌋₊ := Nat.le_floor (by simpa using hratio)
  refine ⟨by unfold digit; omega, ?_, ?_⟩
  · simpa [digit] using (le_div_iff₀ hz).1 hlo
  · simpa [digit] using (div_lt_iff₀ hz).1 hhi

private theorem step_bounds {s : State} (hs : s.valid) :
    (step s).valid ∧ (step s).residual ≤ s.residual / (digit s : ℝ) := by
  obtain ⟨hd, hlo, hhi⟩ := floor_bounds hs
  obtain ⟨hz, _, hq⟩ := hs
  have hdR : (2 : ℝ) ≤ digit s := by exact_mod_cast hd
  have hd0 : 0 < (digit s : ℝ) := by linarith
  have hd1 : 0 < (digit s : ℝ) - 1 := by linarith
  have hres : 0 < (step s).residual := by
    change 0 < s.residual - s.active / (digit s : ℝ)
    exact sub_pos.mpr ((div_lt_iff₀ hd0).2 (by rwa [mul_comm]))
  have hcontract : (step s).residual ≤ s.residual / (digit s : ℝ) := by
    change s.residual - s.active / (digit s : ℝ) ≤ s.residual / (digit s : ℝ)
    apply (le_div_iff₀ hd0).2
    rw [sub_mul, div_mul_cancel₀ _ hd0.ne']
    nlinarith
  have hscale : s.residual / (digit s : ℝ) ≤ s.active * width (digit s) := by
    change s.residual / (digit s : ℝ) ≤ s.active * (1 / ((digit s : ℝ) * ((digit s : ℝ) - 1)))
    rw [mul_one_div]
    apply (le_div_iff₀ (mul_pos hd0 hd1)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hd0.ne', mul_comm s.residual]
    exact hlo
  refine ⟨⟨hres, ?_, hcontract.trans hscale⟩, hcontract⟩
  exact hcontract.trans ((div_le_self hz.le (by linarith)).trans hq)

private theorem digit_increases {s : State} (hs : s.valid) :
    digit s < digit (step s) := by
  have hnext := step_bounds hs
  have hd : (0 : ℝ) ≤ digit s := Nat.cast_nonneg _
  have hmul : (digit s : ℝ) * (step s).residual ≤ s.residual := by
    rw [mul_comm]
    exact (le_div_iff₀ (by
      have h : (2 : ℝ) ≤ digit s := by exact_mod_cast (floor_bounds hs).1
      linarith)).1 hnext.2
  have hf : digit s ≤ ⌊(step s).active / (step s).residual⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hnext.1.1).2 (hmul.trans hs.2.2))
  change digit s < _ + 1
  omega

private def states (x : ℝ) (n : ℕ) : State := (step^[n]) ⟨x, 1, 1⟩

private theorem states_succ (x : ℝ) (n : ℕ) : states x (n + 1) = step (states x n) := by
  simp [states, Function.iterate_succ_apply']

private theorem states_valid {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    (states x n).valid := by
  induction n with
  | zero => exact ⟨hx, hx1, hx1⟩
  | succ n ih => rw [states_succ]; exact (step_bounds ih).1

private theorem states_scale (x : ℝ) (n : ℕ) :
    (states x (n + 2)).active =
      (states x n).active * width (digit (states x n)) := by
  rw [states_succ, states_succ x n]
  rfl

private theorem residual_halves {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    (states x (n + 1)).residual ≤ (states x n).residual / 2 := by
  rw [states_succ]
  have hv := states_valid hx hx1 n
  have hd : (2 : ℝ) ≤ digit (states x n) := by exact_mod_cast (floor_bounds hv).1
  exact (step_bounds hv).2.trans (div_le_div_of_nonneg_left hv.1.le (by norm_num) hd)

private theorem residual_tendsto {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun n => (states x n).residual) atTop (𝓝 0) := by
  have hbound (n : ℕ) : (states x n).residual ≤ x * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [states]
    | succ n ih =>
      calc
        _ ≤ (states x n).residual / 2 := residual_halves hx hx1 n
        _ ≤ (x * (1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = _ := by rw [pow_succ]; ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul x
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (states_valid hx hx1 n).1.le) hbound

private def digits (x : ℝ) (offset n : ℕ) : ℕ := digit (states x (2 * n + offset))

private theorem prefix_scale (x : ℝ) {offset : ℕ} (hoffset : offset ≤ 1) (n : ℕ) :
    (states x (2 * n + offset)).active = ∏ j ∈ range n, width (digits x offset j) := by
  induction n with
  | zero =>
    have h : offset = 0 ∨ offset = 1 := by omega
    rcases h with rfl | rfl
    · simp [states]
    · simp [states, step]
  | succ n ih =>
    rw [show 2 * (n + 1) + offset = 2 * n + offset + 2 by omega,
      states_scale, ih, prod_range_succ, digits]

private theorem prefix_sum (x : ℝ) (n : ℕ) :
    truncation (digits x 0) n + truncation (digits x 1) n + (states x (2 * n)).residual = x := by
  induction n with
  | zero => simp [truncation, states]
  | succ n ih =>
    have h0 := prefix_scale x (offset := 0) (by omega) n
    have h1 := prefix_scale x (offset := 1) (by omega) n
    have hstep (j : ℕ) : (states x (j + 1)).residual =
        (states x j).residual - (states x j).active / (digit (states x j) : ℝ) := by
      rw [states_succ]
      rfl
    rw [prefix_succ, prefix_succ, ← h0, ← h1,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, hstep, hstep]
    simp only [digits, Nat.add_zero]
    linarith

/-- Every point of the claimed interval is a sum of two Lüroth series
with digits at least `k`, and their interleaved digits strictly increase. -/
theorem interleaved_decomposition {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 0 < x) (hmax : x ≤ 1 / ((k : ℝ) - 1)) :
    ∃ a b : ℕ → ℕ, (∀ i, k ≤ a i ∧ a i < b i ∧ b i < a (i + 1)) ∧
      IsExpansion a (value a) ∧ IsExpansion b (value b) ∧ value a + value b = x := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hx1 : x ≤ 1 := hmax.trans ((div_le_iff₀ hk1).2 (by linarith))
  have hstrict : StrictMono (fun n => digit (states x n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [states_succ]
    exact digit_increases (states_valid hx hx1 n)
  have hinit : k ≤ digit (states x 0) := by
    have hbound : ((k : ℝ) - 1) ≤ 1 / x :=
      (le_div_iff₀ hx).2 (by simpa [mul_comm] using (le_div_iff₀ hk1).1 hmax)
    have hfloor : k - 1 ≤ ⌊1 / x⌋₊ := Nat.le_floor (by
      simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hbound)
    change k ≤ ⌊1 / x⌋₊ + 1
    omega
  have ha (n : ℕ) : k ≤ digits x 0 n :=
    hinit.trans (hstrict.monotone (Nat.zero_le _))
  have hb (n : ℕ) : k ≤ digits x 1 n := ha n |>.trans (hstrict (by omega)).le
  have ha2 (n : ℕ) : 2 ≤ digits x 0 n := hk.trans (ha n)
  have hb2 (n : ℕ) : 2 ≤ digits x 1 n := hk.trans (hb n)
  refine ⟨digits x 0, digits x 1, fun i => ⟨ha i, hstrict (by omega), hstrict (by omega)⟩,
    value_isExpansion _ ha2, value_isExpansion _ hb2, ?_⟩
  have hsub := (residual_tendsto hx hx1).comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega)
    tendsto_id)
  have hlim := ((tendsto_prefix _ ha2).add (tendsto_prefix _ hb2)).add hsub
  simp only [add_zero, Function.comp_apply] at hlim
  have heq : (fun n => truncation (digits x 0) n + truncation (digits x 1) n +
      (states x (2 * n)).residual) = fun _ => x := funext (prefix_sum x)
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The `i`-th term of the source's series, using zero-based indexing. -/
def sourceTerm (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 / ((a i : ℝ) * ∏ j ∈ range i, ((a j : ℝ) * ((a j : ℝ) - 1)))

theorem value_hasSum (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    HasSum (sourceTerm a) (value a) := by
  have hterm (i : ℕ) :
      sourceTerm a i = (∏ j ∈ range i, width (a j)) / (a i : ℝ) := by
    simp only [sourceTerm, width, div_eq_mul_inv, one_mul]
    rw [mul_inv, ← Finset.prod_inv_distrib]
    exact mul_comm _ _
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).2
  · have hpartial : (fun n => ∑ i ∈ range n, sourceTerm a i) = truncation a := by
      funext n
      unfold truncation
      exact sum_congr rfl (fun i _ => hterm i)
    rw [hpartial]
    exact tendsto_prefix a ha
  · rw [hterm]
    exact div_nonneg (prod_nonneg fun j _ => (width_pos (ha j)).le) (Nat.cast_nonneg _)

/-- The source's set of values of infinite digit strings bounded below by `k`. -/
def largeDigitSet (k : ℕ) : Set ℝ :=
  {y | ∃ a : ℕ → ℕ, (∀ i, k ≤ a i) ∧ HasSum (sourceTerm a) y}

/-- The stronger interval containment asserted in the repository proof. -/
theorem interval_subset_sum {k : ℕ} (hk : 2 ≤ k) :
    Set.Ioc (0 : ℝ) (1 / ((k : ℝ) - 1)) ⊆ largeDigitSet k + largeDigitSet k := by
  intro x hx
  obtain ⟨a, b, hd, _, _, hsum⟩ := interleaved_decomposition hk hx.1 hx.2
  have ha (i : ℕ) := (hd i).1
  have hb (i : ℕ) := (ha i).trans (hd i).2.1.le
  exact ⟨value a, ⟨a, ha, value_hasSum a fun i => hk.trans (ha i)⟩,
    value b, ⟨b, hb, value_hasSum b fun i => hk.trans (hb i)⟩, hsum⟩

/-- Gravgaard–Lee, Conjecture 2.12, in its stated positive-length form. -/
theorem conjecture_2_12 {k : ℕ} (hk : 2 ≤ k) :
    ∃ l u : ℝ, l < u ∧ Set.Ioc l u ⊆ largeDigitSet k + largeDigitSet k := by
  refine ⟨0, 1 / ((k : ℝ) - 1), ?_, interval_subset_sum hk⟩
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_pos.mpr (by linarith)

end

end GravgaardLeeLargeLuroth
end

-- ===== from lean/Conjectures/GravgaardLeeMixedLuroth.lean =====
section
/-! Gravgaard–Lee's mixed Lüroth sumset. Finite digit alphabets give compact
sets of infinite expansions. The covering argument uses a uniform contraction
after normalizing by the sum of the two cylinder scales. -/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeMixedLuroth

open GravgaardLeeLargeLuroth

noncomputable section

theorem width_le_half {d : ℕ} (hd : 2 ≤ d) : width d ≤ 1 / 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) from Nat.cast_nonneg d)
      (show 0 ≤ (d : ℝ) - 2 by linarith)]
  unfold width
  exact one_div_le_one_div_of_le (by norm_num) hden

theorem scale_le (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    (∏ j ∈ range n, width (a j)) ≤ (1 / 2 : ℝ) ^ n := by
  calc
    _ ≤ ∏ _j ∈ range n, (1 / 2 : ℝ) :=
      Finset.prod_le_prod (fun j _ => (width_pos (ha j)).le) (fun j _ => width_le_half (ha j))
    _ = _ := by simp

theorem value_truncation (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    value a = truncation a n + (∏ j ∈ range n, width (a j)) * value (fun i => a (n + i)) := by
  induction n generalizing a with
  | zero => simp [truncation]
  | succ n ih =>
    rw [value_head a ha, ih (fun i => a (i + 1)) (fun i => ha (i + 1)),
      prefix_head, prod_range_succ']
    have hshift : (fun i => a (n + i + 1)) = fun i => a (n + 1 + i) := by
      funext i
      congr 1
      omega
    rw [hshift]
    ring

theorem dist_truncation_value (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    dist (truncation a n) (value a) ≤ (1 / 2 : ℝ) ^ n := by
  have hscale : 0 ≤ ∏ j ∈ range n, width (a j) :=
    prod_nonneg fun j _ => (width_pos (ha j)).le
  have htail := value_mem (fun i => a (n + i)) (fun i => ha (n + i))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (prefix_le_value a ha n)), neg_sub]
  calc
    _ = (∏ j ∈ range n, width (a j)) * value (fun i => a (n + i)) := by
      nth_rw 1 [value_truncation a ha n]
      ring
    _ ≤ _ := (mul_le_of_le_one_right hscale htail.2).trans (scale_le a ha n)

/-- Source digit sets on a finite initial alphabet. -/
def smallDigitSet (m : ℕ) : Set ℝ :=
  {y | ∃ a : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i ≤ m) ∧ HasSum (sourceTerm a) y}

theorem mem_smallDigitSet {m : ℕ} {y : ℝ} :
    y ∈ smallDigitSet m ↔ ∃ a : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i ≤ m) ∧ value a = y := by
  constructor
  · rintro ⟨a, ha, hy⟩
    exact ⟨a, ha, (value_hasSum a fun i => (ha i).1).unique hy⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, value_hasSum a fun i => (ha i).1⟩

theorem smallDigitSet_nonempty {m : ℕ} (hm : 2 ≤ m) : (smallDigitSet m).Nonempty :=
  ⟨value (fun _ => 2), mem_smallDigitSet.mpr ⟨fun _ => 2, fun _ => ⟨le_rfl, hm⟩, rfl⟩⟩

theorem smallDigitSet_bounds {m : ℕ} {y : ℝ} (hy : y ∈ smallDigitSet m) :
    y ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨a, ha, rfl⟩ := mem_smallDigitSet.mp hy
  exact value_mem a (fun i => (ha i).1)

theorem smallDigitSet_compact {m : ℕ} (hm : 2 ≤ m) : IsCompact (smallDigitSet m) := by
  let code (a : ℕ → Fin (m - 1)) (i : ℕ) : ℕ := (a i).val + 2
  have hcode (a : ℕ → Fin (m - 1)) (i : ℕ) : 2 ≤ code a i ∧ code a i ≤ m := by
    have := (a i).isLt
    dsimp only [code]
    omega
  have hset : smallDigitSet m = Set.range (fun a => value (code a)) := by
    ext y
    rw [mem_smallDigitSet]
    constructor
    · rintro ⟨a, ha, rfl⟩
      let b (i : ℕ) : Fin (m - 1) := ⟨a i - 2, by have := ha i; omega⟩
      refine ⟨b, congrArg value ?_⟩
      funext i
      change a i - 2 + 2 = a i
      have := ha i
      omega
    · rintro ⟨a, rfl⟩
      exact ⟨code a, hcode a, rfl⟩
  rw [hset]
  apply isCompact_range
  have hcont (i : ℕ) (f : ℕ → ℝ) : Continuous (fun a : ℕ → Fin (m - 1) => f (code a i)) :=
    (continuous_of_discreteTopology (f := fun b : Fin (m - 1) => f (b.val + 2))).comp
      (continuous_apply i)
  have ht (n : ℕ) : Continuous (fun a => truncation (code a) n) := by
    unfold truncation
    apply continuous_finsetSum
    intro i _
    have hp : Continuous (fun a => ∏ j ∈ range i, width (code a j)) :=
      continuous_finsetProd _ (fun j _ => hcont j width)
    exact hp.mul (hcont i (fun d => (d : ℝ)⁻¹)) |>.congr (fun _ => by simp [div_eq_mul_inv])
  apply TendstoUniformly.continuous (p := atTop) (F := fun n a => truncation (code a) n) _ (Frequently.of_forall ht)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn a
  rw [dist_comm]
  exact (dist_truncation_value (code a) (fun i => (hcode a i).1) n).trans_lt hn

theorem prepend_smallDigitSet {m d : ℕ} (hd : 2 ≤ d ∧ d ≤ m) {y : ℝ}
    (hy : y ∈ smallDigitSet m) : 1 / (d : ℝ) + width d * y ∈ smallDigitSet m := by
  obtain ⟨a, ha, rfl⟩ := mem_smallDigitSet.mp hy
  let b : ℕ → ℕ
    | 0 => d
    | n + 1 => a n
  have hb (i : ℕ) : 2 ≤ b i ∧ b i ≤ m := by
    cases i with
    | zero => exact hd
    | succ i => exact ha i
  exact mem_smallDigitSet.mpr ⟨b, hb, by simpa only [b] using value_head b (fun i => (hb i).1)⟩

private inductive Slope
  | sixth | third | one | twoThirds | two | four | twelve

private def slope : Slope → ℝ
  | .sixth => 1 / 6
  | .third => 1 / 3
  | .one => 1
  | .twoThirds => 2 / 3
  | .two => 2
  | .four => 4
  | .twelve => 12

private theorem slope_bounds (s : Slope) : 1 / 6 ≤ slope s ∧ slope s ≤ 12 := by
  cases s <;> norm_num [slope]

private def coordinate (s : Slope) (u : ℝ) : ℝ :=
  2 / 5 + 3 * slope s / 11 + u / 64 * (1 + slope s - 2 / 5 - 3 * slope s / 11)

private def low : Slope → ℝ
  | .sixth => 3
  | .one => 7
  | _ => 1

private def high : Slope → ℝ
  | .sixth => 19
  | .twelve => 22
  | _ => 64

private def primary (s : Slope) : Set ℝ := Icc (coordinate s (low s)) (coordinate s (high s))

private def domain : Slope → Set ℝ
  | .sixth => primary .sixth ∪ Icc (coordinate .sixth 28) (coordinate .sixth 64)
  | s => primary s

private theorem primary_subset (s : Slope) : primary s ⊆ domain s := by
  cases s
  · exact Set.subset_union_left
  all_goals exact Set.Subset.rfl

private theorem domain_bounds {s : Slope} {x : ℝ} (hx : x ∈ domain s) :
    0 ≤ x ∧ x ≤ 1 + slope s := by
  cases s <;> norm_num [domain, primary, low, high, coordinate, slope] at hx ⊢
  · rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
  all_goals constructor <;> linarith [hx.1, hx.2]

private def CanMove (s : Slope) (x : ℝ) : Prop :=
  ∃ (t : Slope) (u : ℝ) (d : ℕ), u ∈ domain t ∧
    ((2 ≤ d ∧ d ≤ 3 ∧ slope t * width d = slope s ∧
        x = 1 / (d : ℝ) + width d * u) ∨
     (2 ≤ d ∧ d ≤ 4 ∧ slope t = slope s * width d ∧
        x = slope s / (d : ℝ) + u))

private theorem leftMove (s t : Slope) (d : ℕ) {x : ℝ} (hd : 2 ≤ d ∧ d ≤ 3)
    (hscale : slope t * width d = slope s)
    (hlo : 1 / (d : ℝ) + width d * coordinate t (low t) ≤ x)
    (hhi : x ≤ 1 / (d : ℝ) + width d * coordinate t (high t)) : CanMove s x := by
  have hw := width_pos hd.1
  let u := (x - 1 / (d : ℝ)) / width d
  have hu : u * width d = x - 1 / (d : ℝ) := div_mul_cancel₀ _ hw.ne'
  refine ⟨t, u, d, primary_subset t ⟨?_, ?_⟩, Or.inl ⟨hd.1, hd.2, hscale, ?_⟩⟩
  · exact (le_div_iff₀ hw).2 (by linarith [mul_comm (width d) (coordinate t (low t))])
  · exact (div_le_iff₀ hw).2 (by linarith [mul_comm (width d) (coordinate t (high t))])
  · linarith [mul_comm (width d) u]

private theorem rightMove (s t : Slope) (d : ℕ) {x : ℝ} (hd : 2 ≤ d ∧ d ≤ 4)
    (hscale : slope t = slope s * width d)
    (hlo : slope s / (d : ℝ) + coordinate t (low t) ≤ x)
    (hhi : x ≤ slope s / (d : ℝ) + coordinate t (high t)) : CanMove s x := by
  refine ⟨t, x - slope s / (d : ℝ), d, primary_subset t ⟨?_, ?_⟩,
    Or.inr ⟨hd.1, hd.2, hscale, ?_⟩⟩ <;> linarith

private theorem certificate (s : Slope) {x : ℝ} (hx : x ∈ domain s) : CanMove s x := by
  cases s
  case sixth =>
    rcases hx with h | h
    · refine leftMove .sixth .one 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [primary, low, high, coordinate, slope, width] at h ⊢
      all_goals linarith [h.1, h.2]
    · refine leftMove .sixth .third 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [low, high, coordinate, slope, width] at h ⊢
      all_goals linarith [h.1, h.2]
  case third =>
    by_cases h : x ≤ coordinate .third 26
    · refine leftMove .third .two 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .third .twoThirds 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case one =>
    by_cases h : x ≤ coordinate .one (77 / 5)
    · refine rightMove .one .sixth 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .one .two 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case twoThirds =>
    by_cases h : x ≤ coordinate .twoThirds 34
    · refine leftMove .twoThirds .four 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine rightMove .twoThirds .third 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case two =>
    by_cases h : x ≤ coordinate .two 16
    · refine leftMove .two .twelve 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .two .four 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case four =>
    by_cases h : x ≤ coordinate .four 15
    · refine rightMove .four .third 4 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · by_cases h' : x ≤ coordinate .four (55 / 2)
      · refine rightMove .four .twoThirds 3 (by decide) (by norm_num [slope, width]) ?_ ?_
        all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h h' ⊢
        all_goals linarith [hx.1, hx.2]
      · refine rightMove .four .two 2 (by decide) (by norm_num [slope, width]) ?_ ?_
        all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h' ⊢
        all_goals linarith [hx.1, hx.2]
  case twelve =>
    by_cases h : x ≤ coordinate .twelve 9
    · refine rightMove .twelve .one 4 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine rightMove .twelve .two 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]

private def target (s : Slope) : Set ℝ :=
  (fun p : ℝ × ℝ => p.1 + slope s * p.2) '' (smallDigitSet 3 ×ˢ smallDigitSet 4)

private theorem target_compact (s : Slope) : IsCompact (target s) :=
  ((smallDigitSet_compact (by decide : 2 ≤ 3)).prod (smallDigitSet_compact (by decide : 2 ≤ 4))).image
    (continuous_fst.add (continuous_const.mul continuous_snd))

private theorem target_nonempty (s : Slope) : (target s).Nonempty :=
  ((smallDigitSet_nonempty (by decide : 2 ≤ 3)).prod (smallDigitSet_nonempty (by decide : 2 ≤ 4))).image _

private theorem target_bounds {s : Slope} {y : ℝ} (hy : y ∈ target s) :
    0 ≤ y ∧ y ≤ 1 + slope s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  have hslope : 0 ≤ slope s := (by norm_num : (0 : ℝ) ≤ 1 / 6).trans (slope_bounds s).1
  have ha' := smallDigitSet_bounds ha
  have hb' := smallDigitSet_bounds hb
  exact ⟨add_nonneg ha'.1.le (mul_nonneg hslope hb'.1.le),
    add_le_add ha'.2 (mul_le_of_le_one_right hslope hb'.2)⟩

private theorem target_left {s t : Slope} {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 3)
    (hscale : slope t * width d = slope s) {y : ℝ} (hy : y ∈ target t) :
    1 / (d : ℝ) + width d * y ∈ target s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  refine ⟨⟨1 / (d : ℝ) + width d * a, b⟩, ⟨prepend_smallDigitSet hd ha, hb⟩, ?_⟩
  dsimp
  rw [← hscale]
  ring

private theorem target_right {s t : Slope} {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 4)
    (hscale : slope t = slope s * width d) {y : ℝ} (hy : y ∈ target t) :
    slope s / (d : ℝ) + y ∈ target s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  refine ⟨⟨a, 1 / (d : ℝ) + width d * b⟩, ⟨ha, prepend_smallDigitSet hd hb⟩, ?_⟩
  dsimp
  rw [hscale]
  ring

private theorem approximate (n : ℕ) (s : Slope) {x : ℝ} (hx : x ∈ domain s) :
    ∃ y ∈ target s, dist x y ≤ (1 + slope s) * (99 / 100 : ℝ) ^ n := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨y, hy⟩ := target_nonempty s
    obtain ⟨hxl, hxu⟩ := domain_bounds hx
    obtain ⟨hyl, hyu⟩ := target_bounds hy
    refine ⟨y, hy, ?_⟩
    rw [pow_zero, mul_one, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨t, u, d, hu, hm⟩ := certificate s hx
    obtain ⟨y, hy, hdist⟩ := ih t hu
    have hs := slope_bounds s
    rcases hm with ⟨hd, hd', hscale, rfl⟩ | ⟨hd, hd', hscale, rfl⟩
    · refine ⟨_, target_left ⟨hd, hd'⟩ hscale hy, ?_⟩
      have h := width_le_half hd
      have hw := (width_pos hd).le
      have hcontract : width d * (1 + slope t) ≤ (1 + slope s) * (99 / 100 : ℝ) := by
        linarith [hscale]
      have hdist' : dist (1 / (d : ℝ) + width d * u) (1 / (d : ℝ) + width d * y) =
          width d * dist u y := by
        rw [Real.dist_eq, Real.dist_eq, show
          1 / (d : ℝ) + width d * u - (1 / (d : ℝ) + width d * y) = width d * (u - y) by ring,
          abs_mul, abs_of_nonneg hw]
      rw [hdist', pow_succ]
      calc
        _ ≤ width d * ((1 + slope t) * (99 / 100 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hdist hw
        _ = (width d * (1 + slope t)) * (99 / 100 : ℝ) ^ n := by rw [mul_assoc]
        _ ≤ ((1 + slope s) * (99 / 100 : ℝ)) * (99 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcontract (by positivity)
        _ = _ := by ring
    · refine ⟨_, target_right ⟨hd, hd'⟩ hscale hy, ?_⟩
      have h := width_le_half hd
      have hcontract : 1 + slope t ≤ (1 + slope s) * (99 / 100 : ℝ) := by
        rw [hscale]
        nlinarith [mul_nonneg (show 0 ≤ slope s by linarith)
          (show 0 ≤ (1 / 2 : ℝ) - width d by linarith)]
      rw [dist_add_left, pow_succ]
      calc
        _ ≤ _ := hdist
        _ ≤ ((1 + slope s) * (99 / 100 : ℝ)) * (99 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcontract (by positivity)
        _ = _ := by ring

private theorem domain_subset_target (s : Slope) : domain s ⊆ target s := by
  intro x hx
  apply ((target_compact s).isClosed.mem_iff_infDist_zero (target_nonempty s)).2
  apply le_antisymm _ Metric.infDist_nonneg
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by norm_num : (99 / 100 : ℝ) < 1)).const_mul (1 + slope s)
  rw [mul_zero] at hlim
  refine ge_of_tendsto' hlim (fun n => ?_)
  obtain ⟨y, hy, hd⟩ := approximate n s hx
  exact (Metric.infDist_le_dist_of_mem hy).trans hd

/-- Full interval certified in the written proof. -/
theorem interval_subset_sum :
    Icc (2879 / 3520 : ℝ) 2 ⊆ smallDigitSet 3 + smallDigitSet 4 := by
  intro x hx
  have hsource : x ∈ domain .one := by
    norm_num [domain, primary, low, high, coordinate, slope] at hx ⊢
    exact hx
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, heq⟩ := domain_subset_target .one hsource
  exact ⟨a, ha, b, hb, by simpa [slope] using heq⟩

/-- Gravgaard–Lee, Conjecture 2.2, for every real residue modulo one. -/
theorem conjecture_2_2 (x : ℝ) :
    ∃ y ∈ smallDigitSet 3 + smallDigitSet 4, ∃ n : ℤ, x = y + n := by
  refine ⟨x - (⌊x⌋ : ℤ) + 1, interval_subset_sum ?_, ⌊x⌋ - 1, ?_⟩
  · exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  · push_cast
    ring

end

end GravgaardLeeMixedLuroth
end

-- ===== from lean/Conjectures/GravgaardLeeUpperLowerBasic.lean =====
section
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Basic source-matched geometry for Conjecture 2.6 in Gravgaard–Lee,
*Decomposition of real numbers into sums of Lüroth sets*, arXiv:2506.12513v2.
The argument being formalized is the existing repository proof in
`results/gravgaard-lee-upper-lower-luroth/DIRECT-REFINEMENT.md`.

This module reuses the actual infinite Lüroth series and its positive-tail
semantics. Its statements are supporting lemmas, not the complete sumset theorem.
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

/-- Value of the constant digit `k` string. -/
def endpoint (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)

/-- The increasing affine inverse of the source Lüroth map on digit `d`. -/
def branch (d : ℕ) (t : ℝ) : ℝ := 1 / (d : ℝ) + width d * t

theorem endpoint_den_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (k : ℝ) * ((k : ℝ) - 1) - 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
    (show 0 ≤ (k : ℝ) - 1 by linarith)]

theorem endpoint_pos {k : ℕ} (hk : 2 ≤ k) : 0 < endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by linarith) (endpoint_den_pos hk)

theorem endpoint_le_one {k : ℕ} (hk : 2 ≤ k) : endpoint k ≤ 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ (endpoint_den_pos hk)).2
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
    (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)]

theorem endpoint_le_two_fifths {k : ℕ} (hk : 3 ≤ k) : endpoint k ≤ 2 / 5 := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ (endpoint_den_pos (by omega))).2
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 3 by linarith)
    (show 0 ≤ 2 * (k : ℝ) - 1 by linarith)]

theorem endpoint_lt_one {k : ℕ} (hk : 3 ≤ k) : endpoint k < 1 :=
  (endpoint_le_two_fifths hk).trans_lt (by norm_num)

theorem one_div_lt_endpoint {k : ℕ} (hk : 2 ≤ k) : 1 / (k : ℝ) < endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_lt_div_iff₀ (by linarith) (endpoint_den_pos hk)).2
  nlinarith

theorem endpoint_fixed {k : ℕ} (hk : 2 ≤ k) : branch k (endpoint k) = endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hden := (endpoint_den_pos hk).ne'
  unfold branch endpoint width
  field_simp
  ring

theorem branch_mono {d : ℕ} (hd : 2 ≤ d) : Monotone (branch d) := by
  intro x y hxy
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (width_pos hd).le)

theorem width_antitone {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e) : width e ≤ width d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdeR : (d : ℝ) ≤ e := by exact_mod_cast hde
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith [mul_nonneg (show 0 ≤ (e : ℝ) - d by linarith)
      (show 0 ≤ (e : ℝ) + d - 1 by linarith)]

theorem branch_antitone_digit {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e)
    {t : ℝ} (ht : 0 ≤ t) : branch e t ≤ branch d t := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdeR : (d : ℝ) ≤ e := by exact_mod_cast hde
  exact add_le_add (one_div_le_one_div_of_le (by linarith) hdeR)
    (mul_le_mul_of_nonneg_right (width_antitone hd hde) ht)

theorem truncation_antitone_digits (d e : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hde : ∀ i, d i ≤ e i) (n : ℕ) :
    truncation e n ≤ truncation d n := by
  induction n generalizing d e with
  | zero => simp [truncation]
  | succ n ih =>
    rw [prefix_head, prefix_head]
    change branch (e 0) (truncation (fun i => e (i + 1)) n) ≤
      branch (d 0) (truncation (fun i => d (i + 1)) n)
    apply (branch_antitone_digit (hd 0) (hde 0)
      (prefix_mem (fun i => e (i + 1)) (fun i => (hd (i + 1)).trans (hde (i + 1))) n).1).trans
    exact branch_mono (hd 0) (ih _ _ (fun i => hd (i + 1)) (fun i => hde (i + 1)))

theorem value_antitone_digits (d e : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hde : ∀ i, d i ≤ e i) : value e ≤ value d := by
  apply ciSup_le
  intro n
  exact (truncation_antitone_digits d e hd hde n).trans (prefix_le_value d hd n)

theorem value_const {k : ℕ} (hk : 2 ≤ k) : value (fun _ => k) = endpoint k := by
  have he := value_head (fun _ => k) (fun _ => hk)
  have hf := endpoint_fixed hk
  change value (fun _ => k) = branch k (value (fun _ => k)) at he
  have hw := width_le_half hk
  unfold branch at he hf
  nlinarith

theorem endpoint_antitone {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e) :
    endpoint e ≤ endpoint d := by
  rw [← value_const hd, ← value_const (hd.trans hde)]
  exact value_antitone_digits (fun _ => d) (fun _ => e) (fun _ => hd) (fun _ => hde)

theorem endpoint_lt_top {k : ℕ} (hk : 3 ≤ k) :
    endpoint k < 1 / ((k : ℝ) - 1) := by
  rw [← digitTop (show 2 ≤ k by omega)]
  calc
    endpoint k = branch k (endpoint k) := (endpoint_fixed (by omega)).symm
    _ < 1 / (k : ℝ) + width k * 1 := by
      have hmul := mul_lt_mul_of_pos_left (endpoint_lt_one hk)
        (width_pos (d := k) (by omega))
      dsimp [branch]
      linarith
    _ = _ := by rw [mul_one]

theorem endpoint_lt_one_div {k p : ℕ} (hp : 2 ≤ p) (hpk : p < k) :
    endpoint k < 1 / (p : ℝ) := by
  have htop := endpoint_lt_top (show 3 ≤ p + 1 by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htop
  exact (endpoint_antitone (by omega : 2 ≤ p + 1) (by omega : p + 1 ≤ k)).trans_lt htop

theorem consecutive_width_bound {e : ℕ} (he : 3 ≤ e) : width e ≤ 2 * width (e + 1) := by
  have h : (3 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
  have hep : (e : ℝ) + 1 ≠ 0 := by linarith
  unfold width
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < e) (by linarith : (0 : ℝ) < (e : ℝ) - 1))).2
  field_simp
  nlinarith

/-- The first-side gap is at most twice the left remaining hull.
This is uniform in both digit thresholds, including the equality case `k=3,p=2`. -/
theorem upper_gap_le_two_left {k p : ℕ} (hp : 2 ≤ p) (hpk : p < k) :
    endpoint k * width p ≤ 2 * (1 / (p : ℝ) - endpoint k) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hbound := endpoint_antitone (by omega : 2 ≤ p + 1) (by omega : p + 1 ≤ k)
  suffices hb : endpoint (p + 1) * width p ≤ 2 * (1 / (p : ℝ) - endpoint (p + 1)) by
    calc
      _ ≤ endpoint (p + 1) * width p := mul_le_mul_of_nonneg_right hbound (width_pos hp).le
      _ ≤ _ := hb
      _ ≤ _ := by linarith
  have hden : (0 : ℝ) < ((p : ℝ) + 1) * p - 1 := by nlinarith
  have hc : (p : ℝ) * (1 + 2 * p * (p - 1)) ≤
      2 * (p - 1) * ((p + 1) * p - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith)
      (show 0 ≤ 2 * (p : ℝ) - 1 by linarith)]
  have ha : endpoint (p + 1) * (1 + 2 * (p : ℝ) * (p - 1)) ≤ 2 * (p - 1) := by
    unfold endpoint
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).2 hc
  unfold width
  rw [mul_one_div]
  apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < p)
    (by linarith : (0 : ℝ) < (p : ℝ) - 1))).2
  calc
    endpoint (p + 1) ≤ 2 * ((p : ℝ) - 1) - 2 * endpoint (p + 1) * p * (p - 1) := by
      nlinarith
    _ = (2 * (1 / (p : ℝ) - endpoint (p + 1))) * ((p : ℝ) * (p - 1)) := by
      field_simp

theorem mem_largeDigitSet {k : ℕ} (hk : 2 ≤ k) {y : ℝ} :
    y ∈ largeDigitSet k ↔ ∃ d : ℕ → ℕ, (∀ i, k ≤ d i) ∧ value d = y := by
  constructor
  · rintro ⟨d, hd, hy⟩
    exact ⟨d, hd, (value_hasSum d fun i => hk.trans (hd i)).unique hy⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, value_hasSum d fun i => hk.trans (hd i)⟩

theorem smallDigitSet_endpoint_bounds {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ smallDigitSet k) : x ∈ Icc (endpoint k) 1 := by
  obtain ⟨d, hd, rfl⟩ := mem_smallDigitSet.mp hx
  constructor
  · rw [← value_const hk]
    exact value_antitone_digits d (fun _ => k) (fun i => (hd i).1) (fun i => (hd i).2)
  · exact (value_mem d fun i => (hd i).1).2

theorem largeDigitSet_endpoint_bounds {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ largeDigitSet k) : y ∈ Ioc (0 : ℝ) (endpoint k) := by
  obtain ⟨d, hd, rfl⟩ := (mem_largeDigitSet hk).mp hy
  constructor
  · exact (value_mem d fun i => hk.trans (hd i)).1
  · rw [← value_const hk]
    exact value_antitone_digits (fun _ => k) d (fun _ => hk) hd

theorem endpoint_mem_small {k : ℕ} (hk : 2 ≤ k) : endpoint k ∈ smallDigitSet k :=
  mem_smallDigitSet.mpr ⟨fun _ => k, fun _ => ⟨hk, le_rfl⟩, value_const hk⟩

theorem endpoint_mem_large {k : ℕ} (hk : 2 ≤ k) : endpoint k ∈ largeDigitSet k :=
  (mem_largeDigitSet hk).mpr ⟨fun _ => k, fun _ => le_rfl, value_const hk⟩

/-- The exact upper inclusion retains the excluded zero tail. -/
theorem sum_subset_target {k : ℕ} (hk : 2 ≤ k) :
    smallDigitSet k + largeDigitSet k ⊆ Ioc (endpoint k) (1 + endpoint k) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  have ha := smallDigitSet_endpoint_bounds hk hx
  have hb := largeDigitSet_endpoint_bounds hk hy
  exact ⟨by linarith [ha.1, hb.1], add_le_add ha.2 hb.2⟩

end
end GravgaardLeeUpperLower
end

-- ===== from lean/Conjectures/GravgaardLeeDiameterDigits.lean =====
section
/-!
# Infinite and terminating large-digit Lüroth expansions
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeDiameter

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeUpperLower

noncomputable section

abbrev closedDigits (k : ℕ) : Set ℝ := closure (largeDigitSet k)

theorem closedDigits_bounds {k : ℕ} (hk : 2 ≤ k) :
    closedDigits k ⊆ Icc 0 (endpoint k) :=
  closure_minimal (fun _ hx => ⟨(largeDigitSet_endpoint_bounds hk hx).1.le,
    (largeDigitSet_endpoint_bounds hk hx).2⟩) isClosed_Icc

theorem closedDigits_compact {k : ℕ} (hk : 2 ≤ k) : IsCompact (closedDigits k) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closedDigits_bounds hk)

theorem prepend_large {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) {y : ℝ}
    (hy : y ∈ largeDigitSet k) : branch d y ∈ largeDigitSet k := by
  obtain ⟨a, ha, rfl⟩ := (mem_largeDigitSet hk).mp hy
  let digits : ℕ → ℕ := Nat.rec d (fun i _ => a i)
  have hdigit (i : ℕ) : k ≤ digits i := by
    cases i with
    | zero => exact hd
    | succ i => exact ha i
  exact (mem_largeDigitSet hk).mpr ⟨digits, hdigit, value_head digits (fun i => hk.trans (hdigit i))⟩

theorem prepend_closed {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) {y : ℝ}
    (hy : y ∈ closedDigits k) : branch d y ∈ closedDigits k := by
  have hcont : Continuous (branch d) := by unfold branch; fun_prop
  exact closure_mono (show branch d '' largeDigitSet k ⊆ largeDigitSet k from
    fun _ hz => by
      obtain ⟨z, hz, rfl⟩ := hz
      exact prepend_large hk hd hz)
    (image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩)

theorem zero_mem_closed {k : ℕ} (hk : 2 ≤ k) : 0 ∈ closedDigits k := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k : ℝ) (1 / ε + 1))
  have hk' : k ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hn' : (1 / ε + 1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  let y := branch n (endpoint k)
  have hy := prepend_large hk hk' (endpoint_mem_large hk)
  refine ⟨y, hy, ?_⟩
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_pos (largeDigitSet_endpoint_bounds hk hy).1]
  have htop : y ≤ 1 / ((n : ℝ) - 1) := by
    have h := branch_mono (hk.trans hk') (endpoint_le_one hk)
    rwa [show branch n 1 = 1 / ((n : ℝ) - 1) by simpa [branch] using digitTop (hk.trans hk')] at h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hk'
  exact htop.trans_lt ((div_lt_iff₀ (by linarith)).mpr (by
    have := (div_lt_iff₀ hε).mp (show 1 / ε < (n : ℝ) - 1 by linarith)
    linarith))

theorem largeDigitSet_head {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ largeDigitSet k) :
    ∃ d ≥ k, ∃ z ∈ largeDigitSet k, y = branch d z := by
  obtain ⟨a, ha, rfl⟩ := (mem_largeDigitSet hk).mp hy
  exact ⟨a 0, ha 0, value (fun i => a (i + 1)),
    (mem_largeDigitSet hk).mpr ⟨_, fun i => ha (i + 1), rfl⟩,
    value_head a (fun i => hk.trans (ha i))⟩

theorem branch_le_digitTop {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    branch d (endpoint k) ≤ 1 / ((d : ℝ) - 1) := by
  have h := branch_mono hd (endpoint_le_one hk)
  rwa [show branch d 1 = 1 / ((d : ℝ) - 1) by simpa [branch] using digitTop hd] at h

/-- A positive limit of allowed expansions still has a finite first digit. -/
theorem closedDigits_head {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ closedDigits k)
    (hpos : 0 < y) : ∃ d ≥ k, ∃ z ∈ closedDigits k, y = branch d z := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y / 2) + 1)
  let C := ⋃ d ∈ ((range (N + 1)).filter (fun d => k ≤ d)), branch d '' closedDigits k
  have hclosed : IsClosed C := by
    apply isClosed_biUnion_finset
    intro d _
    exact ((closedDigits_compact hk).image (by unfold branch; fun_prop)).isClosed
  have hm : y ∈ closure C := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hy (min ε (y / 2))
      (lt_min hε (by positivity))
    have hyz : y / 2 < z := by
      have h := hd.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at h
      linarith
    obtain ⟨d, hdk, t, ht, rfl⟩ := largeDigitSet_head hk hz
    have ht' := (largeDigitSet_endpoint_bounds hk ht).2
    have htop := (branch_mono (hk.trans hdk) ht').trans (branch_le_digitTop hk (hk.trans hdk))
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hk.trans hdk
    have hdN : (d : ℝ) < N := by
      have hh := (lt_div_iff₀ (show 0 < (d : ℝ) - 1 by linarith)).mp (hyz.trans_le htop)
      have hd' : (d : ℝ) - 1 < 1 / (y / 2) :=
        (lt_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hh)
      linarith
    have hdN' : d < N := by exact_mod_cast hdN
    exact ⟨_, mem_iUnion₂.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), hdk⟩, t, subset_closure ht, rfl⟩,
      hd.trans_le (min_le_left _ _)⟩
  rw [hclosed.closure_eq] at hm
  obtain ⟨d, hd, z, hz, rfl⟩ := mem_iUnion₂.mp hm
  exact ⟨d, (mem_filter.mp hd).2, z, hz, rfl⟩

/-- A bounded infinite recursion through the affine digit maps gives the
series value of its digit string. -/
theorem value_of_tail_recursion (a : ℕ → ℕ) (t : ℕ → ℝ) (ha : ∀ n, 2 ≤ a n)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (hrec : ∀ n, t n = branch (a n) (t (n + 1))) :
    value a = t 0 := by
  have hp (n : ℕ) : truncation a n + (∏ j ∈ range n, width (a j)) * t n = t 0 := by
    induction n with
    | zero => simp [truncation]
    | succ n ih =>
      rw [prefix_succ, prod_range_succ, ← ih]
      rw [hrec n, branch]
      ring
  have hsmall : Tendsto (fun n => (∏ j ∈ range n, width (a j)) * t n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    · exact fun n => mul_nonneg (prod_nonneg fun j _ => (width_pos (ha j)).le) (ht n).1
    · exact fun n => (mul_le_of_le_one_right
        (prod_nonneg fun j _ => (width_pos (ha j)).le) (ht n).2).trans (scale_le a ha n)
  have hlim := (tendsto_prefix a ha).add hsmall
  simp only [add_zero] at hlim
  rw [show (fun n => truncation a n + (∏ j ∈ range n, width (a j)) * t n) =
      fun _ => t 0 from funext hp] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem large_of_tail_choices {k : ℕ} (hk : 2 ≤ k) {G : Set ℝ} (hG : G ⊆ Icc 0 1)
    (hnext : ∀ y ∈ G, ∃ d ≥ k, ∃ z ∈ G, y = branch d z) : G ⊆ largeDigitSet k := by
  intro y hy
  choose d hd z hz heq using fun y : G => hnext y y.prop
  let next (x : G) : G := ⟨z x, hz x⟩
  let states (n : ℕ) : G := next^[n] ⟨y, hy⟩
  let a (n : ℕ) := d (states n)
  let t (n : ℕ) : ℝ := states n
  have ht (n : ℕ) : t n = branch (a n) (t (n + 1)) := by
    simpa only [t, a, states, Function.iterate_succ_apply'] using heq (states n)
  exact (mem_largeDigitSet hk).mpr
    ⟨a, fun n => hd (states n), value_of_tail_recursion a t (fun n => hk.trans (hd (states n)))
      (fun n => hG (states n).prop) ht⟩

/-- Every positive point in the unit interval has an infinite expansion
when all digits at least two are permitted. -/
theorem largeDigitSet_two : largeDigitSet 2 = Ioc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · intro y hy
    have h := largeDigitSet_endpoint_bounds (by decide : 2 ≤ 2) hy
    norm_num [endpoint] at h ⊢
    exact h
  · apply large_of_tail_choices (by decide : 2 ≤ 2)
      (fun _ hy => ⟨hy.1.le, hy.2⟩)
    intro y hy
    let d := ⌊1 / y⌋₊ + 1
    have hratio : 1 ≤ 1 / y := (le_div_iff₀ hy.1).mpr (by simpa using hy.2)
    have hd : 2 ≤ d := by
      have hf : 1 ≤ ⌊1 / y⌋₊ := Nat.le_floor (by simpa using hratio)
      dsimp [d]
      omega
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlo : 1 / (d : ℝ) < y := by
      apply (div_lt_iff₀ (by linarith)).mpr
      have h := (div_lt_iff₀ hy.1).mp (Nat.lt_floor_add_one (1 / y))
      simpa [d, mul_comm] using h
    have hhi : y ≤ 1 / ((d : ℝ) - 1) := by
      apply (le_div_iff₀ (by linarith)).mpr
      have h := (le_div_iff₀ hy.1).mp (Nat.floor_le (show 0 ≤ 1 / y by positivity))
      simpa [d, mul_comm] using h
    let z := (y - 1 / (d : ℝ)) / width d
    have hwidth := width_pos hd
    refine ⟨d, hd, z, ⟨div_pos (sub_pos.mpr hlo) hwidth, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hwidth).mpr
      rw [one_mul]
      rw [← digitTop hd] at hhi
      linarith
    · unfold branch z
      field_simp [hwidth.ne']
      ring

end

end GravgaardLeeDiameter
end

-- ===== from lean/Conjectures/GravgaardLeeDiameterCover.lean =====
section
/-!
# Covering the closed sum by simultaneous cylinder refinement

Splitting a coordinate of largest scale-weighted digit width preserves the
target interval. The threshold on the sum of the original diameters supplies
the overlap, regardless of the separation of the digit bounds.
-/

open Finset Set
open scoped Pointwise

namespace GravgaardLeeDiameter

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeUpperLower

noncomputable section

private structure Node (k : ℕ) where
  lo : ℝ
  scale : ℝ
  digit : ℕ
  scale_pos : 0 < scale
  scale_le : scale ≤ 1
  digit_ge : k ≤ digit
  closed : ∀ y ∈ closedDigits k, lo + scale * y ∈ closedDigits k

namespace Node

variable {k : ℕ}

private def len (s : Node k) : ℝ := s.scale * branch s.digit (endpoint k)
private def hi (s : Node k) : ℝ := s.lo + s.len
private def rate (s : Node k) : ℝ := s.scale * width s.digit

private def root (k : ℕ) : Node k := ⟨0, 1, k, by norm_num, le_rfl, le_rfl, by simp⟩

private def left (s : Node k) : Node k :=
  ⟨s.lo, s.scale, s.digit + 1, s.scale_pos, s.scale_le, s.digit_ge.trans (Nat.le_succ _), s.closed⟩

private def right (s : Node k) (hk : 2 ≤ k) : Node k where
  lo := s.lo + s.scale / s.digit
  scale := s.rate
  digit := k
  scale_pos := mul_pos s.scale_pos (width_pos (hk.trans s.digit_ge))
  scale_le := (mul_le_of_le_one_right s.scale_pos.le
    ((width_le_half (hk.trans s.digit_ge)).trans (by norm_num))).trans s.scale_le
  digit_ge := le_rfl
  closed := by
    intro y hy
    convert s.closed (branch s.digit y) (prepend_closed hk s.digit_ge hy) using 1
    simp only [branch, rate]
    ring

private theorem len_nonneg (s : Node k) (hk : 2 ≤ k) : 0 ≤ s.len := by
  have hd := hk.trans s.digit_ge
  have hwidth := width_pos hd
  have ha := endpoint_pos hk
  have hdc : (2 : ℝ) ≤ s.digit := by exact_mod_cast hd
  unfold len branch
  exact mul_nonneg s.scale_pos.le (add_nonneg (by positivity) (mul_nonneg hwidth.le ha.le))

private theorem hi_mem (s : Node k) (hk : 2 ≤ k) : s.hi ∈ closedDigits k :=
  s.closed _ (prepend_closed hk s.digit_ge (subset_closure (endpoint_mem_large hk)))

private theorem left_rate (s : Node k) (hk : 2 ≤ k) : s.left.rate ≤ s.rate :=
  mul_le_mul_of_nonneg_left (width_antitone (hk.trans s.digit_ge) (Nat.le_succ s.digit)) s.scale_pos.le

private theorem right_rate (s : Node k) (hk : 2 ≤ k) : (s.right hk).rate ≤ s.rate :=
  mul_le_of_le_one_right (mul_pos s.scale_pos (width_pos (hk.trans s.digit_ge))).le
    ((width_le_half hk).trans (by norm_num))

private theorem right_hi (s : Node k) (hk : 2 ≤ k) : (s.right hk).hi = s.hi := by
  simp only [hi, len, right, rate]
  rw [endpoint_fixed hk]
  unfold branch
  ring

private theorem right_len (s : Node k) (hk : 2 ≤ k) :
    (s.right hk).len = endpoint k * s.rate := by
  simp only [len, right, endpoint_fixed hk]
  ring

private theorem left_len (s : Node k) (hk : 2 ≤ k) :
    endpoint k * s.rate ≤ s.left.len := by
  have hd := hk.trans s.digit_ge
  have hdR : (2 : ℝ) ≤ s.digit := by exact_mod_cast hd
  have hwidth : width s.digit ≤ 1 / (s.digit : ℝ) := by
    unfold width
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (s.digit : ℝ) by positivity)
      (show 0 ≤ (s.digit : ℝ) - 2 by linarith)]
  have htop : branch (s.digit + 1) 1 = 1 / (s.digit : ℝ) := by
    simpa [branch] using (digitTop (d := s.digit + 1) (by omega))
  have hlow : endpoint k * branch (s.digit + 1) 1 ≤ branch (s.digit + 1) (endpoint k) := by
    have h := endpoint_le_one hk
    have hd' : 0 < (s.digit : ℝ) + 1 := by linarith
    simp only [branch, mul_one, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 / ((s.digit : ℝ) + 1) by positivity)]
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hwidth (endpoint_pos hk).le).trans (htop ▸ hlow)) s.scale_pos.le
  simpa only [len, left, rate, mul_left_comm] using h

private theorem gap_eq (s : Node k) (hk : 2 ≤ k) :
    (s.right hk).lo - s.left.hi = s.scale * ((1 - endpoint k) * width (s.digit + 1)) := by
  have h := digitTop (d := s.digit + 1) (by have := hk.trans s.digit_ge; omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  simp only [right, left, hi, len, branch, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_one_div]
  linear_combination -s.scale * h

private theorem gap_nonneg (s : Node k) (hk : 2 ≤ k) :
    0 ≤ (s.right hk).lo - s.left.hi := by
  rw [gap_eq s hk]
  exact mul_nonneg s.scale_pos.le (mul_nonneg (sub_nonneg.mpr (endpoint_le_one hk))
    (width_pos (by have := hk.trans s.digit_ge; omega)).le)

private theorem gap_le (s : Node k) (hk : 2 ≤ k) :
    (s.right hk).lo - s.left.hi ≤ (1 - endpoint k) * s.rate := by
  rw [gap_eq s hk, rate]
  calc
    _ ≤ s.scale * ((1 - endpoint k) * width s.digit) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (width_antitone (hk.trans s.digit_ge) (Nat.le_succ s.digit))
          (sub_nonneg.mpr (endpoint_le_one hk))) s.scale_pos.le
    _ = _ := by ring

private theorem len_add (s : Node k) (hk : 2 ≤ k) :
    s.left.len + (s.right hk).len ≤ s.len := by
  have h := gap_nonneg s hk
  have h' := right_hi s hk
  change s.lo + s.scale / (s.digit : ℝ) - (s.lo + s.left.len) ≥ 0 at h
  change (s.lo + s.scale / (s.digit : ℝ)) + (s.right hk).len = s.lo + s.len at h'
  linarith

private theorem len_sq_le (s : Node k) (hk : 2 ≤ k) : s.len ^ 2 ≤ 2 * s.rate := by
  have hd := hk.trans s.digit_ge
  have hdR : (2 : ℝ) ≤ s.digit := by exact_mod_cast hd
  have hd₀ : 0 < (s.digit : ℝ) - 1 := by linarith
  have h := mul_le_mul_of_nonneg_left (branch_le_digitTop hk hd) s.scale_pos.le
  calc
    s.len ^ 2 ≤ (s.scale * (1 / ((s.digit : ℝ) - 1))) ^ 2 :=
      pow_le_pow_left₀ (s.len_nonneg hk) h _
    _ ≤ 2 * s.rate := by
      unfold rate width
      have hscale : s.scale * s.scale ≤ s.scale := mul_le_of_le_one_right s.scale_pos.le s.scale_le
      have hmul : s.scale * (s.scale * (s.digit : ℝ)) ≤
          s.scale * (2 * ((s.digit : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ s.scale_pos.le
        have := mul_le_of_le_one_left (show (0 : ℝ) ≤ s.digit by positivity) s.scale_le
        linarith
      field_simp [show (0 : ℝ) < s.digit by linarith, hd₀]
      nlinarith [mul_le_mul_of_nonneg_right hmul hd₀.le]

end Node

private def total {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (f : ∀ i, Node (k i) → ℝ) (s : ∀ i, Node (k i)) : ℝ :=
  ∑ i, f i (s i)

private theorem total_update {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (f : ∀ i, Node (k i) → ℝ) (s : ∀ i, Node (k i)) (j : ι) (u : Node (k j)) :
    total f (Function.update s j u) = f j u + ∑ i ∈ univ.erase j, f i (s i) := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ j), Function.update_self, add_comm]
  congr 1
  exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

private def Admissible {ι : Type*} [Fintype ι] (k : ι → ℕ) (x : ℝ)
    (s : ∀ i, Node (k i)) : Prop :=
  x ∈ Icc (total (fun _ t => t.lo) s) (total (fun _ t => t.hi) s) ∧
    ∀ i j, endpoint (k i) * (s j).rate ≤ (s i).len

private theorem root_admissible {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 2 ≤ k i) {x : ℝ} (hx : x ∈ Icc 0 (∑ i, endpoint (k i))) :
    Admissible k x (fun i => Node.root (k i)) := by
  refine ⟨by simpa [total, Node.root, Node.hi, Node.len, endpoint_fixed (hk _)] using hx, ?_⟩
  intro i j
  have hw := (width_le_half (hk j)).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  simpa [Node.root, Node.rate, Node.len, endpoint_fixed (hk i)] using
    mul_le_of_le_one_right (endpoint_pos (hk i)).le hw

private theorem refine_node {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hdiam : 1 ≤ ∑ i, endpoint (k i)) {x : ℝ} {s : ∀ i, Node (k i)}
    (hs : Admissible k x s) (j : ι) (hmax : ∀ i, (s i).rate ≤ (s j).rate) :
    ∃ t : ∀ i, Node (k i), Admissible k x t ∧
      total (fun _ t => t.len) t + endpoint (k j) * (s j).rate ≤ total (fun _ t => t.len) s := by
  classical
  let L := (s j).left
  let R := (s j).right (hk j)
  let lo := ∑ i ∈ univ.erase j, (s i).lo
  let hi := ∑ i ∈ univ.erase j, (s i).hi
  have hj := Finset.mem_univ j
  have hslo : (s j).lo + lo ≤ x := by
    have he := sum_erase_add univ (fun i => (s i).lo) hj
    have hh := hs.1.1
    unfold total at hh
    dsimp [lo]
    linarith
  have hshi : x ≤ (s j).hi + hi := by
    have he := sum_erase_add univ (fun i => (s i).hi) hj
    have hh := hs.1.2
    unfold total at hh
    dsimp [hi]
    linarith
  have hgap : R.lo + lo ≤ L.hi + hi := by
    have hother := Finset.sum_le_sum (s := univ.erase j) (fun i _ => hs.2 i j)
    rw [← Finset.sum_mul] at hother
    have hweights := sum_erase_add univ (fun i => endpoint (k i)) hj
    have hw : 1 - endpoint (k j) ≤ ∑ i ∈ univ.erase j, endpoint (k i) := by linarith
    have hscale : 0 ≤ (s j).rate := mul_nonneg (s j).scale_pos.le
      (width_pos ((hk j).trans (s j).digit_ge)).le
    have hb := (mul_le_mul_of_nonneg_right hw hscale).trans hother
    have hsums : (∑ i ∈ univ.erase j, (s i).len) = hi - lo := by
      simp only [hi, lo, Node.hi, Finset.sum_add_distrib]
      ring
    rw [hsums] at hb
    have hg := (s j).gap_le (hk j)
    change R.lo - L.hi ≤ _ at hg
    linarith
  have hlower : endpoint (k j) * (s j).rate ≤ L.len := (s j).left_len (hk j)
  have hleft : L.rate ≤ (s j).rate := (s j).left_rate (hk j)
  have hright : R.rate ≤ (s j).rate := (s j).right_rate (hk j)
  have hlen : L.len + R.len ≤ (s j).len := (s j).len_add (hk j)
  have hRlen : R.len = endpoint (k j) * (s j).rate := (s j).right_len (hk j)
  have update_ok (u : Node (k j)) (hu : x ∈ Icc (u.lo + lo) (u.hi + hi))
      (hur : u.rate ≤ (s j).rate) (hul : endpoint (k j) * (s j).rate ≤ u.len)
      (hdec : u.len + endpoint (k j) * (s j).rate ≤ (s j).len) :
      ∃ t : ∀ i, Node (k i), Admissible k x t ∧
        total (fun _ t => t.len) t + endpoint (k j) * (s j).rate ≤ total (fun _ t => t.len) s := by
    let t := Function.update s j u
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · simpa only [t, total_update] using hu
    · have hnew (i : ι) : (t i).rate ≤ (s i).rate := by
        by_cases hi : i = j
        · subst i
          simpa only [t, Function.update_self] using hur
        · simp only [t, Function.update_of_ne hi, le_refl]
      intro i q
      by_cases hi : i = j
      · subst i
        rw [show t j = u from Function.update_self _ _ _]
        exact (mul_le_mul_of_nonneg_left ((hnew q).trans (hmax q)) (endpoint_pos (hk j)).le).trans hul
      · rw [show t i = s i from Function.update_of_ne hi _ _]
        exact (mul_le_mul_of_nonneg_left (hnew q) (endpoint_pos (hk i)).le).trans (hs.2 i q)
    · rw [total_update]
      have he := sum_erase_add univ (fun i => (s i).len) hj
      unfold total
      linarith
  by_cases hxL : x ≤ L.hi + hi
  · exact update_ok L ⟨hslo, hxL⟩ hleft hlower (by linarith)
  · have hh : R.hi = (s j).hi := (s j).right_hi (hk j)
    exact update_ok R ⟨by linarith, by rwa [hh]⟩ hright hRlen.ge (by linarith)

private theorem exists_small_rates {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hdiam : 1 ≤ ∑ i, endpoint (k i)) {x : ℝ}
    (hx : x ∈ Icc 0 (∑ i, endpoint (k i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ∀ i, Node (k i), Admissible k x s ∧ ∀ i, (s i).rate ≤ ε := by
  classical
  let W := {w : ℝ | ∃ s : ∀ i, Node (k i),
    Admissible k x s ∧ total (fun _ t => t.len) s = w}
  have hW : W.Nonempty := ⟨_, _, root_admissible hk hx, rfl⟩
  have hlower : BddBelow W := ⟨0, by
    rintro w ⟨s, _, rfl⟩
    exact sum_nonneg fun i _ => (s i).len_nonneg (hk i)⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image univ (fun i => endpoint (k i)) univ_nonempty
  let δ := endpoint (k i₀) * ε
  have hδ : 0 < δ := mul_pos (endpoint_pos (hk i₀)) hε
  obtain ⟨_, ⟨s, hs, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hW
    (show sInf W < sInf W + δ by linarith)
  refine ⟨s, hs, fun i => ?_⟩
  by_contra! hi
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ (fun i => (s i).rate) univ_nonempty
  obtain ⟨t, ht, hdec⟩ := refine_node hk hdiam hs j (fun u => hj u (mem_univ _))
  have hδ' : δ ≤ endpoint (k j) * (s j).rate :=
    mul_le_mul (hmin j (mem_univ _)) ((hi.trans_le (hj i (mem_univ _))).le)
      hε.le (endpoint_pos (hk j)).le
  have hbest := csInf_le hlower (show total (fun _ t => t.len) t ∈ W from ⟨t, ht, rfl⟩)
  linarith

/-- The sum set consists of the sums of tuples of actual summand values. -/
def sumSet {ι : Type*} [Fintype ι] (sets : ι → Set ℝ) : Set ℝ :=
  (fun y : ι → ℝ => ∑ i, y i) '' {y | ∀ i, y i ∈ sets i}

theorem closed_sum_compact {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i) :
    IsCompact (sumSet fun i => closedDigits (k i)) :=
  (isCompact_pi_infinite fun i => closedDigits_compact (hk i)).image
    (continuous_finsetSum _ fun i _ => continuous_apply i)

/-- The compact hull is covered, including at equality of the total diameter. -/
theorem closed_sum_eq {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hdiam : 1 ≤ ∑ i, endpoint (k i)) :
    (sumSet fun i => closedDigits (k i)) = Icc 0 (∑ i, endpoint (k i)) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨sum_nonneg (fun i _ => (closedDigits_bounds (hk i) (hy i)).1),
      sum_le_sum (fun i _ => (closedDigits_bounds (hk i) (hy i)).2)⟩
  · intro x hx
    have : Nonempty ι := by
      by_contra! h
      norm_num at hdiam
    rw [← (closed_sum_compact hk).isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := ε / ((Fintype.card ι : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨s, hs, hsmall⟩ := exists_small_rates hk hdiam hx
      (show 0 < δ ^ 2 / 4 by positivity)
    let y (i : ι) := (s i).hi
    refine ⟨∑ i, y i, ⟨y, fun i => (s i).hi_mem (hk i), rfl⟩, ?_⟩
    have hlen (i : ι) : (s i).len ≤ δ := by
      have h := (s i).len_sq_le (hk i)
      have h' := hsmall i
      by_contra! hcontra
      nlinarith [sq_nonneg ((s i).len - δ), mul_pos hδ (sub_pos.mpr hcontra)]
    have hsum : (∑ i, (s i).len) ≤ (Fintype.card ι : ℝ) * δ := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        sum_le_sum (s := Finset.univ) (g := fun _ : ι => δ) (fun i _ => hlen i)
    have hδsmall : (Fintype.card ι : ℝ) * δ < ε := by
      have hδeq : δ * ((Fintype.card ι : ℝ) + 1) = ε := by
        dsimp [δ]
        field_simp
      linarith
    have hhi : x ≤ ∑ i, y i := hs.1.2
    have hlo : (∑ i, (s i).lo) ≤ x := hs.1.1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi)]
    have heq : (∑ i, y i) = (∑ i, (s i).lo) + ∑ i, (s i).len := by
      simp only [y, Node.hi, Finset.sum_add_distrib]
    linarith

end

end GravgaardLeeDiameter
end

-- ===== from lean/Conjectures/GravgaardLeeDiameterGreedy.lean =====
section
/-!
# Alternating Lüroth digits with two initial scales
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeDiameter

open GravgaardLeeLargeLuroth GravgaardLeeUpperLower

noncomputable section

private structure SplitState where
  rest : ℝ
  active : ℝ
  waiting : ℝ

namespace SplitState

private def Valid (s : SplitState) : Prop :=
  0 < s.rest ∧ s.rest ≤ s.active ∧ s.rest ≤ s.waiting

private def digit (s : SplitState) : ℕ := ⌊s.active / s.rest⌋₊ + 1

private def step (s : SplitState) : SplitState :=
  ⟨s.rest - s.active / (s.digit : ℝ), s.waiting, s.active * width s.digit⟩

private theorem digit_ge (s : SplitState) (hs : s.Valid) {k : ℕ}
    (h : ((k : ℝ) - 1) * s.rest ≤ s.active) : k ≤ s.digit := by
  by_cases hk : 1 ≤ k
  · have hh : k - 1 ≤ ⌊s.active / s.rest⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hk, Nat.cast_one]
      exact (le_div_iff₀ hs.1).mpr h)
    unfold digit
    omega
  · omega

private theorem step_valid (s : SplitState) (hs : s.Valid) :
    s.step.Valid ∧ s.step.rest ≤ s.rest / (s.digit : ℝ) ∧ s.digit < s.step.digit := by
  have hd : 2 ≤ s.digit := s.digit_ge hs (by norm_num; exact hs.2.1)
  have hdR : (2 : ℝ) ≤ s.digit := by exact_mod_cast hd
  have hd0 : 0 < (s.digit : ℝ) := by linarith
  have hd1 : 0 < (s.digit : ℝ) - 1 := by linarith
  have ha : 0 < s.active := hs.1.trans_le hs.2.1
  have hlo : ((s.digit : ℝ) - 1) * s.rest ≤ s.active := by
    simpa [digit] using (le_div_iff₀ hs.1).mp (Nat.floor_le (div_nonneg ha.le hs.1.le))
  have hhi : s.active < (s.digit : ℝ) * s.rest := by
    simpa [digit] using (div_lt_iff₀ hs.1).mp (Nat.lt_floor_add_one (s.active / s.rest))
  have hpos : 0 < s.step.rest := sub_pos.mpr ((div_lt_iff₀ hd0).2 (by rwa [mul_comm]))
  have hsmall : s.step.rest ≤ s.rest / (s.digit : ℝ) := by
    apply (le_div_iff₀ hd0).2
    change (s.rest - s.active / (s.digit : ℝ)) * (s.digit : ℝ) ≤ s.rest
    rw [sub_mul, div_mul_cancel₀ _ hd0.ne']
    nlinarith
  have hs' : s.step.Valid := by
    refine ⟨hpos, hsmall.trans ((div_le_self hs.1.le (by linarith)).trans hs.2.2), ?_⟩
    apply hsmall.trans
    change s.rest / (s.digit : ℝ) ≤ s.active * (1 / ((s.digit : ℝ) * ((s.digit : ℝ) - 1)))
    rw [mul_one_div]
    apply (le_div_iff₀ (mul_pos hd0 hd1)).2
    rwa [← mul_assoc, div_mul_cancel₀ _ hd0.ne', mul_comm]
  have hn : s.digit ≤ ⌊s.step.active / s.step.rest⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact ((le_div_iff₀ hd0).mp hsmall).trans hs.2.2
  exact ⟨hs', hsmall, by change s.digit < _ + 1; omega⟩

private def iter (s : SplitState) (n : ℕ) : SplitState := step^[n] s

private theorem iter_succ (s : SplitState) (n : ℕ) : s.iter (n + 1) = (s.iter n).step := by
  simp [iter, Function.iterate_succ_apply']

private def digits (s : SplitState) (offset n : ℕ) := (s.iter (2 * n + offset)).digit

private theorem iter_valid {s : SplitState} (hs : s.Valid) (n : ℕ) : (s.iter n).Valid := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [iter_succ]; exact ((s.iter n).step_valid ih).1

private theorem iter_tendsto {s : SplitState} (hs : s.Valid) :
    Tendsto (fun n => (s.iter n).rest) atTop (𝓝 0) := by
  have hb (n : ℕ) : (s.iter n).rest ≤ s.rest * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
        have hv := iter_valid hs n
        have hd : (2 : ℝ) ≤ (s.iter n).digit := by
          exact_mod_cast (s.iter n).digit_ge hv (k := 2) (by norm_num; exact hv.2.1)
        rw [iter_succ]
        have hnext := ((s.iter n).step_valid hv).2.1.trans
          (div_le_div_of_nonneg_left hv.1.le (by norm_num) hd)
        rw [pow_succ]
        linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul s.rest
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (iter_valid hs n).1.le) hb

private theorem scale_prefix (s : SplitState) (offset : ℕ) (n : ℕ) :
    (s.iter (2 * n + offset)).active =
      (s.iter offset).active * ∏ j ∈ range n, width (s.digits offset j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) + offset = 2 * n + offset + 1 + 1 by omega,
        iter_succ, iter_succ, prod_range_succ, ← mul_assoc, ← ih]
      rfl

private theorem prefix_sum (s : SplitState) (n : ℕ) :
    s.active * truncation (s.digits 0) n + s.waiting * truncation (s.digits 1) n +
      (s.iter (2 * n)).rest = s.rest := by
  induction n with
  | zero => simp [iter, truncation]
  | succ n ih =>
      have h0 := s.scale_prefix 0 n
      have h1 := s.scale_prefix 1 n
      have hP : (s.iter 0).active = s.active := rfl
      have hQ : (s.iter 1).active = s.waiting := rfl
      rw [hP, Nat.add_zero] at h0
      rw [hQ] at h1
      unfold digits at h0 h1
      have hstep (j : ℕ) : (s.iter (j + 1)).rest =
          (s.iter j).rest - (s.iter j).active / ((s.iter j).digit : ℝ) := by
        rw [iter_succ]
        rfl
      rw [prefix_succ, prefix_succ,
        show 2 * (n + 1) = 2 * n + 1 + 1 by omega, hstep, hstep]
      simp only [digits, Nat.add_zero]
      rw [h0, h1]
      ring_nf at ih ⊢
      exact ih

end SplitState

/-- Split a small positive residual into two genuine tails at the
specified cylinder scales and with independently prescribed digit bounds. -/
theorem two_scaled_tails {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {P Q z : ℝ}
    (hz : 0 < z) (hP : z ≤ P) (hQ : z ≤ Q)
    (hfirst : ((k : ℝ) - 1) * z ≤ P) (hsecond : ((l : ℝ) - 1) * z ≤ Q) :
    ∃ u ∈ largeDigitSet k, ∃ v ∈ largeDigitSet l, P * u + Q * v = z := by
  let s : SplitState := ⟨z, P, Q⟩
  have hs : s.Valid := ⟨hz, hP, hQ⟩
  have hmono : StrictMono (fun n => (s.iter n).digit) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [SplitState.iter_succ]
    exact ((s.iter n).step_valid (SplitState.iter_valid hs n)).2.2
  have h0 : k ≤ (s.iter 0).digit := s.digit_ge hs hfirst
  have h1 : l ≤ (s.iter 1).digit := by
    rw [SplitState.iter_succ]
    apply (s.iter 0).step.digit_ge ((s.iter 0).step_valid hs).1
    have h := (s.step_valid hs).2.1
    have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hdR : (2 : ℝ) ≤ s.digit := by
      exact_mod_cast s.digit_ge hs (k := 2) (by norm_num; exact hP)
    change s.step.rest ≤ z / (s.digit : ℝ) at h
    change ((l : ℝ) - 1) * s.step.rest ≤ Q
    have hz' := h.trans (div_le_self hz.le (by linarith))
    exact (mul_le_mul_of_nonneg_left hz' (by linarith)).trans hsecond
  let a := s.digits 0
  let b := s.digits 1
  have ha (n : ℕ) : k ≤ a n := h0.trans (hmono.monotone (Nat.zero_le _))
  have hb (n : ℕ) : l ≤ b n := h1.trans (hmono.monotone (by change 1 ≤ 2 * n + 1; omega))
  refine ⟨value a, (mem_largeDigitSet hk).mpr ⟨a, ha, rfl⟩,
    value b, (mem_largeDigitSet hl).mpr ⟨b, hb, rfl⟩, ?_⟩
  have hrest := (SplitState.iter_tendsto hs).comp
    (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
  have hlim := (((tendsto_prefix a (fun n => hk.trans (ha n))).const_mul P).add
    ((tendsto_prefix b (fun n => hl.trans (hb n))).const_mul Q)).add hrest
  simp only [Function.comp_apply, add_zero] at hlim
  have hfun : (fun n => P * truncation a n + Q * truncation b n + (s.iter (2 * n)).rest) =
      fun _ => z := funext (s.prefix_sum)
  rw [hfun] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end

end GravgaardLeeDiameter
end

-- ===== from lean/Conjectures/GravgaardLeeDiameterTails.lean =====
section
/-!
# Finite endpoints and positive replacement tails
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeDiameter

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeUpperLower

noncomputable section

def wordValue (digits : List ℕ) (z : ℝ) : ℝ := digits.foldr branch z
def wordScale (digits : List ℕ) : ℝ := (digits.map width).prod

theorem word_affine (w : List ℕ) (z : ℝ) :
    wordValue w z = wordValue w 0 + wordScale w * z := by
  induction w with
  | nil => simp [wordValue, wordScale]
  | cons d w ih =>
      simp only [wordValue, List.foldr_cons, wordScale, List.map_cons, List.prod_cons] at ih ⊢
      rw [branch, branch, ih]
      ring

theorem wordScale_pos {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : ∀ d ∈ w, k ≤ d) :
    0 < wordScale w := by
  induction w with
  | nil => simp [wordScale]
  | cons d w ih =>
      simp only [wordScale, List.map_cons, List.prod_cons]
      exact mul_pos (width_pos (hk.trans (hw d (List.mem_cons_self ..))))
        (ih fun e he => hw e (List.mem_cons_of_mem _ he))

theorem word_mem_large {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : ∀ d ∈ w, k ≤ d)
    {z : ℝ} (hz : z ∈ largeDigitSet k) : wordValue w z ∈ largeDigitSet k := by
  induction w with
  | nil => exact hz
  | cons d w ih =>
      exact prepend_large hk (hw d (List.mem_cons_self ..))
        (ih fun e he => hw e (List.mem_cons_of_mem _ he))

theorem word_zero_mem_closed {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : ∀ d ∈ w, k ≤ d) :
    wordValue w 0 ∈ closedDigits k := by
  induction w with
  | nil => exact zero_mem_closed hk
  | cons d w ih =>
      exact prepend_closed hk (hw d (List.mem_cons_self ..))
        (ih fun e he => hw e (List.mem_cons_of_mem _ he))

theorem finite_or_large {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ closedDigits k) :
    (∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ y = wordValue w 0) ∨ y ∈ largeDigitSet k := by
  let finite : Set ℝ := {z | ∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ z = wordValue w 0}
  by_cases hy' : y ∈ finite
  · exact Or.inl hy'
  · right
    apply large_of_tail_choices hk (G := closedDigits k \ finite) ?_ ?_ ⟨hy, hy'⟩
    · intro z hz
      exact ⟨(closedDigits_bounds hk hz.1).1, (closedDigits_bounds hk hz.1).2.trans (endpoint_le_one hk)⟩
    · intro z hz
      have hzpos : 0 < z := lt_of_le_of_ne (closedDigits_bounds hk hz.1).1
        (fun heq => hz.2 ⟨[], by simp, heq.symm⟩)
      obtain ⟨d, hd, t, ht, hzt⟩ := closedDigits_head hk hz.1 hzpos
      refine ⟨d, hd, t, ⟨ht, ?_⟩, hzt⟩
      rintro ⟨w, hw, rfl⟩
      exact hz.2 ⟨d :: w, fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact hd
        · exact hw e he, hzt⟩

def IsLeftIsolated (S : Set ℝ) (y : ℝ) : Prop :=
  ∃ l < y, ∀ z ∈ S, l < z → y ≤ z

private theorem zero_left_isolated {k : ℕ} (hk : 2 ≤ k) :
    IsLeftIsolated (closedDigits k) 0 :=
  ⟨-1, by norm_num, fun _ hy _ => (closedDigits_bounds hk hy).1⟩

private theorem branch_gap_pos {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    branch (d + 1) (endpoint k) < 1 / (d : ℝ) := by
  have h := digitTop (d := d + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  have hwidth := width_pos (d := d + 1) (by omega)
  have hgap := mul_pos hwidth (sub_pos.mpr (endpoint_lt_one hk))
  simp only [branch, Nat.cast_add, Nat.cast_one]
  nlinarith

private theorem branch_left_isolated {k d : ℕ} (hk : 3 ≤ k) (hd : k ≤ d)
    {y : ℝ} (hy : y ∈ closedDigits k) (hiso : IsLeftIsolated (closedDigits k) y) :
    IsLeftIsolated (closedDigits k) (branch d y) := by
  obtain ⟨l, hl, hiso⟩ := hiso
  have hk₂ : 2 ≤ k := by omega
  have hd₂ := hk₂.trans hd
  have hy' := closedDigits_bounds hk₂ hy
  have hdwidth := width_pos hd₂
  have hbranch : 0 < 1 / (d : ℝ) := by positivity
  have hbase : 1 / (d : ℝ) ≤ branch d y := by
    unfold branch
    exact le_add_of_nonneg_right (mul_nonneg hdwidth.le hy'.1)
  have hmono : StrictMono (branch d) := fun a b hab => by
    unfold branch
    exact add_lt_add_right (mul_lt_mul_of_pos_left hab hdwidth) _
  let lower := max (branch (d + 1) (endpoint k)) (branch d l)
  refine ⟨lower, max_lt ((branch_gap_pos hk hd₂).trans_le hbase) (hmono hl), ?_⟩
  intro z hz hzlo
  have hzpos : 0 < z := by
    have hlo : 0 < branch (d + 1) (endpoint k) := by
      have := width_pos (d := d + 1) (by omega)
      have := endpoint_pos hk₂
      unfold branch
      positivity
    exact (hlo.trans_le (le_max_left _ _)).trans hzlo
  obtain ⟨e, he, t, ht, rfl⟩ := closedDigits_head hk₂ hz hzpos
  have ht' := closedDigits_bounds hk₂ ht
  rcases lt_trichotomy d e with hde | rfl | hed
  · have htop := (branch_mono (hk₂.trans he) ht'.2).trans
      (branch_antitone_digit (by omega : 2 ≤ d + 1) (by omega : d + 1 ≤ e)
        (endpoint_pos hk₂).le)
    exact False.elim ((not_lt_of_ge (htop.trans (le_max_left _ _))) hzlo)
  · exact (branch_mono hd₂) (hiso t ht (hmono.lt_iff_lt.mp ((le_max_right _ _).trans_lt hzlo)))
  · have heR : (2 : ℝ) ≤ e := by exact_mod_cast hk₂.trans he
    have hedR : (e : ℝ) + 1 ≤ d := by exact_mod_cast (show e + 1 ≤ d by omega)
    calc
      branch d y ≤ branch d (endpoint k) := branch_mono hd₂ hy'.2
      _ ≤ 1 / ((d : ℝ) - 1) := branch_le_digitTop hk₂ hd₂
      _ ≤ 1 / (e : ℝ) := one_div_le_one_div_of_le (by linarith) (by linarith)
      _ ≤ branch e t := le_add_of_nonneg_right (mul_nonneg (width_pos (hk₂.trans he)).le ht'.1)

theorem excluded_left_isolated {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ closedDigits k) (hbad : y ∉ largeDigitSet k) :
    IsLeftIsolated (closedDigits k) y := by
  by_cases htwo : k = 2
  · subst k
    have h := closedDigits_bounds hk hy
    rw [largeDigitSet_two] at hbad
    have hle := h.2
    norm_num [endpoint] at hle
    have hy₀ : y = 0 := by
      by_contra hne
      exact hbad ⟨lt_of_le_of_ne h.1 (Ne.symm hne), hle⟩
    rw [hy₀]
    exact zero_left_isolated hk
  · rcases finite_or_large hk hy with ⟨w, hw, rfl⟩ | h
    · clear hy hbad
      induction w with
      | nil => exact zero_left_isolated hk
      | cons d w ih =>
          have hw' (e : ℕ) (he : e ∈ w) := hw e (List.mem_cons_of_mem _ he)
          exact branch_left_isolated (by omega) (hw d (List.mem_cons_self ..))
            (word_zero_mem_closed hk hw') (ih hw')
    · exact (hbad h).elim

/-- Affine prefixing of an arbitrary admissible tail preserves admissibility. -/
theorem prefix_mem_large {k : ℕ} (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, k ≤ a i)
    (n : ℕ) {z : ℝ} (hz : z ∈ largeDigitSet k) :
    truncation a n + (∏ j ∈ range n, width (a j)) * z ∈ largeDigitSet k := by
  induction n generalizing a with
  | zero => simpa [truncation] using hz
  | succ n ih =>
      rw [prefix_head, prod_range_succ']
      convert prepend_large hk (ha 0) (ih (fun i => a (i + 1)) (fun i => ha (i + 1))) using 1
      unfold branch
      ring

end

end GravgaardLeeDiameter
end

-- ===== from lean/Conjectures/GravgaardLeeDiameter.lean =====
section
/-!
# Gravgaard–Lee's Lüroth diameter question

The exact positive hull consists of sums of genuine infinite expansions.
The total diameter hypothesis is weak, so equality is included.
-/

open Filter Finset Set
open scoped Topology

namespace GravgaardLeeDiameter

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeUpperLower

noncomputable section

private theorem exists_donor {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hdiam : 1 ≤ ∑ i, endpoint (k i)) {x : ℝ}
    (hx : x ∈ Ioc 0 (∑ i, endpoint (k i))) :
    ∃ y : ι → ℝ, (∀ i, y i ∈ closedDigits (k i)) ∧
      (∑ i, y i) = x ∧ ∃ i, y i ∈ largeDigitSet (k i) := by
  have hcl : x ∈ closure (Ioo (0 : ℝ) x) := by
    rw [closure_Ioo hx.1.ne]
    exact ⟨hx.1.le, le_rfl⟩
  obtain ⟨t, ht, htends⟩ := mem_closure_iff_seq_limit.mp hcl
  have hrep (n : ℕ) : ∃ y : ι → ℝ, (∀ i, y i ∈ closedDigits (k i)) ∧ (∑ i, y i) = t n := by
    have hm : t n ∈ (sumSet fun i => closedDigits (k i)) := by
      rw [closed_sum_eq hk hdiam]
      exact ⟨(ht n).1.le, (ht n).2.le.trans hx.2⟩
    exact hm
  choose y hmem hyt using hrep
  have hcomp : IsCompact {y : ι → ℝ | ∀ i, y i ∈ closedDigits (k i)} :=
    isCompact_pi_infinite fun i => closedDigits_compact (hk i)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  have hsum_cont : Continuous (fun z : ι → ℝ => ∑ i, z i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hsum : (∑ i, z i) = x := by
    have hh := hsum_cont.continuousAt.tendsto.comp hlim
    have hf : (fun y : ι → ℝ => ∑ i, y i) ∘ (y ∘ φ) = t ∘ φ := funext fun n => hyt (φ n)
    rw [hf] at hh
    exact tendsto_nhds_unique hh (htends.comp hφ.tendsto_atTop)
  refine ⟨z, hz, hsum, ?_⟩
  by_contra! hbad
  choose l hlt hloc using fun i => excluded_left_isolated (hk i) (hz i) (hbad i)
  have hevent : ∀ᶠ n in atTop, ∀ i, l i < y (φ n) i := eventually_all.mpr fun i =>
    (tendsto_order.mp ((continuous_apply i).continuousAt.tendsto.comp hlim)).1 _ (hlt i)
  obtain ⟨n, hn⟩ := hevent.exists
  have hle : (∑ i, z i) ≤ ∑ i, y (φ n) i :=
    sum_le_sum fun i _ => hloc i _ (hmem (φ n) i) (hn i)
  rw [hsum, hyt] at hle
  exact (not_le_of_gt (ht (φ n)).2) hle

private theorem positive_pair_replacement {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {y : ℝ} (hy : y ∈ largeDigitSet k) {w : List ℕ} (hw : ∀ d ∈ w, l ≤ d) :
    ∃ y' ∈ largeDigitSet k, ∃ w' ∈ largeDigitSet l, y' + w' = y + wordValue w 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_largeDigitSet hk).mp hy
  let Q := wordScale w
  have hQ : 0 < Q := wordScale_pos hl hw
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 (Q / (l : ℝ)) (by positivity)).exists
  let P := ∏ j ∈ range n, width (a j)
  have hP : 0 < P := prod_pos fun j _ => width_pos (hk.trans (ha j))
  have hPQ : P ≤ Q / (l : ℝ) := (scale_le a (fun j => hk.trans (ha j)) n).trans hn.le
  let tail := value (fun j => a (n + j))
  have htail : tail ∈ largeDigitSet k :=
    (mem_largeDigitSet hk).mpr ⟨_, fun j => ha (n + j), rfl⟩
  have htail_pos := (largeDigitSet_endpoint_bounds hk htail).1
  have htail_le := (largeDigitSet_endpoint_bounds hk htail).2
  let z := P * tail
  have hz : 0 < z := mul_pos hP htail_pos
  have hzP : z ≤ P := mul_le_of_le_one_right hP.le (htail_le.trans (endpoint_le_one hk))
  have hzQr : z * (l : ℝ) ≤ Q := by
    exact (le_div_iff₀ (by linarith)).mp (hzP.trans hPQ)
  have hzQ : z ≤ Q := by nlinarith [mul_nonneg hz.le (show 0 ≤ (l : ℝ) - 1 by linarith)]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hfirst : ((k : ℝ) - 1) * z ≤ P := by
    have hbound := branch_le_digitTop hk hk
    rw [endpoint_fixed hk] at hbound
    have htail' := (le_div_iff₀ (show 0 < (k : ℝ) - 1 by linarith)).mp (htail_le.trans hbound)
    have h := mul_le_mul_of_nonneg_left htail' hP.le
    dsimp [z]
    nlinarith
  have hsecond : ((l : ℝ) - 1) * z ≤ Q := by nlinarith
  obtain ⟨u, hu, v, hv, heq⟩ := two_scaled_tails hk hl hz hzP hzQ hfirst hsecond
  refine ⟨truncation a n + P * u, prefix_mem_large hk a ha n hu, wordValue w v,
    word_mem_large hl hw hv, ?_⟩
  have ha' : value a = truncation a n + z :=
    value_truncation a (fun i => hk.trans (ha i)) n
  rw [word_affine w v, ha']
  change P * u + Q * v = z at heq
  change truncation a n + P * u + (wordValue w 0 + Q * v) = _
  linarith

/-- Repairing a new coordinate preserves a chosen genuine summand and
every coordinate already repaired. -/
private theorem repair_on {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i)
    (anchor : ι) (s : Finset ι) {y : ι → ℝ} (hy : ∀ i, y i ∈ closedDigits (k i))
    (ha : y anchor ∈ largeDigitSet (k anchor)) :
    ∃ z : ι → ℝ, (∀ i, z i ∈ closedDigits (k i)) ∧
      z anchor ∈ largeDigitSet (k anchor) ∧
      (∀ i ∈ s, z i ∈ largeDigitSet (k i)) ∧ (∑ i, z i) = ∑ i, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, hy, ha, by simp, rfl⟩
  | @insert j s _ ih =>
    obtain ⟨z, hz, hza, hzs, hsum⟩ := ih
    by_cases hj : z j ∈ largeDigitSet (k j)
    · exact ⟨z, hz, hza, fun i hi => by
        rcases mem_insert.mp hi with rfl | hi
        · exact hj
        · exact hzs i hi, hsum⟩
    have hja : j ≠ anchor := fun h => hj (h ▸ hza)
    obtain ⟨w, hw, hjw⟩ := (finite_or_large (hk j) (hz j)).resolve_right hj
    obtain ⟨a, ha', b, hb', hab⟩ := positive_pair_replacement (hk anchor) (hk j) hza hw
    rw [← hjw] at hab
    let z' := Function.update (Function.update z anchor a) j b
    have za : z' anchor = a := by simp [z', Ne.symm hja]
    have zj : z' j = b := by simp [z']
    have zs (i : ι) (hia : i ≠ anchor) (hij : i ≠ j) : z' i = z i := by
      simp [z', Function.update_of_ne hia, Function.update_of_ne hij]
    refine ⟨z', ?_, za ▸ ha', ?_, ?_⟩
    · intro i
      by_cases hi : i = anchor
      · rw [hi, za]
        exact subset_closure ha'
      · by_cases h : i = j
        · rw [h, zj]
          exact subset_closure hb'
        · exact (zs i hi h).symm ▸ hz i
    · intro i hi
      by_cases hia : i = anchor
      · rwa [hia, za]
      · by_cases hij : i = j
        · rwa [hij, zj]
        · rw [zs i hia hij]
          exact hzs i ((mem_insert.mp hi).resolve_left hij)
    · rw [← hsum, ← sum_erase_add univ z' (Finset.mem_univ j),
        ← sum_erase_add univ z (Finset.mem_univ j)]
      have hanchor : anchor ∈ univ.erase j :=
        mem_erase.mpr ⟨Ne.symm hja, Finset.mem_univ _⟩
      rw [← sum_erase_add _ z' hanchor, ← sum_erase_add _ z hanchor, za, zj]
      have heq : (∑ i ∈ (univ.erase j).erase anchor, z' i) =
          ∑ i ∈ (univ.erase j).erase anchor, z i :=
        sum_congr rfl fun i hi => zs i (mem_erase.mp hi).1 (mem_erase.mp (mem_erase.mp hi).2).1
      rw [heq]
      linarith

/-- For any finite family of lower digit bounds with total diameter at least
one, the sum of the genuine infinite-expansion sets is the full positive hull. -/
theorem diameter_condition {ι : Type*} [Fintype ι] (k : ι → ℕ) (hk : ∀ i, 2 ≤ k i)
    (hdiam : 1 ≤ ∑ i, endpoint (k i)) :
    (sumSet fun i => largeDigitSet (k i)) = Ioc 0 (∑ i, endpoint (k i)) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hnonempty : (univ : Finset ι).Nonempty := by
      by_contra! h
      rw [h, sum_empty] at hdiam
      norm_num at hdiam
    exact ⟨sum_pos (fun i _ => (largeDigitSet_endpoint_bounds (hk i) (hy i)).1) hnonempty,
      sum_le_sum (fun i _ => (largeDigitSet_endpoint_bounds (hk i) (hy i)).2)⟩
  · intro x hx
    obtain ⟨y, hy, hsum, i, hi⟩ := exists_donor hk hdiam hx
    obtain ⟨z, _, _, hz, hzy⟩ := repair_on hk i univ hy hi
    exact ⟨z, fun j => hz j (Finset.mem_univ j), hzy.trans hsum⟩

/-- Coverage modulo one holds exactly at or above the total-diameter threshold. -/
theorem all_residues_iff {ι : Type*} [Fintype ι] (k : ι → ℕ) (hk : ∀ i, 2 ≤ k i) :
    (∀ x : ℝ, ∃ y ∈ (sumSet fun i => largeDigitSet (k i)), ∃ m : ℤ, x = y + m) ↔
      1 ≤ ∑ i, endpoint (k i) := by
  constructor
  · intro h
    by_contra! hlt
    let D := ∑ i, endpoint (k i)
    let x := (D + 1) / 2
    obtain ⟨y, ⟨v, hv, rfl⟩, m, hm⟩ := h x
    have hl : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (largeDigitSet_endpoint_bounds (hk i) (hv i)).1.le
    have hu : (∑ i, v i) ≤ D :=
      sum_le_sum fun i _ => (largeDigitSet_endpoint_bounds (hk i) (hv i)).2
    have hD : D < 1 := hlt
    have hx : x < 1 := by dsimp [x]; linarith
    have hxD : D < x := by dsimp [x]; linarith
    have hm₀ : (0 : ℝ) < m := by linarith
    have hm₁ : (m : ℝ) < 1 := by linarith
    have hm₀' : 0 < m := by exact_mod_cast hm₀
    have hm₁' : m < 1 := by exact_mod_cast hm₁
    omega
  · intro h x
    let m := ⌈x⌉ - 1
    have hlow := Int.ceil_lt_add_one x
    have hhigh := Int.le_ceil x
    have h0 : 0 < x - (m : ℝ) := by dsimp [m]; push_cast; linarith
    have h1 : x - (m : ℝ) ≤ 1 := by dsimp [m]; push_cast; linarith
    refine ⟨x - (m : ℝ), ?_, m, by ring⟩
    rw [diameter_condition k hk h]
    exact ⟨h0, h1.trans h⟩

/-- The written example has total diameter exactly one. -/
theorem diameter_boundary_example : (53 : ℝ) * endpoint 62 + 20 * endpoint 138 = 1 := by
  norm_num [endpoint]

end

end GravgaardLeeDiameter
end

open Prove2MeLurothDiameterThreshold

open scoped BigOperators

/-! Bridge (new for this port): the platform's `lowerDigitSet`, `familySum`, `diameter` and
`CoversResidues` agree with the repository's `largeDigitSet`, `sumSet`, `endpoint` and its
residue-coverage predicate. -/
namespace LurothBridge

theorem sourceTerm_eq (d : ℕ → ℕ) :
    GravgaardLeeLargeLuroth.sourceTerm d =
      fun i => ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹ := by
  funext i
  simp [GravgaardLeeLargeLuroth.sourceTerm, one_div]

theorem lower_eq (k : ℕ) (hk : 2 ≤ k) :
    lowerDigitSet k = GravgaardLeeLargeLuroth.largeDigitSet k := by
  ext y
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, fun i => (hd i).2, ?_⟩
    have hs := GravgaardLeeLargeLuroth.value_hasSum d (fun i => (hd i).1)
    have ht : lurothValue d = GravgaardLeeLargeLuroth.value d := by
      unfold lurothValue
      rw [← sourceTerm_eq]
      exact hs.tsum_eq
    rw [ht]
    exact hs
  · rintro ⟨a, ha, hs⟩
    refine ⟨a, fun i => ⟨hk.trans (ha i), ha i⟩, ?_⟩
    unfold lurothValue
    rw [← sourceTerm_eq]
    exact hs.tsum_eq.symm

theorem familySum_eq {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) :
    familySum k = GravgaardLeeDiameter.sumSet fun i => GravgaardLeeLargeLuroth.largeDigitSet (k i) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun i => by show x i ∈ GravgaardLeeLargeLuroth.largeDigitSet (k i); rw [← lower_eq (k i) (hk i)]; exact hx i, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun i => by rw [lower_eq (k i) (hk i)]; exact hx i, rfl⟩

end LurothBridge

theorem solution (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) :
    CoversResidues (familySum k) ↔ 1 ≤ totalDiameter k := by
  have hT : totalDiameter k = ∑ i, GravgaardLeeUpperLower.endpoint (k i) := rfl
  rw [hT, ← GravgaardLeeDiameter.all_residues_iff k hk, LurothBridge.familySum_eq k hk]
  constructor
  · intro h x
    obtain ⟨y, hy, m, hm⟩ := h x
    exact ⟨y, hy, -m, by push_cast; linarith⟩
  · intro h x
    obtain ⟨y, hy, m, hm⟩ := h x
    exact ⟨y, hy, -m, by push_cast; linarith⟩
