import Mathlib
import Definitions.Def_Prove2MeRevisedTanZhou

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/GravgaardLee{LargeLuroth,MixedLuroth,UpperLowerBasic,DiameterDigits}.lean
and lean/Conjectures/RevisedTanZhou{Cylinders,Upper,Stopping,Scale,Coding,Packing,}.lean
(https://github.com/1337isnot1337/solved-conjectures), curated by OpenAI Codex and Cinna Davis
(discovery issue #449). The conjecture is Conjecture 2 of Ying Wai Lee, INTEGERS 26 (2026), A45
(the revised Tan-Zhou conjecture). Used under the MIT License:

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

Changes for Prove2Me: the eleven modules merged into one file in dependency order (imports
removed, each module wrapped in its own `section`); `set_option autoImplicit false` added;
backports `Finset.prod_le_prod₀` -> `Finset.prod_le_prod` and `dite_eq_left hi` -> `dif_pos hi`.
New: the namespace `RevisedTanZhouBridge` (the platform's series terms `1/Q a j`, partial sums,
`value` and `approximatedSet` agree with the source's `sourceTerm`, `truncation`, `value` and
`approxSet`, using `value_hasSum`, `prefix_Q_formula` and `mem_approxSet_iff`) and the final
`solution`, which applies `RevisedTanZhou.revised_tan_zhou`. The platform's `lowerOrder` is the
source's `lowerOrder` by definition.
-/

set_option autoImplicit false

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

-- ===== from lean/Conjectures/RevisedTanZhouCylinders.lean =====
section
/-!
# Lüroth cylinders and unreduced denominators for the revised Tan–Zhou problem

A word is stored by appending one digit index at a time. Index `d` denotes
digit `d + 2`. The length-zero word has interval `(0, 1]`.
-/

open Set Finset Filter
open scoped Topology

namespace RevisedTanZhou

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeDiameter

noncomputable section

abbrev Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Word n × ℕ

instance (n : ℕ) : Countable (Word n) := by
  induction n with
  | zero => change Countable Unit; infer_instance
  | succ n ih => change Countable (Word n × ℕ); infer_instance

def A : (n : ℕ) → Word n → ℕ
  | 0, _ => 1
  | n + 1, w => A n w.1 * (w.2 + 2) * (w.2 + 1)

def Q (n : ℕ) (w : Word (n + 1)) : ℕ := A n w.1 * (w.2 + 2)

def center : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n + 1, w => center n w.1 + 1 / (Q n w : ℝ)

def lengthOf {n : ℕ} (w : Word n) : ℝ := 1 / (A n w : ℝ)

def cylinder {n : ℕ} (w : Word n) : Set ℝ :=
  Set.Ioc (center n w) (center n w + lengthOf w)

theorem two_pow_le_A (n : ℕ) (w : Word n) : 2 ^ n ≤ A n w := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul (ih w.1) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem A_pos {n : ℕ} (w : Word n) : 0 < A n w :=
  (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (two_pow_le_A n w)

theorem two_pow_le_Q (n : ℕ) (w : Word (n + 1)) : 2 ^ (n + 1) ≤ Q n w := by
  rw [pow_succ]
  exact Nat.mul_le_mul (two_pow_le_A _ w.1) (by omega)

theorem Q_pos {n : ℕ} (w : Word (n + 1)) : 0 < Q n w :=
  (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (two_pow_le_Q n w)

theorem Q_le_A (n : ℕ) (w : Word (n + 1)) : Q n w ≤ A (n + 1) w :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem length_pos {n : ℕ} (w : Word n) : 0 < lengthOf w :=
  one_div_pos.mpr (by exact_mod_cast A_pos w)

theorem length_snoc {n : ℕ} (w : Word n) (d : ℕ) :
    lengthOf (show Word (n + 1) from (w, d)) = lengthOf w * width (d + 2) := by
  have ha : (0 : ℝ) < A n w := by exact_mod_cast A_pos w
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd' : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  change 1 / ((A n w * (d + 2) * (d + 1) : ℕ) : ℝ) =
    (1 / (A n w : ℝ)) * width (d + 2)
  simp only [width, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (d : ℝ) + 2 - 1 = (d : ℝ) + 1 by ring]
  field_simp

theorem center_snoc {n : ℕ} (w : Word n) (d : ℕ) :
    center (n + 1) (w, d) = center n w + lengthOf w / ((d : ℝ) + 2) := by
  simp only [center, Q, lengthOf, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, div_div]

theorem cylinder_snoc {n : ℕ} (w : Word n) (d : ℕ) :
    cylinder (show Word (n + 1) from (w, d)) =
      Set.Ioc (center n w + lengthOf w / ((d : ℝ) + 2))
        (center n w + lengthOf w / ((d : ℝ) + 1)) := by
  unfold cylinder
  rw [center_snoc, length_snoc]
  have h := digitTop (d := d + 2) (by omega)
  push_cast at h
  rw [show (d : ℝ) + 2 - 1 = (d : ℝ) + 1 by ring] at h
  congr 1
  linear_combination lengthOf w * h

theorem cylinder_snoc_subset {n : ℕ} (w : Word n) (d : ℕ) :
    cylinder (show Word (n + 1) from (w, d)) ⊆ cylinder w := by
  rw [cylinder_snoc]
  apply Set.Ioc_subset_Ioc
  · exact le_add_of_nonneg_right (div_nonneg (length_pos w).le (by positivity))
  · exact add_le_add_right (div_le_self (length_pos w).le (by have := Nat.cast_nonneg (α := ℝ) d; linarith)) _

theorem cylinder_subset_unit {n : ℕ} (w : Word n) : cylinder w ⊆ Ioc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [cylinder, center, lengthOf, A]
  | succ n ih => exact (cylinder_snoc_subset w.1 w.2).trans (ih w.1)

theorem cylinder_disjoint (n : ℕ) {u v : Word n} (hne : u ≠ v) :
    Disjoint (cylinder u) (cylinder v) := by
  induction n with
  | zero =>
      change (u : Unit) ≠ (v : Unit) at hne
      exact (hne (Subsingleton.elim (α := Unit) u v)).elim
  | succ n ih =>
      obtain ⟨u, a⟩ := u
      obtain ⟨v, b⟩ := v
      by_cases h : u = v
      · subst v
        have hab : a ≠ b := fun hab => hne (by rw [hab])
        rw [cylinder_snoc, cylinder_snoc, Set.disjoint_left]
        intro x hx hy
        obtain hlt | hlt := lt_or_gt_of_ne hab
        · have hcast : (a : ℝ) + 2 ≤ b + 1 := by exact_mod_cast (show a + 2 ≤ b + 1 by omega)
          have hh := div_le_div_of_nonneg_left (length_pos u).le (by positivity) hcast
          exact (not_lt_of_ge (hy.2.trans (by linarith))) hx.1
        · have hcast : (b : ℝ) + 2 ≤ a + 1 := by exact_mod_cast (show b + 2 ≤ a + 1 by omega)
          have hh := div_le_div_of_nonneg_left (length_pos u).le (by positivity) hcast
          exact (not_lt_of_ge (hx.2.trans (by linarith))) hy.1
      · exact (ih h).mono (cylinder_snoc_subset u a) (cylinder_snoc_subset v b)

/-- The word formed by the first `n` digits of the infinite string indexed from zero. -/
def wordOf (a : ℕ → ℕ) : (n : ℕ) → Word n
  | 0 => ()
  | n + 1 => (wordOf a n, a n)

theorem length_prefix (a : ℕ → ℕ) (n : ℕ) :
    lengthOf (wordOf a n) = ∏ i ∈ range n, width (a i + 2) := by
  induction n with
  | zero => simp [lengthOf, A]
  | succ n ih => rw [wordOf, length_snoc, ih, prod_range_succ]

theorem center_prefix (a : ℕ → ℕ) (n : ℕ) :
    center n (wordOf a n) = truncation (fun i => a i + 2) n := by
  induction n with
  | zero => simp [center, truncation]
  | succ n ih => rw [wordOf, center_snoc, ih, length_prefix, prefix_succ, Nat.cast_add, Nat.cast_ofNat]

theorem value_mem_cylinder (a : ℕ → ℕ) (n : ℕ) :
    value (fun i => a i + 2) ∈ cylinder (wordOf a n) := by
  have ht := value_mem (fun i => a (n + i) + 2) (fun i => by omega)
  have hl := length_pos (wordOf a n)
  have h := value_truncation (fun i => a i + 2) (fun i => by omega) n
  rw [← center_prefix, ← length_prefix] at h
  rw [h]
  exact ⟨lt_add_of_pos_right _ (mul_pos hl ht.1),
    add_le_add_right (mul_le_of_le_one_right hl.le ht.2) _⟩

theorem exists_digit_string {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃ a : ℕ → ℕ, value (fun i => a i + 2) = x := by
  have hm : x ∈ largeDigitSet 2 := largeDigitSet_two.symm ▸ hx
  obtain ⟨d, hd, heq⟩ := (GravgaardLeeUpperLower.mem_largeDigitSet (by decide)).mp hm
  let a (i : ℕ) := d i - 2
  have hh : (fun i => a i + 2) = d := funext fun i => by dsimp [a]; have := hd i; omega
  exact ⟨a, by rwa [hh]⟩

/-- Membership in the cylinder gives the actual prefix of any expansion of the point. -/
theorem prefix_eq_of_mem {n : ℕ} (a : ℕ → ℕ) (w : Word n)
    (h : value (fun i => a i + 2) ∈ cylinder w) : wordOf a n = w := by
  by_contra hne
  exact Set.disjoint_left.mp (cylinder_disjoint n hne) (value_mem_cylinder a n) h

def target (ψ : ℕ → ℝ) {n : ℕ} (w : Word (n + 1)) : Set ℝ :=
  cylinder w ∩ Ioo (center (n + 1) w) (center (n + 1) w + ψ (Q n w) / Q n w)

/-- The approximation set, indexed by arbitrarily late convergents. -/
def approxSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x | ∀ N, ∃ n ≥ N, ∃ w : Word (n + 1), x ∈ target ψ w}

theorem approxSet_subset_unit (ψ : ℕ → ℝ) : approxSet ψ ⊆ Ioc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨_, _, w, hw⟩ := hx 0
  exact cylinder_subset_unit w hw.1

theorem prefix_Q_formula (a : ℕ → ℕ) (n : ℕ) :
    Q n (wordOf a (n + 1)) = (∏ i ∈ range n, (a i + 2) * (a i + 1)) * (a n + 2) := by
  have he (j : ℕ) : A j (wordOf a j) = ∏ i ∈ range j, (a i + 2) * (a i + 1) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
        change A j (wordOf a j) * (a j + 2) * (a j + 1) = _
        rw [prod_range_succ, ih, Nat.mul_assoc]
  rw [Q, wordOf, he]

/-- The cylinder definition uses the actual series convergents and their
literal unreduced denominators. The index `n` corresponds to convergent `n+1`. -/
theorem mem_approxSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ approxSet ψ ↔ ∃ a : ℕ → ℕ, value (fun i => a i + 2) = x ∧
      ∀ N, ∃ n ≥ N,
        |x - truncation (fun i => a i + 2) (n + 1)| <
          ψ (Q n (wordOf a (n + 1))) / Q n (wordOf a (n + 1)) := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := exists_digit_string (approxSet_subset_unit ψ hx)
    refine ⟨a, rfl, fun N => ?_⟩
    obtain ⟨n, hn, w, hw⟩ := hx N
    rw [← prefix_eq_of_mem a w hw.1] at hw
    have hp := hw.2.1
    refine ⟨n, hn, ?_⟩
    rw [← center_prefix, abs_of_pos (sub_pos.mpr hp)]
    have hi := hw.2.2
    linarith
  · rintro ⟨a, rfl, h⟩ N
    obtain ⟨n, hn, hp⟩ := h N
    have hc := value_mem_cylinder a (n + 1)
    refine ⟨n, hn, wordOf a (n + 1), hc, hc.1, ?_⟩
    rw [← center_prefix, abs_of_pos (sub_pos.mpr hc.1)] at hp
    linarith

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhouUpper.lean =====
section
/-!
# The cylinder covering bound for the revised Tan–Zhou problem
-/

open Set Finset Filter MeasureTheory
open scoped Topology ENNReal

namespace RevisedTanZhou

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

theorem hasSum_width_tail (M : ℕ) :
    HasSum (fun d : ℕ => width (M + d + 2)) (1 / ((M : ℝ) + 1)) := by
  have hsum (n : ℕ) : (∑ d ∈ range n, width (M + d + 2)) =
      1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have h := digitTop (d := M + n + 2) (by omega)
      push_cast at h ⊢
      rw [show (M : ℝ) + n + 2 - 1 = (M : ℝ) + n + 1 by ring] at h
      linear_combination h
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun d => (width_pos (show 2 ≤ M + d + 2 by omega)).le) _).mpr
  simp_rw [hsum]
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat M)
  have ht : Tendsto (fun n : ℕ => 1 / ((M : ℝ) + n + 1)) atTop (𝓝 0) := by
    convert hlim using 1
    funext n
    simp only [Function.comp_apply, Nat.cast_add]
    rw [add_comm (M : ℝ)]
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

theorem tsum_width (M : ℕ) :
    (∑' d : ℕ, ENNReal.ofReal (width (M + d + 2))) = ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => (width_pos (show 2 ≤ M + d + 2 by omega)).le)
    (hasSum_width_tail M).summable, (hasSum_width_tail M).tsum_eq]

private def digitCost (a : ℝ) : ℝ≥0∞ :=
  ∑' d : ℕ, ENNReal.ofReal (width (d + 2) ^ a)

private def finalCost (a : ℝ) : ℝ≥0∞ :=
  ∑' d : ℕ, ENNReal.ofReal ((1 / ((d : ℝ) + 2)) ^ a)

set_option maxHeartbeats 600000 in
theorem tsum_lengths_rpow (a : ℝ) (n : ℕ) :
    (∑' w : Word n, ENNReal.ofReal (lengthOf w ^ a)) = digitCost a ^ n := by
  induction n with
  | zero =>
      change (∑' w : Unit, ENNReal.ofReal (@lengthOf 0 w ^ a)) = _
      have he : (fun w : Unit => ENNReal.ofReal (@lengthOf 0 w ^ a)) = fun _ => 1 := by
        funext w
        simp [lengthOf, A]
      rw [he, tsum_fintype, pow_zero]
      simp
  | succ n ih =>
      change (∑' w : Word n × ℕ, ENNReal.ofReal
        (lengthOf (show Word (n + 1) from w) ^ a)) = _
      have he (w : Word n × ℕ) : ENNReal.ofReal (lengthOf (show Word (n + 1) from w) ^ a) =
          ENNReal.ofReal (lengthOf w.1 ^ a) * ENNReal.ofReal (width (w.2 + 2) ^ a) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (length_pos w.1).le _),
          ← Real.mul_rpow (length_pos w.1).le (width_pos (show 2 ≤ w.2 + 2 by omega)).le,
          length_snoc]
      simp_rw [he]
      rw [ENNReal.tsum_prod', pow_succ, ← ih]
      simp [digitCost, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem tsum_cylinder_lengths (n : ℕ) :
    (∑' w : Word n, ENNReal.ofReal (lengthOf w)) = 1 := by
  have h := tsum_lengths_rpow 1 n
  simp only [Real.rpow_one] at h
  rw [h]
  have he := tsum_width 0
  simp only [Nat.cast_zero, zero_add, div_one, ENNReal.ofReal_one] at he
  simp [digitCost, he]

private theorem tsum_Q_rpow (a : ℝ) (n : ℕ) :
    (∑' w : Word (n + 1), ENNReal.ofReal ((1 / (Q n w : ℝ)) ^ a)) =
      digitCost a ^ n * finalCost a := by
  change (∑' w : Word n × ℕ, ENNReal.ofReal ((1 / (Q n w : ℝ)) ^ a)) = _
  have h (w : Word n × ℕ) : 1 / (Q n w : ℝ) = lengthOf w.1 * (1 / ((w.2 : ℝ) + 2)) := by
    simp only [Q, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, lengthOf, one_div, mul_inv]
  have he (w : Word n × ℕ) : ENNReal.ofReal ((1 / (Q n w : ℝ)) ^ a) =
      ENNReal.ofReal (lengthOf w.1 ^ a) * ENNReal.ofReal ((1 / ((w.2 : ℝ) + 2)) ^ a) := by
    rw [h, Real.mul_rpow (length_pos w.1).le (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg (length_pos w.1).le _)]
  simp_rw [he]
  rw [ENNReal.tsum_prod', ← tsum_lengths_rpow]
  simp [finalCost, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem digitCost_lt_one {a : ℝ} (ha : 1 < a) : digitCost a < 1 := by
  let r := (1 / 2 : ℝ) ^ (a - 1)
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h (d : ℕ) : width (d + 2) ^ a ≤ r * width (d + 2) := by
    have hpos := width_pos (show 2 ≤ d + 2 by omega)
    have hle := width_le_half (show 2 ≤ d + 2 by omega)
    have hpow := Real.rpow_le_rpow hpos.le hle (show 0 ≤ a - 1 by linarith)
    calc
      width (d + 2) ^ a = width (d + 2) ^ ((a - 1) + 1) := by ring_nf
      _ = width (d + 2) ^ (a - 1) * width (d + 2) := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hpos.le
  calc
    digitCost a ≤ ∑' d : ℕ, ENNReal.ofReal r * ENNReal.ofReal (width (d + 2)) := by
      apply ENNReal.tsum_le_tsum
      intro d
      rw [← ENNReal.ofReal_mul hr0]
      exact ENNReal.ofReal_le_ofReal (h d)
    _ = ENNReal.ofReal r := by
      have he := tsum_width 0
      simp only [Nat.cast_zero, zero_add, div_one, ENNReal.ofReal_one] at he
      rw [ENNReal.tsum_mul_left, he, mul_one]
    _ < 1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hr

private theorem finalCost_ne_top {a : ℝ} (ha : 1 < a) : finalCost a ≠ ∞ := by
  have hs : Summable (fun d : ℕ => (1 / ((d : ℝ) + 2)) ^ a) := by
    have hf := (Real.summable_one_div_nat_add_rpow 2 a).mpr ha
    convert hf using 1
    funext d
    rw [abs_of_nonneg (by positivity), Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
  unfold finalCost
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem length_le_geom {n : ℕ} (w : Word n) : lengthOf w ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [lengthOf, A]
  | succ n ih =>
      change lengthOf (show Word (n + 1) from (w.1, w.2)) ≤ _
      rw [length_snoc, pow_succ]
      exact mul_le_mul (ih w.1) (width_le_half (by omega)) (width_pos (by omega)).le (by positivity)

/-- The Hausdorff measure vanishes when the eventual power bound makes
the sum over all cylinder targets converge. -/
theorem hausdorff_zero_of_eventually_power {ψ : ℕ → ℝ} {t s : ℝ}
    (hs : 0 < s) (hconv : 1 < s * (1 + t))
    (hψ : ∀ᶠ q : ℕ in atTop, ψ q ≤ (q : ℝ) ^ (-t)) :
    μH[s] (approxSet ψ) = 0 := by
  let a := s * (1 + t)
  let C := digitCost a
  let D := finalCost a
  have hC : C < 1 := digitCost_lt_one hconv
  have hD : D ≠ ∞ := finalCost_ne_top hconv
  let cover (N : ℕ) (w : Σ j : ℕ, Word (N + j + 1)) : Set ℝ := target ψ w.2
  have hdiam (N : ℕ) (w : Σ j : ℕ, Word (N + j + 1)) :
      Metric.ediam (cover N w) ≤ (1 / 2 : ℝ≥0∞) ^ N := by
    apply (Metric.ediam_mono (Set.inter_subset_left : target ψ w.2 ⊆ cylinder w.2)).trans
    rw [cylinder, Real.ediam_Ioc, add_sub_cancel_left]
    have h := (length_le_geom w.2).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show N ≤ N + w.1 + 1 by omega))
    rw [← show ENNReal.ofReal ((1 / 2 : ℝ) ^ N) = (1 / 2 : ℝ≥0∞) ^ N by
      rw [ENNReal.ofReal_pow (by norm_num)]
      have hf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        simp [one_div]
      rw [hf]]
    exact ENNReal.ofReal_le_ofReal h
  have hcover (N : ℕ) : approxSet ψ ⊆ ⋃ w, cover N w := by
    intro x hx
    obtain ⟨n, hn, w, hw⟩ := hx N
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact mem_iUnion.mpr ⟨⟨j, w⟩, hw⟩
  have hm := Measure.hausdorffMeasure_le_liminf_tsum s (approxSet ψ)
    (fun N => (1 / 2 : ℝ≥0∞) ^ N)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    cover (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hψ
  have hsum : ∀ᶠ N : ℕ in atTop,
      (∑' w, Metric.ediam (cover N w) ^ s) ≤
        C ^ N * ((∑' j : ℕ, C ^ j) * D) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    calc
      _ ≤ ∑' w : Σ j : ℕ, Word (N + j + 1), ENNReal.ofReal ((1 / (Q (N + w.1) w.2 : ℝ)) ^ a) := by
        apply ENNReal.tsum_le_tsum
        rintro ⟨j, w⟩
        let q := Q (N + j) w
        have hq : 0 < (q : ℝ) := by exact_mod_cast Q_pos w
        have hqN : N₀ ≤ q := hN.trans ((show N ≤ 2 ^ (N + j + 1) by
          have := Nat.lt_pow_self (n := N + j + 1) (show 1 < 2 by decide); omega).trans (two_pow_le_Q _ w))
        apply (ENNReal.rpow_le_rpow (Metric.ediam_mono Set.inter_subset_right) hs.le).trans
        rw [Real.ediam_Ioo, add_sub_cancel_left]
        have hu : ψ q / q ≤ (q : ℝ) ^ (-(1 + t)) := by
          calc
            _ ≤ (q : ℝ) ^ (-t) / q := div_le_div_of_nonneg_right (hN₀ q hqN) hq.le
            _ = _ := by
              rw [show (q : ℝ) ^ (-t) / q = (q : ℝ) ^ (-t - 1) by
                rw [Real.rpow_sub hq, Real.rpow_one]]
              congr 1
              ring
        apply (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hu) hs.le).trans_eq
        change ENNReal.ofReal ((q : ℝ) ^ (-(1 + t))) ^ s = ENNReal.ofReal ((1 / (q : ℝ)) ^ a)
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hq _), ← Real.rpow_mul hq.le,
          one_div, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_mul hq.le]
        congr 2
        dsimp [a]
        ring
      _ = C ^ N * ((∑' j : ℕ, C ^ j) * D) := by
        rw [ENNReal.tsum_sigma']
        have hterm (j : ℕ) :
            (∑' w : Word (N + j + 1), ENNReal.ofReal ((1 / (Q (N + j) w : ℝ)) ^ a)) =
              C ^ (N + j) * D := tsum_Q_rpow a (N + j)
        simp_rw [hterm]
        change (∑' j : ℕ, C ^ (N + j) * D) = _
        simp_rw [pow_add, mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hfinite : ((∑' j : ℕ, C ^ j) * D) ≠ ∞ :=
    ENNReal.mul_ne_top (by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hC).ne') hD
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hC) (Or.inr hfinite)
  rw [zero_mul] at hlim
  exact le_antisymm (hm.trans ((liminf_le_liminf hsum).trans_eq hlim.liminf_eq)) bot_le

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhouStopping.lean =====
section
/-!
# Stopping Lüroth cylinders at a favorable scale

Only a finite union bound for large digits is needed. The chosen cylinders
have comparable location scales and contain equal-length target intervals.
-/

open Set Finset Filter MeasureTheory
open scoped Topology ENNReal

namespace RevisedTanZhou

open GravgaardLeeLargeLuroth

noncomputable section

def badDigit (j M : ℕ) : Set ℝ :=
  ⋃ p : Word j × ℕ, cylinder (show Word (j + 1) from (p.1, M + p.2))

def badPrefix (N M : ℕ) : Set ℝ := ⋃ j : Fin N, badDigit j M

theorem volume_cylinder {n : ℕ} (w : Word n) :
    volume (cylinder w) = ENNReal.ofReal (lengthOf w) := by
  rw [cylinder, Real.volume_Ioc, add_sub_cancel_left]

theorem volume_badDigit (j M : ℕ) :
    volume (badDigit j M) ≤ ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
  refine (measure_iUnion_le _).trans_eq ?_
  simp_rw [volume_cylinder, length_snoc, ENNReal.ofReal_mul (length_pos _).le]
  rw [ENNReal.tsum_prod']
  simp [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_width, tsum_cylinder_lengths]

theorem volume_badPrefix (N M : ℕ) :
    volume (badPrefix N M) ≤ ENNReal.ofReal ((N : ℝ) / ((M : ℝ) + 1)) := by
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (1 / ((M : ℝ) + 1)) :=
      sum_le_sum fun j _ => volume_badDigit j M
    _ = _ := by
      simp only [sum_const, card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

private theorem digit_lt_of_good {x : ℝ} {a : ℕ → ℕ} (ha : value (fun i => a i + 2) = x)
    {M N : ℕ} (hx : x ∉ badPrefix N M) {j : ℕ} (hj : j < N) :
    a j < M := by
  by_contra! h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  apply hx
  refine mem_iUnion.mpr ⟨⟨j, hj⟩, mem_iUnion.mpr ⟨(wordOf a j, d), ?_⟩⟩
  have he : (show Word (j + 1) from (wordOf a j, M + d)) = wordOf a (j + 1) := by
    simp only [wordOf, ← hd]
  rw [he, ← ha]
  exact value_mem_cylinder a _

private theorem A_wordOf_step (a : ℕ → ℕ) (n : ℕ) :
    A (n + 1) (wordOf a (n + 1)) =
      A n (wordOf a n) * ((a n + 2) * (a n + 1)) := by
  change A n (wordOf a n) * (a n + 2) * (a n + 1) = _
  rw [Nat.mul_assoc]

/-- The first sufficiently short cylinder stays below the favorable
denominator cutoff when all inspected digits are bounded. -/
theorem stopping_word {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {N M K q : ℕ} {R : ℝ}
    (hgood : x ∉ badPrefix N M) (hR : 1 ≤ R) (hN : R < (2 : ℝ) ^ N)
    (hK : (((M : ℝ) + 2) ^ 2) ^ K ≤ R)
    (hmax : R * ((M : ℝ) + 2) ^ 2 ≤ q) :
    ∃ n ≥ K, ∃ w : Word (n + 1), x ∈ cylinder w ∧ R < A (n + 1) w ∧ A (n + 1) w ≤ q := by
  obtain ⟨a, ha⟩ := exists_digit_string hx
  have hbound (i : ℕ) (hi : i < N) :
      ((a i + 2) * (a i + 1) : ℕ) ≤ (M + 2) ^ 2 := by
    have hd := digit_lt_of_good ha hgood hi
    simpa [pow_two] using Nat.mul_le_mul (show a i + 2 ≤ M + 2 by omega)
      (show a i + 1 ≤ M + 2 by omega)
  have hprod (n : ℕ) (hn : n ≤ N) : A n (wordOf a n) ≤ ((M + 2) ^ 2) ^ n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [A_wordOf_step, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hbound _ (by omega))
  have hA_N : R < A N (wordOf a N) :=
    hN.trans_le (by exact_mod_cast two_pow_le_A N (wordOf a N))
  let P (n : ℕ) := R < (A n (wordOf a n) : ℝ)
  classical
  have hex : ∃ n, P n := ⟨N, hA_N⟩
  let n := Nat.find hex
  have hnN : n ≤ N := Nat.find_min' hex hA_N
  have hn : R < A n (wordOf a n) := Nat.find_spec hex
  have hnK : K < n := by
    by_contra! h
    have hh : (((M : ℝ) + 2) ^ 2) ^ n ≤ (((M : ℝ) + 2) ^ 2) ^ K :=
      pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) M; nlinarith [sq_nonneg (M : ℝ)]) h
    have hprodR : (A n (wordOf a n) : ℝ) ≤ (((M : ℝ) + 2) ^ 2) ^ n := by
      exact_mod_cast hprod n hnN
    exact (not_le_of_gt hn) (hprodR.trans (hh.trans hK))
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hjR : (A j (wordOf a j) : ℝ) ≤ R := le_of_not_gt (Nat.find_min hex (by omega))
  have ha_q : A n (wordOf a n) ≤ q := by
    rw [hj, A_wordOf_step]
    exact_mod_cast (show ((A j (wordOf a j) * ((a j + 2) * (a j + 1)) : ℕ) : ℝ) ≤ q by
      rw [Nat.cast_mul]
      have hb : (((a j + 2) * (a j + 1) : ℕ) : ℝ) ≤ ((M : ℝ) + 2) ^ 2 := by
        exact_mod_cast hbound j (by omega)
      exact (mul_le_mul hjR hb (by positivity) (hR.trans' zero_le_one)).trans hmax)
  refine ⟨j, by omega, wordOf a (j + 1), ?_, ?_, ?_⟩
  · rw [← ha]
    exact value_mem_cylinder a _
  · rwa [hj] at hn
  · rwa [hj] at ha_q

/-- A favorable cutoff gives a genuine closed target interval near each
point satisfying the finite digit restriction. -/
theorem target_near_good {ψ : ℕ → ℝ} (hmono : Antitone ψ) {x : ℝ} (hx : x ∈ Set.Ioc 0 1)
    {N M K q : ℕ} {R t : ℝ} (hgood : x ∉ badPrefix N M)
    (hR : 1 ≤ R) (hN : R < (2 : ℝ) ^ N)
    (hK : (((M : ℝ) + 2) ^ 2) ^ K ≤ R)
    (hmax : R * ((M : ℝ) + 2) ^ 2 ≤ q) (ht : 0 ≤ t) (hq : 1 ≤ q)
    (hψ : (q : ℝ) ^ (-t) ≤ ψ q) :
    ∃ y, |y - x| ≤ 1 / R ∧ ∃ n ≥ K, ∃ w : Word (n + 1),
      Set.Icc y (y + (q : ℝ) ^ (-(1 + t)) / 4) ⊆ target ψ w := by
  obtain ⟨n, hn, w, hw, hRw, hwq⟩ := stopping_word hx hgood hR hN hK hmax
  let ρ := (q : ℝ) ^ (-(1 + t)) / 4
  let p := center (n + 1) w
  let y := p + ρ
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hρ : 0 < ρ := div_pos (Real.rpow_pos_of_pos hqpos _) (by norm_num)
  have hρq : 4 * ρ = (q : ℝ) ^ (-t) / q := by
    dsimp [ρ]
    rw [show (q : ℝ) ^ (-t) / q = (q : ℝ) ^ (-t - 1) by
      rw [Real.rpow_sub hqpos, Real.rpow_one], show -t - 1 = -(1 + t) by ring]
    ring
  have hρA : 4 * ρ ≤ lengthOf w := by
    have hh := Real.rpow_le_rpow_of_exponent_le hqR (show -(1 + t) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at hh
    have ha : (0 : ℝ) < A (n + 1) w := by exact_mod_cast A_pos w
    calc
      _ = (q : ℝ) ^ (-(1 + t)) := by dsimp [ρ]; ring
      _ ≤ 1 / (q : ℝ) := by simpa [one_div] using hh
      _ ≤ _ := one_div_le_one_div_of_le ha (by exact_mod_cast hwq)
  have hρψ : 4 * ρ ≤ ψ (Q n w) / Q n w := by
    have hQ : Q n w ≤ q := (Q_le_A n w).trans hwq
    have hQpos : (0 : ℝ) < Q n w := by exact_mod_cast Q_pos w
    rw [hρq]
    calc
      _ ≤ (q : ℝ) ^ (-t) / Q n w :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hqpos.le _) hQpos (by exact_mod_cast hQ)
      _ ≤ _ := div_le_div_of_nonneg_right (hψ.trans (hmono hQ)) hQpos.le
  have hy : y ∈ cylinder w := ⟨by dsimp [y, p]; linarith, by dsimp [y, p]; linarith⟩
  have hlen : lengthOf w ≤ 1 / R :=
    one_div_le_one_div_of_le (zero_lt_one.trans_le hR) hRw.le
  refine ⟨y, ?_, n, hn, w, ?_⟩
  · apply abs_le.mpr
    have hy₁ := hy.1
    have hy₂ := hy.2
    have hw₁ := hw.1
    have hw₂ := hw.2
    constructor <;> linarith
  · intro z hz
    have hz₁ := hz.1
    have hz₂ := hz.2
    change y ≤ z at hz₁
    change z ≤ y + ρ at hz₂
    change z ∈ cylinder w ∩ Set.Ioo p (p + ψ (Q n w) / Q n w)
    exact ⟨⟨by dsimp [y, p] at *; linarith, by dsimp [y, p] at *; linarith⟩,
      ⟨by dsimp [y] at *; linarith, by dsimp [y] at *; linarith⟩⟩

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhouScale.lean =====
section
/-!
# Quantitative favorable scales

A small power cutoff for the digits makes the exceptional Lebesgue measure
tend to zero while keeping the stopped cylinder denominator below `q`.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace RevisedTanZhou
noncomputable section

theorem eventually_power_dominates {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ q : ℕ in atTop, C * (q : ℝ) ^ a < (q : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop C), eventually_ge_atTop (1 : ℕ)] with q hq hq₁
  have hpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hpos a)).mp
  rwa [← Real.rpow_sub hpos]

theorem eventually_small_power {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-v) < ε :=
  ((tendsto_order.mp ((tendsto_rpow_neg_atTop hv).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).2 ε hε)

theorem eventually_stopping_parameters {v ε : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ N M : ℕ,
      volume (badPrefix N M) ≤ ENNReal.ofReal ε ∧
      (q : ℝ) ^ v < (2 : ℝ) ^ N ∧
      (((M : ℝ) + 2) ^ 2) ^ K ≤ (q : ℝ) ^ v ∧
      (q : ℝ) ^ v * ((M : ℝ) + 2) ^ 2 ≤ q := by
  let η := min (v / (4 * ((K : ℝ) + 1))) ((1 - v) / 4)
  have hη : 0 < η := lt_min (div_pos hv (by positivity)) (by linarith)
  have hηK : η * (2 * (K : ℝ)) < v := by
    have hη' : η ≤ v / (4 * ((K : ℝ) + 1)) := min_le_left _ _
    have h := (le_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).mp hη'
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) K)]
  have hηv : v + 2 * η < 1 := by
    have h : η ≤ (1 - v) / 4 := min_le_right _ _
    linarith
  have hl := isLittleO_log_rpow_atTop (show 0 < η / 2 by linarith)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hl.bound (show 0 < Real.log 2 / 4 by positivity))
  have hlarge := ((tendsto_rpow_atTop (show 0 < η / 2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_small_power (show 0 < η / 2 by linarith) hε,
    hlog, hlarge, eventually_power_dominates hηK ((3 : ℝ) ^ (2 * K)),
    eventually_power_dominates hηv 9] with q hq he hlogq hqbig hK hvq
  let X := (q : ℝ) ^ (η / 2)
  let Y := (q : ℝ) ^ η
  let N := ⌊X⌋₊
  let M := ⌊Y⌋₊
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq1
  have hX : 0 < X := Real.rpow_pos_of_pos hq0 _
  have hY : 0 < Y := Real.rpow_pos_of_pos hq0 _
  have hN_upper : (N : ℝ) ≤ X := Nat.floor_le hX.le
  have hN_lower : X < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_upper : (M : ℝ) ≤ Y := Nat.floor_le hY.le
  have hM_lower : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hq1 hη.le
  have hMb : (M : ℝ) + 2 ≤ 3 * Y := by linarith
  have hsq : ((M : ℝ) + 2) ^ 2 ≤ (3 * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hMb _
  refine ⟨N, M, ?_, ?_, ?_, ?_⟩
  · apply (volume_badPrefix N M).trans (ENNReal.ofReal_le_ofReal _)
    calc
      _ ≤ X / Y := (div_le_div_of_nonneg_left (by positivity) hY hM_lower.le).trans'
        (div_le_div_of_nonneg_right hN_upper (by positivity))
      _ = (q : ℝ) ^ (-(η / 2)) := by
        dsimp [X, Y]
        rw [← Real.rpow_sub hq0]
        congr 1
        ring
      _ ≤ ε := he.le
  · have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hlogq' : Real.log (q : ℝ) ≤ Real.log 2 / 4 * X := by
      change ‖Real.log (q : ℝ)‖ ≤ Real.log 2 / 4 * ‖X‖ at hlogq
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_pos hX] using hlogq
    have hhalf : X / 2 ≤ (N : ℝ) := by change 2 ≤ X at hqbig; linarith
    have hh := mul_le_mul_of_nonneg_right hhalf hlog2.le
    have hstrict : Real.log 2 / 4 * X < (N : ℝ) * Real.log 2 := by
      nlinarith [mul_pos hlog2 hX]
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 _) (by positivity)).mp
    rw [Real.log_rpow hq0, Real.log_pow]
    exact ((mul_le_of_le_one_left hlog0 hv1.le).trans hlogq').trans_lt hstrict
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ((M : ℝ) + 2) ^ 2) hsq K
    apply hh.trans
    have heq : ((3 * Y) ^ 2) ^ K = (3 : ℝ) ^ (2 * K) * (q : ℝ) ^ (η * (2 * (K : ℝ))) := by
      rw [← pow_mul, mul_pow]
      dsimp [Y]
      rw [← Real.rpow_natCast ((q : ℝ) ^ η) (2 * K), ← Real.rpow_mul hq0.le]
      push_cast
      rfl
    rw [heq]
    exact hK.le
  · apply (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hq0.le _)).trans
    have hh : (q : ℝ) ^ v * (3 * Y) ^ 2 = 9 * (q : ℝ) ^ (v + 2 * η) := by
      rw [mul_pow]
      have hYsq : Y ^ 2 = (q : ℝ) ^ (η * 2) := by
        dsimp [Y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        norm_num
      rw [hYsq]
      calc
        _ = 9 * ((q : ℝ) ^ v * (q : ℝ) ^ (η * 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hq0]; congr 2; ring
    rw [hh]
    exact hvq.le.trans_eq (Real.rpow_one _)

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhouCoding.lean =====
section
/-!
# A Hölder decoding argument for nested families of intervals

At each level all intervals have the same length, and each parent has the
same number of ordered children. A point of the unit interval chooses one
child at every level by subdividing its source interval into equal parts.
The inverse of this coding is Hölder on the resulting compact subset.
-/

open Set Filter Metric
open scoped Topology ENNReal NNReal

namespace RevisedTanZhou

noncomputable section

structure Level where
  count : ℕ
  count_pos : 0 < count
  len : ℝ
  len_pos : 0 < len
  start : ℕ → ℝ

def Level.box (p : Level) (i : ℕ) := Icc (p.start i) (p.start i + p.len)

structure Refinement (p q : Level) where
  branchCount : ℕ
  two_le : 2 ≤ branchCount
  count_eq : q.count = p.count * branchCount
  gap : ℝ
  gap_pos : 0 < gap
  contract : q.len ≤ p.len / 2
  narrow : q.len ≤ gap / 2
  coverage : p.len ≤ 128 * gap * branchCount
  nested : ∀ i < q.count, q.box i ⊆ p.box (i / branchCount)
  spacing : ∀ i j, j < q.count → i / branchCount = j / branchCount → i < j →
    gap * ((j : ℝ) - i) ≤ q.start j - q.start i

variable (L : ℕ → Level) (next : ∀ n, Refinement (L n) (L (n + 1)))

private def address (x : ℝ) (n : ℕ) : ℕ := ⌊x * ((L n).count : ℝ)⌋₊

private theorem address_bounds {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    ((address L x n : ℕ) : ℝ) ≤ x * (L n).count ∧
      x * (L n).count < (address L x n : ℝ) + 1 := by
  exact ⟨Nat.floor_le (mul_nonneg hx.1 (by positivity)), Nat.lt_floor_add_one _⟩

private theorem address_lt {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    address L x n < (L n).count := by
  exact_mod_cast (address_bounds L hx n).1.trans_lt
    (mul_lt_of_lt_one_left (by exact_mod_cast (L n).count_pos) hx.2)

private theorem address_parent {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    address L x (n + 1) / (next n).branchCount = address L x n := by
  let p := address L x n
  let q := address L x (n + 1)
  let b := (next n).branchCount
  have hb : 0 < b := by have := (next n).two_le; omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : ((L (n + 1)).count : ℝ) = (L n).count * (b : ℝ) := by
    exact_mod_cast (next n).count_eq
  have hp := address_bounds L hx n
  have hq := address_bounds L hx (n + 1)
  have hlow : p * b ≤ q := by
    by_contra! hn
    have hh : (q : ℝ) + 1 ≤ (p : ℝ) * b := by exact_mod_cast (show q + 1 ≤ p * b by omega)
    have hm := mul_le_mul_of_nonneg_right hp.1 hbR.le
    rw [hc] at hq
    have hq' : x * ((L n).count * (b : ℝ)) < (q : ℝ) + 1 := hq.2
    dsimp [p] at hh
    nlinarith
  have hhigh : q < (p + 1) * b := by
    have hh := mul_lt_mul_of_pos_right hp.2 hbR
    rw [hc] at hq
    exact_mod_cast (show (q : ℝ) < ((p : ℝ) + 1) * b by
      dsimp [p, q]
      nlinarith [hq.1])
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hhigh))
    ((Nat.le_div_iff_mul_le hb).mpr hlow)

private def lo (x : ℝ) (n : ℕ) : ℝ := (L n).start (address L x n)

private def hi (x : ℝ) (n : ℕ) : ℝ := lo L x n + (L n).len

include next

private theorem nested_boxes {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    Icc (lo L x (n + 1)) (hi L x (n + 1)) ⊆ Icc (lo L x n) (hi L x n) := by
  have h := (next n).nested _ (address_lt L hx (n + 1))
  rw [address_parent L next hx n] at h
  exact h

private theorem mono_lo {x : ℝ} (hx : x ∈ Ico 0 1) : Monotone (lo L x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (nested_boxes L next hx n ⟨le_rfl, le_add_of_nonneg_right (L (n + 1)).len_pos.le⟩).1

private theorem anti_hi {x : ℝ} (hx : x ∈ Ico 0 1) : Antitone (hi L x) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (nested_boxes L next hx n ⟨le_add_of_nonneg_right (L (n + 1)).len_pos.le, le_rfl⟩).2

private def encode (x : ℝ) : ℝ := sSup (Set.range (lo L x))

private theorem encode_mem {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    encode L x ∈ (L n).box (address L x n) := by
  have hbound (n : ℕ) : hi L x n ∈ upperBounds (Set.range (lo L x)) := by
    rintro _ ⟨m, rfl⟩
    by_cases h : m ≤ n
    · exact (mono_lo L next hx h).trans (le_add_of_nonneg_right (L n).len_pos.le)
    · exact (le_add_of_nonneg_right (L m).len_pos.le).trans (anti_hi L next hx (by omega))
  exact ⟨le_csSup ⟨_, hbound 0⟩ (mem_range_self n),
    csSup_le (Set.range_nonempty _) (hbound n)⟩

private theorem pow_le_count (n : ℕ) : 2 ^ n ≤ (L n).count := by
  induction n with
  | zero => exact (L 0).count_pos
  | succ n ih => rw [(next n).count_eq, pow_succ]; exact Nat.mul_le_mul ih (next n).two_le

private theorem exists_address_ne {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1)
    (hxy : x < y) : ∃ n, address L x n ≠ address L y n := by
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))).2 (y - x)
      (sub_pos.mpr hxy)).exists
  refine ⟨n, fun h => ?_⟩
  have hx' := (address_bounds L hx n).1
  have hy' := (address_bounds L hy n).2
  rw [h] at hx'
  have hc : (0 : ℝ) < (L n).count := by exact_mod_cast (L n).count_pos
  have hlt : y - x < 1 / ((L n).count : ℝ) := (lt_div_iff₀ hc).mpr (by linarith)
  have hh : 1 / ((L n).count : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast pow_le_count L next n)
  linarith

private theorem holder_ordered {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hroot : (L 0).count = 1)
    (hmass : ∀ n, 1 / ((L n).count : ℝ) ≤ (L n).len ^ u)
    {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (hxy : x < y) :
    encode L x < encode L y ∧ y - x ≤ 512 * (encode L y - encode L x) ^ u := by
  classical
  have hex := exists_address_ne L next hx hy hxy
  have h0 (z : ℝ) (hz : z ∈ Ico 0 1) : address L z 0 = 0 := by
    have h := address_lt L hz 0
    omega
  let m := Nat.find hex
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := by omega
    have hh : address L x m ≠ address L y m := Nat.find_spec hex
    rw [he, h0 x hx, h0 y hy] at hh
    exact hh rfl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hsame : address L x n = address L y n := by
    by_contra h
    exact Nat.find_min hex (show n < m by omega) h
  let i := address L x (n + 1)
  let j := address L y (n + 1)
  have hij : i < j := by
    have hj : i ≠ j := by
      have hh : address L x m ≠ address L y m := Nat.find_spec hex
      rw [hn] at hh
      exact hh
    have hle : i ≤ j := Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right hxy.le (by positivity))
    exact lt_of_le_of_ne hle hj
  have hpar : i / (next n).branchCount = j / (next n).branchCount := by
    dsimp [i, j]
    rw [address_parent L next hx, address_parent L next hy, hsame]
  let δ := encode L y - encode L x
  let d := (j : ℝ) - (i : ℝ)
  let g := (next n).gap
  let W := (L n).len
  let b := ((next n).branchCount : ℝ)
  let p := ((L n).count : ℝ)
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (L n).count_pos
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (show 0 < (next n).branchCount by have := (next n).two_le; omega)
  have hd : 1 ≤ d := by
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    dsimp [d]
    linarith
  have hg : 0 < g := (next n).gap_pos
  have hδ : g * d / 2 ≤ δ := by
    have hs := (next n).spacing i j (address_lt L hy _) hpar hij
    have hx₁ := (encode_mem L next hx (n + 1)).2
    have hy₁ := (encode_mem L next hy (n + 1)).1
    change encode L x ≤ (L (n + 1)).start i + (L (n + 1)).len at hx₁
    change (L (n + 1)).start j ≤ encode L y at hy₁
    have hlen : (L (n + 1)).len ≤ g / 2 := (next n).narrow
    dsimp [g, d, δ] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hg.le]
  have hδpos : 0 < δ := (by positivity : 0 < g * d / 2).trans_le hδ
  refine ⟨sub_pos.mp hδpos, ?_⟩
  have hh : y - x ≤ 1 / p := by
    have hx' := (address_bounds L hx n).1
    have hy' := (address_bounds L hy n).2
    rw [hsame] at hx'
    exact ((lt_div_iff₀ hp).mpr (by dsimp [p]; nlinarith)).le
  have hh' : (y - x) * (p * b) ≤ 2 * d := by
    have hx' := (address_bounds L hx (n + 1)).1
    have hy' := (address_bounds L hy (n + 1)).2
    have he : ((L (n + 1)).count : ℝ) = p * b := by
      dsimp [p, b]
      exact_mod_cast (next n).count_eq
    rw [he] at hx' hy'
    dsimp [d, i, j] at *
    nlinarith
  have hW : 0 < W := (L n).len_pos
  have hcov : W ≤ 128 * g * b := (next n).coverage
  have hmass' : 1 / p ≤ W ^ u := hmass n
  have hlinear : (y - x) * W ≤ 512 * δ / p := by
    apply (le_div_iff₀ hp).mpr
    have h₁ := mul_le_mul_of_nonneg_left hcov (sub_nonneg.mpr hxy.le)
    have h₂ := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 128 * g by positivity)
    have h₃ : (2 * d) * (128 * g) ≤ 512 * δ := by linarith
    exact (show (y - x) * W * p ≤ ((y - x) * (128 * g * b)) * p from
      mul_le_mul_of_nonneg_right h₁ hp.le).trans
      (by convert h₂.trans h₃ using 1; ring)
  by_cases hlarge : W ≤ δ
  · have hpower := Real.rpow_le_rpow hW.le hlarge hu.le
    have := (hh.trans hmass').trans hpower
    nlinarith [Real.rpow_nonneg hδpos.le u]
  · have hsmall := le_of_not_ge hlarge
    have he : W ^ u * δ ≤ δ ^ u * W := by
      have hpow := Real.rpow_le_rpow_of_nonpos hδpos hsmall (show u - 1 ≤ 0 by linarith)
      rw [Real.rpow_sub hW, Real.rpow_sub hδpos, Real.rpow_one, Real.rpow_one] at hpow
      exact (div_le_div_iff₀ hW hδpos).mp hpow
    have h₁ := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ 512 * δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ (512 : ℝ) by norm_num)
    apply le_of_mul_le_mul_right _ hW
    calc
      _ ≤ 512 * δ / p := hlinear
      _ ≤ 512 * δ * W ^ u := by simpa only [mul_one_div] using h₁
      _ ≤ _ := by nlinarith

/-- The intersection of a uniformly branching interval construction has
dimension at least the exponent allowed by its reciprocal branch counts. -/
theorem dim_ge_of_refinements (S : Set ℝ) {u : ℝ≥0} (hu : 0 < u) (hu1 : u ≤ 1)
    (hroot : (L 0).count = 1) (hmass : ∀ n, 1 / ((L n).count : ℝ) ≤ (L n).len ^ (u : ℝ))
    (hS : ∀ z : ℝ, (∀ n, ∃ i < (L n).count, z ∈ (L n).box i) → z ∈ S) :
    (u : ℝ≥0∞) ≤ dimH S := by
  let I := Ico (0 : ℝ) 1
  let f := encode L
  let g := Function.invFunOn f I
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
  have hs (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :=
    holder_ordered L next hu' hu1' hroot hmass hx hy hxy
  have hinj : Set.InjOn f I := by
    intro x hx y hy heq
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((hs x y hx hy h).1.ne heq)
    · exact h
    · exact False.elim ((hs y x hy hx h).1.ne heq.symm)
  have himage : f '' I ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hS _ fun n => ⟨address L x n, address_lt L hx n, encode_mem L next hx n⟩
  have hgimage : g '' (f '' I) = I := hinj.invFunOn_image Set.Subset.rfl
  have hh : HolderOnWith (512 : ℝ≥0) u g (f '' I) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hleft := hinj.leftInvOn_invFunOn
    change edist (g (f x)) (g (f y)) ≤ (512 : ℝ≥0∞) * edist (f x) (f y) ^ (u : ℝ)
    have hleft' {z} (hz : z ∈ I) : g (f z) = z := hleft hz
    rw [hleft' hx, hleft' hy]
    have hdist : dist x y ≤ 512 * dist (f x) (f y) ^ (u : ℝ) := by
      rcases lt_trichotomy x y with h | rfl | h
      · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr h),
          abs_of_neg (sub_neg.mpr (hs x y hx hy h).1), neg_sub, neg_sub]
        exact (hs x y hx hy h).2
      · simp [Real.zero_rpow hu'.ne']
      · rw [dist_comm x y, dist_comm (f x) (f y), Real.dist_eq, Real.dist_eq,
          abs_of_neg (sub_neg.mpr h), abs_of_neg (sub_neg.mpr (hs y x hy hx h).1),
          neg_sub, neg_sub]
        exact (hs y x hy hx h).2
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hu'.le,
      ← show ENNReal.ofReal 512 = (512 : ℝ≥0∞) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hdist
  have hdim : dimH I = 1 := by
    apply le_antisymm
    · exact (dimH_mono (subset_univ I)).trans_eq Real.dimH_univ
    · have h := Real.dimH_of_nonempty_interior (s := Ioo (0 : ℝ) 1) (by
        rw [isOpen_Ioo.interior_eq]
        exact nonempty_Ioo.mpr zero_lt_one)
      exact (by simpa using h.symm : (1 : ℝ≥0∞) = dimH (Ioo (0 : ℝ) 1)) ▸
        dimH_mono (Ioo_subset_Ico_self : Ioo (0 : ℝ) 1 ⊆ I)
  have hb := hh.dimH_image_le hu
  rw [hgimage, hdim] at hb
  have hb' : (u : ℝ≥0∞) ≤ dimH (f '' I) := by
    simpa using (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hu.ne'))
      (Or.inl ENNReal.coe_ne_top)).mp hb
  exact hb'.trans (dimH_mono himage)

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhouPacking.lean =====
section
/-!
# Equal-width refinements on favorable scales

A greedy packing supplies equally many separated children in each parent.
The finite digit exception and the already used neighborhoods together
have measure smaller than the interior available in the parent.
-/

open Set Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace RevisedTanZhou
noncomputable section

private theorem exists_packing {B : Set ℝ} {l L δ ρ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hρ : 0 < ρ) (hsmall : δ ≤ L / 128)
    (hr : ρ ≤ δ / 2) (hB : volume B ≤ ENNReal.ofReal (L / 8))
    {good : ℝ → Prop}
    (hnearness : ∀ x ∈ Set.Ioo (l + L / 4) (l + 3 * L / 4), x ∉ B →
      ∃ y, |y - x| ≤ δ ∧ good y)
    (n : ℕ) (hbudget : (n : ℝ) * δ ≤ L / 32) :
    ∃ s : Finset ℝ, s.card = n ∧
      (∀ y ∈ s, Set.Icc y (y + ρ) ⊆ Set.Icc l (l + L) ∧ good y) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y| := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    have hnp : (n : ℝ) * δ ≤ L / 32 := by push_cast at hbudget; linarith
    obtain ⟨s, hs, hs_good, hs_sep⟩ := ih hnp
    let used := ⋃ p : s, Metric.ball p.val (2 * δ)
    have hused : volume used ≤ ENNReal.ofReal (4 * ((n : ℝ) * δ)) := by
      apply (measure_iUnion_fintype_le _ _).trans
      have hb (p : s) : volume (Metric.ball p.val (2 * δ)) = ENNReal.ofReal (4 * δ) := by
        rw [Real.volume_ball]
        congr 1
        ring
      simp_rw [hb]
      rw [sum_const, Finset.card_univ, Fintype.card_coe, hs, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl
    have hnot : ¬ Set.Ioo (l + L / 4) (l + 3 * L / 4) ⊆ B ∪ used := by
      intro hh
      have hm := (measure_mono hh).trans
        ((measure_union_le _ _).trans (add_le_add hB hused))
      rw [Real.volume_Ioo, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hm
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity :
        0 ≤ L / 8 + 4 * ((n : ℝ) * δ))).mp hm
      linarith
    obtain ⟨x, hx, hfree⟩ := not_subset.mp hnot
    have hxB : x ∉ B := fun hb => hfree (Or.inl hb)
    obtain ⟨y, hy, hygood⟩ := hnearness x hx hxB
    have hsep (p : ℝ) (hp : p ∈ s) : δ ≤ |y - p| := by
      have hdist : 2 * δ ≤ |x - p| := by
        by_contra! h
        apply hfree
        exact Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, by simpa [Metric.mem_ball, Real.dist_eq] using h⟩)
      have ht : |x - p| ≤ |x - y| + |y - p| := by
        simpa only [Real.dist_eq] using dist_triangle x y p
      rw [abs_sub_comm x y] at ht
      linarith
    have hyN : y ∉ s := fun hh => by have hh' := hsep y hh; simp at hh'; linarith
    refine ⟨insert y s, by rw [card_insert_of_notMem hyN, hs], ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · refine ⟨Icc_subset_Icc ?_ ?_, hygood⟩
        · have hh := (abs_le.mp hy).1
          have hx' := hx.1
          linarith
        · have hh := (abs_le.mp hy).2
          have hx' := hx.2
          linarith
      · exact hs_good z hz
    · intro a ha b hb hab
      rcases mem_insert.mp ha with ha | ha
      · rcases mem_insert.mp hb with hb | hb
        · exact (hab (ha.trans hb.symm)).elim
        · rw [ha]
          exact hsep b hb
      · rcases mem_insert.mp hb with hb | hb
        · rw [hb, abs_sub_comm]
          exact hsep a ha
        · exact hs_sep a ha b hb hab

private theorem numbered_packing {B : Set ℝ} {l L δ ρ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hρ : 0 < ρ) (hsmall : δ ≤ L / 128)
    (hr : ρ ≤ δ / 2) (hB : volume B ≤ ENNReal.ofReal (L / 8))
    {good : ℝ → Prop}
    (hnearness : ∀ x ∈ Set.Ioo (l + L / 4) (l + 3 * L / 4), x ∉ B → ∃ y, |y - x| ≤ δ ∧ good y)
    (n : ℕ) (hbudget : (n : ℝ) * δ ≤ L / 32) :
    ∃ c : Fin n → ℝ,
      (∀ i, Set.Icc (c i) (c i + ρ) ⊆ Set.Icc l (l + L) ∧ good (c i)) ∧
      ∀ i j, i ≤ j → δ * ((j.val : ℝ) - i.val) ≤ c j - c i := by
  classical
  obtain ⟨s, hs, hinside, hsep⟩ := exists_packing hL hδ hρ hsmall hr hB hnearness n hbudget
  let c := s.orderEmbOfFin hs
  refine ⟨c, fun i => hinside _ (s.orderEmbOfFin_mem hs i), ?_⟩
  have hstep (i : Fin n) (hi : i.val + 1 < n) :
      δ ≤ c ⟨i.val + 1, hi⟩ - c i := by
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hj : c i < c j := c.strictMono (by change i.val < i.val + 1; omega)
    have h := hsep (c j) (s.orderEmbOfFin_mem hs j) (c i) (s.orderEmbOfFin_mem hs i) hj.ne'
    rwa [abs_of_nonneg (sub_nonneg.mpr hj.le)] at h
  intro i j hij
  have h (a : ℕ) (hia : i.val ≤ a) (ha : a < n) :
      δ * ((a : ℝ) - i.val) ≤ c ⟨a, ha⟩ - c i := by
    induction a, hia using Nat.le_induction with
    | base => simp
    | succ a ha' ih =>
      have hprev := ih (by omega)
      have hnext := hstep ⟨a, by omega⟩ ha
      push_cast
      linarith
  exact h j.val hij j.prop

private structure Plan (K : ℕ) (ψ : ℕ → ℝ) (L u : ℝ) where
  stepSize : ℝ
  childLen : ℝ
  count : ℕ
  step_pos : 0 < stepSize
  child_pos : 0 < childLen
  two_le : 2 ≤ count
  step_small : stepSize ≤ L / 128
  narrow : childLen ≤ stepSize / 2
  budget : (count : ℝ) * stepSize ≤ L / 32
  enough : L ≤ 128 * stepSize * count
  weight : 1 / (count : ℝ) ≤ childLen ^ u
  bad : Set ℝ
  small_bad : volume bad ≤ ENNReal.ofReal (L / 8)
  near : ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ∉ bad → ∃ y, |y - x| ≤ stepSize ∧
    ∃ n ≥ K, ∃ w : Word (n + 1), Set.Icc y (y + childLen) ⊆ target ψ w

private theorem exists_plan {ψ : ℕ → ℝ} (hmono : Antitone ψ) {u t L : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hs : u * (1 + t) < 1) (hL : 0 < L)
    (hfav : ∃ᶠ q : ℕ in atTop, (q : ℝ) ^ (-t) ≤ ψ q) (K : ℕ) :
    Nonempty (Plan K ψ L u) := by
  let v := (u * (1 + t) + 1) / 2
  have hv : 0 < v := by dsimp [v]; nlinarith
  have hv1 : v < 1 := by dsimp [v]; linarith
  have huv : u * (1 + t) < v := by dsimp [v]; linarith
  let C := (4 : ℝ) ^ u * (64 / L)
  have hall := (eventually_stopping_parameters hv hv1 (show 0 < L / 8 by positivity) K).and
    ((eventually_small_power hv (show 0 < L / 128 by positivity)).and
      ((eventually_power_dominates huv C).and (eventually_ge_atTop (1 : ℕ))))
  obtain ⟨q, hψ, ⟨N, M, hbad, hN, hK, hmax⟩, hδL, hpow, hq⟩ := (hfav.and_eventually hall).exists
  let δ := (q : ℝ) ^ (-v)
  let ρ := (q : ℝ) ^ (-(1 + t)) / 4
  let n := ⌊L / (32 * δ)⌋₊
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq1
  have hδ : 0 < δ := Real.rpow_pos_of_pos hq0 _
  have hρ : 0 < ρ := div_pos (Real.rpow_pos_of_pos hq0 _) (by norm_num)
  have hnlo : L / (32 * δ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnhi : (n : ℝ) ≤ L / (32 * δ) := Nat.floor_le (by positivity)
  have hscale : (4 : ℝ) ≤ L / (32 * δ) := (le_div_iff₀ (by positivity)).mpr (by
    change δ < L / 128 at hδL
    linarith)
  have hn₂ : 2 ≤ n := (by decide : 2 ≤ 4).trans (Nat.le_floor (n := 4) (by exact hscale))
  have hweightbound : L / (64 * δ) ≤ (n : ℝ) := by
    calc
      _ = L / (32 * δ) / 2 := by ring
      _ ≤ (n : ℝ) := by linarith
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρδ : ρ ≤ δ / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hq1 (show -(1 + t) ≤ -v by linarith)
    dsimp [ρ, δ]
    linarith [hδ.le]
  have hweight : 1 / (n : ℝ) ≤ ρ ^ u := by
    have hm := mul_le_mul_of_nonneg_right hweightbound (Real.rpow_nonneg hρ.le u)
    apply (div_le_iff₀ hnR).mpr
    rw [mul_comm (ρ ^ u)]
    refine le_trans ?_ hm
    have hid : L / (64 * δ) * ρ ^ u =
        ((q : ℝ) ^ v) / (C * (q : ℝ) ^ (u * (1 + t))) := by
      have hc4 : (0 : ℝ) < 4 ^ u := Real.rpow_pos_of_pos (by norm_num) _
      dsimp [ρ, δ, C]
      rw [Real.div_rpow (Real.rpow_nonneg hq0.le _) (by norm_num), ← Real.rpow_mul hq0.le,
        Real.rpow_neg hq0.le, show -(1 + t) * u = -(u * (1 + t)) by ring,
        Real.rpow_neg hq0.le]
      field_simp
    rw [hid]
    exact (le_div_iff₀ (by dsimp [C]; positivity)).mpr (by simpa using hpow.le)
  refine ⟨⟨δ, ρ, n, hδ, hρ, hn₂, hδL.le, hρδ, ?_, ?_, hweight,
    badPrefix N M, hbad, ?_⟩⟩
  · have hh := (le_div_iff₀ (by positivity : 0 < 32 * δ)).mp hnhi
    linarith
  · have hh := (div_le_iff₀ (by positivity : 0 < 64 * δ)).mp hweightbound
    nlinarith [mul_nonneg hnR.le hδ.le]
  · intro x hx hgood
    have hR : 1 ≤ (q : ℝ) ^ v := Real.one_le_rpow hq1 hv.le
    obtain ⟨y, hy, hn, hw, w, htarget⟩ :=
      target_near_good hmono hx hgood hR hN hK hmax ht hq hψ
    rw [one_div, ← Real.rpow_neg hq0.le] at hy
    exact ⟨y, hy, hn, hw, w, htarget⟩

private structure ConstructionLevel (ψ : ℕ → ℝ) (u : ℝ) (n : ℕ) where
  level : Level
  inside : ∀ i < level.count, level.box i ⊆ Set.Icc 0 1
  weight : 1 / (level.count : ℝ) ≤ level.len ^ u
  valid : ∀ i < level.count, ∀ K, K < n →
    ∃ m ≥ K, ∃ w : Word (m + 1), level.box i ⊆ target ψ w

private def initial (ψ : ℕ → ℝ) (u : ℝ) : ConstructionLevel ψ u 0 where
  level := ⟨1, by norm_num, 1, by norm_num, fun _ => 0⟩
  inside := by simp [Level.box]
  weight := by norm_num
  valid := fun _ _ K hK => (Nat.not_lt_zero K hK).elim

private theorem extend {ψ : ℕ → ℝ} {u t : ℝ}
    (hmono : Antitone ψ) (hu : 0 < u) (ht : 0 ≤ t) (hs : u * (1 + t) < 1)
    (hfav : ∃ᶠ q : ℕ in atTop, (q : ℝ) ^ (-t) ≤ ψ q) {n : ℕ}
    (p : ConstructionLevel ψ u n) :
    ∃ q : ConstructionLevel ψ u (n + 1), Nonempty (Refinement p.level q.level) := by
  classical
  obtain ⟨c⟩ := exists_plan hmono hu ht hs p.level.len_pos hfav n
  let a := p.level
  let good (y : ℝ) := ∃ m ≥ n, ∃ w : Word (m + 1), Set.Icc y (y + c.childLen) ⊆ target ψ w
  have hp (i : Fin a.count) :
      ∃ pts : Fin c.count → ℝ,
        (∀ j, Set.Icc (pts j) (pts j + c.childLen) ⊆ a.box i ∧ good (pts j)) ∧
        ∀ j k, j ≤ k → c.stepSize * ((k.val : ℝ) - j.val) ≤ pts k - pts j := by
    apply numbered_packing a.len_pos c.step_pos c.child_pos c.step_small c.narrow c.small_bad
    · intro x hx hgood
      have h₁ := hx.1
      have h₂ := hx.2
      have hpos := a.len_pos
      have hbox : x ∈ a.box i := ⟨by linarith, by linarith⟩
      have hunit := p.inside i i.prop hbox
      have hzero : 0 ≤ a.start i := (p.inside i i.prop
        ⟨le_rfl, le_add_of_nonneg_right a.len_pos.le⟩).1
      exact c.near x ⟨by linarith, hunit.2⟩ hgood
    · exact c.budget
  choose pts hpts hsep using hp
  have hb : 0 < c.count := by have := c.two_le; omega
  let q : Level := ⟨a.count * c.count, Nat.mul_pos a.count_pos hb, c.childLen, c.child_pos,
    fun i => if h : i < a.count * c.count then
      pts ⟨i / c.count, (Nat.div_lt_iff_lt_mul hb).mpr h⟩ ⟨i % c.count, Nat.mod_lt _ hb⟩ else 0⟩
  have hpos (i : ℕ) (hi : i < q.count) :
      q.start i = pts ⟨i / c.count, (Nat.div_lt_iff_lt_mul hb).mpr hi⟩
        ⟨i % c.count, Nat.mod_lt _ hb⟩ := by simp only [q, dif_pos hi]
  have hboxes (i : ℕ) (hi : i < q.count) :
      q.box i ⊆ a.box (i / c.count) ∧ good (q.start i) := by
    unfold Level.box at ⊢
    rw [hpos i hi]
    exact hpts _ _
  have hsmall : q.len ≤ a.len / 2 := by
    change c.childLen ≤ p.level.len / 2
    have h := c.narrow
    have h' := c.step_small
    have hp' := p.level.len_pos
    linarith
  have hqweight : 1 / (q.count : ℝ) ≤ q.len ^ u := by
    have hc : (c.count : ℝ) ≤ q.count := by
      exact_mod_cast Nat.le_mul_of_pos_left c.count a.count_pos
    exact (one_div_le_one_div_of_le (by exact_mod_cast hb) hc).trans c.weight
  refine ⟨⟨q, fun i hi =>
    (hboxes i hi).1.trans (p.inside _ ((Nat.div_lt_iff_lt_mul hb).mpr hi)), hqweight, ?_⟩, ?_⟩
  · intro i hi K hK
    obtain ⟨m, hm, w, hw⟩ := (hboxes i hi).2
    exact ⟨m, (show K ≤ n by omega).trans hm, w, hw⟩
  · refine ⟨⟨c.count, c.two_le, rfl, c.stepSize, c.step_pos, hsmall,
      c.narrow, c.enough, fun i hi => (hboxes i hi).1, ?_⟩⟩
    intro i j hj hpar hij
    have hi := hij.trans hj
    rw [hpos i hi, hpos j hj]
    have heq : (⟨i / c.count, (Nat.div_lt_iff_lt_mul hb).mpr hi⟩ : Fin a.count) =
        ⟨j / c.count, (Nat.div_lt_iff_lt_mul hb).mpr hj⟩ := Fin.ext hpar
    rw [heq]
    have hmod : i % c.count ≤ j % c.count := by
      have hi' := Nat.mod_add_div i c.count
      have hj' := Nat.mod_add_div j c.count
      rw [hpar] at hi'
      omega
    have hdist : ((j % c.count : ℕ) : ℝ) - ((i % c.count : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
      have hi' := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div i c.count)
      have hj' := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div j c.count)
      rw [hpar] at hi'
      push_cast at hi' hj'
      linarith
    rw [← hdist]
    exact hsep ⟨j / c.count, (Nat.div_lt_iff_lt_mul hb).mpr hj⟩
      ⟨i % c.count, Nat.mod_lt _ hb⟩ ⟨j % c.count, Nat.mod_lt _ hb⟩ (show i % c.count ≤ j % c.count from hmod)

/-- Favorable power-law scales give the matching lower bound via a
Hölder decoding of nested target intervals. -/
theorem lower_of_frequently_power {ψ : ℕ → ℝ} (hmono : Antitone ψ) {u : ℝ≥0} {t : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hs : (u : ℝ) * (1 + t) < 1)
    (hfav : ∃ᶠ q : ℕ in atTop, (q : ℝ) ^ (-t) ≤ ψ q) :
    (u : ℝ≥0∞) ≤ dimH (approxSet ψ) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hu1 : u ≤ 1 := by exact_mod_cast (show (u : ℝ) ≤ 1 by nlinarith)
  let states := Nat.rec (motive := fun n => ConstructionLevel ψ (u : ℝ) n)
    (initial ψ u) (fun _ p => (extend hmono huR ht hs hfav p).choose)
  let L (n : ℕ) := (states n).level
  let next (n : ℕ) : Refinement (L n) (L (n + 1)) :=
    Classical.choice ((extend hmono huR ht hs hfav (states n)).choose_spec)
  apply dim_ge_of_refinements L next (approxSet ψ) hu hu1 rfl (fun n => (states n).weight)
  intro z hz K
  obtain ⟨i, hi, hz'⟩ := hz (K + 1)
  obtain ⟨n, hn, w, hw⟩ := (states (K + 1)).valid i hi K (by omega)
  exact ⟨n, hn, w, hw hz'⟩

end
end RevisedTanZhou
end

-- ===== from lean/Conjectures/RevisedTanZhou.lean =====
section
/-!
# The revised Tan–Zhou conjecture

The lower order is an extended nonnegative real, so the same theorem
includes infinite lower order and the zero-dimension conclusion.
-/

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace RevisedTanZhou
noncomputable section

def orderAt (ψ : ℕ → ℝ) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (ψ q) / Real.log (q : ℝ))

def lowerOrder (ψ : ℕ → ℝ) : ℝ≥0∞ := liminf (orderAt ψ) atTop

private theorem power_le_iff {q : ℕ} (hq : 2 ≤ q) {z t : ℝ} (hz : 0 < z) :
    z ≤ (q : ℝ) ^ (-t) ↔ t ≤ -Real.log z / Real.log (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  rw [← Real.log_le_log_iff hz (Real.rpow_pos_of_pos hq0 _),
    Real.log_rpow hq0, le_div_iff₀ hlog]
  constructor <;> intro h <;> linarith

private theorem le_power_iff {q : ℕ} (hq : 2 ≤ q) {z t : ℝ} (hz : 0 < z) :
    (q : ℝ) ^ (-t) ≤ z ↔ -Real.log z / Real.log (q : ℝ) ≤ t := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hq0 _) hz,
    Real.log_rpow hq0, div_le_iff₀ hlog]
  constructor <;> intro h <;> linarith

theorem eventually_power_of_lt_order {ψ : ℕ → ℝ} (hψ : ∀ q, ψ q ∈ Ioc (0 : ℝ) 1)
    {t : ℝ} (ht : ENNReal.ofReal t < lowerOrder ψ) :
    ∀ᶠ q : ℕ in atTop, ψ q ≤ (q : ℝ) ^ (-t) := by
  filter_upwards [eventually_lt_of_lt_liminf ht, eventually_ge_atTop (2 : ℕ)] with q hq hq2
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hnonneg : 0 ≤ -Real.log (ψ q) / Real.log (q : ℝ) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hψ q).1.le (hψ q).2))
      (Real.log_nonneg (by linarith))
  exact (power_le_iff hq2 (hψ q).1).mpr ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp hq.le)

theorem frequently_power_of_order_lt {ψ : ℕ → ℝ} (hψ : ∀ q, ψ q ∈ Ioc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (hord : lowerOrder ψ < ENNReal.ofReal t) :
    ∃ᶠ q : ℕ in atTop, (q : ℝ) ^ (-t) ≤ ψ q := by
  have hfreq : ∃ᶠ q : ℕ in atTop, orderAt ψ q < ENNReal.ofReal t := by
    exact frequently_lt_of_liminf_lt (by isBoundedDefault) hord
  exact (hfreq.and_eventually (eventually_ge_atTop (2 : ℕ))).mono fun q ⟨hq, hq2⟩ =>
    (le_power_iff hq2 (hψ q).1).mpr ((ENNReal.ofReal_lt_ofReal_iff ht).mp hq).le

private theorem dim_le_one (ψ : ℕ → ℝ) : dimH (approxSet ψ) ≤ 1 :=
  (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ

private theorem threshold_eq {T : ℝ} (hT : 0 ≤ T) :
    ((1 : ℝ≥0∞) + ENNReal.ofReal T)⁻¹ = ENNReal.ofReal (1 / (1 + T)) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (by norm_num) hT, ENNReal.ofReal_one]

/-- The exact dimension for the monotone approximation function in Lee's
revised conjecture, with the standard unreduced Lüroth denominators. -/
theorem revised_tan_zhou {ψ : ℕ → ℝ} (hψ : ∀ q, ψ q ∈ Ioc (0 : ℝ) 1)
    (hmono : Antitone ψ) : dimH (approxSet ψ) = (1 + lowerOrder ψ)⁻¹ := by
  by_cases hinf : lowerOrder ψ = ∞
  · simp only [hinf, add_top, ENNReal.inv_top]
    apply le_antisymm _ bot_le
    by_contra! hpos
    obtain ⟨s, hs, hsd⟩ := exists_between hpos
    lift s to ℝ≥0 using (hsd.trans_le (dim_le_one ψ)).ne_top
    have hsNN : 0 < s := ENNReal.coe_lt_coe.mp hs
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hsNN
    let t := 1 / (s : ℝ)
    have ht : ENNReal.ofReal t < lowerOrder ψ := by rw [hinf]; exact ENNReal.ofReal_lt_top
    have hc : 1 < (s : ℝ) * (1 + t) := by dsimp [t]; field_simp; nlinarith
    have hz := hausdorff_zero_of_eventually_power hsR hc (eventually_power_of_lt_order hψ ht)
    exact ENNReal.zero_ne_top (hz.symm.trans (hausdorffMeasure_of_lt_dimH hsd))
  · let T := (lowerOrder ψ).toReal
    have hT : 0 ≤ T := ENNReal.toReal_nonneg
    have hord : lowerOrder ψ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hinf).symm
    rw [hord, threshold_eq hT]
    apply le_antisymm
    · by_contra! hbad
      obtain ⟨s, h₁, h₂⟩ := exists_between hbad
      lift s to ℝ≥0 using (h₂.trans_le (dim_le_one ψ)).ne_top
      have hsNN : 0 < s := ENNReal.coe_lt_coe.mp (lt_of_le_of_lt bot_le h₁)
      have hs : 0 < (s : ℝ) := by exact_mod_cast hsNN
      have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast h₂.le.trans (dim_le_one ψ)
      have h₁' : 1 / (1 + T) < (s : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hs).mp
        (by simpa using h₁)
      let b := 1 / (s : ℝ) - 1
      have hb : 0 ≤ b := by
        dsimp [b]
        have hh : (1 : ℝ) ≤ 1 / (s : ℝ) := (le_div_iff₀ hs).mpr (by simpa using hs1)
        linarith
      have hbT : b < T := by
        dsimp [b]
        have hh := (div_lt_iff₀ (by positivity : 0 < 1 + T)).mp h₁'
        have h := (div_lt_iff₀ hs).mpr (by linarith : 1 < (1 + T) * (s : ℝ))
        linarith
      let t := (b + T) / 2
      have htT : t < T := by dsimp [t]; linarith
      have htb : b < t := by dsimp [t]; linarith
      have hc : 1 < (s : ℝ) * (1 + t) := by
        dsimp [b] at htb
        have hh : 1 / (s : ℝ) < 1 + t := by linarith
        linarith [(div_lt_iff₀ hs).mp hh]
      have hord' : ENNReal.ofReal t < lowerOrder ψ := by
        rw [hord]
        exact (ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt (hbT))).mpr htT
      have hz := hausdorff_zero_of_eventually_power hs hc (eventually_power_of_lt_order hψ hord')
      exact ENNReal.zero_ne_top (hz.symm.trans (hausdorffMeasure_of_lt_dimH h₂))
    · by_contra! hbad
      obtain ⟨u, h₁, h₂⟩ := exists_between hbad
      lift u to ℝ≥0 using (h₂.trans ENNReal.ofReal_lt_top).ne
      have hu : 0 < u := ENNReal.coe_lt_coe.mp (lt_of_le_of_lt bot_le h₁)
      have huR : 0 < (u : ℝ) := by exact_mod_cast hu
      have h₂' : (u : ℝ) < 1 / (1 + T) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
        (by simpa using h₂)
      let b := 1 / (u : ℝ) - 1
      have hTb : T < b := by
        dsimp [b]
        have hh := (lt_div_iff₀ (by positivity : 0 < 1 + T)).mp h₂'
        have h := (lt_div_iff₀ huR).mpr (by linarith : (1 + T) * (u : ℝ) < 1)
        linarith
      let t := (T + b) / 2
      have hTt : T < t := by dsimp [t]; linarith
      have htb : t < b := by dsimp [t]; linarith
      have ht : 0 < t := hT.trans_lt hTt
      have hc : (u : ℝ) * (1 + t) < 1 := by
        dsimp [b] at htb
        have hh : 1 + t < 1 / (u : ℝ) := by linarith
        linarith [(lt_div_iff₀ huR).mp hh]
      have hfreq := frequently_power_of_order_lt hψ ht (by
        rw [hord]
        exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr hTt)
      exact (not_le_of_gt h₁) (lower_of_frequently_power hmono hu ht.le hc hfreq)

end
end RevisedTanZhou
end

namespace RevisedTanZhouBridge
open GravgaardLeeLargeLuroth

lemma term_eq (a : ℕ → ℕ) (i : ℕ) :
    sourceTerm (fun i => a i + 2) i = 1 / (Prove2MeRevisedTanZhou.Q a i : ℝ) := by
  unfold sourceTerm Prove2MeRevisedTanZhou.Q Prove2MeRevisedTanZhou.scale
  push_cast
  rw [mul_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  ring

lemma width_term (a : ℕ → ℕ) (i : ℕ) :
    (∏ j ∈ Finset.range i, width (a j)) / (a i : ℝ) = sourceTerm a i := by
  simp only [sourceTerm, width, div_eq_mul_inv, one_mul]
  rw [mul_inv, ← Finset.prod_inv_distrib]
  exact mul_comm _ _

lemma truncation_eq (a : ℕ → ℕ) (n : ℕ) :
    truncation (fun i => a i + 2) n = Prove2MeRevisedTanZhou.center a n := by
  unfold truncation Prove2MeRevisedTanZhou.center
  apply Finset.sum_congr rfl
  intro i _
  rw [width_term, term_eq]

lemma value_eq (a : ℕ → ℕ) :
    GravgaardLeeLargeLuroth.value (fun i => a i + 2) = Prove2MeRevisedTanZhou.value a := by
  have h := value_hasSum (fun i => a i + 2) (fun i => by omega)
  unfold Prove2MeRevisedTanZhou.value
  rw [← h.tsum_eq]
  exact tsum_congr (term_eq a)

lemma set_eq (ψ : ℕ → ℝ) :
    Prove2MeRevisedTanZhou.approximatedSet ψ = RevisedTanZhou.approxSet ψ := by
  ext x
  rw [RevisedTanZhou.mem_approxSet_iff]
  unfold Prove2MeRevisedTanZhou.approximatedSet
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, a, hv, h⟩
    refine ⟨a, by rw [value_eq]; exact hv, fun N => ?_⟩
    obtain ⟨n, hn, hlt⟩ := h N
    refine ⟨n, hn, ?_⟩
    rw [truncation_eq, RevisedTanZhou.prefix_Q_formula]
    simpa [Prove2MeRevisedTanZhou.Q, Prove2MeRevisedTanZhou.scale] using hlt
  · rintro ⟨a, hv, h⟩
    refine ⟨?_, a, by rw [← value_eq]; exact hv, fun N => ?_⟩
    · rw [← hv]; exact value_mem _ (fun i => by omega)
    obtain ⟨n, hn, hlt⟩ := h N
    refine ⟨n, hn, ?_⟩
    rw [truncation_eq, RevisedTanZhou.prefix_Q_formula] at hlt
    simpa [Prove2MeRevisedTanZhou.Q, Prove2MeRevisedTanZhou.scale] using hlt

end RevisedTanZhouBridge

open Prove2MeRevisedTanZhou

open scoped BigOperators

theorem solution (ψ : ℕ → ℝ) (_hψ : ∀ q, ψ q ∈ Set.Ioc (0:ℝ) 1) (_hmono : Antitone ψ) :
    dimH (approximatedSet ψ) = (1+lowerOrder ψ)⁻¹ := by
  rw [RevisedTanZhouBridge.set_eq]
  exact RevisedTanZhou.revised_tan_zhou _hψ _hmono
