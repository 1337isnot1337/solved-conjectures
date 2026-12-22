import Mathlib
import Definitions.Def_Prove2MeSymmetricFourTileDensity

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/SymmetricFourPointResult.lean (SymmetricFourPoint*
and NonmixedGapDensity files), curated by OpenAI Codex and Cinna Davis. The statement is Conjecture
1 of Natalchenko and Sagdeev (its packing part is the 2004 Liu-Zhu conjecture). Used under the MIT License:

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

Changes for Prove2Me: imports removed and each module wrapped in a `section`; no other change to
the source. New for this port: the namespace `SFBridge` (one-sided densities on
[0,N) are controlled by uniform window bounds exactly as the repository's symmetric densities;
periodic sets have one-sided density count/period; the platform's `Packs`/`Covers` are the
repository's `IsPacking`/`IsCovering`), four repository bound theorems restated with the same proofs
for the one-sided densities (`odd_packing_upperDensity_one`, `odd_covering_lowerDensity_one`,
`packing_upper_quarter_one`, `covering_lower_quarter_one`), and the final theorem `solution`.
-/

-- ===== from lean/Conjectures/SymmetricFourPoint.lean =====
section
/-!
# Symmetric four-point translates

The centers are represented by a nonnegative integer-valued function on `ℤ`.
Allowing multiplicities makes the local obstruction stronger than the version
for sets. `multiplicity x a b t` counts the copies of `{0,a,b,a+b}` covering `t`.

The finite obstruction below is the combinatorial part of the packing and
covering theorem. Density consequences and attaining constructions are separate
obligations; this module does not replace either with an assumption.
-/

namespace SymmetricFourPoint

def pair (x : ℤ → ℤ) (a t : ℤ) : ℤ := x t + x (t - a)

def multiplicity (x : ℤ → ℤ) (a b t : ℤ) : ℤ :=
  pair x a t + pair x a (t - b)

theorem pair_nonneg {x : ℤ → ℤ} (hx : ∀ t, 0 ≤ x t) (a t : ℤ) :
    0 ≤ pair x a t := add_nonneg (hx _) (hx _)

theorem multiplicity_nonneg {x : ℤ → ℤ} (hx : ∀ t, 0 ≤ x t) (a b t : ℤ) :
    0 ≤ multiplicity x a b t :=
  add_nonneg (pair_nonneg hx _ _) (pair_nonneg hx _ _)

theorem multiplicity_swap (x : ℤ → ℤ) (a b t : ℤ) :
    multiplicity x a b t = multiplicity x b a t := by
  have hab : t - b - a = t - a - b := by ring
  simp only [multiplicity, pair, hab]
  ring

theorem pair_zero_of_change {x : ℤ → ℤ} (hx : ∀ t, 0 ≤ x t)
    (a b t : ℤ) (ht : multiplicity x a b t ≤ 1)
    (hb : multiplicity x a b (t + b) ≤ 1)
    (hchange : pair x b t ≠ pair x b (t + b)) : pair x a t = 0 := by
  have h0 := hx t
  have h1 := hx (t - a)
  have h2 := hx (t - b)
  have h3 := hx (t - b - a)
  have h4 := hx (t + b)
  have h5 := hx (t + b - a)
  simp only [multiplicity, pair, add_sub_cancel_right] at ht hb hchange ⊢
  omega

theorem center_of_two_flags {x : ℤ → ℤ} (hx : ∀ t, 0 ≤ x t)
    (a b t : ℤ) (ht : multiplicity x a b t = 1)
    (ha : pair x a t = 1) (hb : pair x b t = 1) : x t = 1 := by
  have h0 := hx t
  have h1 := hx (t - a)
  have h2 := hx (t - b)
  have h3 := hx (t - b - a)
  simp only [multiplicity, pair] at ht ha hb
  omega

theorem alternating_chain (f : ℕ → ℤ) (n : ℕ)
    (h : ∀ k < n, f (k + 1) + f k = 1) :
    f n = if n % 2 = 0 then f 0 else 1 - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => h k (by omega))
    have hs := h n (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn' : (n + 1) % 2 = 1 := by omega
      simp only [hn, ↓reduceIte] at hp
      simp only [hn', one_ne_zero, ↓reduceIte]
      omega
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp only [hn, one_ne_zero, ↓reduceIte] at hp
      simp only [hn', ↓reduceIte]
      omega

theorem alternating_chain_odd (f : ℕ → ℤ) (n : ℕ) (hn : n % 2 = 1)
    (h : ∀ k < n, f (k + 1) + f k = 1) : f n + f 0 = 1 := by
  have hh := alternating_chain f n h
  simp only [hn, one_ne_zero, ↓reduceIte] at hh
  omega

/-- Two incommensurate-looking finite recurrences cannot both persist when
the number of antiperiods is odd. No periodic extension is assumed. -/
theorem initial_change (a b : ℕ) (ha : 0 < a) (hb : b % 2 = 1)
    (f : ℕ → ℤ) (h : ∀ n < a * b, f (n + a) + f n = 1) :
    ∃ j < a, f j ≠ f (j + b) := by
  by_contra hn
  have heq : ∀ j < a, f (j + b) = f j := by
    intro j hj
    by_contra hj'
    exact hn ⟨j, hj, Ne.symm hj'⟩
  have hperiod : ∀ n, n + b ≤ a * b → f (n + b) = f n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn'
      by_cases hna : n < a
      · exact heq n hna
      · have han : a ≤ n := by omega
        have hm : n - a < n := by omega
        have hmb : n - a + b ≤ a * b := by omega
        have hi := ih (n - a) hm hmb
        have hleft := h (n - a) (by omega)
        have hright := h (n - a + b) (by omega)
        have hnadd : n - a + a = n := by omega
        have hnbadd : n - a + b + a = n + b := by omega
        rw [hnadd] at hleft
        rw [hnbadd] at hright
        omega
  have hmult : ∀ k ≤ a, f (k * b) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hp := hperiod (k * b) (by nlinarith)
      simpa only [Nat.succ_mul] using hp.trans hi
  have halt := alternating_chain_odd (fun k => f (k * a)) b hb (by
    intro k hk
    have ht := h (k * a) (by nlinarith)
    simpa only [Nat.add_mul, Nat.one_mul] using ht)
  have he := hmult a le_rfl
  rw [Nat.mul_comm b a] at halt
  simp only [Nat.zero_mul] at halt
  omega

theorem change_propagates (a b p : ℕ) (_ha : 0 < a)
    (hp : p + a = a * b + b) (f : ℕ → ℤ)
    (h : ∀ n < p, f (n + a) + f n = 1)
    (j : ℕ) (hj : j < a) (hchange : f j ≠ f (j + b)) :
    ∀ k < b, f (j + k * a) ≠ f (j + k * a + b) := by
  intro k
  induction k with
  | zero => intro _; simpa using hchange
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    have hleft := h (j + k * a) (by nlinarith)
    have hright := h (j + k * a + b) (by nlinarith)
    have heq1 : j + (k + 1) * a = j + k * a + a := by ring
    have heq2 : j + (k + 1) * a + b = j + k * a + b + a := by ring
    intro he
    have hfirst := congrArg f heq1
    have hsecond := congrArg f heq2
    omega

/-- A unified local obstruction. The exact-cover window has length
`p = a*b+b-a`; only the adjacent `a` sites on either side also need the
no-overlap assumption. -/
theorem local_obstruction (a b p : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (hp : p + a = a * b + b) (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t)
    (hexact : ∀ t : ℤ, 0 ≤ t → t < p → multiplicity x a b t = 1)
    (hbound : ∀ t : ℤ, -(a : ℤ) ≤ t → t < (p : ℤ) + a →
      multiplicity x a b t ≤ 1) : False := by
  let f : ℕ → ℤ := fun n => pair x b ((n : ℤ) - a)
  have habp : a * b < p := by omega
  have habp' : (a : ℤ) * b < (p : ℤ) := by exact_mod_cast habp
  have ha' : (0 : ℤ) < a := by omega
  have hb' : (0 : ℤ) < b := by omega
  have hrec : ∀ n < p, f (n + a) + f n = 1 := by
    intro n hn
    have hm := hexact n (by omega) (by omega)
    rw [multiplicity_swap x a b n] at hm
    have hn' : ((n + a : ℕ) : ℤ) - a = n := by omega
    simpa only [f, hn', multiplicity] using hm
  obtain ⟨j, hj, hchange⟩ := initial_change a b ha hbodd f
    (fun n hn => hrec n (by omega))
  let J : ℕ := j + (b - 1) * a
  let j₀ : ℤ := (j : ℤ) - a
  let i : ℤ := (J : ℤ) - a
  have hb1 : b - 1 + 1 = b := by omega
  have hJa : a ≤ J := by
    dsimp [J]
    have hbb : 1 ≤ b - 1 := by omega
    nlinarith
  have hJab : J < a * b := by dsimp [J]; nlinarith
  have hjlo : -(a : ℤ) ≤ j₀ := by dsimp [j₀]; omega
  have hjhi : j₀ < 0 := by dsimp [j₀]; omega
  have hilo : 0 ≤ i := by dsimp [i]; omega
  have hia : i + a < (p : ℤ) := by dsimp [i]; omega
  have hib : i + b < (p : ℤ) := by dsimp [i]; omega
  have hi : i < (p : ℤ) := by omega
  have hjb : j₀ + b < (p : ℤ) + a := by omega
  have hzerochange : pair x b j₀ ≠ pair x b (j₀ + b) := by
    simpa only [f, j₀, Nat.cast_add, sub_add_eq_add_sub] using hchange
  have hlast := change_propagates a b p ha hp f hrec j hj hchange
    (b - 1) (by omega)
  change f J ≠ f (J + b) at hlast
  have hlastchange : pair x b i ≠ pair x b (i + b) := by
    simpa only [f, i, Nat.cast_add, sub_add_eq_add_sub] using hlast
  have hyj : pair x a j₀ = 0 := pair_zero_of_change hx a b j₀
    (hbound _ hjlo (by omega)) (hbound _ (by omega) hjb) hzerochange
  have hyi : pair x a i = 0 := pair_zero_of_change hx a b i
    (hbound _ (by omega) (by omega))
    (hbound _ (by omega) (by omega)) hlastchange
  let g : ℕ → ℤ := fun k => pair x a (j₀ + (k : ℤ) * b)
  have hg : ∀ k < a, g (k + 1) + g k = 1 := by
    intro k hk
    let t : ℤ := j₀ + ((k + 1 : ℕ) : ℤ) * b
    have hk0 : (0 : ℤ) ≤ k := by omega
    have hk1 : ((k + 1 : ℕ) : ℤ) ≤ a := by omega
    have hkcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have htlo : 0 ≤ t := by dsimp [t]; nlinarith
    have hthi : t < p := by dsimp [t]; nlinarith
    have hm := hexact t htlo hthi
    change pair x a t + pair x a (t - b) = 1 at hm
    have htminus : t - b = j₀ + (k : ℤ) * b := by
      dsimp [t]
      ring
    rw [htminus] at hm
    exact hm
  have hgy := alternating_chain_odd g a haodd hg
  have hend : j₀ + (a : ℤ) * b = i + a := by
    have hbcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    dsimp [j₀, i, J]
    simp only [hbcast]
    ring
  have hyia : pair x a (i + a) = 1 := by
    simpa only [g, Nat.cast_zero, zero_mul, add_zero, hyj, hend] using hgy
  have hmi := hexact i hilo hi
  have hmia := hexact (i + a) (by omega) hia
  have hmib := hexact (i + b) (by omega) hib
  have hyib : pair x a (i + b) = 1 := by
    simpa only [multiplicity, add_sub_cancel_right, hyi, add_zero] using hmib
  have hzi : pair x b i = 0 := by
    apply pair_zero_of_change hx b a i
    · rw [← multiplicity_swap x a b i]
      omega
    · rw [← multiplicity_swap x a b (i + a)]
      omega
    · rw [hyi, hyia]
      omega
  have hzia : pair x b (i + a) = 1 := by
    rw [multiplicity_swap x a b (i + a)] at hmia
    simpa only [multiplicity, add_sub_cancel_right, hzi, add_zero] using hmia
  have hzib : pair x b (i + b) = 1 := by
    have hz0 := pair_nonneg hx b (i + b)
    have hz1 := pair_nonneg hx b (i + b - a)
    rw [multiplicity_swap x a b (i + b)] at hmib
    change pair x b (i + b) + pair x b (i + b - a) = 1 at hmib
    omega
  have hxia := center_of_two_flags hx a b (i + a)
    (hexact _ (by omega) hia) hyia hzia
  have hxib := center_of_two_flags hx a b (i + b)
    (hexact _ (by omega) hib) hyib hzib
  have hover := hbound (i + a + b) (by omega) (by omega)
  have hxlast := hx (i + a + b)
  have hxi := hx i
  have hsub : i + (a : ℤ) + b - a = i + b := by ring
  simp only [multiplicity, pair, hsub, add_sub_cancel_right, hxia, hxib] at hover
  omega

def packingLength (a b : ℕ) : ℕ := a * b + b - a

def coveringLength (a b : ℕ) : ℕ := a * b + b + a

/-- Every interval of `a*b+b-a` sites in a packing contains an uncovered site.
This applies to every pair of positive odd steps `a < b`; coprimality is not
needed for the obstruction. -/
theorem packing_uncovered (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t)
    (hpacking : ∀ t, multiplicity x a b t ≤ 1) (s : ℤ) :
    ∃ t : ℤ, s ≤ t ∧ t < s + packingLength a b ∧ multiplicity x a b t = 0 := by
  let z : ℤ → ℤ := fun t => x (s + t)
  have hz : ∀ t, 0 ≤ z t := fun t => hx _
  have htranslate : ∀ t, multiplicity z a b t = multiplicity x a b (s + t) := by
    intro t
    simp only [multiplicity, pair, z, add_sub_assoc]
  by_contra hn
  have hexact : ∀ t : ℤ, 0 ≤ t → t < packingLength a b →
      multiplicity z a b t = 1 := by
    intro t ht0 htp
    rw [htranslate]
    have hlo := multiplicity_nonneg hx a b (s + t)
    have hhi := hpacking (s + t)
    have hne : multiplicity x a b (s + t) ≠ 0 := by
      intro he
      exact hn ⟨s + t, by omega, by omega, he⟩
    omega
  apply local_obstruction a b (packingLength a b) ha hab haodd hbodd
      (by dsimp [packingLength]; omega) z hz hexact
  intro t _ _
  rw [htranslate]
  exact hpacking _

/-- No nonnegative family of translates covers `a*b+b+a` consecutive sites
exactly once. Outside the interval multiplicities are unrestricted. -/
theorem no_exact_cover_interval (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t) (s : ℤ) :
    ¬ (∀ t : ℤ, s ≤ t → t < s + coveringLength a b →
      multiplicity x a b t = 1) := by
  intro hexact
  let z : ℤ → ℤ := fun t => x (s + a + t)
  have hz : ∀ t, 0 ≤ z t := fun t => hx _
  have htranslate : ∀ t, multiplicity z a b t = multiplicity x a b (s + a + t) := by
    intro t
    simp only [multiplicity, pair, z, add_sub_assoc]
  have hp : packingLength a b + a = a * b + b := by
    dsimp [packingLength]
    omega
  have hpq : packingLength a b + a + a = coveringLength a b := by
    dsimp [coveringLength]
    omega
  apply local_obstruction a b (packingLength a b) ha hab haodd hbodd hp z hz
  · intro t ht0 htp
    rw [htranslate]
    apply hexact <;> omega
  · intro t ht0 htp
    rw [htranslate]
    have ht := hexact (s + a + t) (by omega) (by omega)
    omega

/-- Every interval of `a*b+b+a` sites in a covering contains an overlap. -/
theorem covering_overlap (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t)
    (hcover : ∀ t, 1 ≤ multiplicity x a b t) (s : ℤ) :
    ∃ t : ℤ, s ≤ t ∧ t < s + coveringLength a b ∧
      2 ≤ multiplicity x a b t := by
  by_contra hn
  apply no_exact_cover_interval a b ha hab haodd hbodd x hx s
  intro t hts htp
  have hlo := hcover t
  have hhi : multiplicity x a b t < 2 := by
    by_contra he
    exact hn ⟨t, hts, htp, by omega⟩
  omega

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointCounting.lean =====
section
/-! Finite interval estimates, uniform in the location of the interval. -/

namespace SymmetricFourPoint

def windowSum (f : ℤ → ℤ) (s : ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, f (s + j)

theorem windowSum_zero (f : ℤ → ℤ) (s : ℤ) : windowSum f s 0 = 0 := by
  simp [windowSum]

theorem windowSum_add (f : ℤ → ℤ) (s : ℤ) (n m : ℕ) :
    windowSum f s (n + m) = windowSum f s n + windowSum f (s + n) m := by
  simp only [windowSum, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

theorem windowSum_nonneg {f : ℤ → ℤ} (hf : ∀ t, 0 ≤ f t) (s : ℤ) (n : ℕ) :
    0 ≤ windowSum f s n := Finset.sum_nonneg (fun _ _ => hf _)

theorem windowSum_le {f : ℤ → ℤ} (hf : ∀ t, f t ≤ 1) (s : ℤ) (n : ℕ) :
    windowSum f s n ≤ n := by
  calc
    windowSum f s n ≤ ∑ _j ∈ Finset.range n, (1 : ℤ) :=
      Finset.sum_le_sum (fun _ _ => hf _)
    _ = n := by simp

theorem le_windowSum {f : ℤ → ℤ} (hf : ∀ t, 1 ≤ f t) (s : ℤ) (n : ℕ) :
    (n : ℤ) ≤ windowSum f s n := by
  calc
    (n : ℤ) = ∑ _j ∈ Finset.range n, (1 : ℤ) := by simp
    _ ≤ windowSum f s n := Finset.sum_le_sum (fun _ _ => hf _)

theorem windowSum_upper_of_zero {f : ℤ → ℤ} (hf : ∀ t, f t ≤ 1)
    (s : ℤ) (n : ℕ) (hzero : ∃ t : ℤ, s ≤ t ∧ t < s + n ∧ f t = 0) :
    windowSum f s n ≤ (n : ℤ) - 1 := by
  obtain ⟨t, ht0, htn, hft⟩ := hzero
  let j := (t - s).toNat
  have hjcast : (j : ℤ) = t - s := by dsimp [j]; omega
  have hj : j ∈ Finset.range n := by simp only [Finset.mem_range]; omega
  have hsum := Finset.single_le_sum (s := Finset.range n)
    (f := fun k : ℕ => 1 - f (s + k)) (fun k _ => by have := hf (s + k); omega) hj
  have hindex : s + (j : ℤ) = t := by omega
  rw [hindex, hft] at hsum
  have hid : (∑ k ∈ Finset.range n, (1 - f (s + k))) =
      (n : ℤ) - windowSum f s n := by simp [windowSum, Finset.sum_sub_distrib]
  rw [hid] at hsum
  omega

theorem windowSum_lower_of_two {f : ℤ → ℤ} (hf : ∀ t, 1 ≤ f t)
    (s : ℤ) (n : ℕ) (htwo : ∃ t : ℤ, s ≤ t ∧ t < s + n ∧ 2 ≤ f t) :
    (n : ℤ) + 1 ≤ windowSum f s n := by
  obtain ⟨t, ht0, htn, hft⟩ := htwo
  let j := (t - s).toNat
  have hjcast : (j : ℤ) = t - s := by dsimp [j]; omega
  have hj : j ∈ Finset.range n := by simp only [Finset.mem_range]; omega
  have hsum := Finset.single_le_sum (s := Finset.range n)
    (f := fun k : ℕ => f (s + k) - 1) (fun k _ => by have := hf (s + k); omega) hj
  have hindex : s + (j : ℤ) = t := by omega
  rw [hindex] at hsum
  have hid : (∑ k ∈ Finset.range n, (f (s + k) - 1)) =
      windowSum f s n - (n : ℤ) := by simp [windowSum, Finset.sum_sub_distrib]
  rw [hid] at hsum
  omega

theorem windowSum_blocks_upper {f : ℤ → ℤ} (hf : ∀ t, f t ≤ 1)
    (p : ℕ) (hp : 0 < p)
    (hblock : ∀ s, windowSum f s p ≤ (p : ℤ) - 1) (s : ℤ) (n : ℕ) :
    (p : ℤ) * windowSum f s n ≤ ((p : ℤ) - 1) * n + (p - 1 : ℤ) := by
  have hfull : ∀ q : ℕ, windowSum f s (q * p) ≤ (q : ℤ) * ((p : ℤ) - 1) := by
    intro q
    induction q with
    | zero => simp [windowSum]
    | succ q ih =>
      rw [Nat.succ_mul, windowSum_add]
      have hb := hblock (s + (q * p : ℕ))
      push_cast at hb ⊢
      nlinarith
  have hd : n / p * p + n % p = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n p
  have hr : n % p < p := Nat.mod_lt n hp
  have hsplit := windowSum_add f s (n / p * p) (n % p)
  rw [hd] at hsplit
  have hq := hfull (n / p)
  have hrest := windowSum_le hf (s + (n / p * p : ℕ)) (n % p)
  have hd' : ((n / p : ℕ) : ℤ) * p + (n % p : ℕ) = (n : ℤ) := by exact_mod_cast hd
  have hr' : ((n % p : ℕ) : ℤ) < (p : ℤ) := by omega
  have hp' : (0 : ℤ) < p := by omega
  nlinarith

theorem windowSum_blocks_lower {f : ℤ → ℤ} (hf : ∀ t, 1 ≤ f t)
    (p : ℕ) (hp : 0 < p)
    (hblock : ∀ s, (p : ℤ) + 1 ≤ windowSum f s p) (s : ℤ) (n : ℕ) :
    ((p : ℤ) + 1) * n - (p - 1 : ℤ) ≤ (p : ℤ) * windowSum f s n := by
  have hfull : ∀ q : ℕ, (q : ℤ) * ((p : ℤ) + 1) ≤ windowSum f s (q * p) := by
    intro q
    induction q with
    | zero => simp [windowSum]
    | succ q ih =>
      rw [Nat.succ_mul, windowSum_add]
      have hb := hblock (s + (q * p : ℕ))
      push_cast at hb ⊢
      nlinarith
  have hd : n / p * p + n % p = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n p
  have hr : n % p < p := Nat.mod_lt n hp
  have hsplit := windowSum_add f s (n / p * p) (n % p)
  rw [hd] at hsplit
  have hq := hfull (n / p)
  have hrest := le_windowSum hf (s + (n / p * p : ℕ)) (n % p)
  have hd' : ((n / p : ℕ) : ℤ) * p + (n % p : ℕ) = (n : ℤ) := by exact_mod_cast hd
  have hr' : ((n % p : ℕ) : ℤ) < (p : ℤ) := by omega
  have hp' : (0 : ℤ) < p := by omega
  nlinarith

theorem windowSum_shift_bounds {f : ℤ → ℤ} (hlo : ∀ t, 0 ≤ f t)
    (hhi : ∀ t, f t ≤ 1) (s : ℤ) (n d : ℕ) :
    windowSum f s n - d ≤ windowSum f (s + d) n ∧
      windowSum f (s + d) n ≤ windowSum f s n + d := by
  have h1 := windowSum_add f s n d
  have h2 := windowSum_add f s d n
  rw [Nat.add_comm d n] at h2
  have h3 := windowSum_nonneg hlo s d
  have h4 := windowSum_le hhi s d
  have h5 := windowSum_nonneg hlo (s + n) d
  have h6 := windowSum_le hhi (s + n) d
  omega

theorem windowSum_sub_shift_bounds {f : ℤ → ℤ} (hlo : ∀ t, 0 ≤ f t)
    (hhi : ∀ t, f t ≤ 1) (s : ℤ) (n d : ℕ) :
    windowSum f s n - d ≤ windowSum f (s - d) n ∧
      windowSum f (s - d) n ≤ windowSum f s n + d := by
  have hs := windowSum_shift_bounds hlo hhi (s - d) n d
  simp only [sub_add_cancel] at hs
  omega

theorem windowSum_multiplicity (x : ℤ → ℤ) (a b : ℕ) (s : ℤ) (n : ℕ) :
    windowSum (multiplicity x a b) s n =
      windowSum x s n + windowSum x (s - a) n +
        windowSum x (s - b) n + windowSum x (s - (a + b : ℕ)) n := by
  simp only [windowSum, multiplicity, pair, Finset.sum_add_distrib]
  have h1 : (∑ j ∈ Finset.range n, x (s + j - a)) =
      ∑ j ∈ Finset.range n, x (s - a + j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have h2 : (∑ j ∈ Finset.range n, x (s + j - b)) =
      ∑ j ∈ Finset.range n, x (s - b + j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have h3 : (∑ j ∈ Finset.range n, x (s + j - b - a)) =
      ∑ j ∈ Finset.range n, x (s - (a + b : ℕ) + j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  rw [h1, h2, h3]
  ring

theorem windowSum_multiplicity_bounds {x : ℤ → ℤ} (hlo : ∀ t, 0 ≤ x t)
    (hhi : ∀ t, x t ≤ 1) (a b : ℕ) (s : ℤ) (n : ℕ) :
    4 * windowSum x s n - 2 * (a + b : ℤ) ≤ windowSum (multiplicity x a b) s n ∧
      windowSum (multiplicity x a b) s n ≤ 4 * windowSum x s n + 2 * (a + b : ℤ) := by
  have ha := windowSum_sub_shift_bounds hlo hhi s n a
  have hb := windowSum_sub_shift_bounds hlo hhi s n b
  have hab := windowSum_sub_shift_bounds hlo hhi s n (a + b)
  rw [windowSum_multiplicity]
  push_cast at hab ⊢
  constructor <;> omega

/-- A uniform finite upper bound on every packing's center count. -/
theorem packing_count_bound (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t)
    (hpacking : ∀ t, multiplicity x a b t ≤ 1) (s : ℤ) (n : ℕ) :
    4 * (packingLength a b : ℤ) * windowSum x s n ≤
      ((packingLength a b : ℤ) - 1) * n +
        2 * (packingLength a b : ℤ) * (a + b : ℤ) + packingLength a b - 1 := by
  have hp : 0 < packingLength a b := by dsimp [packingLength]; omega
  have hbits : ∀ t, x t ≤ 1 := by
    intro t
    have h0 := hx (t - a)
    have h1 := hx (t - b)
    have h2 := hx (t - b - a)
    have hp := hpacking t
    simp only [multiplicity, pair] at hp
    omega
  have hblock : ∀ s, windowSum (multiplicity x a b) s (packingLength a b) ≤
      (packingLength a b : ℤ) - 1 := by
    intro s
    apply windowSum_upper_of_zero hpacking
    exact packing_uncovered a b ha hab haodd hbodd x hx hpacking s
  have hs := windowSum_blocks_upper hpacking (packingLength a b) hp hblock s n
  have hm := (windowSum_multiplicity_bounds hx hbits a b s n).1
  have hp' : (0 : ℤ) < packingLength a b := by omega
  nlinarith

/-- A uniform finite lower bound on every covering's center count. Indicator
centers are bounded by one; overlapping translates are fully allowed. -/
theorem covering_count_bound (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (x : ℤ → ℤ) (hx : ∀ t, 0 ≤ x t) (hbits : ∀ t, x t ≤ 1)
    (hcover : ∀ t, 1 ≤ multiplicity x a b t) (s : ℤ) (n : ℕ) :
    ((coveringLength a b : ℤ) + 1) * n -
        2 * (coveringLength a b : ℤ) * (a + b : ℤ) - (coveringLength a b - 1 : ℤ) ≤
      4 * (coveringLength a b : ℤ) * windowSum x s n := by
  have hp : 0 < coveringLength a b := by dsimp [coveringLength]; omega
  have hblock : ∀ s, (coveringLength a b : ℤ) + 1 ≤
      windowSum (multiplicity x a b) s (coveringLength a b) := by
    intro s
    apply windowSum_lower_of_two hcover
    exact covering_overlap a b ha hab haodd hbodd x hx hcover s
  have hs := windowSum_blocks_lower hcover (coveringLength a b) hp hblock s n
  have hm := (windowSum_multiplicity_bounds hx hbits a b s n).2
  have hp' : (0 : ℤ) < coveringLength a b := by omega
  nlinarith

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointConstructions.lean =====
section
/-! Explicit finite rectangle constructions for the attaining periodic sets. -/

namespace SymmetricFourPoint

def rectangleCode (u i j e f : ℕ) : ℕ := (2 * i + e) + 2 * u * (2 * j + f)

def centerCode (u i j : ℕ) : ℕ := 2 * i + 4 * u * j

theorem rectangleCode_eq (u i j e f : ℕ) :
    rectangleCode u i j e f = centerCode u i j + e + 2 * u * f := by
  simp only [rectangleCode, centerCode]
  ring

theorem rectangleCode_lt (u v i j e f : ℕ) (hi : i < u) (hj : j < v)
    (he : e < 2) (hf : f < 2) : rectangleCode u i j e f < 4 * u * v := by
  have hc : 2 * i + e < 2 * u := by omega
  have hr : 2 * j + f < 2 * v := by omega
  have hm := Nat.mul_le_mul_left (2 * u) (show 2 * j + f + 1 ≤ 2 * v by omega)
  dsimp [rectangleCode]
  nlinarith

theorem rectangleCode_injective (u i j e f i' j' e' f' : ℕ) (hu : 0 < u)
    (hi : i < u) (hi' : i' < u) (he : e < 2) (hf : f < 2)
    (he' : e' < 2) (hf' : f' < 2)
    (h : rectangleCode u i j e f = rectangleCode u i' j' e' f') :
    i = i' ∧ j = j' ∧ e = e' ∧ f = f' := by
  have hc : 2 * i + e < 2 * u := by omega
  have hc' : 2 * i' + e' < 2 * u := by omega
  have hm := congrArg (fun r => r % (2 * u)) h
  simp only [rectangleCode, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at hm
  have hii : i = i' := by omega
  have hee : e = e' := by omega
  have hrr : 2 * j + f = 2 * j' + f' := by dsimp [rectangleCode] at h; nlinarith
  exact ⟨hii, by omega, hee, by omega⟩

theorem rectangleCode_surjective (u v : ℕ) (hu : 0 < u) (r : ℕ)
    (hr : r < 4 * u * v) :
    ∃ i < u, ∃ j < v, ∃ e < 2, ∃ f < 2, rectangleCode u i j e f = r := by
  let c := r % (2 * u)
  let d := r / (2 * u)
  have hw : 0 < 2 * u := by omega
  have hc : c < 2 * u := Nat.mod_lt _ hw
  have hd : d < 2 * v := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    nlinarith
  refine ⟨c / 2, by omega, d / 2, by omega, c % 2, Nat.mod_lt _ (by omega),
    d % 2, Nat.mod_lt _ (by omega), ?_⟩
  have hmain : c + 2 * u * d = r := Nat.mod_add_div _ _
  have hcol := Nat.mod_add_div c 2
  have hrow := Nat.mod_add_div d 2
  dsimp [rectangleCode]
  nlinarith

theorem centerCode_small (u v i j : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hi : i < u) (hj : j < v) : centerCode u i j + 1 < 4 * u * v := by
  have hm := Nat.mul_le_mul_left (4 * u) (show j + 1 ≤ v by omega)
  dsimp [centerCode]
  nlinarith

def gridCenters (u v p : ℕ) : Finset (ZMod p) :=
  Finset.univ.image (fun ij : Fin u × Fin v => (centerCode u ij.1 ij.2 : ZMod p))

theorem mem_gridCenters {u v p : ℕ} (t : ZMod p) :
    t ∈ gridCenters u v p ↔ ∃ i : Fin u, ∃ j : Fin v,
      (centerCode u i j : ZMod p) = t := by
  simp only [gridCenters, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists, exists_eq_right]

theorem gridCenters_card (u v p : ℕ) (hu : 0 < u)
    (hbound : ∀ (i : Fin u) (j : Fin v), centerCode u i j < p) :
    (gridCenters u v p).card = u * v := by
  have hinj : Function.Injective (fun ij : Fin u × Fin v =>
      (centerCode u ij.1 ij.2 : ZMod p)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ heq
    have hnat := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
    rw [Nat.mod_eq_of_lt (hbound i j), Nat.mod_eq_of_lt (hbound i' j')] at hnat
    have hcode : rectangleCode u i j 0 0 = rectangleCode u i' j' 0 0 := by
      simpa only [rectangleCode_eq, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using hnat
    obtain ⟨hi,hj,_,_⟩ := rectangleCode_injective u i j 0 0 i' j' 0 0 hu
      i.isLt i'.isLt (by omega) (by omega) (by omega) (by omega) hcode
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  rw [gridCenters, Finset.card_image_of_injective _ hinj]
  simp

def cyclicSet (p : ℕ) (C : Finset (ZMod p)) : Set ℤ := {t | (t : ZMod p) ∈ C}

noncomputable def indicator (A : Set ℤ) (t : ℤ) : ℤ := by
  classical
  exact if t ∈ A then 1 else 0

theorem indicator_nonneg (A : Set ℤ) (t : ℤ) : 0 ≤ indicator A t := by
  classical
  unfold indicator
  split <;> omega

theorem indicator_le_one (A : Set ℤ) (t : ℤ) : indicator A t ≤ 1 := by
  classical
  unfold indicator
  split <;> omega

theorem indicator_eq_one (A : Set ℤ) (t : ℤ) : indicator A t = 1 ↔ t ∈ A := by
  classical
  simp [indicator]

def cornerOffset (a b : ℤ) (ef : Fin 2 × Fin 2) : ℤ :=
  (ef.1 : ℕ) * b + (ef.2 : ℕ) * a

theorem multiplicity_sum_corners (A : Set ℤ) (a b t : ℤ) :
    multiplicity (indicator A) a b t =
      ∑ ef : Fin 2 × Fin 2, indicator A (t - cornerOffset a b ef) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cornerOffset,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
    zero_add, add_zero, sub_zero, multiplicity, pair]
  have hsub : t - b - a = t - (b + a) := by ring
  rw [hsub]

noncomputable def coveredCorners (A : Set ℤ) (a b t : ℤ) : Finset (Fin 2 × Fin 2) := by
  classical
  exact Finset.univ.filter (fun ef => t - cornerOffset a b ef ∈ A)

theorem multiplicity_eq_card (A : Set ℤ) (a b t : ℤ) :
    multiplicity (indicator A) a b t =
      ((coveredCorners A a b t).card : ℤ) := by
  classical
  rw [multiplicity_sum_corners]
  simp [indicator, coveredCorners]

theorem packing_of_unique_corners (A : Set ℤ) (a b : ℤ)
    (h : ∀ t ef ef', t - cornerOffset a b ef ∈ A →
      t - cornerOffset a b ef' ∈ A → ef = ef') :
    ∀ t, multiplicity (indicator A) a b t ≤ 1 := by
  classical
  intro t
  rw [multiplicity_eq_card]
  unfold coveredCorners
  have hc : (Finset.univ.filter (fun ef : Fin 2 × Fin 2 =>
      t - cornerOffset a b ef ∈ A)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro ef hef ef' hef'
    exact h t ef ef' (Finset.mem_filter.mp hef).2 (Finset.mem_filter.mp hef').2
  exact_mod_cast hc

theorem covering_of_corners (A : Set ℤ) (a b : ℤ)
    (h : ∀ t, ∃ ef, t - cornerOffset a b ef ∈ A) :
    ∀ t, 1 ≤ multiplicity (indicator A) a b t := by
  classical
  intro t
  rw [multiplicity_eq_card]
  unfold coveredCorners
  obtain ⟨ef,hef⟩ := h t
  have hc : 0 < (Finset.univ.filter (fun ef : Fin 2 × Fin 2 =>
      t - cornerOffset a b ef ∈ A)).card := by
    rw [Finset.card_pos]
    exact ⟨ef, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩⟩
  omega

def scaledGridCenters (u v p : ℕ) (c : (ZMod p)ˣ) : Finset (ZMod p) :=
  (gridCenters u v p).image (fun z => (c : ZMod p) * z)

theorem mem_scaledGridCenters {u v p : ℕ} (c : (ZMod p)ˣ) (z : ZMod p) :
    z ∈ scaledGridCenters u v p c ↔ ∃ i : Fin u, ∃ j : Fin v,
      (c : ZMod p) * (centerCode u i j : ZMod p) = z := by
  constructor
  · intro h
    obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp h
    obtain ⟨i,j,hij⟩ := (mem_gridCenters w).mp hw
    exact ⟨i,j,by rw [hij]; exact heq⟩
  · rintro ⟨i,j,heq⟩
    apply Finset.mem_image.mpr
    exact ⟨_, (mem_gridCenters _).mpr ⟨i,j,rfl⟩, heq⟩

theorem scaledGridCenters_card (u v p : ℕ) (c : (ZMod p)ˣ) (hu : 0 < u)
    (hbound : ∀ (i : Fin u) (j : Fin v), centerCode u i j < p) :
    (scaledGridCenters u v p c).card = u * v := by
  rw [scaledGridCenters, Finset.card_image_of_injective _ c.isUnit.mul_right_injective]
  exact gridCenters_card u v p hu hbound

theorem corner_cast (u p : ℕ) (c : (ZMod p)ˣ) (a b : ℤ)
    (ha : (a : ZMod p) = (c : ZMod p) * (2 * u : ℕ))
    (hb : (b : ZMod p) = c) (ef : Fin 2 × Fin 2) :
    (cornerOffset a b ef : ZMod p) =
      (c : ZMod p) * ((ef.1 : ℕ) + (2 * u : ℕ) * (ef.2 : ℕ)) := by
  simp only [cornerOffset, Int.cast_add, Int.cast_mul, Int.cast_natCast, ha, hb]
  push_cast
  ring

theorem covered_corner_iff (u v p : ℕ) (c : (ZMod p)ˣ) (a b : ℤ)
    (ha : (a : ZMod p) = (c : ZMod p) * (2 * u : ℕ))
    (hb : (b : ZMod p) = c) (t : ℤ) (ef : Fin 2 × Fin 2) :
    t - cornerOffset a b ef ∈ cyclicSet p (scaledGridCenters u v p c) ↔
      ∃ i : Fin u, ∃ j : Fin v,
        (t : ZMod p) = (c : ZMod p) * (rectangleCode u i j ef.1 ef.2 : ZMod p) := by
  change ((t - cornerOffset a b ef : ℤ) : ZMod p) ∈ scaledGridCenters u v p c ↔ _
  rw [mem_scaledGridCenters]
  have hc := corner_cast u p c a b ha hb ef
  constructor
  · rintro ⟨i,j,hij⟩
    refine ⟨i,j,?_⟩
    rw [Int.cast_sub, hc] at hij
    have ht := sub_eq_iff_eq_add.mp hij.symm
    rw [ht, rectangleCode_eq]
    push_cast
    ring
  · rintro ⟨i,j,hij⟩
    refine ⟨i,j,?_⟩
    rw [Int.cast_sub, hc, hij, rectangleCode_eq]
    push_cast
    ring

theorem rectangle_cyclic_packing (u v p : ℕ) (hu : 0 < u)
    (hsize : 4 * u * v ≤ p) (c : (ZMod p)ˣ) (a b : ℤ)
    (ha : (a : ZMod p) = (c : ZMod p) * (2 * u : ℕ))
    (hb : (b : ZMod p) = c) :
    ∀ t, multiplicity (indicator (cyclicSet p (scaledGridCenters u v p c))) a b t ≤ 1 := by
  apply packing_of_unique_corners
  intro t ef ef' h h'
  obtain ⟨i,j,hij⟩ := (covered_corner_iff u v p c a b ha hb t ef).mp h
  obtain ⟨i',j',hij'⟩ := (covered_corner_iff u v p c a b ha hb t ef').mp h'
  have heq := c.isUnit.mul_left_cancel (hij.symm.trans hij')
  have hnat := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
  have hlt := lt_of_lt_of_le
    (rectangleCode_lt u v i j ef.1 ef.2 i.isLt j.isLt ef.1.isLt ef.2.isLt) hsize
  have hlt' := lt_of_lt_of_le
    (rectangleCode_lt u v i' j' ef'.1 ef'.2 i'.isLt j'.isLt ef'.1.isLt ef'.2.isLt) hsize
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at hnat
  obtain ⟨_,_,he,hf⟩ := rectangleCode_injective u i j ef.1 ef.2 i' j' ef'.1 ef'.2
    hu i.isLt i'.isLt ef.1.isLt ef.2.isLt ef'.1.isLt ef'.2.isLt hnat
  exact Prod.ext (Fin.ext he) (Fin.ext hf)

theorem rectangle_cyclic_covering (u v p : ℕ) (hu : 0 < u) (hp : 0 < p)
    (hsize : p ≤ 4 * u * v) (c : (ZMod p)ˣ) (a b : ℤ)
    (ha : (a : ZMod p) = (c : ZMod p) * (2 * u : ℕ))
    (hb : (b : ZMod p) = c) :
    ∀ t, 1 ≤ multiplicity (indicator (cyclicSet p (scaledGridCenters u v p c))) a b t := by
  letI : NeZero p := ⟨by omega⟩
  apply covering_of_corners
  intro t
  let z : ZMod p := (↑c⁻¹ : ZMod p) * (t : ZMod p)
  have hz : z.val < 4 * u * v := lt_of_lt_of_le (ZMod.val_lt z) hsize
  obtain ⟨i,hi,j,hj,e,he,f,hf,hcode⟩ := rectangleCode_surjective u v hu z.val hz
  let ef : Fin 2 × Fin 2 := (⟨e,he⟩,⟨f,hf⟩)
  refine ⟨ef, (covered_corner_iff u v p c a b ha hb t ef).mpr ?_⟩
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_⟩
  change (t : ZMod p) = (c : ZMod p) * (rectangleCode u i j e f : ZMod p)
  rw [hcode, ZMod.natCast_zmod_val]
  simp [z, ← mul_assoc]

theorem multiplicity_neg_first (x : ℤ → ℤ) (a b t : ℤ) :
    multiplicity x (-a) b t = multiplicity (fun s => x (s + a)) a b t := by
  simp only [multiplicity, pair, sub_neg_eq_add, sub_add_cancel]
  ring

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/NonmixedGapDensity.lean =====
section
/-! Integer interval counts, symmetric upper/lower densities, and periodic sets.
These definitions are shared by the packing formalizations. -/

open Filter
open scoped Topology

namespace NonmixedGap

noncomputable def occupied (A : Set ℤ) (u v : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico u v).filter (· ∈ A)

@[simp] theorem mem_occupied {A : Set ℤ} {u v t : ℤ} :
    t ∈ occupied A u v ↔ u ≤ t ∧ t < v ∧ t ∈ A := by
  classical
  simp only [occupied,Finset.mem_filter,Finset.mem_Ico,and_assoc]

noncomputable def count (A : Set ℤ) (u v : ℤ) : ℕ := (occupied A u v).card

theorem count_le_length (A : Set ℤ) {u v : ℤ} (huv : u ≤ v) :
    (count A u v : ℤ) ≤ v-u := by
  classical
  have hh : count A u v ≤ (Finset.Ico u v).card := Finset.card_filter_le _ _
  have hh' : (count A u v : ℤ) ≤ ((Finset.Ico u v).card : ℤ) := by exact_mod_cast hh
  simpa only [Int.card_Ico_of_le u v huv] using hh'

theorem count_mono (A : Set ℤ) {u v w z : ℤ} (hwu : w ≤ u) (hvz : v ≤ z) :
    count A u v ≤ count A w z := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hu,hv,htA⟩ := mem_occupied.mp ht
  exact mem_occupied.mpr ⟨by omega,by omega,htA⟩

theorem count_add (A : Set ℤ) {u v w : ℤ} (huv : u ≤ v) (hvw : v ≤ w) :
    count A u w = count A u v+count A v w := by
  classical
  have hset : occupied A u w = occupied A u v ∪ occupied A v w := by
    ext t
    simp only [Finset.mem_union,mem_occupied]
    constructor
    · rintro ⟨htu,htw,htA⟩
      by_cases htv : t < v
      · exact Or.inl ⟨htu,htv,htA⟩
      · exact Or.inr ⟨by omega,htw,htA⟩
    · rintro (⟨htu,htv,htA⟩ | ⟨htv,htw,htA⟩)
      · exact ⟨htu,lt_of_lt_of_le htv hvw,htA⟩
      · exact ⟨le_trans huv htv,htw,htA⟩
  have hdis : Disjoint (occupied A u v) (occupied A v w) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have hh := mem_occupied.mp ht
    have hh' := mem_occupied.mp ht'
    omega
  unfold count
  rw [hset,Finset.card_union_of_disjoint hdis]

@[simp] theorem count_self (A : Set ℤ) (u : ℤ) : count A u u = 0 := by
  simp [count,occupied]

theorem count_unit (A : Set ℤ) [DecidablePred (· ∈ A)] (u : ℤ) :
    count A u (u+1) = if u ∈ A then 1 else 0 := by
  classical
  have hI : Finset.Ico u (u+1) = {u} := by
    ext t
    simp only [Finset.mem_Ico,Finset.mem_singleton]
    omega
  by_cases hu : u ∈ A
  · have hs : occupied A u (u+1) = {u} := by
      ext t
      simp only [mem_occupied,Finset.mem_singleton]
      constructor
      · intro hh; omega
      · intro hh; subst t; exact ⟨by omega,by omega,hu⟩
    simp only [count,hs,Finset.card_singleton,hu,ite_true]
  · have hs : occupied A u (u+1) = ∅ := by
      ext t
      simp only [mem_occupied,Finset.notMem_empty,iff_false]
      intro hh
      have ht : t=u := by omega
      subst t
      exact hu hh.2.2
    simp only [count,hs,Finset.card_empty,hu,ite_false]

/-- An adaptive bounded-length block estimate controls every interval. Empty
sites use singleton blocks, so no positive-density assumption is needed. -/
theorem local_block_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ (N : ℕ) (u : ℤ), (count A u (u+(N:ℤ)) : ℝ) ≤ δ*(N:ℝ)+(B:ℝ) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u
    by_cases hN : N=0
    · subst N
      simp only [Nat.cast_zero,add_zero,count_self,mul_zero]
      positivity
    have hNp : 0 < N := by omega
    by_cases hu : u ∈ A
    · obtain ⟨L,hL,hLB,hlocal⟩ := hblocks u hu
      by_cases hLN : L ≤ N
      · have hshort : N-L < N := by omega
        have htail := ih (N-L) hshort (u+(L:ℤ))
        have hjoin : (u+(L:ℤ))+((N-L:ℕ):ℤ) = u+(N:ℤ) := by omega
        have hcount := count_add A (show u ≤ u+(L:ℤ) by omega)
          (show u+(L:ℤ) ≤ u+(N:ℤ) by omega)
        rw [hjoin] at htail
        have hcountR : (count A u (u+(N:ℤ)) : ℝ) =
            (count A u (u+(L:ℤ)) : ℝ)+(count A (u+(L:ℤ)) (u+(N:ℤ)) : ℝ) := by
          exact_mod_cast hcount
        have hsplit : ((N-L:ℕ):ℝ)+(L:ℝ) = N := by exact_mod_cast Nat.sub_add_cancel hLN
        have hδsplit := congrArg (fun x : ℝ => δ*x) hsplit
        nlinarith only [hlocal,htail,hcountR,hδsplit]
      · have hlen := count_le_length A (show u ≤ u+(N:ℤ) by omega)
        have hlen' : (count A u (u+(N:ℤ)) : ℤ) ≤ N := by omega
        have hlenR : (count A u (u+(N:ℤ)) : ℝ) ≤ N := by exact_mod_cast hlen'
        have hNB : (N:ℝ) ≤ B := by exact_mod_cast (show N ≤ B by omega)
        have hmul : 0 ≤ δ*(N:ℝ) := mul_nonneg hδ (Nat.cast_nonneg N)
        linarith only [hlenR,hNB,hmul]
    · have htail := ih (N-1) (by omega) (u+1)
      have hjoin : (u+1)+((N-1:ℕ):ℤ) = u+(N:ℤ) := by omega
      rw [hjoin] at htail
      have hcount := count_add A (show u ≤ u+1 by omega)
        (show u+1 ≤ u+(N:ℤ) by omega)
      rw [count_unit,if_neg hu,zero_add] at hcount
      have hsplit : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ N by omega)
      rw [hcount]
      nlinarith only [htail,hsplit,hδ]

theorem local_block_uniform_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+(B:ℝ) := by
  intro u v huv
  have hh := local_block_upper A δ hδ B hblocks (v-u).toNat u
  have hcast : ((v-u).toNat:ℤ) = v-u := Int.toNat_of_nonneg (by omega)
  have hcastR : ((v-u).toNat:ℝ) = (v:ℝ)-(u:ℝ) := by exact_mod_cast hcast
  simpa only [hcast,hcastR,add_sub_cancel] using hh

noncomputable def densitySeq (A : Set ℤ) (N : ℕ) : ℝ :=
  (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)

noncomputable def upperDensity (A : Set ℤ) : ℝ := limsup (densitySeq A) atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := liminf (densitySeq A) atTop

theorem densitySeq_nonneg (A : Set ℤ) (N : ℕ) : 0 ≤ densitySeq A N := by
  unfold densitySeq
  positivity

theorem densitySeq_le_one (A : Set ℤ) (N : ℕ) : densitySeq A N ≤ 1 := by
  have hh := count_le_length A (show -(N:ℤ) ≤ (N:ℤ)+1 by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ 2*(N:ℝ)+1 := by
    have hh'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ ((N:ℝ)+1)-(-(N:ℝ)) := by
      exact_mod_cast hh
    linarith only [hh'']
  unfold densitySeq
  apply (div_le_one (by positivity : 0 < 2*(N:ℝ)+1)).mpr
  exact hh'

theorem densitySeq_bounded_below (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≥ ·) (densitySeq A) := by
  refine ⟨0,?_⟩
  change ∀ᶠ N : ℕ in atTop, 0 ≤ densitySeq A N
  exact Eventually.of_forall (densitySeq_nonneg A)

theorem densitySeq_bounded_above (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≤ ·) (densitySeq A) := by
  refine ⟨1,?_⟩
  change ∀ᶠ N : ℕ in atTop, densitySeq A N ≤ 1
  exact Eventually.of_forall (densitySeq_le_one A)

theorem density_error_tendsto (C : ℝ) :
    Tendsto (fun N : ℕ => C/(2*(N:ℝ)+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => 2*N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega : ∀ N : ℕ, N ≤ 2*N+1) tendsto_id
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp ht

/-- A uniform finite-interval upper bound implies the asserted upper density. -/
theorem uniform_count_upper (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+C) :
    upperDensity A ≤ δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le (densitySeq_bounded_below A).isCoboundedUnder_le
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
    push_cast at hh
    nlinarith only [hh]
  change (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤ δ+ε
  rw [div_le_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

/-- The corresponding lower bound is used for coverings. -/
theorem uniform_count_lower (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → δ*(v-u)-C ≤ (count A u v : ℝ)) :
    δ ≤ lowerDensity A := by
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  have hε : 0 < δ-y := by linarith
  apply Filter.le_liminf_of_le (densitySeq_bounded_above A).isCoboundedUnder_ge
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
    push_cast at hh
    nlinarith only [hh]
  change y ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)
  rw [le_div_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

def IsPeriodic (A : Set ℤ) (P : ℤ) : Prop := ∀ t, t+P ∈ A ↔ t ∈ A

theorem periodic_mod_iff {A : Set ℤ} {P : ℤ} (h : IsPeriodic A P) (t : ℤ) :
    t%P ∈ A ↔ t ∈ A := by
  have hf : Function.Periodic (fun t => t ∈ A) P := fun t => propext (h t)
  have hh : (t-(t/P)*P ∈ A) = (t ∈ A) := by
    simpa using hf.sub_int_mul_eq (x := t) (t/P)
  have he : t-(t/P)*P = t%P := by
    have he' := Int.emod_add_mul_ediv t P
    nlinarith only [he']
  rw [he] at hh
  exact iff_of_eq hh

/-- Every full period has exactly the same number of centers, including periods
beginning at negative integers. -/
theorem count_period {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) (u : ℤ) :
    count A u (u+P) = count A 0 P := by
  classical
  have himage0 := Int.image_Ico_emod u P (le_of_lt hP)
  have hinj : Set.InjOn (fun t : ℤ => t%P) (Finset.Ico u (u+P) : Set ℤ) := by
    apply Finset.card_image_iff.mp
    rw [himage0,Int.card_Ico,Int.card_Ico]
    congr 1
    ring
  have himage : (occupied A u (u+P)).image (fun t => t%P) = occupied A 0 P := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,_,hvA⟩ := mem_occupied.mp hv
      exact mem_occupied.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hP,
        (periodic_mod_iff hA v).mpr hvA⟩
    · intro ht
      obtain ⟨ht0,htP,htA⟩ := mem_occupied.mp ht
      have htI : t ∈ (Finset.Ico u (u+P)).image (fun t => t%P) := by
        rw [himage0]
        exact Finset.mem_Ico.mpr ⟨ht0,htP⟩
      obtain ⟨v,hv,hvt⟩ := Finset.mem_image.mp htI
      refine Finset.mem_image.mpr ⟨v,?_,hvt⟩
      obtain ⟨hvu,hvP⟩ := Finset.mem_Ico.mp hv
      refine mem_occupied.mpr ⟨hvu,hvP,?_⟩
      apply (periodic_mod_iff hA v).mp
      rwa [hvt]
  unfold count
  rw [←himage]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact hinj (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hx).1,(mem_occupied.mp hx).2.1⟩)
    (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hy).1,(mem_occupied.mp hy).2.1⟩) he

theorem count_periods {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P)
    (u : ℤ) (q : ℕ) : count A u (u+(q:ℤ)*P) = q*count A 0 P := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : u+((q+1:ℕ):ℤ)*P = (u+(q:ℤ)*P)+P := by push_cast; ring
    have huq : u ≤ u+(q:ℤ)*P := by
      have hh : 0 ≤ (q:ℤ)*P := mul_nonneg (Int.natCast_nonneg q) (le_of_lt hP)
      omega
    rw [he,count_add A huq (by omega),ih,count_period hP hA]
    ring

/-- A periodic set differs from its period average by at most one period in
every finite integer interval. -/
theorem periodic_interval_bounds {A : Set ℤ} {P : ℤ}
    (hP : 0 < P) (hA : IsPeriodic A P) (u v : ℤ) (huv : u ≤ v) :
    (count A 0 P : ℝ)/(P:ℝ)*(v-u)-(P:ℝ) ≤ (count A u v : ℝ) ∧
    (count A u v : ℝ) ≤ (count A 0 P : ℝ)/(P:ℝ)*(v-u)+(P:ℝ) := by
  let q : ℕ := ((v-u)/P).toNat
  have hq0 : 0 ≤ (v-u)/P := Int.ediv_nonneg (by omega) (le_of_lt hP)
  have hq : (q:ℤ) = (v-u)/P := Int.toNat_of_nonneg hq0
  have hrem := Int.emod_nonneg (v-u) (ne_of_gt hP)
  have hremP := Int.emod_lt_of_pos (v-u) hP
  have hdiv := Int.emod_add_mul_ediv (v-u) P
  have hlo : u+(q:ℤ)*P ≤ v := by rw [hq]; nlinarith only [hrem,hdiv]
  have hhi : v ≤ u+((q+1:ℕ):ℤ)*P := by
    push_cast
    rw [hq]
    nlinarith only [hremP,hdiv]
  have hclo := count_mono A (le_refl u) hlo
  have hchi := count_mono A (le_refl u) hhi
  rw [count_periods hP hA u q] at hclo
  rw [count_periods hP hA u (q+1)] at hchi
  have hcloR : (q:ℝ)*(count A 0 P : ℝ) ≤ (count A u v : ℝ) := by exact_mod_cast hclo
  have hchiR : ((q:ℝ)+1)*(count A 0 P : ℝ) ≥ (count A u v : ℝ) := by exact_mod_cast hchi
  have hloInt : (q:ℤ)*P ≤ v-u := by omega
  have hhiInt : v-u ≤ ((q:ℤ)+1)*P := by push_cast at hhi; omega
  have hloR : (q:ℝ)*(P:ℝ) ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast hloInt
  have hhiR : (v:ℝ)-(u:ℝ) ≤ ((q:ℝ)+1)*(P:ℝ) := by exact_mod_cast hhiInt
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hCP : (count A 0 P : ℝ) ≤ P := by
    have hCP' : (count A 0 P : ℤ) ≤ P := by simpa only [sub_zero] using count_le_length A (le_of_lt hP)
    exact_mod_cast hCP'
  let δ : ℝ := (count A 0 P : ℝ)/(P:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδP : δ*(P:ℝ) = (count A 0 P : ℝ) := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (ne_of_gt hPR)
  have hδq := congrArg (fun x : ℝ => (q:ℝ)*x) hδP
  have hlow := mul_le_mul_of_nonneg_left hloR hδ
  have hhigh := mul_le_mul_of_nonneg_left hhiR hδ
  constructor <;> nlinarith only [hcloR,hchiR,hCP,hδq,hδP,hlow,hhigh]

/-- Matching interval bounds give an actual density limit. -/
theorem uniform_count_tendsto (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-C ≤ (count A u v : ℝ) ∧ (count A u v : ℝ) ≤ δ*(v-u)+C) :
    Tendsto (densitySeq A) atTop (𝓝 δ) := by
  apply (tendsto_iff_norm_sub_tendsto_zero (f := densitySeq A) (b := δ)).mpr
  apply squeeze_zero (g := fun N : ℕ => C/(2*(N:ℝ)+1)) (fun N => norm_nonneg _)
  · intro N
    have hn : 0 < 2*(N:ℝ)+1 := by positivity
    obtain ⟨hlo,hhi⟩ := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
    have hlo' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
      push_cast at hlo
      nlinarith only [hlo]
    have hhi' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
      push_cast at hhi
      nlinarith only [hhi]
    rw [Real.norm_eq_abs,abs_le]
    unfold densitySeq
    have hlo'' : δ-C/(2*(N:ℝ)+1) ≤
        (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) := by
      simpa only [sub_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hlo'
    have hhi'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤
        δ+C/(2*(N:ℝ)+1) := by
      simpa only [add_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hhi'
    constructor <;> linarith only [hlo'',hhi'']
  · exact density_error_tendsto C

theorem periodic_density {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    Tendsto (densitySeq A) atTop (𝓝 ((count A 0 P : ℝ)/(P:ℝ))) := by
  exact uniform_count_tendsto A _ P (periodic_interval_bounds hP hA)

theorem periodic_upperDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    upperDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).limsup_eq

theorem periodic_lowerDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    lowerDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).liminf_eq

end NonmixedGap
end

-- ===== from lean/Conjectures/SymmetricFourPointDensity.lean =====
section
/-! Packing and covering use actual center sets in `ℤ`. Densities are the
limsup and liminf of the counts on `[-N,N]`, divided by `2N+1`. -/

namespace SymmetricFourPoint

def IsPacking (A : Set ℤ) (a b : ℤ) : Prop :=
  ∀ t, multiplicity (indicator A) a b t ≤ 1

def IsCovering (A : Set ℤ) (a b : ℤ) : Prop :=
  ∀ t, 1 ≤ multiplicity (indicator A) a b t

noncomputable def packingDensity (a b : ℤ) : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℤ, IsPacking A a b ∧ NonmixedGap.upperDensity A = d}

noncomputable def coveringDensity (a b : ℤ) : ℝ :=
  sInf {d : ℝ | ∃ A : Set ℤ, IsCovering A a b ∧ NonmixedGap.lowerDensity A = d}

theorem windowSum_indicator (A : Set ℤ) (s : ℤ) (n : ℕ) :
    windowSum (indicator A) s n = (NonmixedGap.count A s (s + n) : ℤ) := by
  classical
  induction n with
  | zero => simp [windowSum]
  | succ n ih =>
    have hw : windowSum (indicator A) s (n + 1) =
        windowSum (indicator A) s n + indicator A (s + n) := by
      simpa [windowSum] using windowSum_add (indicator A) s n 1
    have hc := NonmixedGap.count_add A
      (u := s) (v := s + n) (w := s + (n + 1 : ℕ)) (by omega) (by omega)
    have hlast : NonmixedGap.count A (s + n) (s + (n + 1 : ℕ)) =
        if s + (n : ℤ) ∈ A then 1 else 0 := by
      have heq : s + ((n + 1 : ℕ) : ℤ) = (s + n) + 1 := by omega
      rw [heq]
      exact NonmixedGap.count_unit A _
    rw [hw, hc, hlast, Nat.cast_add, ih]
    simp [indicator]

theorem cyclicSet_periodic (p : ℕ) (C : Finset (ZMod p)) :
    NonmixedGap.IsPeriodic (cyclicSet p C) p := by
  intro t
  change ((t + (p : ℤ) : ℤ) : ZMod p) ∈ C ↔ (t : ZMod p) ∈ C
  simp

theorem cyclicSet_count (p : ℕ) (hp : 0 < p) (C : Finset (ZMod p)) :
    NonmixedGap.count (cyclicSet p C) 0 p = C.card := by
  classical
  letI : NeZero p := ⟨by omega⟩
  unfold NonmixedGap.count
  refine Finset.card_bij (fun t _ => (t : ZMod p)) ?_ ?_ ?_
  · intro t ht
    exact (NonmixedGap.mem_occupied.mp ht).2.2
  · intro s hs t ht heq
    obtain ⟨hs0,hsp,_⟩ := NonmixedGap.mem_occupied.mp hs
    obtain ⟨ht0,htp,_⟩ := NonmixedGap.mem_occupied.mp ht
    have he := (ZMod.intCast_eq_intCast_iff' s t p).1 heq
    simpa only [Int.emod_eq_of_lt hs0 hsp, Int.emod_eq_of_lt ht0 htp] using he
  · intro z hz
    refine ⟨(z.val : ℤ), NonmixedGap.mem_occupied.mpr ⟨by omega, ?_, ?_⟩, ?_⟩
    · exact_mod_cast ZMod.val_lt z
    · simpa only [cyclicSet, Set.mem_setOf_eq, Int.cast_natCast, ZMod.natCast_zmod_val] using hz
    · simp

theorem cyclicSet_upperDensity (p : ℕ) (hp : 0 < p) (C : Finset (ZMod p)) :
    NonmixedGap.upperDensity (cyclicSet p C) = (C.card : ℝ) / p := by
  rw [NonmixedGap.periodic_upperDensity (by omega) (cyclicSet_periodic p C),
    cyclicSet_count p hp C]
  simp

theorem cyclicSet_lowerDensity (p : ℕ) (hp : 0 < p) (C : Finset (ZMod p)) :
    NonmixedGap.lowerDensity (cyclicSet p C) = (C.card : ℝ) / p := by
  rw [NonmixedGap.periodic_lowerDensity (by omega) (cyclicSet_periodic p C),
    cyclicSet_count p hp C]
  simp

theorem odd_packing_upperDensity (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1) (A : Set ℤ) (hA : IsPacking A a b) :
    NonmixedGap.upperDensity A ≤
      ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) := by
  let P : ℝ := packingLength a b
  have hp : 0 < packingLength a b := by dsimp [packingLength]; omega
  have hP : 0 < P := by dsimp [P]; exact_mod_cast hp
  apply NonmixedGap.uniform_count_upper A _ ((2 * P * (a + b : ℝ) + P - 1) / (4 * P))
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hnR : (n : ℝ) = (v : ℝ) - u := by exact_mod_cast hn
  have hcount : windowSum (indicator A) u n = (NonmixedGap.count A u v : ℤ) := by
    rw [windowSum_indicator, hn, add_sub_cancel]
  have hb := packing_count_bound a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) hA u n
  rw [hcount] at hb
  have hbR : 4 * P * (NonmixedGap.count A u v : ℝ) ≤
      (P - 1) * n + 2 * P * (a + b : ℝ) + P - 1 := by
    dsimp [P]
    exact_mod_cast hb
  rw [hnR] at hbR
  calc
    (NonmixedGap.count A u v : ℝ) ≤
        ((P - 1) * ((v : ℝ) - u) + 2 * P * (a + b : ℝ) + P - 1) / (4 * P) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * P)).2
      nlinarith only [hbR]
    _ = ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) * (v - u) +
        (2 * P * (a + b : ℝ) + P - 1) / (4 * P) := by dsimp [P]; ring

theorem odd_covering_lowerDensity (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1) (A : Set ℤ) (hA : IsCovering A a b) :
    ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) ≤
      NonmixedGap.lowerDensity A := by
  let Q : ℝ := coveringLength a b
  have hp : 0 < coveringLength a b := by dsimp [coveringLength]; omega
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hp
  apply NonmixedGap.uniform_count_lower A _ ((2 * Q * (a + b : ℝ) + Q - 1) / (4 * Q))
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hnR : (n : ℝ) = (v : ℝ) - u := by exact_mod_cast hn
  have hcount : windowSum (indicator A) u n = (NonmixedGap.count A u v : ℤ) := by
    rw [windowSum_indicator, hn, add_sub_cancel]
  have hb := covering_count_bound a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) (indicator_le_one A) hA u n
  rw [hcount] at hb
  have hbR : (Q + 1) * n - 2 * Q * (a + b : ℝ) - (Q - 1) ≤
      4 * Q * (NonmixedGap.count A u v : ℝ) := by
    dsimp [Q]
    exact_mod_cast hb
  rw [hnR] at hbR
  calc
    ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) * (v - u) -
        (2 * Q * (a + b : ℝ) + Q - 1) / (4 * Q) =
        ((Q + 1) * ((v : ℝ) - u) - 2 * Q * (a + b : ℝ) - (Q - 1)) / (4 * Q) := by
      dsimp [Q]; ring
    _ ≤ (NonmixedGap.count A u v : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * Q)).2
      nlinarith only [hbR]

theorem packing_upper_quarter (a b : ℕ) (A : Set ℤ) (hA : IsPacking A a b) :
    NonmixedGap.upperDensity A ≤ 1 / 4 := by
  apply NonmixedGap.uniform_count_upper A (1 / 4) ((a + b : ℝ) / 2)
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hsum := windowSum_le hA u n
  have hm := (windowSum_multiplicity_bounds (indicator_nonneg A)
    (indicator_le_one A) a b u n).1
  rw [windowSum_indicator, hn, add_sub_cancel] at hm
  have hI : 4 * (NonmixedGap.count A u v : ℤ) ≤ (v - u) + 2 * (a + b : ℤ) := by omega
  have hR : 4 * (NonmixedGap.count A u v : ℝ) ≤ (v - u) + 2 * (a + b : ℝ) := by exact_mod_cast hI
  linarith only [hR]

theorem covering_lower_quarter (a b : ℕ) (A : Set ℤ) (hA : IsCovering A a b) :
    1 / 4 ≤ NonmixedGap.lowerDensity A := by
  apply NonmixedGap.uniform_count_lower A (1 / 4) ((a + b : ℝ) / 2)
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hsum := le_windowSum hA u n
  have hm := (windowSum_multiplicity_bounds (indicator_nonneg A)
    (indicator_le_one A) a b u n).2
  rw [windowSum_indicator, hn, add_sub_cancel] at hm
  have hI : v - u - 2 * (a + b : ℤ) ≤ 4 * (NonmixedGap.count A u v : ℤ) := by omega
  have hR : v - u - 2 * (a + b : ℝ) ≤ 4 * (NonmixedGap.count A u v : ℝ) := by exact_mod_cast hI
  linarith only [hR]

theorem packingDensity_eq_of_witness (a b : ℤ) (d : ℝ)
    (hbound : ∀ A, IsPacking A a b → NonmixedGap.upperDensity A ≤ d)
    (A : Set ℤ) (hA : IsPacking A a b) (hd : NonmixedGap.upperDensity A = d) :
    packingDensity a b = d := by
  let S : Set ℝ := {r | ∃ A : Set ℤ, IsPacking A a b ∧ NonmixedGap.upperDensity A = r}
  have hmem : d ∈ S := ⟨A,hA,hd⟩
  have hupper : ∀ r ∈ S, r ≤ d := by
    rintro r ⟨B,hB,hr⟩
    rw [← hr]
    exact hbound B hB
  exact le_antisymm (csSup_le ⟨d,hmem⟩ hupper) (le_csSup ⟨d,hupper⟩ hmem)

theorem coveringDensity_eq_of_witness (a b : ℤ) (d : ℝ)
    (hbound : ∀ A, IsCovering A a b → d ≤ NonmixedGap.lowerDensity A)
    (A : Set ℤ) (hA : IsCovering A a b) (hd : NonmixedGap.lowerDensity A = d) :
    coveringDensity a b = d := by
  let S : Set ℝ := {r | ∃ A : Set ℤ, IsCovering A a b ∧ NonmixedGap.lowerDensity A = r}
  have hmem : d ∈ S := ⟨A,hA,hd⟩
  have hlower : ∀ r ∈ S, d ≤ r := by
    rintro r ⟨B,hB,hr⟩
    rw [← hr]
    exact hbound B hB
  exact le_antisymm (csInf_le ⟨d,hlower⟩ hmem) (le_csInf ⟨d,hmem⟩ hlower)

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointTheorem.lean =====
section
/-! Exact extremal densities and explicit periodic attainment for every
coprime pair of positive steps. No published extremal result is assumed. -/

namespace SymmetricFourPoint

theorem coprime_of_sum_multiple (a b p k : ℕ) (hcop : Nat.Coprime a b)
    (heq : p + a = b * k) : Nat.Coprime b p := by
  change Nat.gcd b p = 1
  apply Nat.eq_one_of_dvd_one
  have hb : Nat.gcd b p ∣ b := Nat.gcd_dvd_left _ _
  have hp : Nat.gcd b p ∣ p := Nat.gcd_dvd_right _ _
  have hsum : Nat.gcd b p ∣ p + a := by
    rw [heq]
    exact dvd_mul_of_dvd_left hb k
  have ha : Nat.gcd b p ∣ a := (Nat.dvd_add_iff_right hp).mpr hsum
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd ha hb

theorem coprime_of_multiple_add (a b p k : ℕ) (hcop : Nat.Coprime a b)
    (heq : p = b * k + a) : Nat.Coprime b p := by
  change Nat.gcd b p = 1
  apply Nat.eq_one_of_dvd_one
  have hb : Nat.gcd b p ∣ b := Nat.gcd_dvd_left _ _
  have hp : Nat.gcd b p ∣ p := Nat.gcd_dvd_right _ _
  have hmul : Nat.gcd b p ∣ b * k := dvd_mul_of_dvd_left hb k
  have hp' : Nat.gcd b p ∣ b * k + a := by rw [← heq]; exact hp
  have ha : Nat.gcd b p ∣ a := (Nat.dvd_add_iff_right hmul).mpr hp'
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd ha hb

def shiftedCenters (p : ℕ) (C : Finset (ZMod p)) (a : ℤ) : Finset (ZMod p) :=
  C.image (fun z => z - (a : ZMod p))

theorem shiftedCenters_card (p : ℕ) (C : Finset (ZMod p)) (a : ℤ) :
    (shiftedCenters p C a).card = C.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact sub_left_injective h

theorem indicator_shiftedCenters (p : ℕ) (C : Finset (ZMod p)) (a t : ℤ) :
    indicator (cyclicSet p (shiftedCenters p C a)) t =
      indicator (cyclicSet p C) (t + a) := by
  classical
  have hmem : (t : ZMod p) ∈ shiftedCenters p C a ↔ ((t + a : ℤ) : ZMod p) ∈ C := by
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      have ht : ((t + a : ℤ) : ZMod p) = z := by
        rw [Int.cast_add, ← he]
        ring
      simpa only [ht] using hz
    · intro h
      apply Finset.mem_image.mpr
      exact ⟨_, h, by push_cast; ring⟩
  simp only [indicator, cyclicSet, Set.mem_ofPred_eq, hmem]
  split_ifs <;> simp_all

theorem odd_packing_witness (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (haodd : a % 2 = 1) (hbodd : b % 2 = 1) :
    ∃ A : Set ℤ, IsPacking A a b ∧ NonmixedGap.IsPeriodic A (packingLength a b) ∧
      NonmixedGap.upperDensity A = ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) ∧
      NonmixedGap.lowerDensity A = ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) := by
  let u := (a + 1) / 2
  let v := (b - 1) / 2
  let p := packingLength a b
  have hu2 : 2 * u = a + 1 := by dsimp [u]; omega
  have hv2 : 2 * v = b - 1 := by dsimp [v]; omega
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hp : 0 < p := by dsimp [p, packingLength]; omega
  have hpa : p + a = a * b + b := by dsimp [p, packingLength]; omega
  have hsum : p + a = b * (2 * u) := by
    rw [hu2, hpa]
    ring
  have hsize : 4 * u * v + 1 = p := by
    have hb1 : b - 1 + 1 = b := by omega
    nlinarith [hu2, hv2, hpa]
  have hcp : Nat.Coprime b p := coprime_of_sum_multiple a b p (2 * u) hcop hsum
  let c : (ZMod p)ˣ := ZMod.unitOfCoprime b hcp
  let C := scaledGridCenters u v p c
  have hbmod : (b : ZMod p) = (c : ZMod p) := by simp [c]
  have hamod : ((a : ℤ) : ZMod p) = (c : ZMod p) * (2 * u : ℕ) := by
    rw [← hbmod]
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hsum
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_add, Int.cast_natCast] using hc
  have hbound : ∀ (i : Fin u) (j : Fin v), centerCode u i j < p := by
    intro i j
    have hh := centerCode_small u v i j hu hv i.isLt j.isLt
    omega
  have hcard : C.card = u * v := scaledGridCenters_card u v p c hu hbound
  have hd : (C.card : ℝ) / p = ((p : ℝ) - 1) / (4 * p) := by
    rw [hcard]
    have hsz : 4 * (u : ℝ) * v + 1 = (p : ℝ) := by exact_mod_cast hsize
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
    push_cast
    field_simp
    nlinarith only [hsz]
  refine ⟨cyclicSet p C, ?_, cyclicSet_periodic p C, ?_, ?_⟩
  · exact rectangle_cyclic_packing u v p hu (by omega) c a b hamod (by simpa using hbmod)
  · rw [cyclicSet_upperDensity p hp C, hd]
  · rw [cyclicSet_lowerDensity p hp C, hd]

theorem odd_covering_witness (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (haodd : a % 2 = 1) (hbodd : b % 2 = 1) :
    ∃ A : Set ℤ, IsCovering A a b ∧ NonmixedGap.IsPeriodic A (coveringLength a b) ∧
      NonmixedGap.upperDensity A = ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) ∧
      NonmixedGap.lowerDensity A = ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) := by
  let u := (a + 1) / 2
  let v := (b + 1) / 2
  let p := coveringLength a b
  have hu2 : 2 * u = a + 1 := by dsimp [u]; omega
  have hv2 : 2 * v = b + 1 := by dsimp [v]; omega
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hp : 0 < p := by dsimp [p, coveringLength]; omega
  have hsum : p = b * (2 * u) + a := by
    rw [hu2]
    dsimp [p, coveringLength]
    ring
  have hsize : p + 1 = 4 * u * v := by nlinarith [hu2, hv2, hsum]
  have hcp : Nat.Coprime b p := coprime_of_multiple_add a b p (2 * u) hcop hsum
  let c : (ZMod p)ˣ := ZMod.unitOfCoprime b hcp
  let C := scaledGridCenters u v p c
  let C' := shiftedCenters p C a
  have hbmod : (b : ZMod p) = (c : ZMod p) := by simp [c]
  have hamod : ((-(a : ℤ)) : ZMod p) = (c : ZMod p) * (2 * u : ℕ) := by
    rw [← hbmod]
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hsum
    have hc' : (0 : ZMod p) = (b : ZMod p) * (2 * u : ℕ) + (a : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hc
    have he := congrArg (fun z : ZMod p => z - (a : ZMod p)) hc'
    simpa only [zero_sub, add_sub_cancel_right, Int.cast_neg, Int.cast_natCast] using he
  have hbound : ∀ (i : Fin u) (j : Fin v), centerCode u i j < p := by
    intro i j
    have hh := centerCode_small u v i j hu hv i.isLt j.isLt
    omega
  have hcard : C'.card = u * v := by
    rw [shiftedCenters_card]
    exact scaledGridCenters_card u v p c hu hbound
  have hd : (C'.card : ℝ) / p = ((p : ℝ) + 1) / (4 * p) := by
    rw [hcard]
    have hsz : (p : ℝ) + 1 = 4 * (u : ℝ) * v := by exact_mod_cast hsize
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
    push_cast
    field_simp
    nlinarith only [hsz]
  refine ⟨cyclicSet p C', ?_, cyclicSet_periodic p C', ?_, ?_⟩
  · have ht := rectangle_cyclic_covering u v p hu hp (by omega) c (-(a : ℤ)) b
      (by simpa only [Int.cast_neg, Int.cast_natCast] using hamod) (by simpa using hbmod)
    have hx : indicator (cyclicSet p C') = fun t => indicator (cyclicSet p C) (t + a) := by
      funext t
      exact indicator_shiftedCenters p C a t
    intro t
    rw [hx, ← multiplicity_neg_first]
    exact ht t
  · rw [cyclicSet_upperDensity p hp C', hd]
  · rw [cyclicSet_lowerDensity p hp C', hd]

/-- Complete odd-step packing and covering density theorem. -/
theorem densities_odd (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (haodd : a % 2 = 1) (hbodd : b % 2 = 1) :
    packingDensity a b = ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) ∧
    coveringDensity a b = ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) := by
  constructor
  · obtain ⟨A,hA,_,hd,_⟩ := odd_packing_witness a b ha hab hcop haodd hbodd
    exact packingDensity_eq_of_witness a b _ (odd_packing_upperDensity a b ha hab haodd hbodd) A hA hd
  · obtain ⟨A,hA,_,_,hd⟩ := odd_covering_witness a b ha hab hcop haodd hbodd
    exact coveringDensity_eq_of_witness a b _ (odd_covering_lowerDensity a b ha hab haodd hbodd) A hA hd

/-- The even step uses a rectangle of height two. The construction works in
modulus `2*e` and has exactly one cover at every integer site. -/
theorem even_odd_tiling (e o : ℕ) (he : 0 < e) (hcop : Nat.Coprime e o)
    (heven : e % 2 = 0) (hodd : o % 2 = 1) :
    ∃ A : Set ℤ, (∀ t, multiplicity (indicator A) e o t = 1) ∧
      NonmixedGap.IsPeriodic A (2 * e : ℕ) ∧
      NonmixedGap.upperDensity A = 1 / 4 ∧ NonmixedGap.lowerDensity A = 1 / 4 := by
  let u := e / 2
  let p := 2 * e
  have hu2 : 2 * u = e := by dsimp [u]; omega
  have hu : 0 < u := by omega
  have hp : 0 < p := by dsimp [p]; omega
  have hsize : p = 4 * u * 1 := by dsimp [p]; omega
  have ho2 : Nat.Coprime o 2 := Nat.coprime_two_right.mpr ⟨o / 2, by omega⟩
  have hcp : Nat.Coprime o p := ho2.mul_right hcop.symm
  let c : (ZMod p)ˣ := ZMod.unitOfCoprime o hcp
  let C := scaledGridCenters u 1 p c
  have hbmod : (o : ZMod p) = (c : ZMod p) := by simp [c]
  have hamod : ((e : ℤ) : ZMod p) = (c : ZMod p) * (2 * u : ℕ) := by
    rw [← hbmod]
    have hodd' : o = 2 * (o / 2) + 1 := by omega
    have hmul : o * (2 * u) = e + p * (o / 2) := by
      rw [hu2]
      calc
        o * e = (2 * (o / 2) + 1) * e := by rw [← hodd']
        _ = e + p * (o / 2) := by dsimp [p]; ring
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hmul
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero, Int.cast_natCast] using hc.symm
  have hbound : ∀ (i : Fin u) (j : Fin 1), centerCode u i j < p := by
    intro i j
    have hh := centerCode_small u 1 i j hu (by omega) i.isLt j.isLt
    omega
  have hcard : C.card = u := by
    simpa only [Nat.mul_one] using scaledGridCenters_card u 1 p c hu hbound
  have hd : (C.card : ℝ) / p = 1 / 4 := by
    rw [hcard]
    have hsz : (p : ℝ) = 4 * (u : ℝ) := by
      exact_mod_cast (show p = 4 * u by simpa only [Nat.mul_one] using hsize)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
    field_simp
    nlinarith only [hsz]
  refine ⟨cyclicSet p C, ?_, cyclicSet_periodic p C, ?_, ?_⟩
  · have hpa := rectangle_cyclic_packing u 1 p hu (by omega) c e o hamod (by simpa using hbmod)
    have hco := rectangle_cyclic_covering u 1 p hu hp (by omega) c e o hamod (by simpa using hbmod)
    intro t
    exact le_antisymm (hpa t) (hco t)
  · rw [cyclicSet_upperDensity p hp C, hd]
  · rw [cyclicSet_lowerDensity p hp C, hd]

theorem opposite_parity_tiling (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hparity : a % 2 ≠ b % 2) :
    ∃ A : Set ℤ, (∀ t, multiplicity (indicator A) a b t = 1) ∧
      NonmixedGap.upperDensity A = 1 / 4 ∧ NonmixedGap.lowerDensity A = 1 / 4 := by
  by_cases heven : a % 2 = 0
  · obtain ⟨A,ht,_,hu,hl⟩ := even_odd_tiling a b ha hcop heven (by omega)
    exact ⟨A,ht,hu,hl⟩
  · obtain ⟨A,ht,_,hu,hl⟩ := even_odd_tiling b a (by omega) hcop.symm (by omega) (by omega)
    refine ⟨A,?_,hu,hl⟩
    intro t
    rw [multiplicity_swap]
    exact ht t

/-- Complete opposite-parity packing and covering density theorem. -/
theorem densities_opposite_parity (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hparity : a % 2 ≠ b % 2) :
    packingDensity a b = 1 / 4 ∧ coveringDensity a b = 1 / 4 := by
  obtain ⟨A,ht,hu,hl⟩ := opposite_parity_tiling a b ha hab hcop hparity
  constructor
  · exact packingDensity_eq_of_witness a b _ (packing_upper_quarter a b)
      A (fun t => le_of_eq (ht t)) hu
  · exact coveringDensity_eq_of_witness a b _ (covering_lower_quarter a b)
      A (fun t => le_of_eq (ht t).symm) hl

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointSharp.lean =====
section
/-! The interval lengths in the local obstruction are attained. -/

namespace SymmetricFourPoint

theorem periodic_multiplicity_sum (A : Set ℤ) (a b P : ℕ) (hP : 0 < P)
    (hperiod : NonmixedGap.IsPeriodic A P) (s : ℤ) :
    windowSum (multiplicity (indicator A) a b) s P =
      4 * (NonmixedGap.count A 0 P : ℤ) := by
  have hP' : (0 : ℤ) < P := by omega
  rw [windowSum_multiplicity]
  simp only [windowSum_indicator, NonmixedGap.count_period hP' hperiod]
  ring

theorem packing_period_count (A : Set ℤ) (P : ℕ) (hP : 0 < P)
    (hperiod : NonmixedGap.IsPeriodic A P)
    (hd : NonmixedGap.upperDensity A = ((P : ℝ) - 1) / (4 * P)) :
    4 * (NonmixedGap.count A 0 P : ℤ) = (P : ℤ) - 1 := by
  have hh := NonmixedGap.periodic_upperDensity (by omega : (0 : ℤ) < P) hperiod
  simp only [Int.cast_natCast] at hh
  have hquot : (NonmixedGap.count A 0 P : ℝ) / P = ((P : ℝ) - 1) / (4 * P) := hh.symm.trans hd
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP
  have hreal : 4 * (NonmixedGap.count A 0 P : ℝ) = (P : ℝ) - 1 := by
    field_simp at hquot
    nlinarith only [hquot]
  exact_mod_cast hreal

theorem covering_period_count (A : Set ℤ) (P : ℕ) (hP : 0 < P)
    (hperiod : NonmixedGap.IsPeriodic A P)
    (hd : NonmixedGap.lowerDensity A = ((P : ℝ) + 1) / (4 * P)) :
    4 * (NonmixedGap.count A 0 P : ℤ) = (P : ℤ) + 1 := by
  have hh := NonmixedGap.periodic_lowerDensity (by omega : (0 : ℤ) < P) hperiod
  simp only [Int.cast_natCast] at hh
  have hquot : (NonmixedGap.count A 0 P : ℝ) / P = ((P : ℝ) + 1) / (4 * P) := hh.symm.trans hd
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP
  have hreal : 4 * (NonmixedGap.count A 0 P : ℝ) = (P : ℝ) + 1 := by
    field_simp at hquot
    nlinarith only [hquot]
  exact_mod_cast hreal

/-- A packing attains an exactly covered interval of length `ab+b-a-1`.
Together with `packing_uncovered`, this is the sharp local packing length. -/
theorem sharp_packing_interval (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (haodd : a % 2 = 1) (hbodd : b % 2 = 1) :
    ∃ A : Set ℤ, IsPacking A a b ∧ ∃ s : ℤ,
      ∀ t : ℤ, s ≤ t → t < s + (packingLength a b - 1 : ℕ) →
        multiplicity (indicator A) a b t = 1 := by
  obtain ⟨A,hA,hperiod,hd,_⟩ := odd_packing_witness a b ha hab hcop haodd hbodd
  let P := packingLength a b
  have hp : 0 < P := by dsimp [P, packingLength]; omega
  have hc := packing_period_count A P hp hperiod hd
  have hfull : ∀ s, windowSum (multiplicity (indicator A) a b) s P = (P : ℤ) - 1 := by
    intro s
    rw [periodic_multiplicity_sum A a b P hp hperiod, hc]
  obtain ⟨z,_,_,hz⟩ := packing_uncovered a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) hA 0
  have hsplit := windowSum_add (multiplicity (indicator A) a b) z 1 (P - 1)
  have hpadd : 1 + (P - 1) = P := by omega
  have hone : windowSum (multiplicity (indicator A) a b) z 1 =
      multiplicity (indicator A) a b z := by simp [windowSum]
  rw [hpadd, hfull, hone, hz, zero_add] at hsplit
  simp only [Nat.cast_one] at hsplit
  refine ⟨A,hA,z + 1,?_⟩
  intro t htl htu
  by_contra hne
  have hnonneg := multiplicity_nonneg (indicator_nonneg A) (a : ℤ) b t
  have hle := hA t
  have hzero : multiplicity (indicator A) a b t = 0 := by omega
  have hbad := windowSum_upper_of_zero hA (z + 1) (P - 1) ⟨t,htl,htu,hzero⟩
  omega

/-- A covering attains an exactly covered interval of length `ab+b+a-1`.
Together with `no_exact_cover_interval`, this is the sharp unrestricted length. -/
theorem sharp_covering_interval (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (haodd : a % 2 = 1) (hbodd : b % 2 = 1) :
    ∃ A : Set ℤ, IsCovering A a b ∧ ∃ s : ℤ,
      ∀ t : ℤ, s ≤ t → t < s + (coveringLength a b - 1 : ℕ) →
        multiplicity (indicator A) a b t = 1 := by
  obtain ⟨A,hA,hperiod,_,hd⟩ := odd_covering_witness a b ha hab hcop haodd hbodd
  let P := coveringLength a b
  have hp : 0 < P := by dsimp [P, coveringLength]; omega
  have hc := covering_period_count A P hp hperiod hd
  have hfull : ∀ s, windowSum (multiplicity (indicator A) a b) s P = (P : ℤ) + 1 := by
    intro s
    rw [periodic_multiplicity_sum A a b P hp hperiod, hc]
  obtain ⟨z,_,_,hz⟩ := covering_overlap a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) hA 0
  have hsplit := windowSum_add (multiplicity (indicator A) a b) z 1 (P - 1)
  have hpadd : 1 + (P - 1) = P := by omega
  have hone : windowSum (multiplicity (indicator A) a b) z 1 =
      multiplicity (indicator A) a b z := by simp [windowSum]
  rw [hpadd, hfull, hone] at hsplit
  simp only [Nat.cast_one] at hsplit
  have hrest := le_windowSum hA (z + 1) (P - 1)
  have hsum : windowSum (multiplicity (indicator A) a b) (z + 1) (P - 1) = (P : ℤ) - 1 := by
    omega
  refine ⟨A,hA,z + 1,?_⟩
  intro t htl htu
  by_contra hne
  have hle := hA t
  have htwo : 2 ≤ multiplicity (indicator A) a b t := by omega
  have hbad := windowSum_lower_of_two hA (z + 1) (P - 1) ⟨t,htl,htu,htwo⟩
  omega

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointSemantics.lean =====
section
/-! The overlap-count definitions are equivalent to the usual statements that
distinct translates of `{0,a,b,a+b}` are disjoint, or that they cover `ℤ`. -/

namespace SymmetricFourPoint

def tile (a b : ℤ) : Finset ℤ := {0, a, b, a + b}

theorem mem_tile_iff_corner (a b r : ℤ) :
    r ∈ tile a b ↔ ∃ ef : Fin 2 × Fin 2, cornerOffset a b ef = r := by
  constructor
  · intro hr
    simp only [tile, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0,0), by simp [cornerOffset]⟩
    · exact ⟨(0,1), by simp [cornerOffset]⟩
    · exact ⟨(1,0), by simp [cornerOffset]⟩
    · exact ⟨(1,1), by simp [cornerOffset]; ring⟩
  · rintro ⟨⟨e,f⟩,rfl⟩
    fin_cases e <;> fin_cases f <;> simp [cornerOffset, tile, add_comm]

theorem cornerOffset_injective (a b : ℤ) (ha : 0 < a) (hab : a < b) :
    Function.Injective (cornerOffset a b) := by
  rintro ⟨e,f⟩ ⟨e',f'⟩ h
  fin_cases e <;> fin_cases f <;> fin_cases e' <;> fin_cases f' <;>
    simp [cornerOffset] at h ⊢ <;> omega

theorem packing_iff_unique_corners (A : Set ℤ) (a b : ℤ) :
    IsPacking A a b ↔ ∀ t ef ef', t - cornerOffset a b ef ∈ A →
      t - cornerOffset a b ef' ∈ A → ef = ef' := by
  classical
  constructor
  · intro h t ef ef' hef hef'
    have hm := h t
    rw [multiplicity_eq_card] at hm
    have hc : (coveredCorners A a b t).card ≤ 1 := by exact_mod_cast hm
    apply Finset.card_le_one.mp hc ef _ ef' _
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef'⟩
  · exact packing_of_unique_corners A a b

theorem covering_iff_corners (A : Set ℤ) (a b : ℤ) :
    IsCovering A a b ↔ ∀ t, ∃ ef, t - cornerOffset a b ef ∈ A := by
  classical
  constructor
  · intro h t
    have hm := h t
    rw [multiplicity_eq_card] at hm
    have hc : 0 < (coveredCorners A a b t).card := by omega
    obtain ⟨ef,hef⟩ := Finset.card_pos.mp hc
    exact ⟨ef, (Finset.mem_filter.mp hef).2⟩
  · exact covering_of_corners A a b

/-- Distinct centers cannot have a site in both translated tiles. -/
theorem packing_iff_disjoint_translates (A : Set ℤ) (a b : ℤ)
    (ha : 0 < a) (hab : a < b) :
    IsPacking A a b ↔
      ∀ (t c d : ℤ), c ∈ A → d ∈ A → t - c ∈ tile a b → t - d ∈ tile a b → c = d := by
  rw [packing_iff_unique_corners]
  constructor
  · intro h t c d hc hd htc htd
    obtain ⟨ef,hef⟩ := (mem_tile_iff_corner a b (t - c)).mp htc
    obtain ⟨ef',hef'⟩ := (mem_tile_iff_corner a b (t - d)).mp htd
    have ht1 : t - cornerOffset a b ef = c := by omega
    have ht2 : t - cornerOffset a b ef' = d := by omega
    have he := h t ef ef' (by rwa [ht1]) (by rwa [ht2])
    rw [he] at ht1
    omega
  · intro h t ef ef' hef hef'
    apply cornerOffset_injective a b ha hab
    have hc : t - (t - cornerOffset a b ef) ∈ tile a b := by
      apply (mem_tile_iff_corner a b _).mpr
      exact ⟨ef, by ring⟩
    have hd : t - (t - cornerOffset a b ef') ∈ tile a b := by
      apply (mem_tile_iff_corner a b _).mpr
      exact ⟨ef', by ring⟩
    have he := h t _ _ hef hef' hc hd
    omega

/-- Every integer belongs to a translate whose center is in `A`. -/
theorem covering_iff_translates_cover (A : Set ℤ) (a b : ℤ) :
    IsCovering A a b ↔ ∀ t : ℤ, ∃ c ∈ A, t - c ∈ tile a b := by
  rw [covering_iff_corners]
  constructor
  · intro h t
    obtain ⟨ef,hef⟩ := h t
    refine ⟨t - cornerOffset a b ef, hef, (mem_tile_iff_corner a b _).mpr ?_⟩
    exact ⟨ef, by ring⟩
  · intro h t
    obtain ⟨c,hc,htc⟩ := h t
    obtain ⟨ef,hef⟩ := (mem_tile_iff_corner a b (t - c)).mp htc
    refine ⟨ef, ?_⟩
    have he : t - cornerOffset a b ef = c := by omega
    rwa [he]

end SymmetricFourPoint
end

-- ===== from lean/Conjectures/SymmetricFourPointResult.lean =====
section
/-! The two parity cases exhaust all positive coprime steps. -/

namespace SymmetricFourPoint

/-- The exact packing and covering densities of `{0,a,b,a+b}` for every
positive coprime pair `a < b`. Densities count centers, not covered sites. -/
theorem symmetric_four_point_densities (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    packingDensity a b =
      (if a % 2 = 1 ∧ b % 2 = 1 then
        ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) else 1 / 4) ∧
    coveringDensity a b =
      (if a % 2 = 1 ∧ b % 2 = 1 then
        ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) else 1 / 4) := by
  by_cases hodd : a % 2 = 1 ∧ b % 2 = 1
  · simpa only [if_pos hodd] using densities_odd a b ha hab hcop hodd.1 hodd.2
  · have hparity : a % 2 ≠ b % 2 := by
      intro heq
      have hae : a % 2 = 0 := by omega
      have hbe : b % 2 = 0 := by omega
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (Nat.dvd_of_mod_eq_zero hae) (Nat.dvd_of_mod_eq_zero hbe) hcop
    simpa only [if_neg hodd] using densities_opposite_parity a b ha hab hcop hparity

end SymmetricFourPoint
end

open Prove2MeSymmetricFourTileDensity

open scoped BigOperators

/-! Bridge (new for this port). The platform measures densities on the prefixes `[0,N)` of `ℕ`,
the repository on the symmetric windows `[-N,N]`. Both density bounds of the repository come
from uniform bounds on all windows, which control the one-sided densities in the same way; the
four bound theorems are restated for the one-sided densities with the repository's proofs. -/
namespace SFBridge

open Filter Topology

theorem prefixDensity_eq (A : Set ℤ) (N : ℕ) :
    Prove2MeSymmetricFourTileDensity.prefixDensity A N = (NonmixedGap.count A 0 N : ℝ) / N := by
  classical
  unfold Prove2MeSymmetricFourTileDensity.prefixDensity
  congr 2
  unfold NonmixedGap.count NonmixedGap.occupied
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hA⟩
    simp at ht
    obtain ⟨a, ha, rfl⟩ := ht
    exact ⟨⟨by positivity, by exact_mod_cast ha⟩, hA⟩
  · rintro ⟨⟨h0, hN⟩, hA⟩
    refine ⟨?_, hA⟩
    simp
    exact ⟨t.toNat, by omega, by omega⟩

theorem prefix_nonneg (A : Set ℤ) (N : ℕ) : 0 ≤ Prove2MeSymmetricFourTileDensity.prefixDensity A N := by
  rw [prefixDensity_eq]; positivity

theorem prefix_le_one (A : Set ℤ) (N : ℕ) :
    Prove2MeSymmetricFourTileDensity.prefixDensity A N ≤ 1 := by
  rw [prefixDensity_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := NonmixedGap.count_le_length A (show (0 : ℤ) ≤ N by positivity)
    have h' : (NonmixedGap.count A 0 N : ℝ) ≤ N := by
      have : (NonmixedGap.count A 0 N : ℤ) ≤ N := by simpa using h
      exact_mod_cast this
    rw [div_le_one (by exact_mod_cast hN)]
    exact h'

theorem bdd_below (A : Set ℤ) :
    IsBoundedUnder (· ≥ ·) atTop (Prove2MeSymmetricFourTileDensity.prefixDensity A) :=
  isBoundedUnder_of ⟨0, fun N => prefix_nonneg A N⟩

theorem bdd_above (A : Set ℤ) :
    IsBoundedUnder (· ≤ ·) atTop (Prove2MeSymmetricFourTileDensity.prefixDensity A) :=
  isBoundedUnder_of ⟨1, fun N => prefix_le_one A N⟩

theorem one_upper (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → (NonmixedGap.count A u v : ℝ) ≤ δ*(v-u)+C) :
    Prove2MeSymmetricFourTileDensity.upperDensity A ≤ δ := by
  unfold Prove2MeSymmetricFourTileDensity.upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le (bdd_below A).isCoboundedUnder_le
  have he := (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)
  filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [prefixDensity_eq]
  have hh := h 0 N (by positivity)
  push_cast at hh
  rw [div_le_iff₀ hNpos]
  have : C ≤ ε * N := by
    rw [div_lt_iff₀ hNpos] at hN
    linarith
  nlinarith

theorem one_lower (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → δ*(v-u)-C ≤ (NonmixedGap.count A u v : ℝ)) :
    δ ≤ Prove2MeSymmetricFourTileDensity.lowerDensity A := by
  unfold Prove2MeSymmetricFourTileDensity.lowerDensity
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  have hε : 0 < δ - y := by linarith
  apply Filter.le_liminf_of_le (bdd_above A).isCoboundedUnder_ge
  have he := (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)
  filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [prefixDensity_eq]
  have hh := h 0 N (by positivity)
  push_cast at hh
  rw [le_div_iff₀ hNpos]
  have : C < (δ - y) * N := by
    rw [div_lt_iff₀ hNpos] at hN
    linarith
  nlinarith

theorem lower_le_upper (A : Set ℤ) :
    Prove2MeSymmetricFourTileDensity.lowerDensity A ≤
      Prove2MeSymmetricFourTileDensity.upperDensity A :=
  Filter.liminf_le_limsup (bdd_above A) (bdd_below A)

theorem periodic_one {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : NonmixedGap.IsPeriodic A P) :
    Prove2MeSymmetricFourTileDensity.upperDensity A = (NonmixedGap.count A 0 P : ℝ) / P ∧
      Prove2MeSymmetricFourTileDensity.lowerDensity A = (NonmixedGap.count A 0 P : ℝ) / P := by
  have hb := NonmixedGap.periodic_interval_bounds hP hA
  have hu := one_upper A _ P (fun u v huv => (hb u v huv).2)
  have hl := one_lower A _ P (fun u v huv => (hb u v huv).1)
  have hlu := lower_le_upper A
  constructor <;> linarith

end SFBridge

namespace SymmetricFourPoint

theorem odd_packing_upperDensity_one (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1) (A : Set ℤ) (hA : IsPacking A a b) :
    Prove2MeSymmetricFourTileDensity.upperDensity A ≤
      ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) := by
  let P : ℝ := packingLength a b
  have hp : 0 < packingLength a b := by dsimp [packingLength]; omega
  have hP : 0 < P := by dsimp [P]; exact_mod_cast hp
  apply SFBridge.one_upper A _ ((2 * P * (a + b : ℝ) + P - 1) / (4 * P))
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hnR : (n : ℝ) = (v : ℝ) - u := by exact_mod_cast hn
  have hcount : windowSum (indicator A) u n = (NonmixedGap.count A u v : ℤ) := by
    rw [windowSum_indicator, hn, add_sub_cancel]
  have hb := packing_count_bound a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) hA u n
  rw [hcount] at hb
  have hbR : 4 * P * (NonmixedGap.count A u v : ℝ) ≤
      (P - 1) * n + 2 * P * (a + b : ℝ) + P - 1 := by
    dsimp [P]
    exact_mod_cast hb
  rw [hnR] at hbR
  calc
    (NonmixedGap.count A u v : ℝ) ≤
        ((P - 1) * ((v : ℝ) - u) + 2 * P * (a + b : ℝ) + P - 1) / (4 * P) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * P)).2
      nlinarith only [hbR]
    _ = ((packingLength a b : ℝ) - 1) / (4 * packingLength a b) * (v - u) +
        (2 * P * (a + b : ℝ) + P - 1) / (4 * P) := by dsimp [P]; ring

theorem odd_covering_lowerDensity_one (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1) (A : Set ℤ) (hA : IsCovering A a b) :
    ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) ≤
      Prove2MeSymmetricFourTileDensity.lowerDensity A := by
  let Q : ℝ := coveringLength a b
  have hp : 0 < coveringLength a b := by dsimp [coveringLength]; omega
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hp
  apply SFBridge.one_lower A _ ((2 * Q * (a + b : ℝ) + Q - 1) / (4 * Q))
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hnR : (n : ℝ) = (v : ℝ) - u := by exact_mod_cast hn
  have hcount : windowSum (indicator A) u n = (NonmixedGap.count A u v : ℤ) := by
    rw [windowSum_indicator, hn, add_sub_cancel]
  have hb := covering_count_bound a b ha hab haodd hbodd (indicator A)
    (indicator_nonneg A) (indicator_le_one A) hA u n
  rw [hcount] at hb
  have hbR : (Q + 1) * n - 2 * Q * (a + b : ℝ) - (Q - 1) ≤
      4 * Q * (NonmixedGap.count A u v : ℝ) := by
    dsimp [Q]
    exact_mod_cast hb
  rw [hnR] at hbR
  calc
    ((coveringLength a b : ℝ) + 1) / (4 * coveringLength a b) * (v - u) -
        (2 * Q * (a + b : ℝ) + Q - 1) / (4 * Q) =
        ((Q + 1) * ((v : ℝ) - u) - 2 * Q * (a + b : ℝ) - (Q - 1)) / (4 * Q) := by
      dsimp [Q]; ring
    _ ≤ (NonmixedGap.count A u v : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * Q)).2
      nlinarith only [hbR]

theorem packing_upper_quarter_one (a b : ℕ) (A : Set ℤ) (hA : IsPacking A a b) :
    Prove2MeSymmetricFourTileDensity.upperDensity A ≤ 1 / 4 := by
  apply SFBridge.one_upper A (1 / 4) ((a + b : ℝ) / 2)
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hsum := windowSum_le hA u n
  have hm := (windowSum_multiplicity_bounds (indicator_nonneg A)
    (indicator_le_one A) a b u n).1
  rw [windowSum_indicator, hn, add_sub_cancel] at hm
  have hI : 4 * (NonmixedGap.count A u v : ℤ) ≤ (v - u) + 2 * (a + b : ℤ) := by omega
  have hR : 4 * (NonmixedGap.count A u v : ℝ) ≤ (v - u) + 2 * (a + b : ℝ) := by exact_mod_cast hI
  linarith only [hR]

theorem covering_lower_quarter_one (a b : ℕ) (A : Set ℤ) (hA : IsCovering A a b) :
    1 / 4 ≤ Prove2MeSymmetricFourTileDensity.lowerDensity A := by
  apply SFBridge.one_lower A (1 / 4) ((a + b : ℝ) / 2)
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := by dsimp [n]; omega
  have hsum := le_windowSum hA u n
  have hm := (windowSum_multiplicity_bounds (indicator_nonneg A)
    (indicator_le_one A) a b u n).2
  rw [windowSum_indicator, hn, add_sub_cancel] at hm
  have hI : v - u - 2 * (a + b : ℤ) ≤ 4 * (NonmixedGap.count A u v : ℤ) := by omega
  have hR : v - u - 2 * (a + b : ℝ) ≤ 4 * (NonmixedGap.count A u v : ℝ) := by exact_mod_cast hI
  linarith only [hR]


end SymmetricFourPoint

namespace SFBridge

theorem tile_mem (a b : ℕ) (x : ℤ) :
    x ∈ Prove2MeSymmetricFourTileDensity.tile a b ↔ x ∈ SymmetricFourPoint.tile (a : ℤ) (b : ℤ) := by
  simp [Prove2MeSymmetricFourTileDensity.tile, SymmetricFourPoint.tile]

theorem packs_iff (a b : ℕ) (ha : 0 < a) (hab : a < b) (A : Set ℤ) :
    Prove2MeSymmetricFourTileDensity.Packs (Prove2MeSymmetricFourTileDensity.tile a b) A ↔
      SymmetricFourPoint.IsPacking A a b := by
  rw [SymmetricFourPoint.packing_iff_disjoint_translates A a b (by exact_mod_cast ha)
    (by exact_mod_cast hab)]
  unfold Prove2MeSymmetricFourTileDensity.Packs Prove2MeSymmetricFourTileDensity.translate
  constructor
  · intro h t c d hc hd htc htd
    by_contra hne
    have hdis := h c hc d hd hne
    exact Set.disjoint_left.mp hdis (show t - c ∈ Prove2MeSymmetricFourTileDensity.tile a b from
      (tile_mem a b _).mpr htc) ((tile_mem a b _).mpr htd)
  · intro h p hp q hq hne
    rw [Set.disjoint_left]
    intro t htp htq
    exact hne (h t p q hp hq ((tile_mem a b _).mp htp) ((tile_mem a b _).mp htq))

theorem covers_iff (a b : ℕ) (A : Set ℤ) :
    Prove2MeSymmetricFourTileDensity.Covers (Prove2MeSymmetricFourTileDensity.tile a b) A ↔
      SymmetricFourPoint.IsCovering A a b := by
  rw [SymmetricFourPoint.covering_iff_translates_cover]
  unfold Prove2MeSymmetricFourTileDensity.Covers Prove2MeSymmetricFourTileDensity.translate
  constructor
  · intro h t
    obtain ⟨c, hc, ht⟩ := h t
    exact ⟨c, hc, (tile_mem a b _).mp ht⟩
  · intro h t
    obtain ⟨c, hc, ht⟩ := h t
    exact ⟨c, hc, (tile_mem a b _).mpr ht⟩

theorem packing_eq (a b : ℕ) (ha : 0 < a) (hab : a < b) (d : ℝ)
    (hbound : ∀ A, SymmetricFourPoint.IsPacking A a b →
      Prove2MeSymmetricFourTileDensity.upperDensity A ≤ d)
    (A : Set ℤ) (hA : SymmetricFourPoint.IsPacking A a b)
    (hd : Prove2MeSymmetricFourTileDensity.upperDensity A = d) :
    Prove2MeSymmetricFourTileDensity.packing (Prove2MeSymmetricFourTileDensity.tile a b) = d := by
  unfold Prove2MeSymmetricFourTileDensity.packing
  have hmem : d ∈ {v : ℝ | ∃ A : Set ℤ, Prove2MeSymmetricFourTileDensity.Packs
      (Prove2MeSymmetricFourTileDensity.tile a b) A ∧
      v = Prove2MeSymmetricFourTileDensity.upperDensity A} :=
    ⟨A, (packs_iff a b ha hab A).mpr hA, hd.symm⟩
  have hupper : ∀ r ∈ {v : ℝ | ∃ A : Set ℤ, Prove2MeSymmetricFourTileDensity.Packs
      (Prove2MeSymmetricFourTileDensity.tile a b) A ∧
      v = Prove2MeSymmetricFourTileDensity.upperDensity A}, r ≤ d := by
    rintro r ⟨B, hB, rfl⟩
    exact hbound B ((packs_iff a b ha hab B).mp hB)
  exact le_antisymm (csSup_le ⟨d, hmem⟩ hupper) (le_csSup ⟨d, hupper⟩ hmem)

theorem covering_eq (a b : ℕ) (d : ℝ)
    (hbound : ∀ A, SymmetricFourPoint.IsCovering A a b →
      d ≤ Prove2MeSymmetricFourTileDensity.lowerDensity A)
    (A : Set ℤ) (hA : SymmetricFourPoint.IsCovering A a b)
    (hd : Prove2MeSymmetricFourTileDensity.lowerDensity A = d) :
    Prove2MeSymmetricFourTileDensity.covering (Prove2MeSymmetricFourTileDensity.tile a b) = d := by
  unfold Prove2MeSymmetricFourTileDensity.covering
  have hmem : d ∈ {v : ℝ | ∃ A : Set ℤ, Prove2MeSymmetricFourTileDensity.Covers
      (Prove2MeSymmetricFourTileDensity.tile a b) A ∧
      v = Prove2MeSymmetricFourTileDensity.lowerDensity A} :=
    ⟨A, (covers_iff a b A).mpr hA, hd.symm⟩
  have hlower : ∀ r ∈ {v : ℝ | ∃ A : Set ℤ, Prove2MeSymmetricFourTileDensity.Covers
      (Prove2MeSymmetricFourTileDensity.tile a b) A ∧
      v = Prove2MeSymmetricFourTileDensity.lowerDensity A}, d ≤ r := by
    rintro r ⟨B, hB, rfl⟩
    exact hbound B ((covers_iff a b B).mp hB)
  exact le_antisymm (csInf_le ⟨d, hlower⟩ hmem) (le_csInf ⟨d, hmem⟩ hlower)

end SFBridge

open Prove2MeSymmetricFourTileDensity

theorem solution (a b : ℕ) (ha : 0 < a) (hb : a < b) (hcoprime : Nat.Coprime a b) :
    let T := tile a b
    let P := (a : ℝ)*b+b-a
    let Q := (a : ℝ)*b+b+a
    if Odd a ∧ Odd b then
      packing T = (P-1)/(4*P) ∧ covering T = (Q+1)/(4*Q)
    else packing T = 1/4 ∧ covering T = 1/4 := by
  intro T P Q
  have hPc : ((SymmetricFourPoint.packingLength a b : ℕ) : ℝ) = P := by
    unfold SymmetricFourPoint.packingLength
    have : a ≤ a * b + b := by nlinarith
    push_cast [Nat.cast_sub this]
    ring
  have hQc : ((SymmetricFourPoint.coveringLength a b : ℕ) : ℝ) = Q := by
    unfold SymmetricFourPoint.coveringLength
    push_cast
    ring
  split_ifs with hodd
  · have haodd : a % 2 = 1 := Nat.odd_iff.mp hodd.1
    have hbodd : b % 2 = 1 := Nat.odd_iff.mp hodd.2
    constructor
    · obtain ⟨A, hA, hper, hu, _⟩ :=
        SymmetricFourPoint.odd_packing_witness a b ha hb hcoprime haodd hbodd
      have hp : (0 : ℤ) < (SymmetricFourPoint.packingLength a b : ℤ) := by
        unfold SymmetricFourPoint.packingLength; omega
      have h1 := (SFBridge.periodic_one hp hper).1
      rw [NonmixedGap.periodic_upperDensity hp hper] at hu
      rw [hu] at h1
      rw [← hPc]
      exact SFBridge.packing_eq a b ha hb _
        (SymmetricFourPoint.odd_packing_upperDensity_one a b ha hb haodd hbodd) A hA h1
    · obtain ⟨A, hA, hper, _, hl⟩ :=
        SymmetricFourPoint.odd_covering_witness a b ha hb hcoprime haodd hbodd
      have hp : (0 : ℤ) < (SymmetricFourPoint.coveringLength a b : ℤ) := by
        unfold SymmetricFourPoint.coveringLength; omega
      have h1 := (SFBridge.periodic_one hp hper).2
      rw [NonmixedGap.periodic_lowerDensity hp hper] at hl
      rw [hl] at h1
      rw [← hQc]
      exact SFBridge.covering_eq a b _
        (SymmetricFourPoint.odd_covering_lowerDensity_one a b ha hb haodd hbodd) A hA h1
  · have hparity : a % 2 ≠ b % 2 := by
      intro heq
      apply hodd
      have hae : a % 2 = 1 := by
        by_contra hne
        have h0a : a % 2 = 0 := by omega
        have h0b : b % 2 = 0 := by omega
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (Nat.dvd_of_mod_eq_zero h0a) (Nat.dvd_of_mod_eq_zero h0b) hcoprime
      exact ⟨Nat.odd_iff.mpr hae, Nat.odd_iff.mpr (by omega)⟩
    obtain ⟨A, ht, _, _⟩ := SymmetricFourPoint.opposite_parity_tiling a b ha hb hcoprime hparity
    have hP : SymmetricFourPoint.IsPacking A a b := fun t => le_of_eq (ht t)
    have hC : SymmetricFourPoint.IsCovering A a b := fun t => le_of_eq (ht t).symm
    have hu := SymmetricFourPoint.packing_upper_quarter_one a b A hP
    have hl := SymmetricFourPoint.covering_lower_quarter_one a b A hC
    have hlu := SFBridge.lower_le_upper A
    have hU : Prove2MeSymmetricFourTileDensity.upperDensity A = 1/4 := by linarith
    have hL : Prove2MeSymmetricFourTileDensity.lowerDensity A = 1/4 := by linarith
    exact ⟨SFBridge.packing_eq a b ha hb _ (SymmetricFourPoint.packing_upper_quarter_one a b) A hP hU,
      SFBridge.covering_eq a b _ (SymmetricFourPoint.covering_lower_quarter_one a b) A hC hL⟩
