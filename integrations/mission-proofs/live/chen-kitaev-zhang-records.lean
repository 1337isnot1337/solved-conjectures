import Mathlib
import Definitions.Def_Prove2MeCKZRecordDistributions

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b
(https://github.com/1337isnot1337/solved-conjectures), curated by OpenAI Codex and Cinna Davis
(results/chen-kitaev-zhang-records). The merged module closure of
lean/Conjectures/CKZBridge.lean has two parts under two licences:

* lean/Conjectures/CKZ{Bridge,Certificates,Composition,Low,LowSeries,Pell,Polynomial,
  Soundness}.lean, used under the repository's MIT License (notice below);
* lean/Conjectures/CKZUpstream/D5/**, adapted by the repository from the trureturing project
  (https://github.com/the-omega-institute/trureturing, commit
  bba1aad31d92f0ac31774c3a7e7c04a3db945c56), which supplies the all-index tail proof of
  Chen-Kitaev-Zhang's Conjecture 2 and the separable-permutation decomposition; used under the
  Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). These files were
  modified (by the repository, see its CKZUpstream/PROVENANCE.md, and here as described below).

The conjectures are Conjectures 1 and 3 of Chen, Kitaev and Zhang, "Distributions of statistics
on separable permutations".

MIT License (for the repository part):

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

Changes for Prove2Me: all modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); `set_option autoImplicit false` added; backports for the older Mathlib: `PowerSeries.derivative` takes its ring explicitly (`PowerSeries.derivative ℤ`),
`ite_eq_left/right` -> `if_pos/if_neg`, `dite_eq_right` -> `dif_neg`, five binary operators respaced,
and two compatibility lemmas proved before the modules (`PowerSeries.coeff_ofNat_mul`,
`PowerSeries.constantCoeff_subst_of_constantCoeff_zero`, the latter specialised to ℤ).
New: the namespace `CKZPlatformBridge` (the platform's `Contains`/`Separable` agree with the
upstream `Avoids` via the value patterns 2413 and 3142; `Reducible` is `HasProperCut false`,
by two counting lemmas; `records` are `rmax`/`lmin`/`lmax`/`rmin`; and the platform `count`
equals `reducibleCount`/`irreducibleCount`, and for the class of all separable permutations
`allStatCount`) and the final `solution`, which applies `CKZBridge.four_records_unimodal`. The 51 `decide +kernel` checks are unchanged (no
`native_decide`).
-/

set_option autoImplicit false

/-- Backport: coefficients of a numeral times a power series. -/
@[simp] theorem PowerSeries.coeff_ofNat_mul {R : Type*} [Semiring R] (n : ℕ) (φ : PowerSeries R)
    (a : ℕ) [a.AtLeastTwo] :
    PowerSeries.coeff n ((no_index (OfNat.ofNat a : PowerSeries R)) * φ) =
      (OfNat.ofNat a : R) * PowerSeries.coeff n φ := by
  rw [← map_ofNat (PowerSeries.C (R := R)) a, PowerSeries.coeff_C_mul]

/-- Backport: the constant coefficient of a substitution into a series without constant term. -/
theorem PowerSeries.constantCoeff_subst_of_constantCoeff_zero {a : PowerSeries ℤ}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries ℤ) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) =
      algebraMap ℤ ℤ (PowerSeries.constantCoeff f) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [map_pow, ← PowerSeries.constantCoeff_eq, ha, zero_pow hd, smul_zero]

-- ===== from lean/Conjectures/CKZCertificates.lean =====
section
/-! Exact finite integer-list certificates for the credited Newton-kernel argument. -/
namespace CKZCertificates

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::add xs ys

def scale (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c*·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x::xs, ys => add (scale x ys) (0::mul xs ys)

def power (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => mul xs (power xs n)

def derivativeAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, x::xs => ((k : ℤ)*x)::derivativeAux (k+1) xs

def derivative : List ℤ → List ℤ
  | [] => []
  | _::xs => derivativeAux 1 xs

def a : List ℤ := [0,3,2]
def b : List ℤ := [0,1,3,3,1]
def E1 : List ℤ := mul (power [1,1] 2) [1,-1,-2,3]
def E2 : List ℤ := mul (power [1,1] 2) [1,-2,-2,4]

def T (r : ℕ) : List ℤ :=
  (List.range (r/2+1)).foldl (fun acc j =>
    add acc (scale (((2*j).choose j / (j+1) * r.choose (2*j) : ℕ) : ℤ)
      (mul (power a (r-2*j)) (power b j)))) []

def G (r : ℕ) : List ℤ :=
  add (mul (power [1,1] 2) (add (T r) (T (r+1))))
    (scale (-1) (mul [0,1,0,-1] (add (T r) (add (scale 2 (T (r+1))) (T (r+2))))))

def numerator (f : List ℤ) : List ℤ := mul (power [1,1] 2) (derivative f)

def certPrefix (xs : List ℤ) : List ℤ :=
  (xs.foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) (0,0,[])).2.2

def certOK (f : List ℤ) : Bool :=
  (0 ≤ f.headD 0) && (certPrefix (numerator f)).all (fun v => 0 ≤ v)

theorem cert_G0 : certOK (G 0) = true := by decide +kernel

theorem cert_G1 : certOK (G 1) = true := by decide +kernel
theorem cert_G2 : certOK (G 2) = true := by decide +kernel
theorem cert_G3 : certOK (G 3) = true := by decide +kernel
theorem cert_G4 : certOK (G 4) = true := by decide +kernel
theorem cert_G5 : certOK (G 5) = true := by decide +kernel
theorem cert_G6 : certOK (G 6) = true := by decide +kernel
theorem cert_G7 : certOK (G 7) = true := by decide +kernel
theorem cert_G8 : certOK (G 8) = true := by decide +kernel
theorem cert_G9 : certOK (G 9) = true := by decide +kernel
theorem cert_G10 : certOK (G 10) = true := by decide +kernel
theorem cert_G11 : certOK (G 11) = true := by decide +kernel
theorem cert_E1T1 : certOK (mul E1 (T 1)) = true := by decide +kernel
theorem cert_E1T2 : certOK (mul E1 (T 2)) = true := by decide +kernel
theorem cert_E2T13 : certOK (mul E2 (T 13)) = true := by decide +kernel
theorem cert_E2T14 : certOK (mul E2 (T 14)) = true := by decide +kernel

def trim : List ℤ → List ℤ
  | [] => []
  | x::xs => let ys := trim xs; if x = 0 ∧ ys = [] then [] else x::ys

def certificateIdentity (f : List ℤ) : Bool :=
  let N := numerator f
  let state := N.foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) (0,0,[])
  let v := state.2.2.reverse
  let tail := List.replicate N.length 0 ++ [2*state.1+state.2.1,state.1]
  decide (trim (add (mul [1,-2,-1] v) tail) = trim N)

theorem identity_G0 : certificateIdentity (G 0) = true := by decide +kernel

theorem identity_G1 : certificateIdentity (G 1) = true := by decide +kernel
theorem identity_G2 : certificateIdentity (G 2) = true := by decide +kernel
theorem identity_G3 : certificateIdentity (G 3) = true := by decide +kernel
theorem identity_G4 : certificateIdentity (G 4) = true := by decide +kernel
theorem identity_G5 : certificateIdentity (G 5) = true := by decide +kernel
theorem identity_G6 : certificateIdentity (G 6) = true := by decide +kernel
theorem identity_G7 : certificateIdentity (G 7) = true := by decide +kernel
theorem identity_G8 : certificateIdentity (G 8) = true := by decide +kernel
theorem identity_G9 : certificateIdentity (G 9) = true := by decide +kernel
theorem identity_G10 : certificateIdentity (G 10) = true := by decide +kernel
theorem identity_G11 : certificateIdentity (G 11) = true := by decide +kernel
theorem identity_E1T1 : certificateIdentity (mul E1 (T 1)) = true := by decide +kernel
theorem identity_E1T2 : certificateIdentity (mul E1 (T 2)) = true := by decide +kernel
theorem identity_E2T13 : certificateIdentity (mul E2 (T 13)) = true := by decide +kernel
theorem identity_E2T14 : certificateIdentity (mul E2 (T 14)) = true := by decide +kernel

end CKZCertificates
end

-- ===== from lean/Conjectures/CKZPolynomial.lean =====
section
/-! Relating executable integer lists to the mathematical kernel polynomials. -/
namespace CKZCertificates
open Polynomial

noncomputable def toPolynomial : List ℤ → ℤ[X]
  | [] => 0
  | x::xs => C x + X * toPolynomial xs

theorem toPolynomial_add (xs ys : List ℤ) : toPolynomial (add xs ys) = toPolynomial xs + toPolynomial ys := by
  induction xs generalizing ys with
  | nil => simp [add, toPolynomial]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, toPolynomial]
    | cons y ys => simp only [add, toPolynomial, ih, map_add]; ring

theorem toPolynomial_scale (c : ℤ) (xs : List ℤ) :
    toPolynomial (scale c xs) = C c * toPolynomial xs := by
  induction xs with
  | nil => simp [scale, toPolynomial]
  | cons x xs ih =>
    change C (c*x) + X*toPolynomial (scale c xs) = C c * (C x + X*toPolynomial xs)
    rw [ih, map_mul]
    ring

theorem toPolynomial_mul (xs ys : List ℤ) : toPolynomial (mul xs ys) = toPolynomial xs * toPolynomial ys := by
  induction xs with
  | nil => simp [mul, toPolynomial]
  | cons x xs ih =>
    simp only [mul, toPolynomial_add, toPolynomial_scale, toPolynomial, map_zero, zero_add, ih]
    ring

theorem toPolynomial_power (xs : List ℤ) (n : ℕ) : toPolynomial (power xs n) = toPolynomial xs ^ n := by
  induction n with
  | zero => simp [power, toPolynomial]
  | succ n ih => simp only [power, toPolynomial_mul, ih, pow_succ']

theorem toPolynomial_derivativeAux (k : ℕ) (xs : List ℤ) :
    toPolynomial (derivativeAux k xs) = C (k : ℤ)*toPolynomial xs + X*(toPolynomial xs).derivative := by
  induction xs generalizing k with
  | nil => simp [derivativeAux, toPolynomial]
  | cons x xs ih =>
    simp only [derivativeAux, toPolynomial, ih, derivative_C, derivative_mul,
      derivative_X, zero_add, one_mul, Nat.cast_add, Nat.cast_one, map_add, map_mul, C_1]
    ring

theorem toPolynomial_derivative (xs : List ℤ) :
    toPolynomial (derivative xs) = (toPolynomial xs).derivative := by
  cases xs with
  | nil => simp [derivative, toPolynomial]
  | cons x xs =>
    simp [derivative, toPolynomial_derivativeAux, toPolynomial, derivative_add,
      derivative_mul, derivative_X]

theorem coeff_toPolynomial (xs : List ℤ) (j : ℕ) : (toPolynomial xs).coeff j = xs.getD j 0 := by
  induction xs generalizing j with
  | nil => simp [toPolynomial]
  | cons x xs ih =>
    cases j with
    | zero => simp [toPolynomial]
    | succ j =>
      change (C x + X*toPolynomial xs).coeff (j+1) = _
      rw [coeff_add, coeff_C, coeff_X_mul, ih]
      simp

theorem toPolynomial_fold {α : Type} (xs : List α) (f : α → List ℤ) (init : List ℤ) :
    toPolynomial (xs.foldl (fun acc j => add acc (f j)) init) =
      toPolynomial init + (xs.map (fun j => toPolynomial (f j))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, toPolynomial_add, List.map_cons, List.sum_cons]; ring

theorem sum_map_range (n : ℕ) (f : ℕ → ℤ[X]) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem toPolynomial_T (r : ℕ) :
    toPolynomial (T r) =
      ∑ j ∈ Finset.range (r/2+1),
        C (((2*j).choose j / (j+1) * r.choose (2*j) : ℕ) : ℤ) *
          toPolynomial a^(r-2*j) * toPolynomial b^j := by
  unfold T
  rw [toPolynomial_fold]
  simp only [toPolynomial, zero_add, toPolynomial_scale, toPolynomial_mul, toPolynomial_power,
    sum_map_range, ← mul_assoc]

theorem toPolynomial_a : toPolynomial a = (X : ℤ[X])*(3+2*X) := by
  simp [a, toPolynomial]; ring

theorem toPolynomial_b : toPolynomial b = (X : ℤ[X])*(1+X)^3 := by
  simp [b, toPolynomial]; ring

theorem toPolynomial_E1 : toPolynomial E1 = (1+X)^2*(1-X-2*X^2+3*X^3) := by
  simp [E1, toPolynomial_mul, toPolynomial_power, toPolynomial]; ring_nf; simp

theorem toPolynomial_E2 : toPolynomial E2 = (1+X)^2*(1-2*X-2*X^2+4*X^3) := by
  simp [E2, toPolynomial_mul, toPolynomial_power, toPolynomial]; ring_nf; simp

theorem toPolynomial_G (r : ℕ) : toPolynomial (G r) =
    (1+X)^2*(toPolynomial (T r)+toPolynomial (T (r+1))) -
      X*(1-X)*(1+X)*(toPolynomial (T r)+2*toPolynomial (T (r+1))+toPolynomial (T (r+2))) := by
  simp [G, toPolynomial_add, toPolynomial_mul, toPolynomial_power, toPolynomial_scale, toPolynomial]
  ring

theorem toPolynomial_numerator (f : List ℤ) :
    toPolynomial (numerator f) = (1+X)^2*(toPolynomial f).derivative := by
  simp [numerator, toPolynomial_mul, toPolynomial_power, toPolynomial_derivative, toPolynomial]

theorem toPolynomial_trim (xs : List ℤ) : toPolynomial (trim xs) = toPolynomial xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trim]
    split
    · rename_i h
      obtain ⟨rfl, hxs⟩ := h
      rw [hxs] at ih
      simpa [toPolynomial] using ih.symm
    · simp only [toPolynomial, ih]

theorem toPolynomial_shift (n : ℕ) (xs : List ℤ) :
    toPolynomial (List.replicate n 0 ++ xs) = X^n * toPolynomial xs := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.cons_append, toPolynomial, map_zero,
      zero_add, ih, pow_succ']; ring

theorem certificateIdentity_sound (f : List ℤ) (h : certificateIdentity f = true) :
    let N := numerator f
    let state := N.foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) (0,0,[])
    let V := toPolynomial state.2.2.reverse
    (1-2*X-X^2)*V + X^N.length*(C (2*state.1+state.2.1) + X*C state.1) =
      (1+X)^2*(toPolynomial f).derivative := by
  dsimp only
  have heq := of_decide_eq_true h
  have hp := congrArg toPolynomial heq
  simp only [toPolynomial_trim, toPolynomial_add, toPolynomial_mul, toPolynomial_shift,
    toPolynomial_numerator] at hp
  convert hp using 1; simp [toPolynomial]; ring_nf; simp

def StateInv (st : ℤ × ℤ × List ℤ) : Prop :=
  (st.1 = 0 ∨ st.1 ∈ st.2.2) ∧ (st.2.1 = 0 ∨ st.2.1 ∈ st.2.2)

theorem fold_state_inv (xs : List ℤ) (st : ℤ × ℤ × List ℤ) (h : StateInv st) :
    StateInv (xs.foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) st) := by
  induction xs generalizing st with
  | nil => exact h
  | cons p xs ih =>
    apply ih
    constructor
    · right; simp
    · rcases h.1 with hzero | hmem
      · left; exact hzero
      · right; simp [hmem]

theorem cert_state_nonneg (f : List ℤ) (h : certOK f = true) :
    let st := (numerator f).foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) (0,0,[])
    0 ≤ st.1 ∧ 0 ≤ st.2.1 ∧ ∀ v ∈ st.2.2.reverse, 0 ≤ v := by
  have hall : ∀ v ∈ certPrefix (numerator f), 0 ≤ v := by
    have hb := (Bool.and_eq_true_iff.mp h).2
    exact fun v hv => of_decide_eq_true ((List.all_eq_true.mp hb) v hv)
  have hinv := fold_state_inv (numerator f) (0,0,[]) (by simp [StateInv])
  dsimp only [StateInv] at hinv
  dsimp only
  constructor
  · rcases hinv.1 with hz | hm
    · rw [hz]
    · exact hall _ hm
  constructor
  · rcases hinv.2 with hz | hm
    · rw [hz]
    · exact hall _ hm
  · intro v hv
    exact hall v (List.mem_reverse.mp hv)

theorem nonneg_coeff_of_list (xs : List ℤ) (h : ∀ v ∈ xs, 0 ≤ v) (j : ℕ) :
    0 ≤ (toPolynomial xs).coeff j := by
  rw [coeff_toPolynomial]
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => exact h x (by simp)
    | succ j =>
      apply ih
      intro v hv
      exact h v (by simp [hv])

end CKZCertificates
end

-- ===== from lean/Conjectures/CKZPell.lean =====
section
/-! The positive inverse of the quadratic denominator in the Newton certificate. -/
namespace CKZPell

def pell : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => 2*pell (n+1)+pell n

def series : PowerSeries ℤ := PowerSeries.mk (fun n => (pell n : ℤ))

theorem coeff_series (n : ℕ) : PowerSeries.coeff n series = (pell n : ℤ) := by
  simp [series]

theorem coeff_X_series_succ (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.X*series) = (pell n : ℤ) := by
  simpa only [pow_one, coeff_series] using (PowerSeries.coeff_X_pow_mul series 1 n)

theorem coeff_X2_series_succ_succ (n : ℕ) :
    PowerSeries.coeff (n+2) (PowerSeries.X^2*series) = (pell n : ℤ) := by
  exact (PowerSeries.coeff_X_pow_mul series 2 n).trans (coeff_series n)

theorem series_equation :
    (1-2*PowerSeries.X-PowerSeries.X^2)*series = 1 := by
  have heq : (1-2*PowerSeries.X-PowerSeries.X^2)*series =
      series - 2*(PowerSeries.X*series) - PowerSeries.X^2*series := by ring
  rw [heq]
  ext n
  cases n with
  | zero => simp [series, pell, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero =>
      simp [map_sub, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_X_pow_mul', coeff_series, pell]
    | succ n =>
      simp only [map_sub, PowerSeries.coeff_ofNat_mul, coeff_X2_series_succ_succ, coeff_series,
        PowerSeries.coeff_one, show n+2 ≠ 0 by omega, ↓reduceIte]
      have hshift := coeff_X_series_succ (n+1)
      simp only [show n+1+1 = n+2 by omega] at hshift
      rw [hshift]
      simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

end CKZPell
end

-- ===== from lean/Conjectures/CKZSoundness.lean =====
section
/-! The finite certificates imply an all-index positive Newton-kernel series. -/
namespace CKZCertificates
open Polynomial

def SeriesNonneg (f : PowerSeries ℤ) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f

theorem seriesNonneg_add {f g : PowerSeries ℤ} (hf : SeriesNonneg f) (hg : SeriesNonneg g) :
    SeriesNonneg (f+g) := by
  intro n
  simp only [map_add]
  exact add_nonneg (hf n) (hg n)

theorem seriesNonneg_mul {f g : PowerSeries ℤ} (hf : SeriesNonneg f) (hg : SeriesNonneg g) :
    SeriesNonneg (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_nonneg
  intro z hz
  exact mul_nonneg (hf z.1) (hg z.2)

theorem seriesNonneg_X : SeriesNonneg (PowerSeries.X : PowerSeries ℤ) := by
  intro n
  rw [PowerSeries.coeff_X]
  split_ifs <;> omega

theorem seriesNonneg_C (c : ℤ) (hc : 0 ≤ c) : SeriesNonneg (PowerSeries.C c) := by
  intro n
  rw [PowerSeries.coeff_C]
  split_ifs <;> omega

theorem seriesNonneg_pow {f : PowerSeries ℤ} (hf : SeriesNonneg f) (n : ℕ) :
    SeriesNonneg (f^n) := by
  induction n with
  | zero => simpa using seriesNonneg_C 1 (by norm_num)
  | succ n ih => simpa [pow_succ] using seriesNonneg_mul ih hf

theorem seriesNonneg_pell : SeriesNonneg CKZPell.series := by
  intro n
  rw [CKZPell.coeff_series]
  exact Int.natCast_nonneg _

noncomputable def certState (f : List ℤ) : ℤ × ℤ × List ℤ :=
  (numerator f).foldl (fun st p => let v := p+2*st.1+st.2.1; (v,st.1,v::st.2.2)) (0,0,[])

noncomputable def certifiedSeries (f : List ℤ) : PowerSeries ℤ :=
  (toPolynomial (certState f).2.2.reverse : PowerSeries ℤ) +
    PowerSeries.X^(numerator f).length *
      (PowerSeries.C (2*(certState f).1+(certState f).2.1) +
        PowerSeries.X*PowerSeries.C (certState f).1) * CKZPell.series

theorem certifiedSeries_nonneg (f : List ℤ) (h : certOK f = true) :
    SeriesNonneg (certifiedSeries f) := by
  have hs := cert_state_nonneg f h
  change 0 ≤ (certState f).1 ∧ 0 ≤ (certState f).2.1 ∧
    ∀ v ∈ (certState f).2.2.reverse, 0 ≤ v at hs
  unfold certifiedSeries
  apply seriesNonneg_add
  · intro j
    rw [Polynomial.coeff_coe]
    exact nonneg_coeff_of_list _ hs.2.2 j
  · apply seriesNonneg_mul
    · apply seriesNonneg_mul (seriesNonneg_pow seriesNonneg_X _)
      apply seriesNonneg_add
      · apply seriesNonneg_C; omega
      · exact seriesNonneg_mul seriesNonneg_X (seriesNonneg_C _ hs.1)
    · exact seriesNonneg_pell

theorem certifiedSeries_equation (f : List ℤ) (h : certificateIdentity f = true) :
    (1-2*PowerSeries.X-PowerSeries.X^2)*certifiedSeries f =
      (((1+X)^2*(toPolynomial f).derivative : ℤ[X]) : PowerSeries ℤ) := by
  have hp := certificateIdentity_sound f h
  change (1-2*X-X^2)*toPolynomial (certState f).2.2.reverse +
    X^(numerator f).length*(C (2*(certState f).1+(certState f).2.1) +
      X*C (certState f).1) = (1+X)^2*(toPolynomial f).derivative at hp
  have hp' := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) hp
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_one] at hp'
  have htwo : ((2 : ℤ[X]) : PowerSeries ℤ) = 2 := by
    change ((C (2 : ℤ) : ℤ[X]) : PowerSeries ℤ) = 2
    rw [Polynomial.coe_C]
    norm_num
  rw [htwo] at hp'
  have hw := CKZPell.series_equation
  unfold certifiedSeries
  norm_num at hp' ⊢
  linear_combination hp' + PowerSeries.X^(numerator f).length *
    (2*((certState f).1 : PowerSeries ℤ) + ((certState f).2.1 : PowerSeries ℤ) +
      PowerSeries.X*((certState f).1 : PowerSeries ℤ)) * hw

theorem certificate_sound (f : List ℤ) (hpos : certOK f = true)
    (hid : certificateIdentity f = true) :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial f).derivative : ℤ[X]) : PowerSeries ℤ) :=
  ⟨certifiedSeries f, certifiedSeries_nonneg f hpos, certifiedSeries_equation f hid⟩

set_option maxHeartbeats 2000000 in
theorem G_prefix_sound (r : ℕ) (hr : r < 12) :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial (G r)).derivative : ℤ[X]) : PowerSeries ℤ) := by
  interval_cases r
  · exact certificate_sound (G 0) cert_G0 identity_G0
  · exact certificate_sound (G 1) cert_G1 identity_G1
  · exact certificate_sound (G 2) cert_G2 identity_G2
  · exact certificate_sound (G 3) cert_G3 identity_G3
  · exact certificate_sound (G 4) cert_G4 identity_G4
  · exact certificate_sound (G 5) cert_G5 identity_G5
  · exact certificate_sound (G 6) cert_G6 identity_G6
  · exact certificate_sound (G 7) cert_G7 identity_G7
  · exact certificate_sound (G 8) cert_G8 identity_G8
  · exact certificate_sound (G 9) cert_G9 identity_G9
  · exact certificate_sound (G 10) cert_G10 identity_G10
  · exact certificate_sound (G 11) cert_G11 identity_G11

theorem sound_E1T1 :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial (mul E1 (T 1))).derivative : ℤ[X]) : PowerSeries ℤ) :=
  certificate_sound _ cert_E1T1 identity_E1T1

theorem sound_E1T2 :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial (mul E1 (T 2))).derivative : ℤ[X]) : PowerSeries ℤ) :=
  certificate_sound _ cert_E1T2 identity_E1T2

theorem sound_E2T13 :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial (mul E2 (T 13))).derivative : ℤ[X]) : PowerSeries ℤ) :=
  certificate_sound _ cert_E2T13 identity_E2T13

theorem sound_E2T14 :
    ∃ V : PowerSeries ℤ, SeriesNonneg V ∧
      (1-2*PowerSeries.X-PowerSeries.X^2)*V =
        (((1+X)^2*(toPolynomial (mul E2 (T 14))).derivative : ℤ[X]) : PowerSeries ℤ) :=
  certificate_sound _ cert_E2T14 identity_E2T14


theorem seriesNonneg_subst {f g : PowerSeries ℤ} (hf : SeriesNonneg f)
    (hg : SeriesNonneg g) (h0 : PowerSeries.constantCoeff g = 0) :
    SeriesNonneg (f.subst g) := by
  intro n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  apply finsum_nonneg
  intro j
  simp only [smul_eq_mul]
  exact mul_nonneg (hf j) (seriesNonneg_pow hg j n)

end CKZCertificates
end

-- ===== from lean/Conjectures/CKZLow.lean =====
section
/-! The uniform numerator inequalities for the three low-record comparisons. -/
namespace CKZ

def A1 (m : ℝ) := m*(m+47)
def B1 (m : ℝ) := -6*(m-3)
def A2 (m : ℝ) := 1282*m^4+4637*m^3+13106*m^2+11515*m+4740
def B2 (m : ℝ) := -220*m^4-467*m^3-1232*m^2+779*m+420
def A3 (m : ℝ) := 16*m^2+11*m+21
def B3 (m : ℝ) := -3*m^2-9

theorem numerator_positive {A B r s : ℝ} (hA : 0 < A) (hAB : 0 < A+B)
    (hr : 0 < r) (hrs : r ≤ s) : 0 < A*s+B*r := by
  have h1 : 0 ≤ A*(s-r) := mul_nonneg hA.le (sub_nonneg.mpr hrs)
  have h2 : 0 < (A+B)*r := mul_pos hAB hr
  nlinarith

theorem low1_numerator_positive (m r s : ℝ) (hm : 1 ≤ m) (hr : 0 < r) (hrs : r ≤ s) :
    0 < A1 m*s+B1 m*r := by
  apply numerator_positive _ _ hr hrs
  · dsimp [A1]; positivity
  · dsimp [A1, B1]; nlinarith [sq_nonneg (m-1)]

theorem low2_numerator_positive (m r s : ℝ) (hm : 1 ≤ m) (hr : 0 < r) (hrs : r ≤ s) :
    0 < A2 m*s+B2 m*r := by
  apply numerator_positive _ _ hr hrs
  · dsimp [A2]; positivity
  · have heq : A2 m+B2 m = 1062*m^4+4170*m^3+11874*m^2+12294*m+5160 := by
      dsimp [A2, B2]; ring
    rw [heq]
    positivity

theorem low3_numerator_positive (m r s : ℝ) (hm : 1 ≤ m) (hr : 0 < r) (hrs : r ≤ s) :
    0 < A3 m*s+B3 m*r := by
  apply numerator_positive _ _ hr hrs
  · dsimp [A3]; positivity
  · dsimp [A3, B3]; nlinarith [sq_nonneg m]

/-- R counts nonempty separable permutations; its coefficients are shifted large Schröder numbers. -/
def schroder (n : ℕ) : ℕ := match n with
  | 0 => 0
  | n+1 => Nat.largeSchroder n

theorem largeSchroder_pos (n : ℕ) : 0 < Nat.largeSchroder n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.largeSchroder_succ]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem schroder_pos (n : ℕ) (hn : 0 < n) : 0 < schroder n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact largeSchroder_pos n

theorem schroder_monotone_succ (n : ℕ) (hn : 0 < n) : schroder n ≤ schroder (n+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [schroder, Nat.largeSchroder_succ]
  exact Nat.le_add_right _ _

noncomputable def schroderSeries : PowerSeries ℝ :=
  PowerSeries.X * (PowerSeries.map (Nat.castRingHom ℝ)) PowerSeries.largeSchroderSeries

theorem schroderSeries_equation :
    schroderSeries = PowerSeries.X + PowerSeries.X*schroderSeries + schroderSeries^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ))
    PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simp only [map_add, map_mul, map_one, map_pow, PowerSeries.map_X] at h
  unfold schroderSeries
  linear_combination PowerSeries.X * h

theorem schroderSeries_coeff (n : ℕ) :
    PowerSeries.coeff n schroderSeries = (schroder n : ℝ) := by
  cases n with
  | zero => simp [schroderSeries, schroder, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    unfold schroderSeries
    rw [← pow_one (PowerSeries.X : PowerSeries ℝ)]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_map, PowerSeries.coeff_largeSchroderSeries]
    rfl

/-- The three low-record differences reduced using the Schröder quadratic. -/
theorem low1_reduction {R : Type*} [CommRing R] (t r : R) (h : r^2 = (1-t)*r-t) :
    t^2*(1+r)^3-t*(1+r) = t^2+7*t^2*r-t-t*r-6*t^3*r-4*t^3+t^4*r+t^4 := by
  linear_combination (4*t^2+r*t^2-t^3)*h

theorem low2_reduction {R : Type*} [CommRing R] (t r : R) (h : r^2 = (1-t)*r-t) :
    t^2*(1+r)^3-t^3*(1+r)^4*(1+2*r) =
      t^2+7*t^2*r-5*t^3-53*t^3*r+122*t^4*r+42*t^4-87*t^5*r-
        53*t^5+23*t^6*r+19*t^6-2*t^7*r-2*t^7 := by
  linear_combination (4*t^2+r*t^2-42*t^3-27*r*t^3-11*r^2*t^3-2*r^3*t^3+
    53*t^4+15*r*t^4+2*r^2*t^4-19*t^5-2*r*t^5+2*t^6)*h

theorem low3_reduction {R : Type*} [CommRing R] (t r : R) (h : r^2 = (1-t)*r-t) :
    t*(1+r)-t^2*r*(1+r)^2 = t+t*r-4*t^2*r+5*t^3*r+3*t^3-t^4*r-t^4 := by
  linear_combination (-3*t^2-r*t^2+t^3)*h

end CKZ
end

-- ===== from lean/Conjectures/CKZComposition.lean =====
section
/-! Transfer of the Newton certificates through the Schröder power series. -/
namespace CKZComposition
open Polynomial PowerSeries

noncomputable def R : PowerSeries ℤ :=
  PowerSeries.X * (PowerSeries.map (Nat.castRingHom ℤ)) PowerSeries.largeSchroderSeries

theorem R_equation : R = PowerSeries.X + PowerSeries.X*R + R^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simp only [map_add, map_mul, map_one, map_pow, PowerSeries.map_X] at h
  unfold R
  linear_combination PowerSeries.X * h

theorem R_coeff (n : ℕ) : PowerSeries.coeff n R = (CKZ.schroder n : ℤ) := by
  cases n with
  | zero => simp [R, CKZ.schroder, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    unfold R
    rw [← pow_one (PowerSeries.X : PowerSeries ℤ)]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_map, PowerSeries.coeff_largeSchroderSeries]
    rfl

theorem R_nonneg : CKZCertificates.SeriesNonneg R := by
  intro n
  rw [R_coeff]
  exact Int.natCast_nonneg _

theorem R_constant : PowerSeries.constantCoeff R = 0 := by
  simp [R]

theorem R_derivative_equation :
    (1-2*R-R^2)*PowerSeries.derivative ℤ R = (1+R)^2 := by
  have hdiff := congrArg (PowerSeries.derivative ℤ) R_equation
  simp only [map_add, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X] at hdiff
  linear_combination (1+R)*hdiff - (PowerSeries.derivative ℤ R)*R_equation

theorem denominator_ne_zero : (1-2*R-R^2 : PowerSeries ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ)) h
  simp [R_constant] at hc

theorem certificate_composition_derivative (f : List ℤ)
    (hid : CKZCertificates.certificateIdentity f = true) :
    PowerSeries.derivative ℤ (((CKZCertificates.toPolynomial f : ℤ[X]) : PowerSeries ℤ).subst R) =
      (CKZCertificates.certifiedSeries f).subst R := by
  have hR := PowerSeries.HasSubst.of_constantCoeff_zero' R_constant
  let φ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom hR
  have hs := congrArg φ (CKZCertificates.certifiedSeries_equation f hid)
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at hs
  have hφX : φ PowerSeries.X = R := PowerSeries.substAlgHom_X hR
  rw [hφX] at hs
  have hd := R_derivative_equation
  have hp : (1-2*R-R^2) *
      (φ (CKZCertificates.certifiedSeries f) -
        φ (((CKZCertificates.toPolynomial f).derivative : ℤ[X]) : PowerSeries ℤ) * PowerSeries.derivative ℤ R) = 0 := by
    linear_combination hs - (φ (((CKZCertificates.toPolynomial f).derivative : ℤ[X]) : PowerSeries ℤ))*hd
  have heq := (mul_eq_zero.mp hp).resolve_left denominator_ne_zero
  rw [sub_eq_zero] at heq
  rw [PowerSeries.derivative_subst hR, PowerSeries.derivative_coe]
  simpa only [φ, PowerSeries.coe_substAlgHom] using heq.symm

/-- The finite certificate proves nonnegativity of every coefficient after composition with R. -/
theorem certified_composition_nonneg (f : List ℤ)
    (hpos : CKZCertificates.certOK f = true)
    (hid : CKZCertificates.certificateIdentity f = true) :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial f : ℤ[X]) : PowerSeries ℤ).subst R) := by
  let P : PowerSeries ℤ := ((CKZCertificates.toPolynomial f : ℤ[X]) : PowerSeries ℤ).subst R
  have hder : CKZCertificates.SeriesNonneg (PowerSeries.derivative ℤ P) := by
    rw [show PowerSeries.derivative ℤ P = (CKZCertificates.certifiedSeries f).subst R from
      certificate_composition_derivative f hid]
    exact CKZCertificates.seriesNonneg_subst (CKZCertificates.certifiedSeries_nonneg f hpos) R_nonneg R_constant
  have hconst : 0 ≤ f.headD 0 := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hpos).1
  intro n
  cases n with
  | zero =>
    change 0 ≤ PowerSeries.coeff 0 P
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp [P]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero R_constant]
    simp only [algebraMap_int_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, CKZCertificates.coeff_toPolynomial]
    cases f <;> simp_all
  | succ n =>
    have h := hder n
    rw [PowerSeries.coeff_derivative] at h
    have hn : (0 : ℤ) < n+1 := by positivity
    exact nonneg_of_mul_nonneg_left h hn

set_option maxHeartbeats 2000000 in
theorem G_prefix_nonneg (r : ℕ) (hr : r < 12) :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial (CKZCertificates.G r) : ℤ[X]) : PowerSeries ℤ).subst R) := by
  interval_cases r
  · exact certified_composition_nonneg _ CKZCertificates.cert_G0 CKZCertificates.identity_G0
  · exact certified_composition_nonneg _ CKZCertificates.cert_G1 CKZCertificates.identity_G1
  · exact certified_composition_nonneg _ CKZCertificates.cert_G2 CKZCertificates.identity_G2
  · exact certified_composition_nonneg _ CKZCertificates.cert_G3 CKZCertificates.identity_G3
  · exact certified_composition_nonneg _ CKZCertificates.cert_G4 CKZCertificates.identity_G4
  · exact certified_composition_nonneg _ CKZCertificates.cert_G5 CKZCertificates.identity_G5
  · exact certified_composition_nonneg _ CKZCertificates.cert_G6 CKZCertificates.identity_G6
  · exact certified_composition_nonneg _ CKZCertificates.cert_G7 CKZCertificates.identity_G7
  · exact certified_composition_nonneg _ CKZCertificates.cert_G8 CKZCertificates.identity_G8
  · exact certified_composition_nonneg _ CKZCertificates.cert_G9 CKZCertificates.identity_G9
  · exact certified_composition_nonneg _ CKZCertificates.cert_G10 CKZCertificates.identity_G10
  · exact certified_composition_nonneg _ CKZCertificates.cert_G11 CKZCertificates.identity_G11

theorem E1T1_nonneg :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial (CKZCertificates.mul CKZCertificates.E1 (CKZCertificates.T 1)) : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ CKZCertificates.cert_E1T1 CKZCertificates.identity_E1T1

theorem E1T2_nonneg :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial (CKZCertificates.mul CKZCertificates.E1 (CKZCertificates.T 2)) : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ CKZCertificates.cert_E1T2 CKZCertificates.identity_E1T2

theorem E2T13_nonneg :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial (CKZCertificates.mul CKZCertificates.E2 (CKZCertificates.T 13)) : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ CKZCertificates.cert_E2T13 CKZCertificates.identity_E2T13

theorem E2T14_nonneg :
    CKZCertificates.SeriesNonneg (((CKZCertificates.toPolynomial (CKZCertificates.mul CKZCertificates.E2 (CKZCertificates.T 14)) : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ CKZCertificates.cert_E2T14 CKZCertificates.identity_E2T14


end CKZComposition
end

-- ===== from lean/Conjectures/CKZLowSeries.lean =====
section
/-! Direct Pell certificates for the three low-record comparisons. -/
namespace CKZLowSeries
open CKZCertificates CKZComposition
open scoped Polynomial

def f1 : List ℤ := [0,0,1,-1,-1]
def f2 : List ℤ := [1,2,-1,-3,2,5,2]
def f3 : List ℤ := [1,1,-1,0,1]

theorem f1_nonneg : SeriesNonneg (((toPolynomial f1 : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ (by decide +kernel) (by decide +kernel)
theorem f2_nonneg : SeriesNonneg (((toPolynomial f2 : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ (by decide +kernel) (by decide +kernel)
theorem f3_nonneg : SeriesNonneg (((toPolynomial f3 : ℤ[X]) : PowerSeries ℤ).subst R) :=
  certified_composition_nonneg _ (by decide +kernel) (by decide +kernel)

theorem f1_eval : (((toPolynomial f1 : ℤ[X]) : PowerSeries ℤ).subst R) = R^2*(1-R-R^2) := by
  let φ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' R_constant)
  have hφX : φ PowerSeries.X = R := PowerSeries.substAlgHom_X _
  have hφ : φ (((toPolynomial f1 : ℤ[X]) : PowerSeries ℤ)) = R^2*(1-R-R^2) := by
    simp [f1, toPolynomial, hφX]
    all_goals try ring
  simpa only [φ, PowerSeries.coe_substAlgHom] using hφ

theorem f2_eval : (((toPolynomial f2 : ℤ[X]) : PowerSeries ℤ).subst R) = (1+R)^3*(1-R-R^2+2*R^3) := by
  let φ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' R_constant)
  have hφX : φ PowerSeries.X = R := PowerSeries.substAlgHom_X _
  have h2 : φ (((2 : ℤ[X]) : PowerSeries ℤ)) = 2 := by
    rw [show ((2 : ℤ[X]) : PowerSeries ℤ) = 2 from map_ofNat Polynomial.coeToPowerSeries.ringHom 2]
    exact map_ofNat φ 2
  have h3 : φ (((3 : ℤ[X]) : PowerSeries ℤ)) = 3 := by
    rw [show ((3 : ℤ[X]) : PowerSeries ℤ) = 3 from map_ofNat Polynomial.coeToPowerSeries.ringHom 3]
    exact map_ofNat φ 3
  have h5 : φ (((5 : ℤ[X]) : PowerSeries ℤ)) = 5 := by
    rw [show ((5 : ℤ[X]) : PowerSeries ℤ) = 5 from map_ofNat Polynomial.coeToPowerSeries.ringHom 5]
    exact map_ofNat φ 5
  have hφ : φ (((toPolynomial f2 : ℤ[X]) : PowerSeries ℤ)) = (1+R)^3*(1-R-R^2+2*R^3) := by
    simp [f2, toPolynomial, hφX, h2, h3, h5]
    all_goals try ring
  simpa only [φ, PowerSeries.coe_substAlgHom] using hφ

theorem f3_eval : (((toPolynomial f3 : ℤ[X]) : PowerSeries ℤ).subst R) = (1+R)*(1-R^2+R^3) := by
  let φ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' R_constant)
  have hφX : φ PowerSeries.X = R := PowerSeries.substAlgHom_X _
  have hφ : φ (((toPolynomial f3 : ℤ[X]) : PowerSeries ℤ)) = (1+R)*(1-R^2+R^3) := by
    simp [f3, toPolynomial, hφX]
    all_goals try ring
  simpa only [φ, PowerSeries.coe_substAlgHom] using hφ

noncomputable def t : PowerSeries ℤ := PowerSeries.X
noncomputable def F1 : PowerSeries ℤ := t*(1+R)
noncomputable def F2 : PowerSeries ℤ := t^2*(1+R)^3
noncomputable def F3 : PowerSeries ℤ := t^3*(1+R)^4*(1+2*R)
noncomputable def H2 : PowerSeries ℤ := t^2*R*(1+R)^2

theorem t_nonneg : SeriesNonneg t := seriesNonneg_X

theorem t_relation : t*(1+R) = R*(1-R) := by
  dsimp [t]
  linear_combination -R_equation

theorem first_identity : F2-F1+t = t*(R^2*(1-R-R^2)) := by
  dsimp [F1,F2]
  linear_combination t*(1+R)^2*t_relation

theorem second_identity : F2-F3 = t^2*((1+R)^3*(1-R-R^2+2*R^3)) := by
  dsimp [F2,F3]
  linear_combination -t^2*(1+R)^3*(1+2*R)*t_relation

theorem third_identity : F1-H2 = t*((1+R)*(1-R^2+R^3)) := by
  dsimp [F1,H2]
  linear_combination -t*(1+R)*R*t_relation

theorem low1_nonneg : SeriesNonneg (F2-F1+t) := by
  rw [first_identity, ← f1_eval]
  exact seriesNonneg_mul t_nonneg f1_nonneg

theorem low2_nonneg : SeriesNonneg (F2-F3) := by
  rw [second_identity, ← f2_eval]
  exact seriesNonneg_mul (seriesNonneg_pow t_nonneg 2) f2_nonneg

theorem low3_nonneg : SeriesNonneg (F1-H2) := by
  rw [third_identity, ← f3_eval]
  exact seriesNonneg_mul t_nonneg f3_nonneg

theorem low1_coeff (n : ℕ) (hn : n ≠ 1) :
    PowerSeries.coeff n F1 ≤ PowerSeries.coeff n F2 := by
  have h := low1_nonneg n
  simp only [map_add, map_sub] at h
  simp [t, PowerSeries.coeff_X, hn] at h
  omega

theorem low2_coeff (n : ℕ) :
    PowerSeries.coeff n F3 ≤ PowerSeries.coeff n F2 := by
  have h := low2_nonneg n
  simp only [map_sub] at h
  omega

theorem low3_coeff (n : ℕ) :
    PowerSeries.coeff n H2 ≤ PowerSeries.coeff n F1 := by
  have h := low3_nonneg n
  simp only [map_sub] at h
  omega

end CKZLowSeries
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/DerangementRatioNonconvergence.lean =====
section
/- GID: D5/S1/Words/Patterns/DerangementRatioNonconvergence
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/DerangementRatioNonconvergence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Decreasing permutations form a class with a nonconvergent derangement ratio. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-!
# A literal negative answer to Vatter's Question 4.3

The class Av(12) consists of the decreasing permutations. It is a downset for
pattern containment, has exactly one permutation at each length, and that
permutation is a derangement exactly at even lengths. Its derangement ratio
therefore does not converge.

This is a literal counterexample to the question as stated; the author may
have had nontrivial (e.g. infinite-growth) classes in mind. This module claims
only the refutation of the universally quantified statement, not of any
strengthening restricted to such classes.

All arguments are unbounded symbolic proofs, not bounded enumeration,
checkers, numerical reductions, or certified finite instances (utility: none).
The source is Question 4.3 of arXiv:2602.16355v2, as quoted in the task;
the counterexample proof is derived here.
-/

namespace D5.S1.Words.Patterns.DerangementRatioNonconvergence

open scoped Classical
open Filter Topology

/-- Pattern containment preserves the relative order of values at embedded positions. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- A permutation class is a length-indexed family closed under pattern containment. -/
structure PermClass where
  mem : (n : ℕ) → Set (Equiv.Perm (Fin n))
  downset : ∀ k n σ π, π ∈ mem n → Contains σ π → σ ∈ mem k

/-- Mathlib's fixed-point-free predicate on permutations. -/
def IsDerangement {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  π ∈ derangements (Fin n)

private theorem av12_downset {k n : ℕ}
    {σ : Equiv.Perm (Fin k)} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i j, i < j → π j < π i) (hcontains : Contains σ π) :
    ∀ i j, i < j → σ j < σ i := by
  obtain ⟨positions, hpositions⟩ := hcontains
  intro i j hij
  exact (hpositions j i).mpr (hπ (positions i) (positions j) (positions.strictMono hij))

/-- Av(12), expressed as the class of strictly decreasing permutations. -/
def Av12 : PermClass where
  mem n := {π | ∀ i j : Fin n, i < j → π j < π i}
  downset := fun _ _ _ _ hπ hcontains => av12_downset hπ hcontains

/-- The only decreasing permutation of each length is reversal. -/
theorem av12_mem_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ Av12.mem n ↔ π = Fin.revPerm := by
  constructor
  · intro hπ
    have hanti : StrictAnti π := hπ
    have hmono : StrictMono (fun i => Fin.rev (π i)) := Fin.rev_strictAnti.comp hanti
    apply Equiv.ext
    intro i
    have hfixed := hmono.apply_eq (x := i)
    simpa using congrArg Fin.rev hfixed
  · rintro rfl
    exact Fin.rev_strictAnti

/-- Reversal fixes precisely a middle position. -/
theorem rev_fixed_iff {n : ℕ} (i : Fin n) :
    Fin.revPerm i = i ↔ 2 * i.val + 1 = n := by
  change Fin.rev i = i ↔ _
  rw [Fin.ext_iff, Fin.val_rev]
  have hbound := i.isLt
  omega

/-- Reversal is fixed-point-free exactly at even lengths, including zero. -/
theorem rev_isDerangement_iff (n : ℕ) :
    IsDerangement (Fin.revPerm : Equiv.Perm (Fin n)) ↔ Even n := by
  change (∀ i : Fin n, Fin.revPerm i ≠ i) ↔ Even n
  constructor
  · intro hfree
    by_contra hodd
    have hparity : n % 2 ≠ 0 := by simpa [Nat.even_iff] using hodd
    have hmid : n / 2 < n := by omega
    exact hfree ⟨n / 2, hmid⟩ ((rev_fixed_iff _).mpr (by dsimp; omega))
  · intro heven i hfixed
    have hmiddle := (rev_fixed_iff i).mp hfixed
    have hparity := Nat.even_iff.mp heven
    omega

/-- Every length slice of Av(12) has cardinality one. -/
theorem card_av12 (n : ℕ) : Fintype.card (Av12.mem n) = 1 := by
  have hset : Av12.mem n = {Fin.revPerm} := by
    ext π
    exact av12_mem_iff π
  rw [hset]
  simp

/-- The derangement slice has cardinality one at even lengths and zero otherwise. -/
theorem card_derangements_av12 (n : ℕ) :
    Fintype.card {π : Av12.mem n // IsDerangement π.val} = if Even n then 1 else 0 := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ Av12.mem n :=
    (av12_mem_iff _).mpr rfl
  have : Subsingleton (Av12.mem n) := ⟨fun π σ => Subtype.ext
    ((av12_mem_iff π.val).mp π.property |>.trans ((av12_mem_iff σ.val).mp σ.property).symm)⟩
  split_ifs with heven
  · let witness : {π : Av12.mem n // IsDerangement π.val} :=
      ⟨⟨Fin.revPerm, hrev⟩, (rev_isDerangement_iff n).mpr heven⟩
    let : Unique {π : Av12.mem n // IsDerangement π.val} :=
      ⟨⟨witness⟩, fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · have : IsEmpty {π : Av12.mem n // IsDerangement π.val} := ⟨by
      intro π
      have hfree := π.property
      rw [(av12_mem_iff π.val.val).mp π.val.property] at hfree
      exact heven ((rev_isDerangement_iff n).mp hfree)⟩
    exact Fintype.card_eq_zero

/-- The real ratio of derangements to all members of the length slice. -/
noncomputable def ratio (C : PermClass) (n : ℕ) : ℝ :=
  (Fintype.card {π : C.mem n // IsDerangement π.val} : ℝ) / Fintype.card (C.mem n)

/-- The Av(12) ratio alternates with parity, also at length zero. -/
theorem ratio_av12 (n : ℕ) : ratio Av12 n = if Even n then 1 else 0 := by
  rw [ratio, card_derangements_av12, card_av12]
  split_ifs <;> simp

/-- Literal refutation of Question 4.3, without additional growth hypotheses. -/
theorem vatter_question_4_3_answer_no :
    ¬ ∃ L : ℝ, Tendsto (ratio Av12) atTop (nhds L) := by
  rintro ⟨L, hlimit⟩
  have heven_top : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have hodd_top : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have heven : (fun k : ℕ => ratio Av12 (2 * k)) = fun _ => (1 : ℝ) := by
    funext k
    simp [ratio_av12, show Even (2 * k) from ⟨k, by omega⟩]
  have hodd : (fun k : ℕ => ratio Av12 (2 * k + 1)) = fun _ => (0 : ℝ) := by
    funext k
    simp [ratio_av12, show ¬ Even (2 * k + 1) by rw [Nat.even_iff]; omega]
  have hone : L = 1 := tendsto_nhds_unique (hlimit.comp heven_top)
    (by simpa only [Function.comp_def, heven] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)))
  have hzero : L = 0 := tendsto_nhds_unique (hlimit.comp hodd_top)
    (by simpa only [Function.comp_def, hodd] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0)))
  exact one_ne_zero (hone.symm.trans hzero)

/-- Some permutation class has a nonconvergent derangement ratio. -/
theorem exists_permClass_ratio_not_convergent :
    ∃ C : PermClass, ¬ ∃ L : ℝ, Tendsto (ratio C) atTop (nhds L) :=
  ⟨Av12, vatter_question_4_3_answer_no⟩

#print axioms av12_mem_iff
#print axioms rev_fixed_iff
#print axioms rev_isDerangement_iff
#print axioms card_av12
#print axioms card_derangements_av12
#print axioms ratio_av12
#print axioms vatter_question_4_3_answer_no
#print axioms exists_permClass_ratio_not_convergent

end D5.S1.Words.Patterns.DerangementRatioNonconvergence
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/ProperCut.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/ProperCut
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/ProperCut
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Graph separation supporting the classical separable-permutation proper cut. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-!
Supporting draft for the actual classical avoidance problem #9208.
The proper-cut characterization is classical (Fu--Lin--Zeng,
arXiv:1507.05184v2, Proposition 2.1, citing Kitaev). No resolution of the
descent-polynomial real-rootedness problem is asserted here.
-/

namespace D5.S1.Words.Patterns.Separable.ProperCut

open SimpleGraph
open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)

/-- The literal classical pattern 2413, with zero-based values. -/
def pattern2413 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The literal classical pattern 3142, with zero-based values. -/
def pattern3142 : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

private def InducedP4 {V : Type*} (G : SimpleGraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d

private theorem p4_free_separation {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) (hf : ∀ a b c d, ¬InducedP4 G a b c d) :
    ¬G.Preconnected ∨ ¬Gᶜ.Preconnected := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hc : G.Preconnected
  · right
    by_cases hcomplete : ∀ a b, a ≠ b → G.Adj a b
    · have he : Gᶜ = ⊥ := by
        ext a b
        simp only [compl_adj, bot_adj, iff_false, not_and]
        exact fun hn h => h (hcomplete a b hn)
      rw [he]
      exact not_preconnected_bot
    push Not at hcomplete
    obtain ⟨a, b, hab, hna⟩ := hcomplete
    let candidates : Finset (Finset V) :=
      Finset.univ.filter (fun S => ¬(G.induce (S : Set V)).Preconnected)
    have hpair : ¬(G.induce ({a, b} : Set V)).Preconnected := by
      intro hh
      obtain ⟨z, hz⟩ := (hh ⟨a, by simp⟩ ⟨b, by simp⟩).nonempty_neighborSet_left
        (fun he => hab (congrArg Subtype.val he))
      change G.Adj a z.val at hz
      rcases z.property with hz' | hz'
      · exact (G.ne_of_adj hz) hz'.symm
      · exact hna (hz' ▸ hz)
    have hn : candidates.Nonempty := by
      refine ⟨{a, b}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Finset.coe_pair]
      exact hpair
    obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card hn
    have hdisc : ¬(G.induce (S : Set V)).Preconnected := (Finset.mem_filter.mp hS).2
    have hproper : ∃ v, v ∉ S := by
      by_contra! hall
      apply hdisc
      intro x y
      let f : G →g G.induce (S : Set V) :=
        { toFun := fun z => ⟨z, hall z⟩, map_rel' := fun h => h }
      exact (hc x.val y.val).map f
    have hins : ∀ v, v ∉ S → (G.induce (insert v (S : Set V))).Preconnected := by
      intro v hv
      by_contra hn
      have hm := hmax (insert v S) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [Finset.coe_insert]
          exact hn⟩)
      rw [Finset.card_insert_of_notMem hv] at hm
      omega
    have hall : ∀ v, v ∉ S → ∀ x ∈ S, G.Adj x v := by
      intro v hv x hx
      by_contra hnx
      let xs : (S : Set V) := ⟨x, hx⟩
      obtain ⟨pv⟩ := hins v hv
        ⟨x, Set.mem_insert_of_mem _ hx⟩ ⟨v, Set.mem_insert _ _⟩
      obtain ⟨e, _, he0, he1⟩ := pv.exists_boundary_dart
        {a | ∃ ha : a.val ∈ (S : Set V),
          (G.induce (S : Set V)).Reachable xs ⟨a.val, ha⟩}
        ⟨hx, Reachable.rfl⟩ (by rintro ⟨hvS, _⟩; exact hv hvS)
      obtain ⟨hy, ⟨p⟩⟩ := he0
      let y : (S : Set V) := ⟨e.fst.val, hy⟩
      have hev : e.snd.val = v := by
        apply (Set.mem_insert_iff.mp e.snd.property).resolve_right
        intro heS
        exact he1 ⟨heS, p.reachable.trans
          (show (G.induce (S : Set V)).Adj ⟨e.fst.val, hy⟩ ⟨e.snd.val, heS⟩
            from e.adj).reachable⟩
      have hyv : G.Adj y.val v := hev ▸ e.adj
      obtain ⟨d, hd, hd0, hd1⟩ := p.exists_boundary_dart
        {z | ¬G.Adj z.val v} hnx (by simpa using hyv)
      have hxb := (p.takeUntil d.snd (p.dart_snd_mem_support_of_mem_darts hd)).reachable
      have hxa := (p.takeUntil d.fst (p.dart_fst_mem_support_of_mem_darts hd)).reachable
      have hz : ∃ z : (S : Set V), ¬(G.induce (S : Set V)).Reachable xs z := by
        by_contra! hh
        exact hdisc (fun u w => (hh u).symm.trans (hh w))
      obtain ⟨z, hz⟩ := hz
      obtain ⟨qv⟩ := hins v hv
        ⟨z.val, Set.mem_insert_of_mem _ z.property⟩ ⟨v, Set.mem_insert _ _⟩
      obtain ⟨e, _, he0, he1⟩ := qv.exists_boundary_dart
        {a | ∃ ha : a.val ∈ (S : Set V),
          (G.induce (S : Set V)).Reachable z ⟨a.val, ha⟩}
        ⟨z.property, Reachable.rfl⟩ (by rintro ⟨hvS, _⟩; exact hv hvS)
      obtain ⟨hw, hzw⟩ := he0
      let w : (S : Set V) := ⟨e.fst.val, hw⟩
      have hev : e.snd.val = v := by
        apply (Set.mem_insert_iff.mp e.snd.property).resolve_right
        intro heS
        exact he1 ⟨heS, hzw.trans
          (show (G.induce (S : Set V)).Adj ⟨e.fst.val, hw⟩ ⟨e.snd.val, heS⟩
            from e.adj).reachable⟩
      have hwv : G.Adj w.val v := hev ▸ e.adj
      have hna : ¬G.Adj d.fst.val w.val := by
        intro h
        have hr := (show (G.induce (S : Set V)).Adj d.fst w from h).reachable
        exact hz ((hxa.trans hr).trans hzw.symm)
      have hnb : ¬G.Adj d.snd.val w.val := by
        intro h
        have hr := (show (G.induce (S : Set V)).Adj d.snd w from h).reachable
        exact hz ((hxb.trans hr).trans hzw.symm)
      have hab' : G.Adj d.fst.val d.snd.val := d.adj
      have hbv : G.Adj d.snd.val v := not_not.mp hd1
      apply hf d.fst.val d.snd.val v w.val
      refine ⟨hab'.ne, ?_, ?_, hbv.ne, ?_, hwv.ne.symm,
        hab', hbv, hwv.symm, hd0, hna, hnb⟩
      · exact fun he => hv (he ▸ d.fst.property)
      · intro he
        exact hd0 (he ▸ hwv)
      · intro he
        exact hna (he ▸ hab')
    obtain ⟨v, hv⟩ := hproper
    have hSne : S.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      subst S
      exact hdisc (by intro x; have := x.property; simp at this)
    obtain ⟨x, hx⟩ := hSne
    intro hcc
    obtain ⟨p⟩ := hcc x v
    obtain ⟨d, _, hd0, hd1⟩ := p.exists_boundary_dart (S : Set V) hx hv
    exact (compl_adj G _ _).mp d.adj |>.2 (hall d.snd hd1 d.fst hd0)
  · exact Or.inl hc

private def Spans {V : Type*} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z : V⦄, x < y → y < z → G.Adj x z → G.Adj x y ∨ G.Adj y z

private theorem disconnected_spans_cut {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hs : Spans G) (hd : ¬G.Preconnected) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → ¬G.Adj i j := by
  classical
  let root : Fin n := ⟨0, by omega⟩
  have hex : ∃ v, ¬G.Reachable root v := by
    by_contra! h
    exact hd (fun a b => (h a).symm.trans (h b))
  let omitted := Finset.univ.filter (fun v => ¬G.Reachable root v)
  have hom : omitted.Nonempty := by
    obtain ⟨v, hv⟩ := hex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨m, hm, hmin⟩ := omitted.exists_min_image Fin.val hom
  have hmr : ¬G.Reachable root m := (Finset.mem_filter.mp hm).2
  have hmpos : 1 ≤ m.val := by
    by_contra h
    have heq : m = root := Fin.ext (by dsimp [root]; omega)
    exact hmr (heq ▸ Reachable.rfl)
  have hsmall : ∀ i : Fin n, i.val < m.val → G.Reachable root i := by
    intro i hi
    by_contra h
    have := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega
  refine ⟨m.val, hmpos, m.isLt, ?_⟩
  intro i j hi hj hij
  have hrj := (hsmall i hi).trans hij.reachable
  rcases eq_or_lt_of_le hj with heq | hlt
  · exact hmr ((Fin.ext heq) ▸ hrj)
  · apply hmr
    obtain ⟨p⟩ := hrj
    obtain ⟨d, hd, hp, hq⟩ := p.exists_boundary_dart {a | a < m}
      (show root < m from hmpos) (not_lt.mpr (show m ≤ j from hlt.le))
    have hrp := (p.takeUntil d.fst (p.dart_fst_mem_support_of_mem_darts hd)).reachable
    have hmq : m ≤ d.snd := le_of_not_gt hq
    rcases hmq.eq_or_lt with heq | hlt
    · exact heq ▸ hrp.trans d.adj.reachable
    · rcases hs hp hlt d.adj with h | h
      · exact hrp.trans h.reachable
      · exact (hrp.trans d.adj.reachable).trans h.symm.reachable

private def inversionGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)
  symm := by tauto
  loopless := ⟨by intro i; simp⟩

private theorem induced_path_contains {n : ℕ} (π : Equiv.Perm (Fin n))
    {a b c d : Fin n} (hp : InducedP4 (inversionGraph π) a b c d) :
    Contains pattern2413 π ∨ Contains pattern3142 π := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, nac, nad, nbd⟩ := hp
  have vab := π.injective.ne hab
  have vac := π.injective.ne hac
  have vad := π.injective.ne had
  have vbc := π.injective.ne hbc
  have vbd := π.injective.ne hbd
  have vcd := π.injective.ne hcd
  simp only [inversionGraph] at eab ebc ecd nac nad nbd
  have hcases :
      (a < c ∧ c < b ∧ b < d ∧ π b < π a ∧ π a < π d ∧ π d < π c) ∨
      (d < b ∧ b < c ∧ c < a ∧ π c < π d ∧ π d < π a ∧ π a < π b) ∨
      (b < a ∧ a < d ∧ d < c ∧ π a < π c ∧ π c < π b ∧ π b < π d) ∨
      (c < d ∧ d < a ∧ a < b ∧ π d < π b ∧ π b < π c ∧ π c < π a) := by
    rcases eab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ebc with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases ecd with ⟨h5, h6⟩ | ⟨h5, h6⟩
    all_goals by_cases h7 : a < c
    all_goals first
      | (left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
      | (right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
      | (right; right; left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
      | (right; right; right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  have realize : ∀ x y z w : Fin n, x < y → y < z → z < w →
      (π z < π x ∧ π x < π w ∧ π w < π y) ∨
      (π y < π w ∧ π w < π x ∧ π x < π z) →
      Contains pattern2413 π ∨ Contains pattern3142 π := by
    intro x y z w hxy hyz hzw hv
    let f : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono ![x, y, z, w] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> omega)
    rcases hv with ⟨hzx, hxw, hwy⟩ | ⟨hyw, hwx, hxz⟩
    · left
      refine ⟨f, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [pattern2413, f, OrderEmbedding.ofStrictMono] <;> omega
    · right
      refine ⟨f, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [pattern3142, f, OrderEmbedding.ofStrictMono] <;> omega
  rcases hcases with ⟨h1, h2, h3, hv⟩ | ⟨h1, h2, h3, hv⟩ |
    ⟨h1, h2, h3, hv⟩ | ⟨h1, h2, h3, hv⟩
  · exact realize a c b d h1 h2 h3 (Or.inl hv)
  · exact realize d b c a h1 h2 h3 (Or.inl hv)
  · exact realize b a d c h1 h2 h3 (Or.inr hv)
  · exact realize c d a b h1 h2 h3 (Or.inr hv)

/-- Actual classical 2413/3142 avoidance gives a nonempty proper direct or skew cut. -/
theorem avoidance_proper_cut {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (h2413 : ¬Contains pattern2413 π) (h3142 : ¬Contains pattern3142 π) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      ((∀ i j : Fin n, i.val < m → m ≤ j.val → π i < π j) ∨
       (∀ i j : Fin n, i.val < m → m ≤ j.val → π j < π i)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hf : ∀ a b c d, ¬InducedP4 (inversionGraph π) a b c d := by
    intro a b c d hp
    exact (induced_path_contains π hp).elim h2413 h3142
  rcases p4_free_separation (inversionGraph π) hf with hg | hg
  · have hs : Spans (inversionGraph π) := by
      intro x y z hxy hyz hxz
      change (x < z ∧ π z < π x) ∨ (z < x ∧ π x < π z) at hxz
      change ((x < y ∧ π y < π x) ∨ (y < x ∧ π x < π y)) ∨
        ((y < z ∧ π z < π y) ∨ (z < y ∧ π y < π z))
      rcases hxz with hxz | hxz
      · by_cases h : π y < π x
        · exact Or.inl (Or.inl ⟨hxy, h⟩)
        · exact Or.inr (Or.inl ⟨hyz, lt_of_lt_of_le hxz.2 (le_of_not_gt h)⟩)
      · exact (not_lt_of_ge (le_of_lt (hxy.trans hyz)) hxz.1).elim
    obtain ⟨m, hm, hmn, hcut⟩ := disconnected_spans_cut hn (inversionGraph π) hs hg
    refine ⟨m, hm, hmn, Or.inl ?_⟩
    intro i j hi hj
    have hij : i < j := by omega
    exact lt_of_le_of_ne
      (le_of_not_gt (fun h => hcut i j hi hj (Or.inl ⟨hij, h⟩)))
      (π.injective.ne (ne_of_lt hij))
  · have hs : Spans (inversionGraph π)ᶜ := by
      intro x y z hxy hyz hxz
      simp only [compl_adj, inversionGraph] at hxz ⊢
      have hzy : ¬z < y := by omega
      have hyx : ¬y < x := by omega
      have hvxz : π x < π z := lt_of_le_of_ne
        (le_of_not_gt (fun h => hxz.2 (Or.inl ⟨hxy.trans hyz, h⟩)))
        (π.injective.ne (ne_of_lt (hxy.trans hyz)))
      by_cases h : π y < π x
      · right
        refine ⟨ne_of_lt hyz, ?_⟩
        rintro (⟨_, hh⟩ | ⟨hh, _⟩)
        · exact not_lt_of_ge (h.trans hvxz).le hh
        · exact hzy hh
      · left
        refine ⟨ne_of_lt hxy, ?_⟩
        rintro (⟨_, hh⟩ | ⟨hh, _⟩)
        · exact h hh
        · exact hyx hh
    obtain ⟨m, hm, hmn, hcut⟩ := disconnected_spans_cut hn (inversionGraph π)ᶜ hs hg
    refine ⟨m, hm, hmn, Or.inr ?_⟩
    intro i j hi hj
    have hij : i < j := by omega
    by_contra h
    apply hcut i j hi hj
    rw [compl_adj]
    refine ⟨ne_of_lt hij, ?_⟩
    rintro (⟨_, hh⟩ | ⟨hh, _⟩)
    · exact h hh
    · exact (not_lt_of_ge hij.le) hh

end D5.S1.Words.Patterns.Separable.ProperCut
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/CutFactorization.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/CutFactorization
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/CutFactorization
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual fixed-cut factors of classical separable permutations. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-!
Actual block sums supporting the classical decomposition in Fu--Lin--Zeng,
arXiv:1507.05184v2, Proposition 2.1. This does not settle the real-rootedness
problem. The two factors keep their internal orders in both orientations.
-/

namespace D5.S1.Words.Patterns.Separable.CutFactorization

open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)
open D5.S1.Words.Patterns.Separable.ProperCut (pattern2413 pattern3142)

/-- The actual classical avoidance predicate. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬Contains pattern2413 π ∧ ¬Contains pattern3142 π

/-- Actual permutations, without a recursive replacement class. -/
abbrev Avoider (n : ℕ) := {π : Equiv.Perm (Fin n) // Avoids π}

/-- False is direct sum; true is skew sum. -/
def blockSum {m k : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans
    (if skew then (Equiv.sumComm _ _).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm k m))) else finSumFinEquiv))

/-- The crossing comparison at an actual position cut. -/
def Cut {n : ℕ} (skew : Bool) (π : Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < m → m ≤ j.val →
    if skew then π j < π i else π i < π j

/-- A forbidden literal occurrence in a block sum lies wholly in one factor. -/
theorem avoids_block_sum_iff {m k : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin k)) :
    Avoids (blockSum skew α β) ↔ Avoids α ∧ Avoids β := by
  have leftval (i : Fin m) :
      (blockSum skew α β (Fin.castAdd k i)).val =
        (if skew then k else 0) + (α i).val := by
    cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
  have rightval (i : Fin k) :
      (blockSum skew α β (Fin.natAdd m i)).val =
        (if skew then 0 else m) + (β i).val := by
    cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
  have cross : Cut skew (blockSum skew α β) m := by
    intro i j hi hj
    have ei : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
    have ej : j = Fin.natAdd m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [ei, ej]
    cases skew <;> change _ < _
    all_goals simp only [Fin.lt_def, leftval, rightval]; simp; omega
  have transfer (σ : Equiv.Perm (Fin 4))
      (hσ : σ = pattern2413 ∨ σ = pattern3142) :
      Contains σ (blockSum skew α β) ↔ Contains σ α ∨ Contains σ β := by
    constructor
    · rintro ⟨f, hf⟩
      have mono := f.strictMono
      have h01 := mono (show (0 : Fin 4) < 1 by decide)
      have h12 := mono (show (1 : Fin 4) < 2 by decide)
      have h23 := mono (show (2 : Fin 4) < 3 by decide)
      have allside : (∀ i, (f i).val < m) ∨ (∀ i, m ≤ (f i).val) := by
        by_cases h0 : m ≤ (f 0).val
        · right
          intro i
          fin_cases i <;> dsimp <;> omega
        by_cases h3 : (f 3).val < m
        · left
          intro i
          fin_cases i <;> dsimp <;> omega
        have hc (i j : Fin 4) (hi : (f i).val < m) (hj : m ≤ (f j).val) :
            if skew then σ j < σ i else σ i < σ j := by
          have hh := cross (f i) (f j) hi hj
          cases skew
          · exact (hf i j).mpr hh
          · exact (hf j i).mpr hh
        by_cases h1 : (f 1).val < m
        · by_cases h2 : (f 2).val < m
          · have c03 := hc 0 3 (by omega) (by omega)
            have c13 := hc 1 3 h1 (by omega)
            have c23 := hc 2 3 h2 (by omega)
            rcases hσ with rfl | rfl <;> cases skew <;>
              simp_all [pattern2413, pattern3142]
          · have c02 := hc 0 2 (by omega) (by omega)
            have c03 := hc 0 3 (by omega) (by omega)
            have c12 := hc 1 2 h1 (by omega)
            have c13 := hc 1 3 h1 (by omega)
            rcases hσ with rfl | rfl <;> cases skew <;>
              simp_all [pattern2413, pattern3142]
        · have c01 := hc 0 1 (by omega) (by omega)
          have c02 := hc 0 2 (by omega) (by omega)
          rcases hσ with rfl | rfl <;> cases skew <;>
            simp_all [pattern2413, pattern3142]
      rcases allside with hl | hr
      · left
        let g : Fin 4 ↪o Fin m := OrderEmbedding.ofStrictMono
          (fun i => ⟨(f i).val, hl i⟩) (by intro i j hij; exact mono hij)
        refine ⟨g, fun i j => ?_⟩
        have ei (i : Fin 4) : f i = Fin.castAdd k (g i) := Fin.ext rfl
        rw [hf, ei i, ei j, Fin.lt_def, leftval, leftval]
        simp
      · right
        let g : Fin 4 ↪o Fin k := OrderEmbedding.ofStrictMono
          (fun i => ⟨(f i).val - m, by have := (f i).isLt; have := hr i; omega⟩)
          (by intro i j hij; have := mono hij; have := hr i; have := hr j
              change (f i).val - m < (f j).val - m; omega)
        refine ⟨g, fun i j => ?_⟩
        have ei (i : Fin 4) : f i = Fin.natAdd m (g i) := by
          apply Fin.ext
          have := hr i
          simp [g, OrderEmbedding.ofStrictMono]
          omega
        rw [hf, ei i, ei j, Fin.lt_def, rightval, rightval]
        simp
    · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
      · let g : Fin 4 ↪o Fin (m + k) := OrderEmbedding.ofStrictMono
          (fun i => Fin.castAdd k (f i)) (by intro i j hij; exact f.strictMono hij)
        refine ⟨g, fun i j => ?_⟩
        change σ i < σ j ↔ blockSum skew α β (Fin.castAdd k (f i)) <
          blockSum skew α β (Fin.castAdd k (f j))
        rw [hf]
        simp only [Fin.lt_def, leftval]
        simp
      · let g : Fin 4 ↪o Fin (m + k) := OrderEmbedding.ofStrictMono
          (fun i => Fin.natAdd m (f i)) (by intro i j hij; simpa using f.strictMono hij)
        refine ⟨g, fun i j => ?_⟩
        change σ i < σ j ↔ blockSum skew α β (Fin.natAdd m (f i)) <
          blockSum skew α β (Fin.natAdd m (f j))
        rw [hf]
        simp only [Fin.lt_def, rightval]
        simp
  unfold Avoids
  rw [transfer pattern2413 (Or.inl rfl), transfer pattern3142 (Or.inr rfl)]
  tauto

/-- A fixed nonempty cut has unique actual avoiding factors, with literal reconstruction. -/
theorem fixed_cut_factorization {m k : ℕ} (_hm : 0 < m) (_hk : 0 < k)
    (skew : Bool) (π : Avoider (m + k)) :
    Cut skew π.val m ↔
      ∃! factors : Avoider m × Avoider k,
        blockSum skew factors.1.val factors.2.val = π.val := by
  classical
  have leftval (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin k)) (i : Fin m) :
      (blockSum skew a b (Fin.castAdd k i)).val =
        (if skew then k else 0) + (a i).val := by
    cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
  have rightval (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin k)) (i : Fin k) :
      (blockSum skew a b (Fin.natAdd m i)).val =
        (if skew then 0 else m) + (b i).val := by
    cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
  constructor
  · intro hc
    let l : Fin m → Fin (m + k) := fun i => π.val (Fin.castAdd k i)
    let r : Fin k → Fin (m + k) := fun i => π.val (Fin.natAdd m i)
    let α := (Tuple.sort l).symm
    let β := (Tuple.sort r).symm
    have hl : StrictMono (l ∘ Tuple.sort l) :=
      (Tuple.monotone_sort l).strictMono_of_injective
        ((π.val.injective.comp (Fin.castAdd_injective m k)).comp (Tuple.sort l).injective)
    have hr : StrictMono (r ∘ Tuple.sort r) :=
      (Tuple.monotone_sort r).strictMono_of_injective
        ((π.val.injective.comp (Fin.natAdd_injective k m)).comp (Tuple.sort r).injective)
    have ha (i j : Fin m) : α i < α j ↔ l i < l j := by
      simpa [α, Function.comp_def] using (hl.lt_iff_lt (a := α i) (b := α j)).symm
    have hb (i j : Fin k) : β i < β j ↔ r i < r j := by
      simpa [β, Function.comp_def] using (hr.lt_iff_lt (a := β i) (b := β j)).symm
    let ρ := blockSum skew α β
    have same_order (i j : Fin (m + k)) : ρ i < ρ j ↔ π.val i < π.val j := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · change blockSum skew α β (Fin.castAdd k i) <
          blockSum skew α β (Fin.castAdd k j) ↔ l i < l j
        rw [← ha]
        simp only [Fin.lt_def, leftval, Nat.add_lt_add_iff_left]
      · have h := hc (Fin.castAdd k i) (Fin.natAdd m j) (by simp) (by simp)
        change blockSum skew α β (Fin.castAdd k i) <
          blockSum skew α β (Fin.natAdd m j) ↔ _
        simp only [Fin.lt_def, leftval, rightval]
        cases skew <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have h := hc (Fin.castAdd k j) (Fin.natAdd m i) (by simp) (by simp)
        change blockSum skew α β (Fin.natAdd m i) <
          blockSum skew α β (Fin.castAdd k j) ↔ _
        simp only [Fin.lt_def, leftval, rightval]
        cases skew <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · change blockSum skew α β (Fin.natAdd m i) <
          blockSum skew α β (Fin.natAdd m j) ↔ r i < r j
        rw [← hb]
        simp only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left]
    have heq : ρ = π.val := by
      have hs : StrictMono (ρ.symm.trans π.val) := by
        intro i j hij
        apply (same_order (ρ.symm i) (ρ.symm j)).mp
        simpa using hij
      have hid := (Equiv.Perm.monotone_iff (ρ.symm.trans π.val)).mp hs.monotone
      apply Equiv.ext
      intro i
      have hh := Equiv.congr_fun hid (ρ i)
      simpa using hh.symm
    have hav : Avoids α ∧ Avoids β :=
      (avoids_block_sum_iff skew α β).mp (by change Avoids ρ; rw [heq]; exact π.property)
    refine ⟨(⟨α, hav.1⟩, ⟨β, hav.2⟩), heq, ?_⟩
    intro q hq
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hh := congrArg (fun p : Equiv.Perm (Fin (m + k)) =>
        (p (Fin.castAdd k i)).val) (hq.trans heq.symm)
      change (blockSum skew q.1.val q.2.val (Fin.castAdd k i)).val =
        (blockSum skew α β (Fin.castAdd k i)).val at hh
      rw [leftval, leftval] at hh
      exact Nat.add_left_cancel hh
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hh := congrArg (fun p : Equiv.Perm (Fin (m + k)) =>
        (p (Fin.natAdd m i)).val) (hq.trans heq.symm)
      change (blockSum skew q.1.val q.2.val (Fin.natAdd m i)).val =
        (blockSum skew α β (Fin.natAdd m i)).val at hh
      rw [rightval, rightval] at hh
      exact Nat.add_left_cancel hh
  · rintro ⟨q, hq, _⟩
    rw [← hq]
    intro i j hi hj
    have ei : i = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
    have ej : j = Fin.natAdd m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [ei, ej]
    cases skew <;> change _ < _
    all_goals simp only [Fin.lt_def, leftval, rightval]; simp; omega

/-- The ordinary adjacent-descent indicator, zero at the final position. -/
def descentAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then if π ⟨i.val + 1, h⟩ < π i then 1 else 0 else 0

/-- Number of ordinary adjacent descents. -/
def descents {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := ∑ i, descentAt π i

#check avoids_block_sum_iff
#check fixed_cut_factorization
#print axioms avoids_block_sum_iff
#print axioms fixed_cut_factorization

end D5.S1.Words.Patterns.Separable.CutFactorization
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S0/Diagonal/EscapeCount.lean =====
section
/- GID: D5/S0/Diagonal/EscapeCount
   generality: G
   mirror-B: D5/B/S0/Diagonal/EscapeCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Finite diagonal listings admit an exact count of those escaped by self-application. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open scoped BigOperators

universe u v

namespace D5.S0.Diagonal.EscapeCount

variable {A : Type u} {Y : Type v}

/-- Apply the twist to the diagonal entries of a finite self-application listing. -/
def diagonal (f : Y → Y) (g : A → A → Y) : A → Y := fun a => f (g a a)

/-- A listing is escaped when its twisted diagonal is absent from its range. -/
def IsEscaped (f : Y → Y) (g : A → A → Y) : Prop := diagonal f g ∉ Set.range g

/-- A row that lands on the twisted diagonal has a fixed point at its diagonal entry. -/
theorem diagonal_landing_fixed {f : Y → Y} {g : A → A → Y} {a₀ : A} :
    g a₀ = diagonal f g → f (g a₀ a₀) = g a₀ a₀ := by
  intro h
  simpa [diagonal] using (congrFun h a₀).symm

private abbrev Rows (A : Type u) (Y : Type v) :=
  (a : A) → {b : A // b ≠ a} → Y

private def listing_equiv [DecidableEq A] :
    (A → A → Y) ≃ (A → Y) × Rows A Y where
  toFun g := ⟨fun a => g a a, fun a b => g a b⟩
  invFun p a b := if h : b = a then p.1 a else p.2 a ⟨b, h⟩
  left_inv g := by
    funext a b
    by_cases h : b = a <;> simp [h]
  right_inv p := by
    rcases p with ⟨X, R⟩
    apply Prod.ext
    · funext a
      simp
    · funext a b
      simp [b.property]

private abbrev EscapedRows (f : Y → Y) (X : A → Y) (R : Rows A Y) : Prop :=
  ∀ a, ¬(f (X a) = X a ∧ R a = fun b => f (X b.1))

private theorem listing_equiv_escaped_iff [DecidableEq A]
    (f : Y → Y) (X : A → Y) (R : Rows A Y) :
    IsEscaped f (listing_equiv.symm ⟨X, R⟩) ↔ EscapedRows f X R := by
  classical
  change (¬∃ a, listing_equiv.symm ⟨X, R⟩ a =
    diagonal f (listing_equiv.symm ⟨X, R⟩)) ↔ _
  constructor
  · intro hEscaped a hCaptured
    apply hEscaped
    refine ⟨a, ?_⟩
    funext b
    by_cases hba : b = a
    · subst b
      simpa [listing_equiv, diagonal] using hCaptured.1.symm
    · have hOffDiagonal := congrFun hCaptured.2 ⟨b, hba⟩
      simpa [listing_equiv, diagonal, hba] using hOffDiagonal
  · intro hRows hRange
    rcases hRange with ⟨a, ha⟩
    apply hRows a
    constructor
    · simpa [listing_equiv, diagonal] using (congrFun ha a).symm
    · funext b
      have hOffDiagonal := congrFun ha b
      simpa [listing_equiv, diagonal, b.property] using hOffDiagonal

private theorem off_diagonal_card [Fintype A] [Fintype Y] [DecidableEq A] (a : A) :
    Fintype.card ({b : A // b ≠ a} → Y) =
      Fintype.card Y ^ (Fintype.card A - 1) := by
  rw [Fintype.card_fun]
  congr 1
  rw [Fintype.card_subtype_compl]
  simp

private theorem row_choice_card [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]
    (f : Y → Y) (X : A → Y) (a : A) :
    Fintype.card
        {r : {b : A // b ≠ a} → Y //
          ¬(f (X a) = X a ∧ r = fun b => f (X b.1))} =
      Fintype.card Y ^ (Fintype.card A - 1) -
        if f (X a) = X a then 1 else 0 := by
  classical
  rw [Fintype.card_subtype_compl]
  rw [off_diagonal_card]
  split_ifs with hFixed
  · simp [hFixed]
  · simp [hFixed]

private theorem fiber_card [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]
    (f : Y → Y) (X : A → Y) :
    Fintype.card {R : Rows A Y // EscapedRows f X R} =
      ∏ a, (Fintype.card Y ^ (Fintype.card A - 1) -
        if f (X a) = X a then 1 else 0) := by
  classical
  calc
    _ = Fintype.card
        ((a : A) → {r : {b : A // b ≠ a} → Y //
          ¬(f (X a) = X a ∧ r = fun b => f (X b.1))}) :=
      Fintype.card_congr Equiv.subtypePiEquivPi
    _ = ∏ a, Fintype.card
        {r : {b : A // b ≠ a} → Y //
          ¬(f (X a) = X a ∧ r = fun b => f (X b.1))} := Fintype.card_pi
    _ = _ := Finset.prod_congr rfl fun a _ => row_choice_card f X a

private theorem sum_row_weights [Fintype A] [Fintype Y] [DecidableEq Y] [Nonempty A]
    (f : Y → Y) :
    (∑ y : Y, (Fintype.card Y ^ (Fintype.card A - 1) -
      if f y = y then 1 else 0)) =
      Fintype.card Y ^ Fintype.card A - Fintype.card {y : Y // f y = y} := by
  classical
  have hIndicatorLe : ∀ y ∈ (Finset.univ : Finset Y),
      (if f y = y then 1 else 0) ≤ Fintype.card Y ^ (Fintype.card A - 1) := by
    intro y _
    split_ifs
    · exact one_le_pow₀ (Fintype.card_pos_iff.mpr ⟨y⟩)
    · exact Nat.zero_le _
  rw [Finset.sum_tsub_distrib Finset.univ hIndicatorLe]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Finset.sum_boole]
  rw [← Fintype.card_subtype]
  congr 1
  rw [← pow_succ']
  congr 1
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)

/-- The number of listings escaped by a twist is the exact row-wise power of the
number of functions minus the fixed points of the twist. -/
theorem escaped_listing_card [Fintype A] [Fintype Y] (f : Y → Y) :
    Nat.card {g : A → A → Y // IsEscaped f g} =
      (Fintype.card Y ^ Fintype.card A - Nat.card {y : Y // f y = y}) ^
        Fintype.card A := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA =>
      have hCardA : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr hA
      rw [hCardA, pow_zero]
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_eq_one_iff.mpr
      let g : A → A → Y := fun a => (@IsEmpty.false A hA a).elim
      have hg : IsEscaped f g := by
        intro hRange
        rcases hRange with ⟨a, _⟩
        exact (@IsEmpty.false A hA a).elim
      refine ⟨⟨g, hg⟩, ?_⟩
      intro listing
      apply Subtype.ext
      funext a
      exact (@IsEmpty.false A hA a).elim
  | inr hA =>
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      calc
        Fintype.card {g : A → A → Y // IsEscaped f g} =
            Fintype.card {p : (A → Y) × Rows A Y //
              EscapedRows f p.1 p.2} := by
          apply Fintype.card_congr
          apply listing_equiv.subtypeEquiv
          intro g
          simpa using listing_equiv_escaped_iff f (listing_equiv g).1 (listing_equiv g).2
        _ = Fintype.card
            (Σ X : A → Y, {R : Rows A Y // EscapedRows f X R}) :=
          Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (EscapedRows f))
        _ = ∑ X : A → Y, Fintype.card {R : Rows A Y // EscapedRows f X R} :=
          Fintype.card_sigma
        _ = ∑ X : A → Y, ∏ a, (Fintype.card Y ^ (Fintype.card A - 1) -
            if f (X a) = X a then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro X _
          exact fiber_card f X
        _ = ∏ _a : A, ∑ y : Y, (Fintype.card Y ^ (Fintype.card A - 1) -
            if f y = y then 1 else 0) := by
          symm
          exact Fintype.prod_sum fun (_a : A) (y : Y) =>
            Fintype.card Y ^ (Fintype.card A - 1) - if f y = y then 1 else 0
        _ = (Fintype.card Y ^ Fintype.card A -
            Fintype.card {y : Y // f y = y}) ^ Fintype.card A := by
          rw [sum_row_weights f]
          exact Finset.prod_const _

end D5.S0.Diagonal.EscapeCount
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S0/Diagonal/EquivariantEscape.lean =====
section
/- GID: D5/S0/Diagonal/EquivariantEscape
   generality: G
   mirror-B: D5/B/S0/Diagonal/EquivariantEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Equivariant diagonal escape counts factor exactly over the action orbits. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open scoped BigOperators

universe u v w

namespace D5.S0.Diagonal.EquivariantEscape

open EscapeCount

variable {G : Type u} {A : Type v} {Y : Type w}

/-- A listing is equivariant when simultaneous transport of its row and column changes no value. -/
def IsEquivariant (G : Type u) [Group G] [MulAction G A] (g : A → A → Y) : Prop :=
  ∀ (σ : G) (a b : A), g (σ • a) (σ • b) = g a b

/-- The finite listings respecting a given group action. -/
abbrev EquivariantListing (G : Type u) (A : Type v) (Y : Type w)
    [Group G] [MulAction G A] :=
  {g : A → A → Y // IsEquivariant G g}

/-- The diagonal of an equivariant listing is constant along every action orbit. -/
theorem equivariant_diagonal_constant [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) (σ : G) (a : A) :
    g.1 (σ • a) (σ • a) = g.1 a a :=
  g.2 σ a a

/-- The index type of the orbits of `A` under `G`. -/
abbrev OrbitIndex (G : Type u) (A : Type v) [Group G] [MulAction G A] :=
  MulAction.orbitRel.Quotient G A

/-- The `Stab(a_i)`-orbits in `A`, whose cardinality is the exponent `omega_i`. -/
abbrev StabilizerOrbit (G : Type u) (A : Type v) [Group G] [MulAction G A]
    (i : OrbitIndex G A) :=
  MulAction.orbitRel.Quotient (MulAction.stabilizer G i.out) A

noncomputable instance orbitIndexFintype [Group G] [MulAction G A] [Fintype A] :
    Fintype (OrbitIndex G A) :=
  Fintype.ofFinite _

noncomputable instance orbitIndexDecidableEq [Group G] [MulAction G A] :
    DecidableEq (OrbitIndex G A) :=
  Classical.decEq _

noncomputable instance stabilizerOrbitFintype [Group G] [MulAction G A] [Fintype A]
    (i : OrbitIndex G A) :
    Fintype (StabilizerOrbit G A i) :=
  Fintype.ofFinite _

noncomputable instance stabilizerOrbitDecidableEq [Group G] [MulAction G A]
    (i : OrbitIndex G A) : DecidableEq (StabilizerOrbit G A i) :=
  Classical.decEq _

/-- The stabilizer orbit containing the diagonal coordinate `(a_i, a_i)`. -/
noncomputable def diagonalOrbit [Group G] [MulAction G A]
    (i : OrbitIndex G A) : StabilizerOrbit G A i :=
  Quotient.mk'' i.out

private abbrev OffDiagonalOrbit [Group G] [MulAction G A]
    (i : OrbitIndex G A) :=
  {b : StabilizerOrbit G A i // b ≠ diagonalOrbit i}

/-- Forgetting from a stabilizer orbit to a `G`-orbit records the target orbit of a coordinate. -/
noncomputable def targetOrbit [Group G] [MulAction G A]
    (i : OrbitIndex G A) (b : OffDiagonalOrbit i) : OrbitIndex G A :=
  Quotient.liftOn' b.1 (fun a => (Quotient.mk'' a : OrbitIndex G A))
    fun _ _ h =>
      MulAction.orbitRel.quotient_eq_of_quotient_subgroup_eq' (Quotient.sound h)

private abbrev OrbitRows [Group G] [MulAction G A]
    (Y : Type w) :=
  (i : OrbitIndex G A) → OffDiagonalOrbit i → Y

/-- Diagonal values and the remaining stabilizer-orbit coordinates of every row orbit. -/
abbrev OrbitParameters [Group G] [MulAction G A] (Y : Type w) :=
  (i : OrbitIndex G A) → Y × (OffDiagonalOrbit i → Y)

private abbrev ParameterEscaped [Group G] [MulAction G A]
    (f : Y → Y) (p : OrbitParameters (G := G) (A := A) Y) : Prop :=
  ∀ i, ¬(f (p i).1 = (p i).1 ∧
    (p i).2 = fun b => f ((p (targetOrbit i b)).1))

/-- Explicit orbit coordinates for equivariant listings.

The fields are precisely the bridge absent from mathlib: a bijection to the stabilizer-orbit
coordinates, and preservation of the escape predicate. No cardinality identity is assumed. -/
structure OrbitDecomposition [Group G] [MulAction G A] (Y : Type w) where
  parameters : EquivariantListing G A Y ≃
    OrbitParameters (G := G) (A := A) Y
  escaped_iff : ∀ (f : Y → Y) (g : EquivariantListing G A Y),
    IsEscaped f g.1 ↔ ParameterEscaped f (parameters g)

private def parameterEquiv [Group G] [MulAction G A] :
    OrbitParameters (G := G) (A := A) Y ≃
      (OrbitIndex G A → Y) × OrbitRows (G := G) (A := A) Y where
  toFun p := ⟨fun i => (p i).1, fun i => (p i).2⟩
  invFun p i := ⟨p.1 i, p.2 i⟩
  left_inv p := by
    funext i
    exact Prod.eta (p i)
  right_inv _ := rfl

private abbrev EscapedRows [Group G] [MulAction G A]
    (f : Y → Y) (X : OrbitIndex G A → Y)
    (R : OrbitRows (G := G) (A := A) Y) : Prop :=
  ∀ i, ¬(f (X i) = X i ∧ R i = fun b => f (X (targetOrbit i b)))

private theorem off_diagonal_card [Group G] [MulAction G A] [Fintype A] [Fintype Y]
    (i : OrbitIndex G A) :
    Fintype.card (OffDiagonalOrbit i → Y) =
      Fintype.card Y ^ (Fintype.card (StabilizerOrbit G A i) - 1) := by
  classical
  rw [Fintype.card_fun]
  congr 1
  rw [Fintype.card_subtype_compl]
  simp

private theorem row_choice_card [Group G] [MulAction G A] [Fintype A] [Fintype Y]
    [DecidableEq Y]
    (f : Y → Y) (X : OrbitIndex G A → Y)
    (i : OrbitIndex G A) :
    Fintype.card
        {r : OffDiagonalOrbit i → Y //
          ¬(f (X i) = X i ∧ r = fun b => f (X (targetOrbit i b)))} =
      Fintype.card Y ^ (Fintype.card (StabilizerOrbit G A i) - 1) -
        if f (X i) = X i then 1 else 0 := by
  classical
  rw [Fintype.card_subtype_compl, off_diagonal_card]
  split_ifs with hFixed
  · simp [hFixed]
  · simp [hFixed]

private theorem fiber_card [Group G] [MulAction G A] [Fintype A] [Fintype Y]
    [DecidableEq Y]
    (f : Y → Y) (X : OrbitIndex G A → Y) :
    Fintype.card {R : OrbitRows (G := G) (A := A) Y // EscapedRows f X R} =
      ∏ i, (Fintype.card Y ^
        (Fintype.card (StabilizerOrbit G A i) - 1) -
          if f (X i) = X i then 1 else 0) := by
  classical
  calc
    _ = Fintype.card
        ((i : OrbitIndex G A) →
          {r : OffDiagonalOrbit i → Y //
            ¬(f (X i) = X i ∧ r = fun b => f (X (targetOrbit i b)))}) :=
      Fintype.card_congr Equiv.subtypePiEquivPi
    _ = ∏ i, Fintype.card
        {r : OffDiagonalOrbit i → Y //
          ¬(f (X i) = X i ∧ r = fun b => f (X (targetOrbit i b)))} :=
      Fintype.card_pi
    _ = _ := Finset.prod_congr rfl fun i _ => row_choice_card f X i

private theorem sum_row_weights [Group G] [MulAction G A] [Fintype A] [Fintype Y]
    [DecidableEq Y]
    (f : Y → Y) (i : OrbitIndex G A) :
    (∑ y : Y, (Fintype.card Y ^
      (Fintype.card (StabilizerOrbit G A i) - 1) -
        if f y = y then 1 else 0)) =
      Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i) -
        Fintype.card {y : Y // f y = y} := by
  classical
  have hIndicatorLe : ∀ y ∈ (Finset.univ : Finset Y),
      (if f y = y then 1 else 0) ≤ Fintype.card Y ^
        (Fintype.card (StabilizerOrbit G A i) - 1) := by
    intro y _
    split_ifs
    · exact one_le_pow₀ (Fintype.card_pos_iff.mpr ⟨y⟩)
    · exact Nat.zero_le _
  rw [Finset.sum_tsub_distrib Finset.univ hIndicatorLe]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  congr 1
  rw [← pow_succ']
  congr 1
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨diagonalOrbit i⟩)

/-- The orbit-coordinate model has the product count predicted by the stabilizer exponents. -/
theorem orbit_parameter_escaped_card [Group G] [MulAction G A] [Fintype A] [Fintype Y]
    (f : Y → Y) :
    Nat.card {p : OrbitParameters (G := G) (A := A) Y // ParameterEscaped f p} =
      ∏ i : OrbitIndex G A,
        (Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i) -
          Nat.card {y : Y // f y = y}) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card {p : OrbitParameters (G := G) (A := A) Y // ParameterEscaped f p} =
        Fintype.card
          {p : (OrbitIndex G A → Y) ×
              OrbitRows (G := G) (A := A) Y // EscapedRows f p.1 p.2} := by
      apply Fintype.card_congr
      apply parameterEquiv.subtypeEquiv
      intro p
      rfl
    _ = Fintype.card
        (Σ X : OrbitIndex G A → Y,
          {R : OrbitRows (G := G) (A := A) Y // EscapedRows f X R}) :=
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (EscapedRows f))
    _ = ∑ X : OrbitIndex G A → Y,
        Fintype.card {R : OrbitRows (G := G) (A := A) Y // EscapedRows f X R} :=
      Fintype.card_sigma
    _ = ∑ X : OrbitIndex G A → Y, ∏ i,
        (Fintype.card Y ^
          (Fintype.card (StabilizerOrbit G A i) - 1) -
            if f (X i) = X i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro X _
      exact fiber_card f X
    _ = ∏ i : OrbitIndex G A, ∑ y : Y,
        (Fintype.card Y ^
          (Fintype.card (StabilizerOrbit G A i) - 1) -
            if f y = y then 1 else 0) := by
      symm
      exact Fintype.prod_sum fun i y =>
        Fintype.card Y ^
          (Fintype.card (StabilizerOrbit G A i) - 1) -
            if f y = y then 1 else 0
    _ = ∏ i : OrbitIndex G A,
        (Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i) -
          Fintype.card {y : Y // f y = y}) := by
      apply Finset.prod_congr rfl
      intro i _
      exact sum_row_weights f i

private def escapedEquiv [Group G] [MulAction G A]
    (D : OrbitDecomposition (G := G) (A := A) Y) (f : Y → Y) :
    {g : EquivariantListing G A Y // IsEscaped f g.1} ≃
      {p : OrbitParameters (G := G) (A := A) Y // ParameterEscaped f p} :=
  D.parameters.subtypeEquiv fun g => D.escaped_iff f g

/-- General equivariant escape count: one exact factor for every `G`-orbit of addresses. -/
theorem equivariant_escaped_card [Group G] [MulAction G A] [Fintype A]
    [Fintype Y] (D : OrbitDecomposition (G := G) (A := A) Y) (f : Y → Y) :
    Nat.card
        {g : EquivariantListing G A Y // IsEscaped f g.1} =
      ∏ i : OrbitIndex G A,
        (Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i) -
          Nat.card {y : Y // f y = y}) := by
  rw [Nat.card_congr (escapedEquiv D f), orbit_parameter_escaped_card]

/-- For a transitive action the general product contains exactly one stabilizer-orbit factor. -/
theorem transitive_equivariant_escaped_card [Group G] [MulAction G A] [Fintype A]
    [Fintype Y] [Nonempty A] [MulAction.IsPretransitive G A]
    (D : OrbitDecomposition (G := G) (A := A) Y) (f : Y → Y) (i₀ : OrbitIndex G A) :
    Nat.card
        {g : EquivariantListing G A Y // IsEscaped f g.1} =
      Fintype.card Y ^
          Fintype.card (StabilizerOrbit G A i₀) -
        Nat.card {y : Y // f y = y} := by
  classical
  let : Unique (OrbitIndex G A) :=
    Classical.choice
      ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G A).mp inferInstance)
  rw [equivariant_escaped_card D f, Fintype.prod_unique]
  rw [Subsingleton.elim default i₀]

/-- With trivial orbit data, the product side is exactly the previously frozen free count. -/
theorem trivial_action_recovers_escaped_listing_card [Fintype A] [Fintype Y] (f : Y → Y) :
    (∏ _ : A,
        (Fintype.card Y ^ Fintype.card A - Nat.card {y : Y // f y = y})) =
      Nat.card {g : A → A → Y // IsEscaped f g} := by
  rw [escaped_listing_card]
  simp

/-- Arithmetic check for the regular three-point reading. -/
theorem regular_z3_small_case : 3 ^ 3 - 3 = 24 ∧ 3 ^ 3 = 27 := by
  decide

/-- Arithmetic check for the regular four-point reading. -/
theorem regular_z4_small_case : 2 ^ 4 - 2 = 14 ∧ 2 ^ 4 = 16 := by
  decide

/-- Arithmetic check for the nonregular transitive reading with two stabilizer orbits. -/
theorem nonregular_s3_small_case : 3 ^ 2 - 3 = 6 ∧ 3 ^ 2 = 9 := by
  decide

/-- Arithmetic check for the nontransitive two-orbit product reading. -/
theorem double_orbit_small_case :
    (2 ^ 3 - 2) * (2 ^ 2 - 2) = 12 ∧ 2 ^ 3 * 2 ^ 2 = 32 := by
  decide

end D5.S0.Diagonal.EquivariantEscape
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S0/Diagonal/Probability/EquivariantEscape.lean =====
section
/- GID: D5/S0/Diagonal/Probability/EquivariantEscape
   generality: G
   mirror-B: D5/B/S0/Diagonal/Probability/EquivariantEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Uniform equivariant listings have the exact transitive escape probability. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open scoped BigOperators ENNReal

universe u v w

namespace D5.S0.Diagonal.Probability.EquivariantEscape

open D5.S0.Diagonal
open Diagonal.EscapeCount Diagonal.EquivariantEscape

variable {G : Type u} {A : Type v} {Y : Type w}

noncomputable def uniformPmf (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

theorem uniformPmf_toOuterMeasure_apply (α : Type*) [Fintype α] [Nonempty α]
    (s : Set α) [Fintype s] :
    (uniformPmf α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [uniformPmf, PMF.ofFintype_apply, Set.indicator_apply]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype, div_eq_mul_inv]

private noncomputable def orbitRepresentativeTransport [Group G] [MulAction G A]
    (a : A) : G :=
  let i : OrbitIndex G A := Quotient.mk'' a
  let hrel : (MulAction.orbitRel G A) i.out a :=
    Quotient.eq''.mp (Quotient.out_eq' i)
  let hmem : i.out ∈ MulAction.orbit G a := hrel
  ((MulAction.mem_orbit_iff.mp hmem).choose)⁻¹

private theorem orbitRepresentativeTransport_spec [Group G] [MulAction G A]
    (a : A) :
    orbitRepresentativeTransport (G := G) a •
        (Quotient.mk'' a : OrbitIndex G A).out = a := by
  rw [orbitRepresentativeTransport]
  exact inv_smul_eq_iff.mpr (MulAction.mem_orbit_iff.mp
    (show (Quotient.mk'' a : OrbitIndex G A).out ∈ MulAction.orbit G a from
      Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' a : OrbitIndex G A)))).choose_spec.symm

private noncomputable def fullOrbitRow [Group G] [MulAction G A]
    (p : OrbitParameters (G := G) (A := A) Y) (i : OrbitIndex G A)
    (b : StabilizerOrbit G A i) : Y :=
  if h : b = diagonalOrbit i then (p i).1 else (p i).2 ⟨b, h⟩

private noncomputable def invariantRowAtOrbit [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) (i : OrbitIndex G A)
    (b : StabilizerOrbit G A i) : Y :=
  Quotient.liftOn' b (fun a => g.1 i.out a) fun a c hac => by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hac
    obtain ⟨σ, rfl⟩ := hac
    have hfix : (σ : G) • i.out = i.out :=
      MulAction.mem_stabilizer_iff.mp σ.property
    simpa [hfix, Subgroup.smul_def] using g.2 (σ : G) i.out c

private noncomputable def listingToParameters [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) : OrbitParameters (G := G) (A := A) Y :=
  fun i =>
    ⟨g.1 i.out i.out, fun b =>
      invariantRowAtOrbit g i b.1⟩

private theorem fullOrbitRow_listingToParameters [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) (i : OrbitIndex G A)
    (b : StabilizerOrbit G A i) :
    fullOrbitRow (listingToParameters g) i b = invariantRowAtOrbit g i b := by
  by_cases h : b = diagonalOrbit i
  · subst b
    simp [fullOrbitRow, listingToParameters, invariantRowAtOrbit, diagonalOrbit]
  · simp [fullOrbitRow, listingToParameters, h]

private noncomputable def parametersToListingFunction [Group G] [MulAction G A]
    (p : OrbitParameters (G := G) (A := A) Y) (a b : A) : Y :=
  let i : OrbitIndex G A := Quotient.mk'' a
  fullOrbitRow p i
    (Quotient.mk'' ((orbitRepresentativeTransport (G := G) a)⁻¹ • b))

private noncomputable def parametersToListing [Group G] [MulAction G A]
    (p : OrbitParameters (G := G) (A := A) Y) : EquivariantListing G A Y :=
  ⟨parametersToListingFunction p, by
    intro σ a b
    rw [parametersToListingFunction, parametersToListingFunction]
    have hOrbit : (Quotient.mk'' (σ • a) : OrbitIndex G A) =
        (Quotient.mk'' a : OrbitIndex G A) :=
      Quotient.sound' (MulAction.mem_orbit a σ)
    rw [hOrbit]
    apply congrArg (fullOrbitRow p (Quotient.mk'' a))
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    let τa := orbitRepresentativeTransport (G := G) a
    let τσa := orbitRepresentativeTransport (G := G) (σ • a)
    let h : MulAction.stabilizer G (Quotient.mk'' a : OrbitIndex G A).out :=
      ⟨τσa⁻¹ * σ * τa, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul]
        change τσa⁻¹ • σ •
          (orbitRepresentativeTransport (G := G) a •
            (Quotient.mk'' a : OrbitIndex G A).out) = _
        rw [orbitRepresentativeTransport_spec]
        have hτσ := orbitRepresentativeTransport_spec (G := G) (σ • a)
        rw [hOrbit] at hτσ
        exact inv_smul_eq_iff.mpr hτσ.symm⟩
    refine ⟨h, ?_⟩
    simp only [Subgroup.smul_def, h, τa, τσa, mul_smul]
    simp⟩

private theorem parametersToListing_at_out [Group G] [MulAction G A]
    (p : OrbitParameters (G := G) (A := A) Y) (i : OrbitIndex G A) (b : A) :
    parametersToListingFunction p i.out b =
      fullOrbitRow p i (Quotient.mk'' b) := by
  rw [parametersToListingFunction]
  have hi : (Quotient.mk'' i.out : OrbitIndex G A) = i := Quotient.out_eq' i
  rw [hi]
  apply congrArg (fullOrbitRow p i)
  apply Quotient.sound'
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  let τ := orbitRepresentativeTransport (G := G) i.out
  have hτ : τ • i.out = i.out := by
    have hs := orbitRepresentativeTransport_spec (G := G) i.out
    rw [hi] at hs
    exact hs
  have hτinv : τ⁻¹ • i.out = i.out := inv_smul_eq_iff.mpr hτ.symm
  exact ⟨⟨τ⁻¹, MulAction.mem_stabilizer_iff.mpr hτinv⟩, rfl⟩

private theorem parameters_listing_left_inv [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) :
    parametersToListing (listingToParameters g) = g := by
  apply Subtype.ext
  funext a b
  change parametersToListingFunction (listingToParameters g) a b = g.1 a b
  rw [parametersToListingFunction,
    fullOrbitRow_listingToParameters, invariantRowAtOrbit]
  let τ := orbitRepresentativeTransport (G := G) a
  have heq := g.2 τ (Quotient.mk'' a : OrbitIndex G A).out (τ⁻¹ • b)
  simpa [τ, orbitRepresentativeTransport_spec] using heq.symm

private theorem parameters_listing_right_inv [Group G] [MulAction G A]
    (p : OrbitParameters (G := G) (A := A) Y) :
    listingToParameters (parametersToListing p) = p := by
  funext i
  apply Prod.ext
  · change parametersToListingFunction p i.out i.out = (p i).1
    rw [parametersToListing_at_out]
    simp [fullOrbitRow, diagonalOrbit]
  · funext b
    rcases b with ⟨q, hq⟩
    induction q using Quotient.inductionOn' with
    | _ c =>
      change invariantRowAtOrbit (parametersToListing p) i (Quotient.mk'' c) =
        (p i).2 ⟨Quotient.mk'' c, hq⟩
      simp only [invariantRowAtOrbit, Quotient.liftOn'_mk'']
      change parametersToListingFunction p i.out c = (p i).2 ⟨Quotient.mk'' c, hq⟩
      rw [parametersToListing_at_out]
      simp [fullOrbitRow, hq]

private abbrev CapturedAt [Group G] [MulAction G A]
    (f : Y → Y) (g : EquivariantListing G A Y) (a : A) : Prop :=
  g.1 a = diagonal f g.1

private abbrev ParameterCaptured [Group G] [MulAction G A]
    (f : Y → Y) (p : OrbitParameters (G := G) (A := A) Y)
    (i : OrbitIndex G A) : Prop :=
  f (p i).1 = (p i).1 ∧
    (p i).2 = fun b => f ((p (targetOrbit i b)).1)

private theorem equivariant_diagonal_out [Group G] [MulAction G A]
    (g : EquivariantListing G A Y) (a : A) :
    g.1 (Quotient.mk'' a : OrbitIndex G A).out
        (Quotient.mk'' a : OrbitIndex G A).out = g.1 a a := by
  have hmem : (Quotient.mk'' a : OrbitIndex G A).out ∈ MulAction.orbit G a :=
    Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' a : OrbitIndex G A))
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hmem
  simpa [hσ] using g.2 σ a a

private theorem capturedAt_out_iff_parameterCaptured [Group G] [MulAction G A]
    (f : Y → Y) (g : EquivariantListing G A Y) (i : OrbitIndex G A) :
    CapturedAt f g i.out ↔ ParameterCaptured f (listingToParameters g) i := by
  constructor
  · intro hCaptured
    constructor
    · have h := congrFun hCaptured i.out
      change f (g.1 i.out i.out) = g.1 i.out i.out
      simpa [diagonal] using h.symm
    · funext b
      rcases b with ⟨q, hq⟩
      induction q using Quotient.inductionOn' with
      | _ c =>
        have hc := congrFun hCaptured c
        change invariantRowAtOrbit g i (Quotient.mk'' c) =
          f ((listingToParameters g (targetOrbit i ⟨Quotient.mk'' c, hq⟩)).1)
        simp only [invariantRowAtOrbit, Quotient.liftOn'_mk'', listingToParameters,
          targetOrbit, diagonal] at hc ⊢
        simpa [equivariant_diagonal_out] using hc
  · rintro ⟨hFixed, hRows⟩
    funext c
    let q : StabilizerOrbit G A i := Quotient.mk'' c
    by_cases hDiagonal : q = diagonalOrbit i
    · have hrel : (MulAction.orbitRel (MulAction.stabilizer G i.out) A) c i.out :=
        Quotient.eq''.mp hDiagonal
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
        (show c ∈ MulAction.orbit (MulAction.stabilizer G i.out) i.out from hrel)
      have hc : c = i.out := by
        calc
          c = (σ : G) • i.out := by simpa [Subgroup.smul_def] using hσ.symm
          _ = i.out := MulAction.mem_stabilizer_iff.mp σ.property
      rw [hc]
      change g.1 i.out i.out = f (g.1 i.out i.out)
      change f (g.1 i.out i.out) = g.1 i.out i.out at hFixed
      exact hFixed.symm
    · have h := congrFun hRows ⟨q, hDiagonal⟩
      change invariantRowAtOrbit g i q =
        f ((listingToParameters g (targetOrbit i ⟨q, hDiagonal⟩)).1) at h
      simp only [q, invariantRowAtOrbit, Quotient.liftOn'_mk'', listingToParameters,
        targetOrbit] at h
      simpa [diagonal, equivariant_diagonal_out] using h

private noncomputable def canonicalOrbitDecomposition [Group G] [MulAction G A] :
    OrbitDecomposition (G := G) (A := A) Y where
  parameters :=
    { toFun := listingToParameters
      invFun := parametersToListing
      left_inv := parameters_listing_left_inv
      right_inv := parameters_listing_right_inv }
  escaped_iff := by
    intro f g
    change (¬∃ a, CapturedAt f g a) ↔
      ∀ i, ¬ParameterCaptured f (listingToParameters g) i
    constructor
    · intro hEscaped i hCaptured
      exact hEscaped ⟨i.out,
        (capturedAt_out_iff_parameterCaptured f g i).mpr hCaptured⟩
    · intro hParameters
      rintro ⟨a, hCaptured⟩
      let i : OrbitIndex G A := Quotient.mk'' a
      apply hParameters i
      apply (capturedAt_out_iff_parameterCaptured f g i).mp
      let τ := orbitRepresentativeTransport (G := G) a
      funext b
      have hAtTransport := congrFun hCaptured (τ • b)
      have hEquivRow := g.2 τ i.out b
      have hDiagonal := g.2 τ b b
      have hτ : τ • i.out = a := orbitRepresentativeTransport_spec a
      rw [hτ] at hEquivRow
      rw [hEquivRow] at hAtTransport
      simp only [diagonal] at hAtTransport ⊢
      rw [hDiagonal] at hAtTransport
      exact hAtTransport

private theorem transitiveEquivariantEscapedCard [Group G] [MulAction G A]
    [Fintype A] [Fintype Y] [Nonempty A] [MulAction.IsPretransitive G A]
    (f : Y → Y) (i₀ : OrbitIndex G A) :
    Nat.card {g : EquivariantListing G A Y // IsEscaped f g.1} =
      Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i₀) -
        Nat.card {y : Y // f y = y} :=
  transitive_equivariant_escaped_card
    (canonicalOrbitDecomposition (G := G) (A := A) (Y := Y)) f i₀

private theorem orbitParameterFactorCard [Group G] [MulAction G A] [Fintype A]
    [Fintype Y] (i : OrbitIndex G A) :
    Fintype.card
        (Y × ({b : StabilizerOrbit G A i // b ≠ diagonalOrbit i} → Y)) =
      Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  rw [← pow_succ']
  congr 1
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨diagonalOrbit i⟩)

private theorem transitiveEquivariantListingCard [Group G] [MulAction G A]
    [Fintype A] [Fintype Y] [Nonempty A] [MulAction.IsPretransitive G A]
    (i₀ : OrbitIndex G A) :
    Nat.card (EquivariantListing G A Y) =
      Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i₀) := by
  classical
  let : Unique (OrbitIndex G A) :=
    Classical.choice
      ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G A).mp inferInstance)
  rw [Nat.card_congr
    (canonicalOrbitDecomposition (G := G) (A := A) (Y := Y)).parameters]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_pi, Fintype.prod_unique]
  rw [Subsingleton.elim default i₀]
  exact orbitParameterFactorCard i₀

noncomputable instance equivariantListingFintype [Group G] [MulAction G A]
    [Fintype A] [Fintype Y] :
    Fintype (EquivariantListing G A Y) :=
  Fintype.ofFinite _

noncomputable instance equivariantListingNonempty [Group G] [MulAction G A]
    [Nonempty Y] : Nonempty (EquivariantListing G A Y) := by
  let y : Y := Classical.choice inferInstance
  exact ⟨⟨fun _ _ => y, by intro σ a b; rfl⟩⟩

/-- Under a transitive action, the uniform equivariant escape probability is exactly one minus
the fixed-point count divided by the number of stabilizer-orbit parameter choices. -/
theorem transitive_equivariant_escape_probability [Group G] [MulAction G A]
    [Fintype A] [Fintype Y] [Nonempty A] [Nonempty Y]
    [MulAction.IsPretransitive G A] (f : Y → Y) (i₀ : OrbitIndex G A) :
    (uniformPmf (EquivariantListing G A Y)).toOuterMeasure
        {g | IsEscaped f g.1} =
      1 -
        (↑(Nat.card {y : Y // f y = y}) : ℝ≥0∞) /
          (↑(Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i₀)) : ℝ≥0∞) := by
  classical
  rw [uniformPmf_toOuterMeasure_apply]
  have hEscapedCard :
      Fintype.card ↥({g | IsEscaped f g.1} : Set (EquivariantListing G A Y)) =
        Nat.card ↥({g | IsEscaped f g.1} : Set (EquivariantListing G A Y)) :=
    Nat.card_eq_fintype_card.symm
  have hListingCard : Fintype.card (EquivariantListing G A Y) =
      Nat.card (EquivariantListing G A Y) :=
    Nat.card_eq_fintype_card.symm
  rw [hEscapedCard, hListingCard]
  change
    (Nat.card {g : EquivariantListing G A Y // IsEscaped f g.1} : ℝ≥0∞) /
        (Nat.card (EquivariantListing G A Y) : ℝ≥0∞) = _
  rw [transitiveEquivariantEscapedCard f i₀, transitiveEquivariantListingCard i₀]
  have hn : 0 < Fintype.card Y := Fintype.card_pos
  have htotal :
      (↑(Fintype.card Y ^ Fintype.card (StabilizerOrbit G A i₀)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hn))
  rw [ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => htotal),
    ENNReal.div_self htotal (by simp)]

example : MulAction.IsPretransitive (Equiv.Perm (Fin 1)) (Fin 1) := inferInstance

example : Nonempty (OrbitIndex (Equiv.Perm (Fin 1)) (Fin 1)) :=
  ⟨Quotient.mk'' 0⟩

example : EquivariantListing (Equiv.Perm (Fin 1)) (Fin 1) Unit :=
  ⟨fun _ _ => (), by intro σ a b; rfl⟩

example : (1 : ℝ≥0∞) - 1 ≠ 1 := by simp

example :
    (uniformPmf
      (EquivariantListing (Equiv.Perm (Fin 1)) (Fin 1) Unit)).toOuterMeasure
        {g | IsEscaped (fun y : Unit => y) g.1} = 0 := by
  simpa using transitive_equivariant_escape_probability
    (G := Equiv.Perm (Fin 1)) (A := Fin 1) (Y := Unit)
    (fun y => y) (Quotient.mk'' 0)

#print axioms transitive_equivariant_escape_probability

end D5.S0.Diagonal.Probability.EquivariantEscape
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/MinimumCutKernel.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/MinimumCutKernel
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/MinimumCutKernel
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual minimum cuts give Cartesian conditional shape laws and literal labels. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open D5.S0.Diagonal.Probability.EquivariantEscape
  (uniformPmf uniformPmf_toOuterMeasure_apply)

/-!
The carrier is the actual avoiding-permutation subtype, not a recursive sampler.
The minimum cut is not the greatest-cut random variable. The probability is the
finite uniform cardinal law on the whole actual class, before conditioning.
These are unbounded symbolic statements, not certified finite instances.
-/

namespace D5.S1.Words.Patterns.Separable.MinimumCutKernel

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.ProperCut (pattern2413 pattern3142)
open scoped ENNReal

def HasProperCut {n : ℕ} (sign : Bool) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ cut, 0 < cut ∧ cut < n ∧ Cut sign π cut

def MinimumCut {n : ℕ} (sign : Bool) (π : Equiv.Perm (Fin n)) (length : ℕ) : Prop :=
  Cut sign π length ∧ ∀ smaller, 0 < smaller → smaller < length → ¬Cut sign π smaller

abbrev Indecomposable (sign : Bool) (length : ℕ) :=
  {π : Avoider length // ¬HasProperCut sign π.val}

abbrev MinimumFiber (sign : Bool) (left right : ℕ) :=
  {π : Avoider (left + right) // MinimumCut sign π.val left}

def EndpointEvent (sign : Bool) (left right : ℕ)
    (leftEvent : Indecomposable sign left → Prop) (rightEvent : Avoider right → Prop)
    (π : Avoider (left + right)) : Prop :=
  ∃ α : Indecomposable sign left, ∃ β : Avoider right,
    leftEvent α ∧ rightEvent β ∧ blockSum sign α.val.val β.val = π.val

def identityAvoider (length : ℕ) : Avoider length :=
  ⟨Equiv.refl _, by
    constructor
    · rintro ⟨embedding, order⟩
      have increasing := embedding.strictMono (show (1 : Fin 4) < 2 by decide)
      have decreasing : ¬pattern2413 (1 : Fin 4) < pattern2413 2 := by decide
      exact decreasing ((order 1 2).mpr increasing)
    · rintro ⟨embedding, order⟩
      have increasing := embedding.strictMono (show (0 : Fin 4) < 1 by decide)
      have decreasing : ¬pattern3142 (0 : Fin 4) < pattern3142 1 := by decide
      exact decreasing ((order 0 1).mpr increasing)⟩

noncomputable def actualMass (length : ℕ) (event : Avoider length → Prop) : ℝ := by
  classical
  let : Nonempty (Avoider length) := ⟨identityAvoider length⟩
  exact ((uniformPmf (Avoider length)).toOuterMeasure {π | event π}).toReal

open Classical in
theorem minimum_cut_cartesian_kernel (sign : Bool) (left right : ℕ)
    (hleft : 0 < left) (hright : 0 < right) :
    ∃ equivalence : Indecomposable sign left × Avoider right ≃ MinimumFiber sign left right,
      (∀ factors, (equivalence factors).val.val =
        blockSum sign factors.1.val.val factors.2.val) ∧
      (∀ leftEvent rightEvent,
        Nat.card {π : Avoider (left + right) //
          EndpointEvent sign left right leftEvent rightEvent π} =
          Nat.card {α : Indecomposable sign left // leftEvent α} *
            Nat.card {β : Avoider right // rightEvent β} ∧
        actualMass (left + right) (EndpointEvent sign left right leftEvent rightEvent) =
          (Nat.card {α : Indecomposable sign left // leftEvent α} : ℝ) *
            Nat.card {β : Avoider right // rightEvent β} / Nat.card (Avoider (left + right)) ∧
        actualMass (left + right) (EndpointEvent sign left right leftEvent rightEvent) /
            actualMass (left + right) (fun π => MinimumCut sign π.val left) =
          ((Nat.card {α : Indecomposable sign left // leftEvent α} : ℝ) /
              Nat.card (Indecomposable sign left)) *
            ((Nat.card {β : Avoider right // rightEvent β} : ℝ) / Nat.card (Avoider right))) ∧
      (∀ factors (position : Fin left),
        ((equivalence factors).val.val (Fin.castAdd right position)).val =
          (if sign then right else 0) + (factors.1.val.val position).val) ∧
      (∀ factors (position : Fin right),
        ((equivalence factors).val.val (Fin.natAdd left position)).val =
          (if sign then 0 else left) + (factors.2.val position).val) := by
  classical
  have leftval (α : Equiv.Perm (Fin left)) (β : Equiv.Perm (Fin right))
      (position : Fin left) :
      (blockSum sign α β (Fin.castAdd right position)).val =
        (if sign then right else 0) + (α position).val := by
    cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
  have rightval (α : Equiv.Perm (Fin left)) (β : Equiv.Perm (Fin right))
      (position : Fin right) :
      (blockSum sign α β (Fin.natAdd left position)).val =
        (if sign then 0 else left) + (β position).val := by
    cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
  have prefixCut (α : Equiv.Perm (Fin left)) (β : Equiv.Perm (Fin right))
      (smaller : ℕ) (hsmaller : smaller < left) :
      Cut sign (blockSum sign α β) smaller ↔ Cut sign α smaller := by
    constructor
    · intro cut first last hfirst hlast
      have comparison := cut (Fin.castAdd right first) (Fin.castAdd right last) hfirst hlast
      cases sign <;> simpa only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def,
        leftval, Nat.add_lt_add_iff_left] using comparison
    · intro cut first last hfirst hlast
      have firstLeft : first.val < left := by omega
      have firstEq : first = Fin.castAdd right ⟨first.val, firstLeft⟩ := Fin.ext rfl
      by_cases lastLeft : last.val < left
      · have lastEq : last = Fin.castAdd right ⟨last.val, lastLeft⟩ := Fin.ext rfl
        rw [firstEq, lastEq]
        have comparison := cut ⟨first.val, firstLeft⟩ ⟨last.val, lastLeft⟩ hfirst hlast
        cases sign <;> simpa only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def,
          leftval, Nat.add_lt_add_iff_left] using comparison
      · have lastEq : last = Fin.natAdd left ⟨last.val - left, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [firstEq, lastEq]
        cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def,
          leftval, rightval, Nat.zero_add]
        all_goals omega
  let assemble (factors : Indecomposable sign left × Avoider right) :
      Avoider (left + right) :=
    ⟨blockSum sign factors.1.val.val factors.2.val,
      (avoids_block_sum_iff sign _ _).mpr ⟨factors.1.val.property, factors.2.property⟩⟩
  have minimal (factors : Indecomposable sign left × Avoider right) :
      MinimumCut sign (assemble factors).val left := by
    refine ⟨(fixed_cut_factorization hleft hright sign (assemble factors)).mpr ?_, ?_⟩
    · refine ⟨(factors.1.val, factors.2), rfl, ?_⟩
      intro other equality
      apply Prod.ext
      · apply Subtype.ext
        apply Equiv.ext
        intro position
        apply Fin.ext
        have comparison := congrArg (fun π : Equiv.Perm (Fin (left + right)) =>
          (π (Fin.castAdd right position)).val) equality
        dsimp [assemble] at comparison
        rw [leftval, leftval] at comparison
        exact Nat.add_left_cancel comparison
      · apply Subtype.ext
        apply Equiv.ext
        intro position
        apply Fin.ext
        have comparison := congrArg (fun π : Equiv.Perm (Fin (left + right)) =>
          (π (Fin.natAdd left position)).val) equality
        dsimp [assemble] at comparison
        rw [rightval, rightval] at comparison
        exact Nat.add_left_cancel comparison
    · intro smaller hpositive hsmaller cut
      exact factors.1.property ⟨smaller, hpositive, hsmaller,
        (prefixCut _ _ smaller hsmaller).mp cut⟩
  let forward (factors : Indecomposable sign left × Avoider right) : MinimumFiber sign left right :=
    ⟨assemble factors, minimal factors⟩
  have surjective : Function.Surjective forward := by
    intro π
    obtain ⟨factors, equality, _⟩ :=
      (fixed_cut_factorization hleft hright sign π.val).mp π.property.1
    have indecomposable : ¬HasProperCut sign factors.1.val := by
      rintro ⟨smaller, hpositive, hsmaller, cut⟩
      apply π.property.2 smaller hpositive hsmaller
      rw [← equality]
      exact (prefixCut _ _ smaller hsmaller).mpr cut
    refine ⟨(⟨factors.1, indecomposable⟩, factors.2), ?_⟩
    exact Subtype.ext (Subtype.ext equality)
  have injective : Function.Injective forward := by
    intro first last equality
    have reconstruction := congrArg (fun π => π.val.val) equality
    have unique := (fixed_cut_factorization hleft hright sign (assemble last)).mp
      (minimal last).1
    obtain ⟨factors, _, uniqueness⟩ := unique
    have same : (first.1.val, first.2) = (last.1.val, last.2) :=
      (uniqueness _ reconstruction).trans (uniqueness _ rfl).symm
    have sameRight : first.2 = last.2 :=
      congrArg (fun pair : Avoider left × Avoider right => pair.2) same
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) sameRight
  let equivalence := Equiv.ofBijective forward ⟨injective, surjective⟩
  have counts (leftEvent : Indecomposable sign left → Prop) (rightEvent : Avoider right → Prop) :
      Nat.card {π : Avoider (left + right) //
        EndpointEvent sign left right leftEvent rightEvent π} =
        Nat.card {α : Indecomposable sign left // leftEvent α} *
          Nat.card {β : Avoider right // rightEvent β} := by
    let mapping : {α : Indecomposable sign left // leftEvent α} ×
        {β : Avoider right // rightEvent β} →
        {π : Avoider (left + right) // EndpointEvent sign left right leftEvent rightEvent π} :=
      fun factors => ⟨assemble (factors.1.val, factors.2.val),
        factors.1.val, factors.2.val, factors.1.property, factors.2.property, rfl⟩
    have bijective : Function.Bijective mapping := by
      constructor
      · intro first last equality
        have sameActual : assemble (first.1.val, first.2.val) =
            assemble (last.1.val, last.2.val) :=
          congrArg (fun π : {π : Avoider (left + right) //
            EndpointEvent sign left right leftEvent rightEvent π} => π.val) equality
        have same := injective (Subtype.ext sameActual)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst same))
          (Subtype.ext (congrArg Prod.snd same))
      · rintro ⟨π, α, β, hα, hβ, equality⟩
        exact ⟨(⟨α, hα⟩, ⟨β, hβ⟩), Subtype.ext (Subtype.ext equality)⟩
    rw [← Nat.card_congr (Equiv.ofBijective mapping bijective), Nat.card_prod]
  have mass (event : Avoider (left + right) → Prop) :
      actualMass (left + right) event =
        (Nat.card {π : Avoider (left + right) // event π} : ℝ) /
          Nat.card (Avoider (left + right)) := by
    let : Nonempty (Avoider (left + right)) := ⟨identityAvoider _⟩
    change ((uniformPmf (Avoider (left + right))).toOuterMeasure
      {π | event π}).toReal = _
    rw [uniformPmf_toOuterMeasure_apply]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast,
      Nat.card_eq_fintype_card]
    have cardEvent := Fintype.card_congr (Equiv.subtypeEquivRight
      (fun π : Avoider (left + right) =>
        show (π ∈ {π | event π}) ↔ event π from Iff.rfl))
    rw [cardEvent]
  have fiberCount : Nat.card (MinimumFiber sign left right) =
      Nat.card (Indecomposable sign left) * Nat.card (Avoider right) := by
    rw [← Nat.card_congr equivalence, Nat.card_prod]
  have totalPositive : (Nat.card (Avoider (left + right)) : ℝ) ≠ 0 := by
    let : Nonempty (Avoider (left + right)) := ⟨identityAvoider _⟩
    exact_mod_cast (Nat.card_pos (α := Avoider (left + right))).ne'
  refine ⟨equivalence, fun _ => rfl, ?_, ?_, ?_⟩
  · intro leftEvent rightEvent
    refine ⟨counts leftEvent rightEvent, ?_, ?_⟩
    · rw [mass, counts, Nat.cast_mul]
    · rw [mass, mass, counts, fiberCount, Nat.cast_mul, Nat.cast_mul]
      simp only [div_div_div_cancel_right₀ totalPositive, mul_div_mul_comm]
  · intro factors position
    exact leftval _ _ position
  · intro factors position
    exact rightval _ _ position

#print axioms minimum_cut_cartesian_kernel

end D5.S1.Words.Patterns.Separable.MinimumCutKernel
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/EndpointHistoryKernel.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/EndpointHistoryKernel
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/EndpointHistoryKernel
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual endpoint histories preserve minimum cuts, counts, and absolute cylinders. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open D5.S0.Diagonal.Probability.EquivariantEscape
  (uniformPmf uniformPmf_toOuterMeasure_apply)

/-!
Histories describe subsets of actual avoiding permutations. A blocked sign means
absence of that proper-cut sign, including the genuine singleton convention.
Left endpoints reset to the whole actual class; right endpoints condition the
remaining actual factor to be indecomposable for the current sign. No limiting
probability or count asymptotic is an input. All statements are symbolic and
unbounded, rather than bounded enumeration or certified finite instances.
-/

namespace D5.S1.Words.Patterns.Separable.EndpointHistoryKernel

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ProperCut (pattern2413 pattern3142)

def Allowed {length : ℕ} (state : Option Bool) (π : Avoider length) : Prop :=
  match state with
  | none => True
  | some sign => ¬HasProperCut sign π.val

abbrev Carrier (state : Option Bool) (length : ℕ) :=
  {π : Avoider length // Allowed state π}

def indecomposableWitness (sign : Bool) (length : ℕ) : Indecomposable sign length := by
  cases sign
  · have avoids : Avoids (Fin.revPerm : Equiv.Perm (Fin length)) := by
      constructor
      · rintro ⟨embedding, order⟩
        have increasing := (order 0 1).mp
          (show pattern2413 (0 : Fin 4) < pattern2413 1 by decide)
        exact lt_asymm increasing
          (Fin.rev_strictAnti (embedding.strictMono (show (0 : Fin 4) < 1 by decide)))
      · rintro ⟨embedding, order⟩
        have increasing := (order 1 2).mp
          (show pattern3142 (1 : Fin 4) < pattern3142 2 by decide)
        exact lt_asymm increasing
          (Fin.rev_strictAnti (embedding.strictMono (show (1 : Fin 4) < 2 by decide)))
    refine ⟨⟨Fin.revPerm, avoids⟩, ?_⟩
    rintro ⟨cut, hpositive, hproper, comparison⟩
    let first : Fin length := ⟨0, by omega⟩
    let last : Fin length := ⟨length - 1, by omega⟩
    have increasing := comparison first last (by dsimp [first]; omega)
      (by dsimp [last]; omega)
    exact lt_asymm increasing (Fin.rev_strictAnti (show first < last by
      change (0 : ℕ) < length - 1; omega))
  · refine ⟨identityAvoider length, ?_⟩
    rintro ⟨cut, hpositive, hproper, comparison⟩
    let first : Fin length := ⟨0, by omega⟩
    let last : Fin length := ⟨length - 1, by omega⟩
    have decreasing := comparison first last (by dsimp [first]; omega)
      (by dsimp [last]; omega)
    exact lt_asymm decreasing (show first < last by change (0 : ℕ) < length - 1; omega)

def carrierWitness (state : Option Bool) (length : ℕ) : Carrier state length := by
  cases state with
  | none => exact ⟨identityAvoider length, trivial⟩
  | some sign => exact indecomposableWitness sign length

inductive EndpointHistory : Option Bool → ℕ → Type where
  | stop (state : Option Bool) (length : ℕ) : EndpointHistory state length
  | emit {state : Option Bool} {left right : ℕ} (sign : Bool)
      (hleft : 0 < left) (hright : 0 < right)
      (compatible : state = none ∨ state = some (!sign))
      (shape : Indecomposable sign left) (tail : EndpointHistory none right) :
      EndpointHistory state (left + right)
  | discard {state : Option Bool} {left right : ℕ} (sign : Bool)
      (hleft : 0 < left) (hright : 0 < right)
      (compatible : state = none ∨ state = some (!sign))
      (shape : Avoider right) (tail : EndpointHistory (some sign) left) :
      EndpointHistory state (left + right)

namespace EndpointHistory

def remaining {state length} : EndpointHistory state length → ℕ
  | .stop _ length => length
  | .emit _ _ _ _ _ tail => tail.remaining
  | .discard _ _ _ _ _ tail => tail.remaining

def remainingState {state length} : EndpointHistory state length → Option Bool
  | .stop state _ => state
  | .emit _ _ _ _ _ tail => tail.remainingState
  | .discard _ _ _ _ _ tail => tail.remainingState

abbrev Leaf {state length} (history : EndpointHistory state length) :=
  Carrier history.remainingState history.remaining

def assemble {state length} (history : EndpointHistory state length) :
    history.Leaf → Avoider length :=
  match history with
  | .stop _ _ => fun sample => sample.val
  | .emit sign _ _ _ shape tail => fun sample =>
      ⟨blockSum sign shape.val.val (tail.assemble sample).val,
        (avoids_block_sum_iff sign _ _).mpr ⟨shape.val.property, (tail.assemble sample).property⟩⟩
  | .discard sign _ _ _ shape tail => fun sample =>
      ⟨blockSum sign (tail.assemble sample).val shape.val,
        (avoids_block_sum_iff sign _ _).mpr ⟨(tail.assemble sample).property, shape.property⟩⟩

def Trace {state length} : (history : EndpointHistory state length) → history.Leaf → Prop
  | .stop _ _, _ => True
  | .emit (left := left) sign _ _ _ shape tail, sample =>
      MinimumCut sign (blockSum sign shape.val.val (tail.assemble sample).val) left ∧
        tail.Trace sample
  | .discard (left := left) sign _ _ _ shape tail, sample =>
      MinimumCut sign (blockSum sign (tail.assemble sample).val shape.val) left ∧
        tail.Trace sample

def Event {state length} (history : EndpointHistory state length) (π : Avoider length) : Prop :=
  ∃ sample : history.Leaf, history.assemble sample = π

def EventFor {state length} (history : EndpointHistory state length)
    (terminalEvent : history.Leaf → Prop) (π : Avoider length) : Prop :=
  ∃ sample : history.Leaf, terminalEvent sample ∧ history.assemble sample = π

noncomputable def weight {state length} : EndpointHistory state length → ℝ
  | .stop _ _ => 1
  | .emit (state := state) (left := left) (right := right) _ _ _ _ _ tail =>
      ((Nat.card (Carrier none right) : ℝ) / Nat.card (Carrier state (left + right))) * tail.weight
  | .discard (state := state) (left := left) (right := right) sign _ _ _ _ tail =>
      ((Nat.card (Carrier (some sign) left) : ℝ) /
        Nat.card (Carrier state (left + right))) * tail.weight

def emitted {state length} : EndpointHistory state length → ℕ
  | .stop _ _ => 0
  | .emit (left := left) _ _ _ _ _ tail => left + tail.emitted
  | .discard _ _ _ _ _ tail => tail.emitted

def steps {state length} : EndpointHistory state length → ℕ
  | .stop _ _ => 0
  | .emit _ _ _ _ _ tail => 1 + tail.steps
  | .discard _ _ _ _ _ tail => 1 + tail.steps

def removed {state length} : EndpointHistory state length → ℕ
  | .stop _ _ => 0
  | .emit (left := left) _ _ _ _ _ tail => left + tail.removed
  | .discard (right := right) _ _ _ _ _ tail => right + tail.removed

def Capped {state length} (cap : ℕ) : EndpointHistory state length → Prop
  | .stop _ _ => True
  | .emit (left := left) _ _ _ _ _ tail => left ≤ cap ∧ tail.Capped cap
  | .discard (right := right) _ _ _ _ _ tail => right ≤ cap ∧ tail.Capped cap

def label (alphabet value : ℕ) : Option (Fin alphabet) :=
  if bounded : value < alphabet then some ⟨value, bounded⟩ else none

def word {state length} (history : EndpointHistory state length) (alphabet low : ℕ) :
    List (Option (Fin alphabet)) :=
  match history with
  | .stop _ _ => []
  | .emit (left := left) sign _ _ _ shape tail =>
      (if sign then List.replicate left none
        else List.ofFn (fun position => label alphabet (low + (shape.val.val position).val))) ++
        tail.word alphabet (low + if sign then 0 else left)
  | .discard (right := right) sign _ _ _ _ tail =>
      tail.word alphabet (low + if sign then right else 0)

def literal {length} (π : Avoider length) (alphabet low : ℕ) : List (Option (Fin alphabet)) :=
  List.ofFn (fun position => label alphabet (low + (π.val position).val))

def AbsoluteNoFixed {length} (positions : ℕ) (π : Avoider length) : Prop :=
  ∀ position : Fin length, position.val < positions → π.val position ≠ position

def NoFixedWord (positions : ℕ) (record : List (Option (Fin positions))) : Prop :=
  ∀ position : Fin positions, record[position.val]? ≠ some (some position)

end EndpointHistory

open Classical in
theorem endpoint_history_count_kernel {state : Option Bool} {length : ℕ}
    (history : EndpointHistory state length) :
    (∀ sample : history.Leaf,
      Allowed state (history.assemble sample) ∧ history.Trace sample) ∧
    Function.Injective history.assemble ∧
    Nat.card {π : Avoider length // history.Event π} = Nat.card history.Leaf ∧
    actualMass length history.Event / actualMass length (Allowed state) = history.weight ∧
    history.emitted + history.remaining ≤ length ∧
    history.removed + history.remaining = length ∧
    (∀ cap, history.Capped cap → history.removed ≤ history.steps * cap) ∧
    (∀ terminalEvent : history.Leaf → Prop,
      Nat.card {π : Avoider length // history.EventFor terminalEvent π} =
        Nat.card {sample : history.Leaf // terminalEvent sample} ∧
      actualMass length (history.EventFor terminalEvent) / actualMass length history.Event =
        (Nat.card {sample : history.Leaf // terminalEvent sample} : ℝ) /
          Nat.card history.Leaf) ∧
    (∀ sign, 2 ≤ length → ∀ π : Avoider length,
      Allowed (some (!sign)) π ↔ HasProperCut sign π.val) := by
  classical
  have incompatible {size : ℕ} (sign : Bool) (π : Equiv.Perm (Fin size)) :
      HasProperCut sign π → ¬HasProperCut (!sign) π := by
    rintro ⟨firstCut, hfirst, hfirstBound, firstComparison⟩
      ⟨lastCut, hlast, hlastBound, lastComparison⟩
    let first : Fin size := ⟨0, by omega⟩
    let last : Fin size := ⟨size - 1, by omega⟩
    have firstOrder := firstComparison first last (by dsimp [first]; omega)
      (by dsimp [last]; omega)
    have lastOrder := lastComparison first last (by dsimp [first]; omega)
      (by dsimp [last]; omega)
    cases sign <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at firstOrder lastOrder <;> exact lt_asymm firstOrder lastOrder
  have structural : ∀ {root size} (path : EndpointHistory root size),
      (∀ sample : path.Leaf, Allowed root (path.assemble sample) ∧ path.Trace sample) ∧
      Function.Injective path.assemble ∧ path.emitted + path.remaining ≤ size ∧
      path.removed + path.remaining = size ∧
      (∀ cap, path.Capped cap → path.removed ≤ path.steps * cap) := by
    intro root size path
    induction path with
    | stop root size =>
      exact ⟨fun sample => ⟨sample.property, trivial⟩, Subtype.val_injective,
        by simp [EndpointHistory.emitted, EndpointHistory.remaining],
        by simp [EndpointHistory.removed, EndpointHistory.remaining],
        by simp [EndpointHistory.removed, EndpointHistory.steps]⟩
    | @emit root left right sign hleft hright compatible shape tail induction =>
      obtain ⟨equivalence, reconstruction, _, _, _⟩ :=
        minimum_cut_cartesian_kernel sign left right hleft hright
      have minimal (sample : tail.Leaf) :
          MinimumCut sign (blockSum sign shape.val.val (tail.assemble sample).val) left := by
        have certificate := (equivalence (shape, tail.assemble sample)).property
        rw [reconstruction] at certificate
        exact certificate
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro sample
        refine ⟨?_, minimal sample, (induction.1 sample).2⟩
        rcases compatible with rfl | rfl
        · trivial
        · exact incompatible sign _ ⟨left, hleft, by omega, (minimal sample).1⟩
      · intro first last equality
        have fiberEq : equivalence (shape, tail.assemble first) =
            equivalence (shape, tail.assemble last) := by
          apply Subtype.ext
          apply Subtype.ext
          rw [reconstruction, reconstruction]
          exact congrArg Subtype.val equality
        exact induction.2.1 (congrArg Prod.snd (equivalence.injective fiberEq))
      · dsimp [EndpointHistory.emitted, EndpointHistory.remaining]
        have := induction.2.2.1
        omega
      · dsimp [EndpointHistory.removed, EndpointHistory.remaining]
        have := induction.2.2.2.1
        omega
      · intro cap hcap
        obtain ⟨hsmall, htail⟩ := hcap
        have bound := induction.2.2.2.2 cap htail
        dsimp [EndpointHistory.removed, EndpointHistory.steps]
        rw [Nat.add_mul, one_mul]
        omega
    | @discard root left right sign hleft hright compatible shape tail induction =>
      obtain ⟨equivalence, reconstruction, _, _, _⟩ :=
        minimum_cut_cartesian_kernel sign left right hleft hright
      let remainingFactor (sample : tail.Leaf) : Indecomposable sign left :=
        ⟨tail.assemble sample, (induction.1 sample).1⟩
      have minimal (sample : tail.Leaf) :
          MinimumCut sign (blockSum sign (tail.assemble sample).val shape.val) left := by
        have certificate := (equivalence (remainingFactor sample, shape)).property
        rw [reconstruction] at certificate
        exact certificate
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro sample
        refine ⟨?_, minimal sample, (induction.1 sample).2⟩
        rcases compatible with rfl | rfl
        · trivial
        · exact incompatible sign _ ⟨left, hleft, by omega, (minimal sample).1⟩
      · intro first last equality
        have fiberEq : equivalence (remainingFactor first, shape) =
            equivalence (remainingFactor last, shape) := by
          apply Subtype.ext
          apply Subtype.ext
          rw [reconstruction, reconstruction]
          exact congrArg Subtype.val equality
        have factorEq := congrArg Prod.fst (equivalence.injective fiberEq)
        exact induction.2.1 (congrArg Subtype.val factorEq)
      · dsimp [EndpointHistory.emitted, EndpointHistory.remaining]
        have := induction.2.2.1
        omega
      · dsimp [EndpointHistory.removed, EndpointHistory.remaining]
        have := induction.2.2.2.1
        omega
      · intro cap hcap
        obtain ⟨hsmall, htail⟩ := hcap
        have bound := induction.2.2.2.2 cap htail
        dsimp [EndpointHistory.removed, EndpointHistory.steps]
        rw [Nat.add_mul, one_mul]
        omega
  have data := structural history
  have counts : Nat.card {π : Avoider length // history.Event π} = Nat.card history.Leaf := by
    let mapping : history.Leaf → {π : Avoider length // history.Event π} :=
      fun sample => ⟨history.assemble sample, sample, rfl⟩
    have bijective : Function.Bijective mapping := by
      constructor
      · intro first last equality
        exact data.2.1 (congrArg Subtype.val equality)
      · rintro ⟨π, sample, equality⟩
        exact ⟨sample, Subtype.ext equality⟩
    exact (Nat.card_congr (Equiv.ofBijective mapping bijective)).symm
  have mass {size : ℕ} (event : Avoider size → Prop) : actualMass size event =
      (Nat.card {π : Avoider size // event π} : ℝ) / Nat.card (Avoider size) := by
    let : Nonempty (Avoider size) := ⟨identityAvoider size⟩
    change ((uniformPmf (Avoider size)).toOuterMeasure {π | event π}).toReal = _
    rw [uniformPmf_toOuterMeasure_apply]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight
      (fun π : Avoider size => show (π ∈ {π | event π}) ↔ event π from Iff.rfl))]
  have telescope : ∀ {root size} (path : EndpointHistory root size),
      (Nat.card path.Leaf : ℝ) / Nat.card (Carrier root size) = path.weight := by
    intro root size path
    induction path with
    | stop root size =>
      let : Nonempty (Carrier root size) := ⟨carrierWitness root size⟩
      have positive : (Nat.card (Carrier root size) : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.card_pos (α := Carrier root size)).ne'
      simp [EndpointHistory.Leaf, EndpointHistory.remaining,
        EndpointHistory.remainingState, EndpointHistory.weight]
    | @emit root left right sign hleft hright compatible shape tail induction =>
      let : Nonempty (Carrier none right) := ⟨carrierWitness none right⟩
      have positive : (Nat.card (Carrier none right) : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.card_pos (α := Carrier none right)).ne'
      dsimp [EndpointHistory.weight, EndpointHistory.Leaf, EndpointHistory.remaining,
        EndpointHistory.remainingState]
      rw [← induction]
      field_simp
    | @discard root left right sign hleft hright compatible shape tail induction =>
      let : Nonempty (Carrier (some sign) left) := ⟨carrierWitness (some sign) left⟩
      have positive : (Nat.card (Carrier (some sign) left) : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.card_pos (α := Carrier (some sign) left)).ne'
      dsimp [EndpointHistory.weight, EndpointHistory.Leaf, EndpointHistory.remaining,
        EndpointHistory.remainingState]
      rw [← induction]
      field_simp
  refine ⟨data.1, data.2.1, counts, ?_, data.2.2.1, data.2.2.2.1,
    data.2.2.2.2, ?_, ?_⟩
  · rw [mass, mass, counts]
    let : Nonempty (Avoider length) := ⟨identityAvoider length⟩
    have positive : (Nat.card (Avoider length) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α := Avoider length)).ne'
    rw [div_div_div_cancel_right₀ positive]
    exact telescope history
  · intro terminalEvent
    let mapping : {sample : history.Leaf // terminalEvent sample} →
        {π : Avoider length // history.EventFor terminalEvent π} :=
      fun sample => ⟨history.assemble sample.val, sample.val, sample.property, rfl⟩
    have bijective : Function.Bijective mapping := by
      constructor
      · intro first last equality
        exact Subtype.ext (data.2.1 (congrArg Subtype.val equality))
      · rintro ⟨π, sample, hsample, equality⟩
        exact ⟨⟨sample, hsample⟩, Subtype.ext equality⟩
    have restrictedCount := (Nat.card_congr (Equiv.ofBijective mapping bijective)).symm
    refine ⟨restrictedCount, ?_⟩
    rw [mass, mass, counts, restrictedCount]
    let : Nonempty (Avoider length) := ⟨identityAvoider length⟩
    have positive : (Nat.card (Avoider length) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α := Avoider length)).ne'
    rw [div_div_div_cancel_right₀ positive]
  · intro sign hlength π
    constructor
    · intro absent
      obtain ⟨cut, hpositive, hproper, comparison⟩ :=
        D5.S1.Words.Patterns.Separable.ProperCut.avoidance_proper_cut hlength
          π.val π.property.1 π.property.2
      cases sign <;> rcases comparison with direct | skew
      · exact ⟨cut, by omega, hproper, direct⟩
      · exact (absent ⟨cut, by omega, hproper, skew⟩).elim
      · exact (absent ⟨cut, by omega, hproper, direct⟩).elim
      · exact ⟨cut, by omega, hproper, skew⟩
    · exact incompatible sign π.val

open Classical in
theorem endpoint_history_literal_cylinder {state : Option Bool} {length : ℕ}
    (history : EndpointHistory state length) :
    (∀ alphabet low (sample : history.Leaf), alphabet < history.remaining →
      (EndpointHistory.literal (history.assemble sample) alphabet low).take history.emitted =
        history.word alphabet low) ∧
    (∀ alphabet positions, alphabet < history.remaining → positions ≤ history.emitted →
      ∀ test : List (Option (Fin alphabet)) → Prop,
        actualMass length (fun π => history.Event π ∧
          test ((EndpointHistory.literal π alphabet 0).take positions)) =
          if test ((history.word alphabet 0).take positions)
          then actualMass length history.Event else 0) ∧
    (∀ alphabet horizon cap, history.steps ≤ horizon → history.Capped cap →
      horizon * cap + alphabet < length →
      ∀ low (sample : history.Leaf),
        (EndpointHistory.literal (history.assemble sample) alphabet low).take history.emitted =
          history.word alphabet low) ∧
    (∀ positions, positions < history.remaining → positions ≤ history.emitted →
      actualMass length (fun π => history.Event π ∧ EndpointHistory.AbsoluteNoFixed positions π) =
        if EndpointHistory.NoFixedWord positions ((history.word positions 0).take positions)
        then actualMass length history.Event else 0) := by
  classical
  have leftval {left right : ℕ} (sign : Bool) (α : Equiv.Perm (Fin left))
      (β : Equiv.Perm (Fin right)) (position : Fin left) :
      (blockSum sign α β (Fin.castAdd right position)).val =
        (if sign then right else 0) + (α position).val := by
    cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
  have rightval {left right : ℕ} (sign : Bool) (α : Equiv.Perm (Fin left))
      (β : Equiv.Perm (Fin right)) (position : Fin right) :
      (blockSum sign α β (Fin.natAdd left position)).val =
        (if sign then 0 else left) + (β position).val := by
    cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
  have splitList {left right : ℕ} (sign : Bool) (α : Avoider left) (β : Avoider right)
      (alphabet low : ℕ) :
      EndpointHistory.literal
          ⟨blockSum sign α.val β.val,
            (avoids_block_sum_iff sign _ _).mpr ⟨α.property, β.property⟩⟩ alphabet low =
        EndpointHistory.literal α alphabet (low + if sign then right else 0) ++
          EndpointHistory.literal β alphabet (low + if sign then 0 else left) := by
    unfold EndpointHistory.literal
    rw [List.ofFn_add]
    have leftCast (position : Fin left) :
        position.castLE (Nat.le_add_right left right) = Fin.castAdd right position := Fin.ext rfl
    simp_rw [leftCast, leftval, rightval, Nat.add_assoc]
  have transport : ∀ {root size} (path : EndpointHistory root size),
      ∀ alphabet low (sample : path.Leaf), alphabet < path.remaining →
        (EndpointHistory.literal (path.assemble sample) alphabet low).take path.emitted =
          path.word alphabet low := by
    intro root size path
    induction path with
    | stop root size =>
      intro alphabet low sample hremaining
      simp [EndpointHistory.emitted, EndpointHistory.word]
    | @emit root left right sign hleft hright compatible shape tail induction =>
      intro alphabet low sample hremaining
      change tail.Leaf at sample
      change alphabet < tail.remaining at hremaining
      have bounds := (endpoint_history_count_kernel tail).2.2.2.2.1
      have high (position : Fin left) :
          EndpointHistory.label alphabet (low + right + (shape.val.val position).val) = none := by
        apply dif_neg
        omega
      change (EndpointHistory.literal
        ⟨blockSum sign shape.val.val (tail.assemble sample).val, _⟩ alphabet low).take
          (left + tail.emitted) = _
      rw [splitList, List.take_append]
      have firstLength : (EndpointHistory.literal shape.val alphabet
          (low + if sign then right else 0)).length = left := by
        simp [EndpointHistory.literal]
      rw [firstLength, Nat.add_sub_cancel_left,
        List.take_of_length_le (by rw [firstLength]; omega),
        induction alphabet _ sample hremaining]
      cases sign
      · simp [EndpointHistory.word, EndpointHistory.literal]
      · simp only [EndpointHistory.word, ↓reduceIte, Nat.add_zero]
        unfold EndpointHistory.literal
        simp_rw [high]
        rw [List.ofFn_const]
    | @discard root left right sign hleft hright compatible shape tail induction =>
      intro alphabet low sample hremaining
      change tail.Leaf at sample
      change alphabet < tail.remaining at hremaining
      have bounds := (endpoint_history_count_kernel tail).2.2.2.2.1
      change (EndpointHistory.literal
        ⟨blockSum sign (tail.assemble sample).val shape.val, _⟩ alphabet low).take
          tail.emitted = _
      rw [splitList, List.take_append_of_le_length (by
        simp only [EndpointHistory.literal, List.length_ofFn]; omega)]
      exact induction alphabet _ sample hremaining
  have cylinders : ∀ alphabet positions, alphabet < history.remaining →
      positions ≤ history.emitted → ∀ test : List (Option (Fin alphabet)) → Prop,
        actualMass length (fun π => history.Event π ∧
          test ((EndpointHistory.literal π alphabet 0).take positions)) =
          if test ((history.word alphabet 0).take positions)
          then actualMass length history.Event else 0 := by
    intro alphabet positions hremaining hemitted test
    have constantWord (π : Avoider length) (hevent : history.Event π) :
        (EndpointHistory.literal π alphabet 0).take positions =
          (history.word alphabet 0).take positions := by
      obtain ⟨sample, rfl⟩ := hevent
      have agreement := congrArg (List.take positions)
        (transport history alphabet 0 sample hremaining)
      simpa only [List.take_take, Nat.min_eq_left hemitted] using agreement
    by_cases htest : test ((history.word alphabet 0).take positions)
    · rw [if_pos htest]
      congr 1
      funext π
      apply propext
      constructor
      · exact And.left
      · intro hevent
        exact ⟨hevent, by rw [constantWord π hevent]; exact htest⟩
    · rw [if_neg htest]
      have emptyEvent : (fun π : Avoider length => history.Event π ∧
          test ((EndpointHistory.literal π alphabet 0).take positions)) = fun _ => False := by
        funext π
        apply propext
        constructor
        · rintro ⟨hevent, htestActual⟩
          rw [constantWord π hevent] at htestActual
          exact htest htestActual
        · exact False.elim
      rw [emptyEvent]
      unfold actualMass
      simp
  refine ⟨transport history, cylinders, ?_, ?_⟩
  · intro alphabet horizon cap hsteps hcap hlength low sample
    have counts := endpoint_history_count_kernel history
    have removed := counts.2.2.2.2.2.2.1 cap hcap
    have lengthEq := counts.2.2.2.2.2.1
    have scaled : history.steps * cap ≤ horizon * cap := Nat.mul_le_mul_right cap hsteps
    exact transport history alphabet low sample (by omega)
  · intro positions hremaining hemitted
    have sourceBound := (endpoint_history_count_kernel history).2.2.2.2.1
    have hpositions : positions ≤ length := by omega
    have labelEq (value : ℕ) (position : Fin positions) :
        EndpointHistory.label positions value = some position ↔ value = position.val := by
      unfold EndpointHistory.label
      split_ifs with bounded
      · simp [Fin.ext_iff]
      · simp only [false_iff]
        intro equality
        apply bounded
        rw [equality]
        exact position.isLt
    have dictionary (π : Avoider length) : EndpointHistory.AbsoluteNoFixed positions π ↔
        EndpointHistory.NoFixedWord positions
          ((EndpointHistory.literal π positions 0).take positions) := by
      have read (position : Fin positions) :
          ((EndpointHistory.literal π positions 0).take positions)[position.val]? =
            some (EndpointHistory.label positions
              (π.val ⟨position.val, by omega⟩).val) := by
        have inLength : position.val < length := by omega
        simp [EndpointHistory.literal, position.isLt, inLength]
      constructor
      · intro noFixed position equality
        have encoded := Option.some.inj ((read position).symm.trans equality)
        exact noFixed ⟨position.val, by omega⟩ position.isLt (Fin.ext ((labelEq _ _).mp encoded))
      · intro wordFree position hposition equality
        let index : Fin positions := ⟨position.val, hposition⟩
        apply wordFree index
        rw [read index]
        apply congrArg some
        apply (labelEq _ index).mpr
        have indexEq : (⟨index.val, by omega⟩ : Fin length) = position := Fin.ext rfl
        rw [indexEq, equality]
    have eventEq :
        (fun π : Avoider length => history.Event π ∧ EndpointHistory.AbsoluteNoFixed positions π) =
          (fun π => history.Event π ∧ EndpointHistory.NoFixedWord positions
            ((EndpointHistory.literal π positions 0).take positions)) := by
      funext π
      apply propext
      exact and_congr_right (fun _ => dictionary π)
    rw [eventEq]
    exact cylinders positions positions hremaining hemitted (EndpointHistory.NoFixedWord positions)

#print axioms endpoint_history_count_kernel
#print axioms endpoint_history_literal_cylinder

end D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/CappedExploration.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/CappedExploration
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/CappedExploration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual capped exploration gives disjoint restricted history fibers. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open D5.S0.Diagonal.Probability.EquivariantEscape
  (uniformPmf uniformPmf_toOuterMeasure_apply)

/-!
The algorithm acts on actual avoiding permutations and recovers actual factors.
All parameters are arbitrary natural numbers, including zero. A selected history
fiber is restricted by the deterministic classifier; no full-leaf count is
assigned to a restricted fiber. These are unbounded symbolic constructions.
-/

namespace D5.S1.Words.Patterns.Separable.CappedExploration

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel

structure Recovered {state n} (π : Carrier state n) where
  sign : Bool
  left : ℕ
  right : ℕ
  left_pos : 0 < left
  right_pos : 0 < right
  sum_eq : left + right = n
  compatible : state = none ∨ state = some (!sign)
  first : Indecomposable sign left
  last : Avoider right
  reconstruct : sum_eq ▸ (⟨blockSum sign first.val.val last.val,
    (avoids_block_sum_iff sign _ _).mpr ⟨first.val.property, last.property⟩⟩ :
      Avoider (left + right)) = π.val
  minimum : MinimumCut sign π.val.val left
  unique : ∀ other cut, 0 < cut → cut < n → MinimumCut other π.val.val cut →
    other = sign ∧ cut = left
  factor_unique : ∀ (α : Indecomposable sign left) (β : Avoider right),
    blockSum sign α.val.val β.val = blockSum sign first.val.val last.val →
      α = first ∧ β = last

noncomputable def recover {state n} (π : Carrier state n) (hn : 2 ≤ n) :
    Recovered π := by
  classical
  apply Classical.choice
  have incompatible (sign : Bool) (available : HasProperCut sign π.val.val) :
      ¬HasProperCut (!sign) π.val.val :=
    ((endpoint_history_count_kernel (.stop none n)).2.2.2.2.2.2.2.2
      sign hn π.val).mpr available
  have existsCut : ∃ sign, HasProperCut sign π.val.val := by
    obtain ⟨cut, hp, hb, hcut⟩ :=
      D5.S1.Words.Patterns.Separable.ProperCut.avoidance_proper_cut hn π.val.val
        π.val.property.1 π.val.property.2
    rcases hcut with direct | skew
    · exact ⟨false, cut, by omega, hb, direct⟩
    · exact ⟨true, cut, by omega, hb, skew⟩
  let sign := Classical.choose existsCut
  have hasCut := Classical.choose_spec existsCut
  let left := Nat.find hasCut
  have cutSpec := Nat.find_spec hasCut
  have hleft : 0 < left := cutSpec.1
  have hproper : left < n := cutSpec.2.1
  have minimal : MinimumCut sign π.val.val left := by
    refine ⟨cutSpec.2.2, ?_⟩
    intro smaller hp hb hc
    exact Nat.find_min hasCut hb ⟨hp, by omega, hc⟩
  have compatible : state = none ∨ state = some (!sign) := by
    cases state with
    | none => exact Or.inl rfl
    | some blocked =>
      right
      have different : blocked ≠ sign := by
        intro equality
        exact π.property ((congrArg (fun other => HasProperCut other π.val.val)
          equality).mpr hasCut)
      exact congrArg some (Bool.eq_not_of_ne different)
  let right := n - left
  have hright : 0 < right := by dsimp [right]; omega
  have equality : left + right = n := by dsimp [right]; omega
  let parent : Avoider (left + right) := equality.symm ▸ π.val
  have parentMinimum : MinimumCut sign parent.val left := by
    have transport : ∀ {size} (eq : size = n),
        MinimumCut sign (eq.symm ▸ π.val).val left := by
      intro size eq
      cases eq
      exact minimal
    exact transport equality
  obtain ⟨equivalence, reconstruction, _⟩ :=
    minimum_cut_cartesian_kernel sign left right hleft hright
  let factors := equivalence.symm ⟨parent, parentMinimum⟩
  have assembled : (⟨blockSum sign factors.1.val.val factors.2.val,
      (avoids_block_sum_iff sign _ _).mpr
        ⟨factors.1.val.property, factors.2.property⟩⟩ : Avoider (left + right)) = parent := by
    apply Subtype.ext
    change blockSum sign factors.1.val.val factors.2.val = parent.val
    have certificate : equivalence factors = ⟨parent, parentMinimum⟩ :=
      equivalence.apply_symm_apply _
    exact (reconstruction factors).symm.trans
      (congrArg (fun sample : MinimumFiber sign left right => sample.val.val) certificate)
  constructor
  refine ⟨sign, left, right, hleft, hright, equality, compatible,
    factors.1, factors.2, ?_, minimal, ?_, ?_⟩
  · rw [assembled]
    have cancel : ∀ {size} (eq : size = n),
        eq ▸ (eq.symm ▸ π.val : Avoider size) = π.val := by
      intro size eq
      cases eq
      rfl
    exact cancel equality
  · intro other cut hp hb hm
    have same : other = sign := by
      by_contra different
      have opposite : other = !sign := Bool.eq_not_of_ne different
      exact incompatible sign hasCut (opposite ▸ ⟨cut, hp, hb, hm.1⟩)
    refine ⟨same, ?_⟩
    subst other
    have notSmaller : ¬cut < left := fun hl => minimal.2 cut hp hl hm.1
    have notLarger : ¬left < cut := fun hl => hm.2 left hleft hl minimal.1
    omega
  · intro α β equality
    have same : equivalence (α, β) = equivalence factors := by
      apply Subtype.ext
      apply Subtype.ext
      rw [reconstruction, reconstruction]
      exact equality
    have factorEq := equivalence.injective same
    exact ⟨congrArg Prod.fst factorEq, congrArg Prod.snd factorEq⟩

inductive StopKind where
  | good | short | small | exhausted | cap
  deriving DecidableEq

def StopLaw {state n} (m B H K : ℕ) (history : EndpointHistory state n)
    (sample : history.Leaf) : StopKind → Prop
  | .good => m ≤ history.emitted ∧ B < history.remaining
  | .short => m ≤ history.emitted ∧ history.remaining ≤ B
  | .small => history.emitted < m ∧ history.remaining < 2
  | .exhausted => history.emitted < m ∧ history.steps = H
  | .cap => history.emitted < m ∧
      ∃ sign left right, 0 < left ∧ 0 < right ∧
        history.remaining = left + right ∧ K < left ∧ K < right ∧
        MinimumCut sign sample.val.val left

structure Run {state n} (π : Carrier state n) (m B H K : ℕ) where
  history : EndpointHistory state n
  sample : history.Leaf
  reconstruct : history.assemble sample = π.val
  kind : StopKind
  steps_bound : history.steps ≤ H
  capped : history.Capped K
  stop_law : StopLaw m B H K history sample kind

noncomputable def explore {state n} (m B K : ℕ) :
    (H : ℕ) → (π : Carrier state n) → Run π m B H K := by
  classical
  intro H
  induction H generalizing state n m with
  | zero =>
    intro π
    let history := EndpointHistory.stop state n
    refine ⟨history, π, rfl, ?_, by simp [history, EndpointHistory.steps], trivial, ?_⟩
    · exact if m = 0 then (if B < n then .good else .short)
      else if n < 2 then .small else .exhausted
    · split_ifs with hm hb hn
      · simp [StopLaw, history, EndpointHistory.emitted, EndpointHistory.remaining, hm, hb]
      · simp [StopLaw, history, EndpointHistory.emitted, EndpointHistory.remaining, hm]
        omega
      · simp [StopLaw, history, EndpointHistory.emitted, EndpointHistory.remaining]
        omega
      · simp [StopLaw, history, EndpointHistory.emitted, EndpointHistory.steps]
        omega
  | succ H induction =>
    intro π
    by_cases hm : m = 0
    · let history := EndpointHistory.stop state n
      refine ⟨history, π, rfl, if B < n then .good else .short,
        by simp [history, EndpointHistory.steps], trivial, ?_⟩
      split_ifs with hb <;> simp [StopLaw, history, EndpointHistory.emitted,
        EndpointHistory.remaining, hm] <;> omega
    by_cases hn : n < 2
    · exact ⟨.stop state n, π, rfl, .small, by simp [EndpointHistory.steps], trivial,
        by simp [StopLaw, EndpointHistory.emitted, EndpointHistory.remaining]; omega⟩
    obtain ⟨sign, left, right, hl, hr, equality, compatible, first, last,
      reconstructed, minimal, unique, factorUnique⟩ := recover π (by omega)
    subst n
    by_cases hleft : left ≤ K
    · let child := induction (state := none) (n := right) (m := m - left) ⟨last, trivial⟩
      let history := EndpointHistory.emit sign hl hr compatible first child.history
      refine ⟨history, child.sample, ?_, child.kind, ?_, ⟨hleft, child.capped⟩, ?_⟩
      · apply Subtype.ext
        change blockSum sign first.val.val (child.history.assemble child.sample).val = π.val.val
        rw [child.reconstruct]
        exact congrArg Subtype.val reconstructed
      · dsimp [history, EndpointHistory.steps]
        have := child.steps_bound
        omega
      · have law := child.stop_law
        cases hk : child.kind <;> simp only [hk, StopLaw] at law ⊢ <;>
          dsimp [history, EndpointHistory.emitted, EndpointHistory.remaining,
            EndpointHistory.steps] at *
        · omega
        · omega
        · omega
        · omega
        · obtain ⟨notEnough, s, a, b, ha, hb, hab, hka, hkb, rest⟩ := law
          exact ⟨by omega, s, a, b, ha, hb, hab, hka, hkb, rest⟩
    by_cases hright : right ≤ K
    · let child := induction (state := some sign) (n := left) (m := m) first
      let history := EndpointHistory.discard sign hl hr compatible last child.history
      refine ⟨history, child.sample, ?_, child.kind, ?_, ⟨hright, child.capped⟩, ?_⟩
      · apply Subtype.ext
        change blockSum sign (child.history.assemble child.sample).val last.val = π.val.val
        rw [child.reconstruct]
        exact congrArg Subtype.val reconstructed
      · dsimp [history, EndpointHistory.steps]
        have := child.steps_bound
        omega
      · have law := child.stop_law
        cases hk : child.kind <;> simp only [hk, StopLaw] at law ⊢ <;>
          dsimp [history, EndpointHistory.emitted, EndpointHistory.remaining,
            EndpointHistory.steps] at *
        · exact law
        · exact law
        · exact law
        · omega
        · exact law
    · exact ⟨.stop state (left + right), π, rfl, .cap,
        by simp [EndpointHistory.steps], trivial,
        ⟨by simp [EndpointHistory.emitted]; omega, sign, left, right, hl, hr,
          rfl, by omega, by omega, minimal⟩⟩

abbrev Outcome (state : Option Bool) (n : ℕ) := EndpointHistory state n × StopKind

noncomputable def classify {state n} (m B H K : ℕ) (π : Carrier state n) : Outcome state n :=
  ((explore m B K H π).history, (explore m B K H π).kind)

noncomputable def catalog {state n} (m B H K : ℕ) : Finset (Outcome state n) := by
  classical
  exact Finset.univ.image (classify (state := state) (n := n) m B H K)

def Fiber {state n} (m B H K : ℕ) (outcome : Outcome state n) (π : Avoider n) : Prop :=
  ∃ allowed : Allowed state π, classify m B H K ⟨π, allowed⟩ = outcome

def SelectedLeaf {state n} (m B H K : ℕ) (outcome : Outcome state n)
    (sample : outcome.1.Leaf) : Prop :=
  Fiber m B H K outcome (outcome.1.assemble sample)

def Exclusive {state n} (K : ℕ) : EndpointHistory state n → Prop
  | .stop _ _ => True
  | .emit (left := left) (right := right) _ _ _ _ _ tail =>
      2 * K < left + right ∧ ¬(left ≤ K ∧ right ≤ K) ∧ Exclusive K tail
  | .discard (left := left) (right := right) _ _ _ _ _ tail =>
      2 * K < left + right ∧ ¬(left ≤ K ∧ right ≤ K) ∧ Exclusive K tail

open Classical in
noncomputable def CylinderMass {state n} (m B H K : ℕ)
    (test : List (Option (Fin B)) → Prop) (outcome : Outcome state n) : ℝ :=
  if outcome.2 = .good then
    if test ((outcome.1.word B 0).take m) then actualMass n (Fiber m B H K outcome) else 0
  else actualMass n (fun π => Fiber m B H K outcome π ∧
    test ((EndpointHistory.literal π B 0).take m))

open Classical in
noncomputable def NoFixedMass {state n} (m H K : ℕ) (outcome : Outcome state n) : ℝ :=
  if outcome.2 = .good then
    if EndpointHistory.NoFixedWord m ((outcome.1.word m 0).take m)
      then actualMass n (Fiber m m H K outcome) else 0
  else actualMass n (fun π => Fiber m m H K outcome π ∧ EndpointHistory.AbsoluteNoFixed m π)

open Classical in
theorem actual_capped_partition (state : Option Bool) (n m B H K : ℕ) :
    (∀ π : Carrier state n,
      (explore m B K H π).history.Trace (explore m B K H π).sample ∧
      (explore m B K H π).history.removed ≤ H * K ∧
      (explore m B K H π).history.removed + (explore m B K H π).history.remaining = n) ∧
    (∀ π : Avoider n, Allowed state π ↔
      ∃! outcome : Outcome state n,
        outcome ∈ catalog m B H K ∧ Fiber m B H K outcome π) ∧
    (∀ outcome : Outcome state n,
      Nat.card {π : Avoider n // Fiber m B H K outcome π} =
        Nat.card {sample : outcome.1.Leaf // SelectedLeaf m B H K outcome sample} ∧
      actualMass n (Fiber m B H K outcome) =
        (Nat.card {sample : outcome.1.Leaf // SelectedLeaf m B H K outcome sample} : ℝ) /
          Nat.card (Avoider n) ∧
      Nat.card {π : Avoider n // Fiber m B H K outcome π} ≤ Nat.card outcome.1.Leaf ∧
      actualMass n (Fiber m B H K outcome) / actualMass n (Allowed state) =
        outcome.1.weight *
          (Nat.card {sample : outcome.1.Leaf // SelectedLeaf m B H K outcome sample} : ℝ) /
            Nat.card outcome.1.Leaf) ∧
    (∀ event : Avoider n → Prop,
      Nat.card {π : Avoider n // Allowed state π ∧ event π} =
        ∑ outcome ∈ catalog (state := state) (n := n) m B H K,
          Nat.card {π : Avoider n // Fiber m B H K outcome π ∧ event π} ∧
      actualMass n (fun π => Allowed state π ∧ event π) =
        ∑ outcome ∈ catalog (state := state) (n := n) m B H K,
          actualMass n (fun π => Fiber m B H K outcome π ∧ event π)) ∧
    (∀ test : List (Option (Fin B)) → Prop,
      actualMass n (fun π => Allowed state π ∧
        test ((EndpointHistory.literal π B 0).take m)) =
        ∑ outcome ∈ catalog (state := state) (n := n) m B H K,
          CylinderMass m B H K test outcome) ∧
    (actualMass n (fun π => Allowed state π ∧ EndpointHistory.AbsoluteNoFixed m π) =
      ∑ outcome ∈ catalog (state := state) (n := n) m m H K,
        NoFixedMass m H K outcome) ∧
    (∀ π : Carrier state n, H * K + max (2 * K) (max m B) < n →
      max (2 * K) (max m B) < (explore m B K H π).history.remaining ∧
      (explore m B K H π).kind ≠ .small ∧ (explore m B K H π).kind ≠ .short ∧
      Exclusive K (explore m B K H π).history) := by
  classical
  have mass (event : Avoider n → Prop) : actualMass n event =
      (Nat.card {π : Avoider n // event π} : ℝ) / Nat.card (Avoider n) := by
    let : Nonempty (Avoider n) := ⟨identityAvoider n⟩
    change ((uniformPmf (Avoider n)).toOuterMeasure {π | event π}).toReal = _
    rw [uniformPmf_toOuterMeasure_apply]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
    rfl
  have sourcePositive : (Nat.card (Avoider n) : ℝ) ≠ 0 := by
    let : Nonempty (Avoider n) := ⟨identityAvoider n⟩
    exact_mod_cast (Nat.card_pos (α := Avoider n)).ne'
  have inCatalog (a b : ℕ) (π : Carrier state n) :
      classify a b H K π ∈ catalog a b H K := by
    exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩
  have fiberEvent (a b : ℕ) (outcome : Outcome state n) (π : Avoider n)
      (hf : Fiber a b H K outcome π) : outcome.1.Event π := by
    obtain ⟨allowed, classified⟩ := hf
    have historyEq : (explore a b K H ⟨π, allowed⟩).history = outcome.1 :=
      congrArg Prod.fst classified
    have event : (explore a b K H ⟨π, allowed⟩).history.Event π :=
      ⟨(explore a b K H ⟨π, allowed⟩).sample, (explore a b K H ⟨π, allowed⟩).reconstruct⟩
    rwa [historyEq] at event
  have goodLaw (a b : ℕ) (outcome : Outcome state n)
      (member : outcome ∈ catalog a b H K) (good : outcome.2 = .good) :
      a ≤ outcome.1.emitted ∧ b < outcome.1.remaining := by
    obtain ⟨π, _, equality⟩ := Finset.mem_image.mp member
    have hhistory : (explore a b K H π).history = outcome.1 := congrArg Prod.fst equality
    have hkind : (explore a b K H π).kind = .good := (congrArg Prod.snd equality).trans good
    have law := (explore a b K H π).stop_law
    rw [hkind] at law
    change a ≤ (explore a b K H π).history.emitted ∧
      b < (explore a b K H π).history.remaining at law
    rwa [hhistory] at law
  have partition (a b : ℕ) (π : Avoider n) : Allowed state π ↔
      ∃! outcome : Outcome state n,
        outcome ∈ catalog a b H K ∧ Fiber a b H K outcome π := by
    constructor
    · intro allowed
      refine ⟨classify a b H K ⟨π, allowed⟩,
        ⟨inCatalog a b ⟨π, allowed⟩, allowed, rfl⟩, ?_⟩
      rintro outcome ⟨_, other, equality⟩
      exact equality.symm
    · rintro ⟨_, ⟨_, allowed, _⟩, _⟩
      exact allowed
  have fiberCounts (outcome : Outcome state n) :
      Nat.card {π : Avoider n // Fiber m B H K outcome π} =
        Nat.card {sample : outcome.1.Leaf // SelectedLeaf m B H K outcome sample} := by
    let mapping : {sample : outcome.1.Leaf // SelectedLeaf m B H K outcome sample} →
        {π : Avoider n // Fiber m B H K outcome π} :=
      fun sample => ⟨outcome.1.assemble sample.val, sample.property⟩
    have injective : Function.Injective mapping := by
      intro first last equality
      apply Subtype.ext
      exact (endpoint_history_count_kernel outcome.1).2.1 (congrArg Subtype.val equality)
    have surjective : Function.Surjective mapping := by
      rintro ⟨π, hf⟩
      obtain ⟨sample, equality⟩ := fiberEvent m B outcome π hf
      refine ⟨⟨sample, ?_⟩, Subtype.ext equality⟩
      change Fiber m B H K outcome (outcome.1.assemble sample)
      rw [equality]
      exact hf
    exact (Nat.card_congr (Equiv.ofBijective mapping ⟨injective, surjective⟩)).symm
  have counts (a b : ℕ) (event : Avoider n → Prop) :
      Nat.card {π : Avoider n // Allowed state π ∧ event π} =
        ∑ outcome ∈ catalog (state := state) (n := n) a b H K,
          Nat.card {π : Avoider n // Fiber a b H K outcome π ∧ event π} := by
    let codes := {outcome : Outcome state n // outcome ∈ catalog a b H K}
    let total := Σ outcome : codes,
      {π : Avoider n // Fiber a b H K outcome.val π ∧ event π}
    let mapping : total → {π : Avoider n // Allowed state π ∧ event π} :=
      fun item => ⟨item.2.val, item.2.property.1.choose, item.2.property.2⟩
    have injective : Function.Injective mapping := by
      rintro ⟨first, firstπ⟩ ⟨last, lastπ⟩ equality
      have actualEq : firstπ.val = lastπ.val := congrArg Subtype.val equality
      have codeEq : first = last := by
        apply Subtype.ext
        obtain ⟨allowed, classified⟩ := firstπ.property.1
        obtain ⟨other, otherClassified⟩ := lastπ.property.1
        have same : classify a b H K ⟨firstπ.val, allowed⟩ =
            classify a b H K ⟨lastπ.val, other⟩ :=
          congrArg (classify a b H K) (Subtype.ext actualEq)
        exact classified.symm.trans (same.trans otherClassified)
      cases codeEq
      congr 1
      exact Subtype.ext actualEq
    have surjective : Function.Surjective mapping := by
      rintro ⟨π, allowed, hevent⟩
      exact ⟨⟨⟨classify a b H K ⟨π, allowed⟩, inCatalog a b ⟨π, allowed⟩⟩,
        ⟨π, ⟨allowed, rfl⟩, hevent⟩⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective mapping ⟨injective, surjective⟩), Nat.card_sigma]
    simpa only [codes] using Finset.sum_coe_sort
      (catalog (state := state) (n := n) a b H K)
      (fun outcome => Nat.card {π : Avoider n // Fiber a b H K outcome π ∧ event π})
  have massSum (a b : ℕ) (event : Avoider n → Prop) :
      actualMass n (fun π => Allowed state π ∧ event π) =
        ∑ outcome ∈ catalog (state := state) (n := n) a b H K,
          actualMass n (fun π => Fiber a b H K outcome π ∧ event π) := by
    simp_rw [mass]
    rw [counts a b event, Nat.cast_sum, Finset.sum_div]
  have restrict (whole part test : Avoider n → Prop) (flag : Prop)
      (subset : ∀ π, part π → whole π)
      (wholeMass : actualMass n (fun π => whole π ∧ test π) =
        if flag then actualMass n whole else 0) :
      actualMass n (fun π => part π ∧ test π) =
        if flag then actualMass n part else 0 := by
    by_cases hflag : flag
    · rw [if_pos hflag] at wholeMass ⊢
      rw [mass, mass] at wholeMass
      have cardEq : Nat.card {π : Avoider n // whole π ∧ test π} =
          Nat.card {π : Avoider n // whole π} := by
        exact_mod_cast (div_left_inj' sourcePositive).mp wholeMass
      have nestedEq :
          Fintype.card {π : {π : Avoider n // whole π} // test π.val} =
            Fintype.card {π : Avoider n // whole π} := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter whole test)]
        exact cardEq
      have equalPredicates : (fun π => part π ∧ test π) = part := by
        funext π
        apply propext
        refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
        by_contra notTest
        have strict := Fintype.card_subtype_lt
          (p := fun x : {π : Avoider n // whole π} => test x.val)
          (x := ⟨π, subset π hp⟩) notTest
        rw [nestedEq] at strict
        omega
      rw [equalPredicates]
    · rw [if_neg hflag] at wholeMass ⊢
      rw [mass, div_eq_zero_iff] at wholeMass
      have zero : Nat.card {π : Avoider n // whole π ∧ test π} = 0 := by
        rcases wholeMass with zero | impossible
        · exact_mod_cast zero
        · exact False.elim (sourcePositive impossible)
      have empty : IsEmpty {π : Avoider n // whole π ∧ test π} := by
        apply Fintype.card_eq_zero_iff.mp
        rwa [← Nat.card_eq_fintype_card]
      have equalPredicates : (fun π => part π ∧ test π) = fun _ => False := by
        funext π
        apply propext
        refine ⟨?_, False.elim⟩
        rintro ⟨hp, ht⟩
        exact empty.false ⟨π, subset π hp, ht⟩
      rw [equalPredicates, mass]
      simp
  refine ⟨?_, partition m B, ?_, ?_, ?_, ?_, ?_⟩
  · intro π
    have kernel := endpoint_history_count_kernel (explore m B K H π).history
    refine ⟨(kernel.1 _).2, ?_, kernel.2.2.2.2.2.1⟩
    exact (kernel.2.2.2.2.2.2.1 K (explore m B K H π).capped).trans
      (Nat.mul_le_mul_right K (explore m B K H π).steps_bound)
  · intro outcome
    have leafPositive : (Nat.card outcome.1.Leaf : ℝ) ≠ 0 := by
      let : Nonempty outcome.1.Leaf := ⟨carrierWitness _ _⟩
      exact_mod_cast (Nat.card_pos (α := outcome.1.Leaf)).ne'
    have allowedPositive : actualMass n (Allowed state) ≠ 0 := by
      let : Nonempty (Carrier state n) := ⟨carrierWitness _ _⟩
      rw [mass]
      apply div_ne_zero _ sourcePositive
      exact_mod_cast (Nat.card_pos (α := Carrier state n)).ne'
    have kernel := endpoint_history_count_kernel outcome.1
    have eventMass : actualMass n outcome.1.Event =
        (Nat.card outcome.1.Leaf : ℝ) / Nat.card (Avoider n) := by
      rw [mass, kernel.2.2.1]
    refine ⟨fiberCounts outcome, by rw [mass, fiberCounts], ?_, ?_⟩
    · rw [fiberCounts outcome]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    · rw [← kernel.2.2.2.1, eventMass, mass, fiberCounts outcome]
      field_simp
  · intro event
    exact ⟨counts m B event, massSum m B event⟩
  · intro test
    rw [massSum]
    apply Finset.sum_congr rfl
    intro outcome member
    unfold CylinderMass
    by_cases good : outcome.2 = .good
    · rw [if_pos good]
      obtain ⟨emitted, remaining⟩ := goodLaw m B outcome member good
      exact restrict outcome.1.Event (Fiber m B H K outcome)
        (fun π => test ((EndpointHistory.literal π B 0).take m))
        (test ((outcome.1.word B 0).take m)) (fiberEvent m B outcome)
        ((endpoint_history_literal_cylinder outcome.1).2.1 B m remaining emitted test)
    · rw [if_neg good]
  · rw [massSum m m]
    apply Finset.sum_congr rfl
    intro outcome member
    unfold NoFixedMass
    by_cases good : outcome.2 = .good
    · rw [if_pos good]
      obtain ⟨emitted, remaining⟩ := goodLaw m m outcome member good
      exact restrict outcome.1.Event (Fiber m m H K outcome)
        (EndpointHistory.AbsoluteNoFixed m)
        (EndpointHistory.NoFixedWord m ((outcome.1.word m 0).take m))
        (fiberEvent m m outcome)
        ((endpoint_history_literal_cylinder outcome.1).2.2.2 m remaining emitted)
    · rw [if_neg good]
  · intro π threshold
    let run := explore m B K H π
    have kernel := endpoint_history_count_kernel run.history
    have removed := (kernel.2.2.2.2.2.2.1 K run.capped).trans
      (Nat.mul_le_mul_right K run.steps_bound)
    have sizeEq := kernel.2.2.2.2.2.1
    have remaining : max (2 * K) (max m B) < run.history.remaining := by omega
    have exclusive : ∀ {root size} (history : EndpointHistory root size),
        2 * K < history.remaining → Exclusive K history := by
      intro root size history
      induction history with
      | stop => simp [Exclusive]
      | @emit root left right sign hl hr compatible shape tail induction =>
        intro bound
        have tailBound := (endpoint_history_count_kernel tail).2.2.2.2.1
        refine ⟨by dsimp [EndpointHistory.remaining] at bound; omega,
          by dsimp [EndpointHistory.remaining] at bound; omega, induction bound⟩
      | @discard root left right sign hl hr compatible shape tail induction =>
        intro bound
        have tailBound := (endpoint_history_count_kernel tail).2.2.2.2.1
        refine ⟨by dsimp [EndpointHistory.remaining] at bound; omega,
          by dsimp [EndpointHistory.remaining] at bound; omega, induction bound⟩
    refine ⟨remaining, ?_, ?_, exclusive run.history (by omega)⟩
    · intro equality
      have law := run.stop_law
      rw [equality] at law
      change run.history.emitted < m ∧ run.history.remaining < 2 at law
      omega
    · intro equality
      have law := run.stop_law
      rw [equality] at law
      change m ≤ run.history.emitted ∧ run.history.remaining ≤ B at law
      omega

#print axioms recover
#print axioms explore
#print axioms actual_capped_partition

end D5.S1.Words.Patterns.Separable.CappedExploration
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/ActualCardinality.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/ActualCardinality
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/ActualCardinality
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.Schroder]
   utility: none
   digest: Minimum-cut partitions identify actual avoider and indecomposable cardinalities. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.ActualCardinality

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ProperCut
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)
open scoped BigOperators

abbrev ProperSigned (sign : Bool) (length : ℕ) :=
  {π : Avoider length // HasProperCut sign π.val}

open Classical in
theorem actual_schroder_cardinality :
    Nat.card (Avoider 0) = 1 ∧
    (∀ length, 0 < length → Nat.card (Avoider length) = Nat.largeSchroder (length - 1)) ∧
    (∀ sign length, Nat.card (Indecomposable sign length) = Nat.smallSchroder length) ∧
    (∀ sign length, 2 ≤ length →
      2 * Nat.card (Indecomposable sign length) = Nat.card (Avoider length)) ∧
    (∀ sign length, 2 ≤ length →
      Nat.card (ProperSigned sign length) = Nat.card (Indecomposable (!sign) length)) ∧
    (∀ sign length, length ≤ 1 → Nat.card (ProperSigned sign length) = 0) ∧
    Nat.card (Avoider 1) = 1 ∧
    (∀ sign, Nat.card (Indecomposable sign 0) = 1 ∧
      Nat.card (Indecomposable sign 1) = 1) ∧
    (∀ sign length, ∃ equivalence : ProperSigned sign length ≃
      Σ cut : ↥(Finset.Ioo 0 length),
        Indecomposable sign cut.val × Avoider (length - cut.val),
      ∀ π, MinimumCut sign π.val.val (equivalence π).1.val ∧
        (Nat.add_sub_of_le (Nat.le_of_lt
          (Finset.mem_Ioo.mp (equivalence π).1.property).2) ▸
          blockSum sign (equivalence π).2.1.val.val (equivalence π).2.2.val :
            Equiv.Perm (Fin length)) = π.val.val) ∧
    (∀ sign length, Nat.card (ProperSigned sign length) =
      ∑ cut ∈ Finset.Ioo 0 length,
        Nat.card (Indecomposable sign cut) * Nat.card (Avoider (length - cut))) := by
  classical
  have enumeration (sign : Bool) (length : ℕ) :
      (∃ equivalence : ProperSigned sign length ≃
        Σ cut : ↥(Finset.Ioo 0 length),
          Indecomposable sign cut.val × Avoider (length - cut.val),
        ∀ π, MinimumCut sign π.val.val (equivalence π).1.val ∧
          (Nat.add_sub_of_le (Nat.le_of_lt
            (Finset.mem_Ioo.mp (equivalence π).1.property).2) ▸
            blockSum sign (equivalence π).2.1.val.val (equivalence π).2.2.val :
              Equiv.Perm (Fin length)) = π.val.val) ∧
      Nat.card (ProperSigned sign length) =
        ∑ cut ∈ Finset.Ioo 0 length,
          Nat.card (Indecomposable sign cut) * Nat.card (Avoider (length - cut)) := by
    let fibers (cut : ↥(Finset.Ioo 0 length)) :=
      {π : Avoider length // MinimumCut sign π.val cut.val}
    have recovered (π : ProperSigned sign length) :
        ∃ cut : ↥(Finset.Ioo 0 length),
          MinimumCut sign π.val.val cut.val ∧
          ∀ other : ↥(Finset.Ioo 0 length),
            MinimumCut sign π.val.val other.val → other.val = cut.val := by
      have large : 2 ≤ length := by
        obtain ⟨cut, positive, below, _⟩ := π.property
        omega
      obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
        endpoint_history_count_kernel (EndpointHistory.stop none length)
      let carrier : Carrier (some (!sign)) length :=
        ⟨π.val, (signLaw sign large π.val).mpr π.property⟩
      let result := CappedExploration.recover carrier large
      have sameSign : result.sign = sign := by
        have compatibility := result.compatible
        simp only [Option.some_ne_none, false_or, Option.some.injEq] at compatibility
        have doubleNegation := congrArg Bool.not compatibility.symm
        simpa only [Bool.not_not] using doubleNegation
      have below : result.left < length := by
        have total := result.sum_eq
        have positive := result.right_pos
        omega
      have minimal : MinimumCut sign π.val.val result.left := by
        simpa only [sameSign] using result.minimum
      refine ⟨⟨result.left, Finset.mem_Ioo.mpr ⟨result.left_pos, below⟩⟩,
        minimal, ?_⟩
      intro other minimal
      exact (result.unique sign other.val
        (Finset.mem_Ioo.mp other.property).1
        (Finset.mem_Ioo.mp other.property).2 minimal).2
    let forget : (Σ cut, fibers cut) → ProperSigned sign length :=
      fun item => ⟨item.2.val, item.1.val,
        (Finset.mem_Ioo.mp item.1.property).1,
        (Finset.mem_Ioo.mp item.1.property).2, item.2.property.1⟩
    have bijective : Function.Bijective forget := by
      constructor
      · rintro ⟨firstCut, firstPermutation⟩ ⟨lastCut, lastPermutation⟩ equality
        have samePermutation : firstPermutation.val = lastPermutation.val :=
          congrArg Subtype.val equality
        obtain ⟨cut, _, unique⟩ := recovered (forget ⟨firstCut, firstPermutation⟩)
        have sameValue : firstCut.val = lastCut.val :=
          (unique firstCut firstPermutation.property).trans
            (unique lastCut (samePermutation.symm ▸ lastPermutation.property)).symm
        have sameCut : firstCut = lastCut := Subtype.ext sameValue
        subst lastCut
        congr 1
        exact Subtype.ext samePermutation
      · intro π
        obtain ⟨cut, minimal, _⟩ := recovered π
        exact ⟨⟨cut, π.val, minimal⟩, rfl⟩
    let partition := Equiv.ofBijective forget bijective
    have factorization (cut : ↥(Finset.Ioo 0 length)) :
        ∃ equivalence : fibers cut ≃
          Indecomposable sign cut.val × Avoider (length - cut.val),
        ∀ π, (Nat.add_sub_of_le (Nat.le_of_lt
          (Finset.mem_Ioo.mp cut.property).2) ▸
          blockSum sign (equivalence π).1.val.val (equivalence π).2.val :
            Equiv.Perm (Fin length)) = π.val.val := by
      have positive := (Finset.mem_Ioo.mp cut.property).1
      have below := (Finset.mem_Ioo.mp cut.property).2
      have lengthEquality : cut.val + (length - cut.val) = length :=
        Nat.add_sub_of_le (Nat.le_of_lt below)
      let transport : MinimumFiber sign cut.val (length - cut.val) ≃ fibers cut :=
        Equiv.cast (congrArg
          (fun size => {π : Avoider size // MinimumCut sign π.val cut.val}) lengthEquality)
      obtain ⟨kernel, reconstruction, _⟩ :=
        minimum_cut_cartesian_kernel sign cut.val (length - cut.val) positive (by omega)
      refine ⟨transport.symm.trans kernel.symm, ?_⟩
      intro π
      have assembled : blockSum sign (kernel.symm (transport.symm π)).1.val.val
          (kernel.symm (transport.symm π)).2.val = (transport.symm π).val.val := by
        rw [← reconstruction, kernel.apply_symm_apply]
      change (lengthEquality ▸ blockSum sign
        (kernel.symm (transport.symm π)).1.val.val
        (kernel.symm (transport.symm π)).2.val : Equiv.Perm (Fin length)) = π.val.val
      rw [assembled]
      have cancel {size : ℕ} (equality : size = length)
          (sample : {π : Avoider length // MinimumCut sign π.val cut.val}) :
          (equality ▸ ((Equiv.cast (congrArg
            (fun size => {π : Avoider size // MinimumCut sign π.val cut.val})
              equality)).symm sample).val.val : Equiv.Perm (Fin length)) =
            sample.val.val := by
        cases equality
        rfl
      exact cancel lengthEquality π
    let factorEquivalence (cut : ↥(Finset.Ioo 0 length)) :=
      Classical.choose (factorization cut)
    refine ⟨⟨partition.symm.trans (Equiv.sigmaCongrRight factorEquivalence), ?_⟩, ?_⟩
    · intro π
      have reconstruction : (partition.symm π).2.val = π.val :=
        congrArg Subtype.val (partition.apply_symm_apply π)
      constructor
      · exact reconstruction ▸ (partition.symm π).2.property
      · exact (Classical.choose_spec (factorization (partition.symm π).1)
          (partition.symm π).2).trans (congrArg Subtype.val reconstruction)
    · calc
        Nat.card (ProperSigned sign length) = Nat.card (Σ cut, fibers cut) :=
          Nat.card_congr partition.symm
        _ = ∑ cut : ↥(Finset.Ioo 0 length), Nat.card (fibers cut) := Nat.card_sigma
        _ = ∑ cut : ↥(Finset.Ioo 0 length),
            Nat.card (Indecomposable sign cut.val) * Nat.card (Avoider (length - cut.val)) := by
          apply Finset.sum_congr rfl
          intro cut _
          rw [Nat.card_congr (factorEquivalence cut), Nat.card_prod]
        _ = _ := Finset.sum_coe_sort (Finset.Ioo 0 length)
          (fun cut => Nat.card (Indecomposable sign cut) * Nat.card (Avoider (length - cut)))
  have noCut (sign : Bool) (length : ℕ) (small : length ≤ 1)
      (π : Avoider length) : ¬HasProperCut sign π.val := by
    rintro ⟨cut, positive, below, _⟩
    omega
  have tiny (length : ℕ) (small : length ≤ 1) :
      Nat.card (Avoider length) = 1 ∧
        ∀ sign, Nat.card (Indecomposable sign length) = 1 := by
    let : Subsingleton (Fin length) := ⟨fun first last => Fin.ext (by omega)⟩
    exact ⟨Nat.card_of_subsingleton (identityAvoider length),
      fun sign => Nat.card_of_subsingleton
        (⟨identityAvoider length, noCut sign length small _⟩ : Indecomposable sign length)⟩
  have signedOpposite (sign : Bool) (length : ℕ) (large : 2 ≤ length) :
      Nat.card (ProperSigned sign length) = Nat.card (Indecomposable (!sign) length) := by
    obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
      endpoint_history_count_kernel (EndpointHistory.stop none length)
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun π => (signLaw sign large π).symm))
  have symmetry (sign : Bool) (length : ℕ) :
      Nat.card (Indecomposable sign length) = Nat.card (Indecomposable (!sign) length) := by
    have firstPattern : ∀ position, (pattern2413 position).rev = pattern3142 position := by
      decide
    have secondPattern : ∀ position, (pattern3142 position).rev = pattern2413 position := by
      decide
    let flip (π : Avoider length) : Avoider length :=
      ⟨π.val.trans Fin.revPerm, by
        constructor
        · rintro ⟨embedding, order⟩
          apply π.property.2
          refine ⟨embedding, fun first last => ?_⟩
          rw [← firstPattern first, ← firstPattern last, Fin.rev_lt_rev]
          simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using order last first
        · rintro ⟨embedding, order⟩
          apply π.property.1
          refine ⟨embedding, fun first last => ?_⟩
          rw [← secondPattern first, ← secondPattern last, Fin.rev_lt_rev]
          simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using order last first⟩
    have involutive : Function.Involutive flip := by
      intro π
      apply Subtype.ext
      ext position
      simp [flip, Equiv.trans_apply]
    let equivalence : Avoider length ≃ Avoider length :=
      ⟨flip, flip, involutive, involutive⟩
    have cutFlip (π : Avoider length) (cut : ℕ) :
        Cut (!sign) (flip π).val cut ↔ Cut sign π.val cut := by
      cases sign <;> simp [Cut, flip, Equiv.trans_apply, Fin.rev_lt_rev]
    have properFlip (π : Avoider length) :
        HasProperCut (!sign) (flip π).val ↔ HasProperCut sign π.val := by
      unfold HasProperCut
      simp only [cutFlip]
    exact Nat.card_congr (Equiv.subtypeEquiv equivalence
      (fun π => (properFlip π).not.symm))
  have half (sign : Bool) (length : ℕ) (large : 2 ≤ length) :
      2 * Nat.card (Indecomposable sign length) = Nat.card (Avoider length) := by
    have split : Nat.card (Avoider length) =
        Nat.card (ProperSigned sign length) + Nat.card (Indecomposable sign length) := by
      rw [← Nat.card_congr (Equiv.sumCompl
        (fun π : Avoider length => HasProperCut sign π.val)), Nat.card_sum]
    rw [signedOpposite sign length large, ← symmetry sign length] at split
    omega
  have recurrence (length : ℕ) (large : 2 ≤ length) :
      Nat.card (Avoider length) = 2 * Nat.card (Avoider (length - 1)) +
        ∑ cut ∈ Finset.Ioo 1 length,
          Nat.card (Avoider cut) * Nat.card (Avoider (length - cut)) := by
    have interval : Finset.Ioo 0 length = Finset.Ico 1 length := by
      ext cut
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    calc
      Nat.card (Avoider length) = 2 * Nat.card (Indecomposable false length) :=
        (half false length large).symm
      _ = 2 * Nat.card (ProperSigned false length) := by
        rw [signedOpposite false length large, ← symmetry false length]
      _ = 2 * ∑ cut ∈ Finset.Ioo 0 length,
          Nat.card (Indecomposable false cut) * Nat.card (Avoider (length - cut)) := by
        rw [(enumeration false length).2]
      _ = 2 * Nat.card (Avoider (length - 1)) +
          2 * ∑ cut ∈ Finset.Ioo 1 length,
            Nat.card (Indecomposable false cut) * Nat.card (Avoider (length - cut)) := by
        rw [interval, ← Finset.add_sum_Ioo_eq_sum_Ico (by omega : 1 < length),
          (tiny 1 (by omega)).2 false, one_mul, Nat.mul_add]
      _ = _ := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro cut member
        rw [← Nat.mul_assoc, half false cut (by
          have := (Finset.mem_Ioo.mp member).1
          omega)]
  have largeCounts : ∀ length, 0 < length →
      Nat.card (Avoider length) = Nat.largeSchroder (length - 1) := by
    intro length
    induction length using Nat.strong_induction_on with
    | h length induction =>
      intro positive
      by_cases singleton : length = 1
      · subst length
        simpa using (tiny 1 (by omega)).1
      have large : 2 ≤ length := by omega
      rw [recurrence length large, induction (length - 1) (by omega) (by omega)]
      have sumEquality :
          (∑ cut ∈ Finset.Ioo 1 length,
            Nat.card (Avoider cut) * Nat.card (Avoider (length - cut))) =
          ∑ index ∈ Finset.Ioc 0 (length - 2),
            Nat.largeSchroder index * Nat.largeSchroder (length - 2 - index) := by
        refine Finset.sum_bij (fun cut _ => cut - 1) ?_ ?_ ?_ ?_
        · intro cut member
          simp only [Finset.mem_Ioo, Finset.mem_Ioc] at member ⊢
          omega
        · intro first firstMember last lastMember same
          simp only [Finset.mem_Ioo] at firstMember lastMember
          omega
        · intro index member
          refine ⟨index + 1, ?_, by omega⟩
          simp only [Finset.mem_Ioc, Finset.mem_Ioo] at member ⊢
          omega
        · intro cut member
          have bounds := Finset.mem_Ioo.mp member
          rw [induction cut bounds.2 (by omega),
            induction (length - cut) (by omega) (by omega)]
          congr 2
          omega
      rw [sumEquality]
      conv_rhs => rw [show length - 1 = (length - 2) + 1 by omega, Nat.largeSchroder_succ]
      rw [← Finset.Icc_bot]
      change _ = Nat.largeSchroder (length - 2) +
        ∑ index ∈ Finset.Icc 0 (length - 2),
          Nat.largeSchroder index * Nat.largeSchroder (length - 2 - index)
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le (length - 2))]
      simp only [Nat.largeSchroder_zero, one_mul, Nat.sub_zero]
      rw [show length - 1 - 1 = length - 2 by omega]
      omega
  have smallCounts (sign : Bool) (length : ℕ) :
      Nat.card (Indecomposable sign length) = Nat.smallSchroder length := by
    by_cases small : length ≤ 1
    · rw [(tiny length small).2 sign]
      interval_cases length <;> simp
    · have large : 2 ≤ length := by omega
      apply Nat.mul_left_cancel (by omega : 0 < 2)
      rw [half sign length large, largeCounts length (by omega)]
      have shift := Nat.two_mul_smallSchroder_succ (n := length - 1) (by omega)
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ length)] using shift.symm
  refine ⟨(tiny 0 (by omega)).1, largeCounts, smallCounts, half, signedOpposite, ?_,
    (tiny 1 (by omega)).1, fun sign =>
      ⟨(tiny 0 (by omega)).2 sign, (tiny 1 (by omega)).2 sign⟩,
    fun sign length => (enumeration sign length).1,
    fun sign length => (enumeration sign length).2⟩
  intro sign length small
  have : IsEmpty (ProperSigned sign length) :=
    ⟨fun π => noCut sign length small π.val π.property⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

#print axioms actual_schroder_cardinality

end D5.S1.Words.Patterns.Separable.ActualCardinality
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/RecordPeak.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/RecordPeak
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/RecordPeak
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Schroder]
   utility: none
   digest: Actual irreducible right-maximum rows rise from two to three records. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.RecordPeak

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open scoped BigOperators

def IsRightMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, i < j → π j < π i

noncomputable def rmax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (IsRightMaximum π)).card

noncomputable def allCount (n k : ℕ) : ℕ :=
  Nat.card {π : Avoider n // rmax π.val = k}

noncomputable def signedCount (sign : Bool) (n k : ℕ) : ℕ :=
  Nat.card {π : Indecomposable sign n // rmax π.val.val = k}

noncomputable def properCount (sign : Bool) (n k : ℕ) : ℕ :=
  Nat.card {π : ProperSigned sign n // rmax π.val.val = k}

/-- The outer variable marks records and the inner variable marks length. -/
private noncomputable def positive (f : ℕ → ℕ → ℕ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => PowerSeries.mk fun n => if n = 0 then 0 else (f n k : ℚ)

noncomputable def U : PowerSeries (PowerSeries ℚ) := positive allCount
noncomputable def J : PowerSeries (PowerSeries ℚ) := positive (signedCount false)
noncomputable def R : PowerSeries (PowerSeries ℚ) := positive (properCount false)

noncomputable def I0 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nat.card (Indecomposable false n) : ℚ)

noncomputable def I : PowerSeries (PowerSeries ℚ) := PowerSeries.C I0

noncomputable def q : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nat.card (Avoider n) : ℚ)

noncomputable def z : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.C (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X

/-- Exact quotient coefficients for the rising comparison. -/
private def risingCertificate : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 9
  | 3 => 16
  | 4 => 10
  | 5 => 4
  | 6 => 8
  | 7 => 20
  | n+8 => 2*risingCertificate (n+7) + risingCertificate (n+6)
termination_by n => n

/-- The actual irreducible right-maximum row rises from two to three
records at every length at least four. -/
theorem actual_record_rising : ∀ n, 4 ≤ n → signedCount false n 2 ≤ signedCount false n 3 := by
  classical
  have blockRecords {m k : ℕ} (α : Equiv.Perm (Fin m))
      (β : Equiv.Perm (Fin k)) :
      rmax (blockSum false α β) = (if k = 0 then rmax α else rmax β) ∧
      rmax (blockSum true α β) = rmax α + rmax β := by
    classical
    have leftval (sign : Bool) (i : Fin m) :
        (blockSum sign α β (Fin.castAdd k i)).val =
          (if sign then k else 0) + (α i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
    have rightval (sign : Bool) (i : Fin k) :
        (blockSum sign α β (Fin.natAdd m i)).val =
          (if sign then 0 else m) + (β i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
    have suffix (sign : Bool) (i : Fin k) :
        IsRightMaximum (blockSum sign α β) (Fin.natAdd m i) ↔
          IsRightMaximum β i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.natAdd m j) (by simpa using hj)
        simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · simp only [Fin.lt_def, Fin.val_natAdd] at hj
          omega
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq] at hj ⊢
          have comparison := h last (by simpa using hj)
          simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
    have prefixLaw (sign : Bool) (allowed : sign = true ∨ k = 0) (i : Fin m) :
        IsRightMaximum (blockSum sign α β) (Fin.castAdd k i) ↔
          IsRightMaximum α i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.castAdd k j) (by
          simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
        simpa only [Fin.lt_def, leftval,
          Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · let first : Fin m := ⟨j.val, left⟩
          have eq : j = Fin.castAdd k first := Fin.ext rfl
          rw [eq] at hj ⊢
          have comparison := h first (by
            simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
          simpa only [Fin.lt_def, leftval,
            Nat.add_lt_add_iff_left] using comparison
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq]
          cases sign with
          | false =>
            have empty : k = 0 := allowed.resolve_left Bool.false_ne_true
            have bound := last.isLt
            omega
          | true =>
            simp only [Fin.lt_def, rightval, leftval, ↓reduceIte, Nat.zero_add]
            exact lt_of_lt_of_le (β last).isLt (Nat.le_add_right _ _)
    have directPrefix (hk : 0 < k) (i : Fin m) :
        ¬IsRightMaximum (blockSum false α β) (Fin.castAdd k i) := by
      intro h
      have comparison := h (Fin.natAdd m ⟨0, hk⟩) (by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega)
      simp only [Fin.lt_def, rightval, leftval, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at comparison
      have bound := (α i).isLt
      omega
    have count {n : ℕ} (π : Equiv.Perm (Fin n)) :
        rmax π = ∑ i : Fin n, if IsRightMaximum π i then 1 else 0 := by
      simp only [rmax, Finset.card_eq_sum_ones, Finset.sum_filter]
    constructor
    · by_cases hk : k = 0
      · subst k
        rw [if_pos rfl, count, Fin.sum_univ_add, count]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        simp only [prefixLaw false (Or.inr rfl)]
      · rw [if_neg hk, count, Fin.sum_univ_add, count]
        simp only [directPrefix (Nat.pos_of_ne_zero hk), ↓reduceIte,
          Finset.sum_const_zero, zero_add, suffix]
    · rw [count, Fin.sum_univ_add, count, count]
      simp only [prefixLaw true (Or.inl rfl), suffix]

  have cutRecords (sign : Bool) (n k : ℕ) :
      Nat.card {π : ProperSigned sign n // rmax π.val.val = k} =
        ∑ cut ∈ Finset.Ioo 0 n,
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut) *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k} := by
    classical
    obtain ⟨_, _, _, _, _, _, _, _, enumeration, _⟩ := actual_schroder_cardinality
    obtain ⟨e, reconstruction⟩ := enumeration sign n
    let Factors (cut : ↥(Finset.Ioo 0 n)) :=
      Indecomposable sign cut.val × Avoider (n - cut.val)
    let weight (cut : ↥(Finset.Ioo 0 n)) (factors : Factors cut) :=
      if sign then rmax factors.1.val.val + rmax factors.2.val else rmax factors.2.val
    have transported {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) :
        rmax (h ▸ π : Equiv.Perm (Fin b)) = rmax π := by
      cases h
      rfl
    have exactWeight (π : ProperSigned sign n) :
        rmax π.val.val = weight (e π).1 (e π).2 := by
      have cutPositive := (Finset.mem_Ioo.mp (e π).1.property).1
      have cutBelow := (Finset.mem_Ioo.mp (e π).1.property).2
      have law := blockRecords (e π).2.1.val.val (e π).2.2.val
      have preserved := congrArg rmax (reconstruction π).2
      rw [transported] at preserved
      rw [← preserved]
      cases sign with
      | false =>
        dsimp [weight]
        exact law.1.trans (if_neg (by omega))
      | true => exact law.2
    let restricted : {π : ProperSigned sign n // rmax π.val.val = k} ≃
        {item : Σ cut, Factors cut // weight item.1 item.2 = k} :=
      Equiv.subtypeEquiv e (fun π => by rw [exactWeight])
    let split : {item : Σ cut, Factors cut // weight item.1 item.2 = k} ≃
        Σ cut, {factors : Factors cut // weight cut factors = k} :=
      { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
        invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have counts (cut : ↥(Finset.Ioo 0 n)) :
        Nat.card {factors : Factors cut // weight cut factors = k} =
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
      cases sign with
      | false =>
        let suffixOnly : {factors : Factors cut // weight cut factors = k} ≃
            Indecomposable false cut.val ×
              {β : Avoider (n - cut.val) // rmax β.val = k} :=
          { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
            invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          (Nat.card_congr suffixOnly).trans (Nat.card_prod _ _)
      | true =>
        let additive : {factors : Factors cut // weight cut factors = k} ≃
            Σ b : ↥(Finset.range (k + 1)),
              {α : Indecomposable true cut.val // rmax α.val.val = b.val} ×
                {β : Avoider (n - cut.val) // rmax β.val = k - b.val} :=
          { toFun := fun item =>
              ⟨⟨rmax item.val.1.val.val, Finset.mem_range.mpr (by
                  have sum := item.property
                  dsimp [weight] at sum
                  omega)⟩,
                ⟨item.val.1, rfl⟩, ⟨item.val.2, by
                  change rmax item.val.2.val = k - rmax item.val.1.val.val
                  have sum := item.property
                  dsimp [weight] at sum
                  omega⟩⟩
            invFun := fun item => ⟨⟨item.2.1.val, item.2.2.val⟩, by
              dsimp [weight]
              rw [item.2.1.property, item.2.2.property]
              have bound := Finset.mem_range.mp item.1.property
              omega⟩
            left_inv := fun _ => rfl
            right_inv := by
              rintro ⟨⟨b, hb⟩, ⟨α, hα⟩, ⟨β, hβ⟩⟩
              dsimp at hα
              cases hα
              rfl }
        rw [Nat.card_congr additive, Nat.card_sigma]
        simp only [↓reduceIte, Nat.card_prod]
        exact Finset.sum_coe_sort (Finset.range (k + 1))
          (fun b => Nat.card {α : Indecomposable true cut.val // rmax α.val.val = b} *
            Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b})
    calc
      _ = Nat.card (Σ cut, {factors : Factors cut // weight cut factors = k}) :=
        Nat.card_congr (restricted.trans split)
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          Nat.card {factors : Factors cut // weight cut factors = k} := Nat.card_sigma
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
        apply Finset.sum_congr rfl
        intro cut _
        exact counts cut
      _ = _ := Finset.sum_coe_sort (Finset.Ioo 0 n)
        (fun cut => if sign then
          ∑ b ∈ Finset.range (k + 1),
            Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else Nat.card (Indecomposable sign cut) *
            Nat.card {β : Avoider (n - cut) // rmax β.val = k})

  have support (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
      1 ≤ rmax π ∧ rmax π ≤ n := by
    constructor
    · apply Nat.succ_le_iff.mpr
      apply Finset.card_pos.mpr
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro j hj
      have bound := j.isLt
      simp only [Fin.lt_def] at hj
      omega
    · exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have singletonRecord (π : Equiv.Perm (Fin 1)) : rmax π = 1 := by
    have h := support 1 (by omega) π
    omega
  obtain ⟨_, scalarCounts, _, halfCounts, _, _, singletonCount, tinyCounts, _, _⟩ :=
    actual_schroder_cardinality
  have properTiny (sign : Bool) (n k : ℕ) (hn : n ≤ 1) :
      properCount sign n k = 0 := by
    have : IsEmpty {π : ProperSigned sign n // rmax π.val.val = k} :=
      ⟨fun π => by obtain ⟨cut, hp, hc, _⟩ := π.val.property; omega⟩
    exact Nat.card_of_isEmpty
  have singleSigned (sign : Bool) (k : ℕ) :
      signedCount sign 1 k = if k = 1 then 1 else 0 := by
    by_cases hk : k = 1
    · subst k
      rw [if_pos rfl]
      exact (Nat.card_congr (Equiv.subtypeUnivEquiv
        (fun π : Indecomposable sign 1 => singletonRecord π.val.val))).trans
          (tinyCounts sign).2
    · rw [if_neg hk]
      have : IsEmpty {π : Indecomposable sign 1 // rmax π.val.val = k} :=
        ⟨fun π => hk (π.property.symm.trans (singletonRecord π.val.val.val))⟩
      exact Nat.card_of_isEmpty
  have partition (sign : Bool) (n k : ℕ) :
      allCount n k = signedCount sign n k + properCount sign n k := by
    let P (π : Avoider n) := HasProperCut sign π.val
    let F (π : Avoider n) := rmax π.val = k
    let e : {π : Avoider n // F π} ≃
        {π : Indecomposable sign n // rmax π.val.val = k} ⊕
        {π : ProperSigned sign n // rmax π.val.val = k} :=
      (Equiv.sumCompl (fun π : {π : Avoider n // F π} => ¬P π.val)).symm.trans
        (Equiv.sumCongr
          { toFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          { toFun := fun π => ⟨⟨π.val.val, not_not.mp π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, not_not.mpr π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
    exact (Nat.card_congr e).trans Nat.card_sum
  have opposite (sign : Bool) (n k : ℕ) (hn : 2 ≤ n) :
      signedCount (!sign) n k = properCount sign n k := by
    obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
      endpoint_history_count_kernel (EndpointHistory.stop none n)
    let e : Indecomposable (!sign) n ≃ ProperSigned sign n :=
      Equiv.subtypeEquivRight (fun π => signLaw sign hn π)
    exact Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  let S := positive (signedCount true)
  have positiveCoeff (f : ℕ → ℕ → ℕ) (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k (positive f)) =
        if n = 0 then 0 else (f n k : ℚ) := by
    simp [positive]
  have zCoeff (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k z) =
        if n = 1 ∧ k = 1 then 1 else 0 := by
    simp only [z, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    by_cases hk : k = 1 <;> by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hk, hn]
  have signedSeries (sign : Bool) :
      positive (signedCount (!sign)) = z + positive (properCount sign) := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [map_add, positiveCoeff, zCoeff]
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · simp [singleSigned, properTiny sign 1 k (by omega)]
    · simp only [Nat.succ_ne_zero, ite_false,
        show ¬(n + 1 + 1 = 1 ∧ k = 1) by omega, zero_add]
      exact_mod_cast opposite sign (n + 1 + 1) k (by omega)
  have S_eq : S = z + R := by
    exact signedSeries false
  have J_eq_proper : J = z + positive (properCount true) := by
    exact signedSeries true
  have U_partition : U = J + R := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [U, J, R, map_add, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      exact_mod_cast partition false n k
  have lengthProduct (f g : PowerSeries ℚ) (n : ℕ)
      (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
      PowerSeries.coeff n (f * g) =
        ∑ c ∈ Finset.Ioo 0 n, PowerSeries.coeff c f * PowerSeries.coeff (n-c) g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n]
    apply (Finset.sum_subset (by
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      exact Finset.mem_range.mpr (by omega)) ?_).symm
    intro c hc hnot
    have h := Finset.mem_range.mp hc
    have hn := hnot
    simp only [Finset.mem_Ioo, not_and, not_lt] at hn
    by_cases hzero : c = 0
    · simp [hzero, hf]
    · have heq : n = c := by have := hn (by omega); omega
      simp [heq, hg]
  have R_product : R = I * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [show I = PowerSeries.C I0 from rfl, PowerSeries.coeff_C_mul,
      lengthProduct I0 (PowerSeries.coeff k U) n (by simp [I0]) (by simp [U, positiveCoeff])]
    simp only [R, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords false n k
      simp only [Bool.false_eq_true, ite_false] at h
      rw [show properCount false n k = _ from h]
      push_cast
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp only [I0, U, positiveCoeff, PowerSeries.coeff_mk,
        if_neg (show c ≠ 0 by omega), if_neg (show n-c ≠ 0 by omega)]
      rfl
  have S_product : positive (properCount true) = S * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, map_sum]
    simp only [positiveCoeff]
    have productTerm (b : ℕ) :
        PowerSeries.coeff n (PowerSeries.coeff b S * PowerSeries.coeff (k-b) U) =
          ∑ c ∈ Finset.Ioo 0 n,
            (signedCount true c b : ℚ) * (allCount (n-c) (k-b) : ℚ) := by
      rw [lengthProduct _ _ n (by simp [S, positiveCoeff]) (by simp [U, positiveCoeff])]
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp [S, U, positiveCoeff, show c ≠ 0 by omega, show n-c ≠ 0 by omega]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff n (PowerSeries.coeff a S * PowerSeries.coeff b U)) k]
    simp_rw [productTerm]
    rw [Finset.sum_comm]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords true n k
      simp only [ite_true] at h
      change ((Nat.card {π : ProperSigned true n // rmax π.val.val = k}) : ℚ) = _
      rw [h]
      push_cast
      rfl
  have J_product : J = z + (z + R) * U := by
    rw [J_eq_proper, S_product, S_eq]
  have qIdentify : q = PowerSeries.X *
      (PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [q, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [q, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_largeSchroderSeries,
        Nat.coe_castRingHom]
      have hc := scalarCounts (n+1) (by omega)
      simpa only [Nat.add_sub_cancel] using congrArg (fun m : ℕ => (m : ℚ)) hc
  have qQuadratic : q = PowerSeries.X + PowerSeries.X * q + q ^ 2 := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at h
    rw [qIdentify]
    linear_combination (PowerSeries.X : PowerSeries ℚ) * h
  have I_half : 2 * I0 = q + PowerSeries.X := by
    rw [show (2 : PowerSeries ℚ) * I0 = I0 + I0 by ring]
    apply PowerSeries.ext
    intro n
    simp only [map_add, I0, q, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases n with _ | n
    · norm_num
    rcases n with _ | n
    · simp only [ite_true, (tinyCounts false).2, singletonCount]
      norm_num
    · simp only [Nat.succ_ne_zero, ite_false, show n+1+1 ≠ 1 by omega, add_zero]
      have h := halfCounts false (n+1+1) (by omega)
      have hc : (2 : ℚ) * Nat.card (Indecomposable false (n+1+1)) =
          Nat.card (Avoider (n+1+1)) := by exact_mod_cast h
      linarith
  have I_q : I0 * (1 + q) = q := by
    have h : 2 * (I0 * (1 + q)) = 2 * q := by
      linear_combination (1 + q) * I_half - qQuadratic
    have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
      intro hzero
      have hc := congrArg PowerSeries.constantCoeff hzero
      rw [show (2 : PowerSeries ℚ) = 1 + 1 by ring, map_add, map_one] at hc
      norm_num at hc
    exact mul_left_cancel₀ htwo h
  have lifted : I * (1 + PowerSeries.C q) = PowerSeries.C q := by
    have h := congrArg PowerSeries.C I_q
    simpa only [I, map_mul, map_add, map_one] using h
  have U_J : U = (1 + PowerSeries.C q) * J := by
    linear_combination (1 + PowerSeries.C q) * U_partition +
      (1 + PowerSeries.C q) * R_product + U * lifted
  have R_qJ : R = PowerSeries.C q * J := by
    rw [R_product, U_J]
    calc
      I * ((1 + PowerSeries.C q) * J) = (I * (1 + PowerSeries.C q)) * J := by ring
      _ = _ := by rw [lifted]
  have J_quadratic : J = z + z * (1 + PowerSeries.C q) * J +
      PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 := by
    rw [R_qJ, U_J] at J_product
    linear_combination J_product
  have zeroSigned (sign : Bool) (n : ℕ) (hn : 0 < n) : signedCount sign n 0 = 0 := by
    have : IsEmpty {π : Indecomposable sign n // rmax π.val.val = 0} :=
      ⟨fun π => by have hp := (support n hn π.val.val.val).1; rw [π.property] at hp; omega⟩
    exact Nat.card_of_isEmpty
  have J0 : PowerSeries.coeff 0 J = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [J, positiveCoeff, map_zero]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn, zeroSigned false n (by omega), Nat.cast_zero]
  have normalizedJ : J =
      PowerSeries.C (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X +
      PowerSeries.C (PowerSeries.X * (1+q)) * (PowerSeries.X * J) +
      PowerSeries.C (q * (1+q)) * J^2 := by
    calc
      J = z + z * (1 + PowerSeries.C q) * J +
          PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 := J_quadratic
      _ = _ := by simp only [map_mul, map_add, map_one, z]; ring
  have J1 : PowerSeries.coeff 1 J = PowerSeries.X := by
    have h := congrArg (PowerSeries.coeff 1) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_succ_X_mul, J0, mul_zero] at h
    simp only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, J0,
      zero_mul, add_zero, zero_add] at h
    simpa only [ite_true, ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_add] using h
  have J2 : PowerSeries.coeff 2 J = PowerSeries.X^2 * (1+q)^2 := by
    have h := congrArg (PowerSeries.coeff 2) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show ¬(2 = 1) by omega, mul_zero,
      PowerSeries.coeff_succ_X_mul, J1] at h
    simp only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, J0, J1,
      zero_mul, mul_zero, add_zero, zero_add] at h
    simp only [ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add] at h
    linear_combination h
  have J3 : PowerSeries.coeff 3 J = PowerSeries.X^3 * (1+q)^3 * (1+2*q) := by
    have h := congrArg (PowerSeries.coeff 3) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show ¬(3 = 1) by omega, ite_false, mul_zero,
      PowerSeries.coeff_succ_X_mul, J2] at h
    norm_num only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, J0, J1, J2,
      zero_mul, mul_zero, add_zero, zero_add] at h
    linear_combination h
  have timeRelation : PowerSeries.X * (1+q) = q * (1-q) := by
    linear_combination -qQuadratic
  let P : PowerSeries ℚ := -1-PowerSeries.X+2*PowerSeries.X^2+
    PowerSeries.X^3-3*PowerSeries.X^4-2*PowerSeries.X^5
  let K : PowerSeries ℚ := 1-2*PowerSeries.X-PowerSeries.X^2
  let N : PowerSeries ℚ := 9*PowerSeries.X^2-2*PowerSeries.X^3-
    31*PowerSeries.X^4-32*PowerSeries.X^5-10*PowerSeries.X^6
  have q0 : PowerSeries.constantCoeff q = 0 := by
    simp only [q, PowerSeries.constantCoeff_mk, ite_true]
  have hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' q0
  let substQ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hq
  have substApply (f : PowerSeries ℚ) : substQ f = PowerSeries.subst q f :=
    congrFun (PowerSeries.coe_substAlgHom (R := ℚ) hq) f
  have substX : substQ PowerSeries.X = q := by
    rw [substApply]
    exact PowerSeries.subst_X hq
  have difference : PowerSeries.coeff 3 J - PowerSeries.coeff 2 J =
      PowerSeries.X^2 * substQ P := by
    rw [J3, J2]
    dsimp [P]
    simp only [map_sub, map_add, map_neg, map_one, map_mul, map_pow, map_ofNat, substX]
    linear_combination PowerSeries.X^2 * (1+q)^2 * (1+2*q) * timeRelation
  let V : PowerSeries ℚ := PowerSeries.mk fun n => (risingCertificate n : ℚ)
  have coeffNumber (a : ℕ) [a.AtLeastTwo] (n : ℕ) (f : PowerSeries ℚ) :
      PowerSeries.coeff n ((OfNat.ofNat a : PowerSeries ℚ)*f) =
        (OfNat.ofNat a : ℚ)*PowerSeries.coeff n f := by
    exact PowerSeries.coeff_C_mul n f (OfNat.ofNat a)
  have certificate : K * V = N := by
    have hnorm : K * V = V - (PowerSeries.X * V + PowerSeries.X * V) -
        PowerSeries.X^2 * V := by dsimp [K]; ring
    rw [hnorm]
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · norm_num [V, K, N, risingCertificate, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_mk]
    rcases n with _ | n
    · norm_num [V, N, risingCertificate, map_sub, map_add, coeffNumber,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
    · simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul', show 2 ≤ n+1+1 by omega, ite_true,
        show n+1+1-2 = n by omega, V, PowerSeries.coeff_mk]
      by_cases hn : n ≤ 5
      · interval_cases n <;>
          norm_num [N, risingCertificate, coeffNumber, PowerSeries.coeff_X_pow] 
      · have hv : risingCertificate (n+1+1) =
            2*risingCertificate (n+1) + risingCertificate n := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
          rw [show 6+m+1+1 = m+8 by omega, risingCertificate]
          rw [show 6+m+1 = m+7 by omega, show 6+m = m+6 by omega]
        have hN : PowerSeries.coeff (n+1+1) N = 0 := by
          dsimp [N]
          simp only [map_sub, coeffNumber, PowerSeries.coeff_X_pow]
          norm_num [show n+1+1 ≠ 2 by omega, show n+1+1 ≠ 3 by omega,
            show n+1+1 ≠ 4 by omega, show n+1+1 ≠ 5 by omega, show n+1+1 ≠ 6 by omega]
        rw [hN, hv]
        push_cast
        ring
  have qDerivative : substQ K * PowerSeries.derivative ℚ q = (1+q)^2 := by
    have hd := congrArg (PowerSeries.derivative ℚ) qQuadratic
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_pow, pow_one, smul_eq_mul] at hd
    dsimp [K]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, substX]
    linear_combination (1+q) * hd - PowerSeries.derivative ℚ q * qQuadratic
  have polyDerivative : PowerSeries.derivative ℚ P * (1+PowerSeries.X)^2 + K = N := by
    have d2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
      rw [show (2 : PowerSeries ℚ) = 1+1 by ring]
      simp only [map_add, PowerSeries.derivative_one, add_zero]
    have d3 : PowerSeries.derivative ℚ (3 : PowerSeries ℚ) = 0 := by
      rw [show (3 : PowerSeries ℚ) = 1+1+1 by ring]
      simp only [map_add, PowerSeries.derivative_one, add_zero]
    dsimp [P, K, N]
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, d2, d3,
      PowerSeries.derivative_one, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      smul_eq_mul]
    norm_num
    ring
  let T : PowerSeries ℚ := substQ P + 1 + PowerSeries.X
  have TDerivative : PowerSeries.derivative ℚ T = substQ V := by
    have hp := congrArg substQ polyDerivative
    simp only [map_add, map_mul, map_pow, map_one, substX] at hp
    have hc := congrArg substQ certificate
    simp only [map_mul] at hc
    have hcalc : substQ K * PowerSeries.derivative ℚ T = substQ N := by
      dsimp [T]
      have chain : PowerSeries.derivative ℚ (substQ P) =
          substQ (PowerSeries.derivative ℚ P) * PowerSeries.derivative ℚ q := by
        rw [substApply, substApply]
        exact PowerSeries.derivative_subst hq
      rw [map_add, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, chain]
      linear_combination hp + substQ (PowerSeries.derivative ℚ P) * qDerivative
    have hK : substQ K ≠ 0 := by
      intro he
      have hc0 := congrArg PowerSeries.constantCoeff he
      dsimp [K] at hc0
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, substX, q0,
        zero_mul, mul_zero, sub_zero] at hc0
      norm_num at hc0
    exact mul_left_cancel₀ hK (hcalc.trans hc.symm)
  have positiveMul (f g : PowerSeries ℚ)
      (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g) :
      ∀ n, 0 ≤ PowerSeries.coeff n (f*g) := by
    intro n
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (hf _) (hg _))
  have qPositive (n : ℕ) : 0 ≤ PowerSeries.coeff n q := by
    simp only [q, PowerSeries.coeff_mk]
    split_ifs <;> positivity
  have qPowerPositive (d n : ℕ) : 0 ≤ PowerSeries.coeff n (q^d) := by
    induction d generalizing n with
    | zero => simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ d ih => rw [pow_succ]; exact positiveMul _ _ ih qPositive n
  have composedPositive (n : ℕ) : 0 ≤ PowerSeries.coeff n (substQ V) := by
    rw [substApply, PowerSeries.coeff_subst' hq]
    apply finsum_nonneg
    intro d
    simp only [V, PowerSeries.coeff_mk, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (qPowerPositive d n)
  have TPositive (n : ℕ) (hn : 0 < n) : 0 ≤ PowerSeries.coeff n T := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := composedPositive m
    rw [← TDerivative, PowerSeries.coeff_derivative] at h
    have hm : (0 : ℚ) < m+1 := by positivity
    exact nonneg_of_mul_nonneg_left h hm
  intro n hn
  have hs := TPositive (n-2) (by omega)
  have hconst : PowerSeries.coeff (n-2) T = PowerSeries.coeff (n-2) (substQ P) := by
    dsimp [T]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      if_neg (show n-2 ≠ 0 by omega), if_neg (show n-2 ≠ 1 by omega), add_zero]
  rw [hconst] at hs
  have hd := congrArg (PowerSeries.coeff n) difference
  rw [map_sub, PowerSeries.coeff_X_pow_mul', if_pos (by omega : 2 ≤ n)] at hd
  simp only [J, positiveCoeff, if_neg (show n ≠ 0 by omega)] at hd
  exact_mod_cast (show (signedCount false n 2 : ℚ) ≤ signedCount false n 3 by linarith)

#print axioms actual_record_rising

end D5.S1.Words.Patterns.Separable.RecordPeak
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/RecordNewtonPositivity.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/RecordNewtonPositivity
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/RecordNewtonPositivity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Catalan]
   utility: none
   digest: Every Newton kernel composed with the actual separable counting series is coefficientwise nonnegative. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.RecordNewtonPositivity

open D5.S1.Words.Patterns.Separable.RecordPeak
open scoped BigOperators

-- Exact rational coefficient certificates require the larger elaboration budget.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- All coefficients of every Newton kernel are nonnegative after substitution
of the actual positive separable counting series. This is an unbounded sign law;
it does not assert the correspondence with each actual record fiber. -/
theorem actual_q_record_newton_nonnegative :
    let a : PowerSeries ℚ := PowerSeries.X*(3+2*PowerSeries.X)
    let b : PowerSeries ℚ := PowerSeries.X*(1+PowerSeries.X)^3
    let L : PowerSeries (PowerSeries ℚ) :=
      PowerSeries.invOfUnit (1-PowerSeries.C a*PowerSeries.X) 1
    let M : PowerSeries (PowerSeries ℚ) :=
      L*PowerSeries.subst (PowerSeries.C b*PowerSeries.X^2*L^2)
        (PowerSeries.catalanSeries.map (Nat.castRingHom (PowerSeries ℚ)))
    let t (r : ℕ) := PowerSeries.coeff r M
    ∀ r n, 0 ≤ PowerSeries.coeff n (PowerSeries.subst q
      ((1+PowerSeries.X)^2*(t r+t (r+1))-
        PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)*
          (t r+2*t (r+1)+t (r+2)))) := by
  dsimp only
  classical
  let a : PowerSeries ℚ := PowerSeries.X * (3+2*PowerSeries.X)
  let b : PowerSeries ℚ := PowerSeries.X * (1+PowerSeries.X)^3
  let c : PowerSeries ℚ := PowerSeries.X * (4+3*PowerSeries.X)
  have cab : c = 4*b-a^2 := by dsimp [a,b,c]; ring
  let L : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.invOfUnit (1-PowerSeries.C a*PowerSeries.X) 1
  have L_inv : (1-PowerSeries.C a*PowerSeries.X)*L = 1 := by
    exact PowerSeries.mul_invOfUnit _ 1 (by simp)
  have L0 : PowerSeries.constantCoeff L = 1 := by
    simp [L, PowerSeries.constantCoeff_invOfUnit]
  let w : PowerSeries (PowerSeries ℚ) := PowerSeries.C b*PowerSeries.X^2*L^2
  have w0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hw : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' w0
  let C : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.catalanSeries.map (Nat.castRingHom (PowerSeries ℚ))
  have C_eq : C^2*PowerSeries.X+1 = C := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom (PowerSeries ℚ)))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa only [map_add,map_mul,map_pow,map_one,PowerSeries.map_X] using h
  let sw (f : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.subst w f
  have swC : (sw C)^2*w+1 = sw C := by
    have h := congrArg sw C_eq
    simpa only [sw,PowerSeries.subst_add hw,PowerSeries.subst_mul hw,
      PowerSeries.subst_pow hw,show (PowerSeries.subst w (1 : PowerSeries (PowerSeries ℚ))) = 1 by
        simpa only [map_one] using (PowerSeries.subst_C (1 : PowerSeries ℚ) (a := w)),
      PowerSeries.subst_X hw] using h
  let M : PowerSeries (PowerSeries ℚ) := L*sw C
  have M_eq : M = 1+PowerSeries.C a*PowerSeries.X*M+
      PowerSeries.C b*PowerSeries.X^2*M^2 := by
    have h : (1-PowerSeries.C a*PowerSeries.X)*M = 1+w*(sw C)^2 := by
      dsimp [M]
      calc
        (1-PowerSeries.C a*PowerSeries.X)*(L*sw C) = sw C := by rw [← mul_assoc,L_inv,one_mul]
        _ = 1+w*(sw C)^2 := by linear_combination -swC
    dsimp [M,w] at h ⊢
    linear_combination h
  have M0 : PowerSeries.coeff 0 M = 1 := by
    have h := congrArg PowerSeries.constantCoeff M_eq
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_add,map_one,map_mul,map_pow,PowerSeries.constantCoeff_X,
      mul_zero,zero_mul,zero_add,add_zero,zero_pow (by omega : 2 ≠ 0)] using h
  have M1 : PowerSeries.coeff 1 M = a := by
    have h := congrArg (PowerSeries.coeff 1) M_eq
    simp only [mul_assoc,map_add,PowerSeries.coeff_one,show ¬(1=0) by omega,ite_false,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul',show ¬(2 ≤ 1) by omega,ite_false,M0,
      mul_zero,mul_one,zero_add,add_zero] at h
    exact h
  let Z : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let A : PowerSeries (PowerSeries ℚ) := PowerSeries.C a
  let B : PowerSeries (PowerSeries ℚ) := PowerSeries.C b
  let K : PowerSeries (PowerSeries ℚ) := PowerSeries.C c
  have Cnum (n : ℕ) [n.AtLeastTwo] :
      PowerSeries.C (OfNat.ofNat n : PowerSeries ℚ) =
        (OfNat.ofNat n : PowerSeries (PowerSeries ℚ)) := map_ofNat PowerSeries.C n
  have coeffNumOuter (v : ℕ) [v.AtLeastTwo] (d : ℕ) (f : PowerSeries (PowerSeries ℚ)) :
      PowerSeries.coeff d ((OfNat.ofNat v : PowerSeries (PowerSeries ℚ))*f) =
        (OfNat.ofNat v : PowerSeries ℚ)*PowerSeries.coeff d f :=
    PowerSeries.coeff_C_mul d f (OfNat.ofNat v)
  have coeffConstOuter (v : ℕ) [v.AtLeastTwo] (d : ℕ) :
      PowerSeries.coeff d (OfNat.ofNat v : PowerSeries (PowerSeries ℚ)) =
        if d=0 then (OfNat.ofNat v : PowerSeries ℚ) else 0 :=
    PowerSeries.coeff_C d (OfNat.ofNat v : PowerSeries ℚ)
  have KB : K = 4*B-A^2 := by
    dsimp only [K,B,A]; rw [cab]; simp only [map_sub,map_mul,map_pow,Cnum]
  have Q : B*Z^2*M^2+(A*Z-1)*M+1 = 0 := by
    dsimp [A,B,Z]
    linear_combination -M_eq
  have QD : (2*B*Z^2*M+A*Z-1)*PowerSeries.derivative (PowerSeries ℚ) M +
      2*B*Z*M^2+A*M = 0 := by
    have h := congrArg (PowerSeries.derivative (PowerSeries ℚ)) Q
    dsimp [A,B,Z] at h ⊢
    simp only [map_add,map_sub,Derivation.leibniz,PowerSeries.derivative_C,
      PowerSeries.derivative_one,PowerSeries.derivative_X,
      PowerSeries.derivative_pow,smul_eq_mul,map_zero] at h
    norm_num at h
    linear_combination h
  have DE : Z*(1-2*A*Z-K*Z^2)*PowerSeries.derivative (PowerSeries ℚ) M+
      (2-3*A*Z-K*Z^2)*M = 2 := by
    have prod : (2*B*Z^2*M+A*Z-1)*
        (Z*(1-2*A*Z-K*Z^2)*PowerSeries.derivative (PowerSeries ℚ) M+
          (2-3*A*Z-K*Z^2)*M-2) = 0 := by
      rw [KB]
      linear_combination Z*(1-2*A*Z-(4*B-A^2)*Z^2)*QD-2*(A*Z-1)*Q
    have nz : 2*B*Z^2*M+A*Z-1 ≠ 0 := by
      intro h
      have h0 := congrArg PowerSeries.constantCoeff h
      dsimp [Z] at h0
      simp at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)
  have recurrence (r : ℕ) :
      (r+4 : ℚ) • PowerSeries.coeff (r+2) M =
        (2*r+5 : ℚ) • (a*PowerSeries.coeff (r+1) M)+
        (r+1 : ℚ) • (c*PowerSeries.coeff r M) := by
    have form : Z*PowerSeries.derivative (PowerSeries ℚ) M-
        2*A*Z^2*PowerSeries.derivative (PowerSeries ℚ) M-
        K*Z^3*PowerSeries.derivative (PowerSeries ℚ) M+
        2*M-3*A*Z*M-K*Z^2*M = 2 := by linear_combination DE
    have h := congrArg (PowerSeries.coeff (r+2)) form
    dsimp [Z,A,K] at h
    simp only [mul_assoc,map_add,map_sub,coeffNumOuter,coeffConstOuter,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_derivative] at h
    rcases r with _ | r
    ·
      norm_num at h ⊢
      simpa only [Algebra.smul_def,map_ofNat,PowerSeries.coeff_zero_eq_constantCoeff_apply,mul_assoc] using
        (show 4*PowerSeries.coeff 2 M = 5*a*PowerSeries.coeff 1 M+
          c*PowerSeries.constantCoeff M by linear_combination h)
    · simp only [show 2 ≤ r+1+2 by omega,show 3 ≤ r+1+2 by omega,
        ite_true,show r+1+2-2 = r+1 by omega,show r+1+2-3 = r by omega,
        show r+1+2-1 = r+2 by omega] at h
      simp only [Algebra.smul_def,map_add,map_mul,map_natCast,map_ofNat]
      push_cast at h ⊢
      linear_combination h
  obtain ⟨_, scalarCounts, _, _, _, _, _, _, _, _⟩ :=
    D5.S1.Words.Patterns.Separable.ActualCardinality.actual_schroder_cardinality
  have qIdentify : q = PowerSeries.X *
      (PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [q, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [q, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_largeSchroderSeries, Nat.coe_castRingHom]
      have hc := scalarCounts (n+1) (by omega)
      simpa only [Nat.add_sub_cancel] using congrArg (fun m : ℕ => (m : ℚ)) hc
  have qQuadratic : q = PowerSeries.X + PowerSeries.X*q+q^2 := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simp only [map_add,map_one,map_mul,PowerSeries.map_X,map_pow] at h
    rw [qIdentify]
    linear_combination (PowerSeries.X : PowerSeries ℚ)*h
  have timeRelation : PowerSeries.X*(1+q) = q*(1-q) := by
    linear_combination -qQuadratic
  have q0 : PowerSeries.constantCoeff q = 0 := by simp [q]
  have hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' q0
  let substQ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hq
  have substApply (f : PowerSeries ℚ) : substQ f = PowerSeries.subst q f :=
    congrFun (PowerSeries.coe_substAlgHom (R := ℚ) hq) f
  have substX : substQ PowerSeries.X = q := by
    rw [substApply]; exact PowerSeries.subst_X hq
  have substC (t : ℚ) : substQ (PowerSeries.C t) = PowerSeries.C t := by
    rw [substApply]; exact PowerSeries.subst_C t
  let signKernel : PowerSeries ℚ := 1-2*PowerSeries.X-PowerSeries.X^2
  have qDerivative : substQ signKernel*PowerSeries.derivative ℚ q = (1+q)^2 := by
    have hd := congrArg (PowerSeries.derivative ℚ) qQuadratic
    simp only [map_add,Derivation.leibniz,PowerSeries.derivative_X,
      PowerSeries.derivative_pow,smul_eq_mul] at hd
    dsimp [signKernel]
    simp only [map_sub,map_mul,map_pow,map_one,map_ofNat,substX]
    linear_combination (1+q)*hd-PowerSeries.derivative ℚ q*qQuadratic
  have positiveMul (f g : PowerSeries ℚ)
      (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g) :
      ∀ n, 0 ≤ PowerSeries.coeff n (f*g) := by
    intro n
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (hf _) (hg _))
  have qPositive (n : ℕ) : 0 ≤ PowerSeries.coeff n q := by
    simp only [q,PowerSeries.coeff_mk]; split_ifs <;> positivity
  have qPowerPositive (d n : ℕ) : 0 ≤ PowerSeries.coeff n (q^d) := by
    induction d generalizing n with
    | zero => simp only [pow_zero,PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ d ih => rw [pow_succ]; exact positiveMul _ _ ih qPositive n
  have composedPositive (f : PowerSeries ℚ) (hf : ∀ d, 0 ≤ PowerSeries.coeff d f)
      (n : ℕ) : 0 ≤ PowerSeries.coeff n (substQ f) := by
    rw [substApply,PowerSeries.coeff_subst' hq]
    exact finsum_nonneg (fun d => mul_nonneg (hf d) (qPowerPositive d n))
  have coeffNumber (a : ℕ) [a.AtLeastTwo] (n : ℕ) (f : PowerSeries ℚ) :
      PowerSeries.coeff n ((OfNat.ofNat a : PowerSeries ℚ)*f) =
        (OfNat.ofNat a : ℚ)*PowerSeries.coeff n f :=
    PowerSeries.coeff_C_mul n f (OfNat.ofNat a)
  have coeffConstant (a : ℕ) [a.AtLeastTwo] (n : ℕ) :
      PowerSeries.coeff n (OfNat.ofNat a : PowerSeries ℚ) =
        if n=0 then (OfNat.ofNat a : ℚ) else 0 :=
    PowerSeries.coeff_C n (OfNat.ofNat a : ℚ)
  have constantNumber (a : ℕ) [a.AtLeastTwo] :
      PowerSeries.constantCoeff (OfNat.ofNat a : PowerSeries ℚ) =
        (OfNat.ofNat a : ℚ) := PowerSeries.constantCoeff_C (OfNat.ofNat a : ℚ)
  have dNum (a : ℕ) [a.AtLeastTwo] :
      PowerSeries.derivative ℚ (OfNat.ofNat a : PowerSeries ℚ) = 0 :=
    PowerSeries.derivative_C
  have certificateNonneg (f N : PowerSeries ℚ) (cert : ℕ → ℕ)
      (hcert : signKernel*PowerSeries.mk (fun n => (cert n : ℚ)) = N)
      (hpoly : PowerSeries.derivative ℚ f*(1+PowerSeries.X)^2 = N)
      (hf0 : 0 ≤ PowerSeries.constantCoeff f) :
      ∀ n, 0 ≤ PowerSeries.coeff n (substQ f) := by
    let V : PowerSeries ℚ := PowerSeries.mk (fun n => (cert n : ℚ))
    have fDerivative : PowerSeries.derivative ℚ (substQ f) = substQ V := by
      have hp := congrArg substQ hpoly
      simp only [map_add,map_mul,map_pow,map_one,substX] at hp
      have hc := congrArg substQ hcert
      simp only [map_mul] at hc
      have chain : PowerSeries.derivative ℚ (substQ f) =
          substQ (PowerSeries.derivative ℚ f)*PowerSeries.derivative ℚ q := by
        rw [substApply,substApply]; exact PowerSeries.derivative_subst hq
      have hcalc : substQ signKernel*PowerSeries.derivative ℚ (substQ f) = substQ N := by
        rw [chain]
        linear_combination hp+substQ (PowerSeries.derivative ℚ f)*qDerivative
      have hK : substQ signKernel ≠ 0 := by
        intro he
        have hc0 := congrArg PowerSeries.constantCoeff he
        dsimp [signKernel] at hc0
        simp only [map_sub,map_mul,map_pow,map_one,map_ofNat,substX,q0,
          mul_zero,sub_zero] at hc0
        norm_num at hc0
      exact mul_left_cancel₀ hK (hcalc.trans hc.symm)
    intro n
    rcases n with _ | n
    · have hz : PowerSeries.constantCoeff (substQ (f-PowerSeries.C (PowerSeries.constantCoeff f))) = 0 := by
        rw [substApply]
        exact PowerSeries.constantCoeff_subst_eq_zero q0 _ (by simp)
      simp only [map_sub,substC,map_sub,PowerSeries.constantCoeff_C] at hz
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hf0.trans_eq (sub_eq_zero.mp hz).symm
    · have h := composedPositive V (fun d => by simp [V]) n
      rw [← fDerivative,PowerSeries.coeff_derivative] at h
      exact nonneg_of_mul_nonneg_left h (by positivity : (0 : ℚ) < n+1)
  let pc (p : List ℚ) (n : ℕ) : ℚ := p[n]?.getD 0
  let poly (p : List ℚ) : PowerSeries ℚ := PowerSeries.mk (pc p)
  have poly_coeff (p : List ℚ) (n : ℕ) : PowerSeries.coeff n (poly p) = pc p n :=
    PowerSeries.coeff_mk _ _
  have pc_zero (p : List ℚ) (n : ℕ) (hn : p.length ≤ n) : pc p n = 0 := by
    dsimp only [pc]
    rw [List.getElem?_eq_none hn]
    rfl
  have poly_nil : poly [] = 0 := by
    apply PowerSeries.ext; intro n; simp [poly,pc]
  have poly_cons (u : ℚ) (p : List ℚ) : poly (u::p) = PowerSeries.C u+PowerSeries.X*poly p := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [poly,pc,PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [poly,pc,PowerSeries.coeff_succ_X_mul]
  let pell (s t n : ℕ) : ℕ × ℕ := (fun p : ℕ × ℕ => (p.2,2*p.2+p.1))^[n] (s,t)
  let stream (seed : List ℕ) (s t n : ℕ) : ℕ :=
    if n< seed.length then seed[n]?.getD 0 else (pell s t (n-seed.length)).2
  have stream_tail (seed : List ℕ) (s t n : ℕ) (hn : seed.length ≤ n) :
      stream seed s t (n+2) = 2*stream seed s t (n+1)+stream seed s t n := by
    simp only [stream,if_neg (show ¬n+2< seed.length by omega),
      if_neg (show ¬n+1< seed.length by omega),if_neg (show ¬n< seed.length by omega),
      show n+2-seed.length = (n-seed.length)+2 by omega,
      show n+1-seed.length = (n-seed.length)+1 by omega]
    simp [pell,Function.iterate_succ_apply']
  let nc (p : List ℚ) (n : ℕ) : ℚ :=
    (n+1)*pc p (n+1)+(2*n)*pc p n+((n-1 : ℕ) : ℚ)*pc p (n-1)
  have numerator_coeff (p : List ℚ) (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.derivative ℚ (poly p)*(1+PowerSeries.X)^2) = nc p n := by
    have form : PowerSeries.derivative ℚ (poly p)*(1+PowerSeries.X)^2 =
        PowerSeries.derivative ℚ (poly p)+
        (PowerSeries.X*PowerSeries.derivative ℚ (poly p)+
          PowerSeries.X*PowerSeries.derivative ℚ (poly p))+
        PowerSeries.X^2*PowerSeries.derivative ℚ (poly p) := by ring
    rw [form]
    rcases n with _ | n
    · simp only [map_add,PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_X_pow_mul',
        show ¬(2 ≤ 0) by omega,ite_false,add_zero,poly_coeff,nc]
      rw [PowerSeries.coeff_derivative,poly_coeff]
      norm_num
    rcases n with _ | n
    · simp [poly_coeff,nc,PowerSeries.coeff_derivative,PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul']
      ring
    · simp only [map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',
        show 2 ≤ n+1+1 by omega,ite_true,show n+1+1-2=n by omega,
        PowerSeries.coeff_derivative,poly_coeff,nc,
        show n+1+1-1=n+1 by omega]
      push_cast
      ring
  have finiteCertificate (p : List ℚ) (seed : List ℕ) (s t : ℕ)
      (hl : p.length+1 ≤ seed.length)
      (hb : ∀ n : Fin (seed.length+2),
        (stream seed s t n : ℚ)-
          (if n.val=0 then 0 else 2*(stream seed s t (n-1) : ℚ))-
          (if n.val<2 then 0 else (stream seed s t (n-2) : ℚ)) = nc p n)
      (h0 : 0 ≤ pc p 0) : ∀ n, 0 ≤ PowerSeries.coeff n (substQ (poly p)) := by
    let cert := stream seed s t
    let V : PowerSeries ℚ := PowerSeries.mk (fun n => (cert n : ℚ))
    have hcert : signKernel*V = PowerSeries.derivative ℚ (poly p)*(1+PowerSeries.X)^2 := by
      have form : signKernel*V = V-(PowerSeries.X*V+PowerSeries.X*V)-PowerSeries.X^2*V := by
        dsimp only [signKernel]; ring
      rw [form]
      apply PowerSeries.ext
      intro n
      rw [numerator_coeff]
      have eqn : (cert n : ℚ)-(if n=0 then 0 else 2*(cert (n-1) : ℚ))-
          (if n<2 then 0 else (cert (n-2) : ℚ)) = nc p n := by
        by_cases hn : n< seed.length+2
        · exact hb ⟨n,hn⟩
        · have hs := stream_tail seed s t (n-2) (by omega)
          rw [show n-2+2=n by omega,show n-2+1=n-1 by omega] at hs
          have hN : nc p n = 0 := by
            simp only [nc,pc_zero p (n+1) (by omega),pc_zero p n (by omega),
              pc_zero p (n-1) (by omega),mul_zero,add_zero]
          rw [hN,if_neg (show n ≠ 0 by omega),if_neg (show ¬n<2 by omega)]
          dsimp only [cert]
          rw [hs]
          push_cast
          ring
      rcases n with _ | n
      · simpa [V,cert,PowerSeries.coeff_zero_eq_constantCoeff] using eqn
      rcases n with _ | n
      · simpa [V,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',two_mul] using eqn
      · simpa [V,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',
          show 2 ≤ n+1+1 by omega,show n+1+1-2=n by omega,
          show n+1+1-1=n+1 by omega,show n+1+1 ≠ 0 by omega,two_mul] using eqn
    exact certificateNonneg (poly p) _ cert hcert rfl
      (by simpa [poly,PowerSeries.constantCoeff_mk] using h0)
  let t (r : ℕ) : PowerSeries ℚ := PowerSeries.coeff r M
  have t0 : t 0 = 1 := M0
  have t1 : t 1 = a := M1
  have t2 : t 2 = PowerSeries.X+12*PowerSeries.X^2+15*PowerSeries.X^3+5*PowerSeries.X^4 := by
    have h := recurrence 0
    norm_num only at h
    change (4 : ℚ) • t 2 = (5 : ℚ) • (a*t 1)+
      (1 : ℚ) • (c*t 0) at h
    rw [t1,t0] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (4 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t3 : t 3 = 9*PowerSeries.X^2+60*PowerSeries.X^3+99*PowerSeries.X^4+63*PowerSeries.X^5+14*PowerSeries.X^6 := by
    have h := recurrence 1
    norm_num only at h
    change (5 : ℚ) • t 3 = (7 : ℚ) • (a*t 2)+
      (2 : ℚ) • (c*t 1) at h
    rw [t2,t1] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (5 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t4 : t 4 = 2*PowerSeries.X^2+66*PowerSeries.X^3+345*PowerSeries.X^4+658*PowerSeries.X^5+588*PowerSeries.X^6+252*PowerSeries.X^7+42*PowerSeries.X^8 := by
    have h := recurrence 2
    norm_num only at h
    change (6 : ℚ) • t 4 = (9 : ℚ) • (a*t 3)+
      (3 : ℚ) • (c*t 2) at h
    rw [t3,t2] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (6 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t5 : t 5 = 30*PowerSeries.X^3+470*PowerSeries.X^4+2163*PowerSeries.X^5+4500*PowerSeries.X^6+4980*PowerSeries.X^7+3060*PowerSeries.X^8+990*PowerSeries.X^9+132*PowerSeries.X^10 := by
    have h := recurrence 3
    norm_num only at h
    change (7 : ℚ) • t 5 = (11 : ℚ) • (a*t 4)+
      (4 : ℚ) • (c*t 3) at h
    rw [t4,t3] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (7 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t6 : t 6 = 5*PowerSeries.X^3+315*PowerSeries.X^4+3375*PowerSeries.X^5+14364*PowerSeries.X^6+31671*PowerSeries.X^7+40635*PowerSeries.X^8+31680*PowerSeries.X^9+14850*PowerSeries.X^10+3861*PowerSeries.X^11+429*PowerSeries.X^12 := by
    have h := recurrence 4
    norm_num only at h
    change (8 : ℚ) • t 6 = (13 : ℚ) • (a*t 5)+
      (5 : ℚ) • (c*t 4) at h
    rw [t5,t4] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (8 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t7 : t 7 = 105*PowerSeries.X^4+2905*PowerSeries.X^5+24633*PowerSeries.X^6+99396*PowerSeries.X^7+228515*PowerSeries.X^8+326865*PowerSeries.X^9+302610*PowerSeries.X^10+182182*PowerSeries.X^11+69069*PowerSeries.X^12+15015*PowerSeries.X^13+1430*PowerSeries.X^14 := by
    have h := recurrence 5
    norm_num only at h
    change (9 : ℚ) • t 7 = (15 : ℚ) • (a*t 6)+
      (6 : ℚ) • (c*t 5) at h
    rw [t6,t5] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (9 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t8 : t 8 = 14*PowerSeries.X^4+1428*PowerSeries.X^5+25284*PowerSeries.X^6+182812*PowerSeries.X^7+709515*PowerSeries.X^8+1683660*PowerSeries.X^9+2618000*PowerSeries.X^10+2762760*PowerSeries.X^11+1999998*PowerSeries.X^12+980980*PowerSeries.X^13+312312*PowerSeries.X^14+58344*PowerSeries.X^15+4862*PowerSeries.X^16 := by
    have h := recurrence 6
    norm_num only at h
    change (10 : ℚ) • t 8 = (17 : ℚ) • (a*t 7)+
      (7 : ℚ) • (c*t 6) at h
    rw [t7,t6] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (10 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t9 : t 9 = 378*PowerSeries.X^5+16128*PowerSeries.X^6+213948*PowerSeries.X^7+1377540*PowerSeries.X^8+5189745*PowerSeries.X^9+12624930*PowerSeries.X^10+20975760*PowerSeries.X^11+24550344*PowerSeries.X^12+20506122*PowerSeries.X^13+12186720*PowerSeries.X^14+5044104*PowerSeries.X^15+1384344*PowerSeries.X^16+226746*PowerSeries.X^17+16796*PowerSeries.X^18 := by
    have h := recurrence 7
    norm_num only at h
    change (11 : ℚ) • t 9 = (19 : ℚ) • (a*t 8)+
      (8 : ℚ) • (c*t 7) at h
    rw [t8,t7] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (11 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t10 : t 10 = 42*PowerSeries.X^5+6300*PowerSeries.X^6+165060*PowerSeries.X^7+1785000*PowerSeries.X^8+10520775*PowerSeries.X^9+38714940*PowerSeries.X^10+96087225*PowerSeries.X^11+168488775*PowerSeries.X^12+214520670*PowerSeries.X^13+201026280*PowerSeries.X^14+138895848*PowerSeries.X^15+70012800*PowerSeries.X^16+25068030*PowerSeries.X^17+6046560*PowerSeries.X^18+881790*PowerSeries.X^19+58786*PowerSeries.X^20 := by
    have h := recurrence 8
    norm_num only at h
    change (12 : ℚ) • t 10 = (21 : ℚ) • (a*t 9)+
      (9 : ℚ) • (c*t 8) at h
    rw [t9,t8] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (12 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t11 : t 11 = 1386*PowerSeries.X^6+84084*PowerSeries.X^7+1593900*PowerSeries.X^8+14790600*PowerSeries.X^9+81304575*PowerSeries.X^10+293536620*PowerSeries.X^11+740668005*PowerSeries.X^12+1358232645*PowerSeries.X^13+1854551160*PowerSeries.X^14+1910878200*PowerSeries.X^15+1492183704*PowerSeries.X^16+878983776*PowerSeries.X^17+384683310*PowerSeries.X^18+121370480*PowerSeries.X^19+26114550*PowerSeries.X^20+3432198*PowerSeries.X^21+208012*PowerSeries.X^22 := by
    have h := recurrence 9
    norm_num only at h
    change (13 : ℚ) • t 11 = (23 : ℚ) • (a*t 10)+
      (10 : ℚ) • (c*t 9) at h
    rw [t10,t9] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (13 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t12 : t 12 = 132*PowerSeries.X^6+27324*PowerSeries.X^7+989010*PowerSeries.X^8+14838120*PowerSeries.X^9+122200650*PowerSeries.X^10+634858290*PowerSeries.X^11+2256136155*PowerSeries.X^12+5772236850*PowerSeries.X^13+10992849120*PowerSeries.X^14+15923379120*PowerSeries.X^15+17770621968*PowerSeries.X^16+15365843856*PowerSeries.X^17+10281884580*PowerSeries.X^18+5278123620*PowerSeries.X^19+2041091910*PowerSeries.X^20+575628636*PowerSeries.X^21+111791592*PowerSeries.X^22+13372200*PowerSeries.X^23+742900*PowerSeries.X^24 := by
    have h := recurrence 10
    norm_num only at h
    change (14 : ℚ) • t 12 = (25 : ℚ) • (a*t 11)+
      (11 : ℚ) • (c*t 10) at h
    rw [t11,t10] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (14 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t13 : t 13 = 5148*PowerSeries.X^7+420420*PowerSeries.X^8+10741302*PowerSeries.X^9+134841564*PowerSeries.X^10+1008972822*PowerSeries.X^11+5002605270*PowerSeries.X^12+17543250585*PowerSeries.X^13+45416116824*PowerSeries.X^14+89335759968*PowerSeries.X^15+136126237104*PowerSeries.X^16+162646618992*PowerSeries.X^17+153343784880*PowerSeries.X^18+114179762268*PowerSeries.X^19+66828277516*PowerSeries.X^20+30397997058*PowerSeries.X^21+10529983464*PowerSeries.X^22+2684840600*PowerSeries.X^23+475158840*PowerSeries.X^24+52151580*PowerSeries.X^25+2674440*PowerSeries.X^26 := by
    have h := recurrence 11
    norm_num only at h
    change (15 : ℚ) • t 13 = (27 : ℚ) • (a*t 12)+
      (12 : ℚ) • (c*t 11) at h
    rw [t12,t11] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (15 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  have t14 : t 14 = 429*PowerSeries.X^7+117117*PowerSeries.X^8+5585580*PowerSeries.X^9+110564454*PowerSeries.X^10+1205458254*PowerSeries.X^11+8336243916*PowerSeries.X^12+39739102221*PowerSeries.X^13+137784970800*PowerSeries.X^14+360341005563*PowerSeries.X^15+728942670183*PowerSeries.X^16+1160596302138*PowerSeries.X^17+1471103483850*PowerSeries.X^18+1494271193415*PowerSeries.X^19+1218939672951*PowerSeries.X^20+796779372246*PowerSeries.X^21+414387569596*PowerSeries.X^22+169215941895*PowerSeries.X^23+53085962475*PowerSeries.X^24+12351232530*PowerSeries.X^25+2007835830*PowerSeries.X^26+203591745*PowerSeries.X^27+9694845*PowerSeries.X^28 := by
    have h := recurrence 12
    norm_num only at h
    change (16 : ℚ) • t 14 = (29 : ℚ) • (a*t 13)+
      (13 : ℚ) • (c*t 12) at h
    rw [t13,t12] at h
    simp only [Algebra.smul_def,map_ofNat,map_one] at h
    dsimp only [a,c] at h
    apply mul_left_cancel₀ (show (16 : PowerSeries ℚ) ≠ 0 by
      intro hz
      have hc := congrArg PowerSeries.constantCoeff hz
      norm_num [constantNumber] at hc)
    linear_combination h
  let P0 : PowerSeries ℚ := poly [1, 4, 2, -8, -6, 11, 15, 5]
  have pos0 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P0) := by
    exact finiteCertificate
      [1, 4, 2, -8, -6, 11, 15, 5]

      [4, 20, 32, 16, 47, 286, 889, 2224, 5372, 12968]
      12968 31308 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P1 : PowerSeries ℚ := poly [0, 4, 17, 12, -36, -49, 32, 95, 63, 14]
  have pos1 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P1) := by
    exact finiteCertificate
      [0, 4, 17, 12, -36, -49, 32, 95, 63, 14]

      [4, 50, 212, 436, 587, 1168, 3727, 10648, 26822, 65048, 157044, 379136]
      379136 915316 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P2 : PowerSeries ℚ := poly [0, 1, 22, 86, 75, -170, -339, 23, 546, 574, 252, 42]
  have pos2 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P2) := by
    exact finiteCertificate
      [0, 1, 22, 86, 75, -170, -339, 23, 546, 574, 252, 42]

      [1, 48, 444, 1796, 4044, 6450, 12187, 33480, 93210, 237120, 578118, 1396800, 3372180,
       8141160]
      8141160 19654500 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P3 : PowerSeries ℚ := poly
      [0, 0, 11, 135, 485, 489, -832, -2254, -794, 2882, 4536, 3012, 990, 132]
  have pos3 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P3) := by
    exact finiteCertificate
      [0, 0, 11, 135, 485, 489, -832, -2254, -794, 2882, 4536, 3012, 990, 132]

      [0, 22, 493, 3780, 14783, 35184, 61834, 115952, 291194, 789224, 2019432, 4951592,
       11981224, 28929352, 69841644, 168612640]
      168612640 407066924 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P4 : PowerSeries ℚ := poly
      [0, 0, 2, 98, 878, 2949, 3317, -4123, -14870, -10419, 13437, 32937, 29931, 14685, 3861,
       429]
  have pos4 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P4) := by
    exact finiteCertificate
      [0, 0, 2, 98, 878, 2949, 3317, -4123, -14870, -10419, 13437, 32937, 29931, 14685, 3861,
       429]

      [0, 4, 310, 4728, 31829, 121290, 300097, 564704, 1068953, 2530478, 6667185, 17083004,
       42104749, 102087538, 246585273, 595325008, 1437241724, 3469808456]
      3469808456 8376858636 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P5 : PowerSeries ℚ := poly
      [0, 0, 0, 35, 815, 5938, 18947, 23261, -20039, -98273, -99480, 46898, 224444, 267234,
       175318, 68497, 15015, 1430]
  have pos5 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P5) := by
    exact finiteCertificate
      [0, 0, 0, 35, 815, 5938, 18947, 23261, -20039, -98273, -99480, 46898, 224444, 267234,
       175318, 68497, 15015, 1430]

      [0, 0, 105, 3680, 43780, 267562, 998785, 2544156, 5044843, 9709816, 22106296, 56652692,
       144788256, 358325068, 870848793, 2104772256, 5081925550, 12268912216, 29619774292,
       71508460800]
      71508460800 172636695892 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P6 : PowerSeries ℚ := poly
      [0, 0, 0, 5, 425, 6586, 41369, 126966, 167619, -90354, -652095, -851382, -2871, 1439559,
       2220933, 1841268, 954096, 310310, 58344, 4862]
  have pos6 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P6) := by
    exact finiteCertificate
      [0, 0, 0, 5, 425, 6586, 41369, 126966, 167619, -90354, -652095, -851382, -2871, 1439559,
       2220933, 1841268, 954096, 310310, 58344, 4862]

      [0, 0, 15, 1760, 39880, 397294, 2252588, 8269160, 21548388, 44559566, 87447232,
       194168224, 485063841, 1232783050, 3059149352, 7452678392, 18027931498, 43535407656,
       105106214842, 253749072288, 612604451796, 1478957975880]
      1478957975880 3570520403556 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P7 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 119, 4438, 52563, 295179, 879534, 1235037, -325272, -4341768, -6919971,
       -2376798, 8575164, 17488458, 17757597, 11486774, 4938908, 1377272, 226746, 16796]
  have pos7 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P7) := by
    exact finiteCertificate
      [0, 0, 0, 0, 119, 4438, 52563, 295179, 879534, 1235037, -325272, -4341768, -6919971,
       -2376798, 8575164, 17488458, 17757597, 11486774, 4938908, 1377272, 226746, 16796]

      [0, 0, 0, 476, 24094, 408898, 3561089, 19015232, 68845683, 182720816, 391137760,
       783185068, 1712770770, 4183942504, 10552188866, 26217147824, 64012329646, 155005379328,
       374422332316, 903995815560, 2182449554160, 5268900164232, 12720250235340, 30709400634912]
      30709400634912 74139051505164 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P8 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 14, 1820, 42812, 417564, 2148445, 6258520, 9268638, -235420, -28947268,
       -54680355, -33688811, 45465043, 131564628, 161033288, 125380372, 66966536, 24656528,
       6021366, 881790, 58786]
  have pos8 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P8) := by
    exact finiteCertificate
      [0, 0, 0, 0, 14, 1820, 42812, 417564, 2148445, 6258520, 9268638, -235420, -28947268,
       -54680355, -33688811, 45465043, 131564628, 161033288, 125380372, 66966536, 24656528,
       6021366, 881790, 58786]

      [0, 0, 0, 56, 9324, 293832, 4042780, 31669720, 161006968, 576210956, 1552538700,
       3421428280, 6987226593, 15155181666, 36325434247, 90803392144, 225561828172,
       551764061024, 1337613573692, 3232285914032, 7804570475746, 18842192292836,
       45489121660942, 109820457718256, 265130038449532, 640080534617320]
      640080534617320 1545291107684172 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P9 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 0, 420, 22806, 394170, 3315294, 15903282, 45529707, 70635300, 12840024,
       -192668499, -424787574, -361201797, 186556155, 947225808, 1392417470, 1275103700,
       814098244, 371560466, 119760648, 26024110, 3432198, 208012]
  have pos9 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P9) := by
    exact finiteCertificate
      [0, 0, 0, 0, 0, 420, 22806, 394170, 3315294, 15903282, 45529707, 70635300, 12840024,
       -192668499, -424787574, -361201797, 186556155, 947225808, 1392417470, 1275103700,
       814098244, 371560466, 119760648, 26024110, 3432198, 208012]

      [0, 0, 0, 0, 2100, 145236, 3327534, 38977872, 280216710, 1367489790, 4845908268,
       13222660284, 29871687225, 62163708012, 134382333735, 317130194016, 785297330508,
       1947978945444, 4771712059352, 11581202484088, 27998710697374, 67613146117544,
       163238673725290, 394094407784192, 951428257794008, 2296951016145560, 5545330295285428,
       13387611606716416]
      13387611606716416 32320553508718260 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P10 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 0, 42, 7728, 255354, 3524364, 26365713, 119441622, 337411320, 545345325,
       198254520, -1274963205, -3263334537, -3463486518, 156194406, 6496181916, 11575468232,
       12288540814, 9141949104, 4972499082, 1985020402, 569328844, 111464716, 13372200, 742900]
  have pos10 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P10) := by
    exact finiteCertificate
      [0, 0, 0, 0, 0, 42, 7728, 255354, 3524364, 26365713, 119441622, 337411320, 545345325,
       198254520, -1274963205, -3263334537, -3463486518, 156194406, 6496181916, 11575468232,
       12288540814, 9141949104, 4972499082, 1985020402, 569328844, 111464716, 13372200, 742900]

      [0, 0, 0, 0, 210, 47208, 1975050, 35813544, 369070857, 2471149224, 11649017682,
       40930793748, 112887726258, 260555522814, 551927092851, 1193244403248, 2781289617618,
       6822649738488, 16883040844880, 41391301311832, 100569099928696, 243268628827676,
       587562783944086, 1418608566526400, 3424855686868544, 8268339525068744,
       19961538239036632, 48191416390935808, 116344371040966548, 280880158472868904]
      280880158472868904 678104687986704356 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P11 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 0, 0, 1518, 112794, 2663364, 30915258, 210281313, 908478981, 2540081325,
       4257474579, 2231412522, -8341293264, -24868718886, -31298602224, -8744865246,
       41844884906, 92932673042, 113468629318, 96642021192, 60999233468, 28980588432,
       10291988020, 2660176320, 473970200, 52151580, 2674440]
  have pos11 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P11) := by
    exact finiteCertificate
      [0, 0, 0, 0, 0, 0, 1518, 112794, 2663364, 30915258, 210281313, 908478981, 2540081325,
       4257474579, 2231412522, -8341293264, -24868718886, -31298602224, -8744865246,
       41844884906, 92932673042, 113468629318, 96642021192, 60999233468, 28980588432,
       10291988020, 2660176320, 473970200, 52151580, 2674440]

      [0, 0, 0, 0, 0, 9108, 825990, 24556224, 371579142, 3448309194, 21745329903, 99509295612,
       347066311245, 966057008364, 2271887649156, 4892933781888, 10604760571812,
       24482995373292, 59518912744946, 146812172376024, 360038458447566, 875639549629576,
       2119355630224608, 5119978433406912, 12362363847353432, 29845985426221464,
       72054743125860900, 173955567897162624, 419965894715428788, 1013887358943381960,
       2447740612679751468, 5909368584302884896]
      5909368584302884896 14266477781285521260 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P12 : PowerSeries ℚ := poly [0, 3, 5, -7, -12, 8, 17, 6]
  have pos12 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P12) := by
    exact finiteCertificate
      [0, 3, 5, -7, -12, 8, 17, 6]

      [3, 22, 49, 40, 52, 278, 894, 2252, 5440, 13132]
      13132 31704 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P13 : PowerSeries ℚ := poly [0, 1, 13, 24, -18, -60, 6, 86, 65, 15]
  have pos13 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P13) := by
    exact finiteCertificate
      [0, 1, 13, 24, -18, -60, 6, 86, 65, 15]

      [1, 30, 186, 500, 814, 1492, 4172, 11596, 29141, 70668, 170612, 411892]
      411892 994396 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P14 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 0, 0, 0, 5148, 420420, 10715562, 132729168, 954456360, 4309457958,
       12294832839, 19237159422, -1792500309, -91989325278, -249594489906, -363289217292,
       -253626779796, 148916577628, 673196278326, 1018678256596, 1015492013406, 744717961572,
       415269074064, 177029088056, 57017901876, 13472640080, 2208195960, 224652960, 10697760]
  have pos14 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P14) := by
    exact finiteCertificate
      [0, 0, 0, 0, 0, 0, 0, 5148, 420420, 10715562, 132729168, 954456360, 4309457958,
       12294832839, 19237159422, -1792500309, -91989325278, -249594489906, -363289217292,
       -253626779796, 148916577628, 673196278326, 1018678256596, 1015492013406, 744717961572,
       415269074064, 177029088056, 57017901876, 13472640080, 2208195960, 224652960, 10697760]

      [0, 0, 0, 0, 0, 0, 36036, 3507504, 110253858, 1747550376, 16855397988, 109497173448,
       509608582743, 1769413720152, 4720021809135, 9953173356612, 17412716280426,
       28281358144956, 51835005603300, 118752677360612, 304615236458366, 781646647164708,
       1950223812231190, 4769091056966604, 11557890431479792, 27928111360996572,
       67435239876254100, 162806650070417772, 393050898005967616, 948908958131229724,
       2290868892116918064, 5530646749767915772, 13352162391984380168, 32234971533736676108]
      32234971533736676108 77822105459457732384 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let P15 : PowerSeries ℚ := poly
      [0, 0, 0, 0, 0, 0, 0, 429, 117117, 5583435, 109978011, 1177298694, 7772954904,
       33524663991, 94378563756, 152648013966, 15378908253, -644899078287, -1908625644507,
       -3053409741063, -2642750307225, 262564931031, 4800152929663, 8597480830653,
       9678312181369, 7993931309143, 5071589046225, 2505121433899, 960647593065, 281417614695,
       60996287385, 9233504100, 872536050, 38779380]
  have pos15 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ P15) := by
    exact finiteCertificate
      [0, 0, 0, 0, 0, 0, 0, 429, 117117, 5583435, 109978011, 1177298694, 7772954904,
       33524663991, 94378563756, 152648013966, 15378908253, -644899078287, -1908625644507,
       -3053409741063, -2642750307225, 262564931031, 4800152929663, 8597480830653,
       9678312181369, 7993931309143, 5071589046225, 2505121433899, 960647593065, 281417614695,
       60996287385, 9233504100, 872536050, 38779380]

      [0, 0, 0, 0, 0, 0, 3003, 948948, 54028689, 1310225202, 17874575862, 157335187152,
       967866785379, 4379285373108, 15094578158136, 40715244532992, 88343628166827,
       161366733135810, 273388501825119, 504903898880028, 1124985365767629, 2818650715826674,
       7176749448982819, 17905516588807792, 43849931953137709, 106369217868095066,
       257119576881175389, 620902407635684060, 1499053987807296577, 3619055433493156894,
       8737176961920306720, 21093411787620799684, 50924000880522559928, 122941413579146512220,
       296806828040095303908, 716555069659337120036]
      716555069659337120036 1729916967358769543980 (by decide)
      (by dsimp only [pc,nc,stream,pell]; decide +kernel) (by decide)
  let E1 : PowerSeries ℚ := (1+PowerSeries.X)^2*
    (1-PowerSeries.X-2*PowerSeries.X^2+3*PowerSeries.X^3)
  let E2 : PowerSeries ℚ := (1+PowerSeries.X)^2*
    (1-2*PowerSeries.X-2*PowerSeries.X^2+4*PowerSeries.X^3)
  let G (r : ℕ) : PowerSeries ℚ := (1+PowerSeries.X)^2*(t r+t (r+1))-
    PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)*(t r+2*t (r+1)+t (r+2))
  have aPositive : ∀ n, 0 ≤ PowerSeries.coeff n (substQ a) := by
    apply composedPositive
    intro n
    have h : a = 3*PowerSeries.X+2*PowerSeries.X^2 := by dsimp only [a]; ring
    rw [h]
    simp only [map_add,coeffNumber,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num
  have cPositive : ∀ n, 0 ≤ PowerSeries.coeff n (substQ c) := by
    apply composedPositive
    intro n
    have h : c = 4*PowerSeries.X+3*PowerSeries.X^2 := by dsimp only [c]; ring
    rw [h]
    simp only [map_add,coeffNumber,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num
  have propagate (F : PowerSeries ℚ) (start : ℕ)
      (hs0 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ (F*t start)))
      (hs1 : ∀ n, 0 ≤ PowerSeries.coeff n (substQ (F*t (start+1)))) :
      ∀ r, start ≤ r → ∀ n, 0 ≤ PowerSeries.coeff n (substQ (F*t r)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr n
      by_cases h0 : r=start
      · subst r; exact hs0 n
      by_cases h1 : r=start+1
      · subst r; exact hs1 n
      have hprev : ∀ d, 0 ≤ PowerSeries.coeff d (substQ (F*t (r-1))) :=
        ih (r-1) (by omega) (by omega)
      have hprev2 : ∀ d, 0 ≤ PowerSeries.coeff d (substQ (F*t (r-2))) :=
        ih (r-2) (by omega) (by omega)
      have hrec := recurrence (r-2)
      have scaled : ((r-2 : ℕ)+4 : ℚ) • (F*t r) =
          (2*(r-2 : ℕ)+5 : ℚ) • (a*(F*t (r-1)))+
          ((r-2 : ℕ)+1 : ℚ) • (c*(F*t (r-2))) := by
        change ((r-2 : ℕ)+4 : ℚ) • t (r-2+2) =
          (2*(r-2 : ℕ)+5 : ℚ) • (a*t (r-2+1))+
          ((r-2 : ℕ)+1 : ℚ) • (c*t (r-2)) at hrec
        rw [show r-2+2=r by omega,show r-2+1=r-1 by omega] at hrec
        simp only [Algebra.smul_def] at hrec ⊢
        linear_combination F*hrec
      have h := congrArg (fun f => PowerSeries.coeff n (substQ f)) scaled
      simp only [map_add,map_smul,PowerSeries.coeff_smul,smul_eq_mul] at h
      have ha : 0 ≤ PowerSeries.coeff n (substQ (a*(F*t (r-1)))) := by
        rw [map_mul]; exact positiveMul _ _ aPositive hprev n
      have hc : 0 ≤ PowerSeries.coeff n (substQ (c*(F*t (r-2)))) := by
        rw [map_mul]; exact positiveMul _ _ cPositive hprev2 n
      have hh : 0 ≤ ((r-2 : ℕ)+4 : ℚ)*PowerSeries.coeff n (substQ (F*t r)) := by
        rw [h]; exact add_nonneg (mul_nonneg (by positivity) ha) (mul_nonneg (by positivity) hc)
      exact nonneg_of_mul_nonneg_right hh (by positivity)
  have tPositive : ∀ r n, 0 ≤ PowerSeries.coeff n (substQ (t r)) := by
    have h := propagate 1 0
      (by intro n; simp only [one_mul,t0,map_one,PowerSeries.coeff_one]; split_ifs <;> norm_num)
      (by simpa only [one_mul,Nat.zero_add,t1] using aPositive)
    intro r n
    simpa only [one_mul] using h r (by omega) n
  have seedE11 : E1*t 1 = P12 := by rw [t1]; norm_num only [E1,P12,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]; ring
  have seedE12 : E1*t 2 = P13 := by rw [t2]; norm_num only [E1,P13,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]; ring
  have seedE213 : E2*t 13 = P14 := by rw [t13]; norm_num only [E2,P14,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]; ring
  have seedE214 : E2*t 14 = P15 := by rw [t14]; norm_num only [E2,P15,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]; ring
  have E1Positive := propagate E1 1 (by rw [seedE11]; exact pos12)
    (by rw [seedE12]; exact pos13)
  have E2Positive := propagate E2 13 (by rw [seedE213]; exact pos14)
    (by rw [seedE214]; exact pos15)
  have GReduction (r : ℕ) : (r+4 : ℚ) • G r =
      (r+4 : ℚ) • (E1*t r+E2*t (r+1))+
      (3 : ℚ) • (PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)*
        (c*t r+a*t (r+1))) := by
    have hrec := recurrence r
    change (r+4 : ℚ) • t (r+2) = (2*r+5 : ℚ) • (a*t (r+1))+
      (r+1 : ℚ) • (c*t r) at hrec
    simp only [Algebra.smul_def,map_add,map_mul,map_natCast,map_ofNat,map_one] at hrec ⊢
    dsimp only [G,E1,E2,a,c] at hrec ⊢
    linear_combination -PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)*hrec
  have lastPositive (r n : ℕ) : 0 ≤ PowerSeries.coeff n
      (substQ (PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)*(c*t r+a*t (r+1)))) := by
    have hP : substQ (PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X)) =
        PowerSeries.X*(1+q)^2 := by
      simp only [map_mul,map_sub,map_add,map_one,substX]
      linear_combination -(1+q)*timeRelation
    simp only [map_mul,map_add,hP]
    have ht : ∀ d, 0 ≤ PowerSeries.coeff d
        (substQ c*substQ (t r)+substQ a*substQ (t (r+1))) := by
      intro d
      rw [map_add]
      exact add_nonneg (positiveMul _ _ cPositive (tPositive r) d)
        (positiveMul _ _ aPositive (tPositive (r+1)) d)
    have hq1 : ∀ d, 0 ≤ PowerSeries.coeff d (1+q) := by
      intro d; simp only [map_add,PowerSeries.coeff_one]
      split_ifs <;> linarith [qPositive d]
    have hsq : ∀ d, 0 ≤ PowerSeries.coeff d ((1+q)^2) := by
      rw [pow_two]; exact positiveMul _ _ hq1 hq1
    have hx : ∀ d, 0 ≤ PowerSeries.coeff d (PowerSeries.X : PowerSeries ℚ) := by
      intro d; simp only [PowerSeries.coeff_X]; split_ifs <;> norm_num
    exact positiveMul _ _ (positiveMul _ _ hx hsq) ht n
  have GTail (r : ℕ) (hr : 12 ≤ r) (n : ℕ) :
      0 ≤ PowerSeries.coeff n (substQ (G r)) := by
    have h := congrArg (fun f => PowerSeries.coeff n (substQ f)) (GReduction r)
    simp only [map_add,map_smul,PowerSeries.coeff_smul,smul_eq_mul] at h
    have he1 := E1Positive r (by omega) n
    have he2 := E2Positive (r+1) (by omega) n
    have hl := lastPositive r n
    have hn : 0 ≤ (r+4 : ℚ)*PowerSeries.coeff n (substQ (G r)) := by
      rw [h]
      exact add_nonneg (mul_nonneg (by positivity) (add_nonneg he1 he2))
        (mul_nonneg (by norm_num) hl)
    exact nonneg_of_mul_nonneg_right hn (by positivity)
  have small0 : G 0 = P0 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t0,t1,t2]
    norm_num only [P0,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small1 : G 1 = P1 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t1,t2,t3]
    norm_num only [P1,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small2 : G 2 = P2 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t2,t3,t4]
    norm_num only [P2,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small3 : G 3 = P3 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t3,t4,t5]
    norm_num only [P3,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small4 : G 4 = P4 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t4,t5,t6]
    norm_num only [P4,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small5 : G 5 = P5 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t5,t6,t7]
    norm_num only [P5,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small6 : G 6 = P6 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t6,t7,t8]
    norm_num only [P6,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small7 : G 7 = P7 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t7,t8,t9]
    norm_num only [P7,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small8 : G 8 = P8 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t8,t9,t10]
    norm_num only [P8,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small9 : G 9 = P9 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t9,t10,t11]
    norm_num only [P9,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small10 : G 10 = P10 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t10,t11,t12]
    norm_num only [P10,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have small11 : G 11 = P11 := by
    norm_num only [G,Nat.reduceAdd]
    rw [t11,t12,t13]
    norm_num only [P11,a,poly_cons,poly_nil,map_ofNat,map_one,map_zero,map_neg]
    ring
  have GPositive (r n : ℕ) : 0 ≤ PowerSeries.coeff n (substQ (G r)) := by
    by_cases hr : r ≤ 11
    · interval_cases r
      · rw [small0]; exact pos0 n
      · rw [small1]; exact pos1 n
      · rw [small2]; exact pos2 n
      · rw [small3]; exact pos3 n
      · rw [small4]; exact pos4 n
      · rw [small5]; exact pos5 n
      · rw [small6]; exact pos6 n
      · rw [small7]; exact pos7 n
      · rw [small8]; exact pos8 n
      · rw [small9]; exact pos9 n
      · rw [small10]; exact pos10 n
      · rw [small11]; exact pos11 n
    · exact GTail r (by omega) n
  intro r n
  change 0 ≤ PowerSeries.coeff n (PowerSeries.subst q (G r))
  rw [← substApply]
  exact GPositive r n

#print axioms actual_q_record_newton_nonnegative

end D5.S1.Words.Patterns.Separable.RecordNewtonPositivity
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/RecordTransport.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/RecordTransport
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/RecordTransport
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fin.Rev]
   utility: none
   digest: Actual four-record transports and all rising comparisons through record three. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.RecordTransport

open D5.S1.Words.Patterns.Separable.RecordPeak
open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open D5.S1.Words.Patterns.Separable.ProperCut (pattern2413 pattern3142)

def IsLeftMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, j < i → π j < π i

def IsLeftMinimum {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, j < i → π i < π j

def IsRightMinimum {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, i < j → π i < π j

noncomputable def lmax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (IsLeftMaximum π)).card

noncomputable def lmin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (IsLeftMinimum π)).card

noncomputable def rmin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (IsRightMinimum π)).card

noncomputable def allStatCount (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ) (k : ℕ) : ℕ :=
  Nat.card {π : Avoider n // stat π.val = k}

/-- Positive length is part of the irreducible class. -/
noncomputable def irreducibleCount (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ)
    (k : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {π : Indecomposable false n // stat π.val.val = k}

noncomputable def reducibleCount (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ)
    (k : ℕ) : ℕ :=
  Nat.card {π : ProperSigned false n // stat π.val.val = k}

/-- Actual symmetry of the four record fibers, including the singleton
correction, and the complete rising side at every length at least four. -/
theorem actual_four_record_transports_and_rising :
    (∀ n k,
      irreducibleCount n lmin k = irreducibleCount n rmax k ∧
      reducibleCount n lmax k + (if n = 1 ∧ k = 1 then 1 else 0) =
        irreducibleCount n rmax k ∧
      reducibleCount n rmin k + (if n = 1 ∧ k = 1 then 1 else 0) =
        irreducibleCount n rmax k) ∧
    (∀ n, 0 < n →
      irreducibleCount n rmax 0 = 0 ∧ irreducibleCount n lmin 0 = 0 ∧
      reducibleCount n lmax 0 = 0 ∧ reducibleCount n rmin 0 = 0) ∧
    (∀ n, 2 ≤ n →
      irreducibleCount n rmax 1 = 0 ∧ irreducibleCount n lmin 1 = 0 ∧
      reducibleCount n lmax 1 = 0 ∧ reducibleCount n rmin 1 = 0) ∧
    (∀ n, 4 ≤ n → ∀ k, k < 3 →
      irreducibleCount n rmax k ≤ irreducibleCount n rmax (k + 1) ∧
      irreducibleCount n lmin k ≤ irreducibleCount n lmin (k + 1) ∧
      reducibleCount n lmax k ≤ reducibleCount n lmax (k + 1) ∧
      reducibleCount n rmin k ≤ reducibleCount n rmin (k + 1)) ∧
    (∀ n k, allStatCount n lmin k = allCount n k ∧
      allStatCount n lmax k = allCount n k ∧
      allStatCount n rmin k = allCount n k) := by
  classical
  have complementPatterns :
      (∀ i, (pattern2413 i).rev = pattern3142 i) ∧
      (∀ i, (pattern3142 i).rev = pattern2413 i) := by decide
  have reversePatterns :
      (∀ i, pattern2413 i.rev = pattern3142 i) ∧
      (∀ i, pattern3142 i.rev = pattern2413 i) := by decide
  let complement {n : ℕ} (π : Avoider n) : Avoider n :=
    ⟨π.val.trans Fin.revPerm, by
      constructor
      · rintro ⟨embedding, order⟩
        apply π.property.2
        refine ⟨embedding, fun i j => ?_⟩
        rw [← complementPatterns.1 i, ← complementPatterns.1 j, Fin.rev_lt_rev]
        simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using order j i
      · rintro ⟨embedding, order⟩
        apply π.property.1
        refine ⟨embedding, fun i j => ?_⟩
        rw [← complementPatterns.2 i, ← complementPatterns.2 j, Fin.rev_lt_rev]
        simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using order j i⟩
  let reverse {n : ℕ} (π : Avoider n) : Avoider n :=
    ⟨Fin.revPerm.trans π.val, by
      constructor
      · rintro ⟨embedding, order⟩
        apply π.property.2
        let reversed : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun i => (embedding i.rev).rev)
          (fun _ _ h => Fin.rev_strictAnti (embedding.strictMono (Fin.rev_strictAnti h)))
        refine ⟨reversed, fun i j => ?_⟩
        change pattern3142 i < pattern3142 j ↔
          π.val (embedding i.rev).rev < π.val (embedding j.rev).rev
        simpa only [Equiv.trans_apply, Fin.revPerm_apply, reversePatterns.1]
          using order i.rev j.rev
      · rintro ⟨embedding, order⟩
        apply π.property.1
        let reversed : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun i => (embedding i.rev).rev)
          (fun _ _ h => Fin.rev_strictAnti (embedding.strictMono (Fin.rev_strictAnti h)))
        refine ⟨reversed, fun i j => ?_⟩
        change pattern2413 i < pattern2413 j ↔
          π.val (embedding i.rev).rev < π.val (embedding j.rev).rev
        simpa only [Equiv.trans_apply, Fin.revPerm_apply, reversePatterns.2]
          using order i.rev j.rev⟩
  have complementInvolution {n : ℕ} : Function.Involutive (@complement n) := by
    intro π
    apply Subtype.ext
    ext i
    simp [complement, Equiv.trans_apply]
  have reverseInvolution {n : ℕ} : Function.Involutive (@reverse n) := by
    intro π
    apply Subtype.ext
    ext i
    simp [reverse, Equiv.trans_apply]
  have commuting {n : ℕ} (π : Avoider n) :
      complement (reverse π) = reverse (complement π) := by
    apply Subtype.ext
    ext i
    rfl
  let both {n : ℕ} (π : Avoider n) := complement (reverse π)
  have bothInvolution {n : ℕ} : Function.Involutive (@both n) := by
    intro π
    change complement (reverse (complement (reverse π))) = π
    rw [← commuting, complementInvolution, reverseInvolution]
  have complementProper {n : ℕ} (sign : Bool) (π : Avoider n) :
      HasProperCut (!sign) (complement π).val ↔ HasProperCut sign π.val := by
    unfold HasProperCut
    cases sign <;> simp [Cut, complement, Equiv.trans_apply, Fin.rev_lt_rev]
  have reverseCut {n : ℕ} (sign : Bool) (π : Avoider n) (cut : ℕ) (hc : cut ≤ n) :
      Cut (!sign) (reverse π).val cut ↔ Cut sign π.val (n - cut) := by
    constructor <;> intro h i j hi hj
    · have h' := h j.rev i.rev (by simp only [Fin.val_rev]; omega)
          (by simp only [Fin.val_rev]; omega)
      cases sign <;> simpa [reverse, Equiv.trans_apply] using h'
    · have h' := h j.rev i.rev (by simp only [Fin.val_rev]; omega)
          (by simp only [Fin.val_rev]; omega)
      cases sign <;> simpa [reverse, Equiv.trans_apply] using h'
  have reverseProper {n : ℕ} (sign : Bool) (π : Avoider n) :
      HasProperCut (!sign) (reverse π).val ↔ HasProperCut sign π.val := by
    constructor
    · rintro ⟨c, hp, hb, h⟩
      exact ⟨n-c, by omega, by omega, (reverseCut sign π c (by omega)).mp h⟩
    · rintro ⟨c, hp, hb, h⟩
      refine ⟨n-c, by omega, by omega, (reverseCut sign π (n-c) (by omega)).mpr ?_⟩
      convert h using 1
      omega
  have bothProper {n : ℕ} (sign : Bool) (π : Avoider n) :
      HasProperCut sign (both π).val ↔ HasProperCut sign π.val := by
    calc
      HasProperCut sign (both π).val ↔ HasProperCut (!sign) (reverse π).val := by
        simpa only [both, Bool.not_not] using complementProper (!sign) (reverse π)
      _ ↔ HasProperCut sign π.val := reverseProper sign π
  have complementRecord {n : ℕ} (π : Avoider n) : rmin (complement π).val = rmax π.val := by
    unfold rmin rmax
    congr 1
    apply Finset.filter_congr
    intro i _
    simp [IsRightMinimum, IsRightMaximum, complement, Equiv.trans_apply, Fin.rev_lt_rev]
  have reverseRecord {n : ℕ} (π : Avoider n) : lmax (reverse π).val = rmax π.val := by
    apply (Finset.card_equiv Fin.revPerm ?_).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
    constructor
    · intro h j hj
      have h' := h j.rev (Fin.lt_rev_iff.mp hj)
      simpa only [reverse, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using h'
    · intro h j hj
      have h' := h j.rev (by simpa only [Fin.rev_lt_rev, Fin.rev_rev] using hj)
      simpa only [reverse, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using h'
  have bothRecord {n : ℕ} (π : Avoider n) : lmin (both π).val = rmax π.val := by
    have eq : lmin (complement (reverse π)).val = lmax (reverse π).val := by
      unfold lmin lmax
      congr 1
      apply Finset.filter_congr
      intro i _
      simp [IsLeftMinimum, IsLeftMaximum, complement, Equiv.trans_apply, Fin.rev_lt_rev]
    exact eq.trans (reverseRecord π)
  have properTiny (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ) (k : ℕ) (hn : n ≤ 1) :
      reducibleCount n stat k = 0 := by
    have : IsEmpty {π : ProperSigned false n // stat π.val.val = k} :=
      ⟨fun π => by obtain ⟨c, hp, hb, _⟩ := π.val.property; omega⟩
    exact Nat.card_of_isEmpty
  have singletonRecords (π : Equiv.Perm (Fin 1)) :
      rmax π = 1 ∧ lmin π = 1 ∧ lmax π = 1 ∧ rmin π = 1 := by
    have noComparison : ∀ i j : Fin 1, ¬i < j := by
      intro i j
      simp only [Fin.lt_def]
      omega
    have hr : ∀ i, IsRightMaximum π i := fun i j h => (noComparison i j h).elim
    have hl : ∀ i, IsLeftMinimum π i := fun i j h => (noComparison j i h).elim
    have hm : ∀ i, IsLeftMaximum π i := fun i j h => (noComparison j i h).elim
    have hn : ∀ i, IsRightMinimum π i := fun i j h => (noComparison i j h).elim
    simp [rmax, lmin, lmax, rmin, hr, hl, hm, hn]
  obtain ⟨_, _, _, _, _, _, _, tinyCounts, _, _⟩ := actual_schroder_cardinality
  have singleCount (stat : Equiv.Perm (Fin 1) → ℕ) (hs : ∀ π, stat π = 1) (k : ℕ) :
      irreducibleCount 1 stat k = if k = 1 then 1 else 0 := by
    simp only [irreducibleCount, Nat.one_ne_zero, ite_false]
    by_cases hk : k = 1
    · subst k
      rw [if_pos rfl]
      exact (Nat.card_congr (Equiv.subtypeUnivEquiv
        (fun π : Indecomposable false 1 => hs π.val.val))).trans (tinyCounts false).2
    · rw [if_neg hk]
      have : IsEmpty {π : Indecomposable false 1 // stat π.val.val = k} :=
        ⟨fun π => hk (π.property.symm.trans (hs π.val.val.val))⟩
      exact Nat.card_of_isEmpty
  have transports (n k : ℕ) :
      irreducibleCount n lmin k = irreducibleCount n rmax k ∧
      reducibleCount n lmax k + (if n = 1 ∧ k = 1 then 1 else 0) =
        irreducibleCount n rmax k ∧
      reducibleCount n rmin k + (if n = 1 ∧ k = 1 then 1 else 0) =
        irreducibleCount n rmax k := by
    by_cases hz : n = 0
    · subst n
      simp [irreducibleCount, properTiny 0 lmax k (by omega),
        properTiny 0 rmin k (by omega)]
    by_cases ho : n = 1
    · subst n
      simp [singleCount rmax (fun π => (singletonRecords π).1) k,
        singleCount lmin (fun π => (singletonRecords π).2.1) k,
        properTiny 1 lmax k (by omega), properTiny 1 rmin k (by omega)]
    have hn : 2 ≤ n := by omega
    have same : irreducibleCount n rmax k = irreducibleCount n lmin k := by
      let e : Avoider n ≃ Avoider n := ⟨both, both, bothInvolution, bothInvolution⟩
      let ec : Indecomposable false n ≃ Indecomposable false n :=
        Equiv.subtypeEquiv e (fun π => (bothProper false π).not.symm)
      simp only [irreducibleCount, if_neg hz]
      apply Nat.card_congr (Equiv.subtypeEquiv ec ?_)
      intro π
      change rmax π.val.val = k ↔ lmin (both π.val).val = k
      rw [bothRecord]
    have exchanged (e : Avoider n ≃ Avoider n)
        (hc : ∀ π, HasProperCut true (e π).val ↔ HasProperCut false π.val)
        (stat : Equiv.Perm (Fin n) → ℕ) (hr : ∀ π, stat (e π).val = rmax π.val) :
        irreducibleCount n rmax k = reducibleCount n stat k := by
      obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
        endpoint_history_count_kernel (EndpointHistory.stop none n)
      let ec : Indecomposable false n ≃ Indecomposable true n :=
        Equiv.subtypeEquiv e (fun π => (hc π).not.symm)
      let ep : Indecomposable true n ≃ ProperSigned false n :=
        Equiv.subtypeEquivRight (fun π => signLaw false hn π)
      simp only [irreducibleCount, if_neg hz, reducibleCount]
      apply Nat.card_congr (Equiv.subtypeEquiv (ec.trans ep) ?_)
      intro π
      change rmax π.val.val = k ↔ stat (e π.val).val = k
      rw [hr]
    refine ⟨same.symm, ?_, ?_⟩
    · simp only [ho, false_and, ite_false, add_zero]
      exact (exchanged ⟨reverse, reverse, reverseInvolution, reverseInvolution⟩
        (reverseProper false) lmax reverseRecord).symm
    · simp only [ho, false_and, ite_false, add_zero]
      exact (exchanged ⟨complement, complement, complementInvolution, complementInvolution⟩
        (complementProper false) rmin complementRecord).symm
  have positiveRecord (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) : 1 ≤ rmax π := by
    apply Nat.succ_le_iff.mpr
    apply Finset.card_pos.mpr
    refine ⟨⟨n-1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro j hj
    have bound := j.isLt
    simp only [Fin.lt_def] at hj
    omega
  have twoRecords (n : ℕ) (hn : 2 ≤ n) (π : Indecomposable false n) :
      2 ≤ rmax π.val.val := by
    have hp := positiveRecord n (by omega) π.val.val
    by_contra htwo
    have hone : rmax π.val.val = 1 := by omega
    let last : Fin n := ⟨n-1, by omega⟩
    let top : Fin n := π.val.val.symm last
    have ht : π.val.val top = last := π.val.val.apply_symm_apply last
    have lastRecord : IsRightMaximum π.val.val last := by
      intro j hj
      have bound := j.isLt
      simp only [Fin.lt_def] at hj
      dsimp [last] at hj
      omega
    have topRecord : IsRightMaximum π.val.val top := by
      intro j hj
      rw [ht]
      have hne : π.val.val j ≠ last := by
        intro he
        have eq := π.val.val.injective (he.trans ht.symm)
        exact (ne_of_gt hj) eq
      have bound := (π.val.val j).isLt
      have hval : (π.val.val j).val ≠ n-1 := fun he => hne (Fin.ext he)
      change (π.val.val j).val < n-1
      omega
    have eq : top = last := (Finset.card_le_one.mp hone.le)
      top (Finset.mem_filter.mpr ⟨Finset.mem_univ _, topRecord⟩)
      last (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastRecord⟩)
    have hlast : π.val.val last = last := eq ▸ ht
    apply π.property
    refine ⟨n-1, by omega, by omega, ?_⟩
    intro i j hi hj
    have jeq : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
    subst j
    change π.val.val i < π.val.val last
    rw [hlast]
    have hne : π.val.val i ≠ last := by
      intro he
      have ieq := π.val.val.injective (he.trans hlast.symm)
      have := congrArg Fin.val ieq
      dsimp [last] at this
      omega
    have bound := (π.val.val i).isLt
    have hval : (π.val.val i).val ≠ n-1 := fun he => hne (Fin.ext he)
    change (π.val.val i).val < n-1
    omega
  have zeroRecords (n : ℕ) (hn : 0 < n) : irreducibleCount n rmax 0 = 0 := by
    simp only [irreducibleCount, if_neg (by omega : n ≠ 0)]
    have : IsEmpty {π : Indecomposable false n // rmax π.val.val = 0} :=
      ⟨fun π => by have := positiveRecord n hn π.val.val.val; omega⟩
    exact Nat.card_of_isEmpty
  have oneRecord (n : ℕ) (hn : 2 ≤ n) : irreducibleCount n rmax 1 = 0 := by
    simp only [irreducibleCount, if_neg (by omega : n ≠ 0)]
    have : IsEmpty {π : Indecomposable false n // rmax π.val.val = 1} :=
      ⟨fun π => by have := twoRecords n hn π.val; omega⟩
    exact Nat.card_of_isEmpty
  refine ⟨transports, ?_, ?_, ?_⟩
  · intro n hn
    have h := transports n 0
    simp only [show ¬(n = 1 ∧ (0 : ℕ) = 1) by omega, ite_false, add_zero] at h
    rw [h.1, h.2.1, h.2.2, zeroRecords n hn]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n hn
    have h := transports n 1
    simp only [show n ≠ 1 by omega, false_and, ite_false, add_zero] at h
    rw [h.1, h.2.1, h.2.2, oneRecord n hn]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro n hn k hk
      have h := transports n k
      have hs := transports n (k+1)
      simp only [show n ≠ 1 by omega, false_and, ite_false, add_zero] at h hs
      rw [h.1, h.2.1, h.2.2, hs.1, hs.2.1, hs.2.2]
      have rising : irreducibleCount n rmax k ≤ irreducibleCount n rmax (k+1) := by
        interval_cases k
        · rw [zeroRecords n (by omega)]
          exact Nat.zero_le _
        · rw [oneRecord n (by omega)]
          exact Nat.zero_le _
        · simp only [irreducibleCount, if_neg (by omega : n ≠ 0)]
          exact actual_record_rising n hn
      exact ⟨rising, rising, rising, rising⟩

    · intro n k
      let eC : Avoider n ≃ Avoider n := ⟨complement, complement, complementInvolution, complementInvolution⟩
      let eR : Avoider n ≃ Avoider n := ⟨reverse, reverse, reverseInvolution, reverseInvolution⟩
      let eB : Avoider n ≃ Avoider n := ⟨both, both, bothInvolution, bothInvolution⟩
      have C : allCount n k = allStatCount n rmin k := by
        apply Nat.card_congr (Equiv.subtypeEquiv eC ?_)
        intro π
        change rmax π.val = k ↔ rmin (complement π).val = k
        rw [complementRecord]
      have R : allCount n k = allStatCount n lmax k := by
        apply Nat.card_congr (Equiv.subtypeEquiv eR ?_)
        intro π
        change rmax π.val = k ↔ lmax (reverse π).val = k
        rw [reverseRecord]
      have B : allCount n k = allStatCount n lmin k := by
        apply Nat.card_congr (Equiv.subtypeEquiv eB ?_)
        intro π
        change rmax π.val = k ↔ lmin (both π).val = k
        rw [bothRecord]
      exact ⟨B.symm, R.symm, C.symm⟩

end D5.S1.Words.Patterns.Separable.RecordTransport
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/RecordFirstDecline.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/RecordFirstDecline
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/RecordFirstDecline
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Schroder]
   utility: none
   digest: Actual four record fibers decline from three to four, strictly for n ≥ 3. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.RecordFirstDecline

open D5.S1.Words.Patterns.Separable.RecordPeak
open D5.S1.Words.Patterns.Separable.RecordTransport
open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open PowerSeries
  (largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq)
open scoped BigOperators

/-- The first declining comparison is weak at every length, and strict at
all lengths at least three, in all four actual CKZ record distributions. -/
theorem actual_four_record_first_decline :
    U = (1 + PowerSeries.C q) * J ∧
    R = PowerSeries.C q * J ∧
    J = z + z * (1 + PowerSeries.C q) * J +
      PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 ∧
    R = I * U ∧
    (∀ n,
      irreducibleCount n rmax 4 ≤ irreducibleCount n rmax 3 ∧
      irreducibleCount n lmin 4 ≤ irreducibleCount n lmin 3 ∧
      reducibleCount n lmax 4 ≤ reducibleCount n lmax 3 ∧
      reducibleCount n rmin 4 ≤ reducibleCount n rmin 3) ∧
    (∀ n, 3 ≤ n →
      irreducibleCount n rmax 4 < irreducibleCount n rmax 3 ∧
      irreducibleCount n lmin 4 < irreducibleCount n lmin 3 ∧
      reducibleCount n lmax 4 < reducibleCount n lmax 3 ∧
      reducibleCount n rmin 4 < reducibleCount n rmin 3) := by
  classical
  let positive (f : ℕ → ℕ → ℕ) : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.mk fun k => PowerSeries.mk fun n => if n = 0 then 0 else (f n k : ℚ)
  have blockRecords {m k : ℕ} (α : Equiv.Perm (Fin m))
      (β : Equiv.Perm (Fin k)) :
      rmax (blockSum false α β) = (if k = 0 then rmax α else rmax β) ∧
      rmax (blockSum true α β) = rmax α + rmax β := by
    classical
    have leftval (sign : Bool) (i : Fin m) :
        (blockSum sign α β (Fin.castAdd k i)).val =
          (if sign then k else 0) + (α i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
    have rightval (sign : Bool) (i : Fin k) :
        (blockSum sign α β (Fin.natAdd m i)).val =
          (if sign then 0 else m) + (β i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
    have suffix (sign : Bool) (i : Fin k) :
        IsRightMaximum (blockSum sign α β) (Fin.natAdd m i) ↔
          IsRightMaximum β i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.natAdd m j) (by simpa using hj)
        simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · simp only [Fin.lt_def, Fin.val_natAdd] at hj
          omega
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq] at hj ⊢
          have comparison := h last (by simpa using hj)
          simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
    have prefixLaw (sign : Bool) (allowed : sign = true ∨ k = 0) (i : Fin m) :
        IsRightMaximum (blockSum sign α β) (Fin.castAdd k i) ↔
          IsRightMaximum α i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.castAdd k j) (by
          simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
        simpa only [Fin.lt_def, leftval,
          Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · let first : Fin m := ⟨j.val, left⟩
          have eq : j = Fin.castAdd k first := Fin.ext rfl
          rw [eq] at hj ⊢
          have comparison := h first (by
            simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
          simpa only [Fin.lt_def, leftval,
            Nat.add_lt_add_iff_left] using comparison
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq]
          cases sign with
          | false =>
            have empty : k = 0 := allowed.resolve_left Bool.false_ne_true
            have bound := last.isLt
            omega
          | true =>
            simp only [Fin.lt_def, rightval, leftval, ↓reduceIte, Nat.zero_add]
            exact lt_of_lt_of_le (β last).isLt (Nat.le_add_right _ _)
    have directPrefix (hk : 0 < k) (i : Fin m) :
        ¬IsRightMaximum (blockSum false α β) (Fin.castAdd k i) := by
      intro h
      have comparison := h (Fin.natAdd m ⟨0, hk⟩) (by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega)
      simp only [Fin.lt_def, rightval, leftval, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at comparison
      have bound := (α i).isLt
      omega
    have count {n : ℕ} (π : Equiv.Perm (Fin n)) :
        rmax π = ∑ i : Fin n, if IsRightMaximum π i then 1 else 0 := by
      simp only [rmax, Finset.card_eq_sum_ones, Finset.sum_filter]
    constructor
    · by_cases hk : k = 0
      · subst k
        rw [if_pos rfl, count, Fin.sum_univ_add, count]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        simp only [prefixLaw false (Or.inr rfl)]
      · rw [if_neg hk, count, Fin.sum_univ_add, count]
        simp only [directPrefix (Nat.pos_of_ne_zero hk), ↓reduceIte,
          Finset.sum_const_zero, zero_add, suffix]
    · rw [count, Fin.sum_univ_add, count, count]
      simp only [prefixLaw true (Or.inl rfl), suffix]
  -- Restrict the frozen least-cut reconstruction to actual record fibers.
  have cutRecords (sign : Bool) (n k : ℕ) :
      Nat.card {π : ProperSigned sign n // rmax π.val.val = k} =
        ∑ cut ∈ Finset.Ioo 0 n,
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut) *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k} := by
    classical
    obtain ⟨_, _, _, _, _, _, _, _, enumeration, _⟩ := actual_schroder_cardinality
    obtain ⟨e, reconstruction⟩ := enumeration sign n
    let Factors (cut : ↥(Finset.Ioo 0 n)) :=
      Indecomposable sign cut.val × Avoider (n - cut.val)
    let weight (cut : ↥(Finset.Ioo 0 n)) (factors : Factors cut) :=
      if sign then rmax factors.1.val.val + rmax factors.2.val else rmax factors.2.val
    have transported {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) :
        rmax (h ▸ π : Equiv.Perm (Fin b)) = rmax π := by
      cases h
      rfl
    have exactWeight (π : ProperSigned sign n) :
        rmax π.val.val = weight (e π).1 (e π).2 := by
      have cutPositive := (Finset.mem_Ioo.mp (e π).1.property).1
      have cutBelow := (Finset.mem_Ioo.mp (e π).1.property).2
      have law := blockRecords (e π).2.1.val.val (e π).2.2.val
      have preserved := congrArg rmax (reconstruction π).2
      rw [transported] at preserved
      rw [← preserved]
      cases sign with
      | false =>
        dsimp [weight]
        exact law.1.trans (if_neg (by omega))
      | true => exact law.2
    let restricted : {π : ProperSigned sign n // rmax π.val.val = k} ≃
        {item : Σ cut, Factors cut // weight item.1 item.2 = k} :=
      Equiv.subtypeEquiv e (fun π => by rw [exactWeight])
    let split : {item : Σ cut, Factors cut // weight item.1 item.2 = k} ≃
        Σ cut, {factors : Factors cut // weight cut factors = k} :=
      { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
        invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have counts (cut : ↥(Finset.Ioo 0 n)) :
        Nat.card {factors : Factors cut // weight cut factors = k} =
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
      cases sign with
      | false =>
        let suffixOnly : {factors : Factors cut // weight cut factors = k} ≃
            Indecomposable false cut.val ×
              {β : Avoider (n - cut.val) // rmax β.val = k} :=
          { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
            invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          (Nat.card_congr suffixOnly).trans (Nat.card_prod _ _)
      | true =>
        let additive : {factors : Factors cut // weight cut factors = k} ≃
            Σ b : ↥(Finset.range (k + 1)),
              {α : Indecomposable true cut.val // rmax α.val.val = b.val} ×
                {β : Avoider (n - cut.val) // rmax β.val = k - b.val} :=
          { toFun := fun item =>
              ⟨⟨rmax item.val.1.val.val, Finset.mem_range.mpr (by
                  have sum := item.property
                  dsimp [weight] at sum
                  omega)⟩,
                ⟨item.val.1, rfl⟩, ⟨item.val.2, by
                  change rmax item.val.2.val = k - rmax item.val.1.val.val
                  have sum := item.property
                  dsimp [weight] at sum
                  omega⟩⟩
            invFun := fun item => ⟨⟨item.2.1.val, item.2.2.val⟩, by
              dsimp [weight]
              rw [item.2.1.property, item.2.2.property]
              have bound := Finset.mem_range.mp item.1.property
              omega⟩
            left_inv := fun _ => rfl
            right_inv := by
              rintro ⟨⟨b, hb⟩, ⟨α, hα⟩, ⟨β, hβ⟩⟩
              dsimp at hα
              cases hα
              rfl }
        rw [Nat.card_congr additive, Nat.card_sigma]
        simp only [↓reduceIte, Nat.card_prod]
        exact Finset.sum_coe_sort (Finset.range (k + 1))
          (fun b => Nat.card {α : Indecomposable true cut.val // rmax α.val.val = b} *
            Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b})
    calc
      _ = Nat.card (Σ cut, {factors : Factors cut // weight cut factors = k}) :=
        Nat.card_congr (restricted.trans split)
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          Nat.card {factors : Factors cut // weight cut factors = k} := Nat.card_sigma
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
        apply Finset.sum_congr rfl
        intro cut _
        exact counts cut
      _ = _ := Finset.sum_coe_sort (Finset.Ioo 0 n)
        (fun cut => if sign then
          ∑ b ∈ Finset.range (k + 1),
            Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else Nat.card (Indecomposable sign cut) *
            Nat.card {β : Avoider (n - cut) // rmax β.val = k})
  -- Positive length supplies a last position, and records are a subset of positions.
  have support (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
      1 ≤ rmax π ∧ rmax π ≤ n := by
    constructor
    · apply Nat.succ_le_iff.mpr
      apply Finset.card_pos.mpr
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro j hj
      have bound := j.isLt
      simp only [Fin.lt_def] at hj
      omega
    · exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have singletonRecord (π : Equiv.Perm (Fin 1)) : rmax π = 1 := by
    have h := support 1 (by omega) π
    omega
  obtain ⟨_, scalarCounts, _, halfCounts, _, _, singletonCount, tinyCounts, _, _⟩ :=
    actual_schroder_cardinality
  have properTiny (sign : Bool) (n k : ℕ) (hn : n ≤ 1) :
      properCount sign n k = 0 := by
    have : IsEmpty {π : ProperSigned sign n // rmax π.val.val = k} :=
      ⟨fun π => by obtain ⟨cut, hp, hc, _⟩ := π.val.property; omega⟩
    exact Nat.card_of_isEmpty
  have singleSigned (sign : Bool) (k : ℕ) :
      signedCount sign 1 k = if k = 1 then 1 else 0 := by
    by_cases hk : k = 1
    · subst k
      rw [if_pos rfl]
      exact (Nat.card_congr (Equiv.subtypeUnivEquiv
        (fun π : Indecomposable sign 1 => singletonRecord π.val.val))).trans
          (tinyCounts sign).2
    · rw [if_neg hk]
      have : IsEmpty {π : Indecomposable sign 1 // rmax π.val.val = k} :=
        ⟨fun π => hk (π.property.symm.trans (singletonRecord π.val.val.val))⟩
      exact Nat.card_of_isEmpty
  have partition (sign : Bool) (n k : ℕ) :
      allCount n k = signedCount sign n k + properCount sign n k := by
    let P (π : Avoider n) := HasProperCut sign π.val
    let F (π : Avoider n) := rmax π.val = k
    let e : {π : Avoider n // F π} ≃
        {π : Indecomposable sign n // rmax π.val.val = k} ⊕
        {π : ProperSigned sign n // rmax π.val.val = k} :=
      (Equiv.sumCompl (fun π : {π : Avoider n // F π} => ¬P π.val)).symm.trans
        (Equiv.sumCongr
          { toFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          { toFun := fun π => ⟨⟨π.val.val, not_not.mp π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, not_not.mpr π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
    exact (Nat.card_congr e).trans Nat.card_sum
  have opposite (sign : Bool) (n k : ℕ) (hn : 2 ≤ n) :
      signedCount (!sign) n k = properCount sign n k := by
    obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
      endpoint_history_count_kernel (EndpointHistory.stop none n)
    let e : Indecomposable (!sign) n ≃ ProperSigned sign n :=
      Equiv.subtypeEquivRight (fun π => signLaw sign hn π)
    exact Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  let S := positive (signedCount true)
  have U_def : U = positive allCount := rfl
  have J_def : J = positive (signedCount false) := rfl
  have R_def : R = positive (properCount false) := rfl
  have positiveCoeff (f : ℕ → ℕ → ℕ) (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k (positive f)) =
        if n = 0 then 0 else (f n k : ℚ) := by
    simp [positive]
  have zCoeff (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k z) =
        if n = 1 ∧ k = 1 then 1 else 0 := by
    simp only [z, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    by_cases hk : k = 1 <;> by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hk, hn]
  have signedSeries (sign : Bool) :
      positive (signedCount (!sign)) = z + positive (properCount sign) := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [map_add, positiveCoeff, zCoeff]
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · simp [singleSigned, properTiny sign 1 k (by omega)]
    · simp only [Nat.succ_ne_zero, ite_false,
        show ¬(n + 1 + 1 = 1 ∧ k = 1) by omega, zero_add]
      exact_mod_cast opposite sign (n + 1 + 1) k (by omega)
  have S_eq : S = z + R := by
    exact signedSeries false
  have J_eq_proper : J = z + positive (properCount true) := by
    exact signedSeries true
  have U_partition : U = J + R := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [U_def, J_def, R_def, map_add, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      exact_mod_cast partition false n k
  have lengthProduct (f g : PowerSeries ℚ) (n : ℕ)
      (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
      PowerSeries.coeff n (f * g) =
        ∑ c ∈ Finset.Ioo 0 n, PowerSeries.coeff c f * PowerSeries.coeff (n-c) g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n]
    apply (Finset.sum_subset (by
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      exact Finset.mem_range.mpr (by omega)) ?_).symm
    intro c hc hnot
    have h := Finset.mem_range.mp hc
    have hn := hnot
    simp only [Finset.mem_Ioo, not_and, not_lt] at hn
    by_cases hzero : c = 0
    · simp [hzero, hf]
    · have heq : n = c := by have := hn (by omega); omega
      simp [heq, hg]
  have R_product : R = I * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [show I = PowerSeries.C I0 from rfl, PowerSeries.coeff_C_mul,
      lengthProduct I0 (PowerSeries.coeff k U) n (by simp [I0]) (by simp [U_def, positiveCoeff])]
    simp only [R_def, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords false n k
      simp only [Bool.false_eq_true, ite_false] at h
      rw [show properCount false n k = _ from h]
      push_cast
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp only [I0, U_def, positiveCoeff, PowerSeries.coeff_mk,
        if_neg (show c ≠ 0 by omega), if_neg (show n-c ≠ 0 by omega)]
      rfl
  have S_product : positive (properCount true) = S * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, map_sum]
    simp only [positiveCoeff]
    have productTerm (b : ℕ) :
        PowerSeries.coeff n (PowerSeries.coeff b S * PowerSeries.coeff (k-b) U) =
          ∑ c ∈ Finset.Ioo 0 n,
            (signedCount true c b : ℚ) * (allCount (n-c) (k-b) : ℚ) := by
      rw [lengthProduct _ _ n (by simp [S, positiveCoeff]) (by simp [U_def, positiveCoeff])]
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp [S, U_def, positiveCoeff, show c ≠ 0 by omega, show n-c ≠ 0 by omega]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff n (PowerSeries.coeff a S * PowerSeries.coeff b U)) k]
    simp_rw [productTerm]
    rw [Finset.sum_comm]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords true n k
      simp only [ite_true] at h
      change ((Nat.card {π : ProperSigned true n // rmax π.val.val = k}) : ℚ) = _
      rw [h]
      push_cast
      rfl
  have J_product : J = z + (z + R) * U := by
    rw [J_eq_proper, S_product, S_eq]
  have qIdentify : q = PowerSeries.X *
      (PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [q, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [q, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_largeSchroderSeries,
        Nat.coe_castRingHom]
      have hc := scalarCounts (n+1) (by omega)
      simpa only [Nat.add_sub_cancel] using congrArg (fun m : ℕ => (m : ℚ)) hc
  have qQuadratic : q = PowerSeries.X + PowerSeries.X * q + q ^ 2 := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at h
    rw [qIdentify]
    linear_combination (PowerSeries.X : PowerSeries ℚ) * h
  have I_half : 2 * I0 = q + PowerSeries.X := by
    rw [show (2 : PowerSeries ℚ) * I0 = I0 + I0 by ring]
    apply PowerSeries.ext
    intro n
    simp only [map_add, I0, q, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases n with _ | n
    · norm_num
    rcases n with _ | n
    · simp only [ite_true, (tinyCounts false).2, singletonCount]
      norm_num
    · simp only [Nat.succ_ne_zero, ite_false, show n+1+1 ≠ 1 by omega, add_zero]
      have h := halfCounts false (n+1+1) (by omega)
      have hc : (2 : ℚ) * Nat.card (Indecomposable false (n+1+1)) =
          Nat.card (Avoider (n+1+1)) := by exact_mod_cast h
      linarith
  have I_q : I0 * (1 + q) = q := by
    have h : 2 * (I0 * (1 + q)) = 2 * q := by
      linear_combination (1 + q) * I_half - qQuadratic
    have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
      intro hzero
      have hc := congrArg PowerSeries.constantCoeff hzero
      rw [show (2 : PowerSeries ℚ) = 1 + 1 by ring, map_add, map_one] at hc
      norm_num at hc
    exact mul_left_cancel₀ htwo h
  have lifted : I * (1 + PowerSeries.C q) = PowerSeries.C q := by
    have h := congrArg PowerSeries.C I_q
    simpa only [I, map_mul, map_add, map_one] using h
  have U_J : U = (1 + PowerSeries.C q) * J := by
    linear_combination (1 + PowerSeries.C q) * U_partition +
      (1 + PowerSeries.C q) * R_product + U * lifted
  have R_qJ : R = PowerSeries.C q * J := by
    rw [R_product, U_J]
    calc
      I * ((1 + PowerSeries.C q) * J) = (I * (1 + PowerSeries.C q)) * J := by ring
      _ = _ := by rw [lifted]
  have J_quadratic : J = z + z * (1 + PowerSeries.C q) * J +
      PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 := by
    rw [R_qJ, U_J] at J_product
    linear_combination J_product
  have zeroSigned (n : ℕ) (hn : 0 < n) : signedCount false n 0 = 0 := by
    have h := (actual_four_record_transports_and_rising.2.1 n hn).1
    simpa only [irreducibleCount, signedCount, if_neg (by omega : n ≠ 0)] using h
  have J0 : PowerSeries.coeff 0 J = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [J_def, positiveCoeff, map_zero]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn, zeroSigned n (by omega), Nat.cast_zero]
  have normalizedJ : J =
      PowerSeries.C (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X +
      PowerSeries.C (PowerSeries.X * (1+q)) * (PowerSeries.X * J) +
      PowerSeries.C (q * (1+q)) * J^2 := by
    calc
      J = z + z * (1 + PowerSeries.C q) * J +
          PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 := J_quadratic
      _ = _ := by simp only [map_mul, map_add, map_one, z]; ring
  have J1 : PowerSeries.coeff 1 J = PowerSeries.X := by
    apply PowerSeries.ext
    intro n
    simp only [J_def, positiveCoeff, PowerSeries.coeff_X]
    rcases n with _ | n
    · norm_num
    rcases n with _ | n
    · simp [singleSigned]
    · simp only [Nat.succ_ne_zero, ite_false, show n+1+1 ≠ 1 by omega]
      have h := (actual_four_record_transports_and_rising.2.2.1 (n+1+1) (by omega)).1
      simp only [irreducibleCount, if_neg (by omega : n+1+1 ≠ 0)] at h
      exact_mod_cast h
  have J2 : PowerSeries.coeff 2 J = PowerSeries.X^2 * (1+q)^2 := by
    have h := congrArg (PowerSeries.coeff 2) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show ¬(2 = 1) by omega,
      PowerSeries.coeff_succ_X_mul, J1] at h
    simp only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, J0, J1,
      zero_mul, mul_zero, add_zero, zero_add] at h
    simp only [ite_false, mul_zero, zero_add] at h
    linear_combination h
  have J3 : PowerSeries.coeff 3 J = PowerSeries.X^3 * (1+q)^3 * (1+2*q) := by
    have h := congrArg (PowerSeries.coeff 3) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show ¬(3 = 1) by omega, ite_false, mul_zero,
      PowerSeries.coeff_succ_X_mul, J2] at h
    norm_num only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, J0, J1, J2,
      zero_mul, mul_zero, add_zero, zero_add] at h
    linear_combination h
  have timeRelation : PowerSeries.X * (1+q) = q * (1-q) := by
    linear_combination -qQuadratic
  -- The first declining comparison uses the next actual record coefficient.
  have J4 : PowerSeries.coeff 4 J =
      PowerSeries.X^4 * (1+q)^4 * (1+5*q+5*q^2) := by
    have h := congrArg (PowerSeries.coeff 4) normalizedJ
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show ¬(4 = 1) by omega, ite_false, mul_zero,
      PowerSeries.coeff_succ_X_mul, J3] at h
    norm_num only [pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self,
      J0, J1, J2, J3, zero_mul, mul_zero, add_zero, zero_add] at h
    linear_combination h
  let P : PowerSeries ℚ := 1+4*PowerSeries.X+2*PowerSeries.X^2-
    8*PowerSeries.X^3-6*PowerSeries.X^4+11*PowerSeries.X^5+
    15*PowerSeries.X^6+5*PowerSeries.X^7
  let K : PowerSeries ℚ := 1-2*PowerSeries.X-PowerSeries.X^2
  let N : PowerSeries ℚ := 4+12*PowerSeries.X-12*PowerSeries.X^2-
    68*PowerSeries.X^3-17*PowerSeries.X^4+176*PowerSeries.X^5+
    270*PowerSeries.X^6+160*PowerSeries.X^7+35*PowerSeries.X^8
  have q0 : PowerSeries.constantCoeff q = 0 := by
    simp only [q, PowerSeries.constantCoeff_mk, ite_true]
  have hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' q0
  let substQ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hq
  have substApply (f : PowerSeries ℚ) : substQ f = PowerSeries.subst q f :=
    congrFun (PowerSeries.coe_substAlgHom (R := ℚ) hq) f
  have substX : substQ PowerSeries.X = q := by
    rw [substApply]
    exact PowerSeries.subst_X hq
  have difference : PowerSeries.coeff 3 J - PowerSeries.coeff 4 J =
      PowerSeries.X^3 * substQ P := by
    rw [J3, J4]
    dsimp [P]
    simp only [map_sub, map_add, map_one, map_mul, map_pow, map_ofNat, substX]
    linear_combination -PowerSeries.X^3 * (1+q)^3 * (1+5*q+5*q^2) * timeRelation
  let pair (n : ℕ) : ℕ × ℕ :=
    (fun p : ℕ × ℕ => (p.2, 2*p.2+p.1))^[n] (2224, 5372)
  let cert (n : ℕ) : ℕ := match n with
    | 0 => 4
    | 1 => 20
    | 2 => 32
    | 3 => 16
    | 4 => 47
    | 5 => 286
    | 6 => 889
    | 7 => 2224
    | n+8 => (pair n).2
  have certTail (n : ℕ) (hn : 7 ≤ n) : cert (n+2) = 2*cert (n+1)+cert n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rcases m with _ | m
    · norm_num [cert, pair, Function.iterate_succ_apply']
    · rw [show 7+(m+1)+2 = (m+2)+8 by omega,
        show 7+(m+1)+1 = (m+1)+8 by omega,
        show 7+(m+1) = m+8 by omega]
      simp [cert, pair, Function.iterate_succ_apply']
  let V : PowerSeries ℚ := PowerSeries.mk fun n => (cert n : ℚ)
  have coeffNumber (a : ℕ) [a.AtLeastTwo] (n : ℕ) (f : PowerSeries ℚ) :
      PowerSeries.coeff n ((OfNat.ofNat a : PowerSeries ℚ)*f) =
        (OfNat.ofNat a : ℚ)*PowerSeries.coeff n f := by
    exact PowerSeries.coeff_C_mul n f (OfNat.ofNat a)
  have coeffConstant (a : ℕ) [a.AtLeastTwo] (n : ℕ) :
      PowerSeries.coeff n (OfNat.ofNat a : PowerSeries ℚ) =
        if n = 0 then (OfNat.ofNat a : ℚ) else 0 := by
    exact PowerSeries.coeff_C n (OfNat.ofNat a : ℚ)
  have constantNumber (a : ℕ) [a.AtLeastTwo] :
      PowerSeries.constantCoeff (OfNat.ofNat a : PowerSeries ℚ) =
        (OfNat.ofNat a : ℚ) := by
    exact PowerSeries.constantCoeff_C (OfNat.ofNat a : ℚ)
  have certificate : K * V = N := by
    have hnorm : K * V = V - (PowerSeries.X * V + PowerSeries.X * V) -
        PowerSeries.X^2 * V := by dsimp [K]; ring
    rw [hnorm]
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · norm_num [V, N, cert, pair, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_mk, constantNumber]
    rcases n with _ | n
    · norm_num [V, N, cert, pair, map_sub, map_add, coeffNumber,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', coeffConstant]
    · simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul', show 2 ≤ n+1+1 by omega, ite_true,
        show n+1+1-2 = n by omega, V, PowerSeries.coeff_mk]
      by_cases hn : n ≤ 6
      · interval_cases n <;>
          norm_num [N, cert, pair, coeffNumber, coeffConstant,
            PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      · have hv := certTail n (by omega)
        have hN : PowerSeries.coeff (n+1+1) N = 0 := by
          dsimp [N]
          simp only [map_sub, map_add, coeffNumber, PowerSeries.coeff_X_pow,
            coeffConstant, PowerSeries.coeff_X]
          norm_num [show n+1+1 ≠ 0 by omega, show n+1+1 ≠ 1 by omega,
            show n+1+1 ≠ 2 by omega, show n+1+1 ≠ 3 by omega,
            show n+1+1 ≠ 4 by omega, show n+1+1 ≠ 5 by omega,
            show n+1+1 ≠ 6 by omega, show n+1+1 ≠ 7 by omega,
            show n+1+1 ≠ 8 by omega]
        rw [hN, show n+1+1 = n+2 by omega, hv]
        push_cast
        ring
  have qDerivative : substQ K * PowerSeries.derivative ℚ q = (1+q)^2 := by
    have hd := congrArg (PowerSeries.derivative ℚ) qQuadratic
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_pow, smul_eq_mul] at hd
    dsimp [K]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, substX]
    linear_combination (1+q) * hd - PowerSeries.derivative ℚ q * qQuadratic
  have polyDerivative : PowerSeries.derivative ℚ P * (1+PowerSeries.X)^2 = N := by
    have dNum (a : ℕ) [a.AtLeastTwo] :
        PowerSeries.derivative ℚ (OfNat.ofNat a : PowerSeries ℚ) = 0 := by
      exact PowerSeries.derivative_C
    dsimp [P, N]
    simp only [map_sub, map_add, Derivation.leibniz, dNum,
      PowerSeries.derivative_one, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      smul_eq_mul]
    norm_num
    ring
  have PDerivative : PowerSeries.derivative ℚ (substQ P) = substQ V := by
    have hp := congrArg substQ polyDerivative
    simp only [map_add, map_mul, map_pow, map_one, substX] at hp
    have hc := congrArg substQ certificate
    simp only [map_mul] at hc
    have chain : PowerSeries.derivative ℚ (substQ P) =
        substQ (PowerSeries.derivative ℚ P) * PowerSeries.derivative ℚ q := by
      rw [substApply, substApply]
      exact PowerSeries.derivative_subst hq
    have hcalc : substQ K * PowerSeries.derivative ℚ (substQ P) = substQ N := by
      rw [chain]
      linear_combination hp + substQ (PowerSeries.derivative ℚ P) * qDerivative
    have hK : substQ K ≠ 0 := by
      intro he
      have hc0 := congrArg PowerSeries.constantCoeff he
      dsimp [K] at hc0
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, substX, q0,
        mul_zero, sub_zero] at hc0
      norm_num at hc0
    exact mul_left_cancel₀ hK (hcalc.trans hc.symm)
  have positiveMul (f g : PowerSeries ℚ)
      (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g) :
      ∀ n, 0 ≤ PowerSeries.coeff n (f*g) := by
    intro n
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (hf _) (hg _))
  have qPositive (n : ℕ) : 0 ≤ PowerSeries.coeff n q := by
    simp only [q, PowerSeries.coeff_mk]
    split_ifs <;> positivity
  have qPowerPositive (d n : ℕ) : 0 ≤ PowerSeries.coeff n (q^d) := by
    induction d generalizing n with
    | zero => simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ d ih => rw [pow_succ]; exact positiveMul _ _ ih qPositive n
  have composedPositive (f : PowerSeries ℚ) (hf : ∀ d, 0 ≤ PowerSeries.coeff d f)
      (n : ℕ) : 0 ≤ PowerSeries.coeff n (substQ f) := by
    rw [substApply, PowerSeries.coeff_subst' hq]
    apply finsum_nonneg
    intro d
    exact mul_nonneg (hf d) (qPowerPositive d n)
  have VMinusPositive (n : ℕ) : 0 ≤ PowerSeries.coeff n (V - 20*PowerSeries.X) := by
    by_cases hn : n = 1
    · subst n
      norm_num [V, cert, map_sub, coeffNumber, PowerSeries.coeff_X]
    · simp only [map_sub, coeffNumber, PowerSeries.coeff_X, if_neg hn, mul_zero,
        sub_zero, V, PowerSeries.coeff_mk]
      exact Nat.cast_nonneg _
  have qStrict (n : ℕ) (hn : 0 < n) : 0 < PowerSeries.coeff n q := by
    have schroderPos (m : ℕ) : 0 < Nat.largeSchroder m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.largeSchroder_succ]; omega
    simp only [q, PowerSeries.coeff_mk, if_neg (by omega : n ≠ 0)]
    rw [scalarCounts n hn]
    exact_mod_cast schroderPos (n-1)
  have derivativeStrict (n : ℕ) : 0 < PowerSeries.coeff n (substQ V) := by
    rcases n with _ | n
    · have hz : PowerSeries.constantCoeff (substQ (V-4)) = 0 := by
        rw [substApply, PowerSeries.constantCoeff_eq]
        exact PowerSeries.constantCoeff_subst_eq_zero q0 (V-4)
          (by norm_num [V, cert, PowerSeries.constantCoeff_mk, constantNumber])
      simp only [map_sub, map_ofNat] at hz
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      linarith
    · have h := composedPositive (V - 20*PowerSeries.X) VMinusPositive (n+1)
      simp only [map_sub, map_mul, map_ofNat, substX, coeffNumber] at h
      have hqpos := qStrict (n+1) (by omega)
      linarith
  have PStrict (n : ℕ) : 0 < PowerSeries.coeff n (substQ P) := by
    rcases n with _ | n
    · dsimp [P]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, substX,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul,
        map_pow, map_ofNat, map_one, q0]
      norm_num
    · have h := derivativeStrict n
      rw [← PDerivative, PowerSeries.coeff_derivative] at h
      have hn : (0 : ℚ) < n+1 := by positivity
      exact pos_of_mul_pos_left h (le_of_lt hn)
  have actualWeak (n : ℕ) : irreducibleCount n rmax 4 ≤ irreducibleCount n rmax 3 := by
    by_cases hn : n = 0
    · simp [hn, irreducibleCount]
    · have h := congrArg (PowerSeries.coeff n) difference
      rw [map_sub, PowerSeries.coeff_X_pow_mul'] at h
      simp only [J_def, positiveCoeff, if_neg hn] at h
      have nonnegative : 0 ≤ (if 3 ≤ n then PowerSeries.coeff (n-3) (substQ P) else 0) := by
        split_ifs
        · exact le_of_lt (PStrict _)
        · rfl
      simp only [irreducibleCount, if_neg hn]
      exact_mod_cast (show (signedCount false n 4 : ℚ) ≤ signedCount false n 3 by linarith)
  have actualStrict (n : ℕ) (hn : 3 ≤ n) :
      irreducibleCount n rmax 4 < irreducibleCount n rmax 3 := by
    have h := congrArg (PowerSeries.coeff n) difference
    rw [map_sub, PowerSeries.coeff_X_pow_mul', if_pos hn] at h
    simp only [J_def, positiveCoeff, if_neg (by omega : n ≠ 0)] at h
    have hp := PStrict (n-3)
    simp only [irreducibleCount, if_neg (by omega : n ≠ 0)]
    exact_mod_cast (show (signedCount false n 4 : ℚ) < signedCount false n 3 by linarith)
  obtain ⟨transports, _, _, _⟩ := actual_four_record_transports_and_rising
  have equalities (n : ℕ) :
      irreducibleCount n lmin 3 = irreducibleCount n rmax 3 ∧
      irreducibleCount n lmin 4 = irreducibleCount n rmax 4 ∧
      reducibleCount n lmax 3 = irreducibleCount n rmax 3 ∧
      reducibleCount n lmax 4 = irreducibleCount n rmax 4 ∧
      reducibleCount n rmin 3 = irreducibleCount n rmax 3 ∧
      reducibleCount n rmin 4 = irreducibleCount n rmax 4 := by
    have h3 := transports n 3
    have h4 := transports n 4
    norm_num at h3 h4
    exact ⟨h3.1, h4.1, h3.2.1, h4.2.1, h3.2.2, h4.2.2⟩
  refine ⟨U_J, R_qJ, J_quadratic, R_product, ?_⟩
  constructor
  · intro n
    obtain ⟨h13, h14, h23, h24, h33, h34⟩ := equalities n
    rw [h13, h14, h23, h24, h33, h34]
    exact ⟨actualWeak n, actualWeak n, actualWeak n, actualWeak n⟩
  · intro n hn
    obtain ⟨h13, h14, h23, h24, h33, h34⟩ := equalities n
    rw [h13, h14, h23, h24, h33, h34]
    exact ⟨actualStrict n hn, actualStrict n hn, actualStrict n hn, actualStrict n hn⟩

#print axioms actual_four_record_first_decline

end D5.S1.Words.Patterns.Separable.RecordFirstDecline
end

-- ===== from lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/RecordAllIndex.lean =====
section
/- GID: D5/S1/Words/Patterns/Separable/RecordAllIndex
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/Separable/RecordAllIndex
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.WellKnown]
   utility: none
   digest: Actual-carrier CKZ weighted quadratic, exact binomial coefficients, arbitrary-index decline and peak-three conclusion. -/


-- Source compatibility: preserve upstream simp sets under the pinned toolchain.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace D5.S1.Words.Patterns.Separable.RecordAllIndex
open D5.S1.Words.Patterns.Separable.RecordPeak
open D5.S1.Words.Patterns.Separable.RecordTransport
open D5.S1.Words.Patterns.Separable.RecordNewtonPositivity
open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open D5.S1.Words.Patterns.Separable.ProperCut
open scoped BigOperators
private noncomputable def positive (f : ℕ → ℕ → ℕ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k => PowerSeries.mk fun n => if n = 0 then 0 else (f n k : ℚ)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem actual_weighted_quadratic :
    D5.S1.Words.Patterns.Separable.RecordPeak.J =
      D5.S1.Words.Patterns.Separable.RecordPeak.z +
        D5.S1.Words.Patterns.Separable.RecordPeak.z *
          (1 + PowerSeries.C D5.S1.Words.Patterns.Separable.RecordPeak.q) *
          D5.S1.Words.Patterns.Separable.RecordPeak.J +
        PowerSeries.C D5.S1.Words.Patterns.Separable.RecordPeak.q *
          (1 + PowerSeries.C D5.S1.Words.Patterns.Separable.RecordPeak.q) *
          D5.S1.Words.Patterns.Separable.RecordPeak.J ^ 2 := by
  classical
  let U := positive allCount
  let J := positive (signedCount false)
  let R := positive (properCount false)

  have blockRecords {m k : ℕ} (α : Equiv.Perm (Fin m))
      (β : Equiv.Perm (Fin k)) :
      rmax (blockSum false α β) = (if k = 0 then rmax α else rmax β) ∧
      rmax (blockSum true α β) = rmax α + rmax β := by
    classical
    have leftval (sign : Bool) (i : Fin m) :
        (blockSum sign α β (Fin.castAdd k i)).val =
          (if sign then k else 0) + (α i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]
    have rightval (sign : Bool) (i : Fin k) :
        (blockSum sign α β (Fin.natAdd m i)).val =
          (if sign then 0 else m) + (β i).val := by
      cases sign <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]
    have suffix (sign : Bool) (i : Fin k) :
        IsRightMaximum (blockSum sign α β) (Fin.natAdd m i) ↔
          IsRightMaximum β i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.natAdd m j) (by simpa using hj)
        simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · simp only [Fin.lt_def, Fin.val_natAdd] at hj
          omega
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq] at hj ⊢
          have comparison := h last (by simpa using hj)
          simpa only [Fin.lt_def, rightval, Nat.add_lt_add_iff_left] using comparison
    have prefixLaw (sign : Bool) (allowed : sign = true ∨ k = 0) (i : Fin m) :
        IsRightMaximum (blockSum sign α β) (Fin.castAdd k i) ↔
          IsRightMaximum α i := by
      constructor
      · intro h j hj
        have comparison := h (Fin.castAdd k j) (by
          simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
        simpa only [Fin.lt_def, leftval,
          Nat.add_lt_add_iff_left] using comparison
      · intro h j hj
        by_cases left : j.val < m
        · let first : Fin m := ⟨j.val, left⟩
          have eq : j = Fin.castAdd k first := Fin.ext rfl
          rw [eq] at hj ⊢
          have comparison := h first (by
            simpa only [Fin.lt_def, Fin.val_castAdd] using hj)
          simpa only [Fin.lt_def, leftval,
            Nat.add_lt_add_iff_left] using comparison
        · let last : Fin k := ⟨j.val - m, by omega⟩
          have eq : j = Fin.natAdd m last := Fin.ext (by simp [last]; omega)
          rw [eq]
          cases sign with
          | false =>
            have empty : k = 0 := allowed.resolve_left Bool.false_ne_true
            have bound := last.isLt
            omega
          | true =>
            simp only [Fin.lt_def, rightval, leftval, ↓reduceIte, Nat.zero_add]
            exact lt_of_lt_of_le (β last).isLt (Nat.le_add_right _ _)
    have directPrefix (hk : 0 < k) (i : Fin m) :
        ¬IsRightMaximum (blockSum false α β) (Fin.castAdd k i) := by
      intro h
      have comparison := h (Fin.natAdd m ⟨0, hk⟩) (by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega)
      simp only [Fin.lt_def, rightval, leftval, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at comparison
      have bound := (α i).isLt
      omega
    have count {n : ℕ} (π : Equiv.Perm (Fin n)) :
        rmax π = ∑ i : Fin n, if IsRightMaximum π i then 1 else 0 := by
      simp only [rmax, Finset.card_eq_sum_ones, Finset.sum_filter]
    constructor
    · by_cases hk : k = 0
      · subst k
        rw [if_pos rfl, count, Fin.sum_univ_add, count]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        simp only [prefixLaw false (Or.inr rfl)]
      · rw [if_neg hk, count, Fin.sum_univ_add, count]
        simp only [directPrefix (Nat.pos_of_ne_zero hk), ↓reduceIte,
          Finset.sum_const_zero, zero_add, suffix]
    · rw [count, Fin.sum_univ_add, count, count]
      simp only [prefixLaw true (Or.inl rfl), suffix]

  have cutRecords (sign : Bool) (n k : ℕ) :
      Nat.card {π : ProperSigned sign n // rmax π.val.val = k} =
        ∑ cut ∈ Finset.Ioo 0 n,
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut) *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k} := by
    classical
    obtain ⟨_, _, _, _, _, _, _, _, enumeration, _⟩ := actual_schroder_cardinality
    obtain ⟨e, reconstruction⟩ := enumeration sign n
    let Factors (cut : ↥(Finset.Ioo 0 n)) :=
      Indecomposable sign cut.val × Avoider (n - cut.val)
    let weight (cut : ↥(Finset.Ioo 0 n)) (factors : Factors cut) :=
      if sign then rmax factors.1.val.val + rmax factors.2.val else rmax factors.2.val
    have transported {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) :
        rmax (h ▸ π : Equiv.Perm (Fin b)) = rmax π := by
      cases h
      rfl
    have exactWeight (π : ProperSigned sign n) :
        rmax π.val.val = weight (e π).1 (e π).2 := by
      have cutPositive := (Finset.mem_Ioo.mp (e π).1.property).1
      have cutBelow := (Finset.mem_Ioo.mp (e π).1.property).2
      have law := blockRecords (e π).2.1.val.val (e π).2.2.val
      have preserved := congrArg rmax (reconstruction π).2
      rw [transported] at preserved
      rw [← preserved]
      cases sign with
      | false =>
        dsimp [weight]
        exact law.1.trans (if_neg (by omega))
      | true => exact law.2
    let restricted : {π : ProperSigned sign n // rmax π.val.val = k} ≃
        {item : Σ cut, Factors cut // weight item.1 item.2 = k} :=
      Equiv.subtypeEquiv e (fun π => by rw [exactWeight])
    let split : {item : Σ cut, Factors cut // weight item.1 item.2 = k} ≃
        Σ cut, {factors : Factors cut // weight cut factors = k} :=
      { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
        invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have counts (cut : ↥(Finset.Ioo 0 n)) :
        Nat.card {factors : Factors cut // weight cut factors = k} =
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
      cases sign with
      | false =>
        let suffixOnly : {factors : Factors cut // weight cut factors = k} ≃
            Indecomposable false cut.val ×
              {β : Avoider (n - cut.val) // rmax β.val = k} :=
          { toFun := fun item => ⟨item.val.1, item.val.2, item.property⟩
            invFun := fun item => ⟨⟨item.1, item.2.val⟩, item.2.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          (Nat.card_congr suffixOnly).trans (Nat.card_prod _ _)
      | true =>
        let additive : {factors : Factors cut // weight cut factors = k} ≃
            Σ b : ↥(Finset.range (k + 1)),
              {α : Indecomposable true cut.val // rmax α.val.val = b.val} ×
                {β : Avoider (n - cut.val) // rmax β.val = k - b.val} :=
          { toFun := fun item =>
              ⟨⟨rmax item.val.1.val.val, Finset.mem_range.mpr (by
                  have sum := item.property
                  dsimp [weight] at sum
                  omega)⟩,
                ⟨item.val.1, rfl⟩, ⟨item.val.2, by
                  change rmax item.val.2.val = k - rmax item.val.1.val.val
                  have sum := item.property
                  dsimp [weight] at sum
                  omega⟩⟩
            invFun := fun item => ⟨⟨item.2.1.val, item.2.2.val⟩, by
              dsimp [weight]
              rw [item.2.1.property, item.2.2.property]
              have bound := Finset.mem_range.mp item.1.property
              omega⟩
            left_inv := fun _ => rfl
            right_inv := by
              rintro ⟨⟨b, hb⟩, ⟨α, hα⟩, ⟨β, hβ⟩⟩
              dsimp at hα
              cases hα
              rfl }
        rw [Nat.card_congr additive, Nat.card_sigma]
        simp only [↓reduceIte, Nat.card_prod]
        exact Finset.sum_coe_sort (Finset.range (k + 1))
          (fun b => Nat.card {α : Indecomposable true cut.val // rmax α.val.val = b} *
            Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b})
    calc
      _ = Nat.card (Σ cut, {factors : Factors cut // weight cut factors = k}) :=
        Nat.card_congr (restricted.trans split)
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          Nat.card {factors : Factors cut // weight cut factors = k} := Nat.card_sigma
      _ = ∑ cut : ↥(Finset.Ioo 0 n),
          if sign then
            ∑ b ∈ Finset.range (k + 1),
              Nat.card {α : Indecomposable sign cut.val // rmax α.val.val = b} *
                Nat.card {β : Avoider (n - cut.val) // rmax β.val = k - b}
          else
            Nat.card (Indecomposable sign cut.val) *
              Nat.card {β : Avoider (n - cut.val) // rmax β.val = k} := by
        apply Finset.sum_congr rfl
        intro cut _
        exact counts cut
      _ = _ := Finset.sum_coe_sort (Finset.Ioo 0 n)
        (fun cut => if sign then
          ∑ b ∈ Finset.range (k + 1),
            Nat.card {α : Indecomposable sign cut // rmax α.val.val = b} *
              Nat.card {β : Avoider (n - cut) // rmax β.val = k - b}
          else Nat.card (Indecomposable sign cut) *
            Nat.card {β : Avoider (n - cut) // rmax β.val = k})

  have support (n : ℕ) (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
      1 ≤ rmax π ∧ rmax π ≤ n := by
    constructor
    · apply Nat.succ_le_iff.mpr
      apply Finset.card_pos.mpr
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro j hj
      have bound := j.isLt
      simp only [Fin.lt_def] at hj
      omega
    · exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have singletonRecord (π : Equiv.Perm (Fin 1)) : rmax π = 1 := by
    have h := support 1 (by omega) π
    omega
  obtain ⟨_, scalarCounts, _, halfCounts, _, _, singletonCount, tinyCounts, _, _⟩ :=
    actual_schroder_cardinality
  have properTiny (sign : Bool) (n k : ℕ) (hn : n ≤ 1) :
      properCount sign n k = 0 := by
    have : IsEmpty {π : ProperSigned sign n // rmax π.val.val = k} :=
      ⟨fun π => by obtain ⟨cut, hp, hc, _⟩ := π.val.property; omega⟩
    exact Nat.card_of_isEmpty
  have singleSigned (sign : Bool) (k : ℕ) :
      signedCount sign 1 k = if k = 1 then 1 else 0 := by
    by_cases hk : k = 1
    · subst k
      rw [if_pos rfl]
      exact (Nat.card_congr (Equiv.subtypeUnivEquiv
        (fun π : Indecomposable sign 1 => singletonRecord π.val.val))).trans
          (tinyCounts sign).2
    · rw [if_neg hk]
      have : IsEmpty {π : Indecomposable sign 1 // rmax π.val.val = k} :=
        ⟨fun π => hk (π.property.symm.trans (singletonRecord π.val.val.val))⟩
      exact Nat.card_of_isEmpty
  have partition (sign : Bool) (n k : ℕ) :
      allCount n k = signedCount sign n k + properCount sign n k := by
    let P (π : Avoider n) := HasProperCut sign π.val
    let F (π : Avoider n) := rmax π.val = k
    let e : {π : Avoider n // F π} ≃
        {π : Indecomposable sign n // rmax π.val.val = k} ⊕
        {π : ProperSigned sign n // rmax π.val.val = k} :=
      (Equiv.sumCompl (fun π : {π : Avoider n // F π} => ¬P π.val)).symm.trans
        (Equiv.sumCongr
          { toFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          { toFun := fun π => ⟨⟨π.val.val, not_not.mp π.property⟩, π.val.property⟩
            invFun := fun π => ⟨⟨π.val.val, π.property⟩, not_not.mpr π.val.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
    exact (Nat.card_congr e).trans Nat.card_sum
  have opposite (sign : Bool) (n k : ℕ) (hn : 2 ≤ n) :
      signedCount (!sign) n k = properCount sign n k := by
    obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
      endpoint_history_count_kernel (EndpointHistory.stop none n)
    let e : Indecomposable (!sign) n ≃ ProperSigned sign n :=
      Equiv.subtypeEquivRight (fun π => signLaw sign hn π)
    exact Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  let S := positive (signedCount true)
  have positiveCoeff (f : ℕ → ℕ → ℕ) (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k (positive f)) =
        if n = 0 then 0 else (f n k : ℚ) := by
    simp [positive]
  have zCoeff (k n : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff k z) =
        if n = 1 ∧ k = 1 then 1 else 0 := by
    simp only [z, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    by_cases hk : k = 1 <;> by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hk, hn]
  have signedSeries (sign : Bool) :
      positive (signedCount (!sign)) = z + positive (properCount sign) := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [map_add, positiveCoeff, zCoeff]
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · simp [singleSigned, properTiny sign 1 k (by omega)]
    · simp only [Nat.succ_ne_zero, ite_false,
        show ¬(n + 1 + 1 = 1 ∧ k = 1) by omega, zero_add]
      exact_mod_cast opposite sign (n + 1 + 1) k (by omega)
  have S_eq : S = z + R := by
    exact signedSeries false
  have J_eq_proper : J = z + positive (properCount true) := by
    exact signedSeries true
  have U_partition : U = J + R := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [U, J, R, map_add, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      exact_mod_cast partition false n k
  have lengthProduct (f g : PowerSeries ℚ) (n : ℕ)
      (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
      PowerSeries.coeff n (f * g) =
        ∑ c ∈ Finset.Ioo 0 n, PowerSeries.coeff c f * PowerSeries.coeff (n-c) g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n]
    apply (Finset.sum_subset (by
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      exact Finset.mem_range.mpr (by omega)) ?_).symm
    intro c hc hnot
    have h := Finset.mem_range.mp hc
    have hn := hnot
    simp only [Finset.mem_Ioo, not_and, not_lt] at hn
    by_cases hzero : c = 0
    · simp [hzero, hf]
    · have heq : n = c := by have := hn (by omega); omega
      simp [heq, hg]
  have R_product : R = I * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [show I = PowerSeries.C I0 from rfl, PowerSeries.coeff_C_mul,
      lengthProduct I0 (PowerSeries.coeff k U) n (by simp [I0]) (by simp [U, positiveCoeff])]
    simp only [R, positiveCoeff]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords false n k
      simp only [Bool.false_eq_true, ite_false] at h
      rw [show properCount false n k = _ from h]
      push_cast
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp only [I0, U, positiveCoeff, PowerSeries.coeff_mk,
        if_neg (show c ≠ 0 by omega), if_neg (show n-c ≠ 0 by omega)]
      rfl
  have S_product : positive (properCount true) = S * U := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, map_sum]
    simp only [positiveCoeff]
    have productTerm (b : ℕ) :
        PowerSeries.coeff n (PowerSeries.coeff b S * PowerSeries.coeff (k-b) U) =
          ∑ c ∈ Finset.Ioo 0 n,
            (signedCount true c b : ℚ) * (allCount (n-c) (k-b) : ℚ) := by
      rw [lengthProduct _ _ n (by simp [S, positiveCoeff]) (by simp [U, positiveCoeff])]
      apply Finset.sum_congr rfl
      intro c hc
      have h := Finset.mem_Ioo.mp hc
      simp [S, U, positiveCoeff, show c ≠ 0 by omega, show n-c ≠ 0 by omega]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff n (PowerSeries.coeff a S * PowerSeries.coeff b U)) k]
    simp_rw [productTerm]
    rw [Finset.sum_comm]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have h := cutRecords true n k
      simp only [ite_true] at h
      change ((Nat.card {π : ProperSigned true n // rmax π.val.val = k}) : ℚ) = _
      rw [h]
      push_cast
      rfl
  have J_product : J = z + (z + R) * U := by
    rw [J_eq_proper, S_product, S_eq]
  have qIdentify : q = PowerSeries.X *
      (PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [q, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [q, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_largeSchroderSeries,
        Nat.coe_castRingHom]
      have hc := scalarCounts (n+1) (by omega)
      simpa only [Nat.add_sub_cancel] using congrArg (fun m : ℕ => (m : ℚ)) hc
  have qQuadratic : q = PowerSeries.X + PowerSeries.X * q + q ^ 2 := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at h
    rw [qIdentify]
    linear_combination (PowerSeries.X : PowerSeries ℚ) * h
  have I_half : 2 * I0 = q + PowerSeries.X := by
    rw [show (2 : PowerSeries ℚ) * I0 = I0 + I0 by ring]
    apply PowerSeries.ext
    intro n
    simp only [map_add, I0, q, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases n with _ | n
    · norm_num
    rcases n with _ | n
    · simp only [ite_true, (tinyCounts false).2, singletonCount]
      norm_num
    · simp only [Nat.succ_ne_zero, ite_false, show n+1+1 ≠ 1 by omega, add_zero]
      have h := halfCounts false (n+1+1) (by omega)
      have hc : (2 : ℚ) * Nat.card (Indecomposable false (n+1+1)) =
          Nat.card (Avoider (n+1+1)) := by exact_mod_cast h
      linarith
  have I_q : I0 * (1 + q) = q := by
    have h : 2 * (I0 * (1 + q)) = 2 * q := by
      linear_combination (1 + q) * I_half - qQuadratic
    have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
      intro hzero
      have hc := congrArg PowerSeries.constantCoeff hzero
      rw [show (2 : PowerSeries ℚ) = 1 + 1 by ring, map_add, map_one] at hc
      norm_num at hc
    exact mul_left_cancel₀ htwo h
  have lifted : I * (1 + PowerSeries.C q) = PowerSeries.C q := by
    have h := congrArg PowerSeries.C I_q
    simpa only [I, map_mul, map_add, map_one] using h
  have U_J : U = (1 + PowerSeries.C q) * J := by
    linear_combination (1 + PowerSeries.C q) * U_partition +
      (1 + PowerSeries.C q) * R_product + U * lifted
  have R_qJ : R = PowerSeries.C q * J := by
    rw [R_product, U_J]
    calc
      I * ((1 + PowerSeries.C q) * J) = (I * (1 + PowerSeries.C q)) * J := by ring
      _ = _ := by rw [lifted]
  have J_quadratic : J = z + z * (1 + PowerSeries.C q) * J +
      PowerSeries.C q * (1 + PowerSeries.C q) * J ^ 2 := by
    rw [R_qJ, U_J] at J_product
    linear_combination J_product
  exact J_quadratic

noncomputable section


def a : PowerSeries ℚ := PowerSeries.X * (3 + 2*PowerSeries.X)
def b : PowerSeries ℚ := PowerSeries.X * (1 + PowerSeries.X)^3
def h : PowerSeries ℚ := 1 + PowerSeries.X
def L : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.invOfUnit (1-PowerSeries.C a*PowerSeries.X) 1
def w : PowerSeries (PowerSeries ℚ) := PowerSeries.C b*PowerSeries.X^2*L^2
def Cc : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.catalanSeries.map (Nat.castRingHom (PowerSeries ℚ))
def M : PowerSeries (PowerSeries ℚ) :=
  L*PowerSeries.subst w Cc
def t (r : ℕ) : PowerSeries ℚ := PowerSeries.coeff r M

theorem M_eq : M = 1 + PowerSeries.C a*PowerSeries.X*M+
      PowerSeries.C b*PowerSeries.X^2*M^2 := by
  have L_inv : (1-PowerSeries.C a*PowerSeries.X)*L = 1 := by
    exact PowerSeries.mul_invOfUnit _ 1 (by simp [L])
  have w0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hw : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' w0
  have C_eq : Cc^2*PowerSeries.X+1 = Cc := by
    have h0 := congrArg (PowerSeries.map (Nat.castRingHom (PowerSeries ℚ)))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa only [Cc, map_add,map_mul,map_pow,map_one,PowerSeries.map_X] using h0
  have swC : (PowerSeries.subst w Cc)^2*w+1 = PowerSeries.subst w Cc := by
    have h0 := congrArg (PowerSeries.subst w) C_eq
    simpa only [PowerSeries.subst_add hw,PowerSeries.subst_mul hw,
      PowerSeries.subst_pow hw,PowerSeries.subst_X hw,
      show PowerSeries.subst w (1 : PowerSeries (PowerSeries ℚ)) = 1 by
        simpa only [map_one] using (PowerSeries.subst_C (1 : PowerSeries ℚ) (a := w))] using h0
  have H : (1-PowerSeries.C a*PowerSeries.X)*M =
      1+w*(PowerSeries.subst w Cc)^2 := by
    dsimp [M]
    calc
      (1-PowerSeries.C a*PowerSeries.X) * (L*PowerSeries.subst w Cc) =
          PowerSeries.subst w Cc := by rw [← mul_assoc,L_inv,one_mul]
      _ = 1+w*(PowerSeries.subst w Cc)^2 := by linear_combination -swC
  dsimp [M,w] at H ⊢
  linear_combination H

def V : PowerSeries (PowerSeries ℚ) := PowerSeries.mk 1
def wb : PowerSeries (PowerSeries ℚ) := PowerSeries.X * V
def B : PowerSeries (PowerSeries ℚ) := V * PowerSeries.subst wb M

lemma coeff_Vpow (d n : ℕ) :
    PowerSeries.coeff n (V^d) =
      if d = 0 then (if n = 0 then 1 else 0) else
        (Nat.choose (d + n - 1) (d - 1) : PowerSeries ℚ) := by
  cases d with
  | zero => simp [V]
  | succ d =>
      have h := PowerSeries.mk_one_pow_eq_mk_choose_add (PowerSeries ℚ) d
      have hn := congrArg (PowerSeries.coeff n) h
      simpa [V, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hn

theorem coeff_B (n : ℕ) : PowerSeries.coeff n B =
    ∑ d ∈ Finset.range (n+1), (n.choose d : PowerSeries ℚ) * t d := by
  classical
  have hwb : PowerSeries.HasSubst wb :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [wb])
  have first : PowerSeries.coeff n B = ∑ᶠ d,
      t d * PowerSeries.coeff n (V * wb^d) := by
    rw [B, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_subst' hwb, smul_eq_mul, mul_finsum]
    rw [sum_finsum_comm]
    · apply finsum_congr
      intro d
      rw [PowerSeries.coeff_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [t]
      ring
    · intro p hp
      have hs := PowerSeries.coeff_subst_finite' hwb M p.2
      simp only [smul_eq_mul] at hs
      exact Function.HasFiniteSupport.mul_right (fun _ => PowerSeries.coeff p.1 V) hs
  rw [first]
  have coeffterm (d : ℕ) : PowerSeries.coeff n (V * wb^d) =
      if d ≤ n then (n.choose d : PowerSeries ℚ) else 0 := by
    rw [show V * wb^d = PowerSeries.X^d * V^(d+1) by
      simp only [wb, mul_pow, pow_succ]; ring]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hd : d ≤ n
    · rw [if_pos hd, coeff_Vpow]
      simp only [show d+1 ≠ 0 by omega, ite_false]
      rw [show d+1+(n-d)-1=n by omega, show d+1-1=d by omega]
      rw [if_pos hd]
    · rw [if_neg hd, if_neg hd]
  simp_rw [coeffterm]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1)) (by
    intro d hd
    by_contra hout
    have hd' : ¬d ≤ n := by simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using hout
    simp only [Function.mem_support, if_neg hd', mul_zero, ne_eq, not_true_eq_false] at hd)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [if_pos (by have := Finset.mem_range.mp hd; omega), mul_comm]

theorem B_eq : B = 1 + (1 + PowerSeries.C a) * PowerSeries.X * B +
      PowerSeries.C b * PowerSeries.X^2 * B^2 := by
  have V_inv : (1 - PowerSeries.X) * V = 1 := by
    rw [mul_comm]
    simpa [V] using PowerSeries.mk_one_mul_one_sub_eq_one (PowerSeries ℚ)
  have wb0 : PowerSeries.constantCoeff wb = 0 := by simp [wb, V]
  have hwb : PowerSeries.HasSubst wb := PowerSeries.HasSubst.of_constantCoeff_zero' wb0
  have subM := congrArg (PowerSeries.subst wb) M_eq
  simp only [PowerSeries.subst_add hwb,PowerSeries.subst_mul hwb,
    PowerSeries.subst_pow hwb,PowerSeries.subst_C,PowerSeries.subst_X hwb] at subM
  have HB : (1-PowerSeries.X)*B = PowerSeries.subst wb M := by
    dsimp [B]
    rw [← mul_assoc,V_inv,one_mul]
  rw [← HB] at subM
  dsimp [wb] at subM
  have V_right : V * (1 - PowerSeries.X) = 1 := by
    rw [mul_comm, V_inv]
  have xV : PowerSeries.X * V * (1 - PowerSeries.X) = PowerSeries.X := by
    calc
      PowerSeries.X * V * (1 - PowerSeries.X) =
          PowerSeries.X * (V * (1 - PowerSeries.X)) := by ring
      _ = PowerSeries.X := by rw [V_right, mul_one]
  have xV2 : (PowerSeries.X * V)^2 * (1 - PowerSeries.X)^2 = PowerSeries.X^2 := by
    calc
      (PowerSeries.X * V)^2 * (1 - PowerSeries.X)^2 =
          (PowerSeries.X * V * (1 - PowerSeries.X))^2 := by ring
      _ = PowerSeries.X^2 := by rw [xV]
  have sub_one : PowerSeries.subst (PowerSeries.X * V)
      (1 : PowerSeries (PowerSeries ℚ)) = 1 := by
    change PowerSeries.subst (PowerSeries.X * V)
      (PowerSeries.C (1 : PowerSeries ℚ)) = 1
    rw [PowerSeries.subst_C]
    rfl
  rw [sub_one] at subM
  change (1 - PowerSeries.X) * B =
      1 + PowerSeries.C a * (PowerSeries.X * V) * ((1 - PowerSeries.X) * B) +
        PowerSeries.C b * (PowerSeries.X * V)^2 * ((1 - PowerSeries.X) * B)^2 at subM
  have term1 : PowerSeries.C a * (PowerSeries.X * V) *
      ((1 - PowerSeries.X) * B) = PowerSeries.C a * PowerSeries.X * B := by
    calc
      _ = PowerSeries.C a * (PowerSeries.X * V * (1 - PowerSeries.X)) * B := by ring
      _ = _ := by rw [xV]
  have term2 : PowerSeries.C b * (PowerSeries.X * V)^2 *
      ((1 - PowerSeries.X) * B)^2 = PowerSeries.C b * PowerSeries.X^2 * B^2 := by
    calc
      _ = PowerSeries.C b * ((PowerSeries.X * V)^2 * (1 - PowerSeries.X)^2) * B^2 := by ring
      _ = _ := by rw [xV2]
  have hmain : (1-PowerSeries.X)*B =
      1 + PowerSeries.C a*PowerSeries.X*B + PowerSeries.C b*PowerSeries.X^2*B^2 := by
    rw [term1, term2] at subM
    exact subM
  linear_combination hmain

theorem F_eq :
    let F : PowerSeries (PowerSeries ℚ) := PowerSeries.X +
      PowerSeries.X^2 * PowerSeries.C (h^2) * B
    F = PowerSeries.X + PowerSeries.C h * PowerSeries.X * F +
      PowerSeries.C (PowerSeries.X*h) * F^2 := by
  change (PowerSeries.X + PowerSeries.X^2 * PowerSeries.C (h^2) * B) =
    PowerSeries.X + PowerSeries.C h * PowerSeries.X *
      (PowerSeries.X + PowerSeries.X^2 * PowerSeries.C (h^2) * B) +
      PowerSeries.C (PowerSeries.X*h) *
        (PowerSeries.X + PowerSeries.X^2 * PowerSeries.C (h^2) * B)^2
  have hb := B_eq
  have Ch : PowerSeries.C h = 1 + PowerSeries.C PowerSeries.X := by simp [h]
  have Ch2 : PowerSeries.C (h^2) = (1 + PowerSeries.C PowerSeries.X)^2 := by simp [h]
  have Cuh : PowerSeries.C (PowerSeries.X*h) =
      PowerSeries.C PowerSeries.X * PowerSeries.C h := by simp [map_mul]
  have Ca : PowerSeries.C a = PowerSeries.C PowerSeries.X *
      (3 + 2 * PowerSeries.C PowerSeries.X) := by
    dsimp [a]
    simp only [map_mul, map_add, map_ofNat]
  have Cb : PowerSeries.C b = PowerSeries.C PowerSeries.X *
      (1 + PowerSeries.C PowerSeries.X)^3 := by
    simp [b, map_mul, map_add, map_ofNat]
  rw [Ch, Ch2, Cuh, Ch]
  rw [Ca, Cb] at hb
  -- expected universal identity, specialized coefficient ring
  linear_combination PowerSeries.X^2 * (1 + PowerSeries.C PowerSeries.X)^2 * hb

def F : PowerSeries (PowerSeries ℚ) := PowerSeries.X +
  PowerSeries.X^2 * PowerSeries.C (h^2) * B
theorem q0 : PowerSeries.constantCoeff q = 0 := by simp [q]
theorem hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' q0

def substQ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  PowerSeries.substAlgHom hq
lemma substQ_apply (f : PowerSeries ℚ) : substQ f = PowerSeries.subst q f := by
  exact congrFun (PowerSeries.coe_substAlgHom (R := ℚ) hq) f

lemma substQ_X : substQ PowerSeries.X = q := by
  exact PowerSeries.substAlgHom_X _

def actualF : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
    (PowerSeries.map substQ.toRingHom F)

set_option maxHeartbeats 2000000 in
lemma actualF_eq : actualF = z + z * (1+PowerSeries.C q) * actualF +
    PowerSeries.C q * (1+PowerSeries.C q) * actualF^2 := by
  have hF := F_eq
  change F = PowerSeries.X + PowerSeries.C h * PowerSeries.X * F +
    PowerSeries.C (PowerSeries.X*h) * F^2 at hF
  have hs := congrArg (PowerSeries.map substQ.toRingHom) hF
  simp only [map_add,map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X] at hs
  have sx : substQ.toRingHom PowerSeries.X = q := by
    change substQ PowerSeries.X = q
    exact substQ_X
  have sh : substQ.toRingHom h = 1 + q := by
    change substQ h = 1 + q
    simp [h, substQ_X]
  rw [sx, sh] at hs
  have hr := congrArg (PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)) hs
  have rc (c : PowerSeries ℚ) : PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)
      (PowerSeries.C c) = PowerSeries.C c := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    split_ifs with hn
    · simp [hn]
    · simp
  simp only [map_add,map_mul,map_pow,PowerSeries.rescale_X,rc] at hr
  have C1 : PowerSeries.C (1 : PowerSeries ℚ) =
      (1 : PowerSeries (PowerSeries ℚ)) := rfl
  rw [C1] at hr
  have hr' : actualF = PowerSeries.C (PowerSeries.X : PowerSeries ℚ)*PowerSeries.X +
      (1+PowerSeries.C q) * (PowerSeries.C (PowerSeries.X : PowerSeries ℚ)*PowerSeries.X) * actualF +
      PowerSeries.C q * (1+PowerSeries.C q) * actualF^2 := by
    simpa [actualF] using hr
  dsimp [z]
  linear_combination hr'

lemma J0 : PowerSeries.constantCoeff J = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0
      (PowerSeries.mk (fun k => PowerSeries.mk (fun n =>
        if n = 0 then 0 else
          (signedCount false n k : ℚ)))) = 0
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · simp
  · simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false]
    change (signedCount false (n+1) 0 : ℚ) = 0
    have hz := (D5.S1.Words.Patterns.Separable.RecordTransport.actual_four_record_transports_and_rising.2.1
      (n+1) (by omega)).1
    simp only [D5.S1.Words.Patterns.Separable.RecordTransport.irreducibleCount,
      if_neg (by omega : n+1 ≠ 0)] at hz
    exact_mod_cast hz

theorem J_eq_actualF : J = actualF := by
  have jf := D5.S1.Words.Patterns.Separable.RecordAllIndex.actual_weighted_quadratic
  have ff := actualF_eq
  have F0 : PowerSeries.constantCoeff actualF = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [actualF, PowerSeries.coeff_rescale,pow_zero,one_mul,PowerSeries.coeff_map]
    simp [F,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have prod : (1-z*(1+PowerSeries.C q)-PowerSeries.C q*(1+PowerSeries.C q)*(J+actualF)) *
      (J-actualF) = 0 := by
    linear_combination jf-ff
  have nz : (1-z*(1+PowerSeries.C q)-PowerSeries.C q*(1+PowerSeries.C q)*(J+actualF)) ≠ 0 := by
    intro he
    have hz := congrArg PowerSeries.constantCoeff he
    simp [z,J0,F0] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)

theorem J_coeff (n : ℕ) : PowerSeries.coeff (n+2) J =
    (PowerSeries.X : PowerSeries ℚ)^(n+2) * (1+q)^2 *
      ∑ r ∈ Finset.range (n+1), (n.choose r : PowerSeries ℚ)*substQ (t r) := by
  rw [J_eq_actualF]
  simp only [actualF,PowerSeries.coeff_rescale,PowerSeries.coeff_map]
  have hcoeff : PowerSeries.coeff (n+2) F = h^2 * PowerSeries.coeff n B := by
    rw [F,map_add,PowerSeries.coeff_X,
      if_neg (show n+2 ≠ 1 by omega),zero_add]
    rw [mul_assoc,PowerSeries.coeff_X_pow_mul', if_pos (by omega : 2 ≤ n+2),
      show n+2-2=n by omega,PowerSeries.coeff_C_mul]
  rw [hcoeff,coeff_B]
  have sx : substQ.toRingHom PowerSeries.X = q := by
    change substQ PowerSeries.X = q
    exact substQ_X
  have sx' : substQ PowerSeries.X = q := substQ_X
  have map_t (f : PowerSeries ℚ) : substQ.toRingHom f = substQ f := rfl
  simp only [map_mul,map_pow,map_add,map_one, h,map_sum,map_natCast,sx,sx',map_t]
  ring
private lemma binomial_shift_one (v : ℕ → PowerSeries ℚ) (m : ℕ) :
    ∑ r ∈ Finset.range (m+2), (Nat.choose (m+1) r : PowerSeries ℚ) * v r =
      ∑ r ∈ Finset.range (m+1), (Nat.choose m r : PowerSeries ℚ) *
        (v r + v (r+1)) := by
  have shifted :
      (∑ r ∈ Finset.range (m+1), (Nat.choose m (r+1) : PowerSeries ℚ) * v (r+1)) + v 0 =
      ∑ r ∈ Finset.range (m+1), (Nat.choose m r : PowerSeries ℚ) * v r := by
    calc
      _ = (∑ r ∈ Finset.range m, (Nat.choose m (r+1) : PowerSeries ℚ) * v (r+1)) + v 0 := by
        rw [Finset.sum_range_succ]
        simp
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp
  rw [Finset.sum_range_succ' (fun r =>
    (Nat.choose (m+1) r : PowerSeries ℚ) * v r) (m+1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_succ_succ', Nat.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
  linear_combination shifted

private lemma binomial_shift_two (v : ℕ → PowerSeries ℚ) (m : ℕ) :
    ∑ r ∈ Finset.range (m+3), (Nat.choose (m+2) r : PowerSeries ℚ) * v r =
      ∑ r ∈ Finset.range (m+1), (Nat.choose m r : PowerSeries ℚ) *
        (v r + 2*v (r+1) + v (r+2)) := by
  rw [show m+3=(m+1)+2 by omega, show m+2=(m+1)+1 by omega,
    binomial_shift_one v (m+1), binomial_shift_one (fun r => v r+v (r+1)) m]
  apply Finset.sum_congr rfl
  intro r hr
  ring

lemma q_quadratic : q = PowerSeries.X + PowerSeries.X*q + q^2 := by
  obtain ⟨_, scalarCounts, _, _, _, _, _, _, _, _⟩ :=
    D5.S1.Words.Patterns.Separable.ActualCardinality.actual_schroder_cardinality
  have qIdentify : q = PowerSeries.X *
      (PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℚ)) := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | n
    · simp [q, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [q, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
        PowerSeries.coeff_largeSchroderSeries, Nat.coe_castRingHom]
      have hc := scalarCounts (n+1) (by omega)
      simpa only [Nat.add_sub_cancel] using congrArg (fun z : ℕ => (z : ℚ)) hc
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simp only [map_add,map_one,map_mul,PowerSeries.map_X,map_pow] at h
  rw [qIdentify]
  linear_combination (PowerSeries.X : PowerSeries ℚ) * h

lemma time_relation : PowerSeries.X * (1+q) = q*(1-q) := by
  linear_combination -q_quadratic

def G (r : ℕ) : PowerSeries ℚ :=
    (1+PowerSeries.X)^2 * (t r + t (r+1)) -
      PowerSeries.X*(1-PowerSeries.X)*(1+PowerSeries.X) *
        (t r + 2*t (r+1) + t (r+2))

lemma G_nonnegative (r n : ℕ) : 0 ≤ PowerSeries.coeff n (substQ (G r)) := by
  have h :=
    D5.S1.Words.Patterns.Separable.RecordNewtonPositivity.actual_q_record_newton_nonnegative r n
  simpa [G, t, M, L, w, Cc, a, b, substQ_apply] using h

lemma actual_adjacent_difference (m : ℕ) :
    PowerSeries.coeff (m+3) J - PowerSeries.coeff (m+4) J =
      (PowerSeries.X : PowerSeries ℚ)^(m+3) *
        ∑ r ∈ Finset.range (m+1), (Nat.choose m r : PowerSeries ℚ) * substQ (G r) := by
  rw [J_coeff (m+1), J_coeff (m+2),
    binomial_shift_one (fun r => substQ (t r)) m,
    binomial_shift_two (fun r => substQ (t r)) m]
  have hG (r : ℕ) : substQ (G r) =
      (1+q)^2 * (substQ (t r) + substQ (t (r+1))) -
        q*(1-q)*(1+q) *
          (substQ (t r) + 2*substQ (t (r+1)) + substQ (t (r+2))) := by
    simp only [G, map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, substQ_X]
  simp_rw [hG]
  rw [show (PowerSeries.X : PowerSeries ℚ)^(m+4) =
      PowerSeries.X^(m+3) * PowerSeries.X by ring]
  have ht : q*(1-q)*(1+q) = PowerSeries.X*(1+q)^2 := by
    rw [← time_relation]
    ring
  rw [ht]
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [show ∀ (c v : PowerSeries ℚ), c*((1+q)^2*v) =
    (1+q)^2*(c*v) by intros; ring,
    show ∀ (c v : PowerSeries ℚ), c*(PowerSeries.X*(1+q)^2*v) =
    PowerSeries.X*(1+q)^2*(c*v) by intros; ring]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem actual_rmax_decline (n k : ℕ) (hk : 3 ≤ k) :
    irreducibleCount n rmax (k+1) ≤ irreducibleCount n rmax k := by
  by_cases hn : n = 0
  · simp [irreducibleCount, hn]
  have h := congrArg (PowerSeries.coeff n) (actual_adjacent_difference (k-3))
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at h
  rw [show k-3+3=k by omega, show k-3+4=k+1 by omega,
    show k-3+1=k-2 by omega] at h
  have hsum (d : ℕ) :
      0 ≤ PowerSeries.coeff d
        (∑ r ∈ Finset.range (k-2),
          (Nat.choose (k-3) r : PowerSeries ℚ) * substQ (G r)) := by
    simp only [map_sum]
    exact Finset.sum_nonneg (fun r hr => by
      have hg := G_nonnegative r d
      change 0 ≤ PowerSeries.coeff d
        (PowerSeries.C ((Nat.choose (k-3) r : ℕ) : ℚ) * substQ (G r))
      rw [PowerSeries.coeff_C_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hg)
  have nonnegative : 0 ≤ (if k ≤ n then
      PowerSeries.coeff (n-k)
        (∑ r ∈ Finset.range (k-2),
          (Nat.choose (k-3) r : PowerSeries ℚ) * substQ (G r)) else 0) := by
    split_ifs with hkn
    · exact hsum _
    · rfl
  have coeff_J (j : ℕ) :
      PowerSeries.coeff n (PowerSeries.coeff j J) =
        if n = 0 then 0 else (signedCount false n j : ℚ) := by
    change PowerSeries.coeff n
      (PowerSeries.coeff j
        (PowerSeries.mk (fun k => PowerSeries.mk (fun d =>
          if d = 0 then 0 else (signedCount false d k : ℚ))))) = _
    simp
  rw [coeff_J k, coeff_J (k+1), if_neg hn, if_neg hn] at h
  simp only [irreducibleCount, if_neg hn]
  exact_mod_cast (show (signedCount false n (k+1) : ℚ) ≤
      signedCount false n k by linarith)

theorem actual_ckz_conjecture_two :
    ∀ n, 5 ≤ n →
      (∀ k, k < 3 →
        irreducibleCount n rmax k ≤ irreducibleCount n rmax (k+1) ∧
        irreducibleCount n lmin k ≤ irreducibleCount n lmin (k+1) ∧
        reducibleCount n lmax k ≤ reducibleCount n lmax (k+1) ∧
        reducibleCount n rmin k ≤ reducibleCount n rmin (k+1)) ∧
      (∀ k, 3 ≤ k →
        irreducibleCount n rmax (k+1) ≤ irreducibleCount n rmax k ∧
        irreducibleCount n lmin (k+1) ≤ irreducibleCount n lmin k ∧
        reducibleCount n lmax (k+1) ≤ reducibleCount n lmax k ∧
        reducibleCount n rmin (k+1) ≤ reducibleCount n rmin k) ∧
      (∀ k,
        irreducibleCount n rmax k ≤ irreducibleCount n rmax 3 ∧
        irreducibleCount n lmin k ≤ irreducibleCount n lmin 3 ∧
        reducibleCount n lmax k ≤ reducibleCount n lmax 3 ∧
        reducibleCount n rmin k ≤ reducibleCount n rmin 3) := by
  intro n hn
  have transports := actual_four_record_transports_and_rising.1
  have rising := actual_four_record_transports_and_rising.2.2.2.1
  have eqs (k : ℕ) :
      irreducibleCount n lmin k = irreducibleCount n rmax k ∧
      reducibleCount n lmax k = irreducibleCount n rmax k ∧
      reducibleCount n rmin k = irreducibleCount n rmax k := by
    have h := transports n k
    simpa [show ¬(n = 1 ∧ k = 1) by omega] using h
  have rmax_to_three : ∀ k, 3 ≤ k →
      irreducibleCount n rmax k ≤ irreducibleCount n rmax 3 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h3 : k = 3
      · subst k
        exact le_rfl
      · have hprev : 3 ≤ k - 1 := by omega
        have hs := (actual_rmax_decline n (k-1) hprev).trans
          (ih (k-1) (by omega) hprev)
        simpa only [show k-1+1=k by omega] using hs
  have rise_part : ∀ k, k < 3 →
      irreducibleCount n rmax k ≤ irreducibleCount n rmax (k+1) ∧
      irreducibleCount n lmin k ≤ irreducibleCount n lmin (k+1) ∧
      reducibleCount n lmax k ≤ reducibleCount n lmax (k+1) ∧
      reducibleCount n rmin k ≤ reducibleCount n rmin (k+1) := by
    intro k hk
    exact rising n (by omega) k hk
  have decline_part : ∀ k, 3 ≤ k →
      irreducibleCount n rmax (k+1) ≤ irreducibleCount n rmax k ∧
      irreducibleCount n lmin (k+1) ≤ irreducibleCount n lmin k ∧
      reducibleCount n lmax (k+1) ≤ reducibleCount n lmax k ∧
      reducibleCount n rmin (k+1) ≤ reducibleCount n rmin k := by
    intro k hk
    have hr := actual_rmax_decline n k hk
    have ek := eqs k
    have ek1 := eqs (k+1)
    rw [ek.1, ek.2.1, ek.2.2, ek1.1, ek1.2.1, ek1.2.2]
    exact ⟨hr, hr, hr, hr⟩
  have peak_part : ∀ k,
      irreducibleCount n rmax k ≤ irreducibleCount n rmax 3 ∧
      irreducibleCount n lmin k ≤ irreducibleCount n lmin 3 ∧
      reducibleCount n lmax k ≤ reducibleCount n lmax 3 ∧
      reducibleCount n rmin k ≤ reducibleCount n rmin 3 := by
    intro k
    by_cases hk : k < 3
    · interval_cases k
      · have h0 := rise_part 0 (by omega)
        have h1 := rise_part 1 (by omega)
        have h2 := rise_part 2 (by omega)
        exact ⟨h0.1.trans (h1.1.trans h2.1),
          h0.2.1.trans (h1.2.1.trans h2.2.1),
          h0.2.2.1.trans (h1.2.2.1.trans h2.2.2.1),
          h0.2.2.2.trans (h1.2.2.2.trans h2.2.2.2)⟩
      · have h1 := rise_part 1 (by omega)
        have h2 := rise_part 2 (by omega)
        exact ⟨h1.1.trans h2.1,
          h1.2.1.trans h2.2.1,
          h1.2.2.1.trans h2.2.2.1,
          h1.2.2.2.trans h2.2.2.2⟩
      · have h2 := rise_part 2 (by omega)
        exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
    · have hk3 : 3 ≤ k := by omega
      have hr := rmax_to_three k hk3
      have ek := eqs k
      have e3 := eqs 3
      exact ⟨hr,
        (calc
          irreducibleCount n lmin k = irreducibleCount n rmax k := ek.1
          _ ≤ irreducibleCount n rmax 3 := hr
          _ = irreducibleCount n lmin 3 := e3.1.symm),
        (calc
          reducibleCount n lmax k = irreducibleCount n rmax k := ek.2.1
          _ ≤ irreducibleCount n rmax 3 := hr
          _ = reducibleCount n lmax 3 := e3.2.1.symm),
        (calc
          reducibleCount n rmin k = irreducibleCount n rmax k := ek.2.2
          _ ≤ irreducibleCount n rmax 3 := hr
          _ = reducibleCount n rmin 3 := e3.2.2.symm)⟩
  exact ⟨rise_part, decline_part, peak_part⟩

end
end D5.S1.Words.Patterns.Separable.RecordAllIndex
end

-- ===== from lean/Conjectures/CKZBridge.lean =====
section
/-! Bridge the actual-permutation counts to the certified series. Several low-coefficient and cardinality arguments are adapted from the Apache-2.0 trureturing sources pinned in CKZUpstream/PROVENANCE.md. -/
set_option linter.unusedSimpArgs false

namespace CKZBridge
open D5.S1.Words.Patterns.Separable.RecordPeak
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.RecordTransport
open D5.S1.Words.Patterns.Separable.RecordFirstDecline
open D5.S1.Words.Patterns.Separable.RecordAllIndex

theorem q_eq_map : q = PowerSeries.map (Int.castRingHom ℚ) CKZComposition.R := by
  ext n
  cases n with
  | zero => simp [q, CKZComposition.R_coeff, CKZ.schroder]
  | succ n =>
    have h := actual_schroder_cardinality.2.1 (n+1) (by omega)
    simp [q, PowerSeries.coeff_map, CKZComposition.R_coeff, CKZ.schroder, h]

noncomputable def F1q : PowerSeries ℚ := PowerSeries.X*(1+q)
noncomputable def F2q : PowerSeries ℚ := PowerSeries.X^2*(1+q)^3
noncomputable def F3q : PowerSeries ℚ := PowerSeries.X^3*(1+q)^4*(1+2*q)
noncomputable def H2q : PowerSeries ℚ := PowerSeries.X^2*q*(1+q)^2

theorem map_F1 : PowerSeries.map (Int.castRingHom ℚ) CKZLowSeries.F1 = F1q := by
  simp [CKZLowSeries.F1, CKZLowSeries.t, F1q, q_eq_map]

theorem map_F2 : PowerSeries.map (Int.castRingHom ℚ) CKZLowSeries.F2 = F2q := by
  simp [CKZLowSeries.F2, CKZLowSeries.t, F2q, q_eq_map]

theorem map_F3 : PowerSeries.map (Int.castRingHom ℚ) CKZLowSeries.F3 = F3q := by
  simp [CKZLowSeries.F3, CKZLowSeries.t, F3q, q_eq_map, map_ofNat]

theorem map_H2 : PowerSeries.map (Int.castRingHom ℚ) CKZLowSeries.H2 = H2q := by
  simp [CKZLowSeries.H2, CKZLowSeries.t, H2q, q_eq_map]

theorem low1_coeff (n : ℕ) (hn : n ≠ 1) : PowerSeries.coeff n F1q ≤ PowerSeries.coeff n F2q := by
  rw [← map_F1, ← map_F2, PowerSeries.coeff_map, PowerSeries.coeff_map]
  change ((PowerSeries.coeff n CKZLowSeries.F1 : ℤ) : ℚ) ≤ ((PowerSeries.coeff n CKZLowSeries.F2 : ℤ) : ℚ)
  exact_mod_cast CKZLowSeries.low1_coeff n hn

theorem low2_coeff (n : ℕ) : PowerSeries.coeff n F3q ≤ PowerSeries.coeff n F2q := by
  rw [← map_F3, ← map_F2, PowerSeries.coeff_map, PowerSeries.coeff_map]
  change ((PowerSeries.coeff n CKZLowSeries.F3 : ℤ) : ℚ) ≤ ((PowerSeries.coeff n CKZLowSeries.F2 : ℤ) : ℚ)
  exact_mod_cast CKZLowSeries.low2_coeff n

theorem low3_coeff (n : ℕ) : PowerSeries.coeff n H2q ≤ PowerSeries.coeff n F1q := by
  rw [← map_H2, ← map_F1, PowerSeries.coeff_map, PowerSeries.coeff_map]
  change ((PowerSeries.coeff n CKZLowSeries.H2 : ℤ) : ℚ) ≤ ((PowerSeries.coeff n CKZLowSeries.F1 : ℤ) : ℚ)
  exact_mod_cast CKZLowSeries.low3_coeff n

theorem J0 : PowerSeries.coeff 0 J = 0 := by
  change PowerSeries.coeff 0 (PowerSeries.mk (fun k => PowerSeries.mk (fun n =>
    if n = 0 then 0 else (signedCount false n k : ℚ)))) = 0
  simp only [PowerSeries.coeff_mk]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mk, map_zero]
  by_cases hn : n = 0
  · simp [hn]
  · have h := (actual_four_record_transports_and_rising.2.1 n (by omega)).1
    simp only [irreducibleCount, if_neg hn] at h
    simp [hn, signedCount, h]

theorem normalizedJ : J =
      PowerSeries.C (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X +
      PowerSeries.C (PowerSeries.X * (1+q)) * (PowerSeries.X * J) +
      PowerSeries.C (q * (1+q)) * J^2 := by
  calc
    J = z + z * (1 + PowerSeries.C q) * J + PowerSeries.C q * (1 + PowerSeries.C q) * J^2 :=
      actual_four_record_first_decline.2.2.1
    _ = _ := by simp only [map_mul, map_add, map_one, z]; ring

theorem J1 : PowerSeries.coeff 1 J = PowerSeries.X := by
  have h := congrArg (PowerSeries.coeff 1) normalizedJ
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_succ_X_mul, J0, mul_zero] at h
  simp only [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, J0,
    zero_mul, add_zero, zero_add] at h
  have J0' : PowerSeries.constantCoeff J = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, J0]
  norm_num at h
  simpa [J0'] using h
theorem J2 : PowerSeries.coeff 2 J = PowerSeries.X^2 * (1+q)^2 := by
  have h := congrArg (PowerSeries.coeff 2) normalizedJ
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    show ¬(2 = 1) by omega, mul_zero,
    PowerSeries.coeff_succ_X_mul, J1] at h
  simp only [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, J0, J1,
    zero_mul, mul_zero, add_zero, zero_add] at h
  norm_num at h
  rw [J1] at h
  linear_combination h
theorem J3 : PowerSeries.coeff 3 J = PowerSeries.X^3 * (1+q)^3 * (1+2*q) := by
  have h := congrArg (PowerSeries.coeff 3) normalizedJ
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    show ¬(3 = 1) by omega, ite_false, mul_zero,
    PowerSeries.coeff_succ_X_mul, J2] at h
  norm_num only [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self, J0, J1, J2,
    zero_mul, mul_zero, add_zero, zero_add] at h
  linear_combination h

theorem U_factor : U = PowerSeries.C (1+q) * J := by
  simpa only [map_add, map_one] using actual_four_record_first_decline.1

theorem U1 : PowerSeries.coeff 1 U = F1q := by
  rw [U_factor, PowerSeries.coeff_C_mul, J1]
  simp [F1q, mul_comm]

theorem U2 : PowerSeries.coeff 2 U = F2q := by
  rw [U_factor, PowerSeries.coeff_C_mul, J2]
  dsimp [F2q]
  ring

theorem U3 : PowerSeries.coeff 3 U = F3q := by
  rw [U_factor, PowerSeries.coeff_C_mul, J3]
  dsimp [F3q]
  ring

theorem proper2 : PowerSeries.coeff 2 R = H2q := by
  rw [actual_four_record_first_decline.2.1, PowerSeries.coeff_C_mul, J2]
  dsimp [H2q]
  ring

theorem coeff_U (n k : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (PowerSeries.coeff k U) = (allCount n k : ℚ) := by
  change PowerSeries.coeff n (PowerSeries.coeff k (PowerSeries.mk (fun j => PowerSeries.mk (fun d =>
    if d = 0 then 0 else (allCount d j : ℚ))))) = _
  simp [hn]

theorem coeff_proper (n k : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (PowerSeries.coeff k R) = (properCount false n k : ℚ) := by
  change PowerSeries.coeff n (PowerSeries.coeff k (PowerSeries.mk (fun j => PowerSeries.mk (fun d =>
    if d = 0 then 0 else (properCount false d j : ℚ))))) = _
  simp [hn]

theorem actual_low1 (n : ℕ) (hn : 2 ≤ n) : allCount n 1 ≤ allCount n 2 := by
  have h := low1_coeff n (by omega)
  rw [← U1, ← U2, coeff_U n 1 (by omega), coeff_U n 2 (by omega)] at h
  exact_mod_cast h

theorem actual_low2 (n : ℕ) (hn : 0 < n) : allCount n 3 ≤ allCount n 2 := by
  have h := low2_coeff n
  rw [← U3, ← U2, coeff_U n 3 (by omega), coeff_U n 2 (by omega)] at h
  exact_mod_cast h

theorem actual_low3 (n : ℕ) (hn : 0 < n) : properCount false n 2 ≤ allCount n 1 := by
  have h := low3_coeff n
  rw [← proper2, ← U1, coeff_proper n 2 (by omega), coeff_U n 1 (by omega)] at h
  exact_mod_cast h

theorem proper1 : PowerSeries.coeff 1 R = PowerSeries.X*q := by
  rw [actual_four_record_first_decline.2.1, PowerSeries.coeff_C_mul, J1]
  ring

theorem actual_one_counts (n : ℕ) (hn : 2 ≤ n) : allCount n 1 = properCount false n 1 := by
  have h : PowerSeries.coeff n (PowerSeries.coeff 1 U) =
      PowerSeries.coeff n (PowerSeries.coeff 1 R) := by
    rw [U1, proper1]
    simp only [F1q]
    have hx : PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X, if_neg (by omega : n ≠ 1)]
    have e : (PowerSeries.X : PowerSeries ℚ) * (1+q) = PowerSeries.X + PowerSeries.X*q := by ring
    rw [e, map_add, hx, zero_add]
  rw [coeff_U n 1 (by omega), coeff_proper n 1 (by omega)] at h
  exact_mod_cast h

theorem actual_proper_first_decline (n : ℕ) (hn : 2 ≤ n) :
    properCount false n 2 ≤ properCount false n 1 := by
  rw [← actual_one_counts n hn]
  exact actual_low3 n (by omega)

def Nonneg (f : PowerSeries ℚ) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f

theorem nonneg_mul {f g : PowerSeries ℚ} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f*g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hf ij.1) (hg ij.2)

theorem q_nonneg : Nonneg q := by
  intro n
  rw [q_eq_map, PowerSeries.coeff_map, CKZComposition.R_coeff]
  change (0 : ℚ) ≤ ((CKZ.schroder n : ℕ) : ℚ)
  exact Nat.cast_nonneg _

theorem one_add_q_nonneg : Nonneg (1+q) := by
  intro n
  simp only [map_add]
  exact add_nonneg (by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num) (q_nonneg n)

theorem J_difference_nonneg (k : ℕ) (hk : 3 ≤ k) :
    Nonneg (PowerSeries.coeff k J - PowerSeries.coeff (k+1) J) := by
  intro n
  simp only [map_sub]
  have coeff_J (j : ℕ) : PowerSeries.coeff n (PowerSeries.coeff j J) =
      if n = 0 then 0 else (signedCount false n j : ℚ) := by
    change PowerSeries.coeff n (PowerSeries.coeff j (PowerSeries.mk (fun k => PowerSeries.mk (fun d =>
      if d = 0 then 0 else (signedCount false d k : ℚ))))) = _
    simp
  rw [coeff_J, coeff_J]
  by_cases hn : n = 0
  · simp [hn]
  · have h := actual_rmax_decline n k hk
    simp only [irreducibleCount, if_neg hn] at h
    simp only [if_neg hn]
    have h' : (signedCount false n (k+1) : ℚ) ≤ signedCount false n k := by
      exact_mod_cast h
    linarith

theorem U_tail_nonneg (k : ℕ) (hk : 3 ≤ k) :
    Nonneg (PowerSeries.coeff k U - PowerSeries.coeff (k+1) U) := by
  rw [U_factor, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← mul_sub]
  exact nonneg_mul one_add_q_nonneg (J_difference_nonneg k hk)

theorem proper_tail_nonneg (k : ℕ) (hk : 3 ≤ k) :
    Nonneg (PowerSeries.coeff k R - PowerSeries.coeff (k+1) R) := by
  rw [actual_four_record_first_decline.2.1, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← mul_sub]
  exact nonneg_mul q_nonneg (J_difference_nonneg k hk)

theorem actual_all_tail (n k : ℕ) (hn : 0 < n) (hk : 3 ≤ k) :
    allCount n (k+1) ≤ allCount n k := by
  have h := U_tail_nonneg k hk n
  simp only [map_sub] at h
  rw [coeff_U n k (by omega), coeff_U n (k+1) (by omega)] at h
  exact_mod_cast (show (allCount n (k+1) : ℚ) ≤ allCount n k by linarith)

theorem actual_proper_tail (n k : ℕ) (hn : 0 < n) (hk : 3 ≤ k) :
    properCount false n (k+1) ≤ properCount false n k := by
  have h := proper_tail_nonneg k hk n
  simp only [map_sub] at h
  rw [coeff_proper n k (by omega), coeff_proper n (k+1) (by omega)] at h
  exact_mod_cast (show (properCount false n (k+1) : ℚ) ≤ properCount false n k by linarith)

theorem I0_nonneg : Nonneg I0 := by
  intro n
  simp only [I0, PowerSeries.coeff_mk]
  split_ifs <;> positivity

theorem proper_second_nonneg : Nonneg (PowerSeries.coeff 2 R - PowerSeries.coeff 3 R) := by
  rw [actual_four_record_first_decline.2.2.2.1]
  change Nonneg (PowerSeries.coeff 2 (PowerSeries.C I0 * U) - PowerSeries.coeff 3 (PowerSeries.C I0 * U))
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, U2, U3, ← mul_sub]
  apply nonneg_mul I0_nonneg
  intro n
  simp only [map_sub]
  have h := low2_coeff n
  linarith

theorem actual_proper_second_decline (n : ℕ) (hn : 0 < n) :
    properCount false n 3 ≤ properCount false n 2 := by
  have h := proper_second_nonneg n
  simp only [map_sub] at h
  rw [coeff_proper n 2 (by omega), coeff_proper n 3 (by omega)] at h
  exact_mod_cast (show (properCount false n 3 : ℚ) ≤ properCount false n 2 by linarith)

theorem partition (n k : ℕ) (stat : Equiv.Perm (Fin n) → ℕ) (hn : n ≠ 0) :
    allStatCount n stat k = irreducibleCount n stat k + reducibleCount n stat k := by
  classical
  simp only [irreducibleCount, reducibleCount, if_neg hn]
  let sign := false
  let P (π : Avoider n) := HasProperCut sign π.val
  let F (π : Avoider n) := stat π.val = k
  let e : {π : Avoider n // F π} ≃
      {π : Indecomposable sign n // stat π.val.val = k} ⊕
      {π : ProperSigned sign n // stat π.val.val = k} :=
    (Equiv.sumCompl (fun π : {π : Avoider n // F π} => ¬P π.val)).symm.trans
      (Equiv.sumCongr
        { toFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
          invFun := fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        { toFun := fun π => ⟨⟨π.val.val, not_not.mp π.property⟩, π.val.property⟩
          invFun := fun π => ⟨⟨π.val.val, π.property⟩, not_not.mpr π.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
  exact (Nat.card_congr e).trans Nat.card_sum

theorem other_equalities (n k : ℕ) (hn : 2 ≤ n) :
    reducibleCount n lmin k = properCount false n k ∧
    irreducibleCount n lmax k = properCount false n k ∧
    irreducibleCount n rmin k = properCount false n k := by
  have hsym := actual_four_record_transports_and_rising.2.2.2.2 n k
  have htrans := actual_four_record_transports_and_rising.1 n k
  simp only [show ¬(n = 1 ∧ k = 1) by omega, ite_false, add_zero] at htrans
  have pR := partition n k rmax (by omega)
  have pL := partition n k lmin (by omega)
  have pM := partition n k lmax (by omega)
  have pm := partition n k rmin (by omega)
  change allCount n k = irreducibleCount n rmax k + properCount false n k at pR
  rw [hsym.1] at pL
  rw [hsym.2.1] at pM
  rw [hsym.2.2] at pm
  omega

theorem actual_all_zero (n : ℕ) (hn : 0 < n) : allCount n 0 = 0 := by
  have h : PowerSeries.coeff 0 U = 0 := by rw [U_factor, PowerSeries.coeff_C_mul, J0, mul_zero]
  have h' := congrArg (PowerSeries.coeff n) h
  rw [coeff_U n 0 (by omega)] at h'
  simpa using h'

theorem all_right_maxima_unimodal (n : ℕ) (hn : 3 ≤ n) :
    (∀ k, k < 2 → allCount n k ≤ allCount n (k+1)) ∧
    (∀ k, 2 ≤ k → allCount n (k+1) ≤ allCount n k) := by
  constructor
  · intro k hk
    interval_cases k
    · rw [actual_all_zero n (by omega)]
      exact Nat.zero_le _
    · exact actual_low1 n (by omega)
  · intro k hk
    by_cases h : k = 2
    · subst k
      exact actual_low2 n (by omega)
    · exact actual_all_tail n k (by omega) (by omega)

theorem proper_right_maxima_decreasing (n : ℕ) (hn : 2 ≤ n) :
    ∀ k, 1 ≤ k → properCount false n (k+1) ≤ properCount false n k := by
  intro k hk
  by_cases h1 : k = 1
  · subst k
    exact actual_proper_first_decline n hn
  by_cases h2 : k = 2
  · subst k
    exact actual_proper_second_decline n (by omega)
  · exact actual_proper_tail n k (by omega) (by omega)

theorem four_records_unimodal (n : ℕ) (hn : 3 ≤ n) :
    (∀ k, k < 2 →
      allStatCount n rmax k ≤ allStatCount n rmax (k+1) ∧
      allStatCount n lmin k ≤ allStatCount n lmin (k+1) ∧
      allStatCount n lmax k ≤ allStatCount n lmax (k+1) ∧
      allStatCount n rmin k ≤ allStatCount n rmin (k+1)) ∧
    (∀ k, 2 ≤ k →
      allStatCount n rmax (k+1) ≤ allStatCount n rmax k ∧
      allStatCount n lmin (k+1) ≤ allStatCount n lmin k ∧
      allStatCount n lmax (k+1) ≤ allStatCount n lmax k ∧
      allStatCount n rmin (k+1) ≤ allStatCount n rmin k) := by
  have hr := all_right_maxima_unimodal n hn
  have hs (k : ℕ) := actual_four_record_transports_and_rising.2.2.2.2 n k
  constructor
  · intro k hk
    have h := hr.1 k hk
    change allCount n k ≤ allCount n (k+1) at h
    have e : allStatCount n rmax k = allCount n k := rfl
    have e' : allStatCount n rmax (k+1) = allCount n (k+1) := rfl
    rw [e, e', (hs k).1, (hs k).2.1, (hs k).2.2,
      (hs (k+1)).1, (hs (k+1)).2.1, (hs (k+1)).2.2]
    exact ⟨h,h,h,h⟩
  · intro k hk
    have h := hr.2 k hk
    have e : allStatCount n rmax k = allCount n k := rfl
    have e' : allStatCount n rmax (k+1) = allCount n (k+1) := rfl
    rw [e, e', (hs k).1, (hs k).2.1, (hs k).2.2,
      (hs (k+1)).1, (hs (k+1)).2.1, (hs (k+1)).2.2]
    exact ⟨h,h,h,h⟩

theorem four_class_decreasing_of_two (n : ℕ) (hn : 2 ≤ n) :
    ∀ k, 1 ≤ k →
      reducibleCount n rmax (k+1) ≤ reducibleCount n rmax k ∧
      reducibleCount n lmin (k+1) ≤ reducibleCount n lmin k ∧
      irreducibleCount n lmax (k+1) ≤ irreducibleCount n lmax k ∧
      irreducibleCount n rmin (k+1) ≤ irreducibleCount n rmin k := by
  intro k hk
  have h := proper_right_maxima_decreasing n hn k hk
  have eqs := other_equalities n k hn
  have eqs' := other_equalities n (k+1) hn
  change properCount false n (k+1) ≤ properCount false n k ∧ _
  rw [eqs.1, eqs.2.1, eqs.2.2, eqs'.1, eqs'.2.1, eqs'.2.2]
  exact ⟨h,h,h,h⟩

theorem singletonRecords (π : Equiv.Perm (Fin 1)) :
    rmax π = 1 ∧ lmin π = 1 ∧ lmax π = 1 ∧ rmin π = 1 := by
  have noComparison : ∀ i j : Fin 1, ¬i < j := by
    intro i j
    simp only [Fin.lt_def]
    omega
  have hr : ∀ i, IsRightMaximum π i := fun i j h => (noComparison i j h).elim
  have hl : ∀ i, IsLeftMinimum π i := fun i j h => (noComparison j i h).elim
  have hm : ∀ i, IsLeftMaximum π i := fun i j h => (noComparison j i h).elim
  have hn : ∀ i, IsRightMinimum π i := fun i j h => (noComparison i j h).elim
  simp [rmax, lmin, lmax, rmin, hr, hl, hm, hn]

theorem singleton_irreducible_tail (stat : Equiv.Perm (Fin 1) → ℕ)
    (hs : ∀ π, stat π = 1) (k : ℕ) (hk : 1 ≤ k) :
    irreducibleCount 1 stat (k+1) = 0 := by
  simp only [irreducibleCount, Nat.one_ne_zero, ite_false]
  have : IsEmpty {π : Indecomposable false 1 // stat π.val.val = k+1} :=
    ⟨fun π => by have h := hs π.val.val.val; rw [π.property] at h; omega⟩
  exact Nat.card_of_isEmpty

theorem singleton_reducible (stat : Equiv.Perm (Fin 1) → ℕ) (k : ℕ) :
    reducibleCount 1 stat k = 0 := by
  have : IsEmpty {π : ProperSigned false 1 // stat π.val.val = k} :=
    ⟨fun π => by obtain ⟨c, hp, hb, _⟩ := π.val.property; omega⟩
  exact Nat.card_of_isEmpty

theorem four_class_decreasing (n : ℕ) (hn : 0 < n) :
    ∀ k, 1 ≤ k →
      reducibleCount n rmax (k+1) ≤ reducibleCount n rmax k ∧
      reducibleCount n lmin (k+1) ≤ reducibleCount n lmin k ∧
      irreducibleCount n lmax (k+1) ≤ irreducibleCount n lmax k ∧
      irreducibleCount n rmin (k+1) ≤ irreducibleCount n rmin k := by
  by_cases h : n = 1
  · subst n
    intro k hk
    rw [singleton_reducible rmax (k+1), singleton_reducible lmin (k+1),
      singleton_irreducible_tail lmax (fun π => (singletonRecords π).2.2.1) k hk,
      singleton_irreducible_tail rmin (fun π => (singletonRecords π).2.2.2) k hk]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact four_class_decreasing_of_two n (by omega)

end CKZBridge
end

namespace CKZPlatformBridge
open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)
open D5.S1.Words.Patterns.Separable.ProperCut (pattern2413 pattern3142)
open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.RecordPeak
open D5.S1.Words.Patterns.Separable.RecordTransport
open D5.S1.Words.Patterns.Separable.ActualCardinality

lemma card_lt (n k : ℕ) (hkn : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hkn]

lemma contains_iff {n : ℕ} (τ : Equiv.Perm (Fin 4)) (pat : Fin 4 → ℕ)
    (hτ : ∀ i j : Fin 4, τ i < τ j ↔ pat i < pat j) (p : Equiv.Perm (Fin n)) :
    Prove2MeCKZRecordDistributions.Contains pat p ↔ Contains τ p := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨OrderEmbedding.ofStrictMono σ hσ, fun i j => ?_⟩
    rw [hτ, ← h i j]
    exact Fin.lt_def.symm
  · rintro ⟨f, h⟩
    refine ⟨f, f.strictMono, fun i j => ?_⟩
    rw [← hτ, h i j]
    exact Fin.lt_def.symm

lemma separable_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeCKZRecordDistributions.Separable p ↔ Avoids p := by
  unfold Prove2MeCKZRecordDistributions.Separable Avoids
  rw [contains_iff pattern2413 ![2,4,1,3] (by decide),
    contains_iff pattern3142 ![3,1,4,2] (by decide)]

/-- A permutation mapping `[0,k)` into `[0,k)` maps `[k,n)` into `[k,n)`. -/
lemma high_of_low {n k : ℕ} (p : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, i.val < k → (p i).val < k) (j : Fin n) (hj : k ≤ j.val) :
    k ≤ (p j).val := by
  classical
  by_contra hlt
  push_neg at hlt
  -- the k + 1 points `{i | i < k} ∪ {j}` map injectively into `{v | v < k}`
  let S : Finset (Fin n) := insert j (Finset.univ.filter (fun i : Fin n => i.val < k))
  have hkn : k ≤ n := le_trans hj (le_of_lt j.isLt)
  have hcardS : S.card = k + 1 := by
    have hnot : j ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp; omega
    rw [Finset.card_insert_of_notMem hnot]
    congr 1
    rw [card_lt n k hkn]
  have hmaps : ∀ i ∈ S, p i ∈ Finset.univ.filter (fun v : Fin n => v.val < k) := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with rfl | hi
    · exact hlt
    · exact h i hi
  have hle := Finset.card_le_card_of_injOn p hmaps (fun a _ b _ hab => p.injective hab)
  rw [hcardS, card_lt n k hkn] at hle
  omega

/-- If every early value lies below every late value, early values are below the cut. -/
lemma low_of_cut {n k : ℕ} (p : Equiv.Perm (Fin n)) (hkn : k ≤ n)
    (h : ∀ i j : Fin n, i.val < k → k ≤ j.val → p i < p j) (i : Fin n) (hi : i.val < k) :
    (p i).val < k := by
  classical
  by_contra hge
  push_neg at hge
  -- the n - k + 1 points `{j | k ≤ j}` ∪ {i} map injectively into `{v | p i ≤ v}`
  let S : Finset (Fin n) := insert i (Finset.univ.filter (fun j : Fin n => k ≤ j.val))
  let T : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => (p i).val ≤ v.val)
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n => k ≤ j.val) := by simp; omega
  have hcardS : S.card = n - k + 1 := by
    rw [Finset.card_insert_of_notMem hnot]
    congr 1
    have := card_lt n k hkn
    have htot : (Finset.univ.filter (fun j : Fin n => k ≤ j.val)).card +
        (Finset.univ.filter (fun j : Fin n => j.val < k)).card = n := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter (fun j : Fin n => k ≤ j.val)) ∪
            (Finset.univ.filter (fun j : Fin n => j.val < k)) = Finset.univ := by
          ext x; simp; omega
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    omega
  have hcardT : T.card ≤ n - (p i).val := by
    have hsub : T ⊆ (Finset.univ.filter (fun v : Fin n => (p i).val ≤ v.val)) := le_rfl
    have : T.card + (Finset.univ.filter (fun v : Fin n => v.val < (p i).val)).card = n := by
      rw [← Finset.card_union_of_disjoint]
      · have : T ∪ (Finset.univ.filter (fun v : Fin n => v.val < (p i).val)) = Finset.univ := by
          ext x; simp [T]; omega
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    rw [card_lt n (p i).val (le_of_lt (p i).isLt)] at this
    omega
  have hmaps : ∀ j ∈ S, p j ∈ T := by
    intro j hj
    simp only [S, T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact le_rfl
    · exact le_of_lt (h i j hi hj)
  have hle := Finset.card_le_card_of_injOn p hmaps (fun a _ b _ hab => p.injective hab)
  rw [hcardS] at hle
  omega

lemma reducible_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeCKZRecordDistributions.Reducible p ↔ HasProperCut false p := by
  unfold Prove2MeCKZRecordDistributions.Reducible HasProperCut
  constructor
  · rintro ⟨k, hk0, hkn, h⟩
    refine ⟨k, hk0, hkn, fun i j hi hj => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    have h1 := h i hi
    have h2 := high_of_low p h j hj
    rw [Fin.lt_def]; omega
  · rintro ⟨k, hk0, hkn, h⟩
    refine ⟨k, hk0, hkn, fun i hi => low_of_cut p hkn.le (fun i j hi hj => ?_) i hi⟩
    have := h i j hi hj
    simpa using this

lemma records_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeCKZRecordDistributions.records p .rightMax = rmax p ∧
    Prove2MeCKZRecordDistributions.records p .leftMin = lmin p ∧
    Prove2MeCKZRecordDistributions.records p .leftMax = lmax p ∧
    Prove2MeCKZRecordDistributions.records p .rightMin = rmin p := by
  classical
  unfold Prove2MeCKZRecordDistributions.records rmax lmin lmax rmin
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | rfl
    | (congr 1; ext i; simp [Prove2MeCKZRecordDistributions.IsRecord, IsRightMaximum,
        IsLeftMinimum, IsLeftMaximum, IsRightMinimum])

lemma count_reducible {n : ℕ} (stat : Prove2MeCKZRecordDistributions.Record)
    (f : Equiv.Perm (Fin n) → ℕ)
    (hf : ∀ p, Prove2MeCKZRecordDistributions.records p stat = f p) (k : ℕ) :
    Prove2MeCKZRecordDistributions.count n stat .reducible k = reducibleCount n f k := by
  classical
  unfold Prove2MeCKZRecordDistributions.count reducibleCount
  rw [Nat.card_eq_fintype_card]
  let e : {π : ProperSigned false n // f π.val.val = k} ≃
      {p : Equiv.Perm (Fin n) // Prove2MeCKZRecordDistributions.Separable p ∧
        Prove2MeCKZRecordDistributions.InClass p .reducible ∧
        Prove2MeCKZRecordDistributions.records p stat = k} :=
    { toFun := fun π => ⟨π.1.1.1, (separable_iff _).2 π.1.1.2,
        (reducible_iff _).2 π.1.2, by rw [hf]; exact π.2⟩
      invFun := fun p => ⟨⟨⟨p.1, (separable_iff _).1 p.2.1⟩, (reducible_iff _).1 p.2.2.1⟩,
        by rw [← hf]; exact p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

lemma count_irreducible {n : ℕ} (hn : 0 < n) (stat : Prove2MeCKZRecordDistributions.Record)
    (f : Equiv.Perm (Fin n) → ℕ)
    (hf : ∀ p, Prove2MeCKZRecordDistributions.records p stat = f p) (k : ℕ) :
    Prove2MeCKZRecordDistributions.count n stat .irreducible k = irreducibleCount n f k := by
  classical
  unfold Prove2MeCKZRecordDistributions.count irreducibleCount
  rw [if_neg (by omega), Nat.card_eq_fintype_card]
  let e : {π : Indecomposable false n // f π.val.val = k} ≃
      {p : Equiv.Perm (Fin n) // Prove2MeCKZRecordDistributions.Separable p ∧
        Prove2MeCKZRecordDistributions.InClass p .irreducible ∧
        Prove2MeCKZRecordDistributions.records p stat = k} :=
    { toFun := fun π => ⟨π.1.1.1, (separable_iff _).2 π.1.1.2,
        ⟨hn, fun h => π.1.2 ((reducible_iff _).1 h)⟩, by rw [hf]; exact π.2⟩
      invFun := fun p => ⟨⟨⟨p.1, (separable_iff _).1 p.2.1⟩,
        fun h => p.2.2.1.2 ((reducible_iff _).2 h)⟩, by rw [← hf]; exact p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]


lemma count_all {n : ℕ} (stat : Prove2MeCKZRecordDistributions.Record)
    (f : Equiv.Perm (Fin n) → ℕ)
    (hf : ∀ p, Prove2MeCKZRecordDistributions.records p stat = f p) (k : ℕ) :
    Prove2MeCKZRecordDistributions.count n stat .all k = allStatCount n f k := by
  classical
  unfold Prove2MeCKZRecordDistributions.count allStatCount
  rw [Nat.card_eq_fintype_card]
  let e : {π : Avoider n // f π.val = k} ≃
      {p : Equiv.Perm (Fin n) // Prove2MeCKZRecordDistributions.Separable p ∧
        Prove2MeCKZRecordDistributions.InClass p .all ∧
        Prove2MeCKZRecordDistributions.records p stat = k} :=
    { toFun := fun π => ⟨π.1.1, (separable_iff _).2 π.1.2, trivial, by rw [hf]; exact π.2⟩
      invFun := fun p => ⟨⟨p.1, (separable_iff _).1 p.2.1⟩, by rw [← hf]; exact p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

end CKZPlatformBridge

open Prove2MeCKZRecordDistributions

open scoped BigOperators

theorem solution (n : ℕ) (_hn : 3 ≤ n) (stat : Record) :
    (∀ j < 2, count n stat .all j ≤ count n stat .all (j+1)) ∧
    (∀ j ≥ 2, count n stat .all (j+1) ≤ count n stat .all j) := by
  have H := CKZBridge.four_records_unimodal n _hn
  have hr := fun p => CKZPlatformBridge.records_eq (n := n) p
  cases stat with
  | rightMax =>
    simp only [CKZPlatformBridge.count_all .rightMax _ (fun p => (hr p).1)]
    exact ⟨fun j hj => (H.1 j hj).1, fun j hj => (H.2 j hj).1⟩
  | leftMin =>
    simp only [CKZPlatformBridge.count_all .leftMin _ (fun p => (hr p).2.1)]
    exact ⟨fun j hj => (H.1 j hj).2.1, fun j hj => (H.2 j hj).2.1⟩
  | leftMax =>
    simp only [CKZPlatformBridge.count_all .leftMax _ (fun p => (hr p).2.2.1)]
    exact ⟨fun j hj => (H.1 j hj).2.2.1, fun j hj => (H.2 j hj).2.2.1⟩
  | rightMin =>
    simp only [CKZPlatformBridge.count_all .rightMin _ (fun p => (hr p).2.2.2)]
    exact ⟨fun j hj => (H.1 j hj).2.2.2, fun j hj => (H.2 j hj).2.2.2⟩
