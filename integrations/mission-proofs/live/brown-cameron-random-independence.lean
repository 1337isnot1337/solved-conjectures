import Definitions.Def_Prove2MeIndependenceRoots
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 7 modules in the import closure of
`BrownCameronStability`: BrownCameronStability/RootObstruction, /Model, /Threshold, /Bounds,
/Asymptotics, /Assembly and BrownCameronStability).
Lean formalization committed by Cinna Davis; written proof in
`results/brown-cameron-stability/PROOF.md`.
This file uses only the imports `Definitions.Def_Prove2MeIndependenceRoots` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order
(imports removed), under Lean 4.33.1 / Mathlib 0df444a3. One source edit: the lemma
`pr_ge_of_cover` (from Assembly.lean) gets the binder `{p : ℝ}` written out, which the source
left to an auto-bound implicit; nothing else in the source is changed. A new bridge section (`W3Bridge`, at the end) identifies the platform's edge-set
probability `eventProbability`, `coefficient`, `independencePolynomial`,
`HasPositiveRealPartRoot` and `FailsLogConcavity` with the source's `gnpProb`,
`indepCount`, `indepPoly`, `HasRootRePos` and `NotLogConcave`.

The source code is distributed under the MIT License:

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
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/BrownCameronStability/RootObstruction.lean =====
section
/-! Deterministic root obstruction: a real polynomial of degree `k ≥ 3` with positive leading
coefficient and all complex zeros in the closed left half-plane satisfies
`a_{k-1} a_{k-2} ≥ a_k a_{k-3}`. -/

open Polynomial

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace BrownCameronStability

/-- The low-coefficient condition preserved under multiplication. -/
def LowGood (Q : ℝ[X]) : Prop :=
  0 ≤ Q.coeff 0 ∧ 0 ≤ Q.coeff 1 ∧ 0 ≤ Q.coeff 2 ∧ 0 ≤ Q.coeff 3 ∧
    Q.coeff 0 * Q.coeff 3 ≤ Q.coeff 1 * Q.coeff 2

lemma coeff_mul_zero' (A B : ℝ[X]) : (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
  simp [coeff_mul]

lemma coeff_mul_one' (A B : ℝ[X]) :
    (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]

lemma coeff_mul_two' (A B : ℝ[X]) :
    (A * B).coeff 2 = A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]; ring

lemma coeff_mul_three' (A B : ℝ[X]) :
    (A * B).coeff 3 = A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 + A.coeff 2 * B.coeff 1
      + A.coeff 3 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]; ring

lemma LowGood.mul {A B : ℝ[X]} (hA : LowGood A) (hB : LowGood B) : LowGood (A * B) := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := hA
  obtain ⟨b0, b1, b2, b3, hb⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_mul_zero']; positivity
  · rw [coeff_mul_one']; positivity
  · rw [coeff_mul_two']; positivity
  · rw [coeff_mul_three']; positivity
  · rw [coeff_mul_zero', coeff_mul_one', coeff_mul_two', coeff_mul_three']
    have key : (A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0) *
        (A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0) -
        A.coeff 0 * B.coeff 0 * (A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 +
          A.coeff 2 * B.coeff 1 + A.coeff 3 * B.coeff 0) =
        A.coeff 0 ^ 2 * (B.coeff 1 * B.coeff 2 - B.coeff 0 * B.coeff 3) +
        B.coeff 0 ^ 2 * (A.coeff 1 * A.coeff 2 - A.coeff 0 * A.coeff 3) +
        A.coeff 0 * A.coeff 1 * B.coeff 1 ^ 2 + A.coeff 1 ^ 2 * B.coeff 0 * B.coeff 1 := by ring
    have h1 : 0 ≤ A.coeff 0 ^ 2 * (B.coeff 1 * B.coeff 2 - B.coeff 0 * B.coeff 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ B.coeff 0 ^ 2 * (A.coeff 1 * A.coeff 2 - A.coeff 0 * A.coeff 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ A.coeff 0 * A.coeff 1 * B.coeff 1 ^ 2 + A.coeff 1 ^ 2 * B.coeff 0 * B.coeff 1 := by
      positivity
    linarith

/-- Every complex zero of the real polynomial `P` lies in the closed left half-plane. -/
def ClosedLeftRoots (P : ℝ[X]) : Prop := ∀ z : ℂ, aeval z P = 0 → z.re ≤ 0

lemma lowGood_reverse_aux (d : ℕ) : ∀ P : ℝ[X], P.natDegree = d → 0 < P.leadingCoeff →
    ClosedLeftRoots P → LowGood P.reverse := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hdeg hlead hroots
  have hP0 : P ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlead; exact lt_irrefl _ hlead
  -- generic step: P = D * Q with D monic, LowGood D.reverse, roots of Q are roots of P
  have step : ∀ D Q : ℝ[X], P = D * Q → D.Monic → 0 < D.natDegree → LowGood D.reverse →
      LowGood P.reverse := by
    intro D Q hPDQ hDm hDdeg hDgood
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hPDQ; exact hP0 hPDQ
    have hlc : Q.leadingCoeff = P.leadingCoeff := by
      rw [hPDQ, leadingCoeff_mul, hDm.leadingCoeff, one_mul]
    have hdegQ : Q.natDegree < d := by
      rw [← hdeg, hPDQ, natDegree_mul hDm.ne_zero hQ0]; omega
    have hQgood := ih _ hdegQ Q rfl (hlc ▸ hlead) (by
      intro z hz
      apply hroots z
      rw [hPDQ, map_mul, hz, mul_zero])
    rw [hPDQ, reverse_mul_of_domain]
    exact hDgood.mul hQgood
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- constant polynomial
    subst hd
    rw [eq_C_of_natDegree_eq_zero hdeg] at hlead ⊢
    rw [leadingCoeff_C] at hlead
    have : (C (P.coeff 0)).reverse = C (P.coeff 0) := by
      simp [reverse]
    rw [this]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_C, hlead.le]
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z P = 0 :=
      IsAlgClosed.exists_aeval_eq_zero _ P (by
        rw [degree_eq_natDegree hP0, hdeg]; exact_mod_cast hd.ne')
    have hre := hroots z hz
    by_cases him : z.im = 0
    · -- real root
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hroot : IsRoot P z.re := by
        have : aeval ((z.re : ℂ)) P = ((eval z.re P : ℝ) : ℂ) := aeval_ofReal P z.re
        rw [← hzr, hz] at this
        exact_mod_cast this.symm
      obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
      refine step _ Q hQ (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; norm_num) ?_
      have hd1 : (X - C z.re).natDegree = 1 := natDegree_X_sub_C _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [coeff_reverse, hd1, revAt_le, coeff_X, coeff_C, revAt, hre]
    · obtain ⟨Q, hQ⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hz him
      have hw0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      obtain ⟨w, hw⟩ : ∃ w, ‖z‖ ^ 2 = w := ⟨_, rfl⟩
      rw [hw] at hQ hw0
      have hmon : (X ^ 2 - C (2 * z.re) * X + C w : ℝ[X]).Monic := by
        apply Monic.add_of_left
        · apply Monic.sub_of_left (monic_X_pow 2)
          rw [degree_X_pow]
          calc degree (C (2 * z.re) * X) ≤ 1 := degree_C_mul_X_le _
            _ < 2 := by norm_num
        · rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
          · calc degree (C w) ≤ 0 := degree_C_le
              _ < 2 := by norm_num
          · rw [degree_X_pow]
            calc degree (C (2 * z.re) * X) ≤ 1 := degree_C_mul_X_le _
              _ < 2 := by norm_num
      have hd2 : (X ^ 2 - C (2 * z.re) * X + C w : ℝ[X]).natDegree = 2 := by
        have := natDegree_quadratic (R := ℝ) (a := 1) (b := -(2 * z.re)) (c := w) one_ne_zero
        convert this using 2
        simp [sub_eq_add_neg]
      refine step _ Q hQ hmon (by rw [hd2]; norm_num) ?_
      set D : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C w with hD
      have c0 : D.reverse.coeff 0 = 1 := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c1 : D.reverse.coeff 1 = -(2 * z.re) := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c2 : D.reverse.coeff 2 = w := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c3 : D.reverse.coeff 3 = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have := reverse_natDegree_le D
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [c0, c1, c2, c3] <;>
        nlinarith

theorem lowGood_reverse (P : ℝ[X]) (hlead : 0 < P.leadingCoeff) (hroots : ClosedLeftRoots P) :
    LowGood P.reverse :=
  lowGood_reverse_aux _ P rfl hlead hroots

/-- **Deterministic root obstruction.** -/
theorem coeff_ineq_of_closedLeftRoots (P : ℝ[X]) (k : ℕ) (hk : 3 ≤ k) (hdeg : P.natDegree = k)
    (hlead : 0 < P.leadingCoeff) (hroots : ClosedLeftRoots P) :
    P.coeff k * P.coeff (k - 3) ≤ P.coeff (k - 1) * P.coeff (k - 2) := by
  obtain ⟨-, -, -, -, h⟩ := lowGood_reverse P hlead hroots
  simp only [coeff_reverse, hdeg] at h
  rw [revAt_le (by omega), revAt_le (by omega), revAt_le (by omega), revAt_le (by omega)] at h
  simpa using h

/-- Contrapositive form: a strict violation forces a zero with positive real part. -/
theorem exists_root_re_pos_of_coeff_lt (P : ℝ[X]) (k : ℕ) (hk : 3 ≤ k) (hdeg : P.natDegree = k)
    (hlead : 0 < P.leadingCoeff)
    (hlt : P.coeff (k - 1) * P.coeff (k - 2) < P.coeff k * P.coeff (k - 3)) :
    ∃ z : ℂ, aeval z P = 0 ∧ 0 < z.re := by
  by_contra h
  push Not at h
  have := coeff_ineq_of_closedLeftRoots P k hk hdeg hlead (fun z hz => h z hz)
  linarith

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability/Model.lean =====
section
/-! The finite product probability space of `G(n,p)`: independent Bernoulli coordinates
indexed by the unordered pairs of distinct vertices. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

/-- Unordered pairs of distinct vertices of `Fin n`. -/
abbrev Pairs (n : ℕ) := {z : Sym2 (Fin n) // ¬ z.IsDiag}

/-- Sample space: an edge indicator for each pair. -/
abbrev Omega (n : ℕ) := Pairs n → Bool

variable {n : ℕ}

/-- Product weight of an outcome. -/
noncomputable def wt (p : ℝ) (ω : Omega n) : ℝ := ∏ e, if ω e then p else 1 - p

/-- Expectation. -/
noncomputable def ex (p : ℝ) (f : Omega n → ℝ) : ℝ := ∑ ω, wt p ω * f ω

open Classical in
/-- Indicator of an event. -/
noncomputable def ind (A : Omega n → Prop) (ω : Omega n) : ℝ := if A ω then 1 else 0

/-- Probability of an event. -/
noncomputable def pr (p : ℝ) (A : Omega n → Prop) : ℝ := ex p (ind A)

section Generic

variable {p : ℝ}

lemma ind_nonneg (A : Omega n → Prop) (ω : Omega n) : 0 ≤ ind A ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (A : Omega n → Prop) (ω : Omega n) : ind A ω ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_of {A : Omega n → Prop} {ω : Omega n} (h : A ω) : ind A ω = 1 := by
  unfold ind; simp [h]

lemma ind_of_not {A : Omega n → Prop} {ω : Omega n} (h : ¬ A ω) : ind A ω = 0 := by
  unfold ind; simp [h]

lemma wt_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (ω : Omega n) : 0 ≤ wt p ω := by
  unfold wt
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> linarith

lemma sum_wt (p : ℝ) : ∑ ω : Omega n, wt p ω = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Pairs n => (Finset.univ : Finset Bool))
    (fun _ b => if b then p else 1 - p)
  rw [Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]
  simp

lemma ex_add (f g : Omega n → ℝ) : ex p (fun ω => f ω + g ω) = ex p f + ex p g := by
  unfold ex; rw [← Finset.sum_add_distrib]; congr 1; ext ω; ring

lemma ex_smul (c : ℝ) (f : Omega n → ℝ) : ex p (fun ω => c * f ω) = c * ex p f := by
  unfold ex; rw [Finset.mul_sum]; congr 1; ext ω; ring

lemma ex_sub (f g : Omega n → ℝ) : ex p (fun ω => f ω - g ω) = ex p f - ex p g := by
  unfold ex; rw [← Finset.sum_sub_distrib]; congr 1; ext ω; ring

lemma ex_const (c : ℝ) : ex p (fun _ : Omega n => c) = c := by
  unfold ex; rw [← Finset.sum_mul, sum_wt, one_mul]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → Omega n → ℝ) :
    ex p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex p (f i) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ex_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Omega n → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    ex p f ≤ ex p g := by
  unfold ex
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (h ω) (wt_nonneg hp hp1 ω)

lemma ex_congr {f g : Omega n → ℝ} (h : ∀ ω, f ω = g ω) : ex p f = ex p g := by
  unfold ex; congr 1; ext ω; rw [h]

lemma pr_congr {A B : Omega n → Prop} (h : ∀ ω, A ω ↔ B ω) : pr p A = pr p B := by
  have : A = B := funext fun ω => propext (h ω)
  subst this; rfl

lemma pr_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop) : 0 ≤ pr p A := by
  have := ex_mono hp hp1 (f := fun _ => (0:ℝ)) (g := ind A) (fun ω => ind_nonneg A ω)
  rwa [ex_const] at this

lemma pr_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop) : pr p A ≤ 1 := by
  have := ex_mono hp hp1 (f := ind A) (g := fun _ => (1:ℝ)) (fun ω => ind_le_one A ω)
  rwa [ex_const] at this

lemma pr_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {A B : Omega n → Prop} (h : ∀ ω, A ω → B ω) :
    pr p A ≤ pr p B := by
  apply ex_mono hp hp1
  intro ω
  by_cases hA : A ω
  · rw [ind_of hA, ind_of (h ω hA)]
  · rw [ind_of_not hA]; exact ind_nonneg _ _

lemma pr_true : pr p (fun _ : Omega n => True) = 1 := by
  unfold pr
  rw [← ex_const (p := p) (n := n) 1]
  apply ex_congr; intro ω; exact ind_of trivial

lemma pr_not (A : Omega n → Prop) : pr p (fun ω => ¬ A ω) = 1 - pr p A := by
  unfold pr
  rw [← ex_const (p := p) (n := n) 1, ← ex_sub]
  apply ex_congr; intro ω
  by_cases h : A ω
  · rw [ind_of h, ind_of_not (by simpa using h)]; ring
  · rw [ind_of_not h, ind_of (show ¬ A ω from h)]; ring

lemma pr_or_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : Omega n → Prop) :
    pr p (fun ω => A ω ∨ B ω) ≤ pr p A + pr p B := by
  unfold pr
  rw [← ex_add]
  apply ex_mono hp hp1
  intro ω
  by_cases hA : A ω
  · rw [ind_of (Or.inl hA), ind_of hA]; linarith [ind_nonneg B ω]
  · by_cases hB : B ω
    · rw [ind_of (Or.inr hB), ind_of hB]; linarith [ind_nonneg A ω]
    · rw [ind_of_not (by tauto), ind_of_not hA, ind_of_not hB]; norm_num

/-- Markov's inequality for a nonnegative variable at level `c > 0`. -/
lemma markov (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Omega n → ℝ) (hf : ∀ ω, 0 ≤ f ω) {c : ℝ}
    (hc : 0 < c) : pr p (fun ω => c ≤ f ω) ≤ ex p f / c := by
  rw [le_div_iff₀ hc]
  unfold pr
  rw [mul_comm, ← ex_smul]
  apply ex_mono hp hp1
  intro ω
  by_cases h : c ≤ f ω
  · rw [ind_of h]; linarith
  · rw [ind_of_not h]; nlinarith [hf ω]

/-- Chebyshev's inequality. -/
lemma chebyshev (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Omega n → ℝ) (m : ℝ) {c : ℝ} (hc : 0 < c) :
    pr p (fun ω => c ≤ |f ω - m|) ≤ ex p (fun ω => (f ω - m) ^ 2) / c ^ 2 := by
  have h := markov hp hp1 (fun ω => (f ω - m) ^ 2) (fun ω => sq_nonneg _) (pow_pos hc 2)
  refine le_trans (pr_mono hp hp1 ?_) h
  intro ω hω
  have h0 : 0 ≤ c := hc.le
  calc c ^ 2 ≤ |f ω - m| ^ 2 := pow_le_pow_left₀ h0 hω 2
    _ = (f ω - m) ^ 2 := sq_abs _

/-- An event depends only on the coordinates outside `F`. -/
def DepOutside (F : Finset (Pairs n)) (A : Omega n → Prop) : Prop :=
  ∀ ω ω' : Omega n, (∀ e, e ∉ F → ω e = ω' e) → (A ω ↔ A ω')

/-- Flipping one coordinate. -/
def flip (e : Pairs n) (ω : Omega n) : Omega n := Function.update ω e (!ω e)

lemma flip_flip (e : Pairs n) (ω : Omega n) : flip e (flip e ω) = ω := by
  unfold flip
  ext e'
  by_cases h : e' = e
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Single-coordinate independence. -/
lemma pr_coord_false_and (p : ℝ) (e : Pairs n) (B : Omega n → Prop)
    (hB : ∀ ω, B ω ↔ B (flip e ω)) :
    pr p (fun ω => ω e = false ∧ B ω) = (1 - p) * pr p B := by
  classical
  let τ : Equiv.Perm (Omega n) :=
    { toFun := flip e, invFun := flip e, left_inv := flip_flip e, right_inv := flip_flip e }
  set R : Omega n → ℝ := fun ω => ∏ e' ∈ Finset.univ.erase e, if ω e' then p else 1 - p with hR
  have hwt : ∀ ω, wt p ω = (if ω e then p else 1 - p) * R ω := by
    intro ω; unfold wt; rw [hR]
    exact (Finset.mul_prod_erase _ (fun e' => if ω e' then p else 1 - p) (Finset.mem_univ e)).symm
  have hRflip : ∀ ω, R (flip e ω) = R ω := by
    intro ω; rw [hR]; simp only
    apply Finset.prod_congr rfl
    intro e' he'
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    simp [flip, Function.update_of_ne hne]
  have hflip_e : ∀ ω, flip e ω e = !ω e := by intro ω; simp [flip]
  -- the two halves
  set Sf := ∑ ω, wt p ω * ind (fun ω => ω e = false ∧ B ω) ω with hSf
  set St := ∑ ω, wt p ω * ind (fun ω => ω e = true ∧ B ω) ω with hSt
  have hsplit : pr p B = Sf + St := by
    unfold pr ex
    rw [hSf, hSt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_add]
    congr 1
    cases hω : ω e
    · by_cases hb : B ω
      · rw [ind_of hb, ind_of ⟨hω, hb⟩, ind_of_not (by simp [hω])]; ring
      · rw [ind_of_not hb, ind_of_not (by tauto), ind_of_not (by tauto)]; ring
    · by_cases hb : B ω
      · rw [ind_of hb, ind_of_not (by simp [hω]), ind_of ⟨hω, hb⟩]; ring
      · rw [ind_of_not hb, ind_of_not (by tauto), ind_of_not (by tauto)]; ring
  have hSt' : St = ∑ ω, wt p (flip e ω) * ind (fun ω => ω e = false ∧ B ω) ω := by
    rw [hSt]
    refine (Fintype.sum_equiv τ _ _ ?_).symm
    intro ω
    show wt p (flip e ω) * ind (fun ω => ω e = false ∧ B ω) ω =
      wt p (flip e ω) * ind (fun ω => ω e = true ∧ B ω) (flip e ω)
    congr 1
    unfold ind
    congr 1
    apply propext
    show (ω e = false ∧ B ω) ↔ (flip e ω e = true ∧ B (flip e ω))
    rw [hflip_e, ← hB]
    cases ω e <;> simp
  have key : (1 - p) * St = p * Sf := by
    rw [hSt', hSf, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ω e = false ∧ B ω
    · rw [ind_of h, hwt, hwt, hRflip, hflip_e, h.1]; simp; ring
    · rw [ind_of_not h]; ring
  unfold pr ex at hsplit ⊢
  rw [hsplit]
  show Sf = (1 - p) * (Sf + St)
  linarith

/-- **Independence of disjoint edge sets.** -/
theorem pr_absent_and (p : ℝ) (F : Finset (Pairs n)) (A : Omega n → Prop)
    (hA : DepOutside F A) :
    pr p (fun ω => (∀ e ∈ F, ω e = false) ∧ A ω) = (1 - p) ^ F.card * pr p A := by
  classical
  induction F using Finset.induction_on generalizing A with
  | empty => simp
  | insert e F heF ih =>
    have hA' : DepOutside F A := by
      intro ω ω' h
      apply hA
      intro e' he'
      apply h
      intro hm; exact he' (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem heF, pow_succ, mul_comm ((1 - p) ^ F.card), mul_assoc,
      ← ih A hA']
    rw [← pr_coord_false_and p e]
    · apply pr_congr
      intro ω
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    · intro ω
      have hagree : ∀ e', e' ∉ insert e F → ω e' = flip e ω e' := by
        intro e' he'
        have hne : e' ≠ e := fun h => he' (h ▸ Finset.mem_insert_self e F)
        simp [flip, Function.update_of_ne hne]
      have hF : ∀ e' ∈ F, flip e ω e' = ω e' := by
        intro e' he'
        have hne : e' ≠ e := fun h => heF (h ▸ he')
        simp [flip, Function.update_of_ne hne]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e' he' => by rw [hF e' he']; exact h1 e' he', (hA _ _ hagree).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun e' he' => by rw [← hF e' he']; exact h1 e' he', (hA _ _ hagree).2 h2⟩

theorem pr_absent (p : ℝ) (F : Finset (Pairs n)) :
    pr p (fun ω => ∀ e ∈ F, ω e = false) = (1 - p) ^ F.card := by
  have := pr_absent_and p F (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [pr_true, mul_one] at this
  rw [← this]
  apply pr_congr; intro ω; simp

end Generic

section Graph

lemma ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

lemma ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

variable {p : ℝ}

/-- The pairs of distinct vertices lying inside `S`. -/
def pairsOf (S : Finset (Fin n)) : Finset (Pairs n) :=
  Finset.univ.filter (fun e => ∀ v ∈ e.1, v ∈ S)

/-- `S` is independent in the outcome `ω`. -/
def IndepIn (ω : Omega n) (S : Finset (Fin n)) : Prop := ∀ e ∈ pairsOf S, ω e = false

lemma mem_pairsOf {S : Finset (Fin n)} {e : Pairs n} : e ∈ pairsOf S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp [pairsOf]

lemma pairsOf_inter (S T : Finset (Fin n)) : pairsOf S ∩ pairsOf T = pairsOf (S ∩ T) := by
  ext e
  simp only [Finset.mem_inter, mem_pairsOf]
  exact ⟨fun h v hv => ⟨h.1 v hv, h.2 v hv⟩,
    fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩

lemma card_pairsOf (S : Finset (Fin n)) : (pairsOf S).card = S.card.choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag S, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_pairsOf, Finset.mem_image,
    Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair]
  induction z using Sym2.ind with
  | _ a b =>
  constructor
  · rintro ⟨⟨z, hz⟩, h, rfl⟩
    refine ⟨a, b, ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b), ?_⟩, rfl⟩
    intro hab; exact hz (Sym2.mk_isDiag_iff.mpr hab)
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, hxyab⟩
    refine ⟨⟨s(a, b), ?_⟩, ?_, rfl⟩
    · rw [← hxyab, Sym2.mk_isDiag_iff]; exact hxy
    · intro v hv
      have hv' : v ∈ s(a, b) := hv
      rw [Sym2.mem_iff] at hv'
      rcases Sym2.eq_iff.mp hxyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hv' with rfl | rfl <;> assumption

lemma pairsOf_eq_empty {S : Finset (Fin n)} (h : S.card ≤ 1) : pairsOf S = ∅ := by
  rw [← Finset.card_eq_zero, card_pairsOf]
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h' | h' <;> rw [h'] <;> rfl

lemma card_pairsOf_union (S T : Finset (Fin n)) :
    (pairsOf S ∪ pairsOf T).card + (S ∩ T).card.choose 2 =
      S.card.choose 2 + T.card.choose 2 := by
  classical
  rw [← card_pairsOf, ← card_pairsOf, ← card_pairsOf, ← pairsOf_inter]
  exact Finset.card_union_add_card_inter _ _

/-- The `h`-subsets of the vertex set. -/
def kSets (n h : ℕ) : Finset (Finset (Fin n)) := Finset.powersetCard h Finset.univ

lemma card_kSets (n h : ℕ) : (kSets n h).card = n.choose h := by
  simp [kSets]

open Classical in
/-- The number of independent `h`-sets. -/
noncomputable def X (h : ℕ) (ω : Omega n) : ℕ := ((kSets n h).filter (fun S => IndepIn ω S)).card

lemma X_cast (h : ℕ) (ω : Omega n) :
    (X h ω : ℝ) = ∑ S ∈ kSets n h, ind (fun ω => IndepIn ω S) ω := by
  classical
  unfold X ind
  rw [Finset.card_filter]
  push_cast
  rfl

lemma pr_indep (p : ℝ) (S : Finset (Fin n)) :
    pr p (fun ω => IndepIn ω S) = (1 - p) ^ S.card.choose 2 := by
  rw [← card_pairsOf, ← pr_absent]
  rfl

lemma pr_indep_and (p : ℝ) (S T : Finset (Fin n)) :
    pr p (fun ω => IndepIn ω S ∧ IndepIn ω T) = (1 - p) ^ (pairsOf S ∪ pairsOf T).card := by
  classical
  rw [← pr_absent]
  apply pr_congr
  intro ω
  simp only [IndepIn, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩

/-- The mean `binom(n,h) q^{binom(h,2)}`. -/
noncomputable def mu (n h : ℕ) (q : ℝ) : ℝ := (n.choose h : ℝ) * q ^ h.choose 2

lemma ex_X (p : ℝ) (h : ℕ) : ex p (fun ω : Omega n => (X h ω : ℝ)) = mu n h (1 - p) := by
  rw [ex_congr (fun ω => X_cast h ω), ex_sum]
  have : ∀ S ∈ kSets n h, ex p (ind (fun ω => IndepIn ω S)) = (1 - p) ^ h.choose 2 := by
    intro S hS
    have hc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    rw [← hc]; exact pr_indep p S
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_kSets, nsmul_eq_mul]
  rfl

lemma ind_and (A B : Omega n → Prop) (ω : Omega n) :
    ind A ω * ind B ω = ind (fun ω => A ω ∧ B ω) ω := by
  unfold ind; split_ifs <;> simp_all

lemma ex_X_sq (p : ℝ) (h : ℕ) : ex p (fun ω : Omega n => (X h ω : ℝ) ^ 2) =
    ∑ S ∈ kSets n h, ∑ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card := by
  have e1 : ∀ ω, (X h ω : ℝ) ^ 2 = ∑ S ∈ kSets n h, ∑ T ∈ kSets n h,
      ind (fun ω => IndepIn ω S ∧ IndepIn ω T) ω := by
    intro ω
    rw [X_cast, sq, Finset.sum_mul_sum]
    simp_rw [ind_and]
  rw [ex_congr e1, ex_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [ex_sum]
  apply Finset.sum_congr rfl; intro T _
  exact pr_indep_and p S T

/-- Ordered pairs of distinct `h`-sets sharing at least two vertices. -/
noncomputable def D (p : ℝ) (n h : ℕ) : ℝ :=
  ∑ S ∈ kSets n h, ∑ T ∈ (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card),
    (1 - p) ^ (pairsOf S ∪ pairsOf T).card

lemma D_nonneg (hp1 : p ≤ 1) (h : ℕ) : 0 ≤ D p n h := by
  unfold D
  apply Finset.sum_nonneg; intro S _
  apply Finset.sum_nonneg; intro T _
  apply pow_nonneg; linarith

lemma ex_X_sq_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    ex p (fun ω : Omega n => (X h ω : ℝ) ^ 2) ≤ mu n h (1 - p) ^ 2 + mu n h (1 - p) + D p n h := by
  classical
  have hq : 0 ≤ 1 - p := by linarith
  rw [ex_X_sq]
  have pt : ∀ S ∈ kSets n h, ∀ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card ≤
      (if T = S then (1 - p) ^ h.choose 2 else 0) + (1 - p) ^ (2 * h.choose 2) +
      (if T ≠ S ∧ 2 ≤ (S ∩ T).card then (1 - p) ^ (pairsOf S ∪ pairsOf T).card else 0) := by
    intro S hS T hT
    have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = h := (Finset.mem_powersetCard.mp hT).2
    have hu := card_pairsOf_union S T
    by_cases hTS : T = S
    · subst hTS
      rw [ite_pos' rfl, Finset.union_self, card_pairsOf, hTc, ite_neg' (by simp)]
      have : 0 ≤ (1 - p) ^ (2 * h.choose 2) := by positivity
      linarith
    · rw [ite_neg' hTS]
      by_cases h2 : 2 ≤ (S ∩ T).card
      · rw [ite_pos' ⟨hTS, h2⟩]
        have : 0 ≤ (1 - p) ^ (2 * h.choose 2) := by positivity
        linarith
      · rw [ite_neg' (by tauto)]
        have h01 : (S ∩ T).card ≤ 1 := by omega
        have hc0 : (S ∩ T).card.choose 2 = 0 := by
          rcases (show (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 by omega) with h' | h' <;>
            rw [h'] <;> rfl
        rw [hc0, hSc, hTc, add_zero] at hu
        rw [hu, two_mul]
        linarith
  calc ∑ S ∈ kSets n h, ∑ T ∈ kSets n h, (1 - p) ^ (pairsOf S ∪ pairsOf T).card
      ≤ ∑ S ∈ kSets n h, ∑ T ∈ kSets n h,
        ((if T = S then (1 - p) ^ h.choose 2 else 0) + (1 - p) ^ (2 * h.choose 2) +
        (if T ≠ S ∧ 2 ≤ (S ∩ T).card then (1 - p) ^ (pairsOf S ∪ pairsOf T).card else 0)) := by
        apply Finset.sum_le_sum; intro S hS
        apply Finset.sum_le_sum; intro T hT
        exact pt S hS T hT
    _ = mu n h (1 - p) ^ 2 + mu n h (1 - p) + D p n h := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, card_kSets,
          nsmul_eq_mul, D, Finset.sum_filter]
        rw [Finset.sum_ite_of_true (fun S hS => hS)]
        simp only [Finset.sum_const, card_kSets, nsmul_eq_mul, mu]
        rw [pow_mul']
        ring

lemma ex_X_var_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    ex p (fun ω : Omega n => ((X h ω : ℝ) - mu n h (1 - p)) ^ 2) ≤ mu n h (1 - p) + D p n h := by
  have e : ∀ ω : Omega n, ((X h ω : ℝ) - mu n h (1 - p)) ^ 2 =
      (X h ω : ℝ) ^ 2 + (-(2 * mu n h (1 - p)) * (X h ω : ℝ) + mu n h (1 - p) ^ 2) := by
    intro ω; ring
  rw [ex_congr e, ex_add, ex_add, ex_smul, ex_const, ex_X]
  have := ex_X_sq_le hp0 hp1 h (n := n)
  nlinarith

/-- Chebyshev concentration for the count of independent `h`-sets. -/
lemma pr_X_dev (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hmu : 0 < mu n h (1 - p)) :
    pr p (fun ω : Omega n => ε * mu n h (1 - p) ≤ |(X h ω : ℝ) - mu n h (1 - p)|) ≤
      (mu n h (1 - p) + D p n h) / (ε * mu n h (1 - p)) ^ 2 := by
  refine le_trans (chebyshev hp0 hp1 _ _ (mul_pos hε hmu)) ?_
  apply div_le_div_of_nonneg_right (ex_X_var_le hp0 hp1 h) (by positivity)

/-- Markov for the number of independent `h`-sets. -/
lemma pr_X_pos (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    pr p (fun ω : Omega n => 1 ≤ X h ω) ≤ mu n h (1 - p) := by
  have := markov hp0 hp1 (fun ω : Omega n => (X h ω : ℝ)) (fun ω => by positivity) one_pos
  rw [div_one, ex_X] at this
  refine le_trans (le_of_eq ?_) this
  apply pr_congr; intro ω; simp


lemma pr_add_ind {A B C : Omega n → Prop} (h : ∀ ω, ind A ω = ind B ω + ind C ω) :
    pr p A = pr p B + pr p C := by
  unfold pr; rw [← ex_add]; exact ex_congr h

/-- **Avoidance recursion (Janson-type upper bound).** For every `k`,
`Pr(X_k = 0) ≤ (1 - s)^M + D_k` with `s = q^{binom(k,2)}`, `M = binom(n,k)` and `D_k` the sum
over ordered pairs of distinct `k`-sets sharing at least two vertices. -/
theorem pr_X_eq_zero_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    pr p (fun ω : Omega n => X k ω = 0) ≤
      (1 - (1 - p) ^ k.choose 2) ^ n.choose k + D p n k := by
  classical
  set K := kSets n k with hK
  set M := K.card with hMdef
  have hM : M = n.choose k := card_kSets n k
  set q := 1 - p with hqdef
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set s := q ^ k.choose 2 with hsdef
  have hs0 : 0 ≤ s := pow_nonneg hq0 _
  have hs1 : s ≤ 1 := pow_le_one₀ hq0 hq1
  let σ : Fin M → Finset (Fin n) := fun i => (K.equivFin.symm i).1
  have hσK : ∀ i, σ i ∈ K := fun i => (K.equivFin.symm i).2
  have hσinj : Function.Injective σ := fun i j h =>
    K.equivFin.symm.injective (Subtype.ext h)
  have hσc : ∀ i, (σ i).card = k := fun i => (Finset.mem_powersetCard.mp (hσK i)).2
  have reindex : ∀ f : Finset (Fin n) → ℝ, ∑ i : Fin M, f (σ i) = ∑ S ∈ K, f S := by
    intro f
    rw [← Finset.sum_coe_sort K]
    exact Fintype.sum_equiv K.equivFin.symm _ _ (fun i => rfl)
  let E : Fin M → Omega n → Prop := fun i ω => IndepIn ω (σ i)
  let A : ℕ → Omega n → Prop := fun m ω => ∀ j : Fin M, j.1 < m → ¬ E j ω
  let err : Fin M → ℝ := fun i => ∑ j : Fin M,
    if j < i ∧ 2 ≤ (σ j ∩ σ i).card then q ^ (pairsOf (σ i) ∪ pairsOf (σ j)).card else 0
  have err_nonneg : ∀ i, 0 ≤ err i := by
    intro i; apply Finset.sum_nonneg; intro j _; split_ifs <;> positivity
  have hstep : ∀ m (hm : m < M), pr p (A (m + 1)) ≤ (1 - s) * pr p (A m) + err ⟨m, hm⟩ := by
    intro m hm
    set i : Fin M := ⟨m, hm⟩ with hi
    -- splitting
    have hsplit : pr p (A m) = pr p (A (m + 1)) + pr p (fun ω => E i ω ∧ A m ω) := by
      apply pr_add_ind
      intro ω
      by_cases hA : A m ω
      · by_cases hE : E i ω
        · have h3 : ¬ A (m + 1) ω := fun h => h i (by simp [hi]) hE
          rw [ind_of (A := A m) hA, ind_of (A := fun ω => E i ω ∧ A m ω) ⟨hE, hA⟩,
            ind_of_not (A := A (m + 1)) h3]
          ring
        · have h3 : A (m + 1) ω := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
            · exact hA j hj
            · have : j = i := Fin.ext hj
              rw [this]; exact hE
          rw [ind_of (A := A m) hA, ind_of_not (A := fun ω => E i ω ∧ A m ω) (fun h => hE h.1),
            ind_of (A := A (m + 1)) h3]
          ring
      · have h3 : ¬ A (m + 1) ω := fun h => hA (fun j hj => h j (by omega))
        rw [ind_of_not (A := A m) hA, ind_of_not (A := fun ω => E i ω ∧ A m ω) (fun h => hA h.2),
          ind_of_not (A := A (m + 1)) h3]
        ring
    -- prior nonneighbours
    let A' : Omega n → Prop := fun ω => ∀ j : Fin M, j.1 < m → (σ j ∩ σ i).card ≤ 1 → ¬ E j ω
    have hindep : pr p (fun ω => E i ω ∧ A' ω) = s * pr p A' := by
      have h := pr_absent_and p (pairsOf (σ i)) A' (by
        intro ω ω' hagree
        have key : ∀ j : Fin M, (σ j ∩ σ i).card ≤ 1 → (E j ω ↔ E j ω') := by
          intro j hj
          have hdisj : ∀ e ∈ pairsOf (σ j), e ∉ pairsOf (σ i) := by
            intro e he he'
            have : e ∈ pairsOf (σ j) ∩ pairsOf (σ i) := Finset.mem_inter.mpr ⟨he, he'⟩
            rw [pairsOf_inter, pairsOf_eq_empty hj] at this
            simp at this
          simp only [E, IndepIn]
          constructor
          · intro h e he; rw [← hagree e (hdisj e he)]; exact h e he
          · intro h e he; rw [hagree e (hdisj e he)]; exact h e he
        simp only [A']
        constructor
        · intro h j hj h1 hE; exact h j hj h1 ((key j h1).2 hE)
        · intro h j hj h1 hE; exact h j hj h1 ((key j h1).1 hE))
      rw [card_pairsOf, hσc] at h
      exact h
    have hAA' : pr p (A m) ≤ pr p A' := by
      apply pr_mono hp0 hp1
      intro ω h j hj _; exact h j hj
    have herr : pr p (fun ω => E i ω ∧ A' ω) ≤ pr p (fun ω => E i ω ∧ A m ω) + err i := by
      have hpt : ∀ ω, ind (fun ω => E i ω ∧ A' ω) ω ≤ ind (fun ω => E i ω ∧ A m ω) ω +
          ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
            ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
        intro ω
        have hsum0 : 0 ≤ ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
            ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
          apply Finset.sum_nonneg; intro j _; split_ifs
          · exact ind_nonneg _ _
          · exact le_refl _
        by_cases h1 : E i ω ∧ A' ω
        · by_cases h2 : A m ω
          · rw [ind_of h1, ind_of ⟨h1.1, h2⟩]; linarith
          · rw [ind_of h1]
            simp only [A, not_forall, not_not] at h2
            obtain ⟨j, hj, hEj⟩ := h2
            have hj2 : 2 ≤ (σ j ∩ σ i).card := by
              by_contra hc; exact h1.2 j hj (by omega) hEj
            have hji : j < i := by
              rw [Fin.lt_def]; simpa [hi] using hj
            have : (1 : ℝ) ≤ ∑ j : Fin M, (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
                ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0) := by
              have hle := Finset.single_le_sum (f := fun j : Fin M =>
                (if j < i ∧ 2 ≤ (σ j ∩ σ i).card then
                ind (fun ω => IndepIn ω (σ i) ∧ IndepIn ω (σ j)) ω else 0))
                (fun j _ => by split_ifs; exact ind_nonneg _ _; exact le_refl _)
                (Finset.mem_univ j)
              rw [ite_pos' ⟨hji, hj2⟩, ind_of ⟨h1.1, hEj⟩] at hle
              exact hle
            linarith [ind_nonneg (fun ω => E i ω ∧ A m ω) ω]
        · rw [ind_of_not h1]
          linarith [ind_nonneg (fun ω => E i ω ∧ A m ω) ω]
      have := ex_mono hp0 hp1 hpt
      rw [ex_add, ex_sum] at this
      refine le_trans this (le_of_eq ?_)
      unfold pr
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · exact pr_indep_and p (σ i) (σ j)
      · exact ex_const 0
    have hA'0 : 0 ≤ pr p A' := pr_nonneg hp0 hp1 _
    nlinarith
  -- iterate
  have hiter : ∀ m (hm : m ≤ M), pr p (A m) ≤ (1 - s) ^ m +
      ∑ i : Fin M, (if i.1 < m then err i else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : pr p (A 0) = 1 := by
        rw [← pr_true (p := p) (n := n)]
        apply pr_congr; intro ω; simp [A]
      rw [this]; simp
    | succ m ih =>
      intro hm
      have hm' : m < M := by omega
      have h1 := hstep m hm'
      have h2 := ih (by omega)
      have hsplit : ∑ i : Fin M, (if i.1 < m + 1 then err i else 0) =
          ∑ i : Fin M, (if i.1 < m then err i else 0) + err ⟨m, hm'⟩ := by
        have : ∀ i : Fin M, (if i.1 < m + 1 then err i else 0) =
            (if i.1 < m then err i else 0) + (if ⟨m, hm'⟩ = i then err i else 0) := by
          intro i
          by_cases h : i.1 < m
          · rw [ite_pos' (by omega), ite_pos' h, ite_neg' (by intro h'; rw [← h'] at h; simp at h)]
            ring
          · by_cases h' : i.1 = m
            · have : (⟨m, hm'⟩ : Fin M) = i := Fin.ext h'.symm
              rw [ite_pos' (by omega), ite_neg' h, ite_pos' this]; ring
            · rw [ite_neg' (by omega), ite_neg' h, ite_neg' (by intro h''; rw [← h''] at h'; simp at h')]
              ring
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
      have hsum0 : 0 ≤ ∑ i : Fin M, (if i.1 < m then err i else 0) := by
        apply Finset.sum_nonneg; intro i _; split_ifs
        · exact err_nonneg i
        · exact le_refl _
      rw [hsplit, pow_succ]
      have h1s : 0 ≤ 1 - s := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h1s]
  have hfinal := hiter M le_rfl
  have hAM : pr p (fun ω : Omega n => X k ω = 0) = pr p (A M) := by
    apply pr_congr
    intro ω
    simp only [A, E, X, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j _; exact h (hσK j)
    · intro h S hS
      obtain ⟨j, hj⟩ : ∃ j, σ j = S := ⟨K.equivFin ⟨S, hS⟩, by simp [σ]⟩
      rw [← hj]; exact h j j.2
  rw [hAM, ← hM]
  refine le_trans hfinal (add_le_add_right ?_ _)
  -- the error sum is at most D
  have hle : ∑ i : Fin M, (if i.1 < M then err i else 0) ≤
      ∑ i : Fin M, ∑ j : Fin M, (if σ j ≠ σ i ∧ 2 ≤ (σ i ∩ σ j).card then
        q ^ (pairsOf (σ i) ∪ pairsOf (σ j)).card else 0) := by
    apply Finset.sum_le_sum; intro i _
    rw [ite_pos' i.2]
    apply Finset.sum_le_sum; intro j _
    by_cases h : j < i ∧ 2 ≤ (σ j ∩ σ i).card
    · rw [ite_pos' h, ite_pos' ⟨fun he => (ne_of_lt h.1) (hσinj he), by
        rw [Finset.inter_comm]; exact h.2⟩]
    · rw [ite_neg' h]; split_ifs <;> positivity
  refine le_trans hle (le_of_eq ?_)
  unfold D
  rw [← reindex]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_filter]
  exact reindex (fun T => if T ≠ σ i ∧ 2 ≤ (σ i ∩ T).card then
    q ^ (pairsOf (σ i) ∪ pairsOf T).card else 0)

lemma card_overlap_le (h i : ℕ) (S : Finset (Fin n)) (hS : S.card = h) :
    ((kSets n h).filter (fun T => (S ∩ T).card = i)).card ≤ h.choose i * n.choose (h - i) := by
  classical
  have := Finset.card_le_card_of_injOn (fun T => (S ∩ T, T \ S))
    (s := (kSets n h).filter (fun T => (S ∩ T).card = i))
    (t := (S.powersetCard i) ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard (h - i)))
    (by
      intro T hT
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, kSets, Finset.mem_powersetCard] at hT
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hT.2⟩, Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_comm] at *
      rw [hT.1.2, hT.2])
    (by
      intro T _ T' _ hTT'
      simp only [Prod.mk.injEq] at hTT'
      ext x
      constructor
      · intro hx
        by_cases hxS : x ∈ S
        · have : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hxS, hx⟩
          rw [hTT'.1] at this; exact (Finset.mem_inter.mp this).2
        · have : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hTT'.2] at this; exact (Finset.mem_sdiff.mp this).1
      · intro hx
        by_cases hxS : x ∈ S
        · have : x ∈ S ∩ T' := Finset.mem_inter.mpr ⟨hxS, hx⟩
          rw [← hTT'.1] at this; exact (Finset.mem_inter.mp this).2
        · have : x ∈ T' \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [← hTT'.2] at this; exact (Finset.mem_sdiff.mp this).1)
  simpa [Finset.card_product, Finset.card_powersetCard, hS] using this

/-- Grouping the overlap sum by intersection size. -/
theorem D_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    D p n h ≤ ∑ i ∈ Finset.Icc 2 (h - 1), (n.choose h : ℝ) * (h.choose i : ℝ) *
      (n.choose (h - i) : ℝ) * (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold D
  have inner : ∀ S ∈ kSets n h,
      ∑ T ∈ (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card),
        (1 - p) ^ (pairsOf S ∪ pairsOf T).card ≤
      ∑ i ∈ Finset.Icc 2 (h - 1), (h.choose i : ℝ) * (n.choose (h - i) : ℝ) *
        (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
    intro S hS
    have hSc : S.card = h := (Finset.mem_powersetCard.mp hS).2
    set F := (kSets n h).filter (fun T => T ≠ S ∧ 2 ≤ (S ∩ T).card) with hF
    have hmaps : ∀ T ∈ F, (S ∩ T).card ∈ Finset.Icc 2 (h - 1) := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      have hTc : T.card = h := (Finset.mem_powersetCard.mp hT.1).2
      rw [Finset.mem_Icc]
      refine ⟨hT.2.2, ?_⟩
      have hle : (S ∩ T).card ≤ h := hSc ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hc
      have heq : (S ∩ T).card = S.card := by omega
      have h1 : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S ⊆ T := by rw [← h1]; exact Finset.inter_subset_right
      have h3 : S = T := Finset.eq_of_subset_of_card_le h2 (by omega)
      exact hT.2.1 h3.symm
    have hval : ∀ T ∈ F, (1 - p) ^ (pairsOf S ∪ pairsOf T).card =
        (1 - p) ^ (2 * h.choose 2 - (S ∩ T).card.choose 2) := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      have hTc : T.card = h := (Finset.mem_powersetCard.mp hT.1).2
      have hu := card_pairsOf_union S T
      rw [hSc, hTc] at hu
      congr 1; omega
    rw [Finset.sum_congr rfl hval, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro i hi
    have hconst : ∀ T ∈ F.filter (fun T => (S ∩ T).card = i),
        (1 - p) ^ (2 * h.choose 2 - (S ∩ T).card.choose 2) =
          (1 - p) ^ (2 * h.choose 2 - i.choose 2) := by
      intro T hT; rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
    have hsub : F.filter (fun T => (S ∩ T).card = i) ⊆
        (kSets n h).filter (fun T => (S ∩ T).card = i) := by
      intro T hT
      simp only [hF, Finset.mem_filter] at hT ⊢
      exact ⟨hT.1.1, hT.2⟩
    have := (Finset.card_le_card hsub).trans (card_overlap_le h i S hSc)
    exact_mod_cast this
  calc _ ≤ ∑ S ∈ kSets n h, ∑ i ∈ Finset.Icc 2 (h - 1), (h.choose i : ℝ) *
        (n.choose (h - i) : ℝ) * (1 - p) ^ (2 * h.choose 2 - i.choose 2) :=
        Finset.sum_le_sum inner
    _ = _ := by
        rw [Finset.sum_const, card_kSets, nsmul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring

end Graph

section Bridge

/-- The simple graph of an outcome. -/
def toGraph (ω : Omega n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {z | ∃ h : ¬ z.IsDiag, ω ⟨z, h⟩ = true}

lemma toGraph_adj_iff (ω : Omega n) {a b : Fin n} (hz : ¬ (s(a, b)).IsDiag) :
    (toGraph ω).Adj a b ↔ ω ⟨s(a, b), hz⟩ = true := by
  have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
  simp only [toGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, hω⟩, _⟩; exact hω
  · intro h; exact ⟨⟨hz, h⟩, hab⟩

lemma toGraph_injective : Function.Injective (toGraph (n := n)) := by
  intro ω ω' h
  funext e
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
  have h1 := toGraph_adj_iff ω hz
  have h2 := toGraph_adj_iff ω' hz
  rw [h] at h1
  rw [h1] at h2
  exact Bool.eq_iff_iff.mpr h2

lemma toGraph_surjective : Function.Surjective (toGraph (n := n)) := by
  classical
  intro G
  refine ⟨fun e => decide (e.1 ∈ G.edgeSet), ?_⟩
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · have hz : ¬ (s(a, b)).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.mp h)
    rw [toGraph_adj_iff _ hz]
    simp

lemma toGraph_bijective : Function.Bijective (toGraph (n := n)) :=
  ⟨toGraph_injective, toGraph_surjective⟩

lemma card_edgeFinset_toGraph (ω : Omega n) [Fintype (toGraph ω).edgeSet] :
    (toGraph ω).edgeFinset.card = (Finset.univ.filter (fun e : Pairs n => ω e = true)).card := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  rw [SimpleGraph.mem_edgeFinset]
  simp only [toGraph, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨h, hω⟩, _⟩; exact ⟨⟨z, h⟩, hω, rfl⟩
  · rintro ⟨⟨z', h⟩, hω, rfl⟩; exact ⟨⟨h, hω⟩, h⟩

lemma wt_eq (p : ℝ) (ω : Omega n) [Fintype (toGraph ω).edgeSet] :
    wt p ω = p ^ (toGraph ω).edgeFinset.card *
      (1 - p) ^ (n.choose 2 - (toGraph ω).edgeFinset.card) := by
  classical
  rw [card_edgeFinset_toGraph]
  unfold wt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pairs n)))
    (fun e => ω e = true)
  have h2 : (Finset.univ : Finset (Pairs n)).card = n.choose 2 := by
    rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
  omega

lemma isIndepSet_toGraph_iff (ω : Omega n) (S : Finset (Fin n)) :
    (toGraph ω).IsIndepSet (S : Set (Fin n)) ↔ IndepIn ω S := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h e he
    obtain ⟨z, hz⟩ := e
    rw [mem_pairsOf] at he
    induction z using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
    have ha : a ∈ S := he a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := he b (Sym2.mem_mk_right a b)
    have := h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    simp only at this
    rw [toGraph_adj_iff ω hz] at this
    simpa using this
  · intro h a ha b hb hab hadj
    have hz : ¬ (s(a, b)).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.mp h)
    rw [toGraph_adj_iff ω hz] at hadj
    have hmem : (⟨s(a, b), hz⟩ : Pairs n) ∈ pairsOf S := by
      rw [mem_pairsOf]
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_coe.mp ha
      · exact Finset.mem_coe.mp hb
    rw [h _ hmem] at hadj
    exact Bool.false_ne_true hadj

end Bridge

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability/Bounds.lean =====
section
/-! Deterministic estimates: exact ratios of consecutive means and the overlap-term bounds. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  omega

lemma choose_two_pred (h : ℕ) (hh : 1 ≤ h) : (h - 1).choose 2 + (h - 1) = h.choose 2 := by
  have h1 := two_mul_choose_two h
  have h2 := two_mul_choose_two (h - 1)
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have : (m + 1) * m = m * (m - 1) + 2 * m := by
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  omega

/-- `binom(n,h-1) (n-h+1) = binom(n,h) h`. -/
lemma choose_pred_mul (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) :
    n.choose (h - 1) * (n - h + 1) = n.choose h * h := by
  have := Nat.choose_succ_right_eq n (h - 1)
  rw [Nat.sub_add_cancel hh] at this
  rw [this]; congr 1; omega

/-- Exact ratio of consecutive means. -/
lemma mu_ratio (n h : ℕ) (q : ℝ) (hh : 1 ≤ h) (hn : h ≤ n) :
    mu n (h - 1) q * q ^ (h - 1) * ((n : ℝ) - h + 1) = mu n h q * h := by
  unfold mu
  have h1 : ((n.choose (h - 1) : ℕ) : ℝ) * ((n : ℝ) - h + 1) = (n.choose h : ℝ) * h := by
    have := choose_pred_mul n h hh hn
    have h2 : ((n - h + 1 : ℕ) : ℝ) = (n : ℝ) - h + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn]; simp
    rw [← h2]; exact_mod_cast this
  rw [← choose_two_pred h hh, pow_add]
  linear_combination q ^ (h - 1).choose 2 * q ^ (h - 1) * h1

/-- Removing a vertex: `μ_k(n) (n-k) = μ_k(n-1) n`. -/
lemma mu_pred_n (n k : ℕ) (q : ℝ) (hk : k < n) :
    mu n k q * ((n : ℝ) - k) = mu (n - 1) k q * n := by
  unfold mu
  have := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hk.le]
  have h3 : ((n.choose k * (n - k) : ℕ) : ℝ) = (((n - 1).choose k * n : ℕ) : ℝ) := by
    rw [this]
  push_cast at h3
  rw [h2] at h3
  linear_combination q ^ k.choose 2 * h3

/-- `binom(n,h-i) (n-h+1)^i ≤ binom(n,h) h^i`. -/
lemma choose_sub_mul_le (n h : ℕ) (hn : h ≤ n) :
    ∀ i, i ≤ h → n.choose (h - i) * (n - h + 1) ^ i ≤ n.choose h * h ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    set m := h - i with hm
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    have hsub : h - (i + 1) = m - 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc]
    have key := choose_pred_mul n m hm1 hmn
    calc n.choose (m - 1) * (n - h + 1) ^ i * (n - h + 1)
        = (n.choose (m - 1) * (n - h + 1)) * (n - h + 1) ^ i := by ring
      _ ≤ (n.choose (m - 1) * (n - m + 1)) * (n - h + 1) ^ i := by
          gcongr; omega
      _ = (n.choose m * m) * (n - h + 1) ^ i := by rw [key]
      _ ≤ (n.choose m * h) * (n - h + 1) ^ i := by gcongr; omega
      _ = h * (n.choose m * (n - h + 1) ^ i) := by ring
      _ ≤ h * (n.choose h * h ^ i) := by gcongr
      _ = n.choose h * h ^ (i + 1) := by ring

variable {ρ : ℝ}

/-- Small overlaps. -/
lemma term_small (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h i : ℕ) (hi2 : 2 ≤ i) (hih : i ≤ h)
    (hhn : h ≤ n) (hsmall : 2 * (i - 1) ≤ h) :
    (n.choose h : ℝ) * (h.choose i : ℝ) * (n.choose (h - i) : ℝ) *
      (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) ≤
    mu n h (ρ ^ 4) ^ 2 * ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i := by
  have hnh : (0 : ℝ) < (n : ℝ) - h + 1 := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hhn
    linarith
  have hpos : 0 < (ρ ^ h * ((n : ℝ) - h + 1)) ^ i := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
  -- exponent comparison
  have hci : i.choose 2 ≤ h.choose 2 := Nat.choose_le_choose 2 hih
  have hexp : 8 * h.choose 2 ≤ 4 * (2 * h.choose 2 - i.choose 2) + i * h := by
    have h1 := two_mul_choose_two i
    have h2 : i * (2 * (i - 1)) ≤ i * h := Nat.mul_le_mul_left i hsmall
    have h3 : i * (2 * (i - 1)) = 2 * (i * (i - 1)) := by ring
    omega
  have hq : (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i ≤ (ρ ^ 4) ^ (2 * h.choose 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hρ0.le hρ1 (by rw [mul_comm h i]; linarith)
  -- binomial comparisons
  have hb1 : (h.choose i : ℝ) ≤ (h : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow h i
  have hb2 : (n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i ≤ (n.choose h : ℝ) * (h : ℝ) ^ i := by
    have := choose_sub_mul_le n h hhn i hih
    have hc : ((n - h + 1 : ℕ) : ℝ) = (n : ℝ) - h + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hhn]; simp
    rw [← hc]; exact_mod_cast this
  unfold mu
  have e1 : (↑(n.choose h) * ↑(h.choose i) * ↑(n.choose (h - i)) * (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2)) *
      (ρ ^ h * ((n : ℝ) - h + 1)) ^ i =
      (n.choose h : ℝ) * (h.choose i : ℝ) * ((n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i) *
      ((ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i) := by rw [mul_pow]; ring
  have e2 : ((n.choose h : ℝ) * (ρ ^ 4) ^ h.choose 2) ^ 2 * ((h : ℝ) ^ 2) ^ i =
      (n.choose h : ℝ) * (h : ℝ) ^ i * ((n.choose h : ℝ) * (h : ℝ) ^ i) * (ρ ^ 4) ^ (2 * h.choose 2) := by
    rw [pow_mul (ρ ^ 4) 2, ← pow_mul (h : ℝ) 2 i, mul_comm 2 i, pow_mul]; ring
  rw [e1, e2]
  have hnn : 0 ≤ (n.choose h : ℝ) := by positivity
  have hcn : 0 ≤ (n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i := by positivity
  have hqn : 0 ≤ (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i := by positivity
  calc (n.choose h : ℝ) * (h.choose i : ℝ) * ((n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i) *
      ((ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i)
      ≤ (n.choose h : ℝ) * (h : ℝ) ^ i * ((n.choose h : ℝ) * (h : ℝ) ^ i) *
        (ρ ^ 4) ^ (2 * h.choose 2) := by
        apply mul_le_mul _ hq hqn (by positivity)
        apply mul_le_mul _ hb2 hcn (by positivity)
        exact mul_le_mul_of_nonneg_left hb1 hnn

/-- Large overlaps (`i = h - t`, `2t ≤ h`). -/
lemma term_large (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h t : ℕ) (hth : 2 * t ≤ h) :
    (n.choose h : ℝ) * (h.choose (h - t) : ℝ) * (n.choose (h - (h - t)) : ℝ) *
      (ρ ^ 4) ^ (2 * h.choose 2 - (h - t).choose 2) ≤
    mu n h (ρ ^ 4) * ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t := by
  have hht : h - (h - t) = t := by omega
  rw [hht, Nat.choose_symm (by omega)]
  have hci : (h - t).choose 2 ≤ h.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hsplit : 2 * h.choose 2 - (h - t).choose 2 = h.choose 2 + (h.choose 2 - (h - t).choose 2) := by
    omega
  rw [hsplit, pow_add]
  have hexp : (3 * h - 2) * t ≤ 4 * (h.choose 2 - (h - t).choose 2) := by
    have h1 := two_mul_choose_two h
    have h2 := two_mul_choose_two (h - t)
    zify [hci, (show 2 ≤ 3 * h ∨ True from Or.inr trivial)] at h1 h2 ⊢
    rcases Nat.eq_zero_or_pos h with hh | hh
    · subst hh; simp at hth; subst hth; simp
    · have ht1 : t ≤ h := by omega
      push_cast [Nat.sub_le_iff_le_add, Nat.cast_sub (show 2 ≤ 3 * h by omega),
        Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_sub ht1] at h1 h2 ⊢
      rcases Nat.eq_zero_or_pos (h - t) with h0 | h0
      · omega
      · push_cast [Nat.cast_sub (show 1 ≤ h - t by omega), Nat.cast_sub ht1] at h2
        have hth' : (2 * t : ℤ) ≤ h := by exact_mod_cast hth
        nlinarith
  have hq : (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2) ≤ (ρ ^ (3 * h - 2)) ^ t := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hρ0.le hρ1 (by linarith [hexp])
  have hb1 : (h.choose t : ℝ) ≤ (h : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow h t
  have hb2 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  unfold mu
  rw [mul_pow, mul_pow]
  have : (n.choose h : ℝ) * (h.choose t : ℝ) * (n.choose t : ℝ) *
      ((ρ ^ 4) ^ h.choose 2 * (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2)) =
      ((n.choose h : ℝ) * (ρ ^ 4) ^ h.choose 2) * ((h.choose t : ℝ) * (n.choose t : ℝ) *
        (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2)) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ hq (by positivity) (by positivity)
  exact mul_le_mul hb1 hb2 (by positivity) (by positivity)

/-- Simplified overlap bound. -/
theorem D_le_simple (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h : ℕ) (hhn : h ≤ n) {A B : ℝ}
    (hA : (h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1)) ≤ A) (hA1 : A ≤ 1)
    (hB : (h : ℝ) * n * ρ ^ (3 * h - 2) ≤ B) (hB1 : B ≤ 1) :
    D (1 - ρ ^ 4) n h ≤ h * (mu n h (ρ ^ 4) ^ 2 * A ^ 2 + mu n h (ρ ^ 4) * B) := by
  have hq0 : (0 : ℝ) ≤ 1 - ρ ^ 4 := by
    have : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ0.le hρ1
    linarith
  have hq1 : 1 - ρ ^ 4 ≤ 1 := by have : 0 ≤ ρ ^ 4 := by positivity
                                 linarith
  have hD := D_le hq0 hq1 h (n := n)
  rw [sub_sub_cancel] at hD
  have hnh : (0 : ℝ) < (n : ℝ) - h + 1 := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hhn
    linarith
  have ha0 : 0 ≤ (h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1)) := by positivity
  have hA0 : 0 ≤ A := ha0.trans hA
  have hb0 : 0 ≤ (h : ℝ) * n * ρ ^ (3 * h - 2) := by positivity
  have hB0 : 0 ≤ B := hb0.trans hB
  have hmu0 : 0 ≤ mu n h (ρ ^ 4) := by unfold mu; positivity
  refine le_trans hD ?_
  have hterm : ∀ i ∈ Finset.Icc 2 (h - 1), (n.choose h : ℝ) * (h.choose i : ℝ) *
      (n.choose (h - i) : ℝ) * (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) ≤
      mu n h (ρ ^ 4) ^ 2 * A ^ 2 + mu n h (ρ ^ 4) * B := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hs : 2 * (i - 1) ≤ h
    · have h1 := term_small hρ0 hρ1 n h i hi.1 (by omega) hhn hs
      have h2 : ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i ≤ A ^ 2 := by
        calc ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i ≤ A ^ i :=
              pow_le_pow_left₀ ha0 hA i
          _ ≤ A ^ 2 := pow_le_pow_of_le_one hA0 hA1 hi.1
      have h3 : 0 ≤ mu n h (ρ ^ 4) * B := mul_nonneg hmu0 hB0
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (mu n h (ρ ^ 4)))]
    · set t := h - i with ht
      have hi' : i = h - t := by omega
      have hth : 2 * t ≤ h := by omega
      have ht1 : 1 ≤ t := by omega
      have h1 := term_large hρ0 hρ1 n h t hth
      rw [← hi'] at h1
      have h2 : ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t ≤ B := by
        calc ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t ≤ B ^ t := pow_le_pow_left₀ hb0 hB t
          _ ≤ B ^ 1 := pow_le_pow_of_le_one hB0 hB1 ht1
          _ = B := pow_one B
      have h3 : 0 ≤ mu n h (ρ ^ 4) ^ 2 * A ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hmu0]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : h - 1 + 1 - 2 ≤ h := by omega
  exact_mod_cast this

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability/Threshold.lean =====
section
/-! The tuned graph order `n_k`: the least `n ≥ k` with `μ_k(n) ≥ λ`, and the two-sided
estimate `c k ≤ n_k ρ^{2(k-1)} ≤ C k`, where `q = ρ^4`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

lemma pow_choose_two_eq (ρ : ℝ) (k : ℕ) : (ρ ^ 4) ^ k.choose 2 = (ρ ^ (2 * (k - 1))) ^ k := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  have := two_mul_choose_two k
  calc 4 * k.choose 2 = 2 * (2 * k.choose 2) := by ring
    _ = 2 * (k * (k - 1)) := by rw [this]
    _ = 2 * (k - 1) * k := by ring

lemma exists_threshold {q lam : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n, k ≤ n ∧ lam ≤ mu n k q := by
  obtain ⟨m0, hm0⟩ := exists_nat_ge (lam * (k.factorial : ℝ) / q ^ k.choose 2)
  set m := m0 + 1 with hm
  refine ⟨k - 1 + m, by omega, ?_⟩
  have hc := Nat.pow_le_choose (α := ℝ) k (k - 1 + m)
  have h1 : k - 1 + m + 1 - k = m := by omega
  rw [h1] at hc
  have hmk : (m : ℝ) ≤ (m : ℝ) ^ k := by
    have : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg m0 : (0:ℝ) ≤ m0)]
    calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m : ℝ) ^ k := pow_le_pow_right₀ this hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hqk : 0 < q ^ k.choose 2 := pow_pos hq _
  unfold mu
  have h2 : lam ≤ (m : ℝ) / k.factorial * q ^ k.choose 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac]
    rw [div_le_iff₀ hqk] at hm0
    have : (m0 : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    nlinarith
  calc lam ≤ (m : ℝ) / k.factorial * q ^ k.choose 2 := h2
    _ ≤ ((m : ℝ) ^ k / k.factorial) * q ^ k.choose 2 := by
        apply mul_le_mul_of_nonneg_right _ hqk.le
        exact div_le_div_of_nonneg_right hmk hfac.le
    _ ≤ ((k - 1 + m).choose k : ℝ) * q ^ k.choose 2 :=
        mul_le_mul_of_nonneg_right hc hqk.le

lemma dite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

open Classical in
/-- The tuned order: least `n ≥ k` with `λ ≤ μ_k(n)`. -/
noncomputable def nk (q lam : ℝ) (k : ℕ) : ℕ :=
  if h : ∃ n, k ≤ n ∧ lam ≤ mu n k q then Nat.find h else k

variable {q lam : ℝ}

lemma nk_spec (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ nk q lam k ∧ lam ≤ mu (nk q lam k) k q := by
  classical
  have h := exists_threshold (lam := lam) hq hk
  unfold nk
  rw [dite_pos' h]
  exact Nat.find_spec h

lemma nk_min (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) (hlt : k < nk q lam k) :
    mu (nk q lam k - 1) k q < lam := by
  classical
  have h := exists_threshold (lam := lam) hq hk
  have hmin : ∀ m, m < nk q lam k → ¬ (k ≤ m ∧ lam ≤ mu m k q) := by
    intro m hm
    unfold nk at hm
    rw [dite_pos' h] at hm
    exact Nat.find_min h hm
  have := hmin (nk q lam k - 1) (by omega)
  push Not at this
  exact this (by omega)

variable {ρ : ℝ}

/-- Lower estimate: `min(1,λ) k ≤ e · n_k ρ^{2(k-1)}`. -/
lemma nk_lower (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    min 1 lam * k ≤ Real.exp 1 * nk (ρ ^ 4) lam k * ρ ^ (2 * (k - 1)) := by
  obtain ⟨hkn, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk
  set n := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mu at hmu
  rw [pow_choose_two_eq] at hmu
  have hc := Nat.choose_le_pow_div (α := ℝ) k n
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hexp : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  set x := Real.exp 1 * n * R / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hlamx : lam ≤ x ^ k := by
    have e1 : x ^ k = (Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
      rw [hx, div_pow, mul_pow, mul_pow]; ring
    rw [e1]
    have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    calc lam ≤ (n.choose k : ℝ) * R ^ k := hmu
      _ ≤ ((n : ℝ) ^ k / k.factorial) * R ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((k : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
          field_simp
      _ ≤ Real.exp 1 ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hxge : min 1 lam ≤ x := by
    by_contra hcon
    push Not at hcon
    have hx1 : x < 1 := lt_of_lt_of_le hcon (min_le_left _ _)
    have : x ^ k ≤ x := by
      calc x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1.le hk
        _ = x := pow_one x
    have : x < lam := lt_of_lt_of_le hcon (min_le_right _ _)
    linarith
  rw [hx, le_div_iff₀ hkpos] at hxge
  linarith

/-- Upper estimate: `(n_k - k) ρ^{2(k-1)} ≤ max(1,λ) k` when `k < n_k`. -/
lemma nk_upper (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    (hlt : k < nk (ρ ^ 4) lam k) :
    ((nk (ρ ^ 4) lam k : ℝ) - k) * ρ ^ (2 * (k - 1)) ≤ max 1 lam * k := by
  have hmu := nk_min (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk hlt
  set n := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mu at hmu
  rw [pow_choose_two_eq] at hmu
  have hc := Nat.pow_le_choose (α := ℝ) k (n - 1)
  have h1 : n - 1 + 1 - k = n - k := by omega
  rw [h1] at hc
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hfk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hlt.le]
  set y := ((n : ℝ) - k) * R / k with hy
  have hy0 : 0 ≤ y := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hlt.le
    rw [hy]; apply div_nonneg (mul_nonneg (by linarith) hR0) hkpos.le
  have hylam : y ^ k < lam := by
    have e1 : y ^ k = (((n : ℝ) - k) ^ k / (k : ℝ) ^ k) * R ^ k := by
      rw [hy, div_pow, mul_pow]; ring
    rw [e1]
    calc (((n : ℝ) - k) ^ k / (k : ℝ) ^ k) * R ^ k
        ≤ (((n : ℝ) - k) ^ k / k.factorial) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_left _ hfac hfk
          have : (k : ℝ) ≤ n := by exact_mod_cast hlt.le
          exact pow_nonneg (by linarith) _
      _ ≤ ((n - 1).choose k : ℝ) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← hnk]; exact hc
      _ < lam := hmu
  have hylt : y < max 1 lam := by
    by_contra hcon
    push Not at hcon
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hcon
    have : y ≤ y ^ k := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ k := pow_le_pow_right₀ hy1 hk
    have : lam ≤ y := le_trans (le_max_right _ _) hcon
    linarith
  rw [hy, div_lt_iff₀ hkpos] at hylt
  linarith

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability/Asymptotics.lean =====
section
/-! Eventual estimates along the tuned orders `n_k`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset Filter Topology

namespace BrownCameronStability

variable {ρ lam : ℝ}

/-- The polynomial-times-geometric sequence `k^3 ρ^k`. -/
noncomputable def uSeq (ρ : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ 3 * ρ ^ k

lemma uSeq_tendsto (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Tendsto (uSeq ρ) atTop (𝓝 0) := by
  have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := ρ)
    (by rw [abs_of_pos hρ0]; exact hρ1)
  exact this

lemma ev_uSeq_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, uSeq ρ k ≤ δ :=
  (uSeq_tendsto hρ0 hρ1).eventually (ge_mem_nhds hδ)

lemma pow_le_uSeq (hρ0 : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) : ρ ^ k ≤ uSeq ρ k := by
  unfold uSeq
  have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  nlinarith [pow_pos hρ0 k]

lemma pow_shift (hρ0 : 0 < ρ) {a k : ℕ} (hak : a ≤ k) : ρ ^ (k - a) = ρ ^ k / ρ ^ a := by
  rw [eq_div_iff (pow_pos hρ0 a).ne', ← pow_add, Nat.sub_add_cancel hak]

/-- `ρ^{2(k-1)} ρ^2 = ρ^{2k}`. -/
lemma R_mul_sq (ρ : ℝ) {k : ℕ} (hk : 1 ≤ k) : ρ ^ (2 * (k - 1)) * ρ ^ 2 = ρ ^ (2 * k) := by
  rw [← pow_add]; congr 1; omega

lemma R_le (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ρ ^ (2 * (k - 1)) ≤ uSeq ρ k / ρ ^ 2 := by
  rw [le_div_iff₀ (by positivity), R_mul_sq ρ hk]
  calc ρ ^ (2 * k) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    _ ≤ uSeq ρ k := pow_le_uSeq hρ0 hk

/-- Eventually `R = ρ^{2(k-1)}` is at most any positive constant. -/
lemma ev_R_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ρ ^ (2 * (k - 1)) ≤ δ := by
  filter_upwards [ev_uSeq_le hρ0 hρ1 (show 0 < δ * ρ ^ 2 by positivity),
    eventually_ge_atTop 1] with k hk hk1
  calc ρ ^ (2 * (k - 1)) ≤ uSeq ρ k / ρ ^ 2 := R_le hρ0 hρ1.le hk1
    _ ≤ δ * ρ ^ 2 / ρ ^ 2 := div_le_div_of_nonneg_right hk (by positivity)
    _ = δ := by field_simp

/-- Constants of the two-sided threshold estimate. -/
noncomputable def cLo (lam : ℝ) : ℝ := min 1 lam / Real.exp 1
noncomputable def cHi (lam : ℝ) : ℝ := max 1 lam + 1

lemma cLo_pos (hlam : 0 < lam) : 0 < cLo lam := by
  unfold cLo; apply div_pos (lt_min one_pos hlam) (Real.exp_pos 1)

lemma cHi_pos : 0 < cHi lam := by
  unfold cHi; have := le_max_left 1 lam; linarith

/-- The basic eventual facts about `n_k`. -/
lemma ev_basic (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) :
    ∀ᶠ k : ℕ in atTop, 12 ≤ k ∧ k < nk (ρ ^ 4) lam k ∧
      cLo lam * k ≤ nk (ρ ^ 4) lam k * ρ ^ (2 * (k - 1)) ∧
      (nk (ρ ^ 4) lam k : ℝ) * ρ ^ (2 * (k - 1)) ≤ cHi lam * k ∧
      2 * k ≤ nk (ρ ^ 4) lam k := by
  have hc := cLo_pos hlam
  filter_upwards [eventually_ge_atTop 12, ev_R_le hρ0 hρ1 (show 0 < lam / 2 by positivity),
    ev_R_le hρ0 hρ1 (show 0 < cLo lam / 2 by positivity),
    ev_R_le hρ0 hρ1 (show (0 : ℝ) < 1 by norm_num)] with k hk12 hRlam hRc hR1
  have hk1 : 1 ≤ k := by omega
  set N := nk (ρ ^ 4) lam k with hN
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 < R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨hkN, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1
  -- lower estimate
  have hlow : cLo lam * k ≤ N * R := by
    have := nk_lower hρ0 hρ1.le hlam hk1
    rw [← hN, ← hR] at this
    unfold cLo
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
    linarith
  -- k < N
  have hlt : k < N := by
    rcases Nat.lt_or_eq_of_le hkN with h | h
    · exact h
    · exfalso
      rw [← h] at hmu
      unfold mu at hmu
      rw [Nat.choose_self, Nat.cast_one, one_mul, pow_choose_two_eq, ← hR] at hmu
      have : R ^ k ≤ R := by
        calc R ^ k ≤ R ^ 1 := pow_le_pow_of_le_one hR0.le (by linarith) hk1
          _ = R := pow_one R
      linarith
  refine ⟨hk12, hlt, hlow, ?_, ?_⟩
  · have := nk_upper hρ0 hρ1.le hlam hk1 hlt
    rw [← hN, ← hR] at this
    unfold cHi
    nlinarith
  · have h2 : cLo lam * k ≤ N * (cLo lam / 2) := le_trans hlow
      (mul_le_mul_of_nonneg_left hRc (by positivity))
    have : (2 * k : ℝ) ≤ N := by nlinarith
    exact_mod_cast this

lemma ev_ratios (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      (nk (ρ ^ 4) lam k : ℝ) ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k) ∧
      (k : ℝ) ≤ (1 + η) * ((k : ℝ) - 2) ∧ (k : ℝ) ≤ (1 + η) * ((k : ℝ) - 1) ∧
      (nk (ρ ^ 4) lam k : ℝ) - k + 3 ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k + 1) ∧
      (nk (ρ ^ 4) lam k : ℝ) - k + 2 ≤ (1 + η) * ((nk (ρ ^ 4) lam k : ℝ) - k + 1) := by
  have hc := cLo_pos hlam
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (1 + η) / η)
  filter_upwards [ev_basic hρ0 hρ1 hlam, eventually_ge_atTop K,
    ev_R_le hρ0 hρ1 (show 0 < η * cLo lam / (1 + η) by positivity)] with k hb hkK hR
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1))
  have hR0 : 0 < R := by positivity
  have hkK' : (K : ℝ) ≤ k := by exact_mod_cast hkK
  have hkge : 2 * (1 + η) ≤ η * k := by
    have := le_trans hK hkK'
    rw [div_le_iff₀ hη] at this; linarith
  have h2k' : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
  have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1+η) k ≤ η N
    have h1 : (1 + η) * (k : ℝ) * cLo lam ≤ (1 + η) * (N * R) := by
      have := mul_le_mul_of_nonneg_left hlow (show (0:ℝ) ≤ 1 + η by linarith)
      linarith
    have h2 : (1 + η) * (N * R) ≤ N * (η * cLo lam) := by
      have := mul_le_mul_of_nonneg_left hR (show (0:ℝ) ≤ N by positivity)
      rw [mul_div_assoc', le_div_iff₀ (by linarith)] at this
      linarith
    have : (1 + η) * (k : ℝ) ≤ η * N := by
      have := le_trans h1 h2
      have h3 : ((1 + η) * k - η * N) * cLo lam ≤ 0 := by linarith
      by_contra hcon
      push Not at hcon
      have : 0 < ((1 + η) * k - η * N) * cLo lam := mul_pos (by linarith) hc
      linarith
    linarith
  · nlinarith
  · nlinarith
  · have : (2 : ℝ) ≤ η * ((N : ℝ) - k + 1) := by nlinarith
    linarith
  · have : (1 : ℝ) ≤ η * ((N : ℝ) - k + 1) := by nlinarith
    linarith

/-- Shorthand for the means at the tuned order. -/
noncomputable def mk (ρ lam : ℝ) (k h : ℕ) : ℝ := mu (nk (ρ ^ 4) lam k) h (ρ ^ 4)

lemma mk_nonneg (ρ lam : ℝ) (hρ0 : 0 < ρ) (k h : ℕ) : 0 ≤ mk ρ lam k h := by
  unfold mk mu; positivity

lemma ev_mu_k (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, lam ≤ mk ρ lam k k ∧ mk ρ lam k k ≤ lam * (1 + η) := by
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hη] with k hb hr
  obtain ⟨hk12, hlt, -, -, -⟩ := hb
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1
  refine ⟨hmu, ?_⟩
  have hmin := nk_min (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk1 hlt
  have hpred := mu_pred_n (nk (ρ ^ 4) lam k) k (ρ ^ 4) hlt
  unfold mk
  set N := nk (ρ ^ 4) lam k
  have hNk : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := by exact_mod_cast hlt
    linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h1 : mu N k (ρ ^ 4) * ((N : ℝ) - k) ≤ lam * N := by
    rw [hpred]; exact mul_le_mul_of_nonneg_right hmin.le hN0
  have h2 := hr.1
  have hm0 : 0 ≤ mu N k (ρ ^ 4) := by unfold mu; positivity
  nlinarith

lemma ev_mu_succ (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, mk ρ lam k (k + 1) ≤ δ := by
  have hC := cHi_pos (lam := lam)
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_mu_k hρ0 hρ1 hlam one_pos,
    ev_uSeq_le hρ0 hρ1 (show 0 < δ / (2 * lam * cHi lam) by positivity)] with k hb hmk hu
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  have hk1 : 1 ≤ k := by omega
  have hrat := mu_ratio N (k + 1) (ρ ^ 4) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hrat
  unfold mk
  set R := ρ ^ (2 * (k - 1)) with hR
  have hpow : (ρ ^ 4) ^ k = ρ ^ (2 * k + 2) * R := by
    rw [hR, ← pow_mul, ← pow_add]; congr 1; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hNk : (N : ℝ) - (k + 1 : ℕ) + 1 ≤ N := by push_cast; linarith
  have hm0 : 0 ≤ mu N k (ρ ^ 4) := by unfold mu; positivity
  have hmk' : mu N k (ρ ^ 4) ≤ 2 * lam := by
    have := hmk.2; unfold mk at this; linarith
  have hρk : ρ ^ (2 * k + 2) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  have hρku : ρ ^ k ≤ uSeq ρ k := pow_le_uSeq hρ0 hk1
  -- μ_{k+1} (k+1) = μ_k q^k (N-k) ≤ 2λ ρ^{2k+2} (N R) ≤ 2 λ ρ^k C k
  have hNk0 : (0 : ℝ) ≤ (N : ℝ) - (k + 1 : ℕ) + 1 := by
    have : (k : ℝ) < N := by exact_mod_cast hlt
    push_cast; linarith
  have key : mu N (k + 1) (ρ ^ 4) * (k + 1 : ℕ) ≤ 2 * lam * cHi lam * k * uSeq ρ k := by
    rw [← hrat, hpow]
    calc mu N k (ρ ^ 4) * (ρ ^ (2 * k + 2) * R) * ((N : ℝ) - (k + 1 : ℕ) + 1)
        ≤ (2 * lam) * (ρ ^ (2 * k + 2) * R) * N := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmk' (by positivity)) hNk hNk0
            (by positivity)
      _ = 2 * lam * ρ ^ (2 * k + 2) * (N * R) := by ring
      _ ≤ 2 * lam * ρ ^ (2 * k + 2) * (cHi lam * k) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ 2 * lam * uSeq ρ k * (cHi lam * k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left (hρk.trans hρku) (by positivity)
      _ = 2 * lam * cHi lam * k * uSeq ρ k := by ring
  have hm1 : 0 ≤ mu N (k + 1) (ρ ^ 4) := by unfold mu; positivity
  have hk' : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  rw [hk'] at key
  have hu' : 2 * lam * cHi lam * uSeq ρ k ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at hu; linarith
  nlinarith

lemma ev_mu_chain (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ k : ℕ in atTop, M ≤ mk ρ lam k (k - 1) ∧ mk ρ lam k (k - 1) ≤ mk ρ lam k (k - 2) ∧
      mk ρ lam k (k - 2) ≤ mk ρ lam k (k - 3) := by
  have hC := cHi_pos (lam := lam)
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_mu_k hρ0 hρ1 hlam one_pos,
    ev_R_le hρ0 hρ1 (show 0 < lam / (cHi lam * M) by positivity),
    ev_uSeq_le hρ0 hρ1 (show 0 < ρ ^ 10 / (2 * cHi lam) by positivity)] with k hb hmk hR hu
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hRdef
  have hR0 : 0 < R := by positivity
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkN : (k : ℝ) < N := by exact_mod_cast hlt
  unfold mk
  have hm : ∀ h, 0 ≤ mu N h (ρ ^ 4) := fun h => by unfold mu; positivity
  -- a small factor: C1 ρ^{2k-6} ≤ 1/2 and C1 ρ^{2k-10} ≤ 1/2
  have hρk : ρ ^ k ≤ uSeq ρ k := pow_le_uSeq hρ0 hk1
  have hsmall : ∀ a, a ≤ 10 → cHi lam * ρ ^ (2 * k - a) ≤ 1 / 2 := by
    intro a ha
    have h1 : ρ ^ (2 * k - a) ≤ ρ ^ (k - 10) := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    rw [pow_shift hρ0 (by omega : 10 ≤ k)] at h1
    have h2 : ρ ^ k / ρ ^ 10 ≤ 1 / (2 * cHi lam) := by
      rw [div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hu
      have : ρ ^ k * (2 * cHi lam) ≤ ρ ^ 10 := by nlinarith
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    have := le_trans h1 h2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- (1) lower bound for μ_{k-1}
  have r1 := mu_ratio N k (ρ ^ 4) hk1 hlt.le
  have hq1 : (ρ ^ 4) ^ (k - 1) = R * R := by rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
  have hmuk := hmk.1
  unfold mk at hmuk
  refine ⟨?_, ?_, ?_⟩
  · -- μ_{k-1} R R (N-k+1) = μ_k k ≥ λ k and R (N-k+1) ≤ C k
    have hb1 : R * ((N : ℝ) - k + 1) ≤ cHi lam * k := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : R * ((N : ℝ) - k + 1) ≤ R * N :=
        mul_le_mul_of_nonneg_left (by linarith) hR0.le
      linarith
    have h1 : lam * k ≤ mu N (k - 1) (ρ ^ 4) * R * (cHi lam * k) := by
      calc lam * k ≤ mu N k (ρ ^ 4) * k := mul_le_mul_of_nonneg_right hmuk hkpos.le
        _ = mu N (k - 1) (ρ ^ 4) * R * (R * ((N : ℝ) - k + 1)) := by rw [← r1, hq1]; ring
        _ ≤ mu N (k - 1) (ρ ^ 4) * R * (cHi lam * k) :=
            mul_le_mul_of_nonneg_left hb1 (mul_nonneg (hm _) hR0.le)
    have h2 : lam ≤ mu N (k - 1) (ρ ^ 4) * R * cHi lam := by
      have : lam * k ≤ (mu N (k - 1) (ρ ^ 4) * R * cHi lam) * k := by linarith
      exact le_of_mul_le_mul_right this hkpos
    have h3 : R * (cHi lam * M) ≤ lam := by
      rw [le_div_iff₀ (by positivity)] at hR; linarith
    by_contra hcon
    push Not at hcon
    have : mu N (k - 1) (ρ ^ 4) * R * cHi lam < M * R * cHi lam := by
      apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcon hR0) hC
    nlinarith
  · -- μ_{k-2} q^{k-2} (N-k+2) = μ_{k-1} (k-1), and q^{k-2}(N-k+2) ≤ k-1
    have r2 := mu_ratio N (k - 1) (ρ ^ 4) (by omega) (by omega)
    have e2 : k - 1 - 1 = k - 2 := by omega
    rw [e2] at r2
    have hq2 : (ρ ^ 4) ^ (k - 2) = R * ρ ^ (2 * k - 6) := by
      rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hc1] at r2
    have hbr : (ρ ^ 4) ^ (k - 2) * ((N : ℝ) - ((k : ℝ) - 1) + 1) ≤ (k : ℝ) - 1 := by
      rw [hq2]
      have hs := hsmall 6 (by norm_num)
      have hN' : (N : ℝ) - ((k : ℝ) - 1) + 1 ≤ N := by
        have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
        linarith
      have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      calc R * ρ ^ (2 * k - 6) * ((N : ℝ) - ((k : ℝ) - 1) + 1) ≤ R * ρ ^ (2 * k - 6) * N := by
            apply mul_le_mul_of_nonneg_left hN' (by positivity)
        _ = ρ ^ (2 * k - 6) * (N * R) := by ring
        _ ≤ ρ ^ (2 * k - 6) * (cHi lam * k) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (cHi lam * ρ ^ (2 * k - 6)) * k := by ring
        _ ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hs hkpos.le
        _ ≤ (k : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have : mu N (k - 1) (ρ ^ 4) * ((k : ℝ) - 1) ≤ mu N (k - 2) (ρ ^ 4) * ((k : ℝ) - 1) := by
      rw [← r2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbr (hm _)
    exact le_of_mul_le_mul_right this hpos
  · have r3 := mu_ratio N (k - 2) (ρ ^ 4) (by omega) (by omega)
    have e3 : k - 2 - 1 = k - 3 := by omega
    rw [e3] at r3
    have hq3 : (ρ ^ 4) ^ (k - 3) = R * ρ ^ (2 * k - 10) := by
      rw [hRdef, ← pow_mul, ← pow_add]; congr 1; omega
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; simp
    rw [hc2] at r3
    have hk12' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
    have hbr : (ρ ^ 4) ^ (k - 3) * ((N : ℝ) - ((k : ℝ) - 2) + 1) ≤ (k : ℝ) - 2 := by
      rw [hq3]
      have hs := hsmall 10 (by norm_num)
      have hN' : (N : ℝ) - ((k : ℝ) - 2) + 1 ≤ N := by linarith
      calc R * ρ ^ (2 * k - 10) * ((N : ℝ) - ((k : ℝ) - 2) + 1) ≤ R * ρ ^ (2 * k - 10) * N := by
            apply mul_le_mul_of_nonneg_left hN' (by positivity)
        _ = ρ ^ (2 * k - 10) * (N * R) := by ring
        _ ≤ ρ ^ (2 * k - 10) * (cHi lam * k) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (cHi lam * ρ ^ (2 * k - 10)) * k := by ring
        _ ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hs hkpos.le
        _ ≤ (k : ℝ) - 2 := by linarith
    have hpos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    have : mu N (k - 2) (ρ ^ 4) * ((k : ℝ) - 2) ≤ mu N (k - 3) (ρ ^ 4) * ((k : ℝ) - 2) := by
      rw [← r3, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbr (hm _)
    exact le_of_mul_le_mul_right this hpos

/-- Small-overlap parameter. -/
noncomputable def Ak (ρ lam : ℝ) (k : ℕ) : ℝ := 2 / (cLo lam * ρ ^ 2) * k * ρ ^ k
/-- Large-overlap parameter. -/
noncomputable def Bk (ρ lam : ℝ) (k : ℕ) : ℝ := cHi lam / ρ ^ 9 * (k : ℝ) ^ 2 * ρ ^ k

lemma ev_D (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (∀ h, k - 3 ≤ h → h ≤ k → D (1 - ρ ^ 4) (nk (ρ ^ 4) lam k) h ≤
        k * (mk ρ lam k h ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k h * Bk ρ lam k)) ∧
      (k : ℝ) * Ak ρ lam k ^ 2 ≤ δ ∧ (k : ℝ) * Bk ρ lam k ≤ δ := by
  have hc := cLo_pos hlam
  have hC := cHi_pos (lam := lam)
  set ε := min (min 1 δ) (min (δ * (cLo lam ^ 2 * ρ ^ 4) / 4) (δ * ρ ^ 9 / cHi lam)) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam,
    ev_uSeq_le hρ0 hρ1 (show 0 < ε * (cLo lam * ρ ^ 2) / 2 by positivity),
    ev_uSeq_le hρ0 hρ1 (show 0 < ε * ρ ^ 9 / cHi lam by positivity),
    ev_uSeq_le hρ0 hρ1 hε0] with k hb hu1 hu2 hu3
  obtain ⟨hk12, hlt, hlow, hup, h2k⟩ := hb
  set N := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hRdef
  have hR0 : 0 < R := by positivity
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hu0 : (k : ℝ) * ρ ^ k ≤ uSeq ρ k := by
    unfold uSeq
    have : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1' (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hu0' : (k : ℝ) ^ 2 * ρ ^ k ≤ uSeq ρ k := by
    unfold uSeq
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1' (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hε1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεA : ε ≤ δ * (cLo lam ^ 2 * ρ ^ 4) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεB : ε ≤ δ * ρ ^ 9 / cHi lam := le_trans (min_le_right _ _) (min_le_right _ _)
  -- bounds on A and B
  have hA0 : 0 ≤ Ak ρ lam k := by unfold Ak; positivity
  have hAle : Ak ρ lam k ≤ 2 / (cLo lam * ρ ^ 2) * uSeq ρ k := by
    unfold Ak; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu0 (by positivity)
  have hAsmall : Ak ρ lam k ≤ ε := by
    refine le_trans hAle ?_
    rw [le_div_iff₀ (by positivity)] at hu1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hBle : Bk ρ lam k = cHi lam / ρ ^ 9 * ((k : ℝ) ^ 2 * ρ ^ k) := by unfold Bk; ring
  have hBsmall' : (k : ℝ) * Bk ρ lam k ≤ ε := by
    have : (k : ℝ) * Bk ρ lam k = cHi lam / ρ ^ 9 * uSeq ρ k := by unfold Bk uSeq; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hu2
    linarith
  have hB0 : 0 ≤ Bk ρ lam k := by unfold Bk; positivity
  have hBsmall : Bk ρ lam k ≤ ε := by
    have : Bk ρ lam k ≤ (k : ℝ) * Bk ρ lam k := le_mul_of_one_le_left hB0 hk1'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h hh3 hhk
    have hhN : h ≤ N := by omega
    have hN2 : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
    have hhpos : (h : ℝ) ≤ k := by exact_mod_cast hhk
    -- the A-condition
    have hA : (h : ℝ) ^ 2 / (ρ ^ h * ((N : ℝ) - h + 1)) ≤ Ak ρ lam k := by
      have hden1 : 0 < ρ ^ k * ((N : ℝ) - k + 1) := by
        have : (k : ℝ) < N := by exact_mod_cast hlt
        apply mul_pos (by positivity); linarith
      have hden2 : ρ ^ k * ((N : ℝ) - k + 1) ≤ ρ ^ h * ((N : ℝ) - h + 1) := by
        apply mul_le_mul (pow_le_pow_of_le_one hρ0.le hρ1.le hhk) (by linarith)
          (by have : (k : ℝ) < N := by exact_mod_cast hlt
              linarith) (by positivity)
      have h1 : (h : ℝ) ^ 2 / (ρ ^ h * ((N : ℝ) - h + 1)) ≤
          (k : ℝ) ^ 2 / (ρ ^ k * ((N : ℝ) - k + 1)) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhpos 2) hden1 hden2
      refine le_trans h1 ?_
      rw [div_le_iff₀ hden1]
      have hρ2k : ρ ^ k * ρ ^ k = R * ρ ^ 2 := by
        rw [← pow_add, hRdef, ← pow_add]; congr 1; omega
      have e : Ak ρ lam k * (ρ ^ k * ((N : ℝ) - k + 1)) =
          2 / cLo lam * k * R * ((N : ℝ) - k + 1) := by
        unfold Ak
        field_simp
        rw [show (ρ ^ k) ^ 2 = R * ρ ^ 2 by rw [sq, hρ2k]]
        ring
      rw [e]
      have hNk : (N : ℝ) / 2 ≤ (N : ℝ) - k + 1 := by linarith
      calc (k : ℝ) ^ 2 = k * k := by ring
        _ ≤ k * (N * R / cLo lam) := by
            apply mul_le_mul_of_nonneg_left _ hkpos.le
            rw [le_div_iff₀ hc]; linarith
        _ = 2 / cLo lam * k * R * ((N : ℝ) / 2) := by field_simp
        _ ≤ 2 / cLo lam * k * R * ((N : ℝ) - k + 1) :=
            mul_le_mul_of_nonneg_left hNk (by positivity)
    -- the B-condition
    have hB : (h : ℝ) * N * ρ ^ (3 * h - 2) ≤ Bk ρ lam k := by
      have hexp : ρ ^ (3 * h - 2) ≤ R * (ρ ^ k / ρ ^ 9) := by
        rw [← pow_shift hρ0 (by omega : 9 ≤ k), hRdef, ← pow_add]
        exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      calc (h : ℝ) * N * ρ ^ (3 * h - 2) ≤ k * N * (R * (ρ ^ k / ρ ^ 9)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hhpos (by positivity)) hexp
              (by positivity) (by positivity)
        _ = k * (N * R) * (ρ ^ k / ρ ^ 9) := by ring
        _ ≤ k * (cHi lam * k) * (ρ ^ k / ρ ^ 9) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hup hkpos.le
        _ = Bk ρ lam k := by unfold Bk; field_simp
    have hD := D_le_simple hρ0 hρ1.le N h hhN hA (hAsmall.trans hε1) hB (hBsmall.trans hε1)
    unfold mk
    refine le_trans hD ?_
    apply mul_le_mul_of_nonneg_right hhpos
    have : 0 ≤ mu N h (ρ ^ 4) := by unfold mu; positivity
    positivity
  · -- k A² ≤ δ
    have e : (k : ℝ) * Ak ρ lam k ^ 2 = 4 / (cLo lam ^ 2 * ρ ^ 4) * ((k : ℝ) ^ 3 * (ρ ^ k) ^ 2) := by
      unfold Ak; field_simp; ring
    rw [e]
    have h1 : (k : ℝ) ^ 3 * (ρ ^ k) ^ 2 ≤ uSeq ρ k := by
      unfold uSeq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]; exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have h2 : uSeq ρ k ≤ δ * (cLo lam ^ 2 * ρ ^ 4) / 4 := by
      have : uSeq ρ k ≤ ε := hu3
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by norm_num)] at h2
    nlinarith
  · linarith

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability/Assembly.lean =====
section
/-! Combining the estimates: for each fixed `λ`, the good events have probability at least
`1 - e^{-λ} - δ` along the tuned orders. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset Filter Topology

namespace BrownCameronStability

variable {n : ℕ}

lemma pr_X_zero_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    pr (1 - q) (fun ω : Omega n => X k ω = 0) ≤ Real.exp (-mu n k q) + D (1 - q) n k := by
  have h := pr_X_eq_zero_le (p := 1 - q) (by linarith) (by linarith) k (n := n)
  rw [sub_sub_cancel] at h
  refine le_trans h (add_le_add_left ?_ _)
  set s := q ^ k.choose 2
  have hs0 : 0 ≤ s := pow_nonneg hq0 _
  have hs1 : s ≤ 1 := pow_le_one₀ hq0 hq1
  calc (1 - s) ^ n.choose k ≤ Real.exp (-s) ^ n.choose k := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (-s); linarith
    _ = Real.exp (-mu n k q) := by
        rw [← Real.exp_nat_mul]; congr 1; unfold mu; ring

/-- Three-way union bound with a complement. -/
lemma pr_ge_of_cover {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Omega n → Prop)
    (B : List (Omega n → Prop)) (hcover : ∀ ω, (∀ b ∈ B, ¬ b ω) → A ω) :
    1 - (B.map (fun b => pr p b)).sum ≤ pr p A := by
  induction B generalizing A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sub_zero]
    have : pr p A = pr p (fun _ => True) := pr_congr (fun ω => ⟨fun _ => trivial,
      fun _ => hcover ω (by simp)⟩)
    rw [this, pr_true]
  | cons b B ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun ω => b ω ∨ A ω) (by
      intro ω hω
      by_cases hb : b ω
      · exact Or.inl hb
      · exact Or.inr (hcover ω (by
          intro b' hb'
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hb
          · exact hω b' hb')))
    have h2 := pr_or_le hp0 hp1 b A
    linarith

/-- Chebyshev term estimate. -/
lemma cheb_term {m D M ε k A B δ' : ℝ} (hM : 0 < M) (hmM : M ≤ m) (hε : 0 < ε)
    (hD : D ≤ k * (m ^ 2 * A ^ 2 + m * B)) (hA : k * A ^ 2 ≤ δ') (hB : k * B ≤ δ')
    (hk : 0 ≤ k) (hB0 : 0 ≤ B) :
    (m + D) / (ε * m) ^ 2 ≤ (1 / M + δ' + δ' / M) / ε ^ 2 := by
  have hm : 0 < m := lt_of_lt_of_le hM hmM
  have hδ0 : 0 ≤ δ' := le_trans (mul_nonneg hk hB0) hB
  have key : (m + D) / m ^ 2 ≤ 1 / M + δ' + δ' / M := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : m ≤ 1 / M * m ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM]; nlinarith
    have h2 : k * (m ^ 2 * A ^ 2) ≤ δ' * m ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA (sq_nonneg m); nlinarith
    have h3 : k * (m * B) ≤ δ' / M * m ^ 2 := by
      have e : δ' / M * m ^ 2 = δ' * m * (m / M) := by field_simp
      rw [e]
      have hmM' : 1 ≤ m / M := by rw [le_div_iff₀ hM]; linarith
      have : k * (m * B) = (k * B) * m := by ring
      rw [this]
      calc (k * B) * m ≤ δ' * m := mul_le_mul_of_nonneg_right hB hm.le
        _ = δ' * m * 1 := by ring
        _ ≤ δ' * m * (m / M) := mul_le_mul_of_nonneg_left hmM' (by positivity)
    nlinarith
  calc (m + D) / (ε * m) ^ 2 = ((m + D) / m ^ 2) / ε ^ 2 := by field_simp
    _ ≤ (1 / M + δ' + δ' / M) / ε ^ 2 := div_le_div_of_nonneg_right key (by positivity)

lemma close_bounds {x : ℕ} {m ε : ℝ} (h : ¬ ε * m ≤ |(x : ℝ) - m|) :
    (x : ℝ) < (1 + ε) * m ∧ (1 - ε) * m < x := by
  push Not at h
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

lemma hurwitz_of_close {x1 x2 x3 xk : ℕ} {m1 m2 m3 ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ¬ ε * m1 ≤ |(x1 : ℝ) - m1|) (h2 : ¬ ε * m2 ≤ |(x2 : ℝ) - m2|)
    (h3 : ¬ ε * m3 ≤ |(x3 : ℝ) - m3|) (hθ : m1 * m2 ≤ θ * m3)
    (hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε) (hk : 1 ≤ xk) (hm3 : 0 ≤ m3) : x1 * x2 < xk * x3 := by
  obtain ⟨a1, -⟩ := close_bounds h1
  obtain ⟨a2, -⟩ := close_bounds h2
  obtain ⟨-, b3⟩ := close_bounds h3
  have hx1 : (0 : ℝ) ≤ x1 := by positivity
  have hx2 : (0 : ℝ) ≤ x2 := by positivity
  have hp : (x1 : ℝ) * x2 ≤ ((1 + ε) * m1) * ((1 + ε) * m2) :=
    mul_le_mul a1.le a2.le hx2 (by positivity)
  have hq : ((1 + ε) * m1) * ((1 + ε) * m2) ≤ (1 + ε) ^ 2 * θ * m3 := by
    have : ((1 + ε) * m1) * ((1 + ε) * m2) = (1 + ε) ^ 2 * (m1 * m2) := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hr : (1 + ε) ^ 2 * θ * m3 ≤ (1 - ε) * m3 := mul_le_mul_of_nonneg_right hεθ hm3
  have hlt : (x1 : ℝ) * x2 < x3 := by linarith
  have : x1 * x2 < x3 := by exact_mod_cast hlt
  calc x1 * x2 < x3 := this
    _ = 1 * x3 := (one_mul _).symm
    _ ≤ xk * x3 := Nat.mul_le_mul_right _ hk

lemma lc_of_close {x1 x2 xk : ℕ} {m1 m2 ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : ¬ ε * m1 ≤ |(x1 : ℝ) - m1|) (h2 : ¬ ε * m2 ≤ |(x2 : ℝ) - m2|)
    (hθ : m1 ^ 2 ≤ θ * m2) (hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε) (hk : 1 ≤ xk) :
    x1 ^ 2 < x2 * xk := by
  obtain ⟨a1, -⟩ := close_bounds h1
  obtain ⟨-, b2⟩ := close_bounds h2
  have hx1 : (0 : ℝ) ≤ x1 := by positivity
  have hp : (x1 : ℝ) ^ 2 ≤ ((1 + ε) * m1) ^ 2 := pow_le_pow_left₀ hx1 a1.le 2
  have hq : ((1 + ε) * m1) ^ 2 ≤ (1 + ε) ^ 2 * θ * m2 := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hr : (1 + ε) ^ 2 * θ * m2 ≤ (1 - ε) * m2 := mul_le_mul_of_nonneg_right hεθ hm2
  have hlt : (x1 : ℝ) ^ 2 < x2 := by linarith
  have : x1 ^ 2 < x2 := by exact_mod_cast hlt
  calc x1 ^ 2 < x2 := this
    _ = x2 * 1 := (mul_one _).symm
    _ ≤ x2 * xk := Nat.mul_le_mul_left _ hk

/-- Choice of `ε` with `r (1+ε)^5 ≤ 1 - ε`. -/
lemma eps_choice {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - r) / 32 ∧ (1 - r) / 32 ≤ 1 ∧ r * (1 + (1 - r) / 32) ^ 5 ≤ 1 - (1 - r) / 32 := by
  set ε := (1 - r) / 32 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  refine ⟨hε0, hε1, ?_⟩
  have h5 : (1 + ε) ^ 5 ≤ 1 + 31 * ε := by
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : ε ^ 3 ≤ ε := by nlinarith
    have h4 : ε ^ 4 ≤ ε := by nlinarith
    have h5' : ε ^ 5 ≤ ε := by nlinarith
    nlinarith
  calc r * (1 + ε) ^ 5 ≤ r * (1 + 31 * ε) := mul_le_mul_of_nonneg_left h5 hr0
    _ ≤ 1 - ε := by rw [hε]; nlinarith

variable {ρ lam : ℝ}

/-- **Hurwitz event along the tuned orders.** -/
theorem ev_pr_hurwitz (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) (hlamq : lam < (ρ ^ 4) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1 - Real.exp (-lam) - δ ≤
      pr (1 - ρ ^ 4) (fun ω : Omega (nk (ρ ^ 4) lam k) =>
        1 ≤ X k ω ∧ X (k + 1) ω = 0 ∧ X (k - 1) ω * X (k - 2) ω < X k ω * X (k - 3) ω) := by
  set q := ρ ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set r := lam / q ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact hlamq
  obtain ⟨hε0, hε1, hεr⟩ := eps_choice hr0 hr1
  set ε := (1 - r) / 32 with hε
  set θ := r * (1 + ε) ^ 3 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε := by
    have : (1 + ε) ^ 2 * θ = r * (1 + ε) ^ 5 := by rw [hθ]; ring
    rw [this]; exact hεr
  set δ' := min 1 (min (δ / (4 * (4 * lam ^ 2 + 2 * lam))) (ε ^ 2 * δ / 18)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set M := 18 / (ε ^ 2 * δ) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hε0, ev_mu_k hρ0 hρ1 hlam hε0,
    ev_mu_succ hρ0 hρ1 hlam (show 0 < δ / 4 by positivity), ev_mu_chain hρ0 hρ1 hlam hM0,
    ev_D hρ0 hρ1 hlam hδ'0] with k hb hrat hmk hsucc hchain hD
  obtain ⟨hk12, hlt, -, -, h2k⟩ := hb
  obtain ⟨hNr, hk2r, -, hN3r, -⟩ := hrat
  obtain ⟨hDh, hkA, hkB⟩ := hD
  obtain ⟨hM1, hm12, hm23⟩ := hchain
  set N := nk (ρ ^ 4) lam k with hN
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmnn : ∀ h, 0 ≤ mk ρ lam k h := fun h => mk_nonneg ρ lam hρ0 k h
  have hm1pos : 0 < mk ρ lam k (k - 1) := lt_of_lt_of_le hM0 hM1
  have hm2pos : 0 < mk ρ lam k (k - 2) := lt_of_lt_of_le hm1pos hm12
  have hm3pos : 0 < mk ρ lam k (k - 3) := lt_of_lt_of_le hm2pos hm23
  -- Hurwitz ratio
  have hratio : mk ρ lam k (k - 1) * mk ρ lam k (k - 2) ≤ θ * mk ρ lam k (k - 3) := by
    have r1 := mu_ratio N k q hk1 hlt.le
    have r3 := mu_ratio N (k - 2) q (by omega) (by omega)
    have e3 : k - 2 - 1 = k - 3 := by omega
    rw [e3] at r3
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; simp
    rw [hc2] at r3
    have hqq : q ^ (k - 1) = q ^ 2 * q ^ (k - 3) := by rw [← pow_add]; congr 1; omega
    unfold mk
    rw [← hq]
    set m0 := mu N k q
    set m1 := mu N (k - 1) q
    set m2 := mu N (k - 2) q
    set m3 := mu N (k - 3) q
    have hk2pos : (0 : ℝ) < (k : ℝ) - 2 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have hNk1 : (0 : ℝ) < (N : ℝ) - k + 1 := by
      have : (k : ℝ) < N := by exact_mod_cast hlt
      linarith
    have hq3 : 0 < q ^ (k - 3) := pow_pos hq0 _
    -- m1 m2 (k-2) q^2 (N-k+1) = m0 k m3 (N-k+3)
    have key : m1 * m2 * ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) * q ^ (k - 3) =
        m0 * k * m3 * ((N : ℝ) - k + 3) * q ^ (k - 3) := by
      have e1 : m1 * q ^ (k - 1) * ((N : ℝ) - k + 1) = m0 * k := r1
      have e2 : m3 * q ^ (k - 3) * ((N : ℝ) - ((k : ℝ) - 2) + 1) = m2 * ((k : ℝ) - 2) := r3
      rw [hqq] at e1
      have e2' : m2 * ((k : ℝ) - 2) = m3 * q ^ (k - 3) * ((N : ℝ) - k + 3) := by
        rw [← e2]; ring
      calc m1 * m2 * ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) * q ^ (k - 3)
          = (m1 * (q ^ 2 * q ^ (k - 3)) * ((N : ℝ) - k + 1)) * (m2 * ((k : ℝ) - 2)) := by ring
        _ = (m0 * k) * (m3 * q ^ (k - 3) * ((N : ℝ) - k + 3)) := by rw [e1, e2']
        _ = m0 * k * m3 * ((N : ℝ) - k + 3) * q ^ (k - 3) := by ring
    have key' : m1 * m2 * (((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1)) =
        m0 * k * m3 * ((N : ℝ) - k + 3) := by
      have := mul_right_cancel₀ hq3.ne' key
      linarith
    have hm0 : m0 ≤ lam * (1 + ε) := by have := hmk.2; unfold mk at this; exact this
    have hm0' : 0 ≤ m0 := by unfold m0 mu; positivity
    have hm3' : 0 ≤ m3 := by unfold m3 mu; positivity
    have bound : m0 * k * m3 * ((N : ℝ) - k + 3) ≤
        (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 2)) * m3 * ((1 + ε) * ((N : ℝ) - k + 1)) := by
      apply mul_le_mul _ hN3r (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hm3'
      exact mul_le_mul hm0 hk2r hkpos.le (by positivity)
    have hpos : 0 < ((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1) := by positivity
    have e4 : (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 2)) * m3 * ((1 + ε) * ((N : ℝ) - k + 1)) =
        (θ * m3) * (((k : ℝ) - 2) * q ^ 2 * ((N : ℝ) - k + 1)) := by
      rw [hθ, hr]; field_simp; try ring
    rw [e4, ← key'] at bound
    exact le_of_mul_le_mul_right bound hpos
  -- probability
  have hcov := pr_ge_of_cover (p := 1 - q) (by linarith) (by linarith)
    (fun ω : Omega N =>
        1 ≤ X k ω ∧ X (k + 1) ω = 0 ∧ X (k - 1) ω * X (k - 2) ω < X k ω * X (k - 3) ω)
    [fun ω => X k ω = 0, fun ω => 1 ≤ X (k + 1) ω,
      fun ω => ε * mu N (k - 1) (1 - (1 - q)) ≤ |(X (k - 1) ω : ℝ) - mu N (k - 1) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 2) (1 - (1 - q)) ≤ |(X (k - 2) ω : ℝ) - mu N (k - 2) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 3) (1 - (1 - q)) ≤ |(X (k - 3) ω : ℝ) - mu N (k - 3) (1 - (1 - q))|]
    (by
      intro ω hω
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        sub_sub_cancel] at hω
      obtain ⟨h0, h1, h2, h3, h4⟩ := hω
      refine ⟨Nat.one_le_iff_ne_zero.mpr h0, by omega, ?_⟩
      exact hurwitz_of_close hε0 hθ0 (hmnn _) (hmnn _) h2 h3 h4 hratio hεθ
        (Nat.one_le_iff_ne_zero.mpr h0) (hmnn _))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sub_sub_cancel] at hcov
  -- individual bounds
  have b0 := pr_X_zero_le_exp hq0.le hq1.le k (n := N)
  have b1 := pr_X_pos (p := 1 - q) (by linarith) (by linarith) (k + 1) (n := N)
  rw [sub_sub_cancel] at b1
  have hD3 : ∀ h, k - 3 ≤ h → h ≤ k →
      D (1 - q) N h ≤ k * (mk ρ lam k h ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k h * Bk ρ lam k) := hDh
  have hB0 : 0 ≤ Bk ρ lam k := by have := cHi_pos (lam := lam); unfold Bk; positivity
  have hdev : ∀ j, 1 ≤ j → j ≤ 3 → M ≤ mk ρ lam k (k - j) →
      pr (1 - q) (fun ω : Omega N => ε * mu N (k - j) q ≤ |(X (k - j) ω : ℝ) - mu N (k - j) q|)
        ≤ δ / 6 := by
    intro j hj1 hj3 hMj
    have hmj : 0 < mu N (k - j) q := lt_of_lt_of_le hM0 hMj
    have h := pr_X_dev (p := 1 - q) (by linarith) (by linarith) (k - j) hε0
      (by rw [sub_sub_cancel]; exact hmj) (n := N)
    rw [sub_sub_cancel] at h
    refine le_trans h ?_
    have hc := cheb_term hM0 hMj hε0 (hD3 (k - j) (by omega) (by omega)) hkA hkB hkpos.le hB0
    unfold mk at hc
    refine le_trans hc ?_
    have h1 : 1 / M = ε ^ 2 * δ / 18 := by rw [hM]; field_simp
    have h2 : δ' ≤ ε ^ 2 * δ / 18 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h3 : δ' / M ≤ ε ^ 2 * δ / 18 := by
      have : δ' ≤ 1 := min_le_left _ _
      calc δ' / M ≤ 1 / M := div_le_div_of_nonneg_right this hM0.le
        _ = ε ^ 2 * δ / 18 := h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd1 := hdev 1 le_rfl (by norm_num) hM1
  have hd2 := hdev 2 (by norm_num) (by norm_num) (le_trans hM1 hm12)
  have hd3 := hdev 3 (by norm_num) le_rfl (le_trans (le_trans hM1 hm12) hm23)
  have hexp : Real.exp (-mu N k q) ≤ Real.exp (-lam) := by
    apply Real.exp_le_exp.mpr
    have := hmk.1; unfold mk at this; linarith
  have hDk : D (1 - q) N k ≤ δ / 4 := by
    have h := hD3 k (by omega) le_rfl
    have hm0 : mk ρ lam k k ≤ 2 * lam := by
      have h1 := hmk.2
      have h2 : lam * ε ≤ lam := mul_le_of_le_one_right hlam.le hε1
      linarith
    have hm0' := hmnn k
    have hA2 : 0 ≤ Ak ρ lam k ^ 2 := sq_nonneg _
    have h' : D (1 - q) N k ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) := by
      refine le_trans h ?_
      have : mk ρ lam k k ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ hm0' hm0 2
      calc (k : ℝ) * (mk ρ lam k k ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k k * Bk ρ lam k)
          = mk ρ lam k k ^ 2 * (k * Ak ρ lam k ^ 2) + mk ρ lam k k * (k * Bk ρ lam k) := by ring
        _ ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) :=
          add_le_add (mul_le_mul_of_nonneg_right this (mul_nonneg hkpos.le hA2))
            (mul_le_mul_of_nonneg_right hm0 (mul_nonneg hkpos.le hB0))
    have hδ1 : δ' ≤ δ / (4 * (4 * lam ^ 2 + 2 * lam)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have : (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) ≤
        (4 * lam ^ 2 + 2 * lam) * δ' := by
      calc (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k)
          ≤ (2 * lam) ^ 2 * δ' + 2 * lam * δ' :=
            add_le_add (mul_le_mul_of_nonneg_left hkA (by positivity))
              (mul_le_mul_of_nonneg_left hkB (by positivity))
        _ = (4 * lam ^ 2 + 2 * lam) * δ' := by ring
    have h4 : (4 * lam ^ 2 + 2 * lam) * δ' ≤ δ / 4 := by
      calc (4 * lam ^ 2 + 2 * lam) * δ' ≤ (4 * lam ^ 2 + 2 * lam) *
            (δ / (4 * (4 * lam ^ 2 + 2 * lam))) :=
            mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = δ / 4 := by field_simp
    linarith
  have hsucc' : mu N (k + 1) q ≤ δ / 4 := hsucc
  linarith

/-- **Log-concavity event along the tuned orders.** -/
theorem ev_pr_lc (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hlam : 0 < lam) (hlamq : lam < ρ ^ 4)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1 - Real.exp (-lam) - δ ≤
      pr (1 - ρ ^ 4) (fun ω : Omega (nk (ρ ^ 4) lam k) =>
        1 ≤ X k ω ∧ X (k - 1) ω ^ 2 < X (k - 2) ω * X k ω) := by
  set q := ρ ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  set r := lam / q with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact hlamq
  obtain ⟨hε0, hε1, hεr⟩ := eps_choice hr0 hr1
  set ε := (1 - r) / 32 with hε
  set θ := r * (1 + ε) ^ 3 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεθ : (1 + ε) ^ 2 * θ ≤ 1 - ε := by
    have : (1 + ε) ^ 2 * θ = r * (1 + ε) ^ 5 := by rw [hθ]; ring
    rw [this]; exact hεr
  set δ' := min 1 (ε ^ 2 * δ / 12) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set M := 12 / (ε ^ 2 * δ) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [ev_basic hρ0 hρ1 hlam, ev_ratios hρ0 hρ1 hlam hε0, ev_mu_k hρ0 hρ1 hlam hε0,
    ev_mu_chain hρ0 hρ1 hlam hM0, ev_D hρ0 hρ1 hlam hδ'0,
    ev_D hρ0 hρ1 hlam (show 0 < δ / (2 * (4 * lam ^ 2 + 2 * lam)) by positivity)]
    with k hb hrat hmk hchain hD hD'
  obtain ⟨hk12, hlt, -, -, h2k⟩ := hb
  obtain ⟨-, -, hk1r, -, hN2r⟩ := hrat
  obtain ⟨hDh, hkA, hkB⟩ := hD
  obtain ⟨-, hkA', hkB'⟩ := hD'
  obtain ⟨hM1, hm12, -⟩ := hchain
  set N := nk (ρ ^ 4) lam k with hN
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmnn : ∀ h, 0 ≤ mk ρ lam k h := fun h => mk_nonneg ρ lam hρ0 k h
  have hm1pos : 0 < mk ρ lam k (k - 1) := lt_of_lt_of_le hM0 hM1
  have hm2pos : 0 < mk ρ lam k (k - 2) := lt_of_lt_of_le hm1pos hm12
  have hratio : mk ρ lam k (k - 1) ^ 2 ≤ θ * mk ρ lam k (k - 2) := by
    have r1 := mu_ratio N k q hk1 hlt.le
    have r2 := mu_ratio N (k - 1) q (by omega) (by omega)
    have e2 : k - 1 - 1 = k - 2 := by omega
    rw [e2] at r2
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hc1] at r2
    have hqq : q ^ (k - 1) = q * q ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
    unfold mk
    rw [← hq]
    set m0 := mu N k q
    set m1 := mu N (k - 1) q
    set m2 := mu N (k - 2) q
    have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      linarith
    have hNk1 : (0 : ℝ) < (N : ℝ) - k + 1 := by
      have : (k : ℝ) < N := by exact_mod_cast hlt
      linarith
    have hq2 : 0 < q ^ (k - 2) := pow_pos hq0 _
    have key : m1 * m1 * ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) * q ^ (k - 2) =
        m0 * k * m2 * ((N : ℝ) - k + 2) * q ^ (k - 2) := by
      have e1 : m1 * q ^ (k - 1) * ((N : ℝ) - k + 1) = m0 * k := r1
      have e2 : m2 * q ^ (k - 2) * ((N : ℝ) - ((k : ℝ) - 1) + 1) = m1 * ((k : ℝ) - 1) := r2
      rw [hqq] at e1
      have e2' : m1 * ((k : ℝ) - 1) = m2 * q ^ (k - 2) * ((N : ℝ) - k + 2) := by
        rw [← e2]; ring
      calc m1 * m1 * ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) * q ^ (k - 2)
          = (m1 * (q * q ^ (k - 2)) * ((N : ℝ) - k + 1)) * (m1 * ((k : ℝ) - 1)) := by ring
        _ = (m0 * k) * (m2 * q ^ (k - 2) * ((N : ℝ) - k + 2)) := by rw [e1, e2']
        _ = m0 * k * m2 * ((N : ℝ) - k + 2) * q ^ (k - 2) := by ring
    have key' : m1 ^ 2 * (((k : ℝ) - 1) * q * ((N : ℝ) - k + 1)) =
        m0 * k * m2 * ((N : ℝ) - k + 2) := by
      have := mul_right_cancel₀ hq2.ne' key
      linarith
    have hm0 : m0 ≤ lam * (1 + ε) := by have := hmk.2; unfold mk at this; exact this
    have hm2' : 0 ≤ m2 := by unfold m2 mu; positivity
    have bound : m0 * k * m2 * ((N : ℝ) - k + 2) ≤
        (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 1)) * m2 * ((1 + ε) * ((N : ℝ) - k + 1)) := by
      apply mul_le_mul _ hN2r (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hm2'
      exact mul_le_mul hm0 hk1r hkpos.le (by positivity)
    have hpos : 0 < ((k : ℝ) - 1) * q * ((N : ℝ) - k + 1) := by positivity
    have e4 : (lam * (1 + ε)) * ((1 + ε) * ((k : ℝ) - 1)) * m2 * ((1 + ε) * ((N : ℝ) - k + 1)) =
        (θ * m2) * (((k : ℝ) - 1) * q * ((N : ℝ) - k + 1)) := by
      rw [hθ, hr]; field_simp; try ring
    rw [e4, ← key'] at bound
    exact le_of_mul_le_mul_right bound hpos
  have hcov := pr_ge_of_cover (p := 1 - q) (by linarith) (by linarith)
    (fun ω : Omega N => 1 ≤ X k ω ∧ X (k - 1) ω ^ 2 < X (k - 2) ω * X k ω)
    [fun ω => X k ω = 0,
      fun ω => ε * mu N (k - 1) (1 - (1 - q)) ≤ |(X (k - 1) ω : ℝ) - mu N (k - 1) (1 - (1 - q))|,
      fun ω => ε * mu N (k - 2) (1 - (1 - q)) ≤ |(X (k - 2) ω : ℝ) - mu N (k - 2) (1 - (1 - q))|]
    (by
      intro ω hω
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        sub_sub_cancel] at hω
      obtain ⟨h0, h2, h3⟩ := hω
      refine ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
      exact lc_of_close hε0 hθ0 (hmnn _) (hmnn _) h2 h3 hratio hεθ
        (Nat.one_le_iff_ne_zero.mpr h0))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sub_sub_cancel] at hcov
  have b0 := pr_X_zero_le_exp hq0.le hq1.le k (n := N)
  have hB0 : 0 ≤ Bk ρ lam k := by have := cHi_pos (lam := lam); unfold Bk; positivity
  have hdev : ∀ j, 1 ≤ j → j ≤ 2 → M ≤ mk ρ lam k (k - j) →
      pr (1 - q) (fun ω : Omega N => ε * mu N (k - j) q ≤ |(X (k - j) ω : ℝ) - mu N (k - j) q|)
        ≤ δ / 4 := by
    intro j hj1 hj3 hMj
    have hmj : 0 < mu N (k - j) q := lt_of_lt_of_le hM0 hMj
    have h := pr_X_dev (p := 1 - q) (by linarith) (by linarith) (k - j) hε0
      (by rw [sub_sub_cancel]; exact hmj) (n := N)
    rw [sub_sub_cancel] at h
    refine le_trans h ?_
    have hc := cheb_term hM0 hMj hε0 (hDh (k - j) (by omega) (by omega)) hkA hkB hkpos.le hB0
    unfold mk at hc
    refine le_trans hc ?_
    have h1 : 1 / M = ε ^ 2 * δ / 12 := by rw [hM]; field_simp
    have h2 : δ' ≤ ε ^ 2 * δ / 12 := min_le_right _ _
    have h3 : δ' / M ≤ ε ^ 2 * δ / 12 := by
      have : δ' ≤ 1 := min_le_left _ _
      calc δ' / M ≤ 1 / M := div_le_div_of_nonneg_right this hM0.le
        _ = ε ^ 2 * δ / 12 := h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd1 := hdev 1 le_rfl (by norm_num) hM1
  have hd2 := hdev 2 (by norm_num) le_rfl (le_trans hM1 hm12)
  have hexp : Real.exp (-mu N k q) ≤ Real.exp (-lam) := by
    apply Real.exp_le_exp.mpr
    have := hmk.1; unfold mk at this; linarith
  have hDk : D (1 - q) N k ≤ δ / 2 := by
    have h := hDh k (by omega) le_rfl
    have hm0 : mk ρ lam k k ≤ 2 * lam := by
      have h1 := hmk.2
      have h2 : lam * ε ≤ lam := mul_le_of_le_one_right hlam.le hε1
      linarith
    have hm0' := hmnn k
    have hA2 : 0 ≤ Ak ρ lam k ^ 2 := sq_nonneg _
    have h' : D (1 - q) N k ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) := by
      refine le_trans h ?_
      have : mk ρ lam k k ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ hm0' hm0 2
      calc (k : ℝ) * (mk ρ lam k k ^ 2 * Ak ρ lam k ^ 2 + mk ρ lam k k * Bk ρ lam k)
          = mk ρ lam k k ^ 2 * (k * Ak ρ lam k ^ 2) + mk ρ lam k k * (k * Bk ρ lam k) := by ring
        _ ≤ (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) :=
          add_le_add (mul_le_mul_of_nonneg_right this (mul_nonneg hkpos.le hA2))
            (mul_le_mul_of_nonneg_right hm0 (mul_nonneg hkpos.le hB0))
    set c := δ / (2 * (4 * lam ^ 2 + 2 * lam))
    have : (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k) ≤
        (4 * lam ^ 2 + 2 * lam) * c := by
      calc (2 * lam) ^ 2 * (k * Ak ρ lam k ^ 2) + 2 * lam * (k * Bk ρ lam k)
          ≤ (2 * lam) ^ 2 * c + 2 * lam * c :=
            add_le_add (mul_le_mul_of_nonneg_left hkA' (by positivity))
              (mul_le_mul_of_nonneg_left hkB' (by positivity))
        _ = (4 * lam ^ 2 + 2 * lam) * c := by ring
    have h4 : (4 * lam ^ 2 + 2 * lam) * c = δ / 2 := by
      simp only [c]; field_simp
    linarith
  linarith

end BrownCameronStability
end

-- ===== from lean/Conjectures/BrownCameronStability.lean =====
section
/-!
# Brown–Cameron: random graphs are not almost surely stable

For every fixed `0 < p < 1` and `G ∼ G(n,p)`,

* `limsup_n Pr(I_G has a zero with positive real part) ≥ 1 - e^{-(1-p)^2}`, and
* `limsup_n Pr(the coefficients of I_G are not log-concave) ≥ 1 - e^{-(1-p)}`,

where `I_G(z) = ∑_j i_j(G) z^j` is the independence polynomial. `G(n,p)` is the finite
probability on `SimpleGraph (Fin n)` giving `G` the weight `p^{|E|} (1-p)^{binom(n,2) - |E|}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Polynomial Filter Topology

namespace BrownCameronStability

open Classical in
/-- The probability of an event under `G(n,p)` (labelled graphs on `Fin n`, independent edges). -/
noncomputable def gnpProb (n : ℕ) (p : ℝ) (A : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n),
    if A G then p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card) else 0

open Classical in
/-- `i_j(G)`: the number of independent sets of size `j`. -/
noncomputable def indepCount {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  (G.indepSetFinset j).card

/-- The independence polynomial `I_G(z) = ∑_j i_j(G) z^j`. -/
noncomputable def indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (indepCount G j : ℝ) * Polynomial.X ^ j

/-- `I_G` has a complex zero with strictly positive real part. -/
def HasRootRePos {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ z : ℂ, aeval z (indepPoly G) = 0 ∧ 0 < z.re

/-- The coefficient sequence of `I_G` is not log-concave. -/
def NotLogConcave {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ j, 1 ≤ j ∧ indepCount G j ^ 2 < indepCount G (j - 1) * indepCount G (j + 1)

variable {n : ℕ}

/-! ### Bridge to the product space -/

lemma gnpProb_eq (p : ℝ) (A : SimpleGraph (Fin n) → Prop) :
    gnpProb n p A = pr p (fun ω => A (toGraph ω)) := by
  classical
  unfold gnpProb pr ex
  symm
  refine Fintype.sum_bijective toGraph toGraph_bijective _ _ ?_
  intro ω
  by_cases h : A (toGraph ω)
  · rw [ind_of (A := fun ω => A (toGraph ω)) h, mul_one, ite_pos' h, wt_eq]
  · rw [ind_of_not (A := fun ω => A (toGraph ω)) h, mul_zero, ite_neg' h]

lemma gnpProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : SimpleGraph (Fin n) → Prop) :
    gnpProb n p A ≤ 1 := by
  rw [gnpProb_eq]; exact pr_le_one hp0 hp1 _

lemma gnpProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : SimpleGraph (Fin n) → Prop) :
    0 ≤ gnpProb n p A := by
  rw [gnpProb_eq]; exact pr_nonneg hp0 hp1 _

lemma indepCount_toGraph (ω : Omega n) (j : ℕ) : indepCount (toGraph ω) j = X j ω := by
  classical
  unfold indepCount X
  congr 1
  ext S
  simp only [SimpleGraph.mem_indepSetFinset_iff, Finset.mem_filter, kSets,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [← isIndepSet_toGraph_iff]
  constructor
  · intro h; exact ⟨h.card_eq, h.isIndepSet⟩
  · intro h; exact ⟨h.2, h.1⟩

/-! ### The independence polynomial -/

lemma indepCount_eq_zero_of_gt (G : SimpleGraph (Fin n)) {j : ℕ} (hj : n < j) :
    indepCount G j = 0 := by
  classical
  unfold indepCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [SimpleGraph.mem_indepSetFinset_iff] at hS
  have := Finset.card_le_univ S
  rw [Fintype.card_fin, hS.card_eq] at this
  omega

lemma coeff_indepPoly (G : SimpleGraph (Fin n)) (j : ℕ) :
    (indepPoly G).coeff j = indepCount G j := by
  unfold indepPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [indepCount_eq_zero_of_gt G (by omega)]; simp

/-- Heredity: no independent `(k+1)`-set means none larger. -/
lemma indepCount_eq_zero_of_ge (G : SimpleGraph (Fin n)) {k j : ℕ} (h0 : indepCount G (k + 1) = 0)
    (hj : k + 1 ≤ j) : indepCount G j = 0 := by
  classical
  unfold indepCount at h0 ⊢
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0 ⊢
  intro S hS
  rw [SimpleGraph.mem_indepSetFinset_iff] at hS
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by rw [hS.card_eq]; exact hj)
  apply h0 T
  rw [SimpleGraph.mem_indepSetFinset_iff]
  exact ⟨hS.isIndepSet.mono (by exact_mod_cast hTS), hT⟩

/-- The four top coefficients force a zero in the open right half-plane. -/
theorem hasRootRePos_of_counts (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 3 ≤ k)
    (h1 : 1 ≤ indepCount G k) (h0 : indepCount G (k + 1) = 0)
    (hlt : indepCount G (k - 1) * indepCount G (k - 2) < indepCount G k * indepCount G (k - 3)) :
    HasRootRePos G := by
  have hdeg : (indepPoly G).natDegree = k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_indepPoly, indepCount_eq_zero_of_ge G h0 (by exact_mod_cast hN)]
      simp
    · rw [coeff_indepPoly]; exact_mod_cast (show indepCount G k ≠ 0 by omega)
  have hlead : 0 < (indepPoly G).leadingCoeff := by
    rw [leadingCoeff, hdeg, coeff_indepPoly]; exact_mod_cast h1
  apply exists_root_re_pos_of_coeff_lt (indepPoly G) k hk hdeg hlead
  simp only [coeff_indepPoly]
  exact_mod_cast hlt

/-! ### Main theorems -/

/-- Lower bound on the limsup from frequent lower bounds along the tuned orders. -/
lemma limsup_ge_of_tuned {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : ∀ n, SimpleGraph (Fin n) → Prop)
    (target : ℝ)
    (h : ∀ c < target, ∃ f : ℕ → ℕ, (∀ k, k ≤ f k) ∧ ∀ᶠ k in atTop, c ≤ gnpProb (f k) p (A (f k))) :
    target ≤ limsup (fun n => gnpProb n p (A n)) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨f, hf, hev⟩ := h c hc
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    exact ⟨f (max K N), le_trans (le_max_right K N) (hf _), hK _ (le_max_left K N)⟩
  · exact isBoundedUnder_of ⟨1, fun n => gnpProb_le_one hp0 hp1 _⟩

/-- Choosing `λ` close to a positive bound `b`. -/
lemma exists_lam {b c : ℝ} (hb : 0 < b) (hc : c < 1 - Real.exp (-b)) :
    ∃ lam δ, 0 < lam ∧ lam < b ∧ 0 < δ ∧ c ≤ 1 - Real.exp (-lam) - δ := by
  have hcont : Continuous (fun x : ℝ => 1 - Real.exp (-x)) := by fun_prop
  have hev := (hcont.tendsto b).eventually (lt_mem_nhds (show (c + 1 - Real.exp (-b)) / 2 <
    1 - Real.exp (-b) by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set lam := b - min r b / 2 with hlam
  have hmin : 0 < min r b := lt_min hr hb
  refine ⟨lam, (1 - Real.exp (-b) - c) / 2, ?_, ?_, ?_, ?_⟩
  · have := min_le_right r b; rw [hlam]; linarith
  · rw [hlam]; linarith
  · linarith
  · have hd : dist lam b < r := by
      rw [Real.dist_eq, hlam, show b - min r b / 2 - b = -(min r b / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      have := min_le_left r b; linarith
    have := hball hd
    linarith

/-- The fourth root of `1 - p`. -/
lemma exists_rho {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ^ 4 = 1 - p := by
  refine ⟨Real.sqrt (Real.sqrt (1 - p)), ?_, ?_, ?_⟩
  · apply Real.sqrt_pos.mpr; apply Real.sqrt_pos.mpr; linarith
  · rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos, one_pow]; linarith
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]

/-- **Brown–Cameron Problem 2 (negative answer).** For every fixed `0 < p < 1`,
`limsup_n Pr_{G(n,p)}(I_G has a zero with positive real part) ≥ 1 - e^{-(1-p)^2}`. -/
theorem limsup_prob_hasRootRePos_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p) ^ 2) ≤
      limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop := by
  obtain ⟨ρ, hρ0, hρ1, hρ4⟩ := exists_rho hp0 hp1
  apply limsup_ge_of_tuned hp0.le hp1.le (fun n G => HasRootRePos G)
  intro c hc
  obtain ⟨lam, δ, hlam0, hlamb, hδ, hcl⟩ := exists_lam (by nlinarith : (0:ℝ) < (1 - p) ^ 2) hc
  refine ⟨nk (ρ ^ 4) lam, fun k => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Nat.zero_le _
    · exact (nk_spec (lam := lam) (by positivity) hk).1
  · have hlq : lam < (ρ ^ 4) ^ 2 := by rw [hρ4]; exact hlamb
    filter_upwards [ev_pr_hurwitz hρ0 hρ1 hlam0 hlq hδ, eventually_ge_atTop 3] with k hk hk3
    rw [gnpProb_eq]
    refine le_trans hcl (le_trans hk ?_)
    rw [hρ4, sub_sub_cancel]
    apply pr_mono hp0.le hp1.le
    intro ω ⟨h1, h0, hlt⟩
    apply hasRootRePos_of_counts (toGraph ω) hk3 <;> simp only [indepCount_toGraph] <;> assumption

/-- **Failure of log-concavity (consequence of Brown–Cameron Conjecture 3.2).** For every fixed
`0 < p < 1`, `limsup_n Pr_{G(n,p)}(coefficients of I_G not log-concave) ≥ 1 - e^{-(1-p)}`. -/
theorem limsup_prob_notLogConcave_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p)) ≤
      limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop := by
  obtain ⟨ρ, hρ0, hρ1, hρ4⟩ := exists_rho hp0 hp1
  apply limsup_ge_of_tuned hp0.le hp1.le (fun n G => NotLogConcave G)
  intro c hc
  obtain ⟨lam, δ, hlam0, hlamb, hδ, hcl⟩ := exists_lam (by linarith : (0:ℝ) < 1 - p) hc
  refine ⟨nk (ρ ^ 4) lam, fun k => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Nat.zero_le _
    · exact (nk_spec (lam := lam) (by positivity) hk).1
  · have hlq : lam < ρ ^ 4 := by rw [hρ4]; exact hlamb
    filter_upwards [ev_pr_lc hρ0 hρ1 hlam0 hlq hδ, eventually_ge_atTop 3] with k hk hk3
    rw [gnpProb_eq]
    refine le_trans hcl (le_trans hk ?_)
    rw [hρ4, sub_sub_cancel]
    apply pr_mono hp0.le hp1.le
    intro ω ⟨h1, hlt⟩
    refine ⟨k - 1, by omega, ?_⟩
    have e1 : k - 1 - 1 = k - 2 := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2]
    simp only [indepCount_toGraph]
    exact hlt

/-- Elementary (frequently) form of the root statement. -/
theorem frequently_prob_hasRootRePos_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop,
      1 - Real.exp (-(1 - p) ^ 2) - ε ≤ gnpProb n p (fun G => HasRootRePos G) := by
  have h := limsup_prob_hasRootRePos_ge p hp0 hp1
  have hlt : 1 - Real.exp (-(1 - p) ^ 2) - ε <
      limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop := by linarith
  have := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (fun n => gnpProb_nonneg hp0.le hp1.le _)) hlt
  exact this.mono (fun n hn => hn.le)

/-- Elementary (frequently) form of the log-concavity statement. -/
theorem frequently_prob_notLogConcave_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop,
      1 - Real.exp (-(1 - p)) - ε ≤ gnpProb n p (fun G => NotLogConcave G) := by
  have h := limsup_prob_notLogConcave_ge p hp0 hp1
  have hlt : 1 - Real.exp (-(1 - p)) - ε <
      limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop := by linarith
  have := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (fun n => gnpProb_nonneg hp0.le hp1.le _)) hlt
  exact this.mono (fun n hn => hn.le)

/-- **Main theorem** (both assertions of `results/brown-cameron-stability`). -/
theorem brown_cameron_stability (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p) ^ 2) ≤
        limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop ∧
      1 - Real.exp (-(1 - p)) ≤
        limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop :=
  ⟨limsup_prob_hasRootRePos_ge p hp0 hp1, limsup_prob_notLogConcave_ge p hp0 hp1⟩

end BrownCameronStability
end

open Prove2MeIndependenceRoots

open scoped BigOperators

-- ===== bridge to the platform statement (new, written for this port) =====
namespace W3Bridge
open Prove2MeIndependenceRoots BrownCameronStability

variable {n : ℕ}

open Classical in
/-- The platform edge set (ordered pairs `a < b`) of a simple graph. -/
noncomputable def edgesOf (G : SimpleGraph (Fin n)) : Edges n :=
  (possibleEdges n).filter (fun q => G.Adj q.1 q.2)

/-- The simple graph of a platform edge set. -/
def graphOf (E : Edges n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => (a, b) ∈ E)

lemma mem_edgesOf (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (a, b) ∈ edgesOf G ↔ a < b ∧ G.Adj a b := by
  classical
  simp [edgesOf, possibleEdges]

lemma graphOf_edgesOf (G : SimpleGraph (Fin n)) : graphOf (edgesOf G) = G := by
  ext a b
  simp only [graphOf, SimpleGraph.fromRel_adj, mem_edgesOf]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hab | hab
    · exact Or.inl ⟨hab, h⟩
    · exact Or.inr ⟨hab, h.symm⟩

lemma edgesOf_graphOf (E : Edges n) (hE : E ⊆ possibleEdges n) : edgesOf (graphOf E) = E := by
  have hlt : ∀ a b : Fin n, (a, b) ∈ E → a < b := by
    intro a b h
    have := hE h
    simpa [possibleEdges] using this
  ext ⟨a, b⟩
  simp only [mem_edgesOf, graphOf, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hab, _, h | h⟩
    · exact h
    · exact absurd (hlt _ _ h) (not_lt.mpr hab.le)
  · intro h
    exact ⟨hlt _ _ h, (hlt _ _ h).ne, Or.inl h⟩

open Classical in
lemma card_edgesOf (G : SimpleGraph (Fin n)) : (edgesOf G).card = G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun (q : Fin n × Fin n) _ => (s(q.1, q.2) : Sym2 (Fin n))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hq
    rw [mem_edgesOf] at hq
    simpa using hq.2
  · rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 he
    rw [mem_edgesOf] at h1 h2
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.1 (not_lt.mpr h2.1.le)
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with hab | hab
      · exact ⟨(a, b), (mem_edgesOf G a b).2 ⟨hab, he⟩, rfl⟩
      · exact ⟨(b, a), (mem_edgesOf G b a).2 ⟨hab, he.symm⟩, Sym2.eq_swap⟩

lemma card_possibleEdges : (possibleEdges n).card = n.choose 2 := by
  classical
  have h1 : edgesOf (⊤ : SimpleGraph (Fin n)) = possibleEdges n := by
    ext ⟨a, b⟩
    rw [mem_edgesOf]
    simp only [possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.top_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  rw [← h1, card_edgesOf]
  have h2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at h2
  convert h2 using 2
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

lemma coefficient_edgesOf (G : SimpleGraph (Fin n)) (k : ℕ) :
    coefficient (edgesOf G) k = indepCount G k := by
  classical
  unfold coefficient indepCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
    SimpleGraph.isIndepSet_iff]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨?_, hk⟩
    intro a ha b hb hab hadj
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact h (a, b) ((mem_edgesOf G a b).2 ⟨hlt, hadj⟩) ⟨ha, hb⟩
    · exact h (b, a) ((mem_edgesOf G b a).2 ⟨hlt, hadj.symm⟩) ⟨hb, ha⟩
  · rintro ⟨h, hk⟩
    refine ⟨hk, ?_⟩
    rintro ⟨a, b⟩ hq ⟨ha, hb⟩
    rw [mem_edgesOf] at hq
    exact h ha hb hq.1.ne hq.2

lemma root_iff (G : SimpleGraph (Fin n)) :
    HasPositiveRealPartRoot (edgesOf G) ↔ HasRootRePos G := by
  have key : ∀ z : ℂ, (independencePolynomial (edgesOf G)).eval z =
      Polynomial.aeval z (indepPoly G) := by
    intro z
    simp [independencePolynomial, indepPoly, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, coefficient_edgesOf]
  unfold HasPositiveRealPartRoot HasRootRePos
  constructor
  · rintro ⟨z, hz, hr⟩
    exact ⟨z, by rw [← key]; exact hr, hz⟩
  · rintro ⟨z, hr, hz⟩
    exact ⟨z, hz, by rw [Polynomial.IsRoot.def, key]; exact hr⟩

lemma indepCount_eq_zero (G : SimpleGraph (Fin n)) {j : ℕ} (hj : n < j) :
    indepCount G j = 0 := by
  classical
  unfold indepCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [SimpleGraph.mem_indepSetFinset_iff] at hS
  have h1 := hS.card_eq
  have h2 : S.card ≤ n := by simpa using Finset.card_le_univ S
  omega

lemma logc_iff (G : SimpleGraph (Fin n)) :
    FailsLogConcavity (edgesOf G) ↔ NotLogConcave G := by
  unfold FailsLogConcavity NotLogConcave
  simp only [coefficient_edgesOf]
  constructor
  · rintro ⟨k, hk, _, h⟩
    exact ⟨k, hk, h⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_, h⟩
    by_contra hn
    have hz : indepCount G (j + 1) = 0 := indepCount_eq_zero G (by omega)
    rw [hz, mul_zero] at h
    exact Nat.not_lt_zero _ h

lemma prob_bridge (p : ℝ) (A : SimpleGraph (Fin n) → Prop) (B : Edges n → Prop)
    (hAB : ∀ G, B (edgesOf G) ↔ A G) :
    eventProbability n p B = gnpProb n p A := by
  classical
  unfold eventProbability gnpProb
  simp only []
  rw [Finset.sum_filter]
  refine Finset.sum_bij' (fun E _ => graphOf E) (fun G _ => edgesOf G)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro G _
    rw [Finset.mem_powerset]
    intro q hq
    exact (Finset.mem_filter.mp hq).1
  · intro E hE
    exact edgesOf_graphOf E (Finset.mem_powerset.mp hE)
  · intro G _
    exact graphOf_edgesOf G
  · intro E hE
    have hE' := edgesOf_graphOf E (Finset.mem_powerset.mp hE)
    have hB : B E ↔ A (graphOf E) := by rw [← hAB, hE']
    have hc : E.card = (graphOf E).edgeFinset.card := by rw [← card_edgesOf, hE']
    rw [card_possibleEdges, ← hc]
    by_cases h : A (graphOf E)
    · rw [if_pos (hB.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hB.mp h')), if_neg h]

end W3Bridge

theorem solution (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    1 - Real.exp (-(1-p)^2) ≤ Filter.limsup (fun n : ℕ =>
      Prove2MeIndependenceRoots.eventProbability n p
        Prove2MeIndependenceRoots.HasPositiveRealPartRoot) Filter.atTop ∧
    1 - Real.exp (-(1-p)) ≤ Filter.limsup (fun n : ℕ =>
      Prove2MeIndependenceRoots.eventProbability n p
        Prove2MeIndependenceRoots.FailsLogConcavity) Filter.atTop := by
  obtain ⟨h1, h2⟩ := BrownCameronStability.brown_cameron_stability p hp hp'
  have e1 : (fun n : ℕ => Prove2MeIndependenceRoots.eventProbability n p
      Prove2MeIndependenceRoots.HasPositiveRealPartRoot) =
      fun n => BrownCameronStability.gnpProb n p (fun G => BrownCameronStability.HasRootRePos G) :=
    funext fun _ => W3Bridge.prob_bridge p _ _ W3Bridge.root_iff
  have e2 : (fun n : ℕ => Prove2MeIndependenceRoots.eventProbability n p
      Prove2MeIndependenceRoots.FailsLogConcavity) =
      fun n => BrownCameronStability.gnpProb n p (fun G => BrownCameronStability.NotLogConcave G) :=
    funext fun _ => W3Bridge.prob_bridge p _ _ W3Bridge.logc_iff
  rw [e1, e2]
  exact ⟨h1, h2⟩
