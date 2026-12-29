-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeFMPCylindricOrderPolynomials.Proof_standard_boundaries.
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

namespace Prove2MeFMPCylindricOrderPolynomials.Proof_standard_boundaries

def NN (p : Polynomial ℚ) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ Polynomial.aeval x p

lemma antider (p : Polynomial ℚ) : ∃ q : Polynomial ℚ, Polynomial.derivative q = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, ha'⟩ := hp
    obtain ⟨b, hb, hb'⟩ := hq
    exact ⟨a + b, by simp [ha, hb], by simp [ha', hb']⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a / (n+1)), ?_, by simp⟩
    rw [Polynomial.derivative_monomial]
    have : ((n:ℚ)+1) ≠ 0 := by positivity
    simp
    field_simp

lemma NN_add {p q} (hp : NN p) (hq : NN q) : NN (p+q) := by
  intro x h0 h1; rw [map_add]; exact add_nonneg (hp x h0 h1) (hq x h0 h1)
lemma NN_mul {p q} (hp : NN p) (hq : NN q) : NN (p*q) := by
  intro x h0 h1; rw [map_mul]; exact mul_nonneg (hp x h0 h1) (hq x h0 h1)
lemma NN_zero : NN 0 := by intro x _ _; simp
lemma NN_one : NN 1 := by intro x _ _; simp
lemma NN_X : NN Polynomial.X := by intro x h _; simpa using h
lemma NN_s : NN (1 - Polynomial.X) := by intro x _ h; simpa using h
lemma NN_pow {p} (hp : NN p) (k : ℕ) : NN (p^k) := by
  intro x h0 h1; rw [map_pow]; exact pow_nonneg (hp x h0 h1) k
lemma NN_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) := by
  intro x h0 h1; rw [map_sum]; exact Finset.sum_nonneg (fun i hi => h i hi x h0 h1)

lemma aeval_cast (p : Polynomial ℚ) (x : ℚ) : Polynomial.aeval (x:ℝ) p = ((p.eval x : ℚ) : ℝ) := by
  have := Polynomial.aeval_algebraMap_apply ℝ x p
  simpa using this

lemma NN_of_deriv {p : Polynomial ℚ} (h0 : 0 ≤ p.eval 0) (h : NN (Polynomial.derivative p)) : NN p := by
  intro x hx0 hx1
  have hm : MonotoneOn (fun x : ℝ => Polynomial.aeval x p) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Polynomial.continuous_aeval p).continuousOn
    · exact (Polynomial.differentiable_aeval p).differentiableOn
    · intro y hy
      rw [interior_Icc] at hy
      rw [Polynomial.deriv_aeval]
      exact h y hy.1.le hy.2.le
  have h2 := hm (Set.left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  have h3 := aeval_cast p 0
  simp only [Rat.cast_zero] at h3
  have h4 : (0:ℝ) ≤ ((p.eval 0 : ℚ) : ℝ) := by exact_mod_cast h0
  simp only at h2
  rw [h3] at h2
  linarith

noncomputable def md {P : Type*} (M : Matrix P P (Polynomial ℚ)) : Matrix P P (Polynomial ℚ) :=
  M.map (fun p => Polynomial.derivative p)
noncomputable def ev {P : Type*} [Fintype P] [DecidableEq P] (x : ℚ) : Matrix P P (Polynomial ℚ) →+* Matrix P P ℚ :=
  (Polynomial.evalRingHom x).mapMatrix
noncomputable def mC {P : Type*} [Fintype P] [DecidableEq P] : Matrix P P ℚ →+* Matrix P P (Polynomial ℚ) :=
  (Polynomial.C).mapMatrix
def Str {P R : Type*} [Zero R] (r : P → ℤ) (M : Matrix P P R) : Prop := ∀ m n, M m n ≠ 0 → r m < r n

lemma md_mul {P : Type*} [Fintype P] (M N : Matrix P P (Polynomial ℚ)) : md (M*N) = md M * N + M * md N := by
  ext1 i j
  simp [md, Matrix.mul_apply, Finset.sum_add_distrib]

lemma ev_apply {P : Type*} [Fintype P] [DecidableEq P] (x : ℚ) (M : Matrix P P (Polynomial ℚ)) (i j) :
    ev x M i j = (M i j).eval x := rfl

lemma ev_mC {P : Type*} [Fintype P] [DecidableEq P] (x : ℚ) (M : Matrix P P ℚ) : ev x (mC M) = M := by
  ext i j; simp [ev, mC]

lemma md_mC {P : Type*} [Fintype P] [DecidableEq P] (M : Matrix P P ℚ) : md (mC M) = 0 := by
  ext1 i j; simp [md, mC]

lemma ev_ext {P : Type*} [Fintype P] [DecidableEq P] {M N : Matrix P P (Polynomial ℚ)}
    (h : ∀ x, ev x M = ev x N) : M = N := by
  ext1 i j
  apply Polynomial.funext
  intro x
  exact congrFun (congrFun (h x) i) j

lemma md_const {P : Type*} [Fintype P] [DecidableEq P] {M : Matrix P P (Polynomial ℚ)}
    (h : md M = 0) : ev 0 M = ev 1 M := by
  ext1 i j
  have h1 : Polynomial.derivative (M i j) = 0 := congrFun (congrFun h i) j
  have h2 := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h1)
  rw [ev_apply, ev_apply, h2]; simp

lemma str_pow {P R : Type*} [Fintype P] [DecidableEq P] [CommRing R] {r : P → ℤ} {M : Matrix P P R} (h : Str r M) (k : ℕ) :
    ∀ m n, (M^k) m n ≠ 0 → r m + k ≤ r n := by
  induction k with
  | zero =>
    intro m n hmn
    by_cases e : m = n
    · simp [e]
    · exact absurd (by simp [e]) hmn
  | succ k ih =>
    intro m n hmn
    rw [pow_succ, Matrix.mul_apply] at hmn
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmn
    have h1 := ih m x (left_ne_zero_of_mul hx)
    have h2 := h x n (right_ne_zero_of_mul hx)
    push_cast; omega

noncomputable def cs {P : Type*} [Fintype P] [DecidableEq P] (A : Matrix P P (Polynomial ℚ)) : ℕ → Matrix P P (Polynomial ℚ)
  | 0 => 1
  | k+1 => (A * cs A k).map (fun p => Classical.choose (antider p))

lemma cs_md {P : Type*} [Fintype P] [DecidableEq P] (A : Matrix P P (Polynomial ℚ)) (k : ℕ) :
    md (cs A (k+1)) = A * cs A k := by
  ext1 i j
  exact (Classical.choose_spec (antider ((A * cs A k) i j))).1
lemma cs_ev {P : Type*} [Fintype P] [DecidableEq P] (A : Matrix P P (Polynomial ℚ)) (k : ℕ) :
    ev 0 (cs A (k+1)) = 0 := by
  ext1 i j
  exact (Classical.choose_spec (antider ((A * cs A k) i j))).2

lemma cs_supp {P : Type*} [Fintype P] [DecidableEq P] {r : P → ℤ} {A : Matrix P P (Polynomial ℚ)} (h : Str r A) (k : ℕ) :
    ∀ m n, (cs A k) m n ≠ 0 → r m + k ≤ r n := by
  induction k with
  | zero =>
    intro m n hmn
    by_cases e : m = n
    · simp [e]
    · exact absurd (by simp [cs, e]) hmn
  | succ k ih =>
    intro m n hmn
    have h0 : (A * cs A k) m n ≠ 0 := by
      intro h0
      apply hmn
      have h1 : Polynomial.derivative (cs A (k+1) m n) = 0 := by
        have := congrFun (congrFun (cs_md A k) m) n
        rw [h0] at this; exact this
      have h2 := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h1)
      have h3 : (cs A (k+1) m n).eval 0 = 0 := congrFun (congrFun (cs_ev A k) m) n
      rw [h2] at h3 ⊢
      simp only [Polynomial.eval_C] at h3
      rw [h3, map_zero]
    rw [Matrix.mul_apply] at h0
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have h1 := ih x n (right_ne_zero_of_mul hx)
    have h2 := h m x (left_ne_zero_of_mul hx)
    push_cast; omega

lemma cs_NN {P : Type*} [Fintype P] [DecidableEq P] {A : Matrix P P (Polynomial ℚ)} (h : ∀ m n, NN (A m n)) (k : ℕ) :
    ∀ m n, NN (cs A k m n) := by
  induction k with
  | zero =>
    intro m n
    by_cases e : m = n
    · subst e; simp [cs, NN_one]
    · simp [cs, e, NN_zero]
  | succ k ih =>
    intro m n
    apply NN_of_deriv
    · exact le_of_eq (congrFun (congrFun (cs_ev A k) m) n).symm
    · have := congrFun (congrFun (cs_md A k) m) n
      have h2 : Polynomial.derivative (cs A (k+1) m n) = (A * cs A k) m n := this
      rw [h2, Matrix.mul_apply]
      exact NN_sum _ _ (fun x _ => NN_mul (h m x) (ih x n))

lemma inv_comm' {R : Type*} [Ring R] {T U X : R} (h1 : T*U=1) (h2 : U*T=1) (h : X*T=T*X) : X*U=U*X := by
  calc X*U = U*T*(X*U) := by rw [h2, one_mul]
    _ = U*(T*X)*U := by simp only [mul_assoc]
    _ = U*(X*T)*U := by rw [h]
    _ = U*X*(T*U) := by simp only [mul_assoc]
    _ = U*X := by rw [h1, mul_one]

lemma md_smul {P : Type*} (a : ℚ) (M : Matrix P P (Polynomial ℚ)) : md (Polynomial.C a • M) = Polynomial.C a • md M := by
  ext1 i j; simp [md]
lemma md_sum {P ι : Type*} (s : Finset ι) (M : ι → Matrix P P (Polynomial ℚ)) : md (∑ i ∈ s, M i) = ∑ i ∈ s, md (M i) := by
  ext1 i j; simp [md, Matrix.sum_apply]

theorem PA {P : Type*} [Fintype P] [DecidableEq P] (r : P → ℤ) (T K J : Matrix P P (Polynomial ℚ))
    (hT : Str r (1 - T)) (h1 : ev 1 T = 1) (hcomm : ∀ x y, ev x T * ev y T = ev y T * ev x T)
    (hC : -(md T) = K*T + J * mC (ev 0 T)) (hK : Str r K) (hJ : Str r J)
    (hKn : ∀ m n, NN (K m n)) (hJn : ∀ m n, NN (J m n)) :
    ∀ m n, ∃ p : Polynomial ℚ, (∀ t : ℕ, p.eval (t:ℚ) = ((ev 0 T)^t) m n) ∧ ∀ k, 0 ≤ p.coeff k := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ m n, r n - r m < B := by
    refine ⟨(∑ x, (r x).natAbs)*2+1, fun m n => ?_⟩
    have h1 := Finset.single_le_sum (f := fun x => (r x).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    have h2 := Finset.single_le_sum (f := fun x => (r x).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
    generalize (∑ x, (r x).natAbs) = S at *
    push_cast; omega
  have hN : (1-T)^B = 0 := by
    ext1 m n; by_contra h
    have := str_pow hT B m n h
    have := hB m n; omega
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ i ∈ Finset.range B, (1-T)^i := ⟨_, rfl⟩
  have hTU : T*U = 1 := by
    have := mul_neg_geom_sum (1-T) B
    rw [hN, ← hU, sub_sub_cancel, sub_zero] at this; exact this
  have hUT : U*T = 1 := by
    have := geom_sum_mul_neg (1-T) B
    rw [hN, ← hU, sub_sub_cancel, sub_zero] at this; exact this
  have hUs : ∀ m n, U m n ≠ 0 → r m ≤ r n := by
    intro m n h
    rw [hU, Matrix.sum_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := str_pow hT k m n hk
    omega
  obtain ⟨Zc, hZ⟩ : ∃ Zc, Zc = mC (ev 0 T) := ⟨_, rfl⟩
  have hc1 : ∀ x, mC (ev x T) * T = T * mC (ev x T) := fun x => ev_ext fun y => by
    rw [map_mul, map_mul, ev_mC]; exact hcomm x y
  have hc2 : ∀ x, mC (ev x T) * md T = md T * mC (ev x T) := fun x => by
    have := congrArg md (hc1 x)
    rw [md_mul, md_mul, md_mC] at this; simpa using this
  have hc3 : T * md T = md T * T := ev_ext fun y => by
    have := congrArg (ev y) (hc2 y)
    rw [map_mul, map_mul, ev_mC] at this
    rw [map_mul, map_mul]; exact this
  rw [← hZ] at hC
  obtain ⟨G, hG⟩ : ∃ G, G = Zc*U := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = K + J*G := ⟨_, rfl⟩
  have hAT : A*T = - md T := by
    rw [hC, hA, hG]; simp only [add_mul, mul_assoc, hUT, mul_one]
  have hA' : A = -(md T)*U := by rw [← hAT, mul_assoc, hTU, mul_one]
  have hTA : T*A = - md T := by
    rw [hA', neg_mul, mul_neg, ← mul_assoc, hc3, mul_assoc, hTU, mul_one]
  have hZT : Zc * T = T * Zc := by rw [hZ]; exact hc1 0
  have hZU : Zc * U = U * Zc := inv_comm' hTU hUT hZT
  have hAU : A * U = U * A := inv_comm' hTU hUT (hAT.trans hTA.symm)
  have hZA : Zc * A = A * Zc := by
    have h := hc2 0
    rw [← hZ] at h
    rw [hA', neg_mul, mul_neg, neg_mul, ← mul_assoc, h, mul_assoc, hZU, mul_assoc]
  have hd1 : md (1 : Matrix P P (Polynomial ℚ)) = 0 := by
    have := md_mC (1 : Matrix P P ℚ); rwa [map_one] at this
  have hdU : md U = U*A := by
    have h := congrArg md hTU
    rw [md_mul, hd1] at h
    have h2 : T * md U = A := by
      rw [hA', neg_mul]; exact eq_neg_of_add_eq_zero_right h
    rw [← h2, ← mul_assoc, hUT, one_mul]
  have hdG : md G = A*G := by
    rw [hG, md_mul, hdU, ← hAU, ← mul_assoc, hZA, hZ, md_mC, zero_mul, zero_add, mul_assoc]
  have hG0 : ev 0 G = 1 := by
    rw [hG, hZ, map_mul, ev_mC, ← map_mul, hTU, map_one]
  have hTs : ∀ m n, T m n ≠ 0 → r m ≤ r n := by
    intro m n h
    by_cases e : m = n
    · rw [e]
    · apply le_of_lt; apply hT
      simpa [Matrix.sub_apply, Matrix.one_apply_ne e] using h
  have hZs : ∀ m n, Zc m n ≠ 0 → r m ≤ r n := by
    intro m n h
    apply hTs
    intro h0; apply h
    rw [hZ]; simp [mC, ev, h0]
  have hGs : ∀ m n, G m n ≠ 0 → r m ≤ r n := by
    intro m n h
    rw [hG, Matrix.mul_apply] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hZs m x (left_ne_zero_of_mul hx)).trans (hUs x n (right_ne_zero_of_mul hx))
  have hAs : Str r A := by
    intro m n h
    by_cases hk : K m n = 0
    · rw [hA, Matrix.add_apply, hk, zero_add, Matrix.mul_apply] at h
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hJ m x (left_ne_zero_of_mul hx)).trans_le (hGs x n (right_ne_zero_of_mul hx))
    · exact hK m n hk
  have key : ∀ N : ℕ, ∀ m n, r n - r m < N → NN (G m n) ∧ NN (A m n) := by
    intro N
    induction N with
    | zero =>
      intro m n h
      constructor
      · have : G m n = 0 := by
          by_contra h2; have := hGs m n h2; push_cast at h; omega
        rw [this]; exact NN_zero
      · have : A m n = 0 := by
          by_contra h2; have := hAs m n h2; push_cast at h; omega
        rw [this]; exact NN_zero
    | succ N ih =>
      have h1 : ∀ m n, r n - r m < (N+1:ℕ) → NN (A m n) := by
        intro m n h
        rw [hA, Matrix.add_apply, Matrix.mul_apply]
        refine NN_add (hKn m n) (NN_sum _ _ fun x _ => ?_)
        by_cases hx : J m x = 0
        · rw [hx, zero_mul]; exact NN_zero
        · have := hJ m x hx
          exact NN_mul (hJn m x) (ih x n (by push_cast at h; omega)).1
      intro m n h
      refine ⟨?_, h1 m n h⟩
      apply NN_of_deriv
      · have : (G m n).eval 0 = (1 : Matrix P P ℚ) m n := congrFun (congrFun hG0 m) n
        rw [this, Matrix.one_apply]; split_ifs <;> norm_num
      · have : Polynomial.derivative (G m n) = (A*G) m n := congrFun (congrFun hdG m) n
        rw [this, Matrix.mul_apply]
        refine NN_sum _ _ fun x _ => ?_
        by_cases hx : A m x = 0
        · rw [hx, zero_mul]; exact NN_zero
        by_cases hy : G x n = 0
        · rw [hy, mul_zero]; exact NN_zero
        have h3 := hAs m x hx
        have h4 := hGs x n hy
        exact NN_mul (h1 m x (by omega)) (ih x n (by push_cast at h; omega)).1
  have hAn : ∀ m n, NN (A m n) := fun m n => (key B m n (hB m n)).2
  have hcB : cs A B = 0 := by
    ext1 m n; by_contra h
    have := cs_supp hAs B m n h
    have := hB m n; omega
  have hTt : ∀ t : ℕ, md (T^t) = -(Polynomial.C (t:ℚ) • (A*T^t)) := by
    intro t
    induction t with
    | zero => simp [hd1]
    | succ t ih =>
      have hcom : T^t * A = A * T^t := by
        have : Commute T A := hTA.trans hAT.symm
        exact (this.pow_left t)
      have h5 : md T = -(A*T) := by rw [hAT, neg_neg]
      rw [pow_succ, md_mul, ih, h5, mul_neg, ← mul_assoc, hcom]
      push_cast
      rw [Polynomial.C_add, add_smul, map_one, one_smul, neg_mul, Matrix.smul_mul]
      simp only [mul_assoc]
      abel
  have hX : ∀ t : ℕ, (ev 0 T)^t = ev 1 (∑ k ∈ Finset.range (B+1), Polynomial.C ((t:ℚ)^k) • cs A k) := by
    intro t
    obtain ⟨X, hXd⟩ : ∃ X, X = ∑ k ∈ Finset.range (B+1), Polynomial.C ((t:ℚ)^k) • cs A k := ⟨_, rfl⟩
    have e1 : md X = Polynomial.C (t:ℚ) • (A * X) := by
      have e2 : X = ∑ k ∈ Finset.range B, Polynomial.C ((t:ℚ)^k) • cs A k := by
        rw [hXd, Finset.sum_range_succ, hcB, smul_zero, add_zero]
      rw [hXd, md_sum, Finset.sum_range_succ', ← hXd, e2, Finset.mul_sum, Finset.smul_sum]
      have e3 : md (Polynomial.C ((t:ℚ)^0) • cs A 0) = 0 := by
        rw [md_smul]; simp [cs, hd1]
      rw [e3, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [md_smul, cs_md, Matrix.mul_smul, smul_smul, ← Polynomial.C_mul, pow_succ, mul_comm]
    have e4 : md (T^t * X) = 0 := by
      have hcom : T^t * A = A * T^t := by
        have : Commute T A := hTA.trans hAT.symm
        exact (this.pow_left t)
      rw [md_mul, hTt, e1, Matrix.mul_smul, ← mul_assoc (T^t), hcom, neg_mul, Matrix.smul_mul]
      simp
    have e5 := md_const e4
    rw [map_mul, map_mul, map_pow, map_pow, h1, one_pow, one_mul] at e5
    have e6 : ev 0 X = 1 := by
      rw [hXd, Finset.sum_range_succ', map_add, map_sum]
      have : ∀ k ∈ Finset.range B, ev 0 (Polynomial.C ((t:ℚ)^(k+1)) • cs A (k+1)) = 0 := by
        intro k _
        ext1 i j
        have := congrFun (congrFun (cs_ev A k) i) j
        rw [ev_apply] at this ⊢
        rw [Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul, this]; simp
      rw [Finset.sum_eq_zero this]; simp [cs]
    rw [e6, mul_one] at e5
    rw [e5, hXd]
  intro m n
  refine ⟨∑ k ∈ Finset.range (B+1), Polynomial.monomial k ((cs A k m n).eval 1), ?_, ?_⟩
  · intro t
    rw [hX t, ev_apply, Matrix.sum_apply, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  · intro k
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs
    · have h := cs_NN hAn i m n 1 zero_le_one le_rfl
      have h2 := aeval_cast (cs A i m n) 1
      rw [Rat.cast_one] at h2
      rw [h2] at h
      exact_mod_cast h
    · exact le_rfl

def St (l : ℕ) (d : ℤ) (x : ℤ → ℤ) : Prop := Antitone x ∧ ∀ i, x (i + l) = x i - d

lemma St_per {l : ℕ} {d : ℤ} {x : ℤ → ℤ} (h : St l d x) (i t : ℤ) : x (i - l*t) = x i + d*t := by
  induction t using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := h.2 (i - l*(k+1))
    have e : i - (l:ℤ)*(k+1) + l = i - l*k := by ring
    rw [e, ih] at this
    linarith
  | pred k ih =>
    have := h.2 (i - l*(-k))
    have e : i - (l:ℤ)*(-k) + l = i - l*(-k-1) := by ring
    rw [e, ih] at this
    linarith

lemma snoc_sum {R : Type*} [CommRing R] (B : Finset ℤ) (n : ℕ) (F : (Fin (n+1) → ℤ) → R) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin (n+1) => B), F y =
    ∑ b ∈ B, ∑ y ∈ Fintype.piFinset (fun _ : Fin n => B), F (Fin.snoc (α := fun _ => ℤ) y b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun y _ => (y (Fin.last n), Fin.init y)) (fun p _ => Fin.snoc (α := fun _ => ℤ) p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hy _, fun e => hy _⟩
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro e
    refine Fin.lastCases ?_ (fun e => ?_) e
    · simpa using hp.1
    · simpa using hp.2 e
  · intro y _; simp
  · intro p _; simp
  · intro y _; simp

def Hs {R : Type*} [CommRing R] (B : Finset ℤ) (f0 : ℤ → R) (f : ℕ → ℤ → ℤ → R) : ℕ → ℤ → R
  | 0, b => f0 b
  | n+1, b => ∑ a ∈ B, Hs B f0 f n a * f n a b

lemma Hs_sum {R : Type*} [CommRing R] (B : Finset ℤ) (f0 : ℤ → R) (f : ℕ → ℤ → ℤ → R) (n : ℕ) : ∀ g : ℤ → R,
    ∑ y ∈ Fintype.piFinset (fun _ : Fin (n+1) => B), f0 (y 0) * (∏ e : Fin n, f e (y e.castSucc) (y e.succ)) * g (y (Fin.last n))
    = ∑ b ∈ B, Hs B f0 f n b * g b := by
  induction n with
  | zero =>
    intro g
    rw [snoc_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Hs, Fin.snoc]
  | succ n ih =>
    intro g
    rw [snoc_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := ih (fun a => f n a b)
    rw [Hs, ← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_castSucc]
    have e0 : (Fin.snoc (α := fun _ => ℤ) y b : Fin (n+2) → ℤ) 0 = y 0 := by
      have : (0 : Fin (n+2)) = Fin.castSucc 0 := rfl
      rw [this, Fin.snoc_castSucc]
    have e1 : ∀ e : Fin n, (Fin.snoc (α := fun _ => ℤ) y b : Fin (n+2) → ℤ) e.castSucc.succ = y e.succ := by
      intro e
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    simp only [e0, e1, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    ring

abbrev PP (l : ℕ) (d : ℤ) (a b : ℤ → ℤ) := {x : ℤ → ℤ // St l d x ∧ (∀ i, a i ≤ x i) ∧ ∀ i, x i ≤ b i}

lemma bridge {R : Type*} [CommRing R] {l : ℕ} {d : ℤ} (hl : 0 < l) (a b m : ℤ → ℤ) (ha : St l d a) (hb : St l d b) (hm : St l d m)
    [Fintype (PP l d a b)] (j : ℤ) (n : ℕ) (hn : n < l) (B : Finset ℤ)
    (hB : ∀ e : ℕ, e ≤ n → ∀ v, a (j-e) ≤ v → v ≤ b (j-e) → v ∈ B) (W : (Fin (n+1) → ℤ) → R)
    (hW : ∀ y, W y ≠ 0 → (∀ e : Fin (n+1), a (j-(e:ℕ)) ≤ y e ∧ y e ≤ b (j-(e:ℕ))) ∧ (∀ e : Fin n, y e.castSucc ≤ y e.succ) ∧
      (n+1 = l → y (Fin.last n) ≤ y 0 + d) ∧ (n+1 < l → m (j+1) ≤ y 0 ∧ y (Fin.last n) ≤ m (j-n-1)))
    (hout : n+1 < l → ∀ i, a i ≤ m i ∧ m i ≤ b i) [DecidablePred fun x : PP l d a b => ∀ r : ℤ, (n:ℤ) < (j-r) % l → x.1 r = m r] :
    ∑ x : PP l d a b, (if ∀ r : ℤ, (n:ℤ) < (j-r) % l → x.1 r = m r then W (fun e => x.1 (j-(e:ℕ))) else 0) =
    ∑ y ∈ Fintype.piFinset (fun _ : Fin (n+1) => B), W y := by
  classical
  have hl' : (0:ℤ) < l := by exact_mod_cast hl
  have dec : ∀ r : ℤ, ∃ e : ℕ, ∃ t : ℤ, e < l ∧ r = j - e - l*t := by
    intro r
    have h1 := Int.emod_nonneg (j-r) hl'.ne'
    have h2 := Int.emod_lt_of_pos (j-r) hl'
    have h3 := Int.emod_add_mul_ediv (j-r) l
    refine ⟨((j-r)%l).toNat, (j-r)/l, ?_, ?_⟩
    · omega
    · rw [Int.toNat_of_nonneg h1]; linarith
  have hmod : ∀ e : ℕ, ∀ t : ℤ, e < l → (j - (j - e - l*t)) % l = e ∧ (j - (j - e - l*t)) / l = t := by
    intro e t he
    have e1 : j - (j - e - l*t) = e + l*t := by ring
    have he' : (e:ℤ) < l := by exact_mod_cast he
    rw [e1]
    constructor
    · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) he'
    · rw [Int.add_mul_ediv_left _ _ hl'.ne', Int.ediv_eq_zero_of_lt (by positivity) he', zero_add]
  refine Finset.sum_bij_ne_zero (fun x _ _ => fun e : Fin (n+1) => x.1 (j-(e:ℕ))) ?_ ?_ ?_ ?_
  · intro x _ _
    rw [Fintype.mem_piFinset]
    intro e
    exact hB e (by omega) _ (x.2.2.1 _) (x.2.2.2 _)
  · intro x _ hx x' _ hx' h
    have c1 : ∀ r : ℤ, (n:ℤ) < (j-r) % l → x.1 r = m r := by by_contra h; exact hx (if_neg h)
    have c2 : ∀ r : ℤ, (n:ℤ) < (j-r) % l → x'.1 r = m r := by by_contra h; exact hx' (if_neg h)
    apply Subtype.ext
    funext r
    obtain ⟨e, t, he, rfl⟩ := dec r
    by_cases hen : e ≤ n
    · rw [St_per x.2.1, St_per x'.2.1]
      have := congrFun h ⟨e, by omega⟩
      simp only at this
      rw [this]
    · have := (hmod e t he).1
      rw [c1 _ (by rw [this]; omega), c2 _ (by rw [this]; omega)]
  · intro y hy hWy
    obtain ⟨w1, w2, w3, w4⟩ := hW y hWy
    obtain ⟨y', hy'⟩ : ∃ y' : ℕ → ℤ, ∀ e : Fin (n+1), y' e = y e :=
      ⟨fun e => if h : e < n+1 then y ⟨e, h⟩ else 0, fun e => dif_pos e.isLt⟩
    have w1' : ∀ e : ℕ, e ≤ n → a (j-e) ≤ y' e ∧ y' e ≤ b (j-e) := by
      intro e he; have := w1 ⟨e, by omega⟩; rw [← hy'] at this; exact this
    have w2' : ∀ e : ℕ, e < n → y' e ≤ y' (e+1) := by
      intro e he; have := w2 ⟨e, he⟩; rw [← hy', ← hy'] at this; simpa using this
    rw [← hy', ← hy'] at w3 w4
    simp only [Fin.val_last, Fin.val_zero] at w3 w4
    obtain ⟨X, hX⟩ : ∃ X : ℤ → ℤ, ∀ e : ℕ, ∀ t : ℤ, e < l → X (j - e - l*t) = if e ≤ n then y' e + d*t else m (j-e) + d*t := by
      refine ⟨fun r => if ((j-r)%l).toNat ≤ n then y' ((j-r)%l).toNat + d*((j-r)/l) else m r, ?_⟩
      intro e t he
      obtain ⟨h1, h2⟩ := hmod e t he
      simp only [h1, h2, Int.toNat_natCast, St_per hm]
    have hSt : St l d X := by
      constructor
      · apply antitone_int_of_succ_le
        intro r
        obtain ⟨e, t, he, rfl⟩ := dec r
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · subst h0
          have e1 : j - ((0:ℕ):ℤ) - l*t + 1 = j - ((l-1:ℕ):ℤ) - l*(t-1) := by
            push_cast [Nat.cast_sub (show 1 ≤ l from hl)]; ring
          rw [e1, hX _ _ (by omega), hX _ _ he, if_pos (Nat.zero_le _)]
          split_ifs with h
          · have h2 : n = l-1 := by omega
            have := w3 (by omega)
            rw [← h2]
            linarith
          · have := (w4 (by omega)).1
            have h3 := hm.2 (j-((l-1:ℕ):ℤ))
            have e2 : j-((l-1:ℕ):ℤ) + l = j+1 := by
              push_cast [Nat.cast_sub (show 1 ≤ l from hl)]; ring
            rw [e2] at h3
            linarith
        · obtain ⟨e, rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
          have e1 : j - ((e+1:ℕ):ℤ) - l*t + 1 = j - (e:ℤ) - l*t := by push_cast; ring
          rw [e1, hX _ _ (by omega), hX _ _ he]
          split_ifs with h1 h2 h2
          · have := w2' e (by omega); linarith
          · have h3 : e = n := by omega
            subst h3
            have := (w4 (by omega)).2
            have e2 : j - ((e+1:ℕ):ℤ) = j - e - 1 := by push_cast; ring
            rw [e2]; linarith
          · omega
          · have := hm.1 (show j - ((e+1:ℕ):ℤ) ≤ j - e by push_cast; linarith)
            linarith
      · intro r
        obtain ⟨e, t, he, rfl⟩ := dec r
        have e1 : j - (e:ℤ) - l*t + l = j - e - l*(t-1) := by ring
        rw [e1, hX _ _ he, hX _ _ he]
        split_ifs <;> ring
    have hab : (∀ i, a i ≤ X i) ∧ ∀ i, X i ≤ b i := by
      rw [← forall_and]
      intro r
      obtain ⟨e, t, he, rfl⟩ := dec r
      rw [hX _ _ he, St_per ha, St_per hb]
      split_ifs with h
      · have := w1' e h; constructor <;> linarith [this.1, this.2]
      · have := hout (by omega) (j-e); constructor <;> linarith [this.1, this.2]
    have hc : ∀ r : ℤ, (n:ℤ) < (j-r) % l → X r = m r := by
      intro r hr
      obtain ⟨e, t, he, rfl⟩ := dec r
      rw [(hmod e t he).1] at hr
      rw [hX _ _ he, if_neg (by omega), St_per hm]
    have hw : (fun e : Fin (n+1) => X (j-(e:ℕ))) = y := by
      funext e
      have := hX e 0 (by omega)
      rw [mul_zero, sub_zero, mul_zero, add_zero, if_pos (by omega), hy'] at this
      exact this
    refine ⟨⟨X, hSt, hab⟩, Finset.mem_univ _, ?_, hw⟩
    simp only [if_pos hc, hw]
    exact hWy
  · intro x _ hx
    have c1 : ∀ r : ℤ, (n:ℤ) < (j-r) % l → x.1 r = m r := by by_contra h; exact hx (if_neg h)
    exact if_pos c1


def tf {R : Type*} [CommRing R] (s : R) (u v : ℤ) : R := if u < v then s else if u = v then 1 else 0
def dd {R : Type*} [CommRing R] (s : R) (N N' b : ℤ) : R :=
  if b = N then 1 else if b = N - 1 then (if N' = N then s else s - 1) else 0
def bl {R : Type*} [CommRing R] (r s : R) (m n : ℤ → ℤ) (i b : ℤ) : R := tf r (m i) b * dd s (n i) (n (i+1)) b

def EInv {R : Type*} [CommRing R] (r s : R) (M N : ℤ) (t u v : R) : Prop :=
  (N ≤ M → u = 0 ∧ v = 0) ∧ (M < N → s * u - r * v = (s-r)*t) ∧ (M < N - 1 → s*u=(s-1)*t ∧ r*v=(r-1)*t)

lemma Estep {R : Type*} [CommRing R] (r s : R) (M N M' N' : ℤ) (t' u' v' t u t2 v : R)
    (hM : M' ≤ M) (h : N' = N → EInv r s M' N' t' u' v')
    (hu : u = tf r M (N-1) * (if N' = N then s*u' else (s-1)*t'))
    (hv : v = tf s M (N-1) * (if N' = N then r*v' else (r-1)*t'))
    (ht : t = tf r M N * t' + u) (ht2 : t2 = tf s M N * t' + v) : t = t2 ∧ EInv r s M N t u v := by
  rcases lt_or_ge M N with hα | hα
  · rcases lt_or_ge M (N-1) with hβ | hβ
    · simp only [tf, hα, hβ, if_true] at hu hv ht ht2
      by_cases e : N' = N
      · obtain ⟨_, _, h3⟩ := h e
        obtain ⟨h3, h4⟩ := h3 (by omega)
        simp only [e, if_true] at hu hv
        have : t = t2 := by rw [ht, ht2, hu, hv]; linear_combination r*h3 - s*h4
        refine ⟨this, ?_, ?_, ?_⟩
        · intro h; omega
        · intro _; rw [ht, hu, hv]; linear_combination (s*r)*h3 - r*s*h4 - (s-r)*r*h3
        · intro _; constructor
          · rw [ht, hu]; linear_combination r*h3
          · rw [this, ht2, hv]; linear_combination s*h4
      · simp only [e, if_false] at hu hv
        have : t = t2 := by rw [ht, ht2, hu, hv]; ring
        refine ⟨this, ?_, ?_, ?_⟩
        · intro h; omega
        · intro _; rw [ht, hu, hv]; ring
        · intro _; constructor
          · rw [ht, hu]; ring
          · rw [this, ht2, hv]; ring
    · have hMN : M = N - 1 := by omega
      have h1 : ∀ z : R, tf z M (N-1) = 1 := by intro z; simp [tf, hMN]
      have h2 : ∀ z : R, tf z M N = z := by intro z; simp [tf, hα]
      rw [h1, one_mul] at hu hv
      rw [h2] at ht ht2
      by_cases e : N' = N
      · obtain ⟨_, h3, _⟩ := h e
        have h3 := h3 (by omega)
        simp only [e, if_true] at hu hv
        have : t = t2 := by rw [ht, ht2, hu, hv]; linear_combination h3
        refine ⟨this, ?_, ?_, ?_⟩
        · intro h; omega
        · intro _; rw [ht, hu, hv]; linear_combination r*h3
        · intro h; omega
      · simp only [e, if_false] at hu hv
        have : t = t2 := by rw [ht, ht2, hu, hv]; ring
        refine ⟨this, ?_, ?_, ?_⟩
        · intro h; omega
        · intro _; rw [ht, hu, hv]; ring
        · intro h; omega
  · have h1 : ∀ z : R, tf z M (N-1) = 0 := by
      intro z; rw [tf, if_neg (by omega), if_neg (by omega)]
    have h2 : tf r M N = tf s M N := by
      simp only [tf, not_lt.2 hα, if_false]
    rw [h1, zero_mul] at hu hv
    refine ⟨by rw [ht, ht2, hu, hv, h2], fun _ => ⟨hu, hv⟩, fun h => by omega, fun h => by omega⟩

lemma supp_sum {R : Type*} [CommRing R] (B : Finset ℤ) (N : ℤ) (h1 : N ∈ B) (h2 : N-1 ∈ B) (F : ℤ → R)
    (hF : ∀ b, F b ≠ 0 → b = N ∨ b = N-1) : ∑ b ∈ B, F b = F N + F (N-1) := by
  refine Finset.sum_eq_add N (N-1) (by omega) ?_ (fun h => absurd h1 h) (fun h => absurd h2 h)
  intro c _ hc
  by_contra h
  rcases hF c h with h | h
  · exact hc.1 h
  · exact hc.2 h

noncomputable def EH {R : Type*} [CommRing R] (B : Finset ℤ) (r s : R) (m n : ℤ → ℤ) (j : ℤ) : ℕ → ℤ → R :=
  Hs B (bl r s m n j) (fun e a b => if a ≤ b then bl r s m n (j-(e+1:ℕ)) b else 0)

lemma dd_supp {R : Type*} [CommRing R] {s : R} {N N' b : ℤ} (h : dd s N N' b ≠ 0) : b = N ∨ b = N-1 := by
  by_contra h2; push Not at h2
  exact h (by rw [dd, if_neg h2.1, if_neg h2.2])

lemma EH_supp {R : Type*} [CommRing R] (B : Finset ℤ) (r s : R) (m n : ℤ → ℤ) (j : ℤ) (e : ℕ) (b : ℤ)
    (h : EH B r s m n j e b ≠ 0) : b = n (j-e) ∨ b = n (j-e) - 1 := by
  cases e with
  | zero =>
    have : bl r s m n j b ≠ 0 := h
    simpa using dd_supp (right_ne_zero_of_mul this)
  | succ e =>
    have h' : ∑ a ∈ B, EH B r s m n j e a * (if a ≤ b then bl r s m n (j-(e+1:ℕ)) b else 0) ≠ 0 := h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have h2 := right_ne_zero_of_mul ha
    split_ifs at h2
    · exact dd_supp (right_ne_zero_of_mul h2)
    · exact absurd rfl h2

lemma EH_zero {R : Type*} [CommRing R] (B : Finset ℤ) (r s : R) (m n : ℤ → ℤ) (j : ℤ) (hnt : n (j+1) ≠ n j) :
    EH B r s m n j 0 (n j) = tf r (m j) (n j) * 1 ∧
    EH B r s m n j 0 (n j - 1) = tf r (m j) (n j - 1) * (if n (j+1) = n j then s*0 else (s-1)*1) := by
  constructor
  · show bl r s m n j (n j) = _
    simp [bl, dd]
  · show bl r s m n j (n j - 1) = _
    simp [bl, dd, hnt]

lemma EH_succ {R : Type*} [CommRing R] (B : Finset ℤ) (r s : R) (m n : ℤ → ℤ) (j : ℤ) (hn : Antitone n) (e : ℕ)
    (h1 : n (j-e) ∈ B) (h2 : n (j-e) - 1 ∈ B) :
    EH B r s m n j (e+1) (n (j-(e+1:ℕ))) = tf r (m (j-(e+1:ℕ))) (n (j-(e+1:ℕ))) * (∑ b ∈ B, EH B r s m n j e b) ∧
    EH B r s m n j (e+1) (n (j-(e+1:ℕ)) - 1) = tf r (m (j-(e+1:ℕ))) (n (j-(e+1:ℕ)) - 1) *
      (if n (j-e) = n (j-(e+1:ℕ)) then s*EH B r s m n j e (n (j-e) - 1) else (s-1)*(∑ b ∈ B, EH B r s m n j e b)) := by
  have hsum := supp_sum B _ h1 h2 _ (EH_supp B r s m n j e)
  have hle : n (j-e) ≤ n (j-(e+1:ℕ)) := hn (by push_cast; linarith)
  have hi : j - ((e+1:ℕ):ℤ) + 1 = j - e := by push_cast; ring
  have hrec : ∀ b, EH B r s m n j (e+1) b = ∑ a ∈ B, EH B r s m n j e a * (if a ≤ b then bl r s m n (j-(e+1:ℕ)) b else 0) := fun b => rfl
  have hrec2 : ∀ b, EH B r s m n j (e+1) b = EH B r s m n j e (n (j-e)) * (if n (j-e) ≤ b then bl r s m n (j-(e+1:ℕ)) b else 0)
     + EH B r s m n j e (n (j-e) - 1) * (if n (j-e) - 1 ≤ b then bl r s m n (j-(e+1:ℕ)) b else 0) := by
    intro b
    rw [hrec]
    exact supp_sum B _ h1 h2 _ (fun b hb => EH_supp B r s m n j e b (left_ne_zero_of_mul hb))
  rw [hrec2, hrec2, hsum]
  constructor
  · rw [if_pos hle, if_pos (by omega)]
    simp only [bl, dd, if_true]; ring
  · by_cases h : n (j-e) = n (j-(e+1:ℕ))
    · rw [if_neg (by omega), if_pos (by omega), if_pos h]
      simp only [bl, dd, hi, h, if_true, show ¬ (n (j-(e+1:ℕ)) - 1 = n (j-(e+1:ℕ))) by omega, if_false]; ring
    · rw [if_pos (by omega), if_pos (by omega), if_neg h]
      simp only [bl, dd, hi, h, if_true, show ¬ (n (j-(e+1:ℕ)) - 1 = n (j-(e+1:ℕ))) by omega, if_false]; ring

lemma E_inv {R : Type*} [CommRing R] (B : Finset ℤ) (r s : R) (m n : ℤ → ℤ) (j : ℤ) (hm : Antitone m) (hn : Antitone n)
    (hnt : n (j+1) ≠ n j) (K : ℕ) (hB : ∀ e : ℕ, e ≤ K → n (j-e) ∈ B ∧ n (j-e) - 1 ∈ B) (e : ℕ) (he : e ≤ K) :
    ∑ b ∈ B, EH B r s m n j e b = ∑ b ∈ B, EH B s r m n j e b ∧
    EInv r s (m (j-e)) (n (j-e)) (∑ b ∈ B, EH B r s m n j e b) (EH B r s m n j e (n (j-e) - 1)) (EH B s r m n j e (n (j-e) - 1)) := by
  induction e with
  | zero =>
    have h0 := hB 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, sub_zero] at h0 ⊢
    have s1 := supp_sum B (n j) h0.1 h0.2 _ (fun b hb => by simpa using EH_supp B r s m n j 0 b hb)
    have s2 := supp_sum B (n j) h0.1 h0.2 _ (fun b hb => by simpa using EH_supp B s r m n j 0 b hb)
    obtain ⟨a1, a2⟩ := EH_zero B r s m n j hnt
    obtain ⟨b1, b2⟩ := EH_zero B s r m n j hnt
    exact Estep r s (m j) (n j) (m (j+1)) (n (j+1)) 1 0 0 _ _ _ _ (hm (by linarith)) (fun h => absurd h hnt) a2 b2
      (by rw [s1, a1]) (by rw [s2, b1])
  | succ e ih =>
    have h0 := hB (e+1) he
    have h1 := hB e (by omega)
    have ih := ih (by omega)
    have s1 := supp_sum B _ h0.1 h0.2 _ (fun b hb => EH_supp B r s m n j (e+1) b hb)
    have s2 := supp_sum B _ h0.1 h0.2 _ (fun b hb => EH_supp B s r m n j (e+1) b hb)
    obtain ⟨a1, a2⟩ := EH_succ B r s m n j hn e h1.1 h1.2
    obtain ⟨b1, b2⟩ := EH_succ B s r m n j hn e h1.1 h1.2
    rw [← ih.1] at b1 b2
    exact Estep r s _ _ (m (j-e)) (n (j-e)) _ _ _ _ _ _ _ (hm (by push_cast; linarith)) (fun _ => ih.2) a2 b2
      (by rw [s1, a1]) (by rw [s2, b1])

lemma win_prod {R : Type*} [CommRing R] (l : ℕ) (g : ℤ → R) (hg : ∀ i, g (i+l) = g i) (j : ℤ) :
    ∏ e ∈ Finset.range l, g (j-(e:ℕ)) = ∏ e ∈ Finset.range l, g (-(e:ℕ)) := by
  have step : ∀ j : ℤ, ∏ e ∈ Finset.range l, g (j+1-(e:ℕ)) = ∏ e ∈ Finset.range l, g (j-(e:ℕ)) := by
    intro j
    cases l with
    | zero => simp
    | succ l =>
      rw [Finset.prod_range_succ', Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun e _ => ?_
        congr 1; push_cast; ring
      · rw [← hg (j - (l:ℕ))]; congr 1; push_cast; ring
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]
  | pred k ih =>
    rw [← step, sub_add_cancel]; exact ih

noncomputable def tw {R : Type*} [CommRing R] (l : ℕ) (s : R) (m n : ℤ → ℤ) : R := ∏ e ∈ Finset.range l, tf s (m (-(e:ℕ))) (n (-(e:ℕ)))
noncomputable def dw {R : Type*} [CommRing R] (l : ℕ) (s : R) (x n : ℤ → ℤ) : R :=
  ∏ e ∈ Finset.range l, dd s (n (-(e:ℕ))) (n (-(e:ℕ)+1)) (x (-(e:ℕ)))

lemma tf_per {R : Type*} [CommRing R] {l : ℕ} {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n) (s : R) (i : ℤ) :
    tf s (m (i+l)) (n (i+l)) = tf s (m i) (n i) := by
  simp only [tf, hm.2, hn.2, sub_lt_sub_iff_right, sub_left_inj]

lemma tw_win {R : Type*} [CommRing R] {l : ℕ} {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n) (s : R) (j : ℤ) :
    tw l s m n = ∏ e ∈ Finset.range l, tf s (m (j-(e:ℕ))) (n (j-(e:ℕ))) :=
  (win_prod l (fun i => tf s (m i) (n i)) (tf_per hm hn s) j).symm

lemma tf_le {R : Type*} [CommRing R] {s : R} {u v : ℤ} (h : tf s u v ≠ 0) : u ≤ v := by
  by_contra h2
  exact h (by rw [tf, if_neg (by omega), if_neg (by omega)])

lemma tw_le {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n) {s : R}
    (h : tw l s m n ≠ 0) (i : ℤ) : m i ≤ n i := by
  rw [tw_win hm hn s i] at h
  by_contra h2
  apply h
  apply Finset.prod_eq_zero (Finset.mem_range.2 hl)
  by_contra h3
  have := tf_le h3
  simp at this; omega

lemma tw_one {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n)
    [Decidable (∀ i, m i ≤ n i)] : tw l (1:R) m n = if ∀ i, m i ≤ n i then 1 else 0 := by
  split_ifs with h
  · apply Finset.prod_eq_one
    intro e _
    have := h (-(e:ℕ))
    rw [tf]; split_ifs <;> first | rfl | omega
  · by_contra h2; exact h (tw_le hl hm hn h2)

lemma tw_self {R : Type*} [CommRing R] (l : ℕ) (s : R) (m : ℤ → ℤ) : tw l s m m = 1 := by
  apply Finset.prod_eq_one; intro e _; simp [tf]

lemma tw_zero {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n)
    (hne : m ≠ n) : tw l (0:R) m n = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [tw_win hm hn _ i]
  apply Finset.prod_eq_zero (Finset.mem_range.2 hl)
  simp [tf, hi]

lemma dw_self {R : Type*} [CommRing R] (l : ℕ) (s : R) (n : ℤ → ℤ) : dw l s n n = 1 := by
  apply Finset.prod_eq_one; intro e _; simp [dd]

lemma dd_per {R : Type*} [CommRing R] {l : ℕ} {d : ℤ} {x n : ℤ → ℤ} (hx : St l d x) (hn : St l d n) (s : R) (i : ℤ) :
    dd s (n (i+l)) (n (i+l+1)) (x (i+l)) = dd s (n i) (n (i+1)) (x i) := by
  have e : i + l + 1 = i + 1 + l := by ring
  have h1 : x i - d = n i - d - 1 ↔ x i = n i - 1 := by constructor <;> intro h <;> linarith
  simp only [dd, e, hx.2, hn.2, sub_left_inj, h1]

lemma dw_one {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l) {d : ℤ} (hd : 0 < d) {x n : ℤ → ℤ} (hx : St l d x) (hn : St l d n)
    (hne : x ≠ n) : dw l (1:R) x n = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h1 : ∀ i, x i ≠ n i → x i = n i - 1 ∧ n (i+1) = n i := by
    intro i hi
    have h2 : dd (1:R) (n i) (n (i+1)) (x i) ≠ 0 := by
      intro h0; apply h
      have := win_prod l (fun i => dd (1:R) (n i) (n (i+1)) (x i)) (dd_per hx hn 1) i
      rw [dw, ← this]
      apply Finset.prod_eq_zero (Finset.mem_range.2 hl)
      simpa using h0
    rw [dd, if_neg hi] at h2
    split_ifs at h2 with h3 h4
    · exact ⟨h3, h4⟩
    · simp at h2
    · simp at h2
  have h2 : ∀ k : ℕ, x (i+k) ≠ n (i+k) ∧ n (i+k) = n i := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      obtain ⟨h3, h4⟩ := h1 _ ih.1
      have h5 := hx.1 (show i + (k:ℤ) ≤ i+k+1 by linarith)
      have e : i + ((k+1:ℕ):ℤ) = i + k + 1 := by push_cast; ring
      rw [e, h4]
      exact ⟨by omega, ih.2⟩
  have := (h2 l).2
  rw [hn.2] at this
  omega

lemma Eside {R : Type*} [CommRing R] {k : ℕ} {d : ℤ} {a b : ℤ → ℤ} (ha : St (k+1) d a) (hb : St (k+1) d b)
    [Fintype (PP (k+1) d a b)] (m n : PP (k+1) d a b) (j : ℤ) (hnt : n.1 (j+1) ≠ n.1 j) (r s : R) :
    ∑ x : PP (k+1) d a b, tw (k+1) r m.1 x.1 * dw (k+1) s x.1 n.1 =
      ∑ v ∈ Finset.Icc (a j - 1) (b (j-k)), EH (Finset.Icc (a j - 1) (b (j-k))) r s m.1 n.1 j k v := by
  classical
  have hn := n.2.1
  have hsum := Hs_sum (Finset.Icc (a j - 1) (b (j-k))) (bl r s m.1 n.1 j)
    (fun e a b => if a ≤ b then bl r s m.1 n.1 (j-(e+1:ℕ)) b else 0) k (fun _ => (1:R))
  have hbr := bridge (R := R) (Nat.succ_pos k) a b n.1 ha hb hn j k (Nat.lt_succ_self k) (Finset.Icc (a j - 1) (b (j-k)))
    (by
      intro e he v h1 h2
      have h3 := ha.1 (show j - (e:ℤ) ≤ j by linarith [Int.natCast_nonneg e])
      have h4 := hb.1 (show j - (k:ℤ) ≤ j - e by omega)
      rw [Finset.mem_Icc]; omega)
    (fun y => bl r s m.1 n.1 j (y 0) * (∏ e : Fin k, (fun e a b => if a ≤ b then bl r s m.1 n.1 (j-(e+1:ℕ)) b else 0) (e:ℕ) (y e.castSucc) (y e.succ)) * (fun _ => (1:R)) (y (Fin.last k)))
    (by
      intro y hy
      have h1 := left_ne_zero_of_mul hy
      have h2 := left_ne_zero_of_mul h1
      have h3 := right_ne_zero_of_mul h1
      have h4 : ∀ e : Fin k, y e.castSucc ≤ y e.succ ∧ bl r s m.1 n.1 (j-((e:ℕ)+1:ℕ)) (y e.succ) ≠ 0 := by
        intro e
        have := fun h0 => h3 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
        by_cases h5 : y e.castSucc ≤ y e.succ
        · exact ⟨h5, fun h0 => this (by simp only [if_pos h5]; exact h0)⟩
        · exact absurd (by simp only [if_neg h5]) this
      have h5 : ∀ e : Fin (k+1), bl r s m.1 n.1 (j-(e:ℕ)) (y e) ≠ 0 := by
        intro e
        refine Fin.cases ?_ (fun e => ?_) e
        · simpa using h2
        · simpa using (h4 e).2
      have h6 : ∀ e : Fin (k+1), m.1 (j-(e:ℕ)) ≤ y e ∧ (y e = n.1 (j-(e:ℕ)) ∨ y e = n.1 (j-(e:ℕ)) - 1) := by
        intro e
        exact ⟨tf_le (left_ne_zero_of_mul (h5 e)), dd_supp (right_ne_zero_of_mul (h5 e))⟩
      refine ⟨?_, fun e => (h4 e).1, ?_, fun h => absurd h (lt_irrefl _)⟩
      · intro e
        obtain ⟨q1, q2⟩ := h6 e
        have q3 := m.2.2.1 (j-(e:ℕ))
        have q4 := n.2.2.2 (j-(e:ℕ))
        constructor <;> omega
      · intro _
        have q1 := (h6 0).2
        have q2 := (h6 (Fin.last k)).2
        simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero] at q1 q2
        have q3 := hn.1 (show j ≤ j+1 by linarith)
        have q4 := hn.2 (j - k)
        have e1 : j - (k:ℤ) + ((k+1:ℕ):ℤ) = j+1 := by push_cast; ring
        rw [e1] at q4
        omega)
    (fun h => absurd h (lt_irrefl _))
  rw [hsum] at hbr
  simp only [mul_one] at hbr
  rw [show (∑ v ∈ Finset.Icc (a j - 1) (b (j-k)), EH (Finset.Icc (a j - 1) (b (j-k))) r s m.1 n.1 j k v) = _ from hbr.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (by
    intro r hr
    have := Int.emod_lt_of_pos (j-r) (show (0:ℤ) < ((k+1:ℕ):ℤ) by positivity)
    push_cast at this hr; omega)]
  have w := win_prod (k+1) (fun i => bl r s m.1 n.1 i (x.1 i)) (by
    intro i
    simp only [bl]
    rw [tf_per m.2.1 x.2.1, dd_per x.2.1 hn]) j
  rw [tw, dw, ← Finset.prod_mul_distrib]
  refine Eq.trans w.symm ?_
  rw [Finset.prod_range_succ', mul_comm, ← Fin.prod_univ_eq_prod_range (fun e => bl r s m.1 n.1 (j-((e+1:ℕ):ℤ)) (x.1 (j-((e+1:ℕ):ℤ))))]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [if_pos]
    · simp
    · apply x.2.1.1; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; linarith

lemma Esym {R : Type*} [CommRing R] {k : ℕ} {d : ℤ} (hd : 0 < d) {a b : ℤ → ℤ} (ha : St (k+1) d a) (hb : St (k+1) d b)
    [Fintype (PP (k+1) d a b)] (m n : PP (k+1) d a b) (r s : R) :
    ∑ x : PP (k+1) d a b, tw (k+1) r m.1 x.1 * dw (k+1) s x.1 n.1 = ∑ x : PP (k+1) d a b, tw (k+1) s m.1 x.1 * dw (k+1) r x.1 n.1 := by
  obtain ⟨j, hj⟩ : ∃ j, n.1 (j+1) ≠ n.1 j := by
    by_contra h; push Not at h
    have : ∀ i : ℕ, n.1 i = n.1 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => push_cast; rw [h, ih]
    have h1 := this (k+1)
    have h2 := n.2.1.2 0
    rw [zero_add, h1] at h2
    omega
  rw [Eside ha hb m n j hj r s, Eside ha hb m n j hj s r]
  refine (E_inv _ r s m.1 n.1 j m.2.1.1 n.2.1.1 hj k ?_ k le_rfl).1
  intro e he
  have h3 := ha.1 (show j - (e:ℤ) ≤ j by linarith [Int.natCast_nonneg e])
  have h4 := hb.1 (show j - (k:ℤ) ≤ j - e by omega)
  have h5 := n.2.2.1 (j-e)
  have h6 := n.2.2.2 (j-e)
  constructor <;> rw [Finset.mem_Icc] <;> omega

lemma comm_alg {ι P : Type*} [Fintype P] [DecidableEq P] (T D : ι → Matrix P P ℚ) (hE : ∀ r s, T r * D s = T s * D r) (z o : ι)
    (hz : T z = 1) (ho : D o = 1) (r s : ι) : T r * T s = T s * T r := by
  have h1 : T o * D z = 1 := by rw [hE, hz, ho, one_mul]
  have h2 : D z * T o = 1 := mul_eq_one_comm.1 h1
  have h3 : ∀ s, D s = T s * D z := by intro s; rw [hE, hz, one_mul]
  have h4 : T r * T s * D z = T s * T r * D z := by
    rw [mul_assoc, mul_assoc, ← h3, ← h3, hE]
  calc T r * T s = T r * T s * D z * T o := by rw [mul_assoc, h2, mul_one]
    _ = T s * T r := by rw [h4, mul_assoc, h2, mul_one]

noncomputable def TM {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} (s : ℚ) : Matrix (PP l d a b) (PP l d a b) ℚ := fun m n => tw l s m.1 n.1

noncomputable def DM {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} (s : ℚ) : Matrix (PP l d a b) (PP l d a b) ℚ := fun m n => dw l s m.1 n.1

lemma TM_comm {k : ℕ} {d : ℤ} (hd : 0 < d) {a b : ℤ → ℤ} (ha : St (k+1) d a) (hb : St (k+1) d b)
    [Fintype (PP (k+1) d a b)] [DecidableEq (PP (k+1) d a b)] (r s : ℚ) :
    (TM r : Matrix (PP (k+1) d a b) (PP (k+1) d a b) ℚ) * TM s = TM s * TM r := by
  refine comm_alg (P := PP (k+1) d a b) TM DM ?_ 0 1 ?_ ?_ r s
  · intro r s
    ext1 m n
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Esym hd ha hb m n r s
  · ext1 m n
    by_cases h : m = n
    · subst h; rw [Matrix.one_apply_eq]; exact tw_self _ _ _
    · rw [Matrix.one_apply_ne h]; exact tw_zero (Nat.succ_pos k) m.2.1 n.2.1 (fun e => h (Subtype.ext e))
  · ext1 m n
    by_cases h : m = n
    · subst h; rw [Matrix.one_apply_eq]; exact dw_self _ _ _
    · rw [Matrix.one_apply_ne h]; exact dw_one (Nat.succ_pos k) hd m.2.1 n.2.1 (fun e => h (Subtype.ext e))

lemma abel1 {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (h Q : ℤ → R) (M : ℤ) (hQ : ∀ y, M < y → Q (y+1) = q * Q y)
    (N : ℤ) (hN : M ≤ N) :
    ∑ y ∈ Finset.Ioc M N, Q y * ((if y < N then s else 1) * ∑ a ∈ Finset.Ioc M y, h a) = ∑ y ∈ Finset.Ioc M N, Q y * h y := by
  have ins : ∀ N, M ≤ N → ∀ F : ℤ → R, ∑ y ∈ Finset.Ioc M (N+1), F y = ∑ y ∈ Finset.Ioc M N, F y + F (N+1) := by
    intro N hN F
    have : Finset.Ioc M (N+1) = insert (N+1) (Finset.Ioc M N) := by
      ext y; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]
  have key : ∀ N, M ≤ N → ∑ y ∈ Finset.Ioc M N, Q y * (s * ∑ a ∈ Finset.Ioc M y, h a) + q * Q N * ∑ a ∈ Finset.Ioc M N, h a
      = ∑ y ∈ Finset.Ioc M N, Q y * h y := by
    intro N hN
    induction N, hN using Int.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [ins N hN, ins N hN, ins N hN, ← ih]
      rcases eq_or_lt_of_le hN with e | e
      · subst e
        simp
        linear_combination (Q (M+1) * h (M+1)) * hqs
      · rw [hQ N e]
        linear_combination (q * Q N * (∑ a ∈ Finset.Ioc M N, h a + h (N+1))) * hqs
  rw [← key N hN]
  have e1 : ∀ y ∈ Finset.Ioc M N, Q y * ((if y < N then s else 1) * ∑ a ∈ Finset.Ioc M y, h a) =
      Q y * (s * ∑ a ∈ Finset.Ioc M y, h a) + (if y = N then q * Q y * ∑ a ∈ Finset.Ioc M y, h a else 0) := by
    intro y hy
    rw [Finset.mem_Ioc] at hy
    by_cases e : y = N
    · subst e; simp only [lt_irrefl, if_false, if_true]
      linear_combination -(Q y * ∑ a ∈ Finset.Ioc M y, h a) * hqs
    · rw [if_pos (by omega), if_neg e, add_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  split_ifs with h1
  · rfl
  · have : M = N := by rw [Finset.mem_Ioc] at h1; omega
    subst this; simp

lemma dual1 {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (h V h' V' : ℤ → R) (M' M N : ℤ) (hM : M' ≤ M)
    (hV : ∀ z, V z = h z + q * V (z+1)) (hV0 : ∀ z, N < z → V z = 0)
    (hV' : ∀ z, V' z = h' z + q * V' (z+1)) (hV0' : ∀ z, N < z → V' z = 0)
    (hh' : ∀ z, M ≤ z → z ≤ N → h' z = (if z < N then s else 1) * ∑ a ∈ Finset.Icc M' z, h a) :
    ∀ z, M ≤ z → z ≤ N → V' z = ∑ a ∈ Finset.Icc M' z, (if M' < a then s else 1) * V a := by
  have ins : ∀ N, M' ≤ N → ∀ F : ℤ → R, ∑ y ∈ Finset.Icc M' (N+1), F y = ∑ y ∈ Finset.Icc M' N, F y + F (N+1) := by
    intro N hN F
    have : Finset.Icc M' (N+1) = insert (N+1) (Finset.Icc M' N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]
  have key : ∀ z, M' ≤ z → ∑ a ∈ Finset.Icc M' z, (if M' < a then s else 1) * V a = ∑ a ∈ Finset.Icc M' z, h a + q * V (z+1) := by
    intro z hz
    induction z, hz using Int.le_induction with
    | base => simp [← hV]
    | succ z hz ih =>
      rw [ins z hz, ins z hz, ih, if_pos (by omega)]
      have := hV (z+1)
      linear_combination this + V (z+1) * hqs
  have down : ∀ k : ℕ, ∀ z, M ≤ z → z ≤ N → N - z = k → V' z = ∑ a ∈ Finset.Icc M' z, (if M' < a then s else 1) * V a := by
    intro k
    induction k with
    | zero =>
      intro z h1 h2 h3
      have : z = N := by push_cast at h3; omega
      subst this
      rw [key z (by omega), hV', hh' z h1 h2, hV0' _ (by omega), hV0 _ (by omega)]
      simp
    | succ k ih =>
      intro z h1 h2 h3
      push_cast at h3
      have h4 := ih (z+1) (by omega) (by omega) (by omega)
      rw [ins z (by omega), key z (by omega), if_pos (by omega)] at h4
      rw [key z (by omega), hV', hh' z h1 h2, h4, if_pos (by omega)]
      linear_combination (∑ a ∈ Finset.Icc M' z, h a + q * V (z+1)) * hqs
  intro z h1 h2
  exact down (N-z).toNat z h1 h2 (by omega)

lemma sum_supp2 {R : Type*} [CommRing R] (B C : Finset ℤ) (F : ℤ → R) (h : ∀ a, F a ≠ 0 → a ∈ B ∧ a ∈ C) : ∑ a ∈ B, F a = ∑ a ∈ C, F a := by
  classical
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := C)]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h2⟩; exact ⟨(h a h2).2, h2⟩
  · rintro ⟨_, h2⟩; exact ⟨(h a h2).1, h2⟩

noncomputable def HH {R : Type*} [CommRing R] (B : Finset ℤ) (s : R) (m n : ℤ → ℤ) (j : ℤ) : ℕ → ℤ → R :=
  Hs B (fun y => if m j < y then tf s y (n j) else 0)
    (fun e a y => if a ≤ y ∧ m (j-(e+1:ℕ)) < a then tf s y (n (j-(e+1:ℕ))) else 0)

lemma HH_supp {R : Type*} [CommRing R] (B : Finset ℤ) (s : R) (m n : ℤ → ℤ) (j : ℤ) (k : ℕ) : ∀ y, HH B s m n j k y ≠ 0 →
    m j < y ∧ m (j-k) < y ∧ y ≤ n (j-k) ∧ ∀ e : ℕ, e ≤ k → m (j-e) < n (j-e) := by
  induction k with
  | zero =>
    intro y h
    have h' : (if m j < y then tf s y (n j) else 0) ≠ 0 := h
    split_ifs at h' with h1
    · have h2 := tf_le h'
      refine ⟨h1, by simpa using h1, by simpa using h2, ?_⟩
      intro e he
      have : e = 0 := by omega
      subst this; simp; omega
    · exact absurd rfl h'
  | succ k ih =>
    intro y h
    have h' : ∑ a ∈ B, HH B s m n j k a * (if a ≤ y ∧ m (j-(k+1:ℕ)) < a then tf s y (n (j-(k+1:ℕ))) else 0) ≠ 0 := h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨i1, i2, i3, i4⟩ := ih a (left_ne_zero_of_mul ha)
    have h2 := right_ne_zero_of_mul ha
    split_ifs at h2 with h3
    · have h4 := tf_le h2
      refine ⟨by omega, by omega, h4, ?_⟩
      intro e he
      rcases Nat.lt_or_ge k e with h5 | h5
      · have : e = k+1 := by omega
        subst this; omega
      · exact i4 e h5
    · exact absurd rfl h2

lemma tf_of_le {R : Type*} [CommRing R] (s : R) {u v : ℤ} (h : u ≤ v) : tf s u v = if u < v then s else 1 := by
  rw [tf]; split_ifs <;> first | rfl | omega

lemma HH_val {R : Type*} [CommRing R] (B : Finset ℤ) (s : R) (m n : ℤ → ℤ) (j : ℤ) (k : ℕ)
    (hB : ∀ v, m (j-k) < v → v ≤ n (j-k) → v ∈ B) (y : ℤ) (h2 : y ≤ n (j-(k+1:ℕ))) :
    HH B s m n j (k+1) y = (if y < n (j-(k+1:ℕ)) then s else 1) * ∑ a ∈ Finset.Ioc (m (j-(k+1:ℕ))) y, HH B s m n j k a := by
  show ∑ a ∈ B, HH B s m n j k a * (if a ≤ y ∧ m (j-(k+1:ℕ)) < a then tf s y (n (j-(k+1:ℕ))) else 0) = _
  rw [sum_supp2 B (Finset.Ioc (m (j-(k+1:ℕ))) y), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ioc] at ha
    rw [if_pos ⟨ha.2, ha.1⟩, tf_of_le s h2, mul_comm]
  · intro a ha
    obtain ⟨_, i2, i3, _⟩ := HH_supp B s m n j k a (left_ne_zero_of_mul ha)
    refine ⟨hB a i2 i3, ?_⟩
    have h2 := right_ne_zero_of_mul ha
    split_ifs at h2 with h3
    · rw [Finset.mem_Ioc]; exact ⟨h3.2, h3.1⟩
    · exact absurd rfl h2

lemma Q_succ {R : Type*} [CommRing R] (q : R) (c y : ℤ) (h : c < y) : q^(y+1-c-1).toNat = q * q^(y-c-1).toNat := by
  have : (y+1-c-1).toNat = (y-c-1).toNat + 1 := by omega
  rw [this, pow_succ']

lemma HH_step {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (B : Finset ℤ) (m n : ℤ → ℤ) (hm : Antitone m) (hn : Antitone n)
    (hmn : ∀ i, m i ≤ n i) (j : ℤ) (k : ℕ)
    (hB : ∀ e : ℕ, e ≤ k+1 → ∀ v, m (j-e) < v → v ≤ n (j-e) → v ∈ B) :
    ∑ y ∈ B, q^(y - m j - 1).toNat * HH B s m n j (k+1) y =
    ∑ y ∈ B, if m (j-(k+1:ℕ)) < y then q^(y - m j - 1).toNat * HH B s m n j k y else 0 := by
  have hjm : m j ≤ m (j-(k+1:ℕ)) := hm (by omega)
  have hnn : n (j-k) ≤ n (j-(k+1:ℕ)) := hn (by push_cast; linarith)
  rw [sum_supp2 B (Finset.Ioc (m (j-(k+1:ℕ))) (n (j-(k+1:ℕ)))), sum_supp2 B (Finset.Ioc (m (j-(k+1:ℕ))) (n (j-(k+1:ℕ)))) (fun y => if m (j-(k+1:ℕ)) < y then q^(y - m j - 1).toNat * HH B s m n j k y else 0)]
  · rw [Finset.sum_congr rfl (g := fun y => q^(y - m j - 1).toNat * ((if y < n (j-(k+1:ℕ)) then s else 1) * ∑ a ∈ Finset.Ioc (m (j-(k+1:ℕ))) y, HH B s m n j k a))]
    · rw [abel1 q s hqs (HH B s m n j k) (fun y => q^(y - m j - 1).toNat) _ (fun y hy => Q_succ q _ y (by omega)) _ (hmn _)]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_Ioc] at hy
      rw [if_pos hy.1]
    · intro y hy
      rw [Finset.mem_Ioc] at hy
      rw [HH_val B s m n j k (hB k (by omega)) y hy.2]
  · intro y hy
    split_ifs at hy with h1
    · obtain ⟨_, i2, i3, _⟩ := HH_supp B s m n j k y (right_ne_zero_of_mul hy)
      exact ⟨hB k (by omega) y i2 i3, Finset.mem_Ioc.2 ⟨h1, by omega⟩⟩
    · exact absurd rfl hy
  · intro y hy
    obtain ⟨_, i2, i3, _⟩ := HH_supp B s m n j (k+1) y (right_ne_zero_of_mul hy)
    exact ⟨hB (k+1) le_rfl y i2 i3, Finset.mem_Ioc.2 ⟨i2, i3⟩⟩

lemma geo {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (M N : ℤ) (h : M < N) :
    ∑ y ∈ Finset.Ioc M N, q^(y-M-1).toNat * (if y < N then s else 1) = 1 := by
  have := abel1 q s hqs (fun a => if a = M+1 then 1 else 0) (fun y => q^(y-M-1).toNat) M (fun y hy => Q_succ q _ y hy) N h.le
  have e1 : ∀ y ∈ Finset.Ioc M N, q^(y-M-1).toNat * (if y < N then s else 1) =
     q^(y-M-1).toNat * ((if y < N then s else 1) * ∑ a ∈ Finset.Ioc M y, (if a = M+1 then 1 else 0)) := by
    intro y hy
    rw [Finset.mem_Ioc] at hy
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ioc.2 ⟨by omega, by omega⟩), mul_one]
  rw [Finset.sum_congr rfl e1, this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)]
  simp

lemma HH_base {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (B : Finset ℤ) (m n : ℤ → ℤ) (j : ℤ)
    (hB : ∀ v, m j < v → v ≤ n j → v ∈ B) :
    ∑ y ∈ B, q^(y - m j - 1).toNat * HH B s m n j 0 y = if m j < n j then 1 else 0 := by
  rw [sum_supp2 B (Finset.Ioc (m j) (n j))]
  · split_ifs with h
    · rw [← geo q s hqs _ _ h]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_Ioc] at hy
      show _ * (if m j < y then tf s y (n j) else 0) = _
      rw [if_pos hy.1, tf_of_le s hy.2]
    · rw [Finset.Ioc_eq_empty h, Finset.sum_empty]
  · intro y hy
    obtain ⟨i1, _, i3, _⟩ := HH_supp B s m n j 0 y (right_ne_zero_of_mul hy)
    simp only [Nat.cast_zero, sub_zero] at i3
    exact ⟨hB y i1 i3, Finset.mem_Ioc.2 ⟨i1, i3⟩⟩

def Vf {R : Type*} [CommRing R] (q : R) (B : Finset ℤ) (h : ℤ → R) (z : ℤ) : R := ∑ w ∈ B, if z ≤ w then q^(w-z).toNat * h w else 0

lemma Vf_rec {R : Type*} [CommRing R] (q : R) (B : Finset ℤ) (h : ℤ → R) (hh : ∀ z, h z ≠ 0 → z ∈ B) (z : ℤ) :
    Vf q B h z = h z + q * Vf q B h (z+1) := by
  have e1 : h z = ∑ w ∈ B, if w = z then h w else 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs with h1
    · rfl
    · by_contra h2; exact h1 (hh z h2)
  rw [e1, Vf, Vf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases lt_trichotomy w z with h1 | h1 | h1
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · subst h1; simp
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    have : (w-z).toNat = (w-(z+1)).toNat + 1 := by omega
    rw [this, pow_succ']; ring

lemma Vf_zero {R : Type*} [CommRing R] (q : R) (B : Finset ℤ) (h : ℤ → R) (N : ℤ) (hh : ∀ z, h z ≠ 0 → z ≤ N) (z : ℤ) (hz : N < z) :
    Vf q B h z = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with h1
  · have : h w = 0 := by by_contra h2; have := hh w h2; omega
    rw [this, mul_zero]
  · rfl

noncomputable def HR {R : Type*} [CommRing R] (B : Finset ℤ) (s : R) (m n : ℤ → ℤ) (j : ℤ) : ℕ → ℤ → R :=
  Hs B (fun y => tf s (m (j-1)+1) y * tf 1 y (n j))
    (fun e a y => if a ≤ y then tf s (m (j-(e+1:ℕ)-1)+1) y * tf 1 y (n (j-(e+1:ℕ))) else 0)

lemma tf_mul {R : Type*} [CommRing R] (s : R) (u y v : ℤ) : tf s u y * tf 1 y v = if u ≤ y ∧ y ≤ v then (if u < y then s else 1) else 0 := by
  simp only [tf]
  split_ifs <;> first | omega | simp

lemma HR_eq {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (B : Finset ℤ) (m n : ℤ → ℤ) (hm : Antitone m) (hn : Antitone n)
    (j : ℤ) (k : ℕ)
    (hB : ∀ e : ℕ, e ≤ k → ∀ v, m (j-e) < v → v ≤ n (j-e) → v ∈ B) : ∀ z,
    HR B s m n j k z = if m (j-k-1)+1 ≤ z ∧ z ≤ n (j-k) then (if m (j-k-1)+1 < z then s else 1) * Vf q B (HH B s m n j k) z else 0 := by
  induction k with
  | zero =>
    intro z
    show tf s (m (j-1)+1) z * tf 1 z (n j) = _
    rw [tf_mul]
    simp only [Nat.cast_zero, sub_zero]
    split_ifs with h h2
    all_goals try rfl
    all_goals
      have hB0 := hB 0 le_rfl
      simp only [Nat.cast_zero, sub_zero] at hB0
      have hjm : m j ≤ m (j-1) := hm (by omega)
      have : Vf q B (HH B s m n j 0) z = 1 := by
        rw [← geo q s hqs (z-1) (n j) (by omega), Vf, sum_supp2 B (Finset.Ioc (z-1) (n j))]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.mem_Ioc] at hy
          rw [if_pos (by omega)]
          show _ * (if m j < y then tf s y (n j) else 0) = _
          rw [if_pos (by omega), tf_of_le s hy.2]
          congr 2; omega
        · intro y hy
          split_ifs at hy with h3
          · obtain ⟨i1, _, i3, _⟩ := HH_supp B s m n j 0 y (right_ne_zero_of_mul hy)
            simp only [Nat.cast_zero, sub_zero] at i3
            exact ⟨hB0 y i1 i3, Finset.mem_Ioc.2 ⟨by omega, i3⟩⟩
          · exact absurd rfl hy
      rw [this, mul_one]
  | succ k ih =>
    intro z
    have ih := ih (fun e he => hB e (by omega))
    have ec : j - ((k+1:ℕ):ℤ) = j - k - 1 := by push_cast; ring
    have hMM : m (j-k-1) ≤ m (j-(k+1:ℕ)-1) := hm (by omega)
    have hmk : m (j-k) ≤ m (j-k-1) := hm (by omega)
    have hNN : n (j-k) ≤ n (j-(k+1:ℕ)) := hn (by omega)
    show ∑ a ∈ B, HR B s m n j k a * (if a ≤ z then tf s (m (j-(k+1:ℕ)-1)+1) z * tf 1 z (n (j-(k+1:ℕ))) else 0) = _
    rw [tf_mul]
    by_cases hz : m (j-(k+1:ℕ)-1)+1 ≤ z ∧ z ≤ n (j-(k+1:ℕ))
    · rw [if_pos hz, if_pos hz]
      have hBk := hB k (by omega)
      have hs1 := HH_supp B s m n j k
      have hs2 := HH_supp B s m n j (k+1)
      have hd := dual1 q s hqs (HH B s m n j k) (Vf q B (HH B s m n j k)) (HH B s m n j (k+1)) (Vf q B (HH B s m n j (k+1)))
        (m (j-k-1)+1) (m (j-(k+1:ℕ)-1)+1) (n (j-(k+1:ℕ))) (by omega)
        (Vf_rec q B _ (fun z hz => hBk z (hs1 z hz).2.1 (hs1 z hz).2.2.1))
        (Vf_zero q B _ _ (fun z hz => (hs1 z hz).2.2.1.trans hNN))
        (Vf_rec q B _ (fun z hz => hB (k+1) le_rfl z (hs2 z hz).2.1 (hs2 z hz).2.2.1))
        (Vf_zero q B _ _ (fun z hz => (hs2 z hz).2.2.1))
        (by
          intro z h1 h2
          rw [HH_val B s m n j k hBk z h2, ec]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega)
        z hz.1 hz.2
      rw [hd, Finset.mul_sum, sum_supp2 B (Finset.Icc (m (j-k-1)+1) z)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Icc] at ha
        rw [if_pos ha.2, ih a]
        by_cases h3 : a ≤ n (j-k)
        · rw [if_pos ⟨ha.1, h3⟩, mul_comm]
        · rw [if_neg (by tauto), Vf_zero q B _ _ (fun z hz => (hs1 z hz).2.2.1) a (by omega)]; simp
      · intro a ha
        have h1 := left_ne_zero_of_mul ha
        have h2 := right_ne_zero_of_mul ha
        rw [ih a] at h1
        split_ifs at h1 with h3 <;> first | exact absurd rfl h1 | skip
        all_goals
          have h4 : a ≤ z := by by_contra h4; exact h2 (if_neg h4)
          exact ⟨hBk a (by omega) h3.2, Finset.mem_Icc.2 ⟨h3.1, h4⟩⟩
    · rw [if_neg hz, if_neg hz]; simp

lemma tele {R : Type*} [CommRing R] (q s : R) (hqs : q + s = 1) (B : Finset ℤ) (m n : ℤ → ℤ) (hm : Antitone m) (hn : Antitone n)
    (hmn : ∀ i, m i ≤ n i) (j : ℤ) (K : ℕ)
    (hB : ∀ e : ℕ, e ≤ K → ∀ v, m (j-e) < v → v ≤ n (j-e) → v ∈ B) :
    ∑ k ∈ Finset.range K, (∑ y ∈ B, if y ≤ m (j-(k+1:ℕ)) then q^(y - m j - 1).toNat * HH B s m n j k y else 0)
      + ∑ y ∈ B, q^(y - m j - 1).toNat * HH B s m n j K y = if m j < n j then 1 else 0 := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero, zero_add]
    exact HH_base q s hqs B m n j (by simpa using hB 0 le_rfl)
  | succ K ih =>
    rw [← ih (fun e he => hB e (by omega)), Finset.sum_range_succ, HH_step q s hqs B m n hm hn hmn j K hB, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ≤ m (j-(K+1:ℕ))
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]

noncomputable def KK {R : Type*} [CommRing R] (l : ℕ) (q s : R) (j : ℤ) (k : ℕ) (m x : ℤ → ℤ) : R := by
  classical exact
  if (∀ r : ℤ, (k:ℤ) < (j-r) % l → x r = m r) then
    (if m j < x j ∧ (∀ e : ℕ, e < k → m (j-(e+1:ℕ)) < x (j-e)) ∧ x (j-k) ≤ m (j-(k+1:ℕ)) then q^(x (j-k) - m j - 1).toNat * s^k else 0) else 0

noncomputable def JJ {R : Type*} [CommRing R] (K : ℕ) (q s : R) (d j : ℤ) (m x : ℤ → ℤ) : R :=
  if x (j-K) = m (j-(K+1:ℕ)) + 1 then q^d.toNat * s^K * tw (K+1) s (fun i => m (i-1) + 1) x else 0

lemma memB {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} (ha : St l d a) (hb : St l d b) (j : ℤ) (K k : ℕ) (hk : k ≤ K) :
    ∀ e : ℕ, e ≤ k → ∀ v, a (j-e) ≤ v → v ≤ b (j-e) → v ∈ Finset.Icc (a j) (b (j-K)) := by
  intro e he v h1 h2
  have h3 := ha.1 (show j - (e:ℤ) ≤ j by omega)
  have h4 := hb.1 (show j - (K:ℤ) ≤ j - e by omega)
  rw [Finset.mem_Icc]; omega

lemma Kside {R : Type*} [CommRing R] {K : ℕ} {d : ℤ} {a b : ℤ → ℤ} (ha : St (K+1) d a) (hb : St (K+1) d b)
    [Fintype (PP (K+1) d a b)] (m n : PP (K+1) d a b) (q s : R) (j : ℤ) (k : ℕ) (hk : k ≤ K) :
    ∑ x : PP (K+1) d a b, KK (K+1) q s j k m.1 x.1 * tw (K+1) s x.1 n.1 =
      (∏ e ∈ Finset.range K, tf s (m.1 (j-(e+1:ℕ))) (n.1 (j-(e+1:ℕ)))) *
      ∑ y ∈ Finset.Icc (a j) (b (j-K)), if y ≤ m.1 (j-(k+1:ℕ)) then q^(y - m.1 j - 1).toNat * HH (Finset.Icc (a j) (b (j-K))) s m.1 n.1 j k y else 0 := by
  classical
  have hm := m.2.1
  obtain ⟨B, hBd⟩ : ∃ B, B = Finset.Icc (a j) (b (j-K)) := ⟨_, rfl⟩
  have hB := memB ha hb j K k hk
  rw [← hBd] at hB ⊢
  obtain ⟨P, hP⟩ : ∃ P : R, P = ∏ e ∈ Finset.Ico (k+1) (K+1), tf s (m.1 (j-(e:ℕ))) (n.1 (j-(e:ℕ))) := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℤ → R, f0 = (fun y => if m.1 j < y then tf s y (n.1 j) else 0) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ → ℤ → R, f = (fun e a y => if a ≤ y ∧ m.1 (j-(e+1:ℕ)) < a then tf s y (n.1 (j-(e+1:ℕ))) else 0) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ → R, g = (fun y => if y ≤ m.1 (j-(k+1:ℕ)) then q^(y - m.1 j - 1).toNat * s^k * P else 0) := ⟨_, rfl⟩
  have hHH : ∀ y, HH B s m.1 n.1 j k y = Hs B f0 f k y := by intro y; rw [hf0, hf]; rfl
  have hsum := Hs_sum B f0 f k g
  have hbr := bridge (R := R) (Nat.succ_pos K) a b m.1 ha hb hm j k (by omega) B hB
    (fun y => f0 (y 0) * (∏ e : Fin k, f (e:ℕ) (y e.castSucc) (y e.succ)) * g (y (Fin.last k)))
    (by
      intro y hy
      have h1 := left_ne_zero_of_mul hy
      have h2 := left_ne_zero_of_mul h1
      have h3 := right_ne_zero_of_mul h1
      have h4 := right_ne_zero_of_mul hy
      have h5 : m.1 j < y 0 ∧ y 0 ≤ n.1 j := by
        rw [hf0] at h2
        by_cases h : m.1 j < y 0
        · simp only [if_pos h] at h2; exact ⟨h, tf_le h2⟩
        · simp only [if_neg h] at h2; exact absurd rfl h2
      have h6 : y (Fin.last k) ≤ m.1 (j-(k+1:ℕ)) := by
        by_contra h; apply h4; rw [hg]; simp only [if_neg h]
      have h7 : ∀ e : Fin k, (y e.castSucc ≤ y e.succ ∧ m.1 (j-((e:ℕ)+1:ℕ)) < y e.castSucc) ∧ y e.succ ≤ n.1 (j-((e:ℕ)+1:ℕ)) := by
        intro e
        have := fun h0 => h3 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
        rw [hf] at this
        by_cases h : y e.castSucc ≤ y e.succ ∧ m.1 (j-((e:ℕ)+1:ℕ)) < y e.castSucc
        · simp only [if_pos h] at this; exact ⟨h, tf_le this⟩
        · simp only [if_neg h] at this; exact absurd trivial this
      refine ⟨?_, fun e => (h7 e).1.1, ?_, ?_⟩
      · intro e
        refine Fin.cases ?_ (fun e => ?_) e
        · have := m.2.2.1 j; have := n.2.2.2 j
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; omega
        · have := m.2.2.1 (j-((e:ℕ)+1:ℕ)); have := n.2.2.2 (j-((e:ℕ)+1:ℕ)); have := h7 e
          simp only [Fin.val_succ]; omega
      · intro h
        have : k = K := by omega
        subst this
        have q4 := hm.2 (j - (k+1:ℕ))
        rw [sub_add_cancel] at q4
        omega
      · intro _
        have q3 := hm.1 (show j ≤ j+1 by omega)
        have e1 : j - (k:ℤ) - 1 = j - (k+1:ℕ) := by push_cast; ring
        rw [e1]; omega)
    (fun _ i => ⟨m.2.2.1 i, m.2.2.2 i⟩)
  rw [hsum] at hbr
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hbr) ?_
  · rw [KK]
    by_cases hx : ∀ r : ℤ, (k:ℤ) < (j-r) % (K+1:ℕ) → x.1 r = m.1 r
    · rw [if_pos hx, if_pos hx, tw_win x.2.1 n.2.1 s j, ← Finset.prod_range_mul_prod_Ico _ (show k+1 ≤ K+1 by omega)]
      have hPx : ∏ e ∈ Finset.Ico (k+1) (K+1), tf s (x.1 (j-(e:ℕ))) (n.1 (j-(e:ℕ))) = P := by
        rw [hP]
        refine Finset.prod_congr rfl fun e he => ?_
        rw [Finset.mem_Ico] at he
        rw [hx]
        rw [sub_sub_cancel, Int.emod_eq_of_lt (by omega) (by exact_mod_cast he.2)]
        omega
      rw [hPx, Finset.prod_range_succ', ← Fin.prod_univ_eq_prod_range (fun e => tf s (x.1 (j-((e+1:ℕ):ℤ))) (n.1 (j-((e+1:ℕ):ℤ))))]
      by_cases hc : m.1 j < x.1 j ∧ (∀ e : ℕ, e < k → m.1 (j-(e+1:ℕ)) < x.1 (j-e)) ∧ x.1 (j-k) ≤ m.1 (j-(k+1:ℕ))
      · rw [if_pos hc]
        have e1 : ∏ e : Fin k, f (e:ℕ) (x.1 (j-(e.castSucc:ℕ))) (x.1 (j-(e.succ:ℕ))) = ∏ e : Fin k, tf s (x.1 (j-(((e:ℕ)+1:ℕ):ℤ))) (n.1 (j-(((e:ℕ)+1:ℕ):ℤ))) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          rw [hf]
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [if_pos ⟨x.2.1.1 (by omega), hc.2.1 e e.2⟩]
        rw [e1, hf0, hg]
        simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero]
        rw [if_pos hc.1, if_pos hc.2.2]
        ring
      · rw [if_neg hc, zero_mul]
        symm
        by_cases c1 : m.1 j < x.1 j
        · by_cases c2 : ∀ e : ℕ, e < k → m.1 (j-(e+1:ℕ)) < x.1 (j-e)
          · have c3 : ¬ x.1 (j-k) ≤ m.1 (j-(k+1:ℕ)) := fun h => hc ⟨c1, c2, h⟩
            rw [hg]; simp only [Fin.val_last, if_neg c3, mul_zero]
          · push Not at c2
            obtain ⟨e, he, h⟩ := c2
            have : ∏ e : Fin k, f (e:ℕ) (x.1 (j-(e.castSucc:ℕ))) (x.1 (j-(e.succ:ℕ))) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ ⟨e, he⟩)
              rw [hf]; simp only [Fin.val_castSucc]
              rw [if_neg]; intro h2; exact absurd h2.2 (not_lt.2 h)
            rw [this]; simp
        · rw [hf0]; simp only [Fin.val_zero, Nat.cast_zero, sub_zero, if_neg c1, zero_mul]
    · rw [if_neg hx, if_neg hx, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hHH, hg]
    by_cases h0 : HH B s m.1 n.1 j k y = 0
    · rw [h0]; simp
    · obtain ⟨_, _, _, h4⟩ := HH_supp B s m.1 n.1 j k y h0
      have e2 : ∏ e ∈ Finset.range K, tf s (m.1 (j-(e+1:ℕ))) (n.1 (j-(e+1:ℕ))) = s^k * P := by
        have e3 := Finset.prod_Ico_consecutive (fun e : ℕ => tf s (m.1 (j-(e:ℕ))) (n.1 (j-(e:ℕ)))) (show 1 ≤ k+1 by omega) (show k+1 ≤ K+1 by omega)
        have e4 : ∏ e ∈ Finset.Ico 1 (k+1), tf s (m.1 (j-(e:ℕ))) (n.1 (j-(e:ℕ))) = s^k := by
          rw [Finset.prod_congr rfl (g := fun _ => s)]
          · simp
          · intro e he
            rw [Finset.mem_Ico] at he
            rw [tf, if_pos (h4 e (by omega))]
        rw [e4, ← hP] at e3
        rw [e3, Finset.prod_Ico_eq_prod_range]
        simp only [Nat.add_sub_cancel]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Nat.add_comm 1 e]
      rw [e2]
      simp only [mul_ite, mul_zero]
      split_ifs
      · ring
      · rfl

lemma St_sig {l : ℕ} {d : ℤ} {m : ℤ → ℤ} (hm : St l d m) : St l d (fun i => m (i-1) + 1) := by
  constructor
  · intro x y h
    have := hm.1 (show x - 1 ≤ y - 1 by omega)
    simp only; omega
  · intro i
    have := hm.2 (i-1)
    have e : i + (l:ℤ) - 1 = i - 1 + l := by ring
    simp only [e]; omega

lemma Jside {R : Type*} [CommRing R] {K : ℕ} {d : ℤ} {a b : ℤ → ℤ} (ha : St (K+1) d a) (hb : St (K+1) d b)
    [Fintype (PP (K+1) d a b)] (m n : PP (K+1) d a b) (q s : R) (j : ℤ) :
    ∑ x : PP (K+1) d a b, JJ K q s d j m.1 x.1 * tw (K+1) 1 x.1 n.1 =
      ∑ y ∈ Finset.Icc (a j) (b (j-K)), HR (Finset.Icc (a j) (b (j-K))) s m.1 n.1 j K y *
        (if y = m.1 (j-(K+1:ℕ)) + 1 then q^d.toNat * s^K else 0) := by
  classical
  have hm := m.2.1
  have hB := memB ha hb j K K le_rfl
  obtain ⟨B, hBd⟩ : ∃ B, B = Finset.Icc (a j) (b (j-K)) := ⟨_, rfl⟩
  rw [← hBd] at hB ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℤ → R, g = (fun y => if y = m.1 (j-(K+1:ℕ)) + 1 then q^d.toNat * s^K else 0) := ⟨_, rfl⟩
  have hsum := Hs_sum B (fun y => tf s (m.1 (j-1)+1) y * tf 1 y (n.1 j))
    (fun e a y => if a ≤ y then tf s (m.1 (j-(e+1:ℕ)-1)+1) y * tf 1 y (n.1 (j-(e+1:ℕ))) else 0) K g
  have hbr := bridge (R := R) (Nat.succ_pos K) a b m.1 ha hb hm j K (Nat.lt_succ_self K) B hB
    (fun y => (tf s (m.1 (j-1)+1) (y 0) * tf 1 (y 0) (n.1 j)) * (∏ e : Fin K, (if y e.castSucc ≤ y e.succ then tf s (m.1 (j-((e:ℕ)+1:ℕ)-1)+1) (y e.succ) * tf 1 (y e.succ) (n.1 (j-((e:ℕ)+1:ℕ))) else 0)) * g (y (Fin.last K)))
    (by
      intro y hy
      have h1 := left_ne_zero_of_mul hy
      have h2 := left_ne_zero_of_mul h1
      have h3 := right_ne_zero_of_mul h1
      have h4 := right_ne_zero_of_mul hy
      have h5 : m.1 (j-1)+1 ≤ y 0 ∧ y 0 ≤ n.1 j := ⟨tf_le (left_ne_zero_of_mul h2), tf_le (right_ne_zero_of_mul h2)⟩
      have h6 : y (Fin.last K) = m.1 (j-(K+1:ℕ)) + 1 := by
        by_contra h; apply h4; rw [hg]; simp only [if_neg h]
      have h7 : ∀ e : Fin K, y e.castSucc ≤ y e.succ ∧ m.1 (j-((e:ℕ)+1:ℕ)-1)+1 ≤ y e.succ ∧ y e.succ ≤ n.1 (j-((e:ℕ)+1:ℕ)) := by
        intro e
        have := fun h0 => h3 (Finset.prod_eq_zero (Finset.mem_univ e) h0)
        by_cases h : y e.castSucc ≤ y e.succ
        · rw [if_pos h] at this; exact ⟨h, tf_le (left_ne_zero_of_mul this), tf_le (right_ne_zero_of_mul this)⟩
        · rw [if_neg h] at this; exact absurd rfl this
      refine ⟨?_, fun e => (h7 e).1, ?_, fun h => absurd h (lt_irrefl _)⟩
      · intro e
        refine Fin.cases ?_ (fun e => ?_) e
        · have := m.2.2.1 j; have := n.2.2.2 j; have := hm.1 (show j-1 ≤ j by omega)
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; omega
        · have := m.2.2.1 (j-((e:ℕ)+1:ℕ)); have := n.2.2.2 (j-((e:ℕ)+1:ℕ)); have := h7 e
          have := hm.1 (show j-((e:ℕ)+1:ℕ)-1 ≤ j-((e:ℕ)+1:ℕ) by omega)
          simp only [Fin.val_succ]; omega
      · intro _
        have q4 := hm.2 (j - (K+1:ℕ))
        rw [sub_add_cancel] at q4
        have := hm.1 (show j-1 ≤ j by omega)
        omega)
    (fun h => absurd h (lt_irrefl _))
  have hR : ∑ y ∈ B, HR B s m.1 n.1 j K y * (if y = m.1 (j-(K+1:ℕ)) + 1 then q^d.toNat * s^K else 0) = ∑ y ∈ B, HR B s m.1 n.1 j K y * g y := by rw [hg]
  rw [hR]
  refine Eq.trans ?_ hsum
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hbr
  rw [if_pos (by
    intro r hr
    have := Int.emod_lt_of_pos (j-r) (show (0:ℤ) < ((K+1:ℕ):ℤ) by positivity)
    push_cast at this hr; omega)]
  rw [JJ, hg]
  simp only [Fin.val_last]
  by_cases h : x.1 (j-K) = m.1 (j-(K+1:ℕ)) + 1
  · rw [if_pos h, if_pos h, tw_win (St_sig hm) x.2.1 s j, tw_win x.2.1 n.2.1 1 j, mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    rw [Finset.prod_range_succ', mul_comm, ← Fin.prod_univ_eq_prod_range (fun e => tf s (m.1 (j-((e+1:ℕ):ℤ)-1)+1) (x.1 (j-((e+1:ℕ):ℤ))) * tf 1 (x.1 (j-((e+1:ℕ):ℤ))) (n.1 (j-((e+1:ℕ):ℤ))))]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [if_pos]
      · simp
      · apply x.2.1.1; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  · rw [if_neg h, if_neg h]; simp

lemma C1j {R : Type*} [CommRing R] {K : ℕ} {d : ℤ} (hd : 0 < d) {a b : ℤ → ℤ} (ha : St (K+1) d a) (hb : St (K+1) d b)
    [Fintype (PP (K+1) d a b)] (m n : PP (K+1) d a b) (hmn : ∀ i, m.1 i ≤ n.1 i) (q s : R) (hqs : q + s = 1) (j : ℤ) :
    (if m.1 j < n.1 j then ∏ e ∈ Finset.range K, tf s (m.1 (j-(e+1:ℕ))) (n.1 (j-(e+1:ℕ))) else 0) =
    ∑ k ∈ Finset.range (K+1), ∑ x : PP (K+1) d a b, KK (K+1) q s j k m.1 x.1 * tw (K+1) s x.1 n.1
     + ∑ x : PP (K+1) d a b, JJ K q s d j m.1 x.1 * tw (K+1) 1 x.1 n.1 := by
  classical
  rw [Finset.sum_congr rfl (fun k hk => Kside ha hb m n q s j k (by rw [Finset.mem_range] at hk; omega)), Jside ha hb]
  have hm := m.2.1
  have hB := memB ha hb j K K le_rfl
  obtain ⟨B, hBd⟩ : ∃ B, B = Finset.Icc (a j) (b (j-K)) := ⟨_, rfl⟩
  rw [← hBd] at hB ⊢
  have hB' : ∀ e : ℕ, e ≤ K → ∀ v, m.1 (j-e) < v → v ≤ n.1 (j-e) → v ∈ B := by
    intro e he v h1 h2
    exact hB e he v ((m.2.2.1 _).trans h1.le) (h2.trans (n.2.2.2 _))
  have ht := tele q s hqs B m.1 n.1 hm.1 n.2.1.1 hmn j K hB'
  obtain ⟨C, hC⟩ : ∃ C : R, C = ∏ e ∈ Finset.range K, tf s (m.1 (j-(e+1:ℕ))) (n.1 (j-(e+1:ℕ))) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = m.1 (j-(K+1:ℕ)) + 1 := ⟨_, rfl⟩
  have q4 := hm.2 (j - (K+1:ℕ))
  rw [sub_add_cancel] at q4
  have hs1 := HH_supp B s m.1 n.1 j K
  have ec : j - (K:ℤ) - 1 = j - (K+1:ℕ) := by push_cast; ring
  have hmk : m.1 (j-K) ≤ m.1 (j-(K+1:ℕ)) := hm.1 (by omega)
  have hRv : ∑ y ∈ B, HR B s m.1 n.1 j K y * (if y = v then q^d.toNat * s^K else 0) = Vf q B (HH B s m.1 n.1 j K) v * (q^d.toNat * s^K) := by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases h : v ≤ n.1 (j-K)
    · rw [if_pos (hB' K le_rfl v (by omega) h), HR_eq q s hqs B m.1 n.1 hm.1 n.2.1.1 j K hB', ec, ← hv, if_pos ⟨le_rfl, h⟩]
      simp
    · rw [Vf_zero q B _ _ (fun z hz => (hs1 z hz).2.2.1) v (by omega), zero_mul]
      split_ifs
      · rw [HR_eq q s hqs B m.1 n.1 hm.1 n.2.1.1 j K hB', if_neg (by tauto), zero_mul]
      · rfl
  have hCH : ∀ y, C * HH B s m.1 n.1 j K y = s^K * HH B s m.1 n.1 j K y := by
    intro y
    by_cases h0 : HH B s m.1 n.1 j K y = 0
    · rw [h0]; simp
    · have h4 := (hs1 y h0).2.2.2
      congr 1
      rw [hC, Finset.prod_congr rfl (g := fun _ => s)]
      · simp
      · intro e he
        rw [Finset.mem_range] at he
        rw [tf, if_pos (h4 (e+1) (by omega))]
  rw [← hv, hRv, ← hC, ← Finset.mul_sum, Finset.sum_range_succ, mul_add]
  have e1 : (if m.1 j < n.1 j then C else 0) = C * (if m.1 j < n.1 j then 1 else 0) := by simp
  rw [e1, ← ht, mul_add, add_assoc]
  congr 1
  rw [Vf, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ≤ m.1 (j-(K+1:ℕ))
  · rw [if_pos h, if_neg (by omega)]; ring
  · rw [if_neg h, if_pos (by omega)]
    have : (y - m.1 j - 1).toNat = d.toNat + (y-v).toNat := by omega
    rw [this, pow_add]
    linear_combination (q^d.toNat * q^(y-v).toNat) * hCH y

noncomputable def TX {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} : Matrix (PP l d a b) (PP l d a b) (Polynomial ℚ) :=
  fun m n => tw l (1 - Polynomial.X) m.1 n.1
noncomputable def KM {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} : Matrix (PP l d a b) (PP l d a b) (Polynomial ℚ) :=
  fun m x => ∑ i ∈ Finset.range l, ∑ k ∈ Finset.range l, KK l Polynomial.X (1 - Polynomial.X) (-(i:ℕ)) k m.1 x.1
noncomputable def JM {K : ℕ} {d : ℤ} {a b : ℤ → ℤ} : Matrix (PP (K+1) d a b) (PP (K+1) d a b) (Polynomial ℚ) :=
  fun m x => ∑ i ∈ Finset.range (K+1), JJ K Polynomial.X (1 - Polynomial.X) d (-(i:ℕ)) m.1 x.1

lemma tw_eval (l : ℕ) (m n : ℤ → ℤ) (x : ℚ) : (tw l (1 - Polynomial.X : Polynomial ℚ) m n).eval x = tw l (1-x) m n := by
  rw [tw, tw, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [tf]
  split_ifs <;> simp

lemma ev_TX {l : ℕ} {d : ℤ} {a b : ℤ → ℤ} [Fintype (PP l d a b)] [DecidableEq (PP l d a b)] (x : ℚ) :
    ev x (TX : Matrix (PP l d a b) (PP l d a b) (Polynomial ℚ)) = TM (1-x) := by
  ext1 m n
  exact tw_eval l m.1 n.1 x

lemma rk_lt {l : ℕ} (hl : 0 < l) {d : ℤ} {m n : ℤ → ℤ} (hm : St l d m) (hn : St l d n) (h : ∀ i, m i ≤ n i) (hne : m ≠ n) :
    ∑ e ∈ Finset.range l, m (-(e:ℕ)) < ∑ e ∈ Finset.range l, n (-(e:ℕ)) := by
  apply Finset.sum_lt_sum (fun e _ => h _)
  by_contra h2
  push Not at h2
  have h3 : tw l (0:ℚ) m n = 1 := by
    apply Finset.prod_eq_one
    intro e he
    have := h2 e he
    have := h (-(e:ℕ))
    rw [tf, if_neg (by omega), if_pos (by omega)]
  rw [tw_zero hl hm hn hne] at h3
  exact zero_ne_one h3

lemma KK_le {l : ℕ} (hl : 0 < l) {d : ℤ} {m x : ℤ → ℤ} (hm : St l d m) (hx : St l d x) {q s : Polynomial ℚ} {j : ℤ} {k : ℕ}
    (h : KK l q s j k m x ≠ 0) : (∀ i, m i ≤ x i) ∧ m ≠ x := by
  classical
  have hl' : (0:ℤ) < l := by exact_mod_cast hl
  rw [KK] at h
  by_cases c1 : ∀ r : ℤ, (k:ℤ) < (j-r) % l → x r = m r
  · rw [if_pos c1] at h
    by_cases c2 : m j < x j ∧ (∀ e : ℕ, e < k → m (j-(e+1:ℕ)) < x (j-e)) ∧ x (j-k) ≤ m (j-(k+1:ℕ))
    · obtain ⟨c2, c3, _⟩ := c2
      refine ⟨?_, fun e => by rw [e] at c2; exact lt_irrefl _ c2⟩
      intro r
      by_cases c4 : (k:ℤ) < (j-r) % l
      · exact (c1 r c4).ge
      · have h1 := Int.emod_nonneg (j-r) hl'.ne'
        have h3 := Int.emod_add_mul_ediv (j-r) l
        obtain ⟨e, he⟩ : ∃ e : ℕ, (e:ℤ) = (j-r) % l := ⟨((j-r)%l).toNat, by omega⟩
        have hr : r = j - e - l*((j-r)/l) := by rw [he]; linarith
        rw [hr, St_per hm, St_per hx]
        have : m (j-e) ≤ x (j-e) := by
          cases e with
          | zero => simpa using c2.le
          | succ e =>
            have h5 := c3 e (by omega)
            have h6 := hx.1 (show j - ((e+1:ℕ):ℤ) ≤ j - e by omega)
            omega
        linarith
    · rw [if_neg c2] at h; exact absurd rfl h
  · rw [if_neg c1] at h; exact absurd rfl h

lemma JJ_le {K : ℕ} {d : ℤ} {m x : ℤ → ℤ} (hm : St (K+1) d m) (hx : St (K+1) d x) {q s : Polynomial ℚ} {j : ℤ}
    (h : JJ K q s d j m x ≠ 0) : (∀ i, m i ≤ x i) ∧ m ≠ x := by
  rw [JJ] at h
  split_ifs at h with h1
  · have h2 := tw_le (Nat.succ_pos K) (St_sig hm) hx (right_ne_zero_of_mul h)
    have h3 : ∀ i, m i < x i := by
      intro i
      have h4 := h2 i
      have h5 := hm.1 (show i - 1 ≤ i by omega)
      omega
    exact ⟨fun i => (h3 i).le, fun e => by have := h3 0; rw [e] at this; exact lt_irrefl _ this⟩
  · exact absurd rfl h

lemma NN_tw (l : ℕ) (m n : ℤ → ℤ) : NN (tw l (1 - Polynomial.X) m n) := by
  intro x h0 h1
  rw [tw, map_prod]
  refine Finset.prod_nonneg fun e _ => ?_
  rw [tf]; split_ifs
  · exact NN_s x h0 h1
  · simp
  · simp

lemma dT {K : ℕ} {d : ℤ} {m n : ℤ → ℤ} (hm : St (K+1) d m) (hn : St (K+1) d n) :
    -(Polynomial.derivative (tw (K+1) (1 - Polynomial.X : Polynomial ℚ) m n)) =
    ∑ i ∈ Finset.range (K+1), if m (-(i:ℕ)) < n (-(i:ℕ)) then ∏ e ∈ Finset.range K, tf (1 - Polynomial.X : Polynomial ℚ) (m (-(i:ℕ)-(e+1:ℕ))) (n (-(i:ℕ)-(e+1:ℕ))) else 0 := by
  classical
  have h0 := tw_win hm hn (1 - Polynomial.X : Polynomial ℚ)
  conv_lhs => rw [tw, Polynomial.derivative_prod_finset]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with h
  · have hs : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h1
      have := congrArg (Polynomial.eval 0) h1
      simp at this
    have h1 := h0 (-(i:ℕ))
    rw [Finset.prod_range_succ', tw, ← Finset.mul_prod_erase _ _ hi] at h1
    have ht : tf (1 - Polynomial.X : Polynomial ℚ) (m (-(i:ℕ))) (n (-(i:ℕ))) = 1 - Polynomial.X := by rw [tf, if_pos h]
    simp only [Nat.cast_zero, sub_zero] at h1
    rw [ht, mul_comm] at h1
    have h2 := mul_right_cancel₀ hs h1
    rw [h2, ht]; simp
  · rw [tf, if_neg h]
    split_ifs <;> simp

lemma states_main {K : ℕ} {d : ℤ} (hd : 0 < d) {a b : ℤ → ℤ} (ha : St (K+1) d a) (hb : St (K+1) d b)
    [Fintype (PP (K+1) d a b)] [DecidableEq (PP (K+1) d a b)] (m n : PP (K+1) d a b) :
    ∃ p : Polynomial ℚ, (∀ t : ℕ, p.eval (t:ℚ) = ((TM 1 : Matrix (PP (K+1) d a b) (PP (K+1) d a b) ℚ)^t) m n) ∧ ∀ k, 0 ≤ p.coeff k := by
  classical
  have h0 : ev 0 (TX : Matrix (PP (K+1) d a b) (PP (K+1) d a b) (Polynomial ℚ)) = TM 1 := by rw [ev_TX, sub_zero]
  have hKle : ∀ m n : PP (K+1) d a b, (KM : Matrix (PP (K+1) d a b) (PP (K+1) d a b) (Polynomial ℚ)) m n ≠ 0 → (∀ i, m.1 i ≤ n.1 i) ∧ m.1 ≠ n.1 := by
    intro m n h
    obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact KK_le (Nat.succ_pos K) m.2.1 n.2.1 h
  have hJle : ∀ m n : PP (K+1) d a b, (JM : Matrix (PP (K+1) d a b) (PP (K+1) d a b) (Polynomial ℚ)) m n ≠ 0 → (∀ i, m.1 i ≤ n.1 i) ∧ m.1 ≠ n.1 := by
    intro m n h
    obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact JJ_le m.2.1 n.2.1 h
  have := PA (P := PP (K+1) d a b) (fun m => ∑ e ∈ Finset.range (K+1), m.1 (-(e:ℕ))) TX KM JM ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m n
  · rw [h0] at this; exact this
  · intro m n h
    by_cases e : m = n
    · subst e
      exact absurd (by rw [Matrix.sub_apply, Matrix.one_apply_eq]; exact sub_eq_zero.2 (tw_self _ _ _).symm) h
    · rw [Matrix.sub_apply, Matrix.one_apply_ne e, zero_sub, neg_ne_zero] at h
      exact rk_lt (Nat.succ_pos K) m.2.1 n.2.1 (tw_le (Nat.succ_pos K) m.2.1 n.2.1 h) (fun h => e (Subtype.ext h))
  · rw [ev_TX, sub_self]
    ext1 m n
    by_cases h : m = n
    · subst h; rw [Matrix.one_apply_eq]; exact tw_self _ _ _
    · rw [Matrix.one_apply_ne h]; exact tw_zero (Nat.succ_pos K) m.2.1 n.2.1 (fun e => h (Subtype.ext e))
  · intro x y
    rw [ev_TX, ev_TX]; exact TM_comm hd ha hb _ _
  · rw [h0]
    ext1 m n
    rw [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hz : ∀ x : PP (K+1) d a b, (mC (TM 1 : Matrix (PP (K+1) d a b) (PP (K+1) d a b) ℚ)) x n = tw (K+1) (1 : Polynomial ℚ) x.1 n.1 := by
      intro x
      show Polynomial.C (tw (K+1) (1:ℚ) x.1 n.1) = _
      rw [tw_one (Nat.succ_pos K) x.2.1 n.2.1, tw_one (Nat.succ_pos K) x.2.1 n.2.1]
      split_ifs <;> simp
    simp only [hz]
    have hmd : md (TX : Matrix (PP (K+1) d a b) (PP (K+1) d a b) (Polynomial ℚ)) m n = Polynomial.derivative (tw (K+1) (1 - Polynomial.X : Polynomial ℚ) m.1 n.1) := rfl
    rw [hmd]
    by_cases hmn : ∀ i, m.1 i ≤ n.1 i
    · rw [dT m.2.1 n.2.1, Finset.sum_congr rfl (fun i _ => C1j hd ha hb m n hmn Polynomial.X (1 - Polynomial.X) (by ring) (-(i:ℕ)))]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        show _ = (∑ i ∈ Finset.range (K+1), ∑ k ∈ Finset.range (K+1), KK (K+1) Polynomial.X (1 - Polynomial.X) (-(i:ℕ)) k m.1 x.1) * tw (K+1) (1 - Polynomial.X) x.1 n.1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        show _ = (∑ i ∈ Finset.range (K+1), JJ K Polynomial.X (1 - Polynomial.X) d (-(i:ℕ)) m.1 x.1) * tw (K+1) 1 x.1 n.1
        rw [Finset.sum_mul]
    · have e0 : tw (K+1) (1 - Polynomial.X : Polynomial ℚ) m.1 n.1 = 0 := by
        by_contra h; exact hmn (tw_le (Nat.succ_pos K) m.2.1 n.2.1 h)
      rw [e0, map_zero, neg_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro x _
        by_contra h
        have h1 := (hJle m x (left_ne_zero_of_mul h)).1
        have h2 := tw_le (Nat.succ_pos K) x.2.1 n.2.1 (right_ne_zero_of_mul h)
        exact hmn fun i => (h1 i).trans (h2 i)
      · intro x _
        by_contra h
        have h1 := (hKle m x (left_ne_zero_of_mul h)).1
        have h2 := tw_le (Nat.succ_pos K) x.2.1 n.2.1 (right_ne_zero_of_mul h)
        exact hmn fun i => (h1 i).trans (h2 i)
  · intro m n h
    exact rk_lt (Nat.succ_pos K) m.2.1 n.2.1 (hKle m n h).1 (hKle m n h).2
  · intro m n h
    exact rk_lt (Nat.succ_pos K) m.2.1 n.2.1 (hJle m n h).1 (hJle m n h).2
  · intro m n
    refine NN_sum _ _ fun i _ => NN_sum _ _ fun k _ => ?_
    rw [KK]
    split_ifs
    · exact NN_mul (NN_pow NN_X _) (NN_pow NN_s _)
    · exact NN_zero
    · exact NN_zero
  · intro m n
    refine NN_sum _ _ fun i _ => ?_
    rw [JJ]
    split_ifs
    · exact NN_mul (NN_mul (NN_pow NN_X _) (NN_pow NN_s _)) (NN_tw _ _ _)
    · exact NN_zero

def EXt (l : ℕ) (hl : 0 < l) (d : ℤ) (u : Fin l → ℤ) (r : ℤ) : ℤ :=
  u ⟨(r % l).toNat, by
    have h1 := Int.emod_nonneg r (show (l:ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos r (show (0:ℤ) < l by omega)
    omega⟩ - d * (r / l)

lemma EXt_val {l : ℕ} (hl : 0 < l) (d : ℤ) (u : Fin l → ℤ) (i : Fin l) (t : ℤ) : EXt l hl d u ((i:ℕ) + l*t) = u i - d*t := by
  have h1 : (((i:ℕ):ℤ) + l*t) % l = (i:ℕ) := by
    rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (((i:ℕ):ℤ) + l*t) / l = t := by
    rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  simp only [EXt, h1, h2, Int.toNat_natCast]

lemma EXt_val0 {l : ℕ} (hl : 0 < l) (d : ℤ) (u : Fin l → ℤ) (i : Fin l) : EXt l hl d u (i:ℕ) = u i := by
  have := EXt_val hl d u i 0
  simpa using this

lemma row_dec {l : ℕ} (hl : 0 < l) (r : ℤ) : ∃ i : Fin l, ∃ t : ℤ, r = (i:ℕ) + l*t := by
  have h1 := Int.emod_nonneg r (show (l:ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos r (show (0:ℤ) < l by omega)
  have h3 := Int.emod_add_mul_ediv r l
  refine ⟨⟨(r % l).toNat, by omega⟩, r / l, ?_⟩
  simp only [Int.toNat_of_nonneg h1]; linarith

lemma EXt_St {l : ℕ} (hl : 0 < l) (d : ℤ) (u : Fin l → ℤ) (h1 : ∀ i i' : Fin l, i'.val = i.val+1 → u i' ≤ u i)
    (h2 : ∀ i i' : Fin l, i.val = 0 → i'.val + 1 = l → u i ≤ u i' + d) : St l d (EXt l hl d u) := by
  constructor
  · apply antitone_int_of_succ_le
    intro r
    obtain ⟨i, t, rfl⟩ := row_dec hl r
    rw [EXt_val]
    by_cases h : i.val + 1 < l
    · have e : ((i:ℕ):ℤ) + l*t + 1 = ((⟨i.val+1, h⟩ : Fin l) : ℕ) + l*t := by push_cast; ring
      rw [e, EXt_val]
      have := h1 i ⟨i.val+1, h⟩ rfl
      linarith
    · have h3 : i.val + 1 = l := by omega
      have h4 : ((i:ℕ):ℤ) + 1 = l := by exact_mod_cast h3
      have e : ((i:ℕ):ℤ) + l*t + 1 = ((⟨0, hl⟩ : Fin l) : ℕ) + l*(t+1) := by push_cast; linarith
      rw [e, EXt_val]
      have := h2 ⟨0, hl⟩ i rfl h3
      linarith
  · intro r
    obtain ⟨i, t, rfl⟩ := row_dec hl r
    have e : ((i:ℕ):ℤ) + l*t + l = (i:ℕ) + l*(t+1) := by ring
    rw [e, EXt_val, EXt_val]; ring

lemma mkCell (S : Shape) (i : Fin S.rows) (c : ℕ) (h1 : S.inner i < c) (h2 : c ≤ S.outer i) :
    ∃ u : Cell S, u.val.1 = i ∧ u.val.2.val = c := by
  have h3 : S.outer i ≤ columnBound S := Finset.le_sup (f := S.outer) (Finset.mem_univ i)
  exact ⟨⟨(i, ⟨c, by omega⟩), h1, h2⟩, rfl, rfl⟩

lemma cell_ext (S : Shape) (u v : Cell S) (h1 : u.val.1 = v.val.1) (h2 : u.val.2.val = v.val.2.val) : u = v :=
  Subtype.ext (Prod.ext h1 (Fin.ext h2))

def aS (S : Shape) (hl : 0 < S.rows) : ℤ → ℤ := EXt S.rows hl S.shift (fun i => (S.inner i : ℤ))
def bS (S : Shape) (hl : 0 < S.rows) : ℤ → ℤ := EXt S.rows hl S.shift (fun i => (S.outer i : ℤ))

lemma aS_St (S : Shape) (hS : Standard S) (hl : 0 < S.rows) : St S.rows S.shift (aS S hl) := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4⟩ := hS
  apply EXt_St hl
  · intro i i' h
    exact_mod_cast h2 (show i ≤ i' by rw [Fin.le_def]; omega)
  · intro i i' h h'
    have := (h4 i i' h h').2
    push_cast at this ⊢; omega
lemma bS_St (S : Shape) (hS : Standard S) (hl : 0 < S.rows) : St S.rows S.shift (bS S hl) := by
  obtain ⟨⟨_, h1, h2, h3⟩, h4⟩ := hS
  apply EXt_St hl
  · intro i i' h
    exact_mod_cast h1 (show i ≤ i' by rw [Fin.le_def]; omega)
  · intro i i' h h'
    have := (h4 i i' h h').1
    push_cast at this ⊢; omega

def inn (S : Shape) (x : ℤ → ℤ) (u : Cell S) : Prop := (u.val.2.val : ℤ) ≤ x (u.val.1.val)

lemma cut (S : Shape) (hS : Standard S) (hl : 0 < S.rows) (I : Cell S → Prop) (hI : ∀ u v, Step S u v → I v → I u) :
    ∃ x : PP S.rows S.shift (aS S hl) (bS S hl), ∀ u, I u ↔ inn S x.1 u := by
  classical
  have hS' := hS
  obtain ⟨⟨_, h1, h2, h3⟩, h4⟩ := hS'
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin S.rows → ℕ → Prop, Q = fun i c => ∃ u : Cell S, u.val.1 = i ∧ u.val.2.val = c ∧ I u := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin S.rows → ℕ, ν = fun i => Nat.findGreatest (fun c => c = S.inner i ∨ Q i c) (S.outer i) := ⟨_, rfl⟩
  have n1 : ∀ i, S.inner i ≤ ν i := by
    intro i; rw [hν]; exact Nat.le_findGreatest (h3 i) (Or.inl rfl)
  have n2 : ∀ i, ν i ≤ S.outer i := by
    intro i; rw [hν]; exact Nat.findGreatest_le _
  have n3 : ∀ i, ν i = S.inner i ∨ Q i (ν i) := by
    intro i; rw [hν]
    exact Nat.findGreatest_spec (P := fun c => c = S.inner i ∨ Q i c) (h3 i) (Or.inl rfl)
  have n4 : ∀ u : Cell S, I u → u.val.2.val ≤ ν u.val.1 := by
    intro u hu; rw [hν]
    exact Nat.le_findGreatest u.2.2 (Or.inr (by rw [hQ]; exact ⟨u, rfl, rfl, hu⟩))
  have n5 : ∀ k : ℕ, ∀ u : Cell S, u.val.2.val + k = ν u.val.1 → I u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have h5 := u.2.1
      rcases n3 u.val.1 with h6 | h6
      · omega
      · rw [hQ] at h6
        obtain ⟨v, v1, v2, v3⟩ := h6
        have : u = v := cell_ext S u v v1.symm (by omega)
        rw [this]; exact v3
    | succ k ih =>
      intro u hu
      have h5 := u.2.1
      have h6 := n2 u.val.1
      obtain ⟨v, v1, v2⟩ := mkCell S u.val.1 (u.val.2.val+1) (by omega) (by omega)
      apply hI u v (Or.inl ⟨v1.symm, v2⟩)
      apply ih v
      rw [v1, v2]; omega
  have n6 : ∀ i, ν i ≠ S.inner i → ∃ u : Cell S, u.val.1 = i ∧ u.val.2.val = ν i ∧ I u := by
    intro i hi
    rcases n3 i with h | h
    · exact absurd h hi
    · rw [hQ] at h; exact h
  have hSt : St S.rows S.shift (EXt S.rows hl S.shift (fun i => (ν i : ℤ))) := by
    apply EXt_St hl
    · intro i i' h
      by_contra hc
      have hc : ν i < ν i' := by push Not at hc; exact_mod_cast hc
      have hii : i ≤ i' := by rw [Fin.le_def]; omega
      have q1 := h2 hii
      have q2 := h1 hii
      have q3 := n1 i
      have q4 := n2 i'
      obtain ⟨v, v1, v2, v3⟩ := n6 i' (by omega)
      obtain ⟨u, u1, u2⟩ := mkCell S i (ν i') (by omega) (by omega)
      have := n4 u (hI u v (Or.inr (Or.inl ⟨by rw [u1, v1]; exact h, Fin.ext (by omega)⟩)) v3)
      rw [u1] at this; omega
    · intro i i' h h'
      by_contra hc
      have hc : ν i' + S.shift < ν i := by push Not at hc; exact_mod_cast hc
      obtain ⟨q1, q2⟩ := h4 i i' h h'
      have q3 := n1 i'
      have q4 := n2 i
      obtain ⟨v, v1, v2, v3⟩ := n6 i (by omega)
      obtain ⟨u, u1, u2⟩ := mkCell S i' (ν i - S.shift) (by omega) (by omega)
      have := n4 u (hI u v (Or.inr (Or.inr ⟨by rw [u1]; exact h', by rw [v1]; exact h, by omega⟩)) v3)
      rw [u1] at this; omega
  refine ⟨⟨_, hSt, ?_, ?_⟩, ?_⟩
  · intro r
    obtain ⟨i, t, rfl⟩ := row_dec hl r
    rw [aS, EXt_val, EXt_val]
    have : (S.inner i : ℤ) ≤ ν i := by exact_mod_cast n1 i
    linarith
  · intro r
    obtain ⟨i, t, rfl⟩ := row_dec hl r
    rw [bS, EXt_val, EXt_val]
    have : (ν i : ℤ) ≤ S.outer i := by exact_mod_cast n2 i
    linarith
  · intro u
    show I u ↔ ((u.val.2.val : ℕ) : ℤ) ≤ EXt S.rows hl S.shift (fun i => (ν i : ℤ)) (u.val.1.val : ℕ)
    rw [EXt_val0]
    constructor
    · intro h; exact_mod_cast n4 u h
    · intro h
      have h : u.val.2.val ≤ ν u.val.1 := by exact_mod_cast h
      exact n5 (ν u.val.1 - u.val.2.val) u (by omega)

lemma inn_step (S : Shape) (hl : 0 < S.rows) {x : ℤ → ℤ} (hx : St S.rows S.shift x) (u v : Cell S) (h : Step S u v) (hv : inn S x v) : inn S x u := by
  rw [inn] at hv ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1]; omega
  · have := hx.1 (show ((u.val.1.val:ℕ):ℤ) ≤ (v.val.1.val:ℕ) by omega)
    rw [h2] at hv; omega
  · have h4 := hx.2 0
    have h5 := hx.1 (show ((u.val.1.val:ℕ):ℤ) ≤ 0 + (S.rows:ℤ) by omega)
    rw [h2, h3] at hv
    push_cast at hv; omega

lemma inn_le (S : Shape) (hl : 0 < S.rows) (x y : PP S.rows S.shift (aS S hl) (bS S hl)) (h : ∀ u, inn S x.1 u → inn S y.1 u) :
    ∀ i, x.1 i ≤ y.1 i := by
  intro r
  obtain ⟨i, t, rfl⟩ := row_dec hl r
  have e : ((i:ℕ):ℤ) + S.rows*t = (i:ℕ) - S.rows*(-t) := by ring
  rw [e, St_per x.2.1, St_per y.2.1]
  by_contra hc
  have hc : y.1 (i:ℕ) < x.1 (i:ℕ) := by linarith
  have h1 := y.2.2.1 (i:ℕ)
  have h2 := x.2.2.2 (i:ℕ)
  have e1 : aS S hl (i:ℕ) = S.inner i := EXt_val0 hl _ _ i
  have e2 : bS S hl (i:ℕ) = S.outer i := EXt_val0 hl _ _ i
  obtain ⟨u, u1, u2⟩ := mkCell S i (x.1 (i:ℕ)).toNat (by omega) (by omega)
  have h3 := h u (by rw [inn, u1, u2]; omega)
  rw [inn, u1, u2] at h3
  omega

def Phi (S : Shape) (t : ℕ) (x : ℤ → ℤ) (f : Cell S → ℕ) : Prop :=
  (∀ u v, Step S u v → f v ≤ f u) ∧ (∀ u, f u ≤ t) ∧ ∀ u, f u ≠ 0 ↔ inn S x u

lemma Phi_fin (S : Shape) (t : ℕ) (x : ℤ → ℤ) : Finite {f : Cell S → ℕ // Phi S t x f} := by
  classical
  apply Finite.of_injective (fun f : {f : Cell S → ℕ // Phi S t x f} => fun u => (⟨f.1 u, Nat.lt_succ_of_le (f.2.2.1 u)⟩ : Fin (t+1)))
  intro f g h
  apply Subtype.ext
  funext u
  have := congrFun h u
  exact congrArg Fin.val this

lemma Phi_count (S : Shape) (hS : Standard S) (hl : 0 < S.rows) [Fintype (PP S.rows S.shift (aS S hl) (bS S hl))]
    [DecidableEq (PP S.rows S.shift (aS S hl) (bS S hl))]
    (A0 : PP S.rows S.shift (aS S hl) (bS S hl)) (hA0 : A0.1 = aS S hl) (t : ℕ) : ∀ n : PP S.rows S.shift (aS S hl) (bS S hl),
    ((Nat.card {f : Cell S → ℕ // Phi S t n.1 f} : ℕ) : ℚ) = ((TM 1 : Matrix (PP S.rows S.shift (aS S hl) (bS S hl)) (PP S.rows S.shift (aS S hl) (bS S hl)) ℚ)^t) A0 n := by
  classical
  have hA : ∀ u, ¬ inn S A0.1 u := by
    intro u h
    rw [inn, hA0, aS, EXt_val0] at h
    have := u.2.1; omega
  induction t with
  | zero =>
    intro n
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : Unique {f : Cell S → ℕ // Phi S 0 A0.1 f} :=
        { default := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => le_rfl, fun u => ⟨fun h => absurd rfl h, fun h => absurd h (hA u)⟩⟩
          uniq := fun f => Subtype.ext (funext fun u => Nat.le_zero.1 (f.2.2.1 u)) }
      rw [Nat.card_unique]; simp
    · have : IsEmpty {f : Cell S → ℕ // Phi S 0 n.1 f} := by
        constructor
        rintro ⟨f, f1, f2, f3⟩
        apply h
        apply Subtype.ext; funext i
        apply le_antisymm
        · exact inn_le S hl A0 n (fun u hu => absurd hu (hA u)) i
        · exact inn_le S hl n A0 (fun u hu => absurd (Nat.le_zero.1 (f2 u)) ((f3 u).2 hu)) i
      rw [Nat.card_of_isEmpty]; simp
  | succ t ih =>
    intro n
    have hfin : ∀ x : PP S.rows S.shift (aS S hl) (bS S hl), Finite {g : Cell S → ℕ // Phi S t x.1 g ∧ ∀ i, x.1 i ≤ n.1 i} := by
      intro x
      have := Phi_fin S t x.1
      exact Finite.of_injective (fun g : {g : Cell S → ℕ // Phi S t x.1 g ∧ ∀ i, x.1 i ≤ n.1 i} => (⟨g.1, g.2.1⟩ : {f : Cell S → ℕ // Phi S t x.1 f}))
        (fun g g' h => Subtype.ext (by have h2 := congrArg Subtype.val h; exact h2))
    have hcard : Nat.card {f : Cell S → ℕ // Phi S (t+1) n.1 f} =
        Nat.card (Σ x : PP S.rows S.shift (aS S hl) (bS S hl), {g : Cell S → ℕ // Phi S t x.1 g ∧ ∀ i, x.1 i ≤ n.1 i}) := by
      symm
      refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨fun u => if inn S n.1 u then p.2.1 u + 1 else 0, ?_⟩) ⟨?_, ?_⟩)
      · obtain ⟨x, g, ⟨g1, g2, g3⟩, g4⟩ := p
        refine ⟨?_, ?_, ?_⟩
        · intro u v h
          simp only
          by_cases hv : inn S n.1 v
          · rw [if_pos hv, if_pos (inn_step S hl n.2.1 u v h hv)]
            have := g1 u v h; omega
          · rw [if_neg hv]; exact Nat.zero_le _
        · intro u
          simp only
          have := g2 u
          split_ifs <;> omega
        · intro u
          simp only
          split_ifs with h
          · exact ⟨fun _ => h, fun _ => by omega⟩
          · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
      · rintro ⟨x, g, ⟨g1, g2, g3⟩, g4⟩ ⟨x', g', ⟨g1', g2', g3'⟩, g4'⟩ h
        have h1 : ∀ u, (if inn S n.1 u then g u + 1 else 0) = (if inn S n.1 u then g' u + 1 else 0) := fun u =>
          congrFun (congrArg Subtype.val h) u
        have h2 : g = g' := by
          funext u
          have h3 := h1 u
          by_cases hn : inn S n.1 u
          · rw [if_pos hn, if_pos hn] at h3; omega
          · have e1 : g u = 0 := by
              by_contra h0
              have := (g3 u).1 h0
              exact hn (le_trans this (g4 _))
            have e2 : g' u = 0 := by
              by_contra h0
              have := (g3' u).1 h0
              exact hn (le_trans this (g4' _))
            rw [e1, e2]
        subst h2
        have h3 : x = x' := by
          apply Subtype.ext; funext i
          apply le_antisymm
          · exact inn_le S hl x x' (fun u hu => (g3' u).1 ((g3 u).2 hu)) i
          · exact inn_le S hl x' x (fun u hu => (g3 u).1 ((g3' u).2 hu)) i
        subst h3
        rfl
      · rintro ⟨f, f1, f2, f3⟩
        obtain ⟨x, hx⟩ := cut S hS hl (fun u => 2 ≤ f u) (fun u v h hv => le_trans hv (f1 u v h))
        refine ⟨⟨x, fun u => f u - 1, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · intro u v h; have := f1 u v h; simp only; omega
        · intro u; have := f2 u; simp only; omega
        · intro u; rw [← hx u]; simp only; omega
        · apply inn_le S hl x n
          intro u hu
          have := (hx u).2 hu
          exact (f3 u).1 (by omega)
        · apply Subtype.ext
          funext u
          simp only
          split_ifs with h
          · have := (f3 u).2 h; omega
          · by_contra h0; exact h ((f3 u).1 (Ne.symm h0))
    rw [hcard, Nat.card_sigma, pow_succ, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ih x]
    show _ = _ * tw S.rows (1:ℚ) x.1 n.1
    rw [tw_one hl x.2.1 n.2.1]
    split_ifs with h
    · rw [mul_one]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩))
    · have : IsEmpty {g : Cell S → ℕ // Phi S t x.1 g ∧ ∀ i, x.1 i ≤ n.1 i} := ⟨fun g => h g.2.2⟩
      rw [Nat.card_of_isEmpty]; simp

lemma fill_eq (S : Shape) (hl : 0 < S.rows) (t : ℕ) : fillCount S t = Nat.card {f : Cell S → ℕ // Phi S t (bS S hl) f} := by
  have hb : ∀ u, inn S (bS S hl) u := by
    intro u
    rw [inn, bS, EXt_val0]
    exact_mod_cast u.2.2
  rw [fillCount, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨fun u => (f.1 u).val + 1, ?_⟩) ⟨?_, ?_⟩)
  · refine ⟨fun u v h => ?_, fun u => ?_, fun u => ?_⟩
    · have : f.1 v ≤ f.1 u := f.2 u v h
      rw [Fin.le_def] at this
      simp only; omega
    · have := (f.1 u).2; simp only; omega
    · exact ⟨fun _ => hb u, fun _ => by simp⟩
  · intro f g h
    apply Subtype.ext; funext u
    have : (f.1 u).val + 1 = (g.1 u).val + 1 := congrFun (congrArg Subtype.val h) u
    exact Fin.ext (by omega)
  · rintro ⟨f, f1, f2, f3⟩
    have h1 : ∀ u, f u ≠ 0 := fun u => (f3 u).2 (hb u)
    refine ⟨⟨fun u => ⟨f u - 1, by have := h1 u; have := f2 u; omega⟩, ?_⟩, ?_⟩
    · intro u v h
      rw [Fin.le_def]
      have := f1 u v h
      simp only; omega
    · apply Subtype.ext; funext u
      have := h1 u
      simp only; omega

lemma no_cells (S : Shape) (hS : Standard S) (hA : Acyclic S) (hd : S.shift = 0) : IsEmpty (Cell S) := by
  constructor
  intro u
  obtain ⟨⟨hl, h1, h2, h3⟩, h4⟩ := hS
  apply hA
  obtain ⟨q1, q2⟩ := h4 ⟨0, hl⟩ ⟨S.rows-1, by omega⟩ rfl (by simp only; omega)
  have hc : ∀ i : Fin S.rows, ∃ v : Cell S, v.val.1 = i ∧ v.val.2.val = u.val.2.val := by
    intro i
    apply mkCell
    · have a1 := h2 (show (⟨0, hl⟩ : Fin S.rows) ≤ i from Nat.zero_le _)
      have a2 := h2 (show u.val.1 ≤ ⟨S.rows-1, by omega⟩ by rw [Fin.le_def]; have := u.val.1.2; simp only; omega)
      have := u.2.1
      omega
    · have a1 := h1 (show (⟨0, hl⟩ : Fin S.rows) ≤ u.val.1 from Nat.zero_le _)
      have a2 := h1 (show i ≤ ⟨S.rows-1, by omega⟩ by rw [Fin.le_def]; have := i.2; simp only; omega)
      have := u.2.2
      omega
  choose cel c1 c2 using hc
  refine ⟨S.rows, hl, fun k => cel ⟨k.val % S.rows, Nat.mod_lt _ hl⟩, ?_, ?_⟩
  · simp
  · intro i
    have hi := i.2
    have e1 : i.val % S.rows = i.val := Nat.mod_eq_of_lt hi
    by_cases h : i.val + 1 < S.rows
    · right; left
      refine ⟨?_, Fin.ext ?_⟩
      · rw [c1, c1]; simp only [Fin.val_succ, Fin.val_castSucc, e1]; exact Nat.mod_eq_of_lt h
      · rw [c2, c2]
    · right; right
      have h5 : i.val + 1 = S.rows := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [c1]; simp only [Fin.val_castSucc, e1]; exact h5
      · rw [c1]; simp only [Fin.val_succ, h5]; exact Nat.mod_self _
      · rw [c2, c2, hd]; rfl

lemma PP_fin {l : ℕ} (hl : 0 < l) (d : ℤ) (a b : ℤ → ℤ) : Finite (PP l d a b) := by
  apply Finite.of_injective (fun x : PP l d a b => fun i : Fin l => (⟨x.1 (i:ℕ), x.2.2.1 _, x.2.2.2 _⟩ : Set.Icc (a (i:ℕ)) (b (i:ℕ))))
  intro x y h
  apply Subtype.ext; funext r
  obtain ⟨i, t, rfl⟩ := row_dec hl r
  have e : ((i:ℕ):ℤ) + l*t = (i:ℕ) - l*(-t) := by ring
  rw [e, St_per x.2.1, St_per y.2.1]
  have := congrArg Subtype.val (congrFun h i)
  simp only at this
  rw [this]

lemma states_main' {l : ℕ} (hl : 0 < l) {d : ℤ} (hd : 0 < d) {a b : ℤ → ℤ} (ha : St l d a) (hb : St l d b)
    [Fintype (PP l d a b)] [DecidableEq (PP l d a b)] (m n : PP l d a b) :
    ∃ p : Polynomial ℚ, (∀ t : ℕ, p.eval (t:ℚ) = ((TM 1 : Matrix (PP l d a b) (PP l d a b) ℚ)^t) m n) ∧ ∀ k, 0 ≤ p.coeff k := by
  obtain ⟨K, rfl⟩ : ∃ K, l = K+1 := ⟨l-1, by omega⟩
  exact states_main hd ha hb m n

end Prove2MeFMPCylindricOrderPolynomials.Proof_standard_boundaries

open Prove2MeFMPCylindricOrderPolynomials.Proof_standard_boundaries

theorem Prove2MeFMPCylindricOrderPolynomials.standard_boundaries (S : Shape) (hS : Standard S) (hA : Acyclic S) :
    ∃ p : Polynomial ℚ, Counts S p ∧ ∀ j : ℕ, 0 ≤ p.coeff j := by
  classical
  have hl : 0 < S.rows := hS.1.1
  rcases Nat.eq_zero_or_pos S.shift with h0 | hd
  · have := no_cells S hS hA h0
    refine ⟨1, ?_, ?_⟩
    · intro t _
      have : {f : Cell S → Fin t | ∀ u v, Step S u v → f v ≤ f u} = {fun u => isEmptyElim u} := by
        ext f
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ u => isEmptyElim u⟩
      rw [fillCount, this, Set.ncard_singleton]; simp
    · intro j
      rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · have hfin := PP_fin hl (S.shift : ℤ) (aS S hl) (bS S hl)
    have := Fintype.ofFinite (PP S.rows S.shift (aS S hl) (bS S hl))
    have ha := aS_St S hS hl
    have hb := bS_St S hS hl
    have hab : ∀ i, aS S hl i ≤ bS S hl i := by
      intro r
      obtain ⟨i, t, rfl⟩ := row_dec hl r
      rw [aS, bS, EXt_val, EXt_val]
      have : (S.inner i : ℤ) ≤ S.outer i := by exact_mod_cast hS.1.2.2.2 i
      linarith
    obtain ⟨p, hp, hp'⟩ := states_main' hl (show (0:ℤ) < S.shift by exact_mod_cast hd) ha hb
      ⟨aS S hl, ha, fun _ => le_rfl, hab⟩ ⟨bS S hl, hb, hab, fun _ => le_rfl⟩
    refine ⟨p, ?_, hp'⟩
    intro t _
    rw [hp t, ← Phi_count S hS hl _ rfl t, fill_eq S hl]
