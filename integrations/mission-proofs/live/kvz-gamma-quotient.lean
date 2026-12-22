import Mathlib
import Definitions.Def_Prove2MeGammaQuotientSign

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/KVZGamma*.lean (15 modules), curated by OpenAI Codex and Cinna Davis.
The question is Section 3, item 11 of D. Karp, A. Vishnyakova and Y. Zhang, "Unimodality
preservation by ratios of functional series and integral transforms" (arXiv:2408.01755). Used under the MIT License:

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

Changes for Prove2Me: the fifteen modules merged into one file in dependency order (imports
removed, each module wrapped in its own `section`); for the platform's Lean v4.33.1 / Mathlib
0df444a, `convert ... using 1; ring` made `convert ... using 1 <;> first | ring | rfl` (older
`convert` leaves an instance goal) and two smoothness-order side goals closed by
`exact_mod_cast le_top` instead of `simp`; new bridge lemmas `kvz_matchesSign_of_sign_eq` and
`kvz_signature_eq`; and the final theorem `solution`, which applies
`KVZGamma.source_exact_signature` with source parameters c = d and d = 0.
-/

-- ===== from lean/Conjectures/KVZGammaCompositionIntegral.lean =====
section
/-!
# The integral determinant identity

Finite determinant expansions and the product integral theorem give the exact
continuous Cauchy--Binet identity. Every integrability hypothesis concerns an
ordinary product of two scalar functions. No determinant identity is assumed.
-/


namespace KVZGamma

open MeasureTheory Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ} {E : Type*}

/-- Rows are functions and columns are evaluation nodes. -/
def functionDet (A : Fin n → E → ℝ) (t : Fin n → E) : ℝ :=
  Matrix.det (Matrix.of fun i j => A i (t j))

theorem functionDet_eq (A : Fin n → E → ℝ) (t : Fin n → E) :
    functionDet A t = Matrix.det (Matrix.of fun i j => A i (t j)) := by
  simp only [functionDet]

private theorem prod_mul_functionDet (A B : Fin n → E → ℝ) (t : Fin n → E) :
    (∏ i, A i (t i)) * functionDet B t =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A i (t i) * B (σ i) (t i) := by
  classical
  rw [functionDet, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  ring

variable [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]

/-- A product of coordinate functions times an evaluation determinant is
integrable when every scalar pair product is integrable. -/
theorem integrable_prod_functionDet (A B : Fin n → E → ℝ)
    (h : ∀ i j, Integrable (fun u => A i u * B j u) μ) :
    Integrable (fun t => (∏ i, A i (t i)) * functionDet B t)
      (Measure.pi fun _ : Fin n => μ) := by
  classical
  simp_rw [prod_mul_functionDet]
  apply integrable_finsetSum
  intro σ _
  exact (Integrable.fintype_prod (fun i => h i (σ i))).const_mul _

/-- Integrating one determinant against a coordinate product gives the
matrix of scalar integrals. -/
theorem integral_prod_functionDet (A B : Fin n → E → ℝ)
    (h : ∀ i j, Integrable (fun u => A i u * B j u) μ) :
    (∫ t, (∏ i, A i (t i)) * functionDet B t ∂Measure.pi (fun _ : Fin n => μ)) =
      Matrix.det (Matrix.of fun i j => ∫ u, A i u * B j u ∂μ) := by
  classical
  simp_rw [prod_mul_functionDet]
  rw [integral_finsetSum]
  · have hprod (σ : Equiv.Perm (Fin n)) :
        (∫ t, ∏ i, A i (t i) * B (σ i) (t i)
          ∂Measure.pi (fun _ : Fin n => μ)) =
          ∏ i, ∫ u, A i u * B (σ i) u ∂μ :=
      integral_fintype_prod_eq_prod (fun i u => A i u * B (σ i) u)
    simp_rw [integral_const_mul, hprod]
    rw [← Matrix.det_transpose (Matrix.of fun i j => ∫ u, A i u * B j u ∂μ),
      Matrix.det_apply']
    rfl
  · intro σ _
    exact (Integrable.fintype_prod (fun i => h i (σ i))).const_mul _

omit [MeasurableSpace E] in
private theorem functionDet_mul_functionDet (A B : Fin n → E → ℝ) (t : Fin n → E) :
    functionDet A t * functionDet B t =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i, A (σ i) (t i)) * functionDet B t) := by
  classical
  rw [functionDet_eq A, Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  ring

/-- The full determinant product is integrable under the same scalar
hypotheses. -/
theorem integrable_functionDet_mul (A B : Fin n → E → ℝ)
    (h : ∀ i j, Integrable (fun u => A i u * B j u) μ) :
    Integrable (fun t => functionDet A t * functionDet B t)
      (Measure.pi fun _ : Fin n => μ) := by
  classical
  simp_rw [functionDet_mul_functionDet]
  apply integrable_finsetSum
  intro σ _
  exact (integrable_prod_functionDet μ (fun i => A (σ i)) B
    (fun i j => h (σ i) j)).const_mul _

/-- The continuous Cauchy--Binet formula on the full product space. The
factorial counts all permutations of the integration coordinates. -/
theorem integral_functionDet_mul (A B : Fin n → E → ℝ)
    (h : ∀ i j, Integrable (fun u => A i u * B j u) μ) :
    (∫ t, functionDet A t * functionDet B t ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℝ) * Matrix.det (Matrix.of fun i j => ∫ u, A i u * B j u ∂μ) := by
  classical
  simp_rw [functionDet_mul_functionDet]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have heach (σ : Equiv.Perm (Fin n)) :
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∫ t, (∏ i, A (σ i) (t i)) * functionDet B t
              ∂Measure.pi (fun _ : Fin n => μ)) =
          Matrix.det (Matrix.of fun i j => ∫ u, A i u * B j u ∂μ) := by
      rw [integral_prod_functionDet μ (fun i => A (σ i)) B (fun i j => h (σ i) j)]
      have hp := Matrix.det_permute σ
        (Matrix.of fun i j => ∫ u, A i u * B j u ∂μ)
      change Matrix.det (Matrix.of fun i j => ∫ u, A (σ i) u * B j u ∂μ) = _ at hp
      rw [hp, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  · intro σ _
    exact (integrable_prod_functionDet μ (fun i => A (σ i)) B
      (fun i j => h (σ i) j)).const_mul _

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaCompositionSign.lean =====
section
/-!
# Strict signs under integral composition

Sorting the integration nodes preserves a product of two determinants.
Repeated nodes make both determinants zero. An explicit ordered box has
positive measure and gives strict positivity of the signed integral.
-/


namespace KVZGamma

open MeasureTheory Matrix Set
open scoped BigOperators

noncomputable section

variable {n : ℕ} {E : Type*}

theorem functionDet_nodes_perm (A : Fin n → E → ℝ) (t : Fin n → E)
    (σ : Equiv.Perm (Fin n)) :
    functionDet A (t ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * functionDet A t := by
  exact Matrix.det_permute' σ (Matrix.of fun i j => A i (t j))

theorem functionDet_mul_nodes_perm (A B : Fin n → E → ℝ) (t : Fin n → E)
    (σ : Equiv.Perm (Fin n)) :
    functionDet A (t ∘ σ) * functionDet B (t ∘ σ) = functionDet A t * functionDet B t := by
  rw [functionDet_nodes_perm, functionDet_nodes_perm]
  calc
    _ = ((((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ))) *
        (functionDet A t * functionDet B t) := by ring
    _ = functionDet A t * functionDet B t := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

theorem functionDet_eq_zero_of_not_injective (A : Fin n → E → ℝ)
    (t : Fin n → E) (ht : ¬Function.Injective t) : functionDet A t = 0 := by
  classical
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ht
  exact Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) heq)

/-- Ordered-node signs determine nonnegativity on every positive tuple. -/
theorem signed_det_product_nonneg (A B : Fin n → ℝ → ℝ) (s : ℝ)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → StrictMono t →
      0 < s * (functionDet A t * functionDet B t))
    (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ s * (functionDet A t * functionDet B t) := by
  classical
  by_cases hinj : Function.Injective t
  · have hm : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp (Tuple.sort t).injective)
    have hp := h (t ∘ Tuple.sort t) (fun i => ht (Tuple.sort t i)) hm
    rw [functionDet_mul_nodes_perm] at hp
    exact hp.le
  · rw [functionDet_eq_zero_of_not_injective A t hinj]
    simp

private def orderedBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Ioo (2 * (i.val : ℝ) + 1) (2 * (i.val : ℝ) + 2)

private theorem orderedBox_positive {t : Fin n → ℝ} (ht : t ∈ orderedBox n) :
    ∀ i, 0 < t i := by
  intro i
  have hi := ht i (Set.mem_univ i)
  have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  change 2 * (i.val : ℝ) + 1 < t i ∧ t i < 2 * (i.val : ℝ) + 2 at hi
  linarith

private theorem orderedBox_strictMono {t : Fin n → ℝ} (ht : t ∈ orderedBox n) :
    StrictMono t := by
  intro i j hij
  have hi := ht i (Set.mem_univ i)
  have hj := ht j (Set.mem_univ j)
  have hnat : i.val + 1 ≤ j.val := hij
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hnat
  change 2 * (i.val : ℝ) + 1 < t i ∧ t i < 2 * (i.val : ℝ) + 2 at hi
  change 2 * (j.val : ℝ) + 1 < t j ∧ t j < 2 * (j.val : ℝ) + 2 at hj
  linarith

private theorem orderedBox_measure :
    Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))) (orderedBox n) = 1 := by
  rw [orderedBox, Measure.pi_pi]
  apply Finset.prod_eq_one
  intro i _
  rw [Measure.restrict_apply measurableSet_Ioo]
  have hsub : Ioo (2 * (i.val : ℝ) + 1) (2 * (i.val : ℝ) + 2) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    change 0 < x
    linarith [hx.1]
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  have hlen : (2 * (i.val : ℝ) + 2) - (2 * (i.val : ℝ) + 1) = 1 := by ring
  rw [hlen]
  norm_num

private theorem ae_positive_tuple :
    ∀ᵐ t ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))), ∀ i, 0 < t i := by
  apply Filter.eventually_all.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)

/-- Strict signs pass through an integral composition over the positive
half-line. All scalar integrability obligations remain explicit. -/
theorem integral_composition_strict_sign (A B : Fin n → ℝ → ℝ) (s : ℝ)
    (hint : ∀ i j, Integrable (fun u => A i u * B j u) (volume.restrict (Ioi 0)))
    (hpos : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → StrictMono t →
      0 < s * (functionDet A t * functionDet B t)) :
    0 < s * Matrix.det (Matrix.of fun i j =>
      ∫ u, A i u * B j u ∂volume.restrict (Ioi 0)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioi (0 : ℝ))
  let f (t : Fin n → ℝ) : ℝ := s * (functionDet A t * functionDet B t)
  have hfint : Integrable f μ := (integrable_functionDet_mul _ A B hint).const_mul s
  have hnonneg : 0 ≤ᵐ[μ] f := ae_positive_tuple.mono fun t ht =>
    signed_det_product_nonneg A B s hpos t ht
  have hsubset : orderedBox n ⊆ Function.support f := by
    intro t ht
    exact ne_of_gt (hpos t (orderedBox_positive ht) (orderedBox_strictMono ht))
  have hsupport : 0 < μ (Function.support f) := by
    have hle := measure_mono hsubset (μ := μ)
    have hb : μ (orderedBox n) = 1 := orderedBox_measure
    rw [hb] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  have hposint : 0 < ∫ t, f t ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hfint).mpr hsupport
  change 0 < ∫ t, s * (functionDet A t * functionDet B t)
    ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))) at hposint
  rw [integral_const_mul, integral_functionDet_mul _ A B hint] at hposint
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [mul_left_comm] at hposint
  exact (mul_pos_iff_of_pos_left hfac).mp hposint

/-- The same identity transfers a vanishing determinant to the composition. -/
theorem integral_composition_det_eq_zero (A B : Fin n → ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun u => A i u * B j u) (volume.restrict (Ioi 0)))
    (hzero : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) → functionDet A t * functionDet B t = 0) :
    Matrix.det (Matrix.of fun i j =>
      ∫ u, A i u * B j u ∂volume.restrict (Ioi 0)) = 0 := by
  have h : (∫ t, functionDet A t * functionDet B t
      ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0 : ℝ)))) = 0 := by
    apply integral_eq_zero_of_ae
    exact ae_positive_tuple.mono fun t ht => hzero t ht
  rw [integral_functionDet_mul _ A B hint] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaPowerAlgebra.lean =====
section
/-!
# Algebra for the power kernel in the gamma-quotient theorem

The signature uses the actual falling factorials. The integer cutoff is
proved by an explicit rectangular factorization of the power matrix, so
the vanishing assertion holds at every order above the polynomial rank.
-/


namespace KVZGamma

open Matrix
open scoped BigOperators

noncomputable section

/-- The falling factorial of the exponent, including the empty product. -/
def falling (δ : ℝ) (n : ℕ) : ℝ := (descPochhammer ℝ n).eval δ

/-- The unnormalized signature; its sign is the signature in the source. -/
def powerSignature (δ : ℝ) (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r.choose 2) * ∏ i : Fin r, falling δ i.val

/-- The literal power kernel on the positive quadrant. -/
def powerKernel (δ u v : ℝ) : ℝ := Real.rpow (u + v) δ

/-- Materialize the defining equation in the module that owns the signature. -/
theorem powerSignature_eq (δ : ℝ) (r : ℕ) :
    powerSignature δ r = (-1 : ℝ) ^ (r.choose 2) * ∏ i : Fin r, falling δ i.val := by
  simp only [powerSignature]

/-- Materialize the literal kernel formula before downstream composition proofs. -/
theorem powerKernel_eq (δ u v : ℝ) : powerKernel δ u v = Real.rpow (u + v) δ := by
  simp only [powerKernel]

@[simp] theorem falling_zero (δ : ℝ) : falling δ 0 = 1 := by
  simp [falling]

theorem falling_succ (δ : ℝ) (n : ℕ) :
    falling δ (n + 1) = falling δ n * (δ - n) := by
  exact descPochhammer_succ_eval n δ

theorem falling_eq_prod (δ : ℝ) (n : ℕ) :
    falling δ n = ∏ k ∈ Finset.range n, (δ - k) :=
  descPochhammer_eval_eq_prod_range n δ

theorem falling_ne_zero {δ : ℝ} (hδ : ∀ k : ℕ, δ ≠ k) (n : ℕ) :
    falling δ n ≠ 0 := by
  rw [falling_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hδ k)

theorem falling_nat_pos {m n : ℕ} (hn : n ≤ m) : 0 < falling (m : ℝ) n := by
  rw [falling, descPochhammer_eval_eq_descFactorial]
  exact_mod_cast Nat.descFactorial_pos.mpr hn

theorem falling_nat_eq_zero {m n : ℕ} (hmn : m < n) : falling (m : ℝ) n = 0 :=
  descPochhammer_eval_coe_nat_of_lt hmn

theorem prod_neg_one_pow (r : ℕ) :
    (∏ i : Fin r, (-1 : ℝ) ^ i.val) = (-1 : ℝ) ^ (r.choose 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [← pow_add, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

theorem neg_one_pow_mul_self (n : ℕ) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

theorem powerSignature_ne_zero {δ : ℝ} {r : ℕ}
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) : powerSignature δ r ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hfall i)

theorem powerSignature_nat_mul_sign_pos {m r : ℕ} (hr : r ≤ m + 1) :
    0 < powerSignature (m : ℝ) r * (-1 : ℝ) ^ (r.choose 2) := by
  have hprod : 0 < ∏ i : Fin r, falling (m : ℝ) i.val := by
    apply Finset.prod_pos
    intro i _
    exact falling_nat_pos (by omega)
  have heq : powerSignature (m : ℝ) r * (-1 : ℝ) ^ (r.choose 2) =
      ∏ i : Fin r, falling (m : ℝ) i.val := by
    dsimp [powerSignature]
    rw [mul_right_comm, neg_one_pow_mul_self, one_mul]
  simpa only [heq] using hprod

theorem powerSignature_nat_eq_zero {m r : ℕ} (hr : m + 1 < r) :
    powerSignature (m : ℝ) r = 0 := by
  have hp : (∏ i : Fin r, falling (m : ℝ) i.val) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨m + 1, hr⟩ : Fin r))
      (falling_nat_eq_zero (Nat.lt_succ_self m))
  rw [powerSignature_eq, hp, mul_zero]

theorem powerSignature_three (δ : ℝ) : powerSignature δ 3 = δ ^ 2 * (1 - δ) := by
  have hf1 : falling δ 1 = δ := by simpa using falling_succ δ 0
  have hf2 : falling δ 2 = δ * (δ - 1) := by simpa [hf1] using falling_succ δ 1
  rw [powerSignature_eq, Fin.prod_univ_three]
  norm_num [hf1, hf2]
  ring

theorem vandermonde_det_pos {r : ℕ} {v : Fin r → ℝ} (hv : StrictMono v) :
    0 < (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hv (Finset.mem_Ioi.mp hj))

theorem vandermonde_neg_det {r : ℕ} (v : Fin r → ℝ) :
    (Matrix.vandermonde fun i => -v i).det =
      (-1 : ℝ) ^ (r.choose 2) * (Matrix.vandermonde v).det := by
  calc
    (Matrix.vandermonde fun i => -v i).det =
        (Matrix.of fun i j : Fin r => (-1 : ℝ) ^ j.val *
          Matrix.vandermonde v i j).det := by
      apply congrArg Matrix.det
      ext i j
      change (-v i) ^ j.val = (-1 : ℝ) ^ j.val * (v i) ^ j.val
      rw [neg_eq_neg_one_mul, mul_pow]
    _ = _ := by rw [Matrix.det_mul_row, prod_neg_one_pow]

/-- An integer power matrix factors through the `m + 1` monomials. -/
theorem power_nat_matrix_factorization {r : ℕ} (m : ℕ)
    (u v : Fin r → ℝ) :
    Matrix.of (fun i j : Fin r => (u i + v j) ^ m) =
      Matrix.of (fun (i : Fin r) (k : Fin (m + 1)) => u i ^ k.val) *
        Matrix.of (fun (k : Fin (m + 1)) (j : Fin r) =>
          (m.choose k.val : ℝ) * v j ^ (m - k.val)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => u i ^ k * ((m.choose k : ℝ) * v j ^ (m - k))) (m + 1), add_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- All integer-order minors above the polynomial rank vanish. -/
theorem powerKernel_nat_det_eq_zero {r m : ℕ} (hr : m + 1 < r)
    (u v : Fin r → ℝ) :
    (Matrix.of fun i j : Fin r => powerKernel (m : ℝ) (u i) (v j)).det = 0 := by
  let A : Matrix (Fin r) (Fin (m + 1)) ℝ := Matrix.of fun i k => u i ^ k.val
  let B : Matrix (Fin (m + 1)) (Fin r) ℝ :=
    Matrix.of fun k j => (m.choose k.val : ℝ) * v j ^ (m - k.val)
  have hmatrix : (Matrix.of fun i j : Fin r => powerKernel (m : ℝ) (u i) (v j)) = A * B := by
    simpa only [powerKernel, Real.rpow_eq_pow, Real.rpow_natCast, A, B] using
      power_nat_matrix_factorization m u v
  rw [hmatrix]
  by_contra hdet
  have hfull := Matrix.rank_of_det_ne_zero hdet
  have hrank := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  simp only [Fintype.card_fin] at hfull
  omega

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaWronskianJets.lean =====
section
/-!
# Wronskian normalization from the Leibniz jet matrix

The product rule gives a lower-triangular matrix with diagonal equal to the
common multiplier. Its determinant proves the common-factor Wronskian
identity at every order. Normalizing by the nonzero first function then
reduces the Wronskian to that of the derivatives of the remaining quotients.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable def jetMatrix {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => iteratedDeriv i.val (f j) t

/-- Rows are derivative orders and columns are functions, in their given order. -/
noncomputable def wronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (jetMatrix f t).det

/-- Every leading function prefix has a nonzero Wronskian on the interval. -/
def initialWronskiansNonzero {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k (hk : k ≤ n) t, t ∈ I →
    wronskian (fun j : Fin k => f (j.castLE hk)) t ≠ 0

theorem initialWronskiansNonzero_iff {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    initialWronskiansNonzero f I ↔ ∀ k (hk : k ≤ n) t, t ∈ I →
      wronskian (fun j : Fin k => f (j.castLE hk)) t ≠ 0 := by
  simp only [initialWronskiansNonzero]

@[simp] theorem wronskian_zero (f : Fin 0 → ℝ → ℝ) (t : ℝ) : wronskian f t = 1 := by
  simp [wronskian]

@[simp] theorem wronskian_one (f : Fin 1 → ℝ → ℝ) (t : ℝ) : wronskian f t = f 0 t := by
  simp [wronskian, jetMatrix, Matrix.det_unique]

theorem wronskian_congrOn {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f g : Fin n → ℝ → ℝ) (hfg : ∀ j, EqOn (f j) (g j) I)
    {t : ℝ} (ht : t ∈ I) : wronskian f t = wronskian g t := by
  apply congrArg Matrix.det
  ext i j
  exact (hfg j).iteratedDeriv_of_isOpen hI i.val ht

noncomputable def leibnizJet (n : ℕ) (a : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (i.val.choose j.val : ℝ) * iteratedDeriv (i.val - j.val) a t

theorem leibnizJet_lower (n : ℕ) (a : ℝ → ℝ) (t : ℝ) :
    (leibnizJet n a t).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [leibnizJet, Nat.choose_eq_zero_of_lt hij]

@[simp] theorem leibnizJet_diag (n : ℕ) (a : ℝ → ℝ) (t : ℝ) (i : Fin n) :
    leibnizJet n a t i i = a t := by
  simp [leibnizJet]

theorem leibnizJet_det (n : ℕ) (a : ℝ → ℝ) (t : ℝ) :
    (leibnizJet n a t).det = a t ^ n := by
  rw [Matrix.det_of_isLowerTriangular _ (leibnizJet_lower n a t)]
  simp

/-- The full Leibniz rule, assembled as matrix multiplication of jets. -/
theorem jetMatrix_mul {n : ℕ} (a : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (t : ℝ)
    (ha : ContDiffAt ℝ n a t) (hf : ∀ j, ContDiffAt ℝ n (f j) t) :
    jetMatrix (fun j x => a x * f j x) t = leibnizJet n a t * jetMatrix f t := by
  ext i j
  have hi : (i.val : ℕ∞ω) ≤ n := by exact_mod_cast i.isLt.le
  have hcomm : (fun x => a x * f j x) = (fun x => f j x * a x) := by
    funext x
    ring
  change iteratedDeriv i.val (fun x => a x * f j x) t = _
  rw [hcomm, iteratedDeriv_fun_mul ((hf j).of_le hi) (ha.of_le hi)]
  simp only [Matrix.mul_apply, leibnizJet, jetMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ((i.val.choose k : ℝ) * iteratedDeriv (i.val - k) a t) * iteratedDeriv k (f j) t) n]
  calc
    (∑ k ∈ Finset.range (i.val + 1),
        (i.val.choose k : ℝ) * iteratedDeriv k (f j) t * iteratedDeriv (i.val - k) a t) =
      ∑ k ∈ Finset.range (i.val + 1),
        ((i.val.choose k : ℝ) * iteratedDeriv (i.val - k) a t) * iteratedDeriv k (f j) t := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = ∑ k ∈ Finset.range n,
        ((i.val.choose k : ℝ) * iteratedDeriv (i.val - k) a t) * iteratedDeriv k (f j) t := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.mpr i.isLt))
      intro k hk hki
      have hik : i.val < k := by simp only [Finset.mem_range] at hki; omega
      simp [Nat.choose_eq_zero_of_lt hik]

theorem wronskian_mul {n : ℕ} (a : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (t : ℝ)
    (ha : ContDiffAt ℝ n a t) (hf : ∀ j, ContDiffAt ℝ n (f j) t) :
    wronskian (fun j x => a x * f j x) t = a t ^ n * wronskian f t := by
  rw [wronskian, jetMatrix_mul a f t ha hf, Matrix.det_mul, leibnizJet_det]
  rfl

noncomputable def normalizedDerivatives {n : ℕ} (f : Fin (n + 1) → ℝ → ℝ) :
    Fin n → ℝ → ℝ := fun j => deriv (fun t => f j.succ t / f 0 t)

theorem normalizedDerivatives_apply {n : ℕ} (f : Fin (n + 1) → ℝ → ℝ)
    (j : Fin n) (t : ℝ) :
    normalizedDerivatives f j t = deriv (fun x => f j.succ x / f 0 x) t := by
  simp only [normalizedDerivatives]

theorem normalizedDerivatives_contDiffOn {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f : Fin (n + 1) → ℝ → ℝ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I)
    (hfirst : ∀ t ∈ I, f 0 t ≠ 0) (j : Fin n) :
    ContDiffOn ℝ ∞ (normalizedDerivatives f j) I := by
  exact ((hf j.succ).div (hf 0) hfirst).deriv_of_isOpen hI (by simp)

/-- After the first function is normalized to one, expansion along the
constant column leaves precisely the Wronskian of quotient derivatives. -/
theorem wronskian_normalized {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f : Fin (n + 1) → ℝ → ℝ) (hfirst : ∀ t ∈ I, f 0 t ≠ 0)
    {t : ℝ} (ht : t ∈ I) :
    wronskian (fun j x => f j x / f 0 x) t = wronskian (normalizedDerivatives f) t := by
  let q : Fin (n + 1) → ℝ → ℝ := fun j x => f j x / f 0 x
  have hq : EqOn (q 0) (fun _ => (1 : ℝ)) I := fun x hx => div_self (hfirst x hx)
  have hzero : jetMatrix q t 0 0 = 1 := by simp [jetMatrix, q, hfirst t ht]
  have hsucc (i : Fin n) : jetMatrix q t i.succ 0 = 0 := by
    change iteratedDeriv (i.val + 1) (q 0) t = 0
    rw [hq.iteratedDeriv_of_isOpen hI (i.val + 1) ht]
    simp [iteratedDeriv_const]
  change (jetMatrix q t).det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hzero, hsucc, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  apply congrArg Matrix.det
  ext i j
  exact congrFun (iteratedDeriv_succ' (n := i.val) (f := q j.succ)) t

/-- The Wronskian reduction used in the all-order criterion. -/
theorem wronskian_normalizedDerivatives {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (f : Fin (n + 1) → ℝ → ℝ) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I)
    (hfirst : ∀ t ∈ I, f 0 t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    wronskian f t = f 0 t ^ (n + 1) * wronskian (normalizedDerivatives f) t := by
  let q : Fin (n + 1) → ℝ → ℝ := fun j x => f j x / f 0 x
  have hq : ∀ j, ContDiffOn ℝ ∞ (q j) I := fun j => (hf j).div (hf 0) hfirst
  calc
    wronskian f t = wronskian (fun j x => f 0 x * q j x) t := by
      apply wronskian_congrOn hI f _ _ ht
      intro j x hx
      dsimp [q]
      field_simp [hfirst x hx]
    _ = f 0 t ^ (n + 1) * wronskian q t :=
      wronskian_mul (f 0) q t
        (((hf 0).contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast le_top))
        (fun j => ((hq j).contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast le_top))
    _ = _ := congrArg (f 0 t ^ (n + 1) * ·) (wronskian_normalized hI f hfirst ht)

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaPowerDerivatives.lean =====
section
/-!
# The power-kernel Wronskian

All derivatives are computed on the positive half-line. Factoring the
resulting jet matrix gives a Vandermonde determinant at the increasing
nodes `-(u + v)⁻¹`, and therefore exactly the source signature.
-/


namespace KVZGamma

open Matrix Set Filter
open scoped BigOperators Topology ContDiff

theorem iteratedDeriv_rpow_of_pos (δ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y ^ δ) x = falling δ n * x ^ (δ - (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hpositive : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := eventually_gt_nhds hx
    have hlocal : iteratedDeriv n (fun y : ℝ => y ^ δ) =ᶠ[𝓝 x]
        (fun y : ℝ => falling δ n * y ^ (δ - (n : ℝ))) :=
      hpositive.mono fun y hy => ih hy
    have hd := ((Real.hasDerivAt_rpow_const
      (x := x) (p := δ - (n : ℝ)) (Or.inl hx.ne')).const_mul (falling δ n)).deriv
    rw [iteratedDeriv_succ, hlocal.deriv_eq, hd, falling_succ]
    have he : δ - ((n + 1 : ℕ) : ℝ) = δ - (n : ℝ) - 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    ring

theorem iteratedDeriv_powerKernel (δ : ℝ) (n : ℕ) (v u : ℝ) (huv : 0 < u + v) :
    iteratedDeriv n (fun x => powerKernel δ x v) u =
      falling δ n * (u + v) ^ (δ - (n : ℝ)) := by
  change iteratedDeriv n (fun x : ℝ => (x + v) ^ δ) u = _
  rw [iteratedDeriv_comp_add_const (n := n) (f := fun x : ℝ => x ^ δ) (s := v)]
  exact iteratedDeriv_rpow_of_pos δ n huv

theorem powerKernel_contDiffOn (δ : ℝ) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ ∞ (fun u => powerKernel δ u v) (Ioi 0) := by
  have hf : ContDiffOn ℝ ∞ (fun u : ℝ => u + v) (Ioi 0) :=
    contDiffOn_id.add contDiffOn_const
  exact hf.rpow_const_of_ne fun u hu =>
    (add_pos hu hv).ne'

theorem power_wronskian_eq {r : ℕ} (δ : ℝ) (v : Fin r → ℝ) (u : ℝ)
    (hpos : ∀ j, 0 < u + v j) :
    wronskian (fun j x => powerKernel δ x (v j)) u =
      powerSignature δ r * ((∏ j : Fin r, (u + v j) ^ δ) *
        (Matrix.vandermonde fun j => -(u + v j)⁻¹).det) := by
  let w : Fin r → ℝ := fun j => (u + v j)⁻¹
  have hmatrix : jetMatrix (fun j x => powerKernel δ x (v j)) u =
      Matrix.of (fun i j : Fin r => falling δ i.val *
        ((u + v j) ^ δ * (Matrix.vandermonde w)ᵀ i j)) := by
    ext i j
    change iteratedDeriv i.val (fun x => powerKernel δ x (v j)) u = _
    rw [iteratedDeriv_powerKernel δ i.val (v j) u (hpos j),
      Real.rpow_sub_natCast (hpos j).ne']
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde,
      w, div_eq_mul_inv, inv_pow]
  have hw : (Matrix.vandermonde w).det =
      (-1 : ℝ) ^ (r.choose 2) * (Matrix.vandermonde fun j => -w j).det := by
    rw [vandermonde_neg_det, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hd : wronskian (fun j x => powerKernel δ x (v j)) u =
      (∏ i : Fin r, falling δ i.val) *
        ((∏ j : Fin r, (u + v j) ^ δ) * (Matrix.vandermonde w).det) := by
    rw [wronskian, hmatrix]
    calc
      _ = (∏ i : Fin r, falling δ i.val) *
          (Matrix.of fun i j : Fin r => (u + v j) ^ δ *
            (Matrix.vandermonde w)ᵀ i j).det :=
        Matrix.det_mul_column (fun i : Fin r => falling δ i.val)
          (Matrix.of fun i j : Fin r => (u + v j) ^ δ *
            (Matrix.vandermonde w)ᵀ i j)
      _ = (∏ i : Fin r, falling δ i.val) *
          ((∏ j : Fin r, (u + v j) ^ δ) * (Matrix.vandermonde w)ᵀ.det) :=
        congrArg ((∏ i : Fin r, falling δ i.val) * ·)
          (Matrix.det_mul_row (fun j : Fin r => (u + v j) ^ δ) (Matrix.vandermonde w)ᵀ)
      _ = _ := by rw [Matrix.det_transpose]
  rw [hd, hw]
  dsimp [powerSignature, w]
  ring

theorem power_wronskian_mul_signature_pos {r : ℕ} (δ : ℝ)
    (v : Fin r → ℝ) (hv : StrictMono v) (u : ℝ)
    (hpos : ∀ j, 0 < u + v j)
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) :
    0 < wronskian (fun j x => powerKernel δ x (v j)) u * powerSignature δ r := by
  have hw : StrictMono (fun j => -(u + v j)⁻¹) := by
    intro i j hij
    apply neg_lt_neg
    exact (inv_lt_inv₀ (hpos j) (hpos i)).mpr
      (by simpa only [add_comm] using add_lt_add_left (hv hij) u)
  have hp : 0 < (∏ j : Fin r, (u + v j) ^ δ) *
      (Matrix.vandermonde fun j => -(u + v j)⁻¹).det := by
    exact mul_pos (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hpos j) δ)
      (vandermonde_det_pos hw)
  rw [power_wronskian_eq δ v u hpos, mul_right_comm]
  exact mul_pos (mul_self_pos.mpr (powerSignature_ne_zero hfall)) hp

theorem power_initialWronskiansNonzero {r : ℕ} (δ : ℝ)
    (v : Fin r → ℝ) (hv : StrictMono v) (hvpos : ∀ j, 0 < v j)
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) :
    initialWronskiansNonzero (fun j x => powerKernel δ x (v j)) (Ioi 0) := by
  intro k hk u hu
  have hmono : StrictMono (fun j : Fin k => v (j.castLE hk)) := by
    intro i j hij
    exact hv hij
  have hp := power_wronskian_mul_signature_pos δ (fun j : Fin k => v (j.castLE hk))
    hmono u (fun j => add_pos hu (hvpos (j.castLE hk)))
    (fun i => hfall (i.castLE hk))
  exact left_ne_zero_of_mul hp.ne'

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaWronskianDeterminants.lean =====
section
/-!
# Exact determinant mean-value reduction

The scalar mean value theorem is applied to one determinant row at a time.
Each row uses its own interval, so adjacent disjoint intervals produce ordered
intermediate points. This supplies an exact reduction of evaluation
determinants without a limiting Taylor or divided-difference argument.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators

noncomputable def evaluationDet {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => f j (x i))

theorem evaluationDet_eq {n : ℕ} (f : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    evaluationDet f x = Matrix.det (fun i j => f j (x i)) := by
  simp only [evaluationDet]

private noncomputable def rowDetLinear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun u := Matrix.det (A.updateRow i u)
  map_add' u v := Matrix.det_updateRow_add A i u v
  map_smul' c u := Matrix.det_updateRow_smul A i c u

private noncomputable def rowDetCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (rowDetLinear A i).toContinuousLinearMap

theorem hasDerivAt_det_updateRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (f : Fin n → ℝ → ℝ) (f' : Fin n → ℝ) (x : ℝ)
    (hf : ∀ j, HasDerivAt (f j) (f' j) x) :
    HasDerivAt (fun t => Matrix.det (A.updateRow i (fun j => f j t)))
      (Matrix.det (A.updateRow i f')) x := by
  have hvec : HasDerivAt (fun t j => f j t) f' x := hasDerivAt_pi.mpr hf
  exact (rowDetCLM A i).hasFDerivAt.comp_hasDerivAt x hvec

theorem det_updateRow_interval_mvt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (f f' : Fin n → ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ∀ j, ContinuousOn (f j) (Icc a b))
    (hder : ∀ t ∈ Ioo a b, ∀ j, HasDerivAt (f j) (f' j t) t) :
    ∃ c ∈ Ioo a b,
      Matrix.det (A.updateRow i (fun j => f j b - f j a)) =
        (b - a) * Matrix.det (A.updateRow i (fun j => f' j c)) := by
  have hc : ContinuousOn (fun t => Matrix.det (A.updateRow i (fun j => f j t)))
      (Icc a b) :=
    (rowDetCLM A i).continuous.comp_continuousOn (continuousOn_pi.mpr hf)
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope
    (fun t => Matrix.det (A.updateRow i (fun j => f j t)))
    (fun t => Matrix.det (A.updateRow i (fun j => f' j t))) hab hc
    (fun t ht => hasDerivAt_det_updateRow A i f (fun j => f' j t) t (hder t ht))
  refine ⟨c, hc, ?_⟩
  have hsub : Matrix.det (A.updateRow i (fun j => f j b - f j a)) =
      Matrix.det (A.updateRow i (fun j => f j b)) -
        Matrix.det (A.updateRow i (fun j => f j a)) :=
    (rowDetLinear A i).map_sub _ _
  rw [hsub]
  exact (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp heq.symm |>.trans (mul_comm _ _)

/-- Successive scalar mean value theorems replace every row difference by a
row of derivatives at an interior point of that row's interval. -/
theorem det_interval_differences_mvt {n : ℕ}
    (f f' : Fin n → Fin n → ℝ → ℝ) (a b : Fin n → ℝ)
    (hab : ∀ i : Fin n, a i < b i)
    (hf : ∀ i j : Fin n, ContinuousOn (f i j) (Icc (a i) (b i)))
    (hder : ∀ (i : Fin n) (t : ℝ), t ∈ Ioo (a i) (b i) →
      ∀ j, HasDerivAt (f i j) (f' i j t) t) :
    ∃ c : Fin n → ℝ, (∀ i, c i ∈ Ioo (a i) (b i)) ∧
      Matrix.det (fun i j : Fin n => f i j (b i) - f i j (a i)) =
        (∏ i : Fin n, (b i - a i : ℝ)) * Matrix.det (fun i j : Fin n => f' i j (c i)) := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => f i j (b i) - f i j (a i)
  let B (s : Finset (Fin n)) (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if i ∈ s then (b i - a i) * f' i j (c i) else D i j
  have hreplace (s : Finset (Fin n)) :
      ∃ c : Fin n → ℝ, (∀ i ∈ s, c i ∈ Ioo (a i) (b i)) ∧ D.det = (B s c).det := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a, by simp, by simp [B]⟩
    | @insert i s his ih =>
      obtain ⟨c, hc, hdet⟩ := ih
      obtain ⟨v, hv, hmvt⟩ := det_updateRow_interval_mvt (B s c) i (f i) (f' i)
        (hab i) (hf i) (hder i)
      let c' := Function.update c i v
      refine ⟨c', ?_, hdet.trans ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [c'] using hv
        · have hji : j ≠ i := fun h => his (h ▸ hj)
          simpa [c', hji] using hc j hj
      · have horig : (B s c).updateRow i (fun j => f i j (b i) - f i j (a i)) = B s c := by
          ext j k
          by_cases hji : j = i
          · subst j
            simp [B, D, his, Matrix.updateRow]
          · exact congrFun (Function.update_of_ne hji _ (B s c)) k
        have hnew : (B s c).updateRow i ((b i - a i) • (fun j => f' i j v)) =
            B (insert i s) c' := by
          ext j k
          by_cases hji : j = i
          · subst j
            simp [B, c', Matrix.updateRow]
          · simp [B, c', Matrix.updateRow, hji]
        calc
          (B s c).det = ((B s c).updateRow i (fun j => f i j (b i) - f i j (a i))).det :=
            congrArg Matrix.det horig.symm
          _ = (b i - a i) * ((B s c).updateRow i (fun j => f' i j v)).det := hmvt
          _ = ((B s c).updateRow i ((b i - a i) • (fun j => f' i j v))).det :=
            (Matrix.det_updateRow_smul _ _ _ _).symm
          _ = (B (insert i s) c').det := congrArg Matrix.det hnew
  obtain ⟨c, hc, hdet⟩ := hreplace Finset.univ
  refine ⟨c, fun i => hc i (Finset.mem_univ i), ?_⟩
  calc
    Matrix.det (fun i j => f i j (b i) - f i j (a i)) = (B Finset.univ c).det := hdet
    _ = (∏ i : Fin n, (b i - a i)) * Matrix.det (fun i j => f' i j (c i)) := by
      simp only [B, Finset.mem_univ, ite_true]
      exact Matrix.det_mul_column (fun i => b i - a i) (fun i j => f' i j (c i))

/-- The row operation that keeps row zero and replaces every later row by
the difference from its predecessor. -/
def adjacentRowOperator (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.cases (Pi.single 0 1)
    (fun i => Pi.single i.succ 1 - Pi.single i.castSucc 1)

theorem adjacentRowOperator_lower (n : ℕ) : (adjacentRowOperator n).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  revert hij
  refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i
  · have hj : j ≠ 0 := ne_of_gt hij
    simp [adjacentRowOperator, hj]
  · have hji : j ≠ i.succ := ne_of_gt hij
    have hjc : j ≠ i.castSucc := ne_of_gt (i.castSucc_lt_succ.trans hij)
    simp [adjacentRowOperator, hji, hjc]

@[simp] theorem adjacentRowOperator_diag (n : ℕ) (i : Fin (n + 1)) :
    adjacentRowOperator n i i = 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [adjacentRowOperator]
  · simp [adjacentRowOperator, ne_of_gt i.castSucc_lt_succ]

@[simp] theorem adjacentRowOperator_det (n : ℕ) : (adjacentRowOperator n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (adjacentRowOperator_lower n)]
  simp

theorem adjacentRowOperator_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    adjacentRowOperator n * A = Fin.cases (A 0) (fun i => A i.succ - A i.castSucc) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mul_apply, adjacentRowOperator, Pi.single_apply]
  · simp [Matrix.mul_apply, adjacentRowOperator, Pi.single_apply, sub_mul,
      Finset.sum_sub_distrib]

theorem det_adjacent_rows {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix.det (Fin.cases (A 0) (fun i => A i.succ - A i.castSucc)) = A.det := by
  rw [← adjacentRowOperator_mul, Matrix.det_mul, adjacentRowOperator_det, one_mul]

theorem det_of_first_column_one {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : ∀ i, A i 0 = 1) :
    A.det = Matrix.det (fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ) := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
    Fin.cases (A 0 j) (fun k => A k.succ j - A k.castSucc j) i
  have hB : B = Fin.cases (A 0) (fun i => A i.succ - A i.castSucc) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  calc
    A.det = B.det := by rw [hB, det_adjacent_rows]
    _ = _ := by
      rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
      simp [B, hA, Matrix.submatrix]
      rfl

/-- Normalizing the first function and subtracting adjacent rows is an exact
identity, with no regularity assumptions. -/
theorem evaluationDet_normalize {n : ℕ} (f : Fin (n + 1) → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (hf : ∀ i, f 0 (x i) ≠ 0) :
    evaluationDet f x = (∏ i, f 0 (x i)) * Matrix.det
      (fun i j : Fin n => f j.succ (x i.succ) / f 0 (x i.succ) -
        f j.succ (x i.castSucc) / f 0 (x i.castSucc)) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => f j (x i) / f 0 (x i)
  have hcol : ∀ i, A i 0 = 1 := fun i => div_self (hf i)
  calc
    evaluationDet f x = Matrix.det (fun i j => f 0 (x i) * A i j) := by
      unfold evaluationDet
      apply congrArg Matrix.det
      funext i j
      dsimp [A]
      field_simp [hf i]
    _ = (∏ i, f 0 (x i)) * A.det := Matrix.det_mul_column _ _
    _ = _ := congrArg ((∏ i, f 0 (x i)) * ·) (det_of_first_column_one A hcol)

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaWronskian.lean =====
section
/-!
# The all-order Wronskian criterion

For smooth real functions on an open convex interval, nonvanishing of every
initial Wronskian implies that every ordered-node evaluation determinant has
the sign of the final Wronskian. The proof uses the exact determinant mean
value theorem and the proved Leibniz jet identity, not an assumed
Chebyshev-system theorem or a coalescing-node limit.

This is the criterion used in §2 of the repository's proof of the
Karp–Vishnyakova–Zhang gamma-quotient result, whose source is arXiv:2408.01755v2,
Section 3, item 11.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators ContDiff Topology

theorem continuous_nonzero_mul_pos {I : Set ℝ} (hI : IsPreconnected I)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) (hn : ∀ x ∈ I, f x ≠ 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : 0 < f x * f y := by
  rcases lt_or_gt_of_ne (hn x hx) with hxneg | hxpos <;>
    rcases lt_or_gt_of_ne (hn y hy) with hyneg | hypos
  · exact mul_pos_of_neg_of_neg hxneg hyneg
  · obtain ⟨z, hz, hzero⟩ := hI.intermediate_value hx hy hf ⟨hxneg.le, hypos.le⟩
    exact False.elim (hn z hz hzero)
  · obtain ⟨z, hz, hzero⟩ := hI.intermediate_value hy hx hf ⟨hyneg.le, hxpos.le⟩
    exact False.elim (hn z hz hzero)
  · exact mul_pos hxpos hypos

theorem initialWronskiansNonzero_first {n : ℕ} {I : Set ℝ}
    (f : Fin (n + 1) → ℝ → ℝ) (hW : initialWronskiansNonzero f I)
    {t : ℝ} (ht : t ∈ I) : f 0 t ≠ 0 := by
  have hn := hW 1 (by omega) t ht
  rw [wronskian_one] at hn
  exact hn

theorem initialWronskiansNonzero_normalizedDerivatives {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (f : Fin (n + 1) → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I) (hW : initialWronskiansNonzero f I) :
    initialWronskiansNonzero (normalizedDerivatives f) I := by
  intro k hk t ht
  let p : Fin (k + 1) → ℝ → ℝ := fun j => f (j.castLE (Nat.succ_le_succ hk))
  have hp : ∀ j, ContDiffOn ℝ ∞ (p j) I := fun j => hf _
  have hfirst : ∀ x ∈ I, p 0 x ≠ 0 := fun x hx =>
    initialWronskiansNonzero_first f hW hx
  have hn := hW (k + 1) (Nat.succ_le_succ hk) t ht
  change wronskian p t ≠ 0 at hn
  rw [wronskian_normalizedDerivatives hI p hp hfirst ht] at hn
  have hng : wronskian (normalizedDerivatives p) t ≠ 0 := by
    intro hz
    exact hn (by rw [hz, mul_zero])
  exact hng

/-- The evaluation determinant and the final Wronskian have the same strict
sign, at every reference point in the interval. Order zero is included. -/
theorem evaluationDet_mul_wronskian_pos {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I) (hW : initialWronskiansNonzero f I)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxI : ∀ i, x i ∈ I)
    {t : ℝ} (ht : t ∈ I) : 0 < evaluationDet f x * wronskian f t := by
  induction n with
  | zero =>
    have heval : evaluationDet f x = 1 := Matrix.det_isEmpty
    rw [heval, wronskian_zero, mul_one]
    exact zero_lt_one
  | succ n ih =>
    have hfirst : ∀ y ∈ I, f 0 y ≠ 0 := fun y hy =>
      initialWronskiansNonzero_first f hW hy
    let q : Fin n → ℝ → ℝ := fun j y => f j.succ y / f 0 y
    let g : Fin n → ℝ → ℝ := normalizedDerivatives f
    have hq : ∀ j, ContDiffOn ℝ ∞ (q j) I := fun j =>
      (hf j.succ).div (hf 0) hfirst
    have hg : ∀ j, ContDiffOn ℝ ∞ (g j) I :=
      normalizedDerivatives_contDiffOn hI f hf hfirst
    have hWg : initialWronskiansNonzero g I :=
      initialWronskiansNonzero_normalizedDerivatives hI f hf hW
    have hinterval (i : Fin n) : Icc (x i.castSucc) (x i.succ) ⊆ I :=
      hconv.ordConnected.out (hxI i.castSucc) (hxI i.succ)
    have hgap (i : Fin n) : x i.castSucc < x i.succ := hx i.castSucc_lt_succ
    obtain ⟨c, hc, hdet⟩ := det_interval_differences_mvt
      (fun _ j y => q j y) (fun _ j y => g j y)
      (fun i : Fin n => x i.castSucc) (fun i : Fin n => x i.succ) hgap
      (fun i j => (hq j).continuousOn.mono (hinterval i)) (by
        intro i y hy j
        exact ((hq j).contDiffAt (hI.mem_nhds
          (hinterval i ⟨hy.1.le, hy.2.le⟩))).differentiableAt (by simp) |>.hasDerivAt)
    have hcI : ∀ i, c i ∈ I := fun i => hinterval i ⟨(hc i).1.le, (hc i).2.le⟩
    have hcmono : StrictMono c := by
      intro i j hij
      have hij' : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; exact hij
      exact ((hc i).2.trans_le (hx.monotone hij')).trans (hc j).1
    have hsign : 0 < evaluationDet g c * wronskian g t :=
      ih g hg hWg c hcmono hcI
    have hprodgap : 0 < ∏ i : Fin n, (x i.succ - x i.castSucc) :=
      Finset.prod_pos fun i _ => sub_pos.mpr (hgap i)
    have hscale : 0 < (∏ i, f 0 (x i)) * f 0 t ^ (n + 1) := by
      have hp : 0 < ∏ i : Fin (n + 1), (f 0 (x i) * f 0 t) :=
        Finset.prod_pos fun i _ => continuous_nonzero_mul_pos hconv.isPreconnected
          (f 0) (hf 0).continuousOn hfirst (hxI i) ht
      simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] using hp
    have heval : evaluationDet f x = (∏ i, f 0 (x i)) *
        ((∏ i : Fin n, (x i.succ - x i.castSucc)) * evaluationDet g c) := by
      rw [evaluationDet_normalize f x (fun i => hfirst (x i) (hxI i))]
      exact congrArg ((∏ i, f 0 (x i)) * ·) hdet
    have hwr : wronskian f t = f 0 t ^ (n + 1) * wronskian g t :=
      wronskian_normalizedDerivatives hI f hf hfirst ht
    rw [heval, hwr]
    have hpos := mul_pos hprodgap (mul_pos hscale hsign)
    convert hpos using 1 <;> first | ring | rfl

theorem evaluationDet_ne_zero {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I) (hW : initialWronskiansNonzero f I)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxI : ∀ i, x i ∈ I)
    {t : ℝ} (ht : t ∈ I) : evaluationDet f x ≠ 0 := by
  have hp := evaluationDet_mul_wronskian_pos hI hconv f hf hW x hx hxI ht
  intro hz
  rw [hz, zero_mul] at hp
  exact (lt_irrefl 0) hp

/-- Explicit equality of signs, in the source's row/column convention. -/
theorem evaluationDet_sign_eq {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) I) (hW : initialWronskiansNonzero f I)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxI : ∀ i, x i ∈ I)
    {t : ℝ} (ht : t ∈ I) :
    SignType.sign (evaluationDet f x) = SignType.sign (wronskian f t) := by
  have hp := evaluationDet_mul_wronskian_pos hI hconv f hf hW x hx hxI ht
  rcases mul_pos_iff.mp hp with hpos | hneg
  · rw [sign_pos hpos.1, sign_pos hpos.2]
  · rw [sign_neg hneg.1, sign_neg hneg.2]

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaPower.lean =====
section
/-!
# All-order strict sign regularity of the power kernel

The Wronskian criterion is applied to the literal functions `(u + v)^δ`.
The determinant has the source signature whenever the required falling
factorials do not vanish. Integer exponents retain the exact finite rank
cutoff proved in `KVZGammaPowerAlgebra`.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators ContDiff

theorem powerKernel_det_mul_signature_pos {r : ℕ} (δ : ℝ)
    (u v : Fin r → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hupos : ∀ i, 0 < u i) (hvpos : ∀ j, 0 < v j)
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) :
    0 < (Matrix.of fun i j : Fin r => powerKernel δ (u i) (v j)).det * powerSignature δ r := by
  let f : Fin r → ℝ → ℝ := fun j x => powerKernel δ x (v j)
  have hE := evaluationDet_mul_wronskian_pos isOpen_Ioi (convex_Ioi 0) f
    (fun j => powerKernel_contDiffOn δ (hvpos j))
    (power_initialWronskiansNonzero δ v hv hvpos hfall) u hu hupos
    (t := 1) (by norm_num)
  have hW := power_wronskian_mul_signature_pos δ v hv 1
    (fun j => add_pos zero_lt_one (hvpos j)) hfall
  have hmul : 0 < (evaluationDet f u * powerSignature δ r) *
      (wronskian f 1 * wronskian f 1) := by
    convert mul_pos hE hW using 1 <;> first | ring | rfl
  exact pos_of_mul_pos_left hmul (mul_self_nonneg _)

theorem powerKernel_det_mul_signature_pos_of_not_nat {r : ℕ} (δ : ℝ)
    (hδ : ∀ m : ℕ, δ ≠ m) (u v : Fin r → ℝ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hupos : ∀ i, 0 < u i) (hvpos : ∀ j, 0 < v j) :
    0 < (Matrix.of fun i j : Fin r => powerKernel δ (u i) (v j)).det * powerSignature δ r :=
  powerKernel_det_mul_signature_pos δ u v hu hv hupos hvpos
    (fun i => falling_ne_zero hδ i.val)

theorem powerKernel_det_ne_zero_of_not_nat {r : ℕ} (δ : ℝ)
    (hδ : ∀ m : ℕ, δ ≠ m) (u v : Fin r → ℝ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hupos : ∀ i, 0 < u i) (hvpos : ∀ j, 0 < v j) :
    (Matrix.of fun i j : Fin r => powerKernel δ (u i) (v j)).det ≠ 0 :=
  left_ne_zero_of_mul
    (powerKernel_det_mul_signature_pos_of_not_nat δ hδ u v hu hv hupos hvpos).ne'

theorem powerKernel_nat_det_mul_sign_pos {r m : ℕ} (hr : r ≤ m + 1)
    (u v : Fin r → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hupos : ∀ i, 0 < u i) (hvpos : ∀ j, 0 < v j) :
    0 < (Matrix.of fun i j : Fin r => powerKernel (m : ℝ) (u i) (v j)).det *
      (-1 : ℝ) ^ (r.choose 2) := by
  have hfall : ∀ i : Fin r, 0 < falling (m : ℝ) i.val :=
    fun i => falling_nat_pos (by omega)
  have hp := powerKernel_det_mul_signature_pos (m : ℝ) u v hu hv hupos hvpos
    (fun i => (hfall i).ne')
  have hp' : 0 < ((Matrix.of fun i j : Fin r => powerKernel (m : ℝ) (u i) (v j)).det *
      (-1 : ℝ) ^ (r.choose 2)) * ∏ i : Fin r, falling (m : ℝ) i.val := by
    simpa only [powerSignature, mul_assoc] using hp
  exact pos_of_mul_pos_left hp' (Finset.prod_nonneg fun i _ => (hfall i).le)

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaDensityBasic.lean =====
section
/-!
# The literal gamma-density kernel

The formula is defined globally. Positivity and continuity are asserted on
the positive half-line; the convolution modules integrate against volume
restricted to that half-line.
-/


namespace KVZGamma

open Set

noncomputable section

/-- The gamma-density formula used in the source integral representation. -/
def gammaDensity (a u : ℝ) : ℝ :=
  Real.rpow u (a - 1) * Real.exp (-u) / Real.Gamma a

theorem gammaDensity_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 < gammaDensity a u := by
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _))
    (Real.Gamma_pos_of_pos ha)

theorem gammaDensity_nonneg {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 ≤ gammaDensity a u := (gammaDensity_pos ha hu).le

theorem gammaDensity_continuousAt (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (gammaDensity a) u := by
  exact ((Real.continuousAt_rpow_const u (a - 1) (Or.inl hu.ne')).mul
    (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).div_const _

theorem gammaDensity_continuousOn (a : ℝ) :
    ContinuousOn (gammaDensity a) (Ioi 0) := by
  intro u hu
  exact (gammaDensity_continuousAt a hu).continuousWithinAt

/-- Positive row and column factors reduce this kernel to exponentials. -/
theorem gammaDensity_eq_exp (a : ℝ) {u : ℝ} (hu : 0 < u) :
    gammaDensity a u = (Real.Gamma a)⁻¹ * Real.exp (a * Real.log u) *
      (Real.exp (-u) / u) := by
  rw [gammaDensity, Real.rpow_eq_pow, Real.rpow_sub_one hu.ne', Real.rpow_def_of_pos hu]
  rw [mul_comm (Real.log u) a]
  ring

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaDensity.lean =====
section
/-!
# Strict total positivity of the gamma-density kernel

The exponential Wronskian is a positive product times a Vandermonde
determinant. Positive row and column factors then give every ordered
minor of the literal gamma-density kernel.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators ContDiff

theorem exponential_wronskian_eq {r : ℕ} (a : Fin r → ℝ) (t : ℝ) :
    wronskian (fun j x => Real.exp (a j * x)) t =
      (∏ j : Fin r, Real.exp (a j * t)) * (Matrix.vandermonde a).det := by
  have hmatrix : jetMatrix (fun j x => Real.exp (a j * x)) t =
      Matrix.of (fun i j : Fin r => Real.exp (a j * t) *
        (Matrix.vandermonde a)ᵀ i j) := by
    ext i j
    change iteratedDeriv i.val (fun x => Real.exp (a j * x)) t =
      Real.exp (a j * t) * (a j) ^ i.val
    rw [iteratedDeriv_exp_const_mul]
    exact mul_comm _ _
  rw [wronskian, hmatrix, Matrix.det_mul_row, Matrix.det_transpose]

theorem exponential_wronskian_pos {r : ℕ} (a : Fin r → ℝ)
    (ha : StrictMono a) (t : ℝ) :
    0 < wronskian (fun j x => Real.exp (a j * x)) t := by
  rw [exponential_wronskian_eq]
  exact mul_pos (Finset.prod_pos fun j _ => Real.exp_pos _) (vandermonde_det_pos ha)

theorem exponential_initialWronskiansNonzero {r : ℕ} (a : Fin r → ℝ)
    (ha : StrictMono a) :
    initialWronskiansNonzero (fun j x => Real.exp (a j * x)) univ := by
  intro k hk t _
  apply (exponential_wronskian_pos (fun j : Fin k => a (j.castLE hk)) _ t).ne'
  intro i j hij
  exact ha hij

/-- The exponential kernel is strictly totally positive on the whole real line. -/
theorem exponential_det_pos {r : ℕ} (a t : Fin r → ℝ)
    (ha : StrictMono a) (ht : StrictMono t) :
    0 < (Matrix.of fun i j : Fin r => Real.exp (a i * t j)).det := by
  have hp := evaluationDet_mul_wronskian_pos isOpen_univ convex_univ
    (fun j x => Real.exp (a j * x))
    (fun j => ((contDiff_const.mul contDiff_id).exp).contDiffOn)
    (exponential_initialWronskiansNonzero a ha) t ht (fun _ => mem_univ _)
    (t := 0) (mem_univ 0)
  have hE := pos_of_mul_pos_left hp (exponential_wronskian_pos a ha 0).le
  rw [← Matrix.det_transpose]
  exact hE

theorem gammaDensity_det_factorization {r : ℕ} (a u : Fin r → ℝ)
    (hupos : ∀ j, 0 < u j) :
    (Matrix.of fun i j : Fin r => gammaDensity (a i) (u j)).det =
      (∏ i : Fin r, (Real.Gamma (a i))⁻¹) *
      ((∏ j : Fin r, Real.exp (-u j) / u j) *
        (Matrix.of fun i j : Fin r => Real.exp (a i * Real.log (u j))).det) := by
  have hmatrix : (Matrix.of fun i j : Fin r => gammaDensity (a i) (u j)) =
      Matrix.of (fun i j : Fin r => (Real.Gamma (a i))⁻¹ *
        ((Real.exp (-u j) / u j) * Real.exp (a i * Real.log (u j)))) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [gammaDensity_eq_exp (a i) (hupos j)]
    ring
  rw [hmatrix]
  calc
    _ = (∏ i : Fin r, (Real.Gamma (a i))⁻¹) *
        (Matrix.of fun i j : Fin r => (Real.exp (-u j) / u j) *
          Real.exp (a i * Real.log (u j))).det :=
      Matrix.det_mul_column (fun i : Fin r => (Real.Gamma (a i))⁻¹)
        (Matrix.of fun i j : Fin r => (Real.exp (-u j) / u j) *
          Real.exp (a i * Real.log (u j)))
    _ = _ := congrArg ((∏ i : Fin r, (Real.Gamma (a i))⁻¹) * ·)
      (Matrix.det_mul_row (fun j : Fin r => Real.exp (-u j) / u j)
        (Matrix.of fun i j : Fin r => Real.exp (a i * Real.log (u j))))

/-- Every minor with strictly increasing positive shape and argument nodes is positive. -/
theorem gammaDensity_det_pos {r : ℕ} (a u : Fin r → ℝ)
    (ha : StrictMono a) (hu : StrictMono u)
    (hapos : ∀ i, 0 < a i) (hupos : ∀ j, 0 < u j) :
    0 < (Matrix.of fun i j : Fin r => gammaDensity (a i) (u j)).det := by
  have hlog : StrictMono (fun j => Real.log (u j)) := by
    intro i j hij
    exact Real.log_lt_log (hupos i) (hu hij)
  rw [gammaDensity_det_factorization a u hupos]
  exact mul_pos
    (Finset.prod_pos fun i _ => inv_pos.mpr (Real.Gamma_pos_of_pos (hapos i)))
    (mul_pos (Finset.prod_pos fun j _ => div_pos (Real.exp_pos _) (hupos j))
      (exponential_det_pos a (fun j => Real.log (u j)) ha hlog))

theorem gammaDensity_transpose_det_pos {r : ℕ} (a u : Fin r → ℝ)
    (ha : StrictMono a) (hu : StrictMono u)
    (hapos : ∀ i, 0 < a i) (hupos : ∀ j, 0 < u j) :
    0 < (Matrix.of fun i j : Fin r => gammaDensity (a j) (u i)).det := by
  rw [← Matrix.det_transpose]
  exact gammaDensity_det_pos a u ha hu hapos hupos

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaConvolutionWeights.lean =====
section
/-!
# Integrability for the literal gamma convolution

All integrals use Lebesgue measure restricted to the positive half-line.
The separable majorant is a sum of two ordinary gamma moments, so every
Fubini hypothesis used by the determinant composition is proved here.
-/


namespace KVZGamma

open MeasureTheory Set Real

noncomputable section

private theorem gamma_moment_integrand (a d : ℝ) {u : ℝ} (hu : 0 < u) :
    gammaDensity a u * u ^ d = exp (-u) * u ^ (a + d - 1) / Gamma a := by
  change (u ^ (a - 1) * exp (-u) / Gamma a) * u ^ d =
    exp (-u) * u ^ (a + d - 1) / Gamma a
  rw [show a + d - 1 = (a - 1) + d by ring, rpow_add hu]
  ring

/-- The combined exponent is the only integrability condition needed for
this literal moment formula. -/
theorem gamma_moment_integrable {a d : ℝ} (had : 0 < a + d) :
    Integrable (fun u => gammaDensity a u * u ^ d)
      (volume.restrict (Ioi 0)) := by
  have hbase : Integrable (fun u : ℝ => exp (-u) * u ^ (a + d - 1))
      (volume.restrict (Ioi 0)) := GammaIntegral_convergent had
  apply (hbase.div_const (Gamma a)).congr
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
    (gamma_moment_integrand a d hu).symm

theorem gamma_moment_integral {a d : ℝ} (had : 0 < a + d) :
    (∫ u in Ioi 0, gammaDensity a u * u ^ d) = Gamma (a + d) / Gamma a := by
  calc
    _ = ∫ u in Ioi 0, exp (-u) * u ^ (a + d - 1) / Gamma a :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => gamma_moment_integrand a d hu
    _ = (∫ u in Ioi 0, exp (-u) * u ^ (a + d - 1)) / Gamma a :=
      integral_div _ _
    _ = _ := by rw [← Gamma_eq_integral had]

theorem gamma_density_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (gammaDensity a) (volume.restrict (Ioi 0)) := by
  simpa only [rpow_zero, mul_one] using
    (gamma_moment_integrable (a := a) (d := 0) (by simpa using ha))

/-- A uniform power bound that works for every nonnegative real exponent. -/
theorem convolution_weight_bound {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u) :
    (1 + u) ^ δ ≤ (2 : ℝ) ^ δ * (1 + u ^ δ) := by
  have htwo : 0 ≤ (2 : ℝ) ^ δ := rpow_nonneg (by norm_num) _
  have hupow : 0 ≤ u ^ δ := rpow_nonneg hu.le _
  by_cases hu1 : u ≤ 1
  · calc
      (1 + u) ^ δ ≤ (2 : ℝ) ^ δ :=
        rpow_le_rpow (by linarith) (by linarith) hδ
      _ ≤ (2 : ℝ) ^ δ * (1 + u ^ δ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show 1 ≤ 1 + u ^ δ by linarith) htwo
  · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
    calc
      (1 + u) ^ δ ≤ (2 * u) ^ δ :=
        rpow_le_rpow (by linarith) (by linarith) hδ
      _ = (2 : ℝ) ^ δ * u ^ δ := mul_rpow (by norm_num) hu.le
      _ ≤ (2 : ℝ) ^ δ * (1 + u ^ δ) :=
        mul_le_mul_of_nonneg_left (by linarith) htwo

/-- The one-variable majorant needed for every expanded determinant term. -/
theorem gamma_weight_integrable {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    Integrable (fun u => gammaDensity a u * (1 + u) ^ δ)
      (volume.restrict (Ioi 0)) := by
  have hzero := gamma_density_integrable ha
  have hmoment := gamma_moment_integrable (a := a) (d := δ)
    (add_pos_of_pos_of_nonneg ha hδ)
  have hm : AEStronglyMeasurable (fun u => gammaDensity a u * (1 + u) ^ δ)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun u : ℝ => u ^ (a - 1) * exp (-u) / Gamma a * (1 + u) ^ δ)
    fun_prop
  apply ((hzero.add hmoment).const_mul ((2 : ℝ) ^ δ)).mono' hm
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  change 0 < u at hu
  have hg := gammaDensity_nonneg ha hu
  have hw : 0 ≤ (1 + u) ^ δ := rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (mul_nonneg hg hw)]
  calc
    _ ≤ gammaDensity a u * ((2 : ℝ) ^ δ * (1 + u ^ δ)) :=
      mul_le_mul_of_nonneg_left (convolution_weight_bound hδ hu) hg
    _ = _ := by
      dsimp only [Pi.add_apply]
      ring

theorem powerKernel_le_product_weights {δ u v : ℝ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hv : 0 < v) :
    powerKernel δ u v ≤ (1 + u) ^ δ * (1 + v) ^ δ := by
  unfold powerKernel
  calc
    (u + v) ^ δ ≤ ((1 + u) * (1 + v)) ^ δ :=
      rpow_le_rpow (add_pos hu hv).le (by nlinarith [mul_pos hu hv]) hδ
    _ = _ := mul_rpow (by linarith) (by linarith)

/-- Pairwise integrability for the first determinant composition. -/
theorem gamma_power_integrable {a δ v : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hv : 0 < v) :
    Integrable (fun u => gammaDensity a u * powerKernel δ u v)
      (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun u => gammaDensity a u * powerKernel δ u v)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun u : ℝ =>
      u ^ (a - 1) * exp (-u) / Gamma a * (u + v) ^ δ)
    fun_prop
  apply ((gamma_weight_integrable ha hδ.le).mul_const ((1 + v) ^ δ)).mono' hm
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  have hg := gammaDensity_nonneg ha hu
  have hp : 0 ≤ powerKernel δ u v := rpow_nonneg (add_pos hu hv).le _
  rw [Real.norm_of_nonneg (mul_nonneg hg hp)]
  calc
    _ ≤ gammaDensity a u * ((1 + u) ^ δ * (1 + v) ^ δ) :=
      mul_le_mul_of_nonneg_left (powerKernel_le_product_weights hδ.le hu hv) hg
    _ = _ := by ring

/-- Absolute integrability on the actual two-dimensional positive domain. -/
theorem gamma_product_integrable {a b δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    Integrable (fun p : ℝ × ℝ =>
      gammaDensity a p.1 * powerKernel δ p.1 p.2 * gammaDensity b p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      gammaDensity a p.1 * powerKernel δ p.1 p.2 * gammaDensity b p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun p : ℝ × ℝ =>
      p.1 ^ (a - 1) * exp (-p.1) / Gamma a * (p.1 + p.2) ^ δ *
        (p.2 ^ (b - 1) * exp (-p.2) / Gamma b))
    fun_prop
  apply ((gamma_weight_integrable ha hδ.le).mul_prod
    (gamma_weight_integrable hb hδ.le)).mono' hm
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_
  have hga := gammaDensity_nonneg ha hp.1
  have hgb := gammaDensity_nonneg hb hp.2
  have hpow : 0 ≤ powerKernel δ p.1 p.2 := rpow_nonneg (add_pos hp.1 hp.2).le _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hga hpow) hgb)]
  calc
    _ ≤ gammaDensity a p.1 * ((1 + p.1) ^ δ * (1 + p.2) ^ δ) * gammaDensity b p.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (powerKernel_le_product_weights hδ.le hp.1 hp.2) hga) hgb
    _ = _ := by ring

/-- Pairwise integrability for the second determinant composition. -/
theorem gamma_half_integrable {a b δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    Integrable (fun v => gammaDensity b v *
      ∫ u in Ioi 0, gammaDensity a u * powerKernel δ u v)
      (volume.restrict (Ioi 0)) := by
  have hprod := gamma_product_integrable ha hb hδ
  convert hprod.integral_prod_right using 1
  funext v
  dsimp only
  rw [integral_mul_const]
  ring

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaConvolutionBeta.lean =====
section
/-!
# The real beta identity and the literal gamma-density convolution

The real scaled beta integral is obtained from Mathlib's complex identity
through the injective real embedding. The density convolution is then an
identity of the actual positive-domain integrals.
-/


namespace KVZGamma

open MeasureTheory Set Real

noncomputable section

theorem scaled_beta_integral {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (∫ t in (0 : ℝ)..s, t ^ (a - 1) * (s - t) ^ (b - 1)) =
      s ^ (a + b - 1) * (Gamma a * Gamma b / Gamma (a + b)) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    (∫ t in (0 : ℝ)..s, ((t ^ (a - 1) * (s - t) ^ (b - 1) : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..s,
          (t : ℂ) ^ ((a : ℂ) - 1) * ((s : ℂ) - t) ^ ((b : ℂ) - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : 0 ≤ t ∧ t ≤ s := by
        simpa only [uIcc_of_le hs.le, mem_Icc] using ht
      dsimp only
      rw [Complex.ofReal_mul, Complex.ofReal_cpow ht'.1 (a - 1),
        Complex.ofReal_cpow (sub_nonneg.mpr ht'.2) (b - 1)]
      push_cast; rfl
    _ = (s : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) *
        Complex.betaIntegral (a : ℂ) (b : ℂ) :=
      Complex.betaIntegral_scaled _ _ hs
    _ = (s : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) *
        (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) /
          Complex.Gamma ((a : ℂ) + (b : ℂ))) := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb)]
    _ = ((s ^ (a + b - 1) * (Gamma a * Gamma b / Gamma (a + b)) : ℝ) : ℂ) := by
      have hpow : (s : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) =
          ((s ^ (a + b - 1) : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one] using
          (Complex.ofReal_cpow hs.le (a + b - 1)).symm
      rw [hpow, ← Complex.ofReal_add a b, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast; rfl

/-- The forward convolution of two literal gamma densities is the density
with the sum of their positive shape parameters. -/
theorem gamma_density_convolution {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (∫ t in (0 : ℝ)..s, gammaDensity a t * gammaDensity b (s - t)) =
      gammaDensity (a + b) s := by
  have hi (t : ℝ) : gammaDensity a t * gammaDensity b (s - t) =
      (exp (-s) / (Gamma a * Gamma b)) * (t ^ (a - 1) * (s - t) ^ (b - 1)) := by
    have he : exp (-t) * exp (-(s - t)) = exp (-s) := by
      rw [← exp_add]
      congr 1
      ring
    change (t ^ (a - 1) * exp (-t) / Gamma a) *
        ((s - t) ^ (b - 1) * exp (-(s - t)) / Gamma b) = _
    calc
      _ = (t ^ (a - 1) * (s - t) ^ (b - 1)) *
          (exp (-t) * exp (-(s - t))) / (Gamma a * Gamma b) := by ring
      _ = _ := by rw [he]; ring
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul, scaled_beta_integral ha hb hs]
  change (exp (-s) / (Gamma a * Gamma b)) *
      (s ^ (a + b - 1) * (Gamma a * Gamma b / Gamma (a + b))) =
    s ^ (a + b - 1) * exp (-s) / Gamma (a + b)
  field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hb).ne',
    (Gamma_pos_of_pos (add_pos ha hb)).ne']

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaConvolution.lean =====
section
/-!
# The double positive-domain gamma moment

A volume-preserving linear shear changes the positive quadrant into the
region `0 < t < s`. The checked beta identity evaluates the inner density
convolution, and the remaining integral is an ordinary gamma moment.
-/


namespace KVZGamma

open MeasureTheory Set Real

noncomputable section

private def gammaShear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).trans
    (MeasurableEquiv.shearSubRight ℝ)

private theorem gammaShear_apply (p : ℝ × ℝ) : gammaShear p = (p.2, p.1 - p.2) := rfl

private theorem gammaShear_preserving :
    MeasurePreserving gammaShear
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  exact measurePreserving_prod_sub_swap volume volume

private theorem gamma_product_integral {a b δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (∫ p : ℝ × ℝ,
      gammaDensity a p.1 * powerKernel δ p.1 p.2 * gammaDensity b p.2
      ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      Gamma (a + b + δ) / Gamma (a + b) := by
  let K : ℝ × ℝ → ℝ := fun p =>
    gammaDensity a p.1 * powerKernel δ p.1 p.2 * gammaDensity b p.2
  let Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let H : ℝ → ℝ := fun s => s ^ δ *
    ∫ t in (0 : ℝ)..s, gammaDensity a t * gammaDensity b (s - t)
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have hK : Integrable K
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    gamma_product_integrable ha hb hδ
  have hKI : Integrable (Q.indicator K) ((volume : Measure ℝ).prod volume) := by
    rw [integrable_indicator_iff hQ]
    simpa only [IntegrableOn, Measure.prod_restrict] using hK
  have hKIcomp := gammaShear_preserving.integrable_comp_of_integrable hKI
  have hinner (s : ℝ) :
      (∫ t : ℝ, Q.indicator K (t, s - t)) = (Ioi 0).indicator H s := by
    have hpoint (t : ℝ) : Q.indicator K (t, s - t) =
        (Ioo 0 s).indicator
          (fun t => s ^ δ * (gammaDensity a t * gammaDensity b (s - t))) t := by
      by_cases ht : t ∈ Ioo 0 s
      · have hpos : (t, s - t) ∈ Q := ⟨ht.1, sub_pos.mpr ht.2⟩
        rw [indicator_of_mem hpos, indicator_of_mem ht]
        change gammaDensity a t * (t + (s - t)) ^ δ * gammaDensity b (s - t) =
          s ^ δ * (gammaDensity a t * gammaDensity b (s - t))
        rw [show t + (s - t) = s by ring]
        ring
      · have hnot : (t, s - t) ∉ Q := by
          intro h
          exact ht ⟨h.1, sub_pos.mp h.2⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem ht]
    simp_rw [hpoint]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    by_cases hs : 0 < s
    · rw [indicator_of_mem (s := Ioi (0 : ℝ)) hs]
      dsimp [H]
      rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) hs]
      have he : Ioo (0 : ℝ) s = ∅ := Ioo_eq_empty_of_le (le_of_not_gt hs)
      simp [he]
  calc
    (∫ p : ℝ × ℝ, K p
      ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
        ∫ p : ℝ × ℝ, Q.indicator K p ∂(volume : Measure ℝ).prod volume := by
      rw [Measure.prod_restrict, integral_indicator hQ]
    _ = ∫ p : ℝ × ℝ, Q.indicator K (gammaShear p)
        ∂(volume : Measure ℝ).prod volume :=
      (gammaShear_preserving.integral_comp gammaShear.measurableEmbedding _).symm
    _ = ∫ s : ℝ, ∫ t : ℝ, Q.indicator K (t, s - t) := by
      simpa only [Function.comp_apply, gammaShear_apply] using
        (integral_prod ((Q.indicator K) ∘ gammaShear) hKIcomp)
    _ = ∫ s : ℝ, (Ioi 0).indicator H s :=
      integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = ∫ s in Ioi 0, H s := integral_indicator measurableSet_Ioi
    _ = ∫ s in Ioi 0, gammaDensity (a + b) s * s ^ δ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp [H]
      rw [gamma_density_convolution ha hb hs]
      ring
    _ = Gamma (a + b + δ) / Gamma (a + b) :=
      gamma_moment_integral (add_pos (add_pos ha hb) hδ)

/-- The exact double-domain identity used by the determinant composition.
Both gamma densities and the power kernel are their literal source formulas;
all integration is against volume restricted to the positive half-line. -/
theorem gamma_double_integral {a b δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (∫ v in Ioi 0, gammaDensity b v *
      ∫ u in Ioi 0, gammaDensity a u * powerKernel δ u v) =
      Gamma (a + b + δ) / Gamma (a + b) := by
  have hprod := gamma_product_integrable ha hb hδ
  calc
    _ = ∫ p : ℝ × ℝ,
        gammaDensity a p.1 * powerKernel δ p.1 p.2 * gammaDensity b p.2
        ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
      rw [integral_prod_symm _ hprod]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        dsimp only
        rw [integral_mul_const]
        ring
    _ = _ := gamma_product_integral ha hb hδ

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGammaCompositionGamma.lean =====
section
/-!
# Two integral compositions give the gamma quotient

The gamma density and power kernel are the literal scalar functions. Their
proved integral identity identifies the composition with the gamma quotient.
The determinant identity transfers both strict signs and the integer rank
cutoff without an assumed total-positivity composition theorem.
-/


namespace KVZGamma

open MeasureTheory Matrix Set
open scoped BigOperators

noncomputable section

/-- The first of the two positive-half-line integral transforms. -/
def halfKernel (δ a v : ℝ) : ℝ :=
  ∫ u, gammaDensity a u * powerKernel δ u v ∂volume.restrict (Ioi 0)

theorem halfKernel_eq (δ a v : ℝ) : halfKernel δ a v =
    ∫ u, gammaDensity a u * powerKernel δ u v ∂volume.restrict (Ioi 0) := by
  simp only [halfKernel]

/-- The unshifted source kernel, with positive denominator arguments. -/
def gammaQuotient (δ x y : ℝ) : ℝ := Real.Gamma (x + y + δ) / Real.Gamma (x + y)

theorem gammaQuotient_eq (δ x y : ℝ) : gammaQuotient δ x y =
    Real.Gamma (x + y + δ) / Real.Gamma (x + y) := by
  simp only [gammaQuotient]

theorem halfKernel_det_mul_signature_pos {r : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x v : Fin r → ℝ) (hx : StrictMono x) (hv : StrictMono v)
    (hxpos : ∀ i, 0 < x i) (hvpos : ∀ j, 0 < v j)
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) :
    0 < Matrix.det (Matrix.of fun i j => halfKernel δ (x i) (v j)) * powerSignature δ r := by
  have hp := integral_composition_strict_sign
    (fun i u => gammaDensity (x i) u) (fun j u => powerKernel δ u (v j))
    (powerSignature δ r)
    (fun i j => gamma_power_integrable (a := x i) (δ := δ) (v := v j)
      (hxpos i) hδ (hvpos j)) ?_
  · simpa only [halfKernel, mul_comm] using hp
  · intro t ht hmono
    have hA : 0 < functionDet (fun i u => gammaDensity (x i) u) t :=
      gammaDensity_det_pos x t hx hmono hxpos ht
    have hB : 0 < functionDet (fun j u => powerKernel δ u (v j)) t *
        powerSignature δ r := by
      have heq : functionDet (fun j u => powerKernel δ u (v j)) t =
          Matrix.det (Matrix.of fun i j => powerKernel δ (t i) (v j)) := by
        exact Matrix.det_transpose (Matrix.of fun i j => powerKernel δ (t i) (v j))
      rw [heq]
      exact powerKernel_det_mul_signature_pos δ t v hmono hv ht hvpos hfall
    convert mul_pos hA hB using 1 <;> first | ring | rfl

/-- The exact all-order signed minor of the gamma quotient on positive nodes. -/
theorem gammaQuotient_det_mul_signature_pos {r : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ j, 0 < y j)
    (hfall : ∀ i : Fin r, falling δ i.val ≠ 0) :
    0 < Matrix.det (Matrix.of fun i j => gammaQuotient δ (x i) (y j)) *
      powerSignature δ r := by
  have hp := integral_composition_strict_sign
    (fun i v => gammaDensity (y i) v) (fun j v => halfKernel δ (x j) v)
    (powerSignature δ r)
    (fun i j => gamma_half_integrable (a := x j) (b := y i) (δ := δ)
      (hxpos j) (hypos i) hδ) ?_
  · have heq : (Matrix.of fun i j =>
        ∫ v, gammaDensity (y i) v * halfKernel δ (x j) v ∂volume.restrict (Ioi 0)) =
        (Matrix.of fun i j => gammaQuotient δ (x i) (y j))ᵀ := by
      ext i j
      exact gamma_double_integral (a := x j) (b := y i) (δ := δ)
        (hxpos j) (hypos i) hδ
    rw [heq, Matrix.det_transpose] at hp
    simpa only [mul_comm] using hp
  · intro t ht hmono
    have hA : 0 < functionDet (fun i v => gammaDensity (y i) v) t :=
      gammaDensity_det_pos y t hy hmono hypos ht
    have hB : 0 < functionDet (fun j v => halfKernel δ (x j) v) t *
        powerSignature δ r :=
      halfKernel_det_mul_signature_pos δ hδ x t hx hmono hxpos ht hfall
    convert mul_pos hA hB using 1 <;> first | ring | rfl

/-- The first transform retains the integer power kernel's finite rank. -/
theorem halfKernel_nat_det_eq_zero {r m : ℕ} (hm : 0 < m) (hr : m + 1 < r)
    (x v : Fin r → ℝ) (hxpos : ∀ i, 0 < x i) (hvpos : ∀ j, 0 < v j) :
    Matrix.det (Matrix.of fun i j => halfKernel (m : ℝ) (x i) (v j)) = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply integral_composition_det_eq_zero
    (fun i u => gammaDensity (x i) u) (fun j u => powerKernel (m : ℝ) u (v j))
    (fun i j => gamma_power_integrable (a := x i) (δ := (m : ℝ)) (v := v j)
      (hxpos i) hm' (hvpos j))
  intro t _
  have hz : functionDet (fun j u => powerKernel (m : ℝ) u (v j)) t = 0 := by
    have heq : functionDet (fun j u => powerKernel (m : ℝ) u (v j)) t =
        Matrix.det (Matrix.of fun i j => powerKernel (m : ℝ) (t i) (v j)) :=
      Matrix.det_transpose (Matrix.of fun i j => powerKernel (m : ℝ) (t i) (v j))
    rw [heq]
    exact powerKernel_nat_det_eq_zero hr t v
  rw [hz, mul_zero]

/-- Every larger integer-parameter minor vanishes, including repeated and
unordered positive node tuples. -/
theorem gammaQuotient_nat_det_eq_zero {r m : ℕ} (hm : 0 < m) (hr : m + 1 < r)
    (x y : Fin r → ℝ) (hxpos : ∀ i, 0 < x i) (hypos : ∀ j, 0 < y j) :
    Matrix.det (Matrix.of fun i j => gammaQuotient (m : ℝ) (x i) (y j)) = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz := integral_composition_det_eq_zero
    (fun i v => gammaDensity (y i) v) (fun j v => halfKernel (m : ℝ) (x j) v)
    (fun i j => gamma_half_integrable (a := x j) (b := y i) (δ := (m : ℝ))
      (hxpos j) (hypos i) hm') ?_
  · have heq : (Matrix.of fun i j =>
        ∫ v, gammaDensity (y i) v * halfKernel (m : ℝ) (x j) v
          ∂volume.restrict (Ioi 0)) =
        (Matrix.of fun i j => gammaQuotient (m : ℝ) (x i) (y j))ᵀ := by
      ext i j
      exact gamma_double_integral (a := x j) (b := y i) (δ := (m : ℝ))
        (hxpos j) (hypos i) hm'
    rwa [heq, Matrix.det_transpose] at hz
  · intro t ht
    have hB : functionDet (fun j v => halfKernel (m : ℝ) (x j) v) t = 0 :=
      halfKernel_nat_det_eq_zero hm hr x t hxpos ht
    rw [hB, mul_zero]

end

end KVZGamma
end

-- ===== from lean/Conjectures/KVZGamma.lean =====
section
/-!
# All-order sign regularity of the source gamma quotient

The source parameters and arbitrary real node grids are retained. Positivity
is required only for the denominator arguments `d + x_i + y_j`. A translation
splits those arguments into positive nodes, so the integral proof covers the
whole stated domain. Noninteger parameters give strict signs at every order;
positive integer differences give the exact rank cutoff.
-/


namespace KVZGamma

open Matrix Set
open scoped BigOperators

noncomputable section

/-- The literal shifted gamma quotient from the source. -/
def sourceKernel (c d x y : ℝ) : ℝ := Real.Gamma (c + x + y) / Real.Gamma (d + x + y)

theorem sourceKernel_eq (c d x y : ℝ) : sourceKernel c d x y =
    Real.Gamma (c + x + y) / Real.Gamma (d + x + y) := by
  simp only [sourceKernel]

/-- Positive denominator sums can be split into two strictly ordered positive
tuples without changing any sum. -/
theorem positive_translation {r : ℕ} (hr : 0 < r) (d : ℝ)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    ∃ a b : Fin r → ℝ, StrictMono a ∧ StrictMono b ∧
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      ∀ i j, a i + b j = d + x i + y j := by
  let z : Fin r := ⟨0, hr⟩
  let e : ℝ := (d + x z + y z) / 2
  let a : Fin r → ℝ := fun i => x i - x z + e
  let b : Fin r → ℝ := fun j => y j - y z + e
  have he : 0 < e := div_pos (hargs z z) (by norm_num)
  have hz (i : Fin r) : z ≤ i := Nat.zero_le i.val
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [a]
    linarith [hx hij]
  · intro i j hij
    dsimp [b]
    linarith [hy hij]
  · intro i
    dsimp [a]
    linarith [hx.monotone (hz i)]
  · intro j
    dsimp [b]
    linarith [hy.monotone (hz j)]
  · intro i j
    dsimp [a, b, e]
    ring

theorem sourceKernel_eq_gammaQuotient {c d x y a b : ℝ}
    (hsum : a + b = d + x + y) :
    sourceKernel c d x y = gammaQuotient (c - d) a b := by
  have hnum : a + b + (c - d) = c + x + y := by rw [hsum]; ring
  unfold sourceKernel gammaQuotient
  rw [hnum, hsum]

/-- The exact source signature on every ordered grid in the full domain. -/
theorem source_det_mul_signature_pos {r : ℕ} (c d : ℝ) (hcd : d < c)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j)
    (hfall : ∀ i : Fin r, falling (c - d) i.val ≠ 0) :
    0 < Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
      powerSignature (c - d) r := by
  by_cases hr : r = 0
  · subst r
    simp [Matrix.det_isEmpty, powerSignature]
  · obtain ⟨a, b, ha, hb, hapos, hbpos, hsum⟩ :=
      positive_translation (Nat.pos_of_ne_zero hr) d x y hx hy hargs
    have hmatrix : (Matrix.of fun i j => sourceKernel c d (x i) (y j)) =
        Matrix.of (fun i j => gammaQuotient (c - d) (a i) (b j)) := by
      ext i j
      exact sourceKernel_eq_gammaQuotient (hsum i j)
    rw [hmatrix]
    exact gammaQuotient_det_mul_signature_pos (c - d) (sub_pos.mpr hcd)
      a b ha hb hapos hbpos hfall

/-- Every order is strict when the positive parameter difference is not an
integer. The signature is independent of the chosen ordered grid. -/
theorem source_noninteger_all_orders {r : ℕ} (c d : ℝ) (hcd : d < c)
    (hnot : ∀ m : ℕ, c - d ≠ m) (x y : Fin r → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    0 < Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
      powerSignature (c - d) r :=
  source_det_mul_signature_pos c d hcd x y hx hy hargs
    (fun i => falling_ne_zero hnot i.val)

/-- For a positive integer difference, every minor through order `m+1`
has the alternating source signature. -/
theorem source_integer_strict {r m : ℕ} (c d : ℝ) (hcd : d < c)
    (hdiff : c - d = (m : ℝ)) (hr : r ≤ m + 1) (x y : Fin r → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    0 < Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
      (-1 : ℝ) ^ (r.choose 2) := by
  have hfall : ∀ i : Fin r, falling (c - d) i.val ≠ 0 := by
    intro i
    rw [hdiff]
    exact (falling_nat_pos (by omega : i.val ≤ m)).ne'
  have hp := source_det_mul_signature_pos c d hcd x y hx hy hargs hfall
  rw [hdiff] at hp
  have hsig := powerSignature_nat_mul_sign_pos hr
  have hmul : 0 <
      (Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
        (-1 : ℝ) ^ (r.choose 2)) *
      (powerSignature (m : ℝ) r * powerSignature (m : ℝ) r) := by
    convert mul_pos hp hsig using 1 <;> first | ring | rfl
  exact pos_of_mul_pos_left hmul (mul_self_nonneg _)

/-- Every larger minor vanishes for a positive integer parameter difference. -/
theorem source_integer_rank_cutoff {r m : ℕ} (c d : ℝ) (hcd : d < c)
    (hdiff : c - d = (m : ℝ)) (hr : m + 1 < r) (x y : Fin r → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) = 0 := by
  have hm : 0 < m := by
    have hm' : (0 : ℝ) < m := by rw [← hdiff]; exact sub_pos.mpr hcd
    exact_mod_cast hm'
  obtain ⟨a, b, _ha, _hb, hapos, hbpos, hsum⟩ :=
    positive_translation (by omega : 0 < r) d x y hx hy hargs
  have hmatrix : (Matrix.of fun i j => sourceKernel c d (x i) (y j)) =
      Matrix.of (fun i j => gammaQuotient (m : ℝ) (a i) (b j)) := by
    ext i j
    simpa only [Matrix.of_apply, hdiff] using
      sourceKernel_eq_gammaQuotient (c := c) (hsum i j)
  rw [hmatrix]
  exact gammaQuotient_nat_det_eq_zero hm hr a b hapos hbpos

/-- A single all-order statement records both exhaustive parameter branches. -/
theorem source_sign_regularity (c d : ℝ) (hcd : d < c) :
    (∀ r : ℕ, ∀ x y : Fin r → ℝ, StrictMono x → StrictMono y →
      (∀ i j, 0 < d + x i + y j) →
      (∀ m : ℕ, c - d ≠ m) →
      0 < Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
        powerSignature (c - d) r) ∧
    (∀ m r : ℕ, c - d = (m : ℝ) → ∀ x y : Fin r → ℝ,
      StrictMono x → StrictMono y → (∀ i j, 0 < d + x i + y j) →
      (r ≤ m + 1 →
        0 < Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) *
          (-1 : ℝ) ^ (r.choose 2)) ∧
      (m + 1 < r →
        Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j)) = 0)) := by
  constructor
  · intro r x y hx hy hargs hnot
    exact source_noninteger_all_orders c d hcd hnot x y hx hy hargs
  · intro m r hdiff x y hx hy hargs
    exact ⟨fun hr => source_integer_strict c d hcd hdiff hr x y hx hy hargs,
      fun hr => source_integer_rank_cutoff c d hcd hdiff hr x y hx hy hargs⟩

private theorem real_sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) :
    Real.sign a = Real.sign b := by
  rcases mul_pos_iff.mp h with hpos | hneg
  · rw [Real.sign_of_pos hpos.1, Real.sign_of_pos hpos.2]
  · rw [Real.sign_of_neg hneg.1, Real.sign_of_neg hneg.2]

/-- The sign of every source minor equals the explicit parameter signature,
including the zero branch at each positive integer difference. -/
theorem source_exact_signature {r : ℕ} (c d : ℝ) (hcd : d < c)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    Real.sign (Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j))) =
      Real.sign (powerSignature (c - d) r) := by
  classical
  by_cases hnot : ∀ m : ℕ, c - d ≠ (m : ℝ)
  · exact real_sign_eq_of_mul_pos
      (source_noninteger_all_orders c d hcd hnot x y hx hy hargs)
  · push Not at hnot
    obtain ⟨m, hdiff⟩ := hnot
    by_cases hr : r ≤ m + 1
    · have hdet := real_sign_eq_of_mul_pos
        (source_integer_strict c d hcd hdiff hr x y hx hy hargs)
      have hsignature := real_sign_eq_of_mul_pos
        (powerSignature_nat_mul_sign_pos hr)
      rw [hdiff]
      exact hdet.trans hsignature.symm
    · have hlt : m + 1 < r := Nat.lt_of_not_ge hr
      rw [source_integer_rank_cutoff c d hcd hdiff hlt x y hx hy hargs,
        hdiff, powerSignature_nat_eq_zero hlt]

/-- At order three the parameter polynomial is exactly `δ²(1-δ)`. -/
theorem source_third_order_signature (c d : ℝ) (hcd : d < c)
    (x y : Fin 3 → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hargs : ∀ i j, 0 < d + x i + y j) :
    Real.sign (Matrix.det (Matrix.of fun i j => sourceKernel c d (x i) (y j))) =
      Real.sign ((c - d)^2 * (1 - (c - d))) := by
  rw [source_exact_signature c d hcd x y hx hy hargs, powerSignature_three]

end

end KVZGamma
end

open Prove2MeGammaQuotientSign

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

theorem kvz_matchesSign_of_sign_eq {a b : ℝ} (h : Real.sign a = Real.sign b) :
    Prove2MeGammaQuotientSign.MatchesSign a b := by
  have hn : (-1 : ℝ) ≠ 0 := by norm_num
  have hp : (1 : ℝ) ≠ 0 := by norm_num
  have hpn : (1 : ℝ) ≠ -1 := by norm_num
  rcases lt_trichotomy a 0 with ha | ha | ha <;>
    rcases lt_trichotomy b 0 with hb | hb | hb
  · exact ⟨⟨fun h' => absurd h' ha.ne, fun h' => absurd h' hb.ne⟩,
      ⟨fun h' => absurd h' (not_lt.mpr ha.le), fun h' => absurd h' (not_lt.mpr hb.le)⟩,
      ⟨fun _ => hb, fun _ => ha⟩⟩
  · rw [Real.sign_of_neg ha, hb, Real.sign_zero] at h; exact absurd h hn
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb] at h; exact absurd h.symm hpn
  · rw [ha, Real.sign_zero, Real.sign_of_neg hb] at h; exact absurd h.symm hn
  · subst ha; subst hb
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · rw [ha, Real.sign_zero, Real.sign_of_pos hb] at h; exact absurd h.symm hp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb] at h; exact absurd h hpn
  · rw [Real.sign_of_pos ha, hb, Real.sign_zero] at h; exact absurd h hp
  · exact ⟨⟨fun h' => absurd h' ha.ne', fun h' => absurd h' hb.ne'⟩,
      ⟨fun _ => hb, fun _ => ha⟩,
      ⟨fun h' => absurd h' (not_lt.mpr ha.le), fun h' => absurd h' (not_lt.mpr hb.le)⟩⟩

theorem kvz_signature_eq (r : ℕ) (d : ℝ) :
    Prove2MeGammaQuotientSign.signature r d = KVZGamma.powerSignature d r := by
  unfold Prove2MeGammaQuotientSign.signature KVZGamma.powerSignature KVZGamma.falling
  rw [Nat.choose_two_right, Fin.prod_univ_eq_prod_range (fun i => (descPochhammer ℝ i).eval d) r]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [descPochhammer_eval_eq_prod_range]

theorem solution (d : ℝ) (hd : 0 < d) (r : ℕ) (hr : 0 < r)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hpositive : ∀ i j, 0 < x i + y j) :
    MatchesSign (kernelMatrix d x y).det (signature r d) := by
  have hmat : kernelMatrix d x y =
      Matrix.of fun i j => KVZGamma.sourceKernel d 0 (x i) (y j) := by
    ext i j
    simp only [kernelMatrix, KVZGamma.sourceKernel, Matrix.of_apply, zero_add]
    rw [add_comm (x i + y j) d, add_assoc]
  have h := KVZGamma.source_exact_signature d 0 hd x y hx hy
    (fun i j => by simpa only [zero_add] using hpositive i j)
  rw [sub_zero] at h
  rw [hmat, kvz_signature_eq]
  exact kvz_matchesSign_of_sign_eq h
