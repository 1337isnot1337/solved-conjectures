import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Xie–Xu ultra-log-concavity across two elementary matroid quotients

Formalization of `results/xie-xu-matroid-quotients/proof.md`
(see `results/xie-xu-matroid-quotients/FORMALIZATION.md`).

* `xie_xu_quotient_chain`: for elementary quotients `M → H → Nᵢ` on `n` points (rank-difference
  definition with Mathlib's `Matroid.eRk`), positive weights, and the marker construction,
  `k(n+1-k) I_k² ≥ (k+1)(n+2-k) I_{k-1} I_{k+1}` for `1 ≤ k ≤ n`;
  `xie_xu_quotient_chain_binomial` is the same statement divided by binomial coefficients.
* `xie_xu_quotient_chain_conj17(_binomial)`: the normalization by `n + s`, all `1 ≤ k ≤ n+s-1`.
* `xie_xu_grouped_pair(_binomial)`: the special case of a matroid with two independent elements
  grouped into one item.
* `feasible_isAdditive2Matroid`: the marker system is an additive 2-matroid.

Two published facts about Lorentzian polynomials are not in Mathlib; they enter only as the
explicit hypotheses `IndepPolyLorentzian` and `ComplPolyLorentzian`.  Everything else (the
one-point extension of a quotient, the Hessian determinant computation, the complementary
polynomial bookkeeping, the addition of the comparisons and the AM–GM step) is proved.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace XieXuMatroidQuotients

open Finset
open scoped Classical

noncomputable section

/-! ## Part 1. Quadratic forms with at most one positive eigenvalue -/

/-- The bilinear form `uᵀ Q v` of a real `3 × 3` matrix. -/
def bil (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * Q i j * v j

/-- `Q` admits no two-dimensional subspace on which its quadratic form is positive definite
(reverse Cauchy–Schwarz form).  It follows from having at most one positive eigenvalue
(`atMostOnePositive_of_eig`). -/
def AtMostOnePositive (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, 0 < bil Q u u → bil Q u u * bil Q v v ≤ bil Q u v ^ 2

lemma bil_explicit (A B C D E : ℝ) (u v : Fin 3 → ℝ) :
    bil !![A, B, C; B, D, E; C, E, 0] u v =
      u 0 * (A * v 0 + B * v 1 + C * v 2) + u 1 * (B * v 0 + D * v 1 + E * v 2)
        + u 2 * (C * v 0 + E * v 1) := by
  simp [bil, Fin.sum_univ_three]
  ring

/-- The determinant inequality for a symmetric matrix with vanishing last diagonal entry. -/
theorem det_ineq_of_atMostOnePositive (A B C D E : ℝ)
    (h : AtMostOnePositive !![A, B, C; B, D, E; C, E, 0]) :
    A * E ^ 2 + D * C ^ 2 ≤ 2 * B * C * E := by
  by_contra hcon
  push Not at hcon
  set q := A * E ^ 2 + D * C ^ 2 - 2 * B * C * E with hq
  have hqpos : 0 < q := by rw [hq]; linarith
  set X := A * (B * E - C * D) ^ 2 - 2 * B * (B * E - C * D) * (A * E - B * C)
      + D * (A * E - B * C) ^ 2 with hX
  -- choose the scalar μ
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, 0 < μ ^ 2 * X - 2 * μ * q := by
    by_cases hX0 : 0 ≤ X
    · exact ⟨-1, by nlinarith⟩
    · push Not at hX0
      refine ⟨q / X, ?_⟩
      have hXne : X ≠ 0 := ne_of_lt hX0
      have : (q / X) ^ 2 * X - 2 * (q / X) * q = -(q ^ 2 / X) := by
        field_simp
        ring
      rw [this]
      have : q ^ 2 / X < 0 := div_neg_of_pos_of_neg (by positivity) hX0
      linarith
  let w : Fin 3 → ℝ := ![E, -C, 0]
  let v : Fin 3 → ℝ := ![μ * (B * E - C * D), -(μ * (A * E - B * C)), 1]
  have hww : bil !![A, B, C; B, D, E; C, E, 0] w w = q := by
    rw [bil_explicit]; simp [w, hq]; ring
  have hwv : bil !![A, B, C; B, D, E; C, E, 0] w v = 0 := by
    rw [bil_explicit]; simp [w, v]; ring
  have hvv : bil !![A, B, C; B, D, E; C, E, 0] v v = μ ^ 2 * X - 2 * μ * q := by
    rw [bil_explicit]; simp [v, hX, hq]; ring
  have := h w v (by rw [hww]; exact hqpos)
  rw [hww, hwv, hvv] at this
  nlinarith [mul_pos hqpos hμ]

/-- **At most one positive eigenvalue**, in Mathlib's sense: `Q` is symmetric and among its
eigenvalues (`Matrix.IsHermitian.eigenvalues`) at most one is positive. -/
def AtMostOnePosEigenvalue (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ hQ : Q.IsHermitian, ∀ i j, 0 < hQ.eigenvalues i → 0 < hQ.eigenvalues j → i = j

open Matrix in
lemma expand_eig (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsHermitian) (x : Fin 3 → ℝ) :
    x = ∑ j, (x ⬝ᵥ ⇑(hQ.eigenvectorBasis j)) • ⇑(hQ.eigenvectorBasis j) := by
  have h := (hQ.eigenvectorBasis).sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg (WithLp.ofLp) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at h2
  exact h2.symm

open Matrix in
lemma bil_eig (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsHermitian) (u v : Fin 3 → ℝ) :
    bil Q u v = ∑ j, hQ.eigenvalues j * (u ⬝ᵥ ⇑(hQ.eigenvectorBasis j))
      * (v ⬝ᵥ ⇑(hQ.eigenvectorBasis j)) := by
  have h1 : bil Q u v = u ⬝ᵥ (Q *ᵥ v) := by
    simp only [bil, dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h1]
  conv_lhs => rw [expand_eig Q hQ v]
  rw [mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, hQ.mulVec_eigenvectorBasis, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  ring

lemma rev_cs_diag (lam X Y : Fin 3 → ℝ) (h : ∀ i j, 0 < lam i → 0 < lam j → i = j)
    (hpos : 0 < ∑ j, lam j * X j * X j) :
    (∑ j, lam j * X j * X j) * (∑ j, lam j * Y j * Y j) ≤ (∑ j, lam j * X j * Y j) ^ 2 := by
  set A := ∑ j, lam j * X j * X j
  set B := ∑ j, lam j * X j * Y j
  set C := ∑ j, lam j * Y j * Y j
  obtain ⟨p, hp⟩ : ∃ p, 0 < lam p := by
    by_contra hc
    push Not at hc
    have : A ≤ 0 := sum_nonpos fun j _ => by nlinarith [hc j, mul_self_nonneg (X j)]
    linarith
  have hneg : ∀ j, j ≠ p → lam j ≤ 0 := fun j hj => by
    by_contra hc; push Not at hc; exact hj (h j p hc hp)
  by_cases hY : Y p = 0
  · have hC : C ≤ 0 := sum_nonpos fun j _ => by
      by_cases hj : j = p
      · subst hj; simp [hY]
      · nlinarith [hneg j hj, mul_self_nonneg (Y j)]
    nlinarith [sq_nonneg B]
  · set t := X p / Y p
    let z : Fin 3 → ℝ := fun j => X j - t * Y j
    have hz : z p = 0 := by simp only [z, t]; field_simp; ring
    have hZ : ∑ j, lam j * z j * z j ≤ 0 := sum_nonpos fun j _ => by
      by_cases hj : j = p
      · subst hj; simp [hz]
      · nlinarith [hneg j hj, mul_self_nonneg (z j)]
    have hid : ∑ j, lam j * z j * z j = A - 2 * t * B + t ^ 2 * C := by
      simp only [z, A, B, C, Fin.sum_univ_three]; ring
    rw [hid] at hZ
    by_cases hC : C ≤ 0
    · nlinarith [sq_nonneg B]
    · push Not at hC
      nlinarith [sq_nonneg (t * C - B)]

/-- At most one positive eigenvalue implies the reverse Cauchy–Schwarz form. -/
theorem atMostOnePositive_of_eig {Q : Matrix (Fin 3) (Fin 3) ℝ} (h : AtMostOnePosEigenvalue Q) :
    AtMostOnePositive Q := by
  obtain ⟨hQ, h⟩ := h
  intro u v hu
  rw [bil_eig Q hQ] at hu ⊢
  rw [bil_eig Q hQ, bil_eig Q hQ]
  exact rev_cs_diag _ _ _ h hu

/-! ## Part 2. Hessians of trivariate polynomials -/

/-- The multi-index `m + eᵢ + eⱼ`. -/
def bump (m : Fin 3 → ℕ) (i j : Fin 3) : Fin 3 → ℕ :=
  fun t => m t + (if t = i then 1 else 0) + (if t = j then 1 else 0)

/-- Multi-factorial `m! = m₀! m₁! m₂!`. -/
def mfac (m : Fin 3 → ℕ) : ℝ := ∏ t, ((m t).factorial : ℝ)

/-- For the trivariate homogeneous polynomial `F = ∑ₘ c(m) x^{m₀} y^{m₁} z^{m₂}`, the Hessian
matrix of the quadratic form `∂^m F` (here `m` has total degree `deg F - 2`): its `(i,j)` entry is
`c(m + eᵢ + eⱼ) · (m + eᵢ + eⱼ)!`. -/
def hessianAt (c : (Fin 3 → ℕ) → ℝ) (m : Fin 3 → ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => c (bump m i j) * mfac (bump m i j)

/-- The Hessian part of the Lorentzian condition (Brändén–Huh, *Lorentzian polynomials*, Section 2) for a
trivariate homogeneous polynomial of degree `d` with coefficient function `c`: every quadratic
partial derivative `∂^m F` (with `|m| = d - 2`) has at most one positive eigenvalue. -/
def LorentzianHessians (d : ℕ) (c : (Fin 3 → ℕ) → ℝ) : Prop :=
  ∀ m : Fin 3 → ℕ, m 0 + m 1 + m 2 + 2 = d → AtMostOnePosEigenvalue (hessianAt c m)

lemma vec3_eq (f : Fin 3 → ℕ) : f = ![f 0, f 1, f 2] := by
  funext t; fin_cases t <;> rfl

lemma hessianAt_explicit (c : (Fin 3 → ℕ) → ℝ) (k l : ℕ) :
    hessianAt c ![k, l, 0] =
      !![c ![k + 2, l, 0] * ((k + 2).factorial * l.factorial),
          c ![k + 1, l + 1, 0] * ((k + 1).factorial * (l + 1).factorial),
          c ![k + 1, l, 1] * ((k + 1).factorial * l.factorial);
        c ![k + 1, l + 1, 0] * ((k + 1).factorial * (l + 1).factorial),
          c ![k, l + 2, 0] * (k.factorial * (l + 2).factorial),
          c ![k, l + 1, 1] * (k.factorial * (l + 1).factorial);
        c ![k + 1, l, 1] * ((k + 1).factorial * l.factorial),
          c ![k, l + 1, 1] * (k.factorial * (l + 1).factorial),
          c ![k, l, 2] * (k.factorial * l.factorial * 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [hessianAt, mfac, Fin.prod_univ_three]
    rw [vec3_eq (bump _ _ _)]
    simp [bump, Nat.factorial]

lemma fact_add_one (k : ℕ) : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
  push_cast [Nat.factorial_succ]; ring

lemma fact_add_two (k : ℕ) : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
  rw [show k + 2 = (k + 1) + 1 by ring, fact_add_one, fact_add_one]; push_cast; ring

/-- The basic comparison extracted from one Hessian with vanishing `zz` entry
(proof.md, inequality (2) after multiplying by `kℓ`, with `k = k' + 1`, `ℓ = ℓ' + 1`). -/
theorem comparison_of_hessian (c : (Fin 3 → ℕ) → ℝ) (k l : ℕ)
    (h : AtMostOnePositive (hessianAt c ![k, l, 0])) (hzz : c ![k, l, 2] = 0) :
    (k + 2) * (l + 1) * c ![k + 2, l, 0] * c ![k, l + 1, 1] ^ 2
      + (k + 1) * (l + 2) * c ![k, l + 2, 0] * c ![k + 1, l, 1] ^ 2
      ≤ 2 * (k + 1) * (l + 1) * c ![k + 1, l + 1, 0] * c ![k, l + 1, 1] * c ![k + 1, l, 1] := by
  rw [hessianAt_explicit, hzz, zero_mul] at h
  have hd := det_ineq_of_atMostOnePositive _ _ _ _ _ h
  rw [fact_add_two, fact_add_two, fact_add_one, fact_add_one] at hd
  set K : ℝ := (k.factorial : ℝ)
  set Λ : ℝ := (l.factorial : ℝ)
  have hK : 0 < K := by positivity
  have hΛ : 0 < Λ := by positivity
  have hpos : 0 < ((k : ℝ) + 1) * ((l : ℝ) + 1) * K ^ 3 * Λ ^ 3 := by positivity
  have key : ((k : ℝ) + 1) * ((l : ℝ) + 1) * K ^ 3 * Λ ^ 3 *
      (2 * (k + 1) * (l + 1) * c ![k + 1, l + 1, 0] * c ![k, l + 1, 1] * c ![k + 1, l, 1]
        - ((k + 2) * (l + 1) * c ![k + 2, l, 0] * c ![k, l + 1, 1] ^ 2
          + (k + 1) * (l + 2) * c ![k, l + 2, 0] * c ![k + 1, l, 1] ^ 2)) ≥ 0 := by
    linear_combination hd
  have := (mul_nonneg_iff_of_pos_left hpos).mp key
  linarith

/-! ## Part 3. Specialized generating polynomials and the external Lorentzian hypotheses -/

section Spec

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Coefficient of `x^{m₀} y^{m₁} z^{m₂}` in the specialization
`∑_{T ∈ 𝓕} ∏_{i ∈ T} (w_i · v_{χ i}) · y^{|D| - |T|}` of the homogeneous generating polynomial
`∑_{T ∈ 𝓕} X^T y^{|D|-|T|}` of a set family `𝓕 = {T | F T}` on `D`, where `X_i ↦ w_i x` when
`χ i = false` and `X_i ↦ w_i z` when `χ i = true`. -/
def specCoeff (F : Finset D → Prop) (w : D → ℝ) (χ : D → Bool) (m : Fin 3 → ℕ) : ℝ :=
  ∑ T : Finset D, if F T ∧ (T.filter (fun i => χ i = false)).card = m 0 ∧
      T.card + m 1 = Fintype.card D ∧ (T.filter (fun i => χ i = true)).card = m 2
    then ∏ i ∈ T, w i else 0

end Spec

/-- **External hypothesis 1** (Brändén–Huh, *Lorentzian polynomials*: the homogenized
multivariate independence polynomial of a matroid is Lorentzian, as in their proof of Mason's
strongest conjecture, also Anari–Liu–Oveis Gharan–Vinzant; proof.md cites Ardila-Mantilla et al.,
Example 1.1 and Theorem 1.5; together with closure under nonnegative linear substitution,
Brändén–Huh Theorem 2.10, and the definition of Lorentzian polynomials): for every matroid `L` on
a finite set `D`, the homogeneous independence polynomial
`∑_{I indep} X^I y^{|D|-|I|}` is Lorentzian; hence so is each of its specializations
`X_i ↦ w_i x` or `X_i ↦ w_i z` (`w_i > 0`), and in particular all its quadratic derivatives
have at most one positive eigenvalue. -/
def IndepPolyLorentzian : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (L : Matroid D) (w : D → ℝ), (∀ i, 0 < w i) →
    ∀ χ : D → Bool,
      LorentzianHessians (Fintype.card D) (specCoeff (fun T => L.Indep (T : Set D)) w χ)

/-- **External hypothesis 2** (Ardila-Mantilla–Cristancho–Denham–Eur–Huh–Wang, Example 1.1 and
Theorem 1.5, with Schweitzer, Lemma 1, and Brändén–Huh, Theorem 2.10): for every matroid `L` on a
finite set `D`, the homogeneous generating polynomial `∑_{I indep} X^{D∖I} y^{|I|}` of the
setwise complements of the independent sets is Lorentzian, hence so are its specializations. -/
def ComplPolyLorentzian : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (L : Matroid D) (w : D → ℝ), (∀ i, 0 < w i) →
    ∀ χ : D → Bool,
      LorentzianHessians (Fintype.card D)
        (specCoeff (fun T => L.Indep ((univ \ T : Finset D) : Set D)) w χ)

/-! ## Part 4. Weighted counts and one-point extensions -/

section Ext

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Weighted count `∑_{S : F S, |S| + t = j} ∏_{i ∈ S} w_i` (shift `t`). -/
def wsum (F : Finset E → Prop) (w : E → ℝ) (t j : ℕ) : ℝ :=
  ∑ S : Finset E, if F S ∧ S.card + t = j then ∏ i ∈ S, w i else 0

/-- Deletion of the extra point `none`: `S` is independent in `L ＼ none`. -/
def famP (L : Matroid (Option E)) (S : Finset E) : Prop :=
  L.Indep ((S.map Function.Embedding.some : Finset (Option E)) : Set (Option E))

/-- Contraction of the extra point `none`: `S ∪ {none}` is independent in `L`. -/
def famQ (L : Matroid (Option E)) (S : Finset E) : Prop :=
  L.Indep ((insertNone S : Finset (Option E)) : Set (Option E))

lemma sum_finset_option (f : Finset (Option E) → ℝ) :
    ∑ T, f T = ∑ S : Finset E, (f (S.map Function.Embedding.some) + f (insertNone S)) := by
  let e : Finset E × Bool ≃ Finset (Option E) :=
    { toFun := fun p => if p.2 then insertNone p.1 else p.1.map Function.Embedding.some
      invFun := fun T => (eraseNone T, decide (none ∈ T))
      left_inv := by
        rintro ⟨S, b⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
          refine ⟨?_, by simp⟩
          ext x; simp
        · simp [eraseNone_insertNone]
      right_inv := by
        intro T
        by_cases h : none ∈ T
        · simp only [h, decide_true, ↓reduceIte]
          ext x; cases x <;> simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext x; cases x <;> simp [h] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  simp [e, add_comm]

lemma ite_sum_zero (p : Prop) [Decidable p] (g : Finset E → ℝ) :
    (if p then ∑ S, g S else 0) = ∑ S, if p then g S else 0 := by
  split_ifs <;> simp

lemma filter_map_some_false (S : Finset E) :
    ((S.map Function.Embedding.some).filter (fun i => i.isNone = false)).card = S.card := by
  rw [filter_true_of_mem (by intro x hx; simp at hx; obtain ⟨a, _, rfl⟩ := hx; rfl)]
  simp

lemma filter_map_some_true (S : Finset E) :
    ((S.map Function.Embedding.some).filter (fun i => i.isNone = true)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx; simp at hx; obtain ⟨a, _, rfl⟩ := hx; simp

lemma filter_insertNone_false (S : Finset E) :
    ((insertNone S).filter (fun i => i.isNone = false)).card = S.card := by
  have : (insertNone S).filter (fun i => i.isNone = false) = S.map Function.Embedding.some := by
    ext x; cases x <;> simp
  rw [this]; simp

lemma filter_insertNone_true (S : Finset E) :
    ((insertNone S).filter (fun i => i.isNone = true)).card = 1 := by
  have : (insertNone S).filter (fun i => i.isNone = true) = {none} := by
    ext x; cases x <;> simp
  rw [this]; simp

/-- Coefficients of the specialized independence polynomial of `L` on `E ∪ {none}`,
with `x` marking ordinary points (weights `w`) and `z` marking `none` (weight `1`):
this is the polynomial (4) of proof.md. -/
lemma spec_indep (L : Matroid (Option E)) (w : E → ℝ) (a b c : ℕ) :
    specCoeff (fun T => L.Indep (T : Set (Option E))) (fun o => o.elim 1 w) Option.isNone ![a, b, c]
      = (if c = 0 ∧ a + b = Fintype.card E + 1 then wsum (famP L) w 0 a else 0)
        + (if c = 1 ∧ a + b = Fintype.card E then wsum (famQ L) w 0 a else 0) := by
  unfold specCoeff wsum
  rw [sum_finset_option, ite_sum_zero, ite_sum_zero, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [filter_map_some_false, filter_map_some_true, filter_insertNone_false,
    filter_insertNone_true, card_map, card_insertNone, Fintype.card_option, prod_map,
    prod_insertNone, Function.Embedding.some_apply, Option.elim_none, Option.elim_some, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, famP, famQ, add_zero]
  congr 1 <;> split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; tauto) | (simp_all; done) | (exfalso; rename_i hn h1 h2; exact hn ⟨h2.1, by omega, by omega, by omega⟩)

lemma compl_map_some (S : Finset E) :
    (univ \ S.map Function.Embedding.some : Finset (Option E)) = insertNone Sᶜ := by
  ext x; cases x <;> simp

lemma compl_insertNone (S : Finset E) :
    (univ \ insertNone S : Finset (Option E)) = (Sᶜ).map Function.Embedding.some := by
  ext x; cases x <;> simp

lemma prod_inv_eq_compl (w : E → ℝ) (hw : ∀ i, 0 < w i) (R : Finset E) :
    ∏ i ∈ R, (w i)⁻¹ = (∏ i, w i)⁻¹ * ∏ i ∈ Rᶜ, w i := by
  have h := prod_mul_prod_compl R w
  have h1 : (∏ i ∈ R, w i) ≠ 0 := (prod_pos fun i _ => hw i).ne'
  have h2 : (∏ i ∈ Rᶜ, w i) ≠ 0 := (prod_pos fun i _ => hw i).ne'
  rw [prod_inv_distrib, ← h]
  field_simp

/-- Coefficients of the specialized complementary polynomial: setwise complements of the
independent sets of `L`, reciprocal weights on ordinary points, weight `1` on `none`. Up to the
positive factor `(∏ w)⁻¹` the rows `(a_j, b_j)` become `(b_{n-j}, a_{n-j})`. -/
lemma spec_compl (L : Matroid (Option E)) (w : E → ℝ) (hw : ∀ i, 0 < w i) (a b c : ℕ) :
    specCoeff (fun T => L.Indep ((univ \ T : Finset (Option E)) : Set (Option E)))
        (fun o => o.elim 1 (fun i => (w i)⁻¹)) Option.isNone ![a, b, c]
      = (∏ i, w i)⁻¹ *
        ((if c = 0 ∧ a + b = Fintype.card E + 1 then wsum (famQ L) w a (Fintype.card E) else 0)
        + (if c = 1 ∧ a + b = Fintype.card E then wsum (famP L) w a (Fintype.card E) else 0)) := by
  unfold specCoeff wsum
  rw [sum_finset_option, ite_sum_zero, ite_sum_zero, ← sum_add_distrib, mul_sum]
  simp only [filter_map_some_false, filter_map_some_true, filter_insertNone_false,
    filter_insertNone_true, card_map, card_insertNone, Fintype.card_option, prod_map,
    prod_insertNone, Function.Embedding.some_apply, Option.elim_none, Option.elim_some, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, compl_map_some, compl_insertNone]
  refine Fintype.sum_bijective (fun S => Sᶜ) compl_involutive.bijective _ _ fun S => ?_
  have hS := card_le_univ S
  have hc : (Sᶜ).card = Fintype.card E - S.card := card_compl S
  simp only [prod_inv_eq_compl w hw, famP, famQ, hc, mul_add, mul_ite, mul_zero]
  congr 1 <;> split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; casesm* _ ∧ _; omega) | (exfalso; tauto) | (simp_all; done) | (exfalso; rename_i hn h1 h2; exact hn ⟨h2.1, by omega, by omega, by omega⟩)

lemma spec_indep_zero (L : Matroid (Option E)) (w : E → ℝ) (a b : ℕ)
    (h : a + b = Fintype.card E + 1) :
    specCoeff (fun T => L.Indep (T : Set (Option E))) (fun o => o.elim 1 w) Option.isNone ![a, b, 0]
      = wsum (famP L) w 0 a := by
  rw [spec_indep]; simp [h]

lemma spec_indep_one (L : Matroid (Option E)) (w : E → ℝ) (a b : ℕ)
    (h : a + b = Fintype.card E) :
    specCoeff (fun T => L.Indep (T : Set (Option E))) (fun o => o.elim 1 w) Option.isNone ![a, b, 1]
      = wsum (famQ L) w 0 a := by
  rw [spec_indep]; simp [h]

lemma spec_indep_two (L : Matroid (Option E)) (w : E → ℝ) (a b : ℕ) :
    specCoeff (fun T => L.Indep (T : Set (Option E))) (fun o => o.elim 1 w) Option.isNone ![a, b, 2]
      = 0 := by
  rw [spec_indep]; simp

lemma spec_compl_zero (L : Matroid (Option E)) (w : E → ℝ) (hw : ∀ i, 0 < w i) (a b : ℕ)
    (h : a + b = Fintype.card E + 1) :
    specCoeff (fun T => L.Indep ((univ \ T : Finset (Option E)) : Set (Option E)))
        (fun o => o.elim 1 (fun i => (w i)⁻¹)) Option.isNone ![a, b, 0]
      = (∏ i, w i)⁻¹ * wsum (famQ L) w a (Fintype.card E) := by
  rw [spec_compl L w hw]; simp [h]

lemma spec_compl_one (L : Matroid (Option E)) (w : E → ℝ) (hw : ∀ i, 0 < w i) (a b : ℕ)
    (h : a + b = Fintype.card E) :
    specCoeff (fun T => L.Indep ((univ \ T : Finset (Option E)) : Set (Option E)))
        (fun o => o.elim 1 (fun i => (w i)⁻¹)) Option.isNone ![a, b, 1]
      = (∏ i, w i)⁻¹ * wsum (famP L) w a (Fintype.card E) := by
  rw [spec_compl L w hw]; simp [h]

lemma spec_compl_two (L : Matroid (Option E)) (w : E → ℝ) (hw : ∀ i, 0 < w i) (a b : ℕ) :
    specCoeff (fun T => L.Indep ((univ \ T : Finset (Option E)) : Set (Option E)))
        (fun o => o.elim 1 (fun i => (w i)⁻¹)) Option.isNone ![a, b, 2] = 0 := by
  rw [spec_compl L w hw]; simp

lemma wsum_congr (F : Finset E → Prop) (w : E → ℝ) {t j t' j' : ℕ}
    (h : ∀ s : ℕ, s + t = j ↔ s + t' = j') : wsum F w t j = wsum F w t' j' := by
  unfold wsum
  refine sum_congr rfl fun S _ => ?_
  simp only [h]

/-- The single-index comparison: `(k+2)(ℓ+1) x_{k+2} h_k² + (k+1)(ℓ+2) x_k h_{k+1}²
≤ 2(k+1)(ℓ+1) x_{k+1} h_k h_{k+1}`; this is proof.md (2) multiplied by `kℓ`, written with
`k ↦ k+1` and `ℓ ↦ ℓ+1`. -/
def Comp (x h : ℕ → ℝ) (k l : ℕ) : Prop :=
  (k + 2) * (l + 1) * x (k + 2) * h k ^ 2 + (k + 1) * (l + 2) * x k * h (k + 1) ^ 2
    ≤ 2 * (k + 1) * (l + 1) * x (k + 1) * h k * h (k + 1)

/-- Inequality (2) of proof.md for the one-point extension `L` (deletion row `a`, contraction
row `b`), derived from external hypothesis 1. -/
theorem comp_indep (H1 : IndepPolyLorentzian) (L : Matroid (Option E)) (w : E → ℝ)
    (hw : ∀ i, 0 < w i) (k l : ℕ) (hn : Fintype.card E = k + l + 1) :
    Comp (wsum (famP L) w 0) (wsum (famQ L) w 0) k l := by
  have hw' : ∀ o : Option E, 0 < o.elim 1 w := by
    intro o; cases o <;> simp [hw]
  have hL := H1 (Option E) L (fun o => o.elim 1 w) hw' Option.isNone ![k, l, 0]
    (by simp [Fintype.card_option]; omega)
  have hc := comparison_of_hessian _ k l (atMostOnePositive_of_eig hL) (spec_indep_two L w k l)
  rw [spec_indep_zero L w (k + 2) l (by omega), spec_indep_one L w k (l + 1) (by omega),
    spec_indep_zero L w k (l + 2) (by omega), spec_indep_one L w (k + 1) l (by omega),
    spec_indep_zero L w (k + 1) (l + 1) (by omega)] at hc
  unfold Comp
  exact hc

/-- Inequality (3) of proof.md for the one-point extension `L` (deletion row `p`, contraction row
`q`, shifted by one for the marker), derived from external hypothesis 2 via the complementary
polynomial. -/
theorem comp_compl (H2 : ComplPolyLorentzian) (L : Matroid (Option E)) (w : E → ℝ)
    (hw : ∀ i, 0 < w i) (k l : ℕ) (hn : Fintype.card E = k + l + 1) :
    Comp (wsum (famQ L) w 1) (wsum (famP L) w 0) k l := by
  have hw' : ∀ o : Option E, 0 < o.elim 1 (fun i => (w i)⁻¹) := by
    intro o; cases o <;> simp [hw]
  have hL := H2 (Option E) L (fun o => o.elim 1 (fun i => (w i)⁻¹)) hw' Option.isNone ![l, k, 0]
    (by simp [Fintype.card_option]; omega)
  have hc := comparison_of_hessian _ l k (atMostOnePositive_of_eig hL) (spec_compl_two L w hw l k)
  rw [spec_compl_zero L w hw (l + 2) k (by omega), spec_compl_one L w hw l (k + 1) (by omega),
    spec_compl_zero L w hw l (k + 2) (by omega), spec_compl_one L w hw (l + 1) k (by omega),
    spec_compl_zero L w hw (l + 1) (k + 1) (by omega)] at hc
  rw [wsum_congr (famQ L) w (t := l + 2) (t' := 1) (j' := k) (by intro s; omega),
    wsum_congr (famP L) w (t := l) (t' := 0) (j' := k + 1) (by intro s; omega),
    wsum_congr (famQ L) w (t := l) (t' := 1) (j' := k + 2) (by intro s; omega),
    wsum_congr (famP L) w (t := l + 1) (t' := 0) (j' := k) (by intro s; omega),
    wsum_congr (famQ L) w (t := l + 1) (t' := 1) (j' := k + 1) (by intro s; omega)] at hc
  set W : ℝ := (∏ i, w i)⁻¹
  have hW : 0 < W := inv_pos.mpr (prod_pos fun i _ => hw i)
  unfold Comp
  have key : W ^ 3 * ((k + 2) * (l + 1) * wsum (famQ L) w 1 (k + 2) * wsum (famP L) w 0 k ^ 2
      + (k + 1) * (l + 2) * wsum (famQ L) w 1 k * wsum (famP L) w 0 (k + 1) ^ 2)
      ≤ W ^ 3 * (2 * (k + 1) * (l + 1) * wsum (famQ L) w 1 (k + 1) * wsum (famP L) w 0 k
        * wsum (famP L) w 0 (k + 1)) := by
    linear_combination hc
  exact le_of_mul_le_mul_left key (by positivity)

/-! ## Part 5. Adding the comparisons -/

lemma comp_add {x y h : ℕ → ℝ} {k l : ℕ} (hx : Comp x h k l) (hy : Comp y h k l) :
    Comp (x + y) h k l := by
  unfold Comp at *; simp only [Pi.add_apply]; linarith

lemma comp_smul {x h : ℕ → ℝ} {k l : ℕ} (c : ℝ) (hc : 0 ≤ c) (hx : Comp x h k l) :
    Comp (fun j => c * x j) h k l := by
  unfold Comp at *
  have := mul_le_mul_of_nonneg_left hx hc
  linarith

lemma comp_zero {h : ℕ → ℝ} {k l : ℕ} : Comp (fun _ => 0) h k l := by
  unfold Comp; simp

lemma comp_sum {ι : Type} (s : Finset ι) {x : ι → ℕ → ℝ} {h : ℕ → ℝ} {k l : ℕ}
    (hx : ∀ i ∈ s, Comp (x i) h k l) : Comp (fun j => ∑ i ∈ s, x i j) h k l := by
  induction s using Finset.induction_on with
  | empty => simpa using (comp_zero (h := h) (k := k) (l := l))
  | insert a s ha ih =>
    have h1 := hx a (mem_insert_self a s)
    have h2 := ih fun i hi => hx i (mem_insert_of_mem hi)
    have := comp_add h1 h2
    convert this using 2
    simp [sum_insert ha]

/-- The arithmetic–geometric mean step. -/
lemma ulc_of_comp {I h : ℕ → ℝ} {k l : ℕ} (hc : Comp I h k l) (hI : ∀ j, 0 ≤ I j)
    (h0 : 0 < h k) (h1 : 0 < h (k + 1)) :
    (k + 2) * (l + 2) * I k * I (k + 2) ≤ (k + 1) * (l + 1) * I (k + 1) ^ 2 := by
  unfold Comp at hc
  set X := h k
  set Y := h (k + 1)
  set α : ℝ := (k + 2) * (l + 1)
  set β : ℝ := (k + 1) * (l + 2)
  set γ : ℝ := (k + 1) * (l + 1)
  have hγ : 0 < γ := by positivity
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hR : 0 ≤ α * I (k + 2) * X ^ 2 + β * I k * Y ^ 2 := by
    have := hI (k + 2); have := hI k; positivity
  have hL : α * I (k + 2) * X ^ 2 + β * I k * Y ^ 2 ≤ 2 * γ * I (k + 1) * X * Y := by
    simp only [α, β, γ]; linarith
  have hsq : (α * I (k + 2) * X ^ 2 + β * I k * Y ^ 2) ^ 2 ≤ (2 * γ * I (k + 1) * X * Y) ^ 2 :=
    pow_le_pow_left₀ hR hL 2
  have hamgm : 4 * (α * I (k + 2) * X ^ 2) * (β * I k * Y ^ 2)
      ≤ (α * I (k + 2) * X ^ 2 + β * I k * Y ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (α * I (k + 2) * X ^ 2 - β * I k * Y ^ 2)]
  have hab : α * β = γ * ((k + 2) * (l + 2)) := by simp only [α, β, γ]; ring
  have hXY : 0 < 4 * γ * X ^ 2 * Y ^ 2 := by positivity
  have key : 4 * γ * X ^ 2 * Y ^ 2 * ((k + 2) * (l + 2) * I k * I (k + 2))
      ≤ 4 * γ * X ^ 2 * Y ^ 2 * (γ * I (k + 1) ^ 2) := by
    have e1 : 4 * γ * X ^ 2 * Y ^ 2 * ((k + 2) * (l + 2) * I k * I (k + 2))
        = 4 * (α * I (k + 2) * X ^ 2) * (β * I k * Y ^ 2) := by
      linear_combination (-4 * I k * I (k + 2) * X ^ 2 * Y ^ 2) * hab
    have e2 : 4 * γ * X ^ 2 * Y ^ 2 * (γ * I (k + 1) ^ 2) = (2 * γ * I (k + 1) * X * Y) ^ 2 := by
      ring
    rw [e1, e2]; linarith
  exact le_of_mul_le_mul_left key hXY

lemma wsum_nonneg (F : Finset E → Prop) (w : E → ℝ) (hw : ∀ i, 0 < w i) (t j : ℕ) :
    0 ≤ wsum F w t j := by
  unfold wsum
  refine sum_nonneg fun S _ => ?_
  split_ifs
  · exact (prod_pos fun i _ => hw i).le
  · exact le_rfl

lemma exists_of_wsum_pos {F : Finset E → Prop} {w : E → ℝ} {t j : ℕ} (h : 0 < wsum F w t j) :
    ∃ S, F S ∧ S.card + t = j := by
  by_contra hne
  push Not at hne
  have : wsum F w t j = 0 := by
    unfold wsum
    refine sum_eq_zero fun S _ => ?_
    rw [ite_eq_right_iff]; intro hS; exact absurd hS.2 (hne S hS.1)
  linarith

lemma wsum_pos_of_exists {F : Finset E → Prop} {w : E → ℝ} (hw : ∀ i, 0 < w i) {t j : ℕ}
    (S : Finset E) (hS : F S) (hc : S.card + t = j) : 0 < wsum F w t j := by
  unfold wsum
  refine sum_pos' (fun T _ => ?_) ⟨S, mem_univ _, ?_⟩
  · split_ifs
    · exact (prod_pos fun i _ => hw i).le
    · exact le_rfl
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hS, hc⟩)]; exact prod_pos fun i _ => hw i

/-! ## Part 6. Matroid facts for one-point extensions -/

/-- Repeated augmentation of a finite independent set towards a larger one. -/
lemma exists_augment {α : Type} [DecidableEq α] (L : Matroid α) (J : Finset α)
    (hJ : L.Indep (J : Set α)) :
    ∀ (d : ℕ) (I : Finset α), L.Indep (I : Set α) → I.card + d ≤ J.card →
      ∃ K : Finset α, I ⊆ K ∧ K ⊆ I ∪ J ∧ L.Indep (K : Set α) ∧ K.card = I.card + d
  | 0, I, hI, _ => ⟨I, Subset.rfl, subset_union_left, hI, by simp⟩
  | d + 1, I, hI, hd => by
    obtain ⟨e, heJ, heI, hins⟩ := hI.augment_finset hJ (by omega)
    obtain ⟨K, h1, h2, h3, h4⟩ := exists_augment L J hJ d (insert e I)
      (by simpa using hins) (by rw [card_insert_of_notMem heI]; omega)
    refine ⟨K, (subset_insert e I).trans h1, h2.trans ?_, h3, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact mem_union_right _ heJ
        · exact mem_union_left _ h
      · exact mem_union_right _ h
    · rw [h4, card_insert_of_notMem heI]; ring

lemma famP_of_famQ {L : Matroid (Option E)} {S : Finset E} (h : famQ L S) : famP L S := by
  unfold famP famQ at *
  refine h.subset ?_
  intro x hx
  simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.some_apply] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  simp [ha]

lemma famQ_mono {L : Matroid (Option E)} {S T : Finset E} (h : famQ L T) (hST : S ⊆ T) :
    famQ L S := by
  unfold famQ at *
  exact h.subset (by exact_mod_cast insertNone.monotone hST)

/-- If `none` is a nonloop and `T` is independent in the deletion, then the contraction has an
independent `j`-subset of `T` whenever `|T| = j + 1`. -/
lemma famQ_of_famP {L : Matroid (Option E)} (hnl : famQ L ∅) {T : Finset E} {j : ℕ}
    (hT : famP L T) (hc : T.card = j + 1) : ∃ S ⊆ T, famQ L S ∧ S.card = j := by
  unfold famQ famP at *
  have hI : (insertNone (∅ : Finset E)).card = 1 := by simp
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_augment L _ hT j (insertNone ∅) hnl
    (by rw [hI, card_map]; omega)
  have hnK : none ∈ K := h1 (by simp)
  refine ⟨eraseNone K, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_eraseNone] at hx
    have := h2 hx
    simpa using this
  · rw [insertNone_eraseNone, insert_eq_of_mem hnK]; exact h3
  · have := card_insertNone (eraseNone K)
    rw [insertNone_eraseNone, insert_eq_of_mem hnK] at this
    omega

/-! ## Part 7. The theorem for one-point extensions -/

/-- The weighted totals of the marker construction, in one-point extension form:
`I_j = a_j + ∑ᵢ uᵢ c_{i,j-1}` with `a` the deletion row of `L₁` and `cᵢ` the contraction row of
`L₂ i`. -/
def extTotals (L1 : Matroid (Option E)) {s : ℕ} (L2 : Fin s → Matroid (Option E)) (w : E → ℝ)
    (u : Fin s → ℝ) (j : ℕ) : ℝ :=
  wsum (famP L1) w 0 j + ∑ i, u i * wsum (famQ (L2 i)) w 1 j

/-- **Main theorem, one-point-extension form.**  `L₁` realizes the quotient `M → H`
(`M = L₁ ＼ none`, `H = L₁ ／ none`, `none` a nonloop of `L₁`), and each `L₂ i` realizes
`H → Nᵢ` (`L₂ i ＼ none = H`, `L₂ i ／ none = Nᵢ`).  Then with `k = k' + 1` and `n = k + ℓ`,
`k(n+1-k) I_k² ≥ (k+1)(n+2-k) I_{k-1} I_{k+1}`. -/
theorem ext_main (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (w : E → ℝ) (hw : ∀ i, 0 < w i) {s : ℕ} (u : Fin s → ℝ) (hu : ∀ i, 0 < u i)
    (L1 : Matroid (Option E)) (L2 : Fin s → Matroid (Option E))
    (hnl : famQ L1 ∅) (hshared : ∀ i S, famP (L2 i) S ↔ famQ L1 S)
    (k l : ℕ) (hn : Fintype.card E = k + l + 1) :
    ((k : ℝ) + 2) * ((l : ℝ) + 2) * extTotals L1 L2 w u k * extTotals L1 L2 w u (k + 2)
      ≤ ((k : ℝ) + 1) * ((l : ℝ) + 1) * extTotals L1 L2 w u (k + 1) ^ 2 := by
  set h := wsum (famQ L1) w 0 with hh
  have hI0 : ∀ j, 0 ≤ extTotals L1 L2 w u j := by
    intro j
    unfold extTotals
    have := wsum_nonneg (famP L1) w hw 0 j
    have : 0 ≤ ∑ i, u i * wsum (famQ (L2 i)) w 1 j :=
      sum_nonneg fun i _ => mul_nonneg (hu i).le (wsum_nonneg _ w hw 1 j)
    linarith
  -- comparison for the total
  have hM : Comp (wsum (famP L1) w 0) h k l := comp_indep H1 L1 w hw k l hn
  have hN : ∀ i, Comp (fun j => u i * wsum (famQ (L2 i)) w 1 j) h k l := by
    intro i
    have h2 := comp_compl H2 (L2 i) w hw k l hn
    have heq : wsum (famP (L2 i)) w 0 = h := by
      funext j; rw [hh]; unfold wsum; simp only [hshared]
    rw [heq] at h2
    exact comp_smul (u i) (hu i).le h2
  have hT : Comp (extTotals L1 L2 w u) h k l := by
    have := comp_add hM (comp_sum univ (fun i _ => hN i))
    convert this using 1
    funext j; simp [extTotals]
  -- positivity
  by_cases hz : extTotals L1 L2 w u (k + 2) = 0
  · rw [hz, mul_zero]
    have := hI0 (k + 1)
    positivity
  have hpos : 0 < extTotals L1 L2 w u (k + 2) := lt_of_le_of_ne (hI0 _) (Ne.symm hz)
  have hh01 : 0 < h k ∧ 0 < h (k + 1) := by
    unfold extTotals at hpos
    by_cases hm : 0 < wsum (famP L1) w 0 (k + 2)
    · obtain ⟨T, hT, hc⟩ := exists_of_wsum_pos hm
      obtain ⟨S, hST, hS, hSc⟩ := famQ_of_famP hnl hT (j := k + 1) (by omega)
      obtain ⟨S', hS'S, hS'c⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
      exact ⟨wsum_pos_of_exists hw S' (famQ_mono hS hS'S) (by omega),
        wsum_pos_of_exists hw S hS (by omega)⟩
    · have hm0 : wsum (famP L1) w 0 (k + 2) = 0 :=
        le_antisymm (not_lt.mp hm) (wsum_nonneg _ w hw 0 _)
      rw [hm0, zero_add] at hpos
      obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin s)), 0 < u i * wsum (famQ (L2 i)) w 1 (k + 2) := by
        by_contra hc
        push Not at hc
        have := sum_nonpos hc
        linarith
      have hq : 0 < wsum (famQ (L2 i)) w 1 (k + 2) := pos_of_mul_pos_right hi (hu i).le
      obtain ⟨S, hS, hSc⟩ := exists_of_wsum_pos hq
      have hS1 : famQ L1 S := (hshared i S).mp (famP_of_famQ hS)
      obtain ⟨S', hS'S, hS'c⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
      exact ⟨wsum_pos_of_exists hw S' (famQ_mono hS1 hS'S) (by omega),
        wsum_pos_of_exists hw S hS1 (by omega)⟩
  exact ulc_of_comp hT hI0 hh01.1 hh01.2

end Ext

/-! ## Part 8. Elementary quotients and their one-point extensions -/

/-- `P → Q` is an **elementary quotient** (allowing equality) on a common ground set: the rank
difference `r_P - r_Q` is nondecreasing under inclusion and takes values in `{0, 1}`. Written
additively with Mathlib's matroid rank `eRk` (the lower bound `0` follows from `X = ∅`). -/
def IsElemQuotient {α : Type*} (P Q : Matroid α) : Prop :=
  P.E = Q.E ∧ (∀ X Y : Set α, X ⊆ Y → P.eRk X + Q.eRk Y ≤ P.eRk Y + Q.eRk X) ∧
    ∀ X : Set α, P.eRk X ≤ Q.eRk X + 1

section Rank

variable {α : Type} [DecidableEq α]

/-- Natural-number rank of a finite set. -/
def nrk (M : Matroid α) (X : Finset α) : ℕ := (M.eRk (X : Set α)).toNat

lemma eRk_ne_top (M : Matroid α) (X : Finset α) : M.eRk (X : Set α) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard]; exact ENat.natCast_ne_top _

lemma eRk_eq_nrk (M : Matroid α) (X : Finset α) : M.eRk (X : Set α) = (nrk M X : ℕ∞) :=
  (ENat.natCast_toNat (eRk_ne_top M X)).symm

lemma nrk_le_card (M : Matroid α) (X : Finset α) : nrk M X ≤ X.card := by
  have := M.eRk_le_encard (X : Set α)
  rw [eRk_eq_nrk, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

lemma nrk_of_indep {M : Matroid α} {X : Finset α} (h : M.Indep (X : Set α)) :
    nrk M X = X.card := by
  have := h.eRk_eq_encard
  rw [eRk_eq_nrk, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

lemma indep_of_card_le_nrk {M : Matroid α} {X : Finset α} (h : X.card ≤ nrk M X) :
    M.Indep (X : Set α) := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite X.finite_toSet, eRk_eq_nrk,
    Set.encard_coe_eq_coe_finsetCard]
  have := nrk_le_card M X
  exact_mod_cast le_antisymm this h

lemma card_le_nrk_of_subset {M : Matroid α} {K X : Finset α} (hK : M.Indep (K : Set α))
    (hKX : K ⊆ X) : K.card ≤ nrk M X := by
  have := hK.encard_le_eRk_of_subset (X := (X : Set α)) (by exact_mod_cast hKX)
  rw [eRk_eq_nrk, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

lemma exists_indep_of_le_nrk {M : Matroid α} {X : Finset α} {j : ℕ} (h : j ≤ nrk M X) :
    ∃ K ⊆ X, M.Indep (K : Set α) ∧ K.card = j := by
  have h' : (j : ℕ∞) ≤ M.eRk (X : Set α) := by rw [eRk_eq_nrk]; exact_mod_cast h
  obtain ⟨I, hIX, hI, hIc⟩ := Matroid.le_eRk_iff.mp h'
  have hfin : I.Finite := X.finite_toSet.subset hIX
  refine ⟨hfin.toFinset, ?_, by simpa using hI, ?_⟩
  · intro x hx; simpa using hIX (by simpa using hx)
  · have := hfin.encard_eq_coe_toFinset_card
    rw [hIc] at this
    exact_mod_cast this.symm

lemma IsElemQuotient.mono {P Q : Matroid α} (h : IsElemQuotient P Q) {X Y : Finset α}
    (hXY : X ⊆ Y) : nrk P X + nrk Q Y ≤ nrk P Y + nrk Q X := by
  have := h.2.1 X Y (by exact_mod_cast hXY)
  rw [eRk_eq_nrk, eRk_eq_nrk, eRk_eq_nrk, eRk_eq_nrk] at this
  exact_mod_cast this

lemma IsElemQuotient.drop {P Q : Matroid α} (h : IsElemQuotient P Q) (X : Finset α) :
    nrk P X ≤ nrk Q X + 1 := by
  have := h.2.2 X
  rw [eRk_eq_nrk, eRk_eq_nrk] at this
  exact_mod_cast this

lemma IsElemQuotient.indep_of_indep {P Q : Matroid α} (h : IsElemQuotient P Q) {X : Finset α}
    (hX : Q.Indep (X : Set α)) : P.Indep (X : Set α) := by
  have := h.mono (empty_subset X)
  have h0 : nrk P ∅ = 0 := by simpa using nrk_le_card P ∅
  rw [nrk_of_indep hX, h0] at this
  have h1 : nrk Q ∅ = 0 := by simpa using nrk_le_card Q ∅
  exact indep_of_card_le_nrk (by omega)

end Rank

section Quot

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Independence in the one-point extension of an elementary quotient `P → Q`. -/
def extIndep (P Q : Matroid E) (T : Finset (Option E)) : Prop :=
  if none ∈ T then Q.Indep (eraseNone T : Set E) else P.Indep (eraseNone T : Set E)

lemma eraseNone_insert_some (T : Finset (Option E)) (x : E) :
    eraseNone (insert (some x) T) = insert x (eraseNone T) := by
  ext y; simp [mem_eraseNone]

lemma eraseNone_insert_none (T : Finset (Option E)) :
    eraseNone (insert none T) = eraseNone T := by
  ext y; simp [mem_eraseNone]

lemma card_eq_eraseNone (T : Finset (Option E)) :
    T.card = (eraseNone T).card + if none ∈ T then 1 else 0 := by
  split_ifs with h
  · have := card_insertNone (eraseNone T)
    rw [insertNone_eraseNone, insert_eq_of_mem h] at this
    exact this
  · have : T = (eraseNone T).map Function.Embedding.some := by
      ext x; cases x <;> simp [h]
    have h2 := congrArg Finset.card this
    rw [card_map] at h2
    omega

lemma eraseNone_mono {S T : Finset (Option E)} (h : S ⊆ T) : eraseNone S ⊆ eraseNone T :=
  eraseNone.monotone h

/-- The one-point extension of an elementary quotient is a matroid (proof.md, "Quotients and
augmentation"). -/
theorem extIndep_aug {P Q : Matroid E} (hq : IsElemQuotient P Q) {I J : Finset (Option E)}
    (hI : extIndep P Q I) (hJ : extIndep P Q J) (hIJ : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ extIndep P Q (insert e I) := by
  unfold extIndep at *
  have cI := card_eq_eraseNone I
  have cJ := card_eq_eraseNone J
  by_cases hnI : none ∈ I <;> by_cases hnJ : none ∈ J <;>
    simp only [hnI, hnJ, ↓reduceIte] at hI hJ cI cJ
  · -- both contain `none`: augment in `Q`
    obtain ⟨x, hxJ, hxI, hx⟩ := hI.augment_finset hJ (by omega)
    refine ⟨some x, by simpa [mem_eraseNone] using hxJ, by simpa [mem_eraseNone] using hxI, ?_⟩
    simp only [mem_insert, reduceCtorEq, hnI, or_true, ↓reduceIte, eraseNone_insert_some]
    simpa using hx
  · -- `I` contains `none`, `J` does not
    have hdrop := hq.drop (eraseNone J)
    rw [nrk_of_indep hJ] at hdrop
    obtain ⟨K, hKJ, hK, hKc⟩ := exists_indep_of_le_nrk (M := Q) (X := eraseNone J)
      (j := (eraseNone I).card + 1) (by omega)
    obtain ⟨x, hxK, hxI, hx⟩ := hI.augment_finset hK (by omega)
    refine ⟨some x, by simpa [mem_eraseNone] using hKJ hxK, by simpa [mem_eraseNone] using hxI, ?_⟩
    simp only [mem_insert, reduceCtorEq, hnI, or_true, ↓reduceIte, eraseNone_insert_some]
    simpa using hx
  · -- `J` contains `none`, `I` does not
    by_cases hQ : Q.Indep (eraseNone I : Set E)
    · refine ⟨none, hnJ, hnI, ?_⟩
      simp only [mem_insert, true_or, ↓reduceIte, eraseNone_insert_none]
      exact hQ
    · by_contra hno
      push Not at hno
      -- no point of `eraseNone J` augments `eraseNone I` in `P`
      have hrk : nrk P (eraseNone I ∪ eraseNone J) ≤ (eraseNone I).card := by
        by_contra hgt
        push Not at hgt
        obtain ⟨K, hKU, hK, hKc⟩ := exists_indep_of_le_nrk (M := P)
          (X := eraseNone I ∪ eraseNone J) (j := (eraseNone I).card + 1) (by omega)
        obtain ⟨x, hxK, hxI, hx⟩ := hI.augment_finset hK (by omega)
        have hxJ : x ∈ eraseNone J := by
          rcases mem_union.mp (hKU hxK) with h | h
          · exact absurd h hxI
          · exact h
        have := hno (some x) (by simpa [mem_eraseNone] using hxJ)
          (by simpa [mem_eraseNone] using hxI)
        simp only [mem_insert, reduceCtorEq, hnI, or_false, ↓reduceIte,
          eraseNone_insert_some] at this
        exact this (by simpa using hx)
      have hmono := hq.mono (X := eraseNone I) (Y := eraseNone I ∪ eraseNone J) subset_union_left
      have hQI : nrk Q (eraseNone I) < (eraseNone I).card := by
        by_contra hge; push Not at hge
        exact hQ (indep_of_card_le_nrk hge)
      have hQU := card_le_nrk_of_subset (M := Q) hJ (X := eraseNone I ∪ eraseNone J)
        subset_union_right
      rw [nrk_of_indep hI] at hmono
      omega
  · -- neither contains `none`: augment in `P`
    obtain ⟨x, hxJ, hxI, hx⟩ := hI.augment_finset hJ (by omega)
    refine ⟨some x, by simpa [mem_eraseNone] using hxJ, by simpa [mem_eraseNone] using hxI, ?_⟩
    simp only [mem_insert, reduceCtorEq, hnI, or_false, ↓reduceIte, eraseNone_insert_some]
    simpa using hx

/-- The one-point extension `L` of an elementary quotient `P → Q`: a matroid on `E ∪ {none}`
with `L ＼ none = P` and `L ／ none = Q`. -/
def quotExt {P Q : Matroid E} (hq : IsElemQuotient P Q) : Matroid (Option E) :=
  (IndepMatroid.ofFinset Set.univ (extIndep P Q)
    (by simp [extIndep])
    (by
      intro I J hJ hIJ
      unfold extIndep at *
      by_cases hnJ : none ∈ J
      · simp only [hnJ, ↓reduceIte] at hJ
        by_cases hnI : none ∈ I
        · simp only [hnI, ↓reduceIte]
          exact hJ.subset (by exact_mod_cast eraseNone_mono hIJ)
        · simp only [hnI, ↓reduceIte]
          exact (hq.indep_of_indep hJ).subset (by exact_mod_cast eraseNone_mono hIJ)
      · have hnI : none ∉ I := fun h => hnJ (hIJ h)
        simp only [hnJ, hnI, ↓reduceIte] at hJ ⊢
        exact hJ.subset (by exact_mod_cast eraseNone_mono hIJ))
    (fun I J hI hJ hIJ => extIndep_aug hq hI hJ hIJ)
    (by simp)).matroid

lemma quotExt_indep {P Q : Matroid E} (hq : IsElemQuotient P Q) (T : Finset (Option E)) :
    (quotExt hq).Indep (T : Set (Option E)) ↔ extIndep P Q T := by
  rw [quotExt, IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _

lemma famP_quotExt {P Q : Matroid E} (hq : IsElemQuotient P Q) (S : Finset E) :
    famP (quotExt hq) S ↔ P.Indep (S : Set E) := by
  unfold famP
  rw [quotExt_indep]
  unfold extIndep
  have : eraseNone (S.map Function.Embedding.some) = S := by ext x; simp
  simp [this]

lemma famQ_quotExt {P Q : Matroid E} (hq : IsElemQuotient P Q) (S : Finset E) :
    famQ (quotExt hq) S ↔ Q.Indep (S : Set E) := by
  unfold famQ
  rw [quotExt_indep]
  unfold extIndep
  simp [eraseNone_insertNone]

end Quot

/-! ## Part 9. The marker construction and the main theorem -/

section Marker

variable {E : Type} [Fintype E] [DecidableEq E] {s : ℕ}

/-- Feasible sets on the ordinary points `E` together with markers `p₁, …, pₛ` (`Fin s`):
no marker and independent in `M`, or exactly one marker `pᵢ` and ordinary part independent in
`Nᵢ`. -/
def Feasible (M : Matroid E) (N : Fin s → Matroid E) (T : Finset (E ⊕ Fin s)) : Prop :=
  (T.toRight = ∅ ∧ M.Indep (T.toLeft : Set E)) ∨
    ∃ i, T.toRight = {i} ∧ (N i).Indep (T.toLeft : Set E)

/-- The weighted total `I_j`: the sum over feasible `j`-sets of the product of the weights
(`w` on ordinary points, `u` on markers). -/
def markerTotal (M : Matroid E) (N : Fin s → Matroid E) (w : E → ℝ) (u : Fin s → ℝ) (j : ℕ) : ℝ :=
  ∑ T : Finset (E ⊕ Fin s), if Feasible M N T ∧ T.card = j then ∏ x ∈ T, Sum.elim w u x else 0

lemma sum_empty_singletons (g : Finset (Fin s) → ℝ)
    (hg : ∀ B : Finset (Fin s), B ≠ ∅ → (∀ i, B ≠ {i}) → g B = 0) :
    ∑ B, g B = g ∅ + ∑ i, g {i} := by
  have hsub : insert ∅ (univ.image (fun i : Fin s => ({i} : Finset (Fin s)))) ⊆ univ :=
    subset_univ _
  rw [← sum_subset hsub, sum_insert, sum_image]
  · intro i _ j _ hij; exact singleton_injective hij
  · simp
  · intro B _ hB
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hB
    exact hg B hB.1 fun i h => hB.2 i h.symm

/-- `I_j = m_j + ∑ᵢ uᵢ c_{i,j-1}` (proof.md, "Adding the comparisons"). -/
lemma markerTotal_eq (M : Matroid E) (N : Fin s → Matroid E) (w : E → ℝ) (u : Fin s → ℝ)
    (j : ℕ) : markerTotal M N w u j
      = wsum (fun S => M.Indep (S : Set E)) w 0 j
        + ∑ i, u i * wsum (fun S => (N i).Indep (S : Set E)) w 1 j := by
  unfold markerTotal
  rw [← (Finset.sumEquiv (α := E) (β := Fin s)).toEquiv.symm.sum_comp, Fintype.sum_prod_type]
  change (∑ A : Finset E, ∑ B : Finset (Fin s),
      if Feasible M N (A.disjSum B) ∧ (A.disjSum B).card = j then
        ∏ x ∈ A.disjSum B, Sum.elim w u x else 0) = _
  have step : ∀ A : Finset E, (∑ B : Finset (Fin s),
      if Feasible M N (A.disjSum B) ∧ (A.disjSum B).card = j then
        ∏ x ∈ A.disjSum B, Sum.elim w u x else 0)
      = (if M.Indep (A : Set E) ∧ A.card + 0 = j then ∏ i ∈ A, w i else 0)
        + ∑ i, u i * (if (N i).Indep (A : Set E) ∧ A.card + 1 = j then ∏ i ∈ A, w i else 0) := by
    intro A
    rw [sum_empty_singletons]
    · congr 1
      · have he : ∀ i : Fin s, ¬ ((∅ : Finset (Fin s)) = {i}) := fun i h =>
          singleton_ne_empty i h.symm
        simp only [Feasible, toRight_disjSum, toLeft_disjSum, card_disjSum, card_empty, add_zero,
          prod_disjSum, prod_empty, mul_one, Sum.elim_inl, true_and, he, false_and, exists_false,
          or_false]
      · refine sum_congr rfl fun i _ => ?_
        simp only [Feasible, toRight_disjSum, toLeft_disjSum, singleton_ne_empty, false_and,
          false_or, singleton_inj, exists_eq_left', card_disjSum, card_singleton, prod_disjSum,
          prod_singleton, Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> ring
    · intro B hB hB'
      rw [ite_eq_right_iff]
      rintro ⟨hF, -⟩
      simp only [Feasible, toRight_disjSum] at hF
      rcases hF with ⟨h, -⟩ | ⟨i, h, -⟩
      · exact absurd h hB
      · exact absurd h (hB' i)
  rw [sum_congr rfl fun A _ => step A, sum_add_distrib]
  congr 1
  unfold wsum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]

/-- **Main theorem (proof.md, inequality (1)).**  Let `M → H → Nᵢ` (`1 ≤ i ≤ s`) be elementary
quotients of matroids on the `n`-element set `E`, with `M, H` shared.  Give the ordinary points
positive weights `w` and the markers positive weights `u`, and let `I_j` be the weighted total of
the feasible `j`-sets.  Then for `1 ≤ k ≤ n`,
`k(n+1-k) I_k² ≥ (k+1)(n+2-k) I_{k-1} I_{k+1}`.
Conditional on the two external Lorentzian hypotheses. -/
theorem xie_xu_quotient_chain (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    ((k : ℝ) + 1) * ((Fintype.card E : ℝ) + 2 - k) *
        markerTotal M N w u (k - 1) * markerTotal M N w u (k + 1)
      ≤ (k : ℝ) * ((Fintype.card E : ℝ) + 1 - k) * markerTotal M N w u k ^ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, Fintype.card E = k' + l + 1 := ⟨Fintype.card E - k' - 1, by omega⟩
  let L1 := quotExt hMH
  let L2 : Fin s → Matroid (Option E) := fun i => quotExt (hHN i)
  have hnl : famQ L1 ∅ := by
    rw [famQ_quotExt]; simp
  have hshared : ∀ i S, famP (L2 i) S ↔ famQ L1 S := by
    intro i S; rw [famP_quotExt, famQ_quotExt]
  have hmain := ext_main H1 H2 w hw u hu L1 L2 hnl hshared k' l hl
  have htot : ∀ j, extTotals L1 L2 w u j = markerTotal M N w u j := by
    intro j
    rw [markerTotal_eq]
    unfold extTotals wsum
    congr 1
    · refine sum_congr rfl fun S _ => ?_
      simp only [L1, famP_quotExt]
    · refine sum_congr rfl fun i _ => ?_
      congr 1
      refine sum_congr rfl fun S _ => ?_
      simp only [L2, famQ_quotExt]
  simp only [htot] at hmain
  rw [hl]
  simp only [Nat.add_sub_cancel]
  push_cast
  have e1 : ((k' : ℝ) + 1 + 1) = k' + 2 := by ring
  have e2 : ((k' : ℝ) + l + 1 + 2 - (k' + 1)) = l + 2 := by ring
  have e3 : ((k' : ℝ) + l + 1 + 1 - (k' + 1)) = l + 1 := by ring
  rw [e1, e2, e3]
  exact hmain

lemma wsum_eq_zero_of_lt (F : Finset E → Prop) (w : E → ℝ) {t j : ℕ}
    (h : Fintype.card E + t < j) : wsum F w t j = 0 := by
  unfold wsum
  refine sum_eq_zero fun S _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨-, hc⟩
  have := card_le_univ S
  omega

lemma markerTotal_nonneg (M : Matroid E) (N : Fin s → Matroid E) (w : E → ℝ) (hw : ∀ x, 0 < w x)
    (u : Fin s → ℝ) (hu : ∀ i, 0 < u i) (j : ℕ) : 0 ≤ markerTotal M N w u j := by
  rw [markerTotal_eq]
  have := wsum_nonneg (fun S => M.Indep (S : Set E)) w hw 0 j
  have : 0 ≤ ∑ i, u i * wsum (fun S => (N i).Indep (S : Set E)) w 1 j :=
    sum_nonneg fun i _ => mul_nonneg (hu i).le (wsum_nonneg _ w hw 1 j)
  linarith

lemma markerTotal_eq_zero (M : Matroid E) (N : Fin s → Matroid E) (w : E → ℝ) (u : Fin s → ℝ)
    {j : ℕ} (hj : Fintype.card E + 1 < j) : markerTotal M N w u j = 0 := by
  rw [markerTotal_eq, wsum_eq_zero_of_lt _ w (by omega)]
  simp [wsum_eq_zero_of_lt _ w hj]

/-- Passing from normalization `n + 1` to any larger normalization `N ≥ n + 1`, for every
`1 ≤ k ≤ N - 1` (proof.md: "Increasing the ambient size weakens the required bound at fixed `k`.
The remaining inequalities follow from the trailing zeros"). -/
lemma ulc_mono_normalization {n Nn k : ℕ} (hN : n + 1 ≤ Nn) (hk : 1 ≤ k) (hkN : k + 1 ≤ Nn)
    (I : ℕ → ℝ) (hI : ∀ j, 0 ≤ I j) (hz : ∀ j, n + 1 < j → I j = 0)
    (hmain : k ≤ n → ((k : ℝ) + 1) * ((n : ℝ) + 2 - k) * I (k - 1) * I (k + 1)
      ≤ (k : ℝ) * ((n : ℝ) + 1 - k) * I k ^ 2) :
    ((k : ℝ) + 1) * ((Nn : ℝ) + 1 - k) * I (k - 1) * I (k + 1)
      ≤ (k : ℝ) * ((Nn : ℝ) - k) * I k ^ 2 := by
  by_cases hkn : k ≤ n
  · have h := hmain hkn
    have hb : (0 : ℝ) < (n : ℝ) + 1 - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    have hab : (n : ℝ) + 1 - k ≤ (Nn : ℝ) - k := by
      have : ((n : ℝ) + 1) ≤ Nn := by exact_mod_cast hN
      linarith
    have hP : 0 ≤ I (k - 1) * I (k + 1) := mul_nonneg (hI _) (hI _)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    set a : ℝ := (Nn : ℝ) - k
    set b : ℝ := (n : ℝ) + 1 - k
    have ha : 0 ≤ a := le_trans hb.le hab
    have key : b * ((k + 1) * (a + 1) * (I (k - 1) * I (k + 1)))
        ≤ b * (k * a * I k ^ 2) := by
      have e1 : (k : ℝ) + 1 - k = 1 := by ring
      have h' : ((k : ℝ) + 1) * (b + 1) * (I (k - 1) * I (k + 1)) ≤ k * b * I k ^ 2 := by
        have : (n : ℝ) + 2 - k = b + 1 := by simp only [b]; ring
        rw [this] at h; linarith
      nlinarith [mul_le_mul_of_nonneg_left h' ha, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ k + 1) hP) (sub_nonneg.mpr hab)]
    have := le_of_mul_le_mul_left key hb
    have e2 : (Nn : ℝ) + 1 - k = a + 1 := by simp only [a]; ring
    rw [e2]; linarith
  · push Not at hkn
    rw [hz (k + 1) (by omega), mul_zero]
    have : (k : ℝ) + 1 ≤ Nn := by exact_mod_cast hkN
    have : (0 : ℝ) ≤ (Nn : ℝ) - k := by linarith
    positivity

/-- Inequality (1) with the normalization of Xie–Xu, Conjecture 17: the number `n + s` of points
(ordinary points and markers), for every `1 ≤ k ≤ n + s - 1`, when `s ≥ 1`. -/
theorem xie_xu_quotient_chain_conj17 (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i) (hs : 1 ≤ s)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card E + s) :
    ((k : ℝ) + 1) * (((Fintype.card E + s : ℕ) : ℝ) + 1 - k) *
        markerTotal M N w u (k - 1) * markerTotal M N w u (k + 1)
      ≤ (k : ℝ) * (((Fintype.card E + s : ℕ) : ℝ) - k) * markerTotal M N w u k ^ 2 :=
  ulc_mono_normalization (n := Fintype.card E) (by omega) hk hkN _
    (markerTotal_nonneg M N w hw u hu) (fun j hj => markerTotal_eq_zero M N w u hj)
    (fun hkn => xie_xu_quotient_chain H1 H2 M H N hMH hHN w hw u hu k hk hkn)

end Marker

/-! ## Part 10. Binomial normalization -/

/-- `k(N-k) b² ≥ (k+1)(N+1-k) a c` is exactly log-concavity of `a, b, c` divided by
`C(N, k-1), C(N, k), C(N, k+1)`. -/
theorem binomial_form {Nn k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ Nn) {a b c : ℝ}
    (h : ((k : ℝ) + 1) * ((Nn : ℝ) + 1 - k) * a * c ≤ (k : ℝ) * ((Nn : ℝ) - k) * b ^ 2) :
    (a / (Nn.choose (k - 1) : ℝ)) * (c / (Nn.choose (k + 1) : ℝ))
      ≤ (b / (Nn.choose k : ℝ)) ^ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 := Nat.choose_succ_right_eq Nn k'
  have e2 := Nat.choose_succ_right_eq Nn (k' + 1)
  have hc0 : (0 : ℝ) < Nn.choose k' := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : ℝ) < Nn.choose (k' + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < Nn.choose (k' + 1 + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have e1' : ((Nn.choose (k' + 1) : ℕ) : ℝ) * (k' + 1) = (Nn.choose k' : ℝ) * ((Nn : ℝ) - k') := by
    have := congrArg (fun x : ℕ => (x : ℝ)) e1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [Nat.cast_sub (by omega)] at this
    exact this
  have e2' : ((Nn.choose (k' + 1 + 1) : ℕ) : ℝ) * (k' + 1 + 1)
      = (Nn.choose (k' + 1) : ℝ) * ((Nn : ℝ) - (k' + 1)) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) e2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  set c0 : ℝ := (Nn.choose k' : ℝ)
  set c1 : ℝ := (Nn.choose (k' + 1) : ℝ)
  set c2 : ℝ := (Nn.choose (k' + 1 + 1) : ℝ)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hNk : (0 : ℝ) < (Nn : ℝ) - k' := by
    have : (k' : ℝ) + 2 ≤ Nn := by exact_mod_cast hkN
    linarith
  have r : c0 * c2 * (((Nn : ℝ) - k') * (k' + 2)) = c1 ^ 2 * ((k' + 1) * ((Nn : ℝ) - (k' + 1))) := by
    calc c0 * c2 * (((Nn : ℝ) - k') * (k' + 2)) = (c0 * ((Nn : ℝ) - k')) * (c2 * (k' + 1 + 1)) := by
          ring
      _ = (c1 * (k' + 1)) * (c1 * ((Nn : ℝ) - (k' + 1))) := by rw [← e1', e2']
      _ = _ := by ring
  push_cast at h
  have h' : ((k' : ℝ) + 2) * ((Nn : ℝ) - k') * (a * c) ≤ ((k' : ℝ) + 1) * ((Nn : ℝ) - (k' + 1)) * b ^ 2 := by
    have q1 : (k' : ℝ) + 1 + 1 = k' + 2 := by ring
    have q2 : (Nn : ℝ) + 1 - (k' + 1) = Nn - k' := by ring
    rw [q1, q2] at h; linarith
  have key : (((k' : ℝ) + 2) * ((Nn : ℝ) - k')) * (a * c * c1 ^ 2)
      ≤ (((k' : ℝ) + 2) * ((Nn : ℝ) - k')) * (b ^ 2 * (c0 * c2)) := by
    nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg c1)]
  exact le_of_mul_le_mul_left key (by positivity)

section MarkerBinom

variable {E : Type} [Fintype E] [DecidableEq E] {s : ℕ}

/-- **Main theorem, binomial form**: the weighted totals divided by `C(n+1, j)` are log-concave
at every `1 ≤ k ≤ n`. -/
theorem xie_xu_quotient_chain_binomial (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    (markerTotal M N w u (k - 1) / ((Fintype.card E + 1).choose (k - 1) : ℝ))
        * (markerTotal M N w u (k + 1) / ((Fintype.card E + 1).choose (k + 1) : ℝ))
      ≤ (markerTotal M N w u k / ((Fintype.card E + 1).choose k : ℝ)) ^ 2 := by
  refine binomial_form hk (by omega) ?_
  have := xie_xu_quotient_chain H1 H2 M H N hMH hHN w hw u hu k hk hkn
  push_cast
  convert this using 3
  ring

/-- **Xie–Xu, Conjecture 17 for the quotient-chain class**: with `s ≥ 1` markers, the weighted
totals divided by `C(n+s, j)` (the number of points) are log-concave at every `1 ≤ k ≤ n+s-1`. -/
theorem xie_xu_quotient_chain_conj17_binomial (H1 : IndepPolyLorentzian)
    (H2 : ComplPolyLorentzian) (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : Fin s → ℝ) (hu : ∀ i, 0 < u i) (hs : 1 ≤ s)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card E + s) :
    (markerTotal M N w u (k - 1) / ((Fintype.card E + s).choose (k - 1) : ℝ))
        * (markerTotal M N w u (k + 1) / ((Fintype.card E + s).choose (k + 1) : ℝ))
      ≤ (markerTotal M N w u k / ((Fintype.card E + s).choose k : ℝ)) ^ 2 :=
  binomial_form hk hkN
    (xie_xu_quotient_chain_conj17 H1 H2 M H N hMH hHN w hw u hu hs k hk hkN)

end MarkerBinom

/-! ## Part 11. Special case: two independent elements grouped into one item -/

section Pair

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The underlying ground elements of a set of items.  The matroid lives on `E ⊕ Fin 2`, the two
specified elements being `inr 0` and `inr 1`; item `some x` is the ordinary element `inl x`, and
the item `none` is the grouped pair `{inr 0, inr 1}`. -/
def expand (T : Finset (Option E)) : Finset (E ⊕ Fin 2) :=
  (eraseNone T).map Function.Embedding.inl ∪ (if none ∈ T then {Sum.inr 0, Sum.inr 1} else ∅)

/-- Weighted totals of the grouped-pair system: item sets whose underlying elements are
independent in `G`, counted by number of items, weight `u` for the pair and `w` for ordinary
items. -/
def pairTotal (G : Matroid (E ⊕ Fin 2)) (w : E → ℝ) (u : ℝ) (j : ℕ) : ℝ :=
  ∑ T : Finset (Option E), if G.Indep (expand T : Set (E ⊕ Fin 2)) ∧ T.card = j then
    ∏ x ∈ T, x.elim u w else 0

lemma expand_map_some (S : Finset E) :
    expand (S.map Function.Embedding.some) = S.map Function.Embedding.inl := by
  ext y; simp [expand]

lemma expand_insertNone (S : Finset E) :
    expand (insertNone S) = S.map Function.Embedding.inl ∪ {Sum.inr 0, Sum.inr 1} := by
  simp [expand, eraseNone_insertNone]

lemma pairTotal_eq (G : Matroid (E ⊕ Fin 2)) (w : E → ℝ) (u : ℝ) (j : ℕ) :
    pairTotal G w u j
      = wsum (fun S => G.Indep ((S.map Function.Embedding.inl : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2))) w 0 j
        + u * wsum (fun S => G.Indep
            ((S.map Function.Embedding.inl ∪ {Sum.inr 0, Sum.inr 1} : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)))
            w 1 j := by
  unfold pairTotal wsum
  rw [sum_finset_option, sum_add_distrib, mul_sum]
  congr 1
  · refine sum_congr rfl fun S _ => ?_
    simp [expand_map_some]
  · refine sum_congr rfl fun S _ => ?_
    simp only [expand_insertNone, card_insertNone, prod_insertNone, Option.elim_none,
      Option.elim_some]
    split_ifs <;> ring

/-- `x ↦ inl x`, extra point `↦ inr 1`. -/
def f1 : Option E → E ⊕ Fin 2 := fun o => o.elim (Sum.inr 1) Sum.inl
/-- `x ↦ inl x`, extra point `↦ inr 0`. -/
def f2 : Option E → E ⊕ Fin 2 := fun o => o.elim (Sum.inr 0) Sum.inl

lemma f1_injective : Function.Injective (f1 (E := E)) := by
  intro a b h; cases a <;> cases b <;> simp_all [f1]

lemma f2_injective : Function.Injective (f2 (E := E)) := by
  intro a b h; cases a <;> cases b <;> simp_all [f2]

lemma comap_famP {g : Option E → E ⊕ Fin 2} (hg : Function.Injective g)
    (hgs : ∀ x, g (some x) = Sum.inl x) (G : Matroid (E ⊕ Fin 2)) (S : Finset E) :
    famP (G.comap g) S ↔ G.Indep ((S.map Function.Embedding.inl : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) := by
  unfold famP
  rw [Matroid.comap_indep_iff, and_iff_left hg.injOn, ← coe_image]
  have : (S.map Function.Embedding.some).image g = S.map Function.Embedding.inl := by
    ext y; simp [hgs]
  rw [this]

lemma comap_famQ {g : Option E → E ⊕ Fin 2} (hg : Function.Injective g)
    (hgs : ∀ x, g (some x) = Sum.inl x) (G : Matroid (E ⊕ Fin 2)) (S : Finset E) :
    famQ (G.comap g) S ↔
      G.Indep ((insert (g none) (S.map Function.Embedding.inl) : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) := by
  unfold famQ
  rw [Matroid.comap_indep_iff, and_iff_left hg.injOn, ← coe_image]
  have : (insertNone S).image g = insert (g none) (S.map Function.Embedding.inl) := by
    ext y; simp [hgs, insertNone, eq_comm]
  rw [this]

lemma contract_one_indep (G : Matroid (E ⊕ Fin 2)) (h1 : G.Indep {Sum.inr 1})
    (X : Finset (E ⊕ Fin 2)) (hX : Sum.inr 1 ∉ X) :
    (G.contract {Sum.inr 1}).Indep (X : Set (E ⊕ Fin 2)) ↔
      G.Indep ((insert (Sum.inr 1) X : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) := by
  rw [h1.contract_indep_iff, Set.disjoint_singleton_right, coe_insert, Set.union_singleton]
  simp [hX]

/-- **Special case (README): an ordinary matroid with two specified independent elements grouped
into one item.**  Here `G` is a matroid on `E ⊕ Fin 2` with `{inr 0, inr 1}` independent; items are
the `n` ordinary elements and the pair; `J_j` is the weighted total of item sets of size `j` whose
underlying elements are independent.  Then for `1 ≤ k ≤ n`,
`k(n+1-k) J_k² ≥ (k+1)(n+2-k) J_{k-1} J_{k+1}`, i.e. ultra-log-concavity for the `n+1` items. -/
theorem xie_xu_grouped_pair (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (G : Matroid (E ⊕ Fin 2))
    (hpair : G.Indep ({Sum.inr 0, Sum.inr 1} : Set (E ⊕ Fin 2)))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : ℝ) (hu : 0 < u)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    ((k : ℝ) + 1) * ((Fintype.card E : ℝ) + 2 - k) * pairTotal G w u (k - 1) * pairTotal G w u (k + 1)
      ≤ (k : ℝ) * ((Fintype.card E : ℝ) + 1 - k) * pairTotal G w u k ^ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, Fintype.card E = k' + l + 1 := ⟨Fintype.card E - k' - 1, by omega⟩
  have h1 : G.Indep ({Sum.inr 1} : Set (E ⊕ Fin 2)) :=
    hpair.subset (by simp)
  let L1 : Matroid (Option E) := G.comap f1
  let L2 : Fin 1 → Matroid (Option E) := fun _ => (G.contract {Sum.inr 1}).comap f2
  have hf1 : ∀ x : E, f1 (some x) = Sum.inl x := fun x => rfl
  have hf2 : ∀ x : E, f2 (some x) = Sum.inl x := fun x => rfl
  have hnot : ∀ S : Finset E, (Sum.inr 1 : E ⊕ Fin 2) ∉ S.map Function.Embedding.inl := by
    intro S; simp
  have hP1 : ∀ S, famP L1 S ↔ G.Indep ((S.map Function.Embedding.inl : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) :=
    comap_famP f1_injective hf1 G
  have hQ1 : ∀ S, famQ L1 S ↔
      G.Indep ((insert (Sum.inr 1) (S.map Function.Embedding.inl) : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) :=
    comap_famQ f1_injective hf1 G
  have hP2 : ∀ i S, famP (L2 i) S ↔
      G.Indep ((insert (Sum.inr 1) (S.map Function.Embedding.inl) : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) := by
    intro i S
    rw [comap_famP f2_injective hf2, contract_one_indep G h1 _ (hnot S)]
  have hQ2 : ∀ i S, famQ (L2 i) S ↔
      G.Indep ((S.map Function.Embedding.inl ∪ {Sum.inr 0, Sum.inr 1} : Finset (E ⊕ Fin 2)) : Set (E ⊕ Fin 2)) := by
    intro i S
    rw [comap_famQ f2_injective hf2, contract_one_indep G h1 _ (by simp [f2])]
    have : (insert (Sum.inr 1) (insert (f2 none) (S.map Function.Embedding.inl)) :
        Finset (E ⊕ Fin 2)) = S.map Function.Embedding.inl ∪ {Sum.inr 0, Sum.inr 1} := by
      ext y; simp [f2]; tauto
    rw [this]
  have hnl : famQ L1 ∅ := by
    rw [hQ1]; simpa using h1
  have hshared : ∀ i S, famP (L2 i) S ↔ famQ L1 S := by
    intro i S; rw [hP2 i, hQ1]
  have hmain := ext_main H1 H2 w hw (fun _ : Fin 1 => u) (fun _ => hu) L1 L2 hnl hshared k' l hl
  have htot : ∀ j, extTotals L1 L2 w (fun _ => u) j = pairTotal G w u j := by
    intro j
    rw [pairTotal_eq]
    unfold extTotals wsum
    simp only [Fin.sum_univ_one]
    congr 1
    · refine sum_congr rfl fun S _ => ?_
      simp only [hP1]
    · congr 1
      refine sum_congr rfl fun S _ => ?_
      simp only [hQ2]
  simp only [htot] at hmain
  rw [hl]
  simp only [Nat.add_sub_cancel]
  push_cast
  have e1 : ((k' : ℝ) + 1 + 1) = k' + 2 := by ring
  have e2 : ((k' : ℝ) + l + 1 + 2 - (k' + 1)) = l + 2 := by ring
  have e3 : ((k' : ℝ) + l + 1 + 1 - (k' + 1)) = l + 1 := by ring
  rw [e1, e2, e3]
  exact hmain

/-- Binomial form of the grouped-pair special case: the weighted totals divided by `C(n+1, j)`
(`n + 1` items) are log-concave. -/
theorem xie_xu_grouped_pair_binomial (H1 : IndepPolyLorentzian) (H2 : ComplPolyLorentzian)
    (G : Matroid (E ⊕ Fin 2))
    (hpair : G.Indep ({Sum.inr 0, Sum.inr 1} : Set (E ⊕ Fin 2)))
    (w : E → ℝ) (hw : ∀ x, 0 < w x) (u : ℝ) (hu : 0 < u)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card E) :
    (pairTotal G w u (k - 1) / ((Fintype.card E + 1).choose (k - 1) : ℝ))
        * (pairTotal G w u (k + 1) / ((Fintype.card E + 1).choose (k + 1) : ℝ))
      ≤ (pairTotal G w u k / ((Fintype.card E + 1).choose k : ℝ)) ^ 2 := by
  refine binomial_form hk (by omega) ?_
  have := xie_xu_grouped_pair H1 H2 G hpair w hw u hu k hk hkn
  push_cast
  convert this using 3
  ring

end Pair

/-! ## Part 12. The marker system is an additive 2-matroid -/

/-- A family of finite sets is an **additive 2-matroid** (as described in the README): a nonempty
downset in which a feasible set `S` can be augmented by an element of any feasible `T` with
`|T| ≥ |S| + 2`. -/
def IsAdditive2Matroid {α : Type*} [DecidableEq α] (F : Finset α → Prop) : Prop :=
  F ∅ ∧ (∀ S T, F T → S ⊆ T → F S) ∧
    ∀ S T, F S → F T → S.card + 2 ≤ T.card → ∃ x ∈ T, x ∉ S ∧ F (insert x S)

section Additive

variable {E : Type} [Fintype E] [DecidableEq E] {s : ℕ}

lemma toLeft_insert_inl (S : Finset (E ⊕ Fin s)) (x : E) :
    (insert (Sum.inl x) S).toLeft = insert x S.toLeft := by
  ext y; simp

lemma toRight_insert_inl (S : Finset (E ⊕ Fin s)) (x : E) :
    (insert (Sum.inl x) S).toRight = S.toRight := by
  ext y; simp

lemma card_toRight_le_one {M : Matroid E} {N : Fin s → Matroid E} {T : Finset (E ⊕ Fin s)}
    (hT : Feasible M N T) : T.toRight.card ≤ 1 := by
  unfold Feasible at hT
  rcases hT with ⟨h, -⟩ | ⟨i, h, -⟩
  · rw [h]; simp
  · rw [h]; simp

/-- **Additive 2-matroid property** (proof.md, end of "Quotients and augmentation"). -/
theorem feasible_isAdditive2Matroid (M H : Matroid E) (N : Fin s → Matroid E)
    (hMH : IsElemQuotient M H) (hHN : ∀ i, IsElemQuotient H (N i)) :
    IsAdditive2Matroid (Feasible M N) := by
  have hNM : ∀ i (X : Finset E), (N i).Indep (X : Set E) → M.Indep (X : Set E) :=
    fun i X h => hMH.indep_of_indep ((hHN i).indep_of_indep h)
  have hL0 : (∅ : Finset (E ⊕ Fin s)).toLeft = ∅ := by ext; simp
  have hR0 : (∅ : Finset (E ⊕ Fin s)).toRight = ∅ := by ext; simp
  refine ⟨Or.inl ⟨hR0, by rw [hL0]; simp⟩, ?_, ?_⟩
  · intro S T hT hST
    have hL : S.toLeft ⊆ T.toLeft := toLeft_subset_toLeft hST
    have hR : S.toRight ⊆ T.toRight := toRight_subset_toRight hST
    rcases hT with ⟨h, hi⟩ | ⟨i, h, hi⟩
    · rw [h, subset_empty] at hR
      exact Or.inl ⟨hR, hi.subset (by exact_mod_cast hL)⟩
    · rw [h, subset_singleton_iff] at hR
      rcases hR with hR | hR
      · exact Or.inl ⟨hR, (hNM i _ hi).subset (by exact_mod_cast hL)⟩
      · exact Or.inr ⟨i, hR, hi.subset (by exact_mod_cast hL)⟩
  · intro S T hS hT hc
    have cS := card_toLeft_add_card_toRight (u := S)
    have cT := card_toLeft_add_card_toRight (u := T)
    have rT := card_toRight_le_one hT
    -- `T.toLeft` is independent in `M`, and in `H` when `T` is marked
    have hTM : M.Indep (T.toLeft : Set E) := by
      rcases hT with ⟨-, hi⟩ | ⟨i, -, hi⟩
      · exact hi
      · exact hNM i _ hi
    rcases hS with ⟨hSR, hSI⟩ | ⟨i, hSR, hSI⟩
    · -- `S` unmarked: augment in `M`
      rw [hSR, card_empty] at cS
      obtain ⟨x, hxT, hxS, hx⟩ := hSI.augment_finset hTM (by omega)
      refine ⟨Sum.inl x, by simpa using hxT, by simpa using hxS, Or.inl ⟨?_, ?_⟩⟩
      · rw [toRight_insert_inl, hSR]
      · rw [toLeft_insert_inl]; simpa using hx
    · -- `S` marked by `i`: augment in `Nᵢ`
      rw [hSR, card_singleton] at cS
      have hrk : S.toLeft.card + 1 ≤ nrk (N i) T.toLeft := by
        have d2 := (hHN i).drop T.toLeft
        rcases hT with ⟨hTR, hTI⟩ | ⟨j, hTR, hTI⟩
        · rw [hTR, card_empty] at cT
          have d1 := hMH.drop T.toLeft
          rw [nrk_of_indep hTI] at d1
          omega
        · rw [hTR, card_singleton] at cT
          rw [nrk_of_indep ((hHN j).indep_of_indep hTI)] at d2
          omega
      obtain ⟨K, hKT, hK, hKc⟩ := exists_indep_of_le_nrk hrk
      obtain ⟨x, hxK, hxS, hx⟩ := hSI.augment_finset hK (by omega)
      refine ⟨Sum.inl x, by simpa using hKT hxK, by simpa using hxS, Or.inr ⟨i, ?_, ?_⟩⟩
      · rw [toRight_insert_inl, hSR]
      · rw [toLeft_insert_inl]; simpa using hx

end Additive

end

end XieXuMatroidQuotients
