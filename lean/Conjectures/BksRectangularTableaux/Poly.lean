-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksSkewNormality.Hook
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# Rectangular tableaux: the major-index polynomial

Definitions for the rectangle with `d` rows and `L` columns, and the algebraic part (R1) of the
proof in `results/bks-rectangular-tableaux/RECTANGLES.md`.  The major-index hook formula is taken
from `Conjectures.BksSkewNormality.Hook`, where it is proved for every straight shape.
-/

open scoped Classical
open Polynomial BksSkewNormality

namespace BksRectangularTableaux

/-- Cells `(row, column)` of the rectangle with `d` rows and `L` columns. -/
def rect (d L : ℕ) : Diagram := Finset.range d ×ˢ Finset.range L

lemma rect_straight (d L : ℕ) : straight (rect d L) := by
  intro p hp q hq
  simp only [rect, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨lt_of_le_of_lt hq.1 hp.1, lt_of_le_of_lt hq.2 hp.2⟩

lemma rect_card (d L : ℕ) : (rect d L).card = d * L := by
  simp [rect]

/-- The dense set of nonzero complex numbers that are not roots of unity. -/
lemma generic_dense : Dense {w : ℂ | w ≠ 0 ∧ ∀ k : ℕ, w^(k+1) ≠ 1} := by
  have hc : Set.Countable ({0} ∪ ⋃ k : ℕ, {w : ℂ | w^(k+1) = 1}) := by
    apply Set.Countable.union (Set.countable_singleton 0)
    apply Set.countable_iUnion
    intro k
    apply Set.Finite.countable
    apply Set.Finite.subset (Multiset.finite_toSet (Polynomial.nthRoots (k+1) (1:ℂ)))
    intro w hw
    exact (Polynomial.mem_nthRoots (Nat.succ_pos k)).2 hw
  have := hc.dense_compl ℝ
  convert this using 1
  ext w
  simp

/-- The hook formula of `BksSkewNormality.Straight` at every complex number. -/
lemma hook_all (s : Diagram) (hs : straight s) (w : ℂ) :
    (∑ f ∈ tabs s, w ^ major f) * ∏ p ∈ s, (1 - w ^ Straight.hk s p) =
      w ^ (∑ p ∈ s, p.1) * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)) := by
  have hb := Straight.hook_formula_gen s hs
  have := Continuous.ext_on generic_dense
    (f := fun w => (∑ f ∈ tabs s, w ^ major f) * ∏ p ∈ s, (1 - w ^ Straight.hk s p))
    (g := fun w => w ^ (∑ p ∈ s, p.1) * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)))
    (by fun_prop) (by fun_prop) (by
      intro w hw
      have := hb w hw.1 hw.2
      rw [← Straight.tabs_sum] at this
      exact this)
  exact congrFun this w

/-- The hook formula as an identity of integer polynomials. -/
lemma hook_poly (s : Diagram) (hs : straight s) :
    (∑ f ∈ tabs s, (X : ℤ[X]) ^ major f) * ∏ p ∈ s, (1 - X ^ Straight.hk s p) =
      X ^ (∑ p ∈ s, p.1) * ∏ j ∈ Finset.range s.card, (1 - X^(j+1)) := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
  apply Polynomial.funext
  intro w
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_mul, eval_finsetSum,
    eval_prod, eval_sub, eval_pow, eval_X, eval_one]
  exact hook_all s hs w

/-! ## Hooks of a rectangle -/

lemma hk_rect {d L i j : ℕ} (hi : i < d) (hj : j < L) :
    Straight.hk (rect d L) (i, j) = (d - 1 - i) + (L - 1 - j) + 1 := by
  unfold Straight.hk
  have hset : (rect d L).filter (fun q : ℕ × ℕ => (q.1 = (i, j).1 ∧ (i, j).2 < q.2) ∨
      (q.2 = (i, j).2 ∧ (i, j).1 < q.1)) =
      (Finset.Ioo i d ×ˢ {j}) ∪ ({i} ×ˢ Finset.Ioo j L) := by
    ext ⟨a, b⟩
    simp only [rect, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ioo, Finset.mem_singleton]
    omega
  rw [hset, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Nat.card_Ioo, Finset.card_singleton]
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_Ioo, Finset.mem_singleton] at h1 h2
    omega

/-- The product of `1 - X^h` over the hooks `h = i + j + 1` of the rectangle. -/
noncomputable def hookProd (d L : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range L, (1 - X ^ (i + j + 1))

/-- `(1 - X)(1 - X^2) ⋯ (1 - X^n)`. -/
noncomputable def facProd (n : ℕ) : ℤ[X] := ∏ j ∈ Finset.range n, (1 - X ^ (j + 1))

lemma prod_hk_rect (d L : ℕ) :
    ∏ p ∈ rect d L, (1 - (X : ℤ[X]) ^ Straight.hk (rect d L) p) = hookProd d L := by
  rw [show (∏ p ∈ rect d L, (1 - (X : ℤ[X]) ^ Straight.hk (rect d L) p)) =
      ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range L, (1 - (X : ℤ[X]) ^ Straight.hk (rect d L) (i, j))
      from Finset.prod_product _ _ _]
  have : ∀ i ∈ Finset.range d, ∏ j ∈ Finset.range L,
      (1 - (X : ℤ[X]) ^ Straight.hk (rect d L) (i, j)) =
      ∏ j ∈ Finset.range L, (1 - X ^ ((d - 1 - i) + (L - 1 - j) + 1)) := by
    intro i hi
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hk_rect (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)]
  rw [Finset.prod_congr rfl this, hookProd]
  rw [Finset.prod_range_reflect (fun i => ∏ j ∈ Finset.range L, (1 - (X : ℤ[X]) ^ (i + (L - 1 - j) + 1))) d]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.prod_range_reflect (fun j => (1 - (X : ℤ[X]) ^ (i + j + 1))) L

/-! ## The shifted polynomial -/

/-- The minimum `∑ (i - 1) λ_i` of the major index: the sum of the (zero-based) row indices. -/
def minMaj (d L : ℕ) : ℕ := ∑ p ∈ rect d L, p.1

lemma minMaj_eq (d L : ℕ) : minMaj d L = L * ∑ i ∈ Finset.range d, i := by
  rw [minMaj, rect, Finset.sum_product]
  simp [Finset.sum_const, Finset.card_range, Finset.mul_sum]

/-- `f_k`: the number of standard tableaux of the `d × L` rectangle with major index
`minMaj d L + k`. -/
noncomputable def count (d L k : ℕ) : ℕ :=
  ((tabs (rect d L)).filter fun T => major T = minMaj d L + k).card

/-- The top shifted degree `D = n (d - 1) (L - 1) / 2` with `n = d L`. -/
def topDeg (d L : ℕ) : ℕ := d * L * ((d - 1) * (L - 1)) / 2

lemma one_sub_X_pow_ne_zero {e : ℕ} (he : 0 < e) : (1 - (X : ℤ[X]) ^ e) ≠ 0 := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_one, coeff_X_pow, he.ne] at this

lemma eval_zero_one_sub {e : ℕ} (he : 0 < e) : (1 - (X : ℤ[X]) ^ e).eval 0 = 1 := by
  simp [zero_pow he.ne']

lemma hookProd_ne_zero (d L : ℕ) : hookProd d L ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    one_sub_X_pow_ne_zero (Nat.succ_pos _)

lemma facProd_ne_zero (n : ℕ) : facProd n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => one_sub_X_pow_ne_zero (Nat.succ_pos _)

lemma eval_zero_hookProd (d L : ℕ) : (hookProd d L).eval 0 = 1 := by
  simp [hookProd, eval_prod]

lemma eval_zero_facProd (n : ℕ) : (facProd n).eval 0 = 1 := by
  simp [facProd, eval_prod]

/-- `∑_T X^{maj T}`. -/
noncomputable def majPoly (d L : ℕ) : ℤ[X] := ∑ T ∈ tabs (rect d L), X ^ major T

lemma majPoly_mul (d L : ℕ) :
    majPoly d L * hookProd d L = X ^ minMaj d L * facProd (d * L) := by
  have := hook_poly (rect d L) (rect_straight d L)
  rw [prod_hk_rect, rect_card] at this
  exact this

lemma coeff_majPoly (d L m : ℕ) :
    (majPoly d L).coeff m = (((tabs (rect d L)).filter fun T => major T = m).card : ℤ) := by
  rw [majPoly, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext T
  simp [eq_comm]

lemma natTrailingDegree_majPoly (d L : ℕ) : (majPoly d L).natTrailingDegree = minMaj d L := by
  have h := congrArg natTrailingDegree (majPoly_mul d L)
  have hm : majPoly d L ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have := majPoly_mul d L
    rw [h0, zero_mul] at this
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) (facProd_ne_zero _)) this.symm
  rw [natTrailingDegree_mul hm (hookProd_ne_zero d L),
    natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (facProd_ne_zero _)] at h
  have h1 : (hookProd d L).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; right
    rw [coeff_zero_eq_eval_zero, eval_zero_hookProd]; exact one_ne_zero
  have h2 : (facProd (d * L)).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; right
    rw [coeff_zero_eq_eval_zero, eval_zero_facProd]; exact one_ne_zero
  rw [h1, h2, natTrailingDegree_X_pow] at h
  omega

/-- Every standard tableau of the rectangle has major index at least `minMaj d L`. -/
theorem minMaj_le_major {d L : ℕ} {T} (hT : T ∈ tabs (rect d L)) : minMaj d L ≤ major T := by
  rw [← natTrailingDegree_majPoly]
  apply natTrailingDegree_le_of_ne_zero
  rw [coeff_majPoly]
  have : 0 < ((tabs (rect d L)).filter fun T' => major T' = major T).card :=
    Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨hT, rfl⟩⟩
  exact_mod_cast this.ne'

/-- The shifted major-index polynomial `F(q) = ∑_k f_k q^k`. -/
noncomputable def shifted (d L : ℕ) : ℤ[X] := ∑ T ∈ tabs (rect d L), X ^ (major T - minMaj d L)

lemma majPoly_eq (d L : ℕ) : majPoly d L = X ^ minMaj d L * shifted d L := by
  rw [majPoly, shifted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← pow_add, Nat.add_sub_cancel' (minMaj_le_major hT)]

lemma coeff_shifted (d L k : ℕ) : (shifted d L).coeff k = (count d L k : ℤ) := by
  have h := coeff_majPoly d L (minMaj d L + k)
  rw [majPoly_eq, coeff_X_pow_mul'] at h
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at h
  rw [h, count]

lemma shifted_mul (d L : ℕ) : shifted d L * hookProd d L = facProd (d * L) := by
  have h := majPoly_mul d L
  rw [majPoly_eq, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

lemma shifted_ne_zero (d L : ℕ) : shifted d L ≠ 0 := by
  intro h
  have := shifted_mul d L
  rw [h, zero_mul] at this
  exact facProd_ne_zero _ this.symm

/-- `f_0 = 1`: the minimum `minMaj d L` is attained exactly once. -/
theorem count_zero (d L : ℕ) : count d L 0 = 1 := by
  have h := congrArg (eval 0) (shifted_mul d L)
  rw [eval_mul, eval_zero_hookProd, eval_zero_facProd, mul_one, ← coeff_zero_eq_eval_zero,
    coeff_shifted] at h
  exact_mod_cast h

/-! ## The canceled quotient (R1) -/

/-- The remaining denominator `∏ (1 - X^b)` over `b = i + j`, `1 ≤ i ≤ d - 1`, `1 ≤ j ≤ L - 1`. -/
noncomputable def denProd (d L : ℕ) : ℤ[X] :=
  ∏ x ∈ Finset.range (d - 1) ×ˢ Finset.range (L - 1), (1 - X ^ (x.1 + x.2 + 2))

/-- The remaining numerator `∏ (1 - X^a)` over `L + d ≤ a ≤ d L`. -/
noncomputable def numProd (d L : ℕ) : ℤ[X] :=
  ∏ a ∈ Finset.range ((d - 1) * (L - 1)), (1 - X ^ (L + d + a))

lemma denProd_ne_zero (d L : ℕ) : denProd d L ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => one_sub_X_pow_ne_zero (by omega)

lemma numProd_ne_zero {d : ℕ} (hd : 1 ≤ d) (L : ℕ) : numProd d L ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => one_sub_X_pow_ne_zero (by omega)

lemma hookProd_split (p q : ℕ) :
    hookProd (p + 1) (q + 1) = facProd (q + 1 + p) * denProd (p + 1) (q + 1) := by
  rw [hookProd, Finset.prod_range_succ', facProd, Finset.prod_range_add _ (q + 1) p, denProd,
    Nat.add_sub_cancel, Nat.add_sub_cancel, Finset.prod_product]
  have h1 : ∀ i ∈ Finset.range p, ∏ j ∈ Finset.range (q + 1), (1 - (X : ℤ[X]) ^ (i + 1 + j + 1)) =
      (∏ j ∈ Finset.range q, (1 - X ^ (i + j + 2))) * (1 - X ^ (q + 1 + i + 1)) := by
    intro i _
    rw [Finset.prod_range_succ]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by ring_nf
    · ring_nf
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  simp only [zero_add]
  ring

lemma facProd_split (p q : ℕ) :
    facProd ((p + 1) * (q + 1)) = facProd (q + 1 + p) * numProd (p + 1) (q + 1) := by
  rw [show (p + 1) * (q + 1) = (q + 1 + p) + p * q by ring, facProd,
    Finset.prod_range_add _ (q + 1 + p) (p * q),
    numProd, Nat.add_sub_cancel, Nat.add_sub_cancel]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by ring_nf

/-- (R1), canceled form: `F(q) ∏_b (1 - q^b) = ∏_a (1 - q^a)`. -/
theorem shifted_mul_denProd {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    shifted d L * denProd d L = numProd d L := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  have h := shifted_mul (p + 1) (q + 1)
  rw [hookProd_split, facProd_split] at h
  have hf : facProd (q + 1 + p) ≠ 0 := facProd_ne_zero _
  apply mul_left_cancel₀ hf
  rw [← h]; ring

/-- The polynomial is unchanged when the rectangle is transposed. -/
theorem shifted_comm {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) : shifted d L = shifted L d := by
  have h1 := shifted_mul_denProd hd hL
  have h2 := shifted_mul_denProd hL hd
  have hden : denProd L d = denProd d L := by
    rw [denProd, denProd, Finset.prod_product, Finset.prod_product, Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring_nf
  have hnum : numProd L d = numProd d L := by
    rw [numProd, numProd, mul_comm, add_comm]
  rw [hden, hnum, ← h1] at h2
  exact (mul_right_cancel₀ (denProd_ne_zero d L) h2).symm

theorem count_comm {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (k : ℕ) : count d L k = count L d k := by
  have h := congrArg (fun P => Polynomial.coeff P k) (shifted_comm hd hL)
  simp only [coeff_shifted] at h
  exact_mod_cast h

/-! ## Degree and symmetry -/

lemma natDegree_one_sub (e : ℕ) : (1 - (X : ℤ[X]) ^ e).natDegree = e := by
  rw [← neg_sub, natDegree_neg, ← C_1, natDegree_X_pow_sub_C]

lemma reflect_one_sub (e : ℕ) : reflect e (1 - (X : ℤ[X]) ^ e) = -(1 - X ^ e) := by
  rw [reflect_sub, ← C_1, reflect_C, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero,
    C_1]
  ring

lemma natDegree_prod_one_sub_le {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    (∏ i ∈ s, (1 - (X : ℤ[X]) ^ e i)).natDegree ≤ ∑ i ∈ s, e i := by
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (natDegree_sub_le _ _).trans ?_
  simp

lemma reflect_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    reflect (∑ i ∈ s, e i) (∏ i ∈ s, (1 - (X : ℤ[X]) ^ e i)) =
      (-1) ^ s.card * ∏ i ∈ s, (1 - X ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      reflect_mul _ _ ((natDegree_sub_le _ _).trans (by simp)) (natDegree_prod_one_sub_le s e),
      ih, reflect_one_sub]
    ring

lemma natDegree_denProd (d L : ℕ) : (denProd d L).natDegree =
    ∑ x ∈ Finset.range (d - 1) ×ˢ Finset.range (L - 1), (x.1 + x.2 + 2) := by
  rw [denProd, natDegree_prod _ _ fun _ _ => one_sub_X_pow_ne_zero (by omega)]
  exact Finset.sum_congr rfl fun x _ => natDegree_one_sub _

lemma natDegree_numProd {d : ℕ} (hd : 1 ≤ d) (L : ℕ) : (numProd d L).natDegree =
    ∑ a ∈ Finset.range ((d - 1) * (L - 1)), (L + d + a) := by
  rw [numProd, natDegree_prod _ _ fun _ _ => one_sub_X_pow_ne_zero (by omega)]
  exact Finset.sum_congr rfl fun x _ => natDegree_one_sub _

lemma sum_id_two (m : ℕ) : (∑ j ∈ Finset.range m, j) * 2 + m = m * m := by
  rw [Finset.sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => simp; ring

/-- The degree of the shifted polynomial is `D = n (d - 1) (L - 1) / 2`. -/
theorem natDegree_shifted {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (shifted d L).natDegree = topDeg d L := by
  have h := congrArg natDegree (shifted_mul_denProd hd hL)
  rw [natDegree_mul (shifted_ne_zero d L) (denProd_ne_zero d L), natDegree_denProd,
    natDegree_numProd hd] at h
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have e1 : ∑ x ∈ Finset.range p ×ˢ Finset.range q, (x.1 + x.2 + 2) =
      q * ∑ i ∈ Finset.range p, i + p * ∑ j ∈ Finset.range q, j + 2 * (p * q) := by
    rw [Finset.sum_product]
    have hin : ∀ x ∈ Finset.range p, ∑ y ∈ Finset.range q, (x + y + 2) =
        q * x + ∑ j ∈ Finset.range q, j + 2 * q := by
      intro x _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hin]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have e2 : ∑ a ∈ Finset.range (p * q), (q + 1 + (p + 1) + a) =
      p * q * (p + q + 2) + ∑ a ∈ Finset.range (p * q), a := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [e1, e2] at h
  have h1 := sum_id_two p
  have h2 := sum_id_two q
  have h3 := sum_id_two (p * q)
  rw [topDeg, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have key : (shifted (p + 1) (q + 1)).natDegree * 2 = (p + 1) * (q + 1) * (p * q) := by
    zify at h h1 h2 h3 ⊢
    linear_combination 2 * h - (q : ℤ) * h1 - (p : ℤ) * h2 + h3
  omega

/-- Symmetry `f_k = f_{D - k}`. -/
theorem count_symm {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : k ≤ topDeg d L) :
    count d L k = count d L (topDeg d L - k) := by
  have hdeg := natDegree_shifted hd hL
  have hsum : topDeg d L + (denProd d L).natDegree = (numProd d L).natDegree := by
    rw [← hdeg, ← natDegree_mul (shifted_ne_zero d L) (denProd_ne_zero d L),
      shifted_mul_denProd hd hL]
  have hcard : (Finset.range (d - 1) ×ˢ Finset.range (L - 1)).card =
      (Finset.range ((d - 1) * (L - 1))).card := by simp
  have hr := congrArg (reflect (numProd d L).natDegree) (shifted_mul_denProd hd hL)
  rw [← hsum, reflect_mul _ _ hdeg.le le_rfl] at hr
  rw [hsum, natDegree_numProd hd, numProd, reflect_prod_one_sub] at hr
  rw [natDegree_denProd, denProd, reflect_prod_one_sub, hcard] at hr
  have hr2 : reflect (topDeg d L) (shifted d L) * ((-1) ^ (Finset.range ((d - 1) * (L - 1))).card *
      denProd d L) = shifted d L * ((-1) ^ (Finset.range ((d - 1) * (L - 1))).card * denProd d L) := by
    have h' : reflect (topDeg d L) (shifted d L) * ((-1) ^ (Finset.range ((d - 1) * (L - 1))).card *
        denProd d L) = (-1) ^ (Finset.range ((d - 1) * (L - 1))).card * numProd d L := hr
    rw [h', ← shifted_mul_denProd hd hL]; ring
  have hne : ((-1 : ℤ[X]) ^ (Finset.range ((d - 1) * (L - 1))).card * denProd d L) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (denProd_ne_zero d L)
  have hG := mul_right_cancel₀ hne hr2
  have := congrArg (fun P => Polynomial.coeff P k) hG
  simp only [coeff_reflect, revAt_le hk, coeff_shifted] at this
  exact_mod_cast this.symm

/-- `f_k = 0` above the top degree. -/
theorem count_eq_zero_of_lt {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : topDeg d L < k) :
    count d L k = 0 := by
  have := coeff_eq_zero_of_natDegree_lt (p := shifted d L) (n := k) (by rw [natDegree_shifted hd hL]; exact hk)
  rw [coeff_shifted] at this
  exact_mod_cast this

/-! ## The first three coefficients -/

lemma exists_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ) (m : ℕ) (he : ∀ i ∈ s, m ≤ e i) :
    ∃ r : ℤ[X], ∏ i ∈ s, (1 - X ^ e i) = 1 + X ^ m * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hm := he a (Finset.mem_insert_self a s)
    refine ⟨r - X ^ (e a - m) - X ^ e a * r, ?_⟩
    rw [Finset.prod_insert ha, hr]
    have : (X : ℤ[X]) ^ e a = X ^ m * X ^ (e a - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
    rw [this]; ring

/-- `f_1 = 0` and `f_2 = 1` when both sides are at least two. -/
theorem count_one_two {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) : count d L 1 = 0 ∧ count d L 2 = 1 := by
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range (d - 1) ×ˢ Finset.range (L - 1) := by
    simp; omega
  obtain ⟨r, hr⟩ := exists_prod_one_sub ((Finset.range (d - 1) ×ˢ Finset.range (L - 1)).erase (0, 0))
    (fun x => x.1 + x.2 + 2) 3 (by
      rintro ⟨a, b⟩ h
      simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq] at h
      omega)
  obtain ⟨u, hu⟩ := exists_prod_one_sub (Finset.range ((d - 1) * (L - 1))) (fun a => L + d + a) 3
    (fun a _ => by omega)
  have hden : denProd d L = (1 - X ^ 2) * (1 + X ^ 3 * r) := by
    rw [denProd, ← Finset.mul_prod_erase _ _ hmem, hr]
    norm_num
  have h := shifted_mul_denProd (by omega : 1 ≤ d) (by omega : 1 ≤ L)
  rw [hden, numProd, hu] at h
  have key : shifted d L - X ^ 2 * shifted d L =
      1 + X ^ 3 * (u - (shifted d L - X ^ 2 * shifted d L) * r) := by
    linear_combination h
  have c1 := congrArg (fun P => Polynomial.coeff P 1) key
  have c2 := congrArg (fun P => Polynomial.coeff P 2) key
  have c0 := count_zero d L
  simp only [coeff_sub, coeff_add, coeff_X_pow_mul', coeff_one, coeff_shifted] at c1 c2
  norm_num at c1 c2
  constructor
  · exact_mod_cast c1
  · have : (count d L 2 : ℤ) = count d L 0 := by linarith
    rw [c0] at this
    exact_mod_cast this

end BksRectangularTableaux
