import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete homogeneous sums and Newton interpolation of power series

`hom y N m` is the complete homogeneous symmetric sum of degree `m` in `y 0, …, y (N - 1)`.
The divided difference of `x ↦ ∑ c k * x ^ k` at `y 0, …, y N` is `∑ c k * hom y (N + 1) (k - N)`,
the terms with `k < N` being absent. For nonnegative data this gives the sign of the Newton
coefficients and a bound for the interpolation error, without contour integrals.
-/

namespace ErdosReddyReciprocal

open Finset

/-- Coefficients of `(∑ a m * z ^ m) / (1 - x * z)`. -/
def cons (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => a 0
  | m + 1 => a (m + 1) + x * cons a x m

/-- The complete homogeneous sum of degree `m` in `y 0, …, y (N - 1)`. -/
def hom (y : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 1 else 0
  | N + 1 => cons (hom y N) (y N)

/-- The sequence `a` moved to the right by `j` places. -/
def shift (a : ℕ → ℝ) (j k : ℕ) : ℝ := if j ≤ k then a (k - j) else 0

/-- The product of the differences `x - y i` over the first `N` nodes. -/
def node (y : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range N, (x - y i)

lemma cons_sub (a : ℕ → ℝ) (x z : ℝ) (m : ℕ) :
    cons a x (m + 1) - cons a z (m + 1) = (x - z) * cons (cons a z) x m := by
  induction m with
  | zero => simp only [cons]; ring
  | succ m ih =>
    have h1 : cons a x (m + 1 + 1) = a (m + 1 + 1) + x * cons a x (m + 1) := rfl
    have h2 : cons a z (m + 1 + 1) = a (m + 1 + 1) + z * cons a z (m + 1) := rfl
    have h3 : cons (cons a z) x (m + 1) = cons a z (m + 1) + x * cons (cons a z) x m := rfl
    rw [h1, h2, h3]
    linear_combination x * ih

lemma cons_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ cons a x m := by
  induction m with
  | zero => exact ha 0
  | succ m ih => exact add_nonneg (ha _) (mul_nonneg hx ih)

lemma hom_nonneg {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) (N m : ℕ) : 0 ≤ hom y N m := by
  induction N generalizing m with
  | zero => simp only [hom]; split_ifs <;> norm_num
  | succ N ih => exact cons_nonneg ih (hy N) m

/-- Multiplying by the last variable does not leave the next sum. -/
lemma mul_hom_le {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) (N m j : ℕ) :
    y N ^ j * hom y (N + 1) m ≤ hom y (N + 1) (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc y N ^ (j + 1) * hom y (N + 1) m = y N * (y N ^ j * hom y (N + 1) m) := by ring
      _ ≤ y N * hom y (N + 1) (m + j) := mul_le_mul_of_nonneg_left ih (hy N)
      _ ≤ hom y N (m + j + 1) + y N * hom y (N + 1) (m + j) :=
          le_add_of_nonneg_left (hom_nonneg hy _ _)

lemma shift_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (j k : ℕ) : 0 ≤ shift a j k := by
  unfold shift; split_ifs
  · exact ha _
  · exact le_rfl

/-- Newton interpolation of a monomial, with its exact remainder. -/
lemma pow_eq_newton (y : ℕ → ℝ) (x : ℝ) (N k : ℕ) :
    x ^ k = ∑ j ∈ range N, shift (hom y (j + 1)) j k * node y j x
      + node y N x * shift (cons (hom y N) x) N k := by
  induction N with
  | zero =>
    have : ∀ k, cons (hom y 0) x k = x ^ k := by
      intro k
      induction k with
      | zero => simp [cons, hom]
      | succ k ih =>
        have : cons (hom y 0) x (k + 1) = 0 + x * cons (hom y 0) x k := rfl
        rw [this, ih]; ring
    simp [shift, node, this]
  | succ N ih =>
    have key : shift (cons (hom y N) x) N k = shift (hom y (N + 1)) N k
        + (x - y N) * shift (cons (hom y (N + 1)) x) (N + 1) k := by
      rcases lt_trichotomy k N with h | h | h
      · simp [shift, Nat.not_le.2 h, Nat.not_le.2 (h.trans (Nat.lt_succ_self N))]
      · subst h; simp [shift, hom, cons]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
        have h1 : N + m + 1 - N = m + 1 := by omega
        have h2 : N + m + 1 - (N + 1) = m := by omega
        rw [shift, shift, shift, ite_eq_left (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega), h1, h2]
        have := cons_sub (hom y N) x (y N) m
        change _ = cons (hom y N) (y N) (m + 1) + (x - y N) * cons (cons (hom y N) (y N)) x m
        linarith
    rw [ih, sum_range_succ, key]
    simp only [node, prod_range_succ]
    ring

/-- Dividing a generating function by `1 - x * z`. -/
lemma hasSum_cons {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {x z A : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : x * z < 1) (h : HasSum (fun m => a m * z ^ m) A) :
    HasSum (fun m => cons a x m * z ^ m) (A / (1 - x * z)) := by
  have h0 : ∀ m, 0 ≤ a m * z ^ m := fun m => mul_nonneg (ha m) (pow_nonneg hz m)
  have hc : ∀ m, 0 ≤ cons a x m * z ^ m :=
    fun m => mul_nonneg (cons_nonneg ha hx m) (pow_nonneg hz m)
  have hd : 0 < 1 - x * z := by linarith
  have rec1 : ∀ m, cons a x (m + 1) * z ^ (m + 1)
      = a (m + 1) * z ^ (m + 1) + x * z * (cons a x m * z ^ m) := by
    intro m; simp only [cons]; ring
  have hb : ∀ M, ∑ m ∈ range M, cons a x m * z ^ m ≤ A / (1 - x * z) := by
    intro M
    cases M with
    | zero => simpa using div_nonneg (h.nonneg h0) hd.le
    | succ M =>
      have e1 : ∑ m ∈ range (M + 1), cons a x m * z ^ m
          = ∑ m ∈ range (M + 1), a m * z ^ m + x * z * ∑ m ∈ range M, cons a x m * z ^ m := by
        rw [sum_range_succ', sum_range_succ' (fun m => a m * z ^ m), mul_sum]
        rw [sum_congr rfl fun m _ => rec1 m, sum_add_distrib]
        simp only [cons]; ring
      have e2 : ∑ m ∈ range (M + 1), a m * z ^ m ≤ A := sum_le_hasSum _ (fun m _ => h0 m) h
      have e3 : ∑ m ∈ range M, cons a x m * z ^ m ≤ ∑ m ∈ range (M + 1), cons a x m * z ^ m := by
        rw [sum_range_succ]; exact le_add_of_nonneg_right (hc M)
      have e4 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hx hz)
      rw [le_div_iff₀ hd]; nlinarith
  have hs : Summable (fun m => cons a x m * z ^ m) := summable_of_sum_range_le hc hb
  have e := hs.sum_add_tsum_nat_add 1
  have e' := h.summable.sum_add_tsum_nat_add 1
  simp only [rec1] at e
  rw [((summable_nat_add_iff 1).2 h.summable).tsum_add (hs.mul_left _), tsum_mul_left] at e
  rw [h.tsum_eq] at e'
  have : ∑' m, cons a x m * z ^ m = A / (1 - x * z) := by
    rw [eq_div_iff hd.ne']
    simp only [sum_range_one, cons] at e e'
    linarith
  rw [← this]; exact hs.hasSum

lemma hasSum_hom {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) {z : ℝ} (hz : 0 ≤ z) (N : ℕ)
    (hyz : ∀ i < N, y i * z < 1) :
    HasSum (fun m => hom y N m * z ^ m) (∏ i ∈ range N, (1 - y i * z))⁻¹ := by
  induction N with
  | zero =>
    have : (fun m => hom y 0 m * z ^ m) = fun m => if m = 0 then 1 else 0 := by
      funext m; by_cases h : m = 0 <;> simp [hom, h]
    rw [this]; simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ N ih =>
    have := hasSum_cons (hom_nonneg hy N) (hy N) hz (hyz N (Nat.lt_succ_self N))
      (ih fun i hi => hyz i (hi.trans (Nat.lt_succ_self N)))
    rw [prod_range_succ, mul_inv, ← div_eq_mul_inv]; exact this

/-- The generating function at `1 / s`, written with the node product. -/
lemma hasSum_hom_inv {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) {s : ℝ} (hs : 0 < s) (N : ℕ)
    (hys : ∀ i < N, y i < s) :
    HasSum (fun m => hom y N m * s⁻¹ ^ m) (s ^ N / node y N s) := by
  convert hasSum_hom hy (inv_nonneg.2 hs.le) N ?_ using 1
  · have : ∀ i ∈ range N, 1 - y i * s⁻¹ = (s - y i) * s⁻¹ := by
      intro i _; field_simp
    rw [prod_congr rfl this, prod_mul_distrib, node]
    simp [div_eq_mul_inv]
  · intro i hi; rw [← div_eq_mul_inv, div_lt_one hs]; exact hys i hi

/-- The divided difference of `∑ c k * x ^ k` at `y 0, …, y j`. -/
noncomputable def dd (c : ℕ → ℝ) (y : ℕ → ℝ) (j : ℕ) : ℝ := ∑' k, c k * shift (hom y (j + 1)) j k

section Series

variable {c y : ℕ → ℝ} {F : ℝ → ℝ} {s : ℝ}

/-- A coefficient bound for a nonnegative series gives summability of the shifted product. -/
lemma summable_shift (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hs : 0 < s) {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {A : ℝ}
    (h : HasSum (fun m => a m * s⁻¹ ^ m) A) (j : ℕ) :
    Summable (fun k => c k * shift a j k) ∧
      ∑' k, c k * shift a j k ≤ F s * A / s ^ j := by
  have hb : ∀ k, c k * shift a j k ≤ c k * s ^ k * (A / s ^ j) := by
    intro k
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc k)
    unfold shift
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : a m * s⁻¹ ^ m ≤ A :=
        le_hasSum h m fun i _ => mul_nonneg (ha i) (pow_nonneg (inv_nonneg.2 hs.le) i)
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hs m)] at h1
      have h2 : s ^ (j + m) * (A / s ^ j) = A * s ^ m := by
        rw [pow_add]; field_simp
      rw [h2, Nat.add_sub_cancel_left]; exact h1
    · refine mul_nonneg (pow_nonneg hs.le k) (div_nonneg (h.nonneg fun i => ?_)
        (pow_nonneg hs.le j))
      exact mul_nonneg (ha i) (pow_nonneg (inv_nonneg.2 hs.le) i)
  have hS := (hF s).mul_right (A / s ^ j)
  have h1 : Summable (fun k => c k * shift a j k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hc k) (shift_nonneg ha j k)) hb hS.summable
  refine ⟨h1, ?_⟩
  rw [mul_div_assoc, ← hS.tsum_eq]
  exact h1.tsum_le_tsum hb hS.summable

lemma dd_nonneg (hc : ∀ k, 0 ≤ c k) (hy : ∀ i, 0 ≤ y i) (j : ℕ) : 0 ≤ dd c y j :=
  tsum_nonneg fun k => mul_nonneg (hc k) (shift_nonneg (hom_nonneg hy _) j k)

lemma summable_dd (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (j : ℕ) :
    Summable (fun k => c k * shift (hom y (j + 1)) j k) :=
  (summable_shift hc hF hs (hom_nonneg hy _)
    (hasSum_hom_inv hy hs (j + 1) fun i _ => hys i) j).1

open Polynomial in
/-- The Newton form of the interpolating polynomial at `y 0, …, y (N - 1)`. -/
noncomputable def newton (c y : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ range N, C (dd c y j) * Lagrange.nodal (range j) y

lemma eval_newton (N : ℕ) (x : ℝ) :
    (newton c y N).eval x = ∑ j ∈ range N, dd c y j * node y j x := by
  simp [newton, Polynomial.eval_finsetSum, Lagrange.eval_nodal, node]

lemma degree_newton (N : ℕ) : (newton c y N).degree < N := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 ?_
  intro j hj
  rw [← Polynomial.smul_eq_C_mul]
  refine (Polynomial.degree_smul_le _ _).trans_lt ?_
  rw [Lagrange.degree_nodal, card_range]
  exact Nat.cast_lt.2 (mem_range.1 hj)

lemma coeff_newton (d : ℕ) : (newton c y (d + 1)).coeff d = dd c y d := by
  have h : newton c y (d + 1)
      = newton c y d + Polynomial.C (dd c y d) * Lagrange.nodal (range d) y := by
    simp [newton, sum_range_succ]
  have h2 : (Lagrange.nodal (range d) y).coeff d = 1 := by
    have := (Lagrange.nodal_monic (s := range d) (v := y)).coeff_natDegree
    rwa [Lagrange.natDegree_nodal, card_range] at this
  rw [h, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt (degree_newton d),
    Polynomial.coeff_C_mul, h2]
  ring

/-- The exact interpolation error. -/
lemma sub_newton (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hxs : x < s) :
    F x - (newton c y N).eval x
      = node y N x * ∑' k, c k * shift (cons (hom y N) x) N k := by
  have hg := hasSum_cons (hom_nonneg hy N) hx (inv_nonneg.2 hs.le)
    (by rwa [← div_eq_mul_inv, div_lt_one hs]) (hasSum_hom_inv hy hs N fun i _ => hys i)
  have h1 := (summable_shift hc hF hs (cons_nonneg (hom_nonneg hy N) hx) hg N).1
  have h2 := h1.hasSum.mul_left (node y N x)
  have h3 : HasSum (fun k => ∑ j ∈ range N, c k * shift (hom y (j + 1)) j k * node y j x)
      (∑ j ∈ range N, dd c y j * node y j x) :=
    hasSum_sum fun j _ => (summable_dd hc hF hy hs hys j).hasSum.mul_right _
  have h4 := h3.add h2
  have h5 : (fun k => ∑ j ∈ range N, c k * shift (hom y (j + 1)) j k * node y j x
      + node y N x * (c k * shift (cons (hom y N) x) N k)) = fun k => c k * x ^ k := by
    funext k
    conv_rhs => rw [pow_eq_newton y x N k, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · ring
  rw [h5] at h4
  rw [(hF x).unique h4, eval_newton]; ring

/-- The bound for the interpolation error in terms of the value at a larger point `s`. -/
lemma abs_sub_newton_le (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hxs : x < s) :
    |F x - (newton c y N).eval x|
      ≤ |node y N x| * (s / (s - x) * (F s / node y N s)) := by
  have hg := hasSum_cons (hom_nonneg hy N) hx (inv_nonneg.2 hs.le)
    (by rwa [← div_eq_mul_inv, div_lt_one hs]) (hasSum_hom_inv hy hs N fun i _ => hys i)
  have h0 := cons_nonneg (hom_nonneg hy N) hx
  have h1 := (summable_shift hc hF hs h0 hg N).2
  rw [sub_newton hc hF hy hs hys N hx hxs, abs_mul, abs_of_nonneg
    (tsum_nonneg fun k => mul_nonneg (hc k) (shift_nonneg h0 N k))]
  refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (abs_nonneg _)
  have h2 : s - x ≠ 0 := by linarith
  have h3 : node y N s ≠ 0 := prod_ne_zero_iff.2 fun i _ => by linarith [hys i]
  have h4 : 1 - x * s⁻¹ = (s - x) / s := by field_simp
  rw [h4]; field_simp

lemma newton_eval_node (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (N : ℕ) {i : ℕ} (hi : i < N) :
    (newton c y N).eval (y i) = F (y i) := by
  have h := sub_newton hc hF hy hs hys N (hy i) (hys i)
  have h0 : node y N (y i) = 0 := prod_eq_zero (mem_range.2 hi) (sub_self _)
  rw [h0, zero_mul] at h; linarith

/-- Beyond the last node the interpolant is nondecreasing. -/
lemma newton_mono (hc : ∀ k, 0 ≤ c k) (hy : ∀ i, 0 ≤ y i) (N : ℕ) {X x : ℝ}
    (hX : ∀ i, y i ≤ X) (hx : X ≤ x) :
    (newton c y N).eval X ≤ (newton c y N).eval x := by
  rw [eval_newton, eval_newton]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (dd_nonneg hc hy j)
  exact Finset.prod_le_prod₀ (fun i _ => sub_nonneg.2 (hX i)) fun i _ => by linarith

/-- The divided difference does not see polynomials of lower degree. -/
lemma dd_eq_sum (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (d : ℕ)
    (hinj : Set.InjOn y (range (d + 1) : Finset ℕ)) (P : Polynomial ℝ) (hP : P.natDegree < d) :
    dd c y d = ∑ i ∈ range (d + 1), (F (y i) - P.eval (y i))
      / ∏ j ∈ (range (d + 1)).erase i, (y i - y j) := by
  have hdeg : (newton c y (d + 1) - P).degree < (range (d + 1)).card := by
    rw [card_range]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_newton _) ?_)
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast hP.trans (Nat.lt_succ_self d)
  have h := Lagrange.coeff_eq_sum hinj hdeg
  rw [card_range, Nat.add_sub_cancel, Polynomial.coeff_sub, coeff_newton,
    Polynomial.coeff_eq_zero_of_natDegree_lt hP, sub_zero] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  rw [Polynomial.eval_sub, newton_eval_node hc hF hy hs hys _ (mem_range.1 hi)]

/-- One term of the divided difference is a lower bound for it. -/
lemma le_dd (hc : ∀ k, 0 ≤ c k) (hF : ∀ x, HasSum (fun k => c k * x ^ k) (F x))
    (hy : ∀ i, 0 ≤ y i) (hs : 0 < s) (hys : ∀ i, y i < s) (d m : ℕ) :
    c (d + m) * hom y (d + 1) m ≤ dd c y d := by
  have := (summable_dd hc hF hy hs hys d).le_tsum (d + m)
    fun k _ => mul_nonneg (hc k) (shift_nonneg (hom_nonneg hy _) d k)
  rw [shift, ite_eq_left (Nat.le_add_right d m), Nat.add_sub_cancel_left] at this
  exact this

end Series

end ErdosReddyReciprocal
