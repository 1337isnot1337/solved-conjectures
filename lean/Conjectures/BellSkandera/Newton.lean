import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Bell–Skandera: Newton's inequalities

For a real polynomial `f` of degree `n` with only real zeros (`f.roots.card = f.natDegree`) and
positive coefficients, `newton` proves
`c_{j-1} c_{j+1} (j+1) (n-j+1) ≤ c_j^2 j (n-j)` for `0 < j < n`, where `c_i = f.coeff i`.
Equivalently the normalized coefficients `c_j / C(n, j)` form a log-concave sequence.

The proof differentiates `j - 1` times (Rolle's theorem keeps the zeros real), reverses the
polynomial (still real-rooted, because the constant term is nonzero) and applies the
Cauchy–Schwarz inequality to the top three coefficients.
-/

namespace BellSkandera

open Polynomial

/-- Rolle: the derivative of a real-rooted real polynomial is real-rooted. -/
lemma roots_derivative_card {p : ℝ[X]} (hp : p.roots.card = p.natDegree) :
    p.derivative.roots.card = p.derivative.natDegree := by
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' p.derivative
  rw [natDegree_derivative] at h2 ⊢
  omega

lemma roots_iterate_derivative_card {p : ℝ[X]} (hp : p.roots.card = p.natDegree) (k : ℕ) :
    (derivative^[k] p).roots.card = (derivative^[k] p).natDegree := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact roots_derivative_card ih

lemma esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

lemma esymm_one_eq_sum (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [esymm_cons_succ, ih, Multiset.esymm_zero]; simp [add_comm]

lemma two_esymm_two (s : Multiset ℝ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map (· ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [esymm_cons_succ, esymm_one_eq_sum]
    simp only [Multiset.sum_cons, Multiset.map_cons]
    linear_combination ih

/-- Top-coefficient form of Newton's inequality for a real-rooted polynomial. -/
lemma top_newton {h : ℝ[X]} (hs : h.roots.card = h.natDegree) (hm : 2 ≤ h.natDegree) :
    2 * h.natDegree * (h.coeff h.natDegree * h.coeff (h.natDegree - 2)) ≤
      (h.natDegree - 1 : ℕ) * h.coeff (h.natDegree - 1) ^ 2 := by
  set m := h.natDegree with hmdef
  set s := h.roots with hsdef
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hc : ∀ k ≤ m, h.coeff k = h.leadingCoeff * ((-1) ^ (m - k) * s.esymm (m - k)) := by
    intro k hk
    conv_lhs => rw [← hprod]
    rw [coeff_C_mul, Multiset.prod_X_sub_C_coeff s (by omega), hs]
  have e1 := hc (m - 1) (by omega)
  have e2 := hc (m - 2) (by omega)
  rw [show m - (m - 1) = 1 by omega, esymm_one_eq_sum] at e1
  rw [show m - (m - 2) = 2 by omega] at e2
  have hlc : h.coeff m = h.leadingCoeff := rfl
  rw [e1, e2, hlc]
  have hcs := Multiset.sq_sum_le_card_mul_sum_sq (m := s)
  rw [hs] at hcs
  have h2 := two_esymm_two s
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hm1]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlc2 : 0 ≤ h.leadingCoeff ^ 2 := sq_nonneg _
  have key : 2 * (m : ℝ) * s.esymm 2 ≤ ((m : ℝ) - 1) * s.sum ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left key hlc2
  nlinarith

/-- Reversing a real-rooted polynomial with nonzero constant term keeps it real-rooted. -/
lemma roots_reverse_card {h : ℝ[X]} (hs : h.roots.card = h.natDegree) (h0 : h.coeff 0 ≠ 0) :
    h.reverse.roots.card = h.reverse.natDegree := by
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hroots : ∀ x ∈ h.roots, x ≠ 0 := by
    intro x hx hx0
    rw [hx0, mem_roots', IsRoot.def, ← coeff_zero_eq_eval_zero] at hx
    exact h0 hx.2
  rw [← splits_iff_card_roots]
  rw [← hprod, reverse_mul_of_domain, reverse_C]
  refine (Splits.C _).mul ?_
  have : ∀ (t : Multiset ℝ), (∀ x ∈ t, x ≠ 0) →
      Splits ((t.map fun a => X - C a).prod.reverse) := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]; exact Splits.C 1
    | cons a t ih =>
      intro ht
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
      refine Splits.mul ?_ (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx))
      have ha : a ≠ 0 := ht a (Multiset.mem_cons_self a t)
      have : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
        ext n
        rw [coeff_reverse, natDegree_X_sub_C]
        rcases n with _ | _ | n
        · rw [revAt_le (by norm_num)]; simp [coeff_X, coeff_C, ha]
        · rw [revAt_le (by norm_num)]; simp [coeff_X]
        · rw [revAt_eq_self_of_lt (by omega)]
          simp [coeff_X]
      rw [this]
      exact (Splits.C _).mul (Splits.X_sub_C _)
  exact this _ hroots

/-- **Newton's inequalities** for a real-rooted polynomial with positive coefficients. -/
theorem newton {f : ℝ[X]} (hs : f.roots.card = f.natDegree)
    (hpos : ∀ i ≤ f.natDegree, 0 < f.coeff i) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ f.natDegree) :
    f.coeff (j - 1) * f.coeff (j + 1) * ((j + 1) * (f.natDegree - j + 1 : ℕ)) ≤
      f.coeff j ^ 2 * (j * (f.natDegree - j : ℕ)) := by
  set n := f.natDegree with hn
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set h := derivative^[i] f with hh
  have hcoeff : ∀ k, h.coeff k = ((k + i).descFactorial i : ℝ) * f.coeff (k + i) := by
    intro k; rw [hh, coeff_iterate_derivative, nsmul_eq_mul]
  have hdeg : h.natDegree = n - i := by
    apply le_antisymm (natDegree_iterate_derivative f i)
    apply le_natDegree_of_ne_zero
    rw [hcoeff, Nat.sub_add_cancel (by omega)]
    have : (0 : ℝ) < (n.descFactorial i : ℕ) := by
      exact_mod_cast Nat.descFactorial_pos.2 (by omega)
    exact mul_ne_zero this.ne' (hpos n le_rfl).ne'
  have hhs : h.roots.card = h.natDegree := roots_iterate_derivative_card hs i
  have h0 : h.coeff 0 ≠ 0 := by
    rw [hcoeff, zero_add]
    have : (0 : ℝ) < (i.descFactorial i : ℕ) := by
      exact_mod_cast Nat.descFactorial_pos.2 le_rfl
    exact mul_ne_zero this.ne' (hpos i (by omega)).ne'
  set r := h.reverse with hr
  have htrail : h.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr h0)
  have hrdeg : r.natDegree = n - i := by rw [hr, reverse_natDegree, htrail, hdeg]; simp
  have hrs : r.roots.card = r.natDegree := roots_reverse_card hhs h0
  have hrc : ∀ k ≤ n - i, r.coeff k = h.coeff (n - i - k) := by
    intro k hk
    rw [hr, coeff_reverse, hdeg, revAt_le hk]
  have htop := top_newton hrs (by rw [hrdeg]; omega)
  rw [hrdeg, hrc _ le_rfl, hrc _ (by omega), hrc _ (by omega)] at htop
  rw [show n - i - (n - i) = 0 by omega, show n - i - (n - i - 2) = 2 by omega,
    show n - i - (n - i - 1) = 1 by omega, hcoeff, hcoeff, hcoeff] at htop
  simp only [zero_add] at htop
  -- descending factorials
  have d0 : ((i.descFactorial i : ℕ) : ℝ) = (i.factorial : ℝ) := by
    rw [Nat.descFactorial_self]
  have d1 : (((1 + i).descFactorial i : ℕ) : ℝ) = (i + 1) * (i.factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial (n := 1 + i) (k := i) (by omega)
    rw [show 1 + i - i = 1 by omega, Nat.factorial_one, one_mul, add_comm,
      Nat.factorial_succ] at this
    rw [add_comm 1 i, this]; push_cast; ring
  have d2 : (((2 + i).descFactorial i : ℕ) : ℝ) = (i + 2) * (i + 1) * (i.factorial : ℝ) / 2 := by
    have := Nat.factorial_mul_descFactorial (n := 2 + i) (k := i) (by omega)
    rw [show 2 + i - i = 2 by omega, show 2 + i = i + 1 + 1 by ring, Nat.factorial_two,
      Nat.factorial_succ (i + 1), Nat.factorial_succ i] at this
    have h' : ((2 * ((i + 1 + 1).descFactorial i) : ℕ) : ℝ) =
        (((i + 1 + 1) * ((i + 1) * i.factorial)) : ℕ) := by rw [this]
    push_cast at h'
    rw [show 2 + i = i + 1 + 1 by ring]
    linarith
  rw [d0, d1, d2] at htop
  have hF : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hcast1 : ((n - (i + 1) + 1 : ℕ) : ℝ) = (n - i : ℕ) := by
    congr 1; omega
  have hcast2 : ((n - i - 1 : ℕ) : ℝ) = (n - (i + 1) : ℕ) := by
    congr 1
  rw [hcast1, ← hcast2]
  simp only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by ring] at htop ⊢
  push_cast at htop ⊢
  have hF2 : (0 : ℝ) < (i.factorial : ℝ) ^ 2 := by positivity
  have key : (i.factorial : ℝ) ^ 2 * (f.coeff i * f.coeff (i + 2) * ((i + 1 + 1) * (n - i : ℕ))) ≤
      (i.factorial : ℝ) ^ 2 * (f.coeff (i + 1) ^ 2 * ((i + 1) * (n - i - 1 : ℕ))) := by
    have e1 : (2 : ℝ) * (n - i : ℕ) * (i.factorial * f.coeff i *
        ((i + 2) * (i + 1) * i.factorial / 2 * f.coeff (2 + i))) =
        (i + 1) * ((i.factorial : ℝ) ^ 2 * (f.coeff i * f.coeff (i + 2) * ((i + 1 + 1) *
          (n - i : ℕ)))) := by
      rw [show 2 + i = i + 2 by ring]; ring
    have e2 : ((n - i - 1 : ℕ) : ℝ) * ((i + 1) * i.factorial * f.coeff (1 + i)) ^ 2 =
        (i + 1) * ((i.factorial : ℝ) ^ 2 * (f.coeff (i + 1) ^ 2 * ((i + 1) * (n - i - 1 : ℕ)))) := by
      rw [show 1 + i = i + 1 by ring]; ring
    have := htop
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  exact le_of_mul_le_mul_left key hF2

end BellSkandera
