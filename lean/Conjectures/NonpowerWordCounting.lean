import Conjectures.NonpowerWordArrays
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! The cost of one generator test in the method of types. The elementary
factorial bounds include zero-size fibers and give uniform polynomial errors. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

private theorem log_step (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [Real.log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ y hx.ne', mul_one] at h

theorem log_factorial_bounds (k : ℕ) :
    (k : ℝ) * Real.log k - k ≤ Real.log (k.factorial : ℝ) ∧
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + 1 + Real.log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst k
      simp
    have ha : 0 < (k : ℝ) := by exact_mod_cast h
    have hb : 0 < (k : ℝ) + 1 := by positivity
    constructor
    · linarith only [ih.1, log_step _ _ ha hb]
    · linarith only [ih.2, log_step _ _ hb ha]

theorem log_fiber_factorial {k N : ℕ} (hk : k ≤ N) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + (1 + Real.log (N + 1 : ℝ)) := by
  have hl : Real.log (k : ℝ) ≤ Real.log (N + 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N))
    exact Real.log_le_log (by positivity) ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
  linarith only [(log_factorial_bounds k).2, hl]

variable {V A : Type*} [Fintype V] [Fintype A]

def multiplicity (f : V → A) (a : A) : ℕ := Fintype.card {v // f v = a}

theorem sum_multiplicity (f : V → A) : ∑ a, multiplicity f a = Fintype.card V := by
  simpa only [Fintype.card_sigma, multiplicity] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- Number of ways to permute within the fibers. -/
def fiberOrders (f : V → A) : ℕ := ∏ a, (multiplicity f a).factorial

/-- Choosing one realization identifies every other realization with a tuple
of permutations within the target fibers, even when some fibers are empty. -/
theorem exact_orders_le (f t : V → A) :
    Fintype.card {g : Equiv.Perm V // ∀ v, t (g v) = f v} ≤ fiberOrders t := by
  let S := {g : Equiv.Perm V // ∀ v, t (g v) = f v}
  rcases isEmpty_or_nonempty S with h | hn
  · change Fintype.card S ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  obtain ⟨r⟩ := hn
  let d : S → Equiv.Perm V := fun g => g.val * r.val⁻¹
  have e (g : S) (v : V) : t (d g v) = t v := by
    rw [show d g v = g.val (r.val.symm v) from rfl, g.property, ← r.property,
      Equiv.apply_symm_apply]
  let encode : S → ((a : A) → Equiv.Perm {v // t v = a}) :=
    fun g a => (d g).subtypePerm (fun v => by rw [e])
  have inj : Function.Injective encode := by
    intro g h he
    have eq : d g = d h := by
      ext v
      exact congrArg (fun q : Equiv.Perm {z // t z = t v} => (q ⟨v,rfl⟩).val)
        (congrFun he (t v))
    exact Subtype.ext (mul_right_cancel eq)
  have H := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_pi] at H
  simpa only [Fintype.card_perm, fiberOrders, multiplicity, S] using H

/-- Entropy of the uniform sample of f, multiplied by the number of vertices. -/
def typeEntropy (f : V → A) : ℝ :=
  (Fintype.card V : ℝ) * Real.log (Fintype.card V) -
    ∑ a, (multiplicity f a : ℝ) * Real.log (multiplicity f a)

theorem fiberOrders_log (f : V → A) :
    Real.log (fiberOrders f : ℝ) - Real.log ((Fintype.card V).factorial : ℝ) ≤
      -typeEntropy f + Fintype.card A * (1 + Real.log (Fintype.card V + 1 : ℝ)) := by
  have hs : ∑ a, (multiplicity f a : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_multiplicity f
  have hb := sum_le_sum (s := univ) (fun (a : A) _ =>
    log_fiber_factorial (k := multiplicity f a) (Fintype.card_subtype_le _))
  rw [sum_add_distrib, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul] at hb
  unfold fiberOrders typeEntropy
  rw [Nat.cast_prod, Real.log_prod (fun _ _ => by positivity)]
  linarith only [hb, (log_factorial_bounds (Fintype.card V)).1]

theorem fiberOrders_pos (f : V → A) : 0 < fiberOrders f := by
  exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem fiberOrders_ratio (f : V → A) :
    (fiberOrders f : ℝ) / (Fintype.card V).factorial ≤
      Real.exp (-typeEntropy f + Fintype.card A * (1 + Real.log (Fintype.card V + 1 : ℝ))) := by
  have hv : 0 < (fiberOrders f : ℝ) := by exact_mod_cast fiberOrders_pos f
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div hv.ne' (by positivity)]
  exact fiberOrders_log f

end
end FerayNonpower
