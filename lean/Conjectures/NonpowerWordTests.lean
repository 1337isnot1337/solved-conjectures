import Conjectures.NonpowerWordTypes

/-! Counting the two tests on an arbitrary fixed phase array. The probability
space is the uniform set of ordered pairs of permutations, one per letter. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

/-- Logarithm of the polynomial overhead for one generator. -/
def testCost (N m B : ℕ) : ℝ :=
  B * Real.log ((N : ℝ) * m + 1) + m * (1 + Real.log (N + 1 : ℝ))

variable {V A I C : Type*} [Fintype V] [Fintype A] [Fintype I] [Fintype C]

theorem close_orders_ratio (f t : V → A) (B : ℕ) :
    (Fintype.card {g : Equiv.Perm V // CloseRows f (t ∘ g) B} : ℝ) /
      (Fintype.card V).factorial ≤
      Real.exp (testCost (Fintype.card V) (Fintype.card A) B - typeEntropy t) := by
  have h : (Fintype.card {g : Equiv.Perm V // CloseRows f (t ∘ g) B} : ℝ) ≤
      ((Fintype.card V : ℝ) * Fintype.card A + 1) ^ B * fiberOrders t := by
    exact_mod_cast close_orders_le f t B
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (fiberOrders_ratio t) (by positivity)).trans_eq ?_
  unfold testCost
  conv_rhs => rw [add_sub_assoc, sub_eq_neg_add, Real.exp_add, ← Real.log_pow,
    Real.exp_log (by positivity)]

/-- Test the generator for one letter in the target coordinates. -/
def Passes (a : V → I → C) (w : I → Bool) (step : Equiv.Perm I)
    (B : ℕ) (b : Bool) (g : Equiv.Perm V) : Prop :=
  ∃ E : Finset V, E.card ≤ B ∧
    ∀ v ∉ E, ∀ i, w i = b → a v i = a (g v) (step i)

theorem passes_ratio [Nonempty V] (a : V → I → C) (w : I → Bool) (step : Equiv.Perm I)
    (B : ℕ) (b : Bool) :
    (Fintype.card {g // Passes a w step B b g} : ℝ) / (Fintype.card V).factorial ≤
      Real.exp (testCost (Fintype.card V) (Fintype.card (I → C)) B -
        Fintype.card V * projectedEntropy (empirical a)
          (univ.filter (fun i => w (step.symm i) = b))) := by
  let d := a (Classical.arbitrary V)
  let s := univ.filter (fun i => w (step.symm i) = b)
  let f := fun v => project d s (a v ∘ step.symm)
  let t := project d s ∘ a
  have sub (g : Equiv.Perm V) (h : Passes a w step B b g) : CloseRows f (t ∘ g) B := by
    obtain ⟨E,hE,he⟩ := h
    refine ⟨E,hE,?_⟩
    intro v hv
    apply (project_eq d s _ _).mpr
    intro j hj
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (he v hv (step.symm j) (mem_filter.mp hj).2).symm
  have h := Fintype.card_le_of_injective
    (fun g : {g // Passes a w step B b g} =>
      (⟨g.val,sub _ g.property⟩ : {g : Equiv.Perm V // CloseRows f (t ∘ g) B}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {g : Equiv.Perm V // CloseRows f (t ∘ g) B} => z.val) h))
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans ?_
  rw [← entropy_project a d]
  exact close_orders_ratio f t B

theorem admissible_ratio [Nonempty V] (a : V → I → C) (w : I → Bool)
    (step : Equiv.Perm I) (B : ℕ) :
    (Fintype.card {g // Admissible a w step g B} : ℝ) / Fintype.card (Bool → Equiv.Perm V) ≤
      Real.exp (2 * testCost (Fintype.card V) (Fintype.card (I → C)) B -
        Fintype.card V * (deficit (empirical a) (w ∘ step.symm) + projectedEntropy (empirical a) univ)) := by
  let S := {g // Admissible a w step g B}
  let T := fun b => {g // Passes a w step B b g}
  let encode : S → ((b : Bool) → T b) := fun g b => ⟨g.val b, g.property b⟩
  have inj : Function.Injective encode := by
    intro g h e
    exact Subtype.ext (funext fun b => congrArg Subtype.val (congrFun e b))
  have H := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_pi, Fintype.prod_bool] at H
  unfold deficit
  rw [sub_add_cancel]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr H) (by positivity)).trans ?_
  rw [Nat.cast_mul, Fintype.card_fun, Fintype.card_bool, pow_two, Fintype.card_perm, Nat.cast_mul,
    ← div_mul_div_comm]
  refine (mul_le_mul (passes_ratio a w step B true) (passes_ratio a w step B false)
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  simp only [Function.comp_def]
  congr 1
  ring

end
end FerayNonpower
