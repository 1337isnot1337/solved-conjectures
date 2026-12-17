import Conjectures.NonpowerWordAverages

/-! Independent marks and color collisions. Exchanging an entry with a spare
uniform vertex makes the conditional estimate independent of the other mark. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {X Y I V C : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype V]

theorem mean_equiv (e : X ≃ Y) (f : Y → ℝ) :
    uniformMean (fun x => f (e x)) = uniformMean f := by
  unfold uniformMean
  rw [Equiv.sum_comp, Fintype.card_congr e]

theorem mean_product (f : X × Y → ℝ) :
    uniformMean f = uniformMean (fun x => uniformMean (fun y => f (x,y))) := by
  simp only [uniformMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, ← sum_mul]
  rw [mul_inv_rev, mul_assoc]

/-- Per-color bound under a uniform vertex. -/
def Thin (c : V → C) (β : ℝ) : Prop :=
  ∀ z, fraction (fun v => c v = z) ≤ β

variable [DecidableEq I]

def exchangeAt (i : I) (p : (I → V) × V) : (I → V) × V :=
  (Function.update p.1 i p.2, p.1 i)

omit [Fintype I] [Fintype V] in
theorem exchangeAt_twice (i : I) : Function.Involutive (exchangeAt (V := V) i) := by
  rintro ⟨x,v⟩
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [exchangeAt, h]
  · simp [exchangeAt]

theorem refresh_mean [Nonempty V] (i : I) (f : (I → V) → ℝ) :
    uniformMean f = uniformMean (fun x : I → V =>
      uniformMean (fun v => f (Function.update x i v))) := by
  let e := Function.Involutive.toPerm _ (exchangeAt_twice (V := V) i)
  have he := mean_equiv e (fun p => f p.1)
  rw [mean_product, mean_product] at he
  simp only [mean_const] at he
  exact he.symm

theorem pair_collision [Nonempty V] {c : V → C} {β : ℝ} (h : Thin c β)
    {i j : I} (hij : i ≠ j) :
    fraction (fun x : I → V => c (x i) = c (x j)) ≤ β := by
  rw [← mean_event, refresh_mean i]
  refine (mean_mono (g := fun _ => β) ?_).trans_eq (mean_const _)
  intro x
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  rw [mean_event]
  exact h _

theorem collisions [Nonempty V] {c : V → C} {β : ℝ} (hb : 0 ≤ β) (h : Thin c β) :
    fraction (fun x : I → V => ¬ Function.Injective (c ∘ x)) ≤ (Fintype.card I : ℝ)^2 * β := by
  let R := fun p : I × I => fun x : I → V => p.1 ≠ p.2 ∧ c (x p.1) = c (x p.2)
  have cover (x : I → V) (hx : ¬ Function.Injective (c ∘ x)) : ∃ p, R p x := by
    by_contra! hn
    apply hx
    intro i j he
    exact Classical.byContradiction fun hne => hn (i,j) ⟨hne,he⟩
  have bnd (p : I × I) : fraction (R p) ≤ β := by
    by_cases hp : p.1 = p.2
    · rw [fraction_zero (fun _ h' => h'.1 hp)]
      exact hb
    exact (fraction_mono (fun _ h' => h'.2)).trans (pair_collision h hp)
  simpa only [Fintype.card_prod, Nat.cast_mul, pow_two] using fraction_cover R cover bnd

/-- The first Boolean coordinate distinguishes the two ends of every cut. -/
def bothRows (x y : I → V) (p : Bool × I) : V := if p.1 then x p.2 else y p.2

def rowPair (I V : Type*) : ((I → V) × (I → V)) ≃ (Bool × I → V) where
  toFun p := bothRows p.1 p.2
  invFun f := (fun i => f (true,i), fun i => f (false,i))
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    funext p
    rcases p with ⟨b,i⟩
    cases b <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem bothRows_comp (c : V → C) (x y : I → V) :
    c ∘ bothRows x y = bothRows (c ∘ x) (c ∘ y) := by
  funext p
  rcases p with ⟨b,i⟩
  cases b <;> rfl

/-- A union bound for all ordered pairs of positions in both rows.
Including unused phases only increases this upper bound. -/
theorem both_collisions [Nonempty V] {c : V → C} {β : ℝ} (hb : 0 ≤ β) (h : Thin c β) :
    uniformMean (fun x : I → V => uniformMean (fun y : I → V =>
      if ¬ Function.Injective (bothRows (c ∘ x) (c ∘ y)) then 1 else 0)) ≤
      (2 * (Fintype.card I : ℝ))^2 * β := by
  have H := collisions (I := Bool × I) hb h
  rw [← mean_event, ← mean_equiv (rowPair I V), mean_product] at H
  have app (x y : I → V) : rowPair I V (x,y) = bothRows x y := rfl
  simpa only [app, bothRows_comp, Fintype.card_prod,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] using H

end
end FerayNonpower
