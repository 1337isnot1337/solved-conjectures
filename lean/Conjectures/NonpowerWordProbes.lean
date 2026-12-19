import Conjectures.NonpowerWordSquareMass

/-! Two uncut vertices belong to the same new cycle exactly when swapping
them increases the new cycle count, apart from the trivial diagonal. This
converts the count comparison into a comparison of finite sampling profiles. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {n N : ℕ} [NeZero n] {V I J C : Type*}

theorem same_of_counts {P Q : Perm (Fin N)} {z t : Fin N}
    (h : cycleCount P = cycleCount Q)
    (hs : cycleCount (P * swap z t) = cycleCount (Q * swap z t)) :
    P.SameCycle z t ↔ Q.SameCycle z t := by
  by_cases he : z = t
  · subst t; simp [SameCycle.refl]
  constructor
  · intro hp
    by_contra hq
    have a := cycle_split he hp
    have b := cycle_merge hq
    omega
  · intro hq
    by_contra hp
    have a := cycle_split he hq
    have b := cycle_merge hp
    omega

def Avoids (c : V → C) (x y : I → V) (z : V) : Prop :=
  ∀ i, c z ≠ c (x i) ∧ c z ≠ c (y i)

/-- The extra probe swap can be commuted to the left of all marked cuts. -/
theorem test_swap_commutes (W : Perm (Fin N)) (w : Fin n → Bool) (b : Bool)
    {c : Fin N → C} {x y : Fin n → Fin N} {z t : Fin N}
    (hz : Avoids c x y z) (ht : Avoids c x y t) :
    W * switches w b x y n * swap z t = W * swap z t * switches w b x y n := by
  rw [mul_assoc, mul_assoc W (swap z t), Equiv.mul_swap_eq_swap_mul,
    switches_fixed w b c x y z le_rfl (fun i _ => hz i),
    switches_fixed w b c x y t le_rfl (fun i _ => ht i)]

/-- For any two test vertices outside the marked colors, moving the marks
preserves whether those vertices are on the same cycle. -/
theorem probe_preserved {W : Perm (Fin N)} {c : Fin N → C}
    (hr : Regions W c) (w : Fin n → Bool) (b : Bool)
    {x y u v : Fin n → Fin N} (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y))) {z t : Fin N}
    (hz : Avoids c x y z) (ht : Avoids c x y t) :
    (W * switches w b x y n).SameCycle z t ↔ (W * switches w b u v n).SameCycle z t := by
  have transfer (r : Fin N) (h : Avoids c x y r) : Avoids c u v r := by
    intro i
    rw [← show c (x i) = c (u i) from congrFun hx i,
      ← show c (y i) = c (v i) from congrFun hy i]
    exact h i
  apply same_of_counts (prefix_regions hr w b hx hy hi W le_rfl (fun _ _ _ _ => rfl))
  rw [test_swap_commutes W w b hz ht, test_swap_commutes W w b (transfer z hz) (transfer t ht)]
  apply prefix_regions hr w b hx hy hi _ le_rfl
  intro i _ r h
  have ne (s : Fin N) (ha : Avoids c x y s) : r ≠ s := by
    rintro rfl
    exact h.elim (ha i).1 (ha i).2
  rw [mul_apply, swap_apply_of_ne_of_ne (ne z hz) (ne t ht)]

variable [Fintype V] [Nonempty V] [Fintype I] [Fintype J] [DecidableEq J]

/-- A fixed number of additional probes costs only a union bound for hitting
a marked color. Probes can coincide with each other. -/
theorem probe_exception {c : V → C} {β : ℝ} (h : Thin c β) (x y : I → V) :
    fraction (fun p : J → V => ¬ ∀ j, Avoids c x y (p j)) ≤
      (Fintype.card J * (2 * (Fintype.card I : ℝ))) * β := by
  let R := fun a : J × (Bool × I) => fun p : J → V => c (p a.1) = c (bothRows x y a.2)
  have cover (p : J → V) (hp : ¬ ∀ j, Avoids c x y (p j)) : ∃ a, R a p := by
    by_contra! hn
    exact hp fun j i => ⟨hn (j,true,i),hn (j,false,i)⟩
  have bound (a : J × (Bool × I)) : fraction (R a) ≤ β := by
    rw [← mean_event, refresh_mean a.1]
    refine (mean_mono (g := fun _ => β) ?_).trans_eq (mean_const _)
    intro p
    simp only [R, Function.update_self]
    rw [mean_event]
    exact h _
  simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] using
    fraction_cover R cover bound

end
end FerayNonpower
