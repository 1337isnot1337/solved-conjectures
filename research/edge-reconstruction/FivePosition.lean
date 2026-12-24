import Mathlib.Tactic

/-!
# Five fixed positions in the edge-reconstruction reduction

The two signed equations in the published reduction (#2548),
with σ listing the labels in order (a,b,c,e,z). This isolates their
algebraic consequence. Obtaining the equations from graph cards is
a separate problem.

Swapping a,b suffices. The two terms with first entry c cancel by
skew symmetry. Hence, with c,e fixed, the three possible values for
the first entry are pairwise negatives. This forces twice each weight
to vanish, with no need to divide by three.
-/

namespace EdgeReconstruction.FivePosition
open Equiv

abbrev Label := Fin 5

variable {M : Type*} [AddCommGroup M]
variable {F : Label → Label → Label → M} {g : Label → M}

def Skew (F : Label → Label → Label → M) : Prop :=
  ∀ σ : Perm Label, F (σ 2) (σ 1) (σ 0) + F (σ 2) (σ 0) (σ 1) = 0

def SignedCard (F : Label → Label → Label → M) (g : Label → M) : Prop :=
  ∀ σ : Perm Label, F (σ 1) (σ 2) (σ 3) + F (σ 2) (σ 1) (σ 0) =
    (Perm.sign σ : ℤ) • g (σ 4)

lemma pair_cancel (hs : Skew F) (hc : SignedCard F g) (σ : Perm Label) :
    F (σ 1) (σ 2) (σ 3) + F (σ 0) (σ 2) (σ 3) = 0 := by
  have ht := hc (σ * swap 0 1)
  rw [Perm.sign_mul, Perm.sign_swap (by decide : (0 : Label) ≠ 1),
      mul_neg, mul_one, Units.val_neg, neg_smul] at ht
  change F (σ 0) (σ 2) (σ 3) + F (σ 2) (σ 0) (σ 1) = -((Perm.sign σ : ℤ) • g (σ 4)) at ht
  calc
    _ = (F (σ 1) (σ 2) (σ 3) + F (σ 2) (σ 1) (σ 0)) +
        (F (σ 0) (σ 2) (σ 3) + F (σ 2) (σ 0) (σ 1)) -
        (F (σ 2) (σ 1) (σ 0) + F (σ 2) (σ 0) (σ 1)) := by abel
    _ = 0 := by rw [hc σ, ht, hs σ, add_neg_cancel, sub_zero]

theorem twice_zero (hs : Skew F) (hc : SignedCard F g) (σ : Perm Label) :
    F (σ 1) (σ 2) (σ 3) + F (σ 1) (σ 2) (σ 3) = 0 := by
  have h14 : F (σ 1) (σ 2) (σ 3) + F (σ 4) (σ 2) (σ 3) = 0 :=
    pair_cancel hs hc (σ * swap 0 4)
  have h40 : F (σ 4) (σ 2) (σ 3) + F (σ 0) (σ 2) (σ 3) = 0 :=
    pair_cancel hs hc (σ * swap 1 4)
  have h10 := pair_cancel hs hc σ
  have heq := add_right_cancel (h10.trans h40.symm)
  rwa [← heq] at h14

/-- All tree weights and all five exterior constants vanish if doubling
is injective at zero. In particular the conclusion holds over ℤ. -/
theorem vanish (hs : Skew F) (hc : SignedCard F g) (h2 : ∀ x : M, x + x = 0 → x = 0) :
    (∀ σ : Perm Label, F (σ 1) (σ 2) (σ 3) = 0) ∧ ∀ i, g i = 0 := by
  have hF (σ : Perm Label) := h2 _ (twice_zero hs hc σ)
  refine ⟨hF, fun i => ?_⟩
  let σ : Perm Label := swap 4 i
  have hF' : F (σ 2) (σ 1) (σ 0) = 0 := hF (σ * swap 1 2 * swap 0 3)
  have h := hc σ
  have hi : σ 4 = i := swap_apply_left _ _
  rw [hF σ, hF', hi, add_zero] at h
  rcases Int.units_eq_one_or (Perm.sign σ) with he | he <;> simpa [he] using h.symm

/-- The coefficient condition is sharp. Any nonzero element of order two
supplies a constant tree weight with all exterior constants zero. -/
theorem cancellation_iff :
    (∀ (W : Label → Label → Label → M) (v : Label → M), Skew W → SignedCard W v →
      (∀ σ : Perm Label, W (σ 1) (σ 2) (σ 3) = 0) ∧ ∀ i, v i = 0) ↔
      ∀ x : M, x + x = 0 → x = 0 := by
  constructor
  · intro h x hx
    have hh := h (fun _ _ _ => x) (fun _ => 0) (fun _ => hx)
      (fun σ => by simpa only [smul_zero] using hx)
    exact hh.1 1
  · exact fun h2 _ _ hs hc => vanish hs hc h2

theorem integer_vanish {W : Label → Label → Label → ℤ} {v : Label → ℤ}
    (hs : Skew W) (hc : SignedCard W v) :
    (∀ σ : Perm Label, W (σ 1) (σ 2) (σ 3) = 0) ∧ ∀ i, v i = 0 :=
  vanish hs hc (by intros; omega)

end EdgeReconstruction.FivePosition
