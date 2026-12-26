import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Mixed-radix packing of positions

positions.md packs a succession of positions in the usual mixed radix, lowest first, and uses only
digits for which the sum of two digits stays below the radix ("only the lower half"). Then the sum
of two packed integers determines every digit sum, since no carry passes between positions. The
same rule packs the mark `4 (U^2 Q + d) + (s mod 2)` of the README.

* `pack M u t = Σ_{k<t} u_k ∏_{j<k} M_j`, the packed integer of the digits `u_0, …, u_{t-1}` with
  radices `M_0, …, M_{t-1}`.
* `pack_lt`: digits below their radices give a packed integer below `∏_{k<t} M_k`.
* `pack_inj`: the packed integer determines digits below their radices.
* `pack_add_digits`: if all digit sums of two packings stay below the radices, the sum of the two
  packed integers determines every digit sum.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The packed integer `Σ_{k<t} u_k ∏_{j<k} M_j`. -/
def pack (M u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => pack M u t + (∏ j ∈ range t, M j) * u t

lemma pack_add (M u v : ℕ → ℕ) (t : ℕ) :
    pack M u t + pack M v t = pack M (fun k => u k + v k) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pack]; rw [← ih]; ring

lemma prod_pos_of_digits (M u : ℕ → ℕ) (t : ℕ) (hu : ∀ k < t, u k < M k) :
    0 < ∏ j ∈ range t, M j :=
  prod_pos fun j hj => lt_of_le_of_lt (Nat.zero_le _) (hu j (mem_range.1 hj))

/-- Digits below their radices give a packed integer below the product of the radices. -/
lemma pack_lt (M u : ℕ → ℕ) (t : ℕ) (hu : ∀ k < t, u k < M k) :
    pack M u t < ∏ j ∈ range t, M j := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    have h1 := ih (fun k hk => hu k (by omega))
    have h2 := hu t (by omega)
    rw [pack, prod_range_succ]
    calc pack M u t + (∏ j ∈ range t, M j) * u t
        < (∏ j ∈ range t, M j) + (∏ j ∈ range t, M j) * u t := by omega
      _ = (∏ j ∈ range t, M j) * (u t + 1) := by ring
      _ ≤ (∏ j ∈ range t, M j) * M t := Nat.mul_le_mul_left _ h2

/-- The packed integer determines digits below their radices. -/
theorem pack_inj (M u v : ℕ → ℕ) (t : ℕ) (hu : ∀ k < t, u k < M k) (hv : ∀ k < t, v k < M k)
    (h : pack M u t = pack M v t) : ∀ k < t, u k = v k := by
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    have hu' : ∀ k < t, u k < M k := fun k hk => hu k (by omega)
    have hv' : ∀ k < t, v k < M k := fun k hk => hv k (by omega)
    have hP := prod_pos_of_digits M u t hu'
    have h1 := pack_lt M u t hu'
    have h2 := pack_lt M v t hv'
    simp only [pack] at h
    have htop : u t = v t := by
      have e1 : (pack M u t + (∏ j ∈ range t, M j) * u t) / (∏ j ∈ range t, M j) = u t := by
        rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h1, zero_add]
      have e2 : (pack M v t + (∏ j ∈ range t, M j) * v t) / (∏ j ∈ range t, M j) = v t := by
        rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h2, zero_add]
      rw [← e1, ← e2, h]
    rw [htop] at h
    have hlow := ih hu' hv' (by omega)
    intro k hk
    rcases Nat.lt_or_ge k t with hkt | hkt
    · exact hlow k hkt
    · have : k = t := by omega
      subst this; exact htop

/-- **No carry between positions.** If all digit sums of two packings stay below the radices,
the sum of the two packed integers determines every digit sum. -/
theorem pack_add_digits (M u v u' v' : ℕ → ℕ) (t : ℕ) (h : ∀ k < t, u k + v k < M k)
    (h' : ∀ k < t, u' k + v' k < M k)
    (heq : pack M u t + pack M v t = pack M u' t + pack M v' t) :
    ∀ k < t, u k + v k = u' k + v' k := by
  rw [pack_add, pack_add] at heq
  exact pack_inj M _ _ t h h' heq

end CillerueloQuasiSidon
