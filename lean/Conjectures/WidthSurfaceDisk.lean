import Conjectures.WidthSurfaceHex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The hexagon is simply connected, and its number of points

A labeling of the directed lattice edges in the hexagon that is trivial around edges and triangles
comes from a function on the lattice points.
-/

namespace WidthSurface

theorem exists_prim {Γ : Type*} [Group Γ] (g : ℤ → Γ) :
    ∃ P : ℤ → Γ, P 0 = 1 ∧ ∀ n, P (n + 1) = P n * g n := by
  let A : ℕ → Γ := fun n => n.rec 1 fun k a => a * g k
  let B : ℕ → Γ := fun n => n.rec 1 fun k a => a * (g (-(k : ℤ) - 1))⁻¹
  refine ⟨fun n => if 0 ≤ n then A n.toNat else B (-n).toNat, by simp [A], fun n => ?_⟩
  by_cases h : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : ((k : ℤ) + 1).toNat = k + 1 := by omega
    simp only [h, show (0 : ℤ) ≤ k + 1 by omega, ite_true, e, Int.toNat_natCast]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    subst hk
    have e2 : (-(-(k : ℤ) - 1)).toNat = k + 1 := by omega
    have e3 : B (k + 1) = B k * (g (-(k : ℤ) - 1))⁻¹ := rfl
    simp only [h, ite_false, e2, e3, inv_mul_cancel_right]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [A, B]
    · have e1 : (-(-(k : ℤ) - 1 + 1)).toNat = k := by omega
      simp only [show ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 + 1 by omega, ite_false, e1]

/-- A flat labeling of the hexagon is a difference of values at its points. -/
theorem exists_potential {Γ : Type*} [Group Γ] {L : ℤ} (ψ : ℤ × ℤ → ℤ × ℤ → Γ)
    (back : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) → ψ p (p + u) * ψ (p + u) p = 1)
    (cross : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) → Hex L (p + rot u) →
      ψ p (p + u) * ψ (p + u) (p + rot u) = ψ p (p + rot u)) :
    ∃ h : ℤ × ℤ → Γ, ∀ p u, Unit6 u → Hex L p → Hex L (p + u) →
      ψ p (p + u) = (h p)⁻¹ * h (p + u) := by
  obtain ⟨C, hC0, hC⟩ := exists_prim fun y => ψ (0, y) (0, y + 1)
  choose R hR0 hR using fun y : ℤ => exists_prim fun x => ψ (x, y) (x + 1, y)
  obtain ⟨h, hh⟩ : ∃ h : ℤ × ℤ → Γ, ∀ p, h p = C p.2 * R p.2 p.1 := ⟨_, fun _ => rfl⟩
  have e1 : ∀ x y, h (x + 1, y) = h (x, y) * ψ (x, y) (x + 1, y) := by
    intro x y; rw [hh, hh]; simp only; rw [hR, mul_assoc]
  -- the two triangles of a unit square
  have t1 : ∀ x y, Hex L (x, y) → Hex L (x + 1, y) → Hex L (x, y + 1) →
      ψ (x, y) (x + 1, y) * ψ (x + 1, y) (x, y + 1) = ψ (x, y) (x, y + 1) := by
    intro x y a b c
    have := cross (x, y) (1, 0) (by simp [Unit6]) a (by simpa using b) (by simpa [rot] using c)
    simpa [rot] using this
  have t2 : ∀ x y, Hex L (x + 1, y) → Hex L (x + 1, y + 1) → Hex L (x, y + 1) →
      ψ (x + 1, y) (x + 1, y + 1) * ψ (x + 1, y + 1) (x, y + 1) = ψ (x + 1, y) (x, y + 1) := by
    intro x y a b c
    have := cross (x + 1, y) (0, 1) (by simp [Unit6]) a (by simpa using b) (by simpa [rot] using c)
    simpa [rot] using this
  have b1 : ∀ x y, Hex L (x, y) → Hex L (x + 1, y) →
      ψ (x + 1, y) (x, y) = (ψ (x, y) (x + 1, y))⁻¹ := by
    intro x y a b
    have := back (x, y) (1, 0) (by simp [Unit6]) a (by simpa using b)
    simp only [Prod.mk_add_mk, add_zero] at this
    exact (inv_eq_of_mul_eq_one_right this).symm
  have sq : ∀ x y, Hex L (x, y) → Hex L (x + 1, y) → Hex L (x, y + 1) → Hex L (x + 1, y + 1) →
      ψ (x, y) (x + 1, y) * ψ (x + 1, y) (x + 1, y + 1) =
        ψ (x, y) (x, y + 1) * ψ (x, y + 1) (x + 1, y + 1) := by
    intro x y a b c d
    rw [← t1 x y a b c, ← t2 x y b d c, b1 x (y + 1) c d]
    group
  have e2 : ∀ y x, Hex L (x, y) → Hex L (x, y + 1) →
      h (x, y + 1) = h (x, y) * ψ (x, y) (x, y + 1) := by
    intro y x
    induction x using Int.induction_on with
    | zero => intro _ _; rw [hh, hh]; simp only; rw [hC, hR0, hR0, mul_one, mul_one]
    | succ n ih =>
      intro a b
      have a' : Hex L ((n : ℤ), y) := by unfold Hex at *; simp only at *; omega
      have b' : Hex L ((n : ℤ), y + 1) := by unfold Hex at *; simp only at *; omega
      rw [e1, e1, ih a' b', mul_assoc, mul_assoc, sq _ _ a' a b' b]
    | pred n ih =>
      intro a b
      have a' : Hex L (-(n : ℤ), y) := by unfold Hex at *; simp only at *; omega
      have b' : Hex L (-(n : ℤ), y + 1) := by unfold Hex at *; simp only at *; omega
      have q := sq (-(n : ℤ) - 1) y a (by simpa using a') b (by simpa using b')
      have h1 := e1 (-(n : ℤ) - 1) y
      have h2 := e1 (-(n : ℤ) - 1) (y + 1)
      simp only [sub_add_cancel] at q h1 h2
      have h3 := ih a' b'
      rw [h1, h2, mul_assoc, q, ← mul_assoc] at h3
      exact mul_right_cancel h3
  have e3 : ∀ x y, Hex L (x + 1, y) → Hex L (x, y + 1) →
      h (x, y + 1) = h (x + 1, y) * ψ (x + 1, y) (x, y + 1) := by
    intro x y a b
    by_cases c : Hex L (x, y)
    · rw [e2 y x c b, e1, mul_assoc, t1 x y c a b]
    · have d : Hex L (x + 1, y + 1) := by unfold Hex at *; simp only at *; omega
      rw [← t2 x y a d b, ← mul_assoc, ← e2 y (x + 1) a d, e1, b1 x (y + 1) b d,
        mul_inv_cancel_right]
  refine ⟨h, ?_⟩
  have key : ∀ p u, (u = (1, 0) ∨ u = (0, 1) ∨ u = (-1, 1)) → Hex L p → Hex L (p + u) →
      ψ p (p + u) = (h p)⁻¹ * h (p + u) := by
    rintro ⟨x, y⟩ u hu a b
    rw [eq_inv_mul_iff_mul_eq]
    rcases hu with rfl | rfl | rfl
    · simpa using (e1 x y).symm
    · have := e2 y x a (by simpa using b)
      simpa using this.symm
    · have := e3 (x - 1) y (by simpa using a) (by simpa [sub_eq_add_neg] using b)
      simpa [sub_eq_add_neg] using this.symm
  intro p u hu a b
  have hu' : (u = (1, 0) ∨ u = (0, 1) ∨ u = (-1, 1)) ∨
      (-u = (1, 0) ∨ -u = (0, 1) ∨ -u = (-1, 1)) := by
    rcases hu with h | h | h | h | h | h <;> subst h <;> simp
  rcases hu' with hu' | hu'
  · exact key p u hu' a b
  · have k := key (p + u) (-u) hu' b (by simpa using a)
    rw [add_neg_cancel_right] at k
    have k2 := back p u hu a b
    rw [k] at k2
    rw [eq_inv_of_mul_eq_one_left k2]
    group

/-- The points of the hexagon. -/
def hexSet (L : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-L) L ×ˢ Finset.Icc (-L) L).filter (Hex L)

@[simp] theorem mem_hexSet {L : ℤ} {p : ℤ × ℤ} : p ∈ hexSet L ↔ Hex L p := by
  simp only [hexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Hex]
  omega

theorem rim_card (n : ℕ) : ((hexSet (n + 1)).filter fun p => ¬ Hex n p).card = 6 * (n + 1) := by
  have h : (hexSet (n + 1)).filter (fun p => ¬ Hex n p) =
      (Finset.Ico (0 : ℤ) (6 * (n + 1))).image (per (n + 1)) := by
    ext p
    simp only [Finset.mem_filter, mem_hexSet, Finset.mem_image, Finset.mem_Ico]
    have e : ((n : ℤ) + 1) - 1 = n := by omega
    constructor
    · intro hp
      obtain ⟨i, h0, h1, h2⟩ := per_surj (L := (n : ℤ) + 1) (by omega) (by rw [Rim, e]; exact hp)
      exact ⟨i, ⟨h0, h1⟩, h2⟩
    · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
      have := per_rim h0 h1
      rwa [Rim, e] at this
  rw [h, Finset.card_image_of_injOn]
  · simp; omega
  · intro i hi j hj hij
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    exact per_inj hi.1 hi.2 hj.1 hj.2 hij

theorem hexSet_card (n : ℕ) : (hexSet n).card = 3 * n * (n + 1) + 1 := by
  induction n with
  | zero =>
    have : hexSet ((0 : ℕ) : ℤ) = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [mem_hexSet, Hex, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [this]; simp
  | succ n ih =>
    rw [← Finset.card_filter_add_card_filter_not (s := hexSet ((n + 1 : ℕ) : ℤ)) (Hex n)]
    have h : (hexSet ((n + 1 : ℕ) : ℤ)).filter (Hex n) = hexSet n := by
      ext p
      simp only [Finset.mem_filter, mem_hexSet, and_iff_right_iff_imp]
      exact Hex.mono (by push_cast; omega)
    rw [h, ih]
    have := rim_card n
    push_cast at this ⊢
    rw [this]
    ring

end WidthSurface
