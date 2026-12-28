import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The numbers `D_k` and `Δ_k` (Section 6.1)

Levels are numbered from `0`. The parameters are `h = t H`, `lam = λ` and the overlaps `G`.
-/

namespace DistinctSizeFractionalFamilies

open Finset

/-- `Δ_k`, with `Δ_0 = 0`. -/
def del (G : ℕ → ℕ) (h lam : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if k = 0 then 0 else del G h lam k + lam * G k - h) + 2 * h +
      ∑ i : Fin (k + 1), i.val * (G (k + 1) / G i.val) * del G h lam i.val
termination_by k => k
decreasing_by all_goals omega

/-- `D_k`, with `D_0 = 0`. -/
def dd (G : ℕ → ℕ) (h lam k : ℕ) : ℕ := if k = 0 then 0 else del G h lam k + lam * G k - h

variable {G : ℕ → ℕ} {h lam : ℕ}

theorem dd_zero : dd G h lam 0 = 0 := rfl

theorem del_zero : del G h lam 0 = 0 := by rw [del]

theorem del_succ (k : ℕ) : del G h lam (k + 1) = dd G h lam k + 2 * h +
    ∑ i ∈ range (k + 1), i * (G (k + 1) / G i) * del G h lam i := by
  rw [del, Finset.sum_range (fun i => i * (G (k + 1) / G i) * del G h lam i)]
  rfl

theorem dd_succ (k : ℕ) : dd G h lam (k + 1) + h = del G h lam (k + 1) + lam * G (k + 1) := by
  have := del_succ (G := G) (h := h) (lam := lam) k
  rw [dd, ite_eq_right (Nat.succ_ne_zero k)]
  omega

/-- The levels are at least `h` apart. -/
theorem dd_add_le {j k : ℕ} (hjk : j < k) : dd G h lam j + h ≤ dd G h lam k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 := del_succ (G := G) (h := h) (lam := lam) k
    have h2 := dd_succ (G := G) (h := h) (lam := lam) k
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with c | c
    · have := ih c; omega
    · subst c; omega

theorem del_mono {lam' : ℕ} (hl : lam ≤ lam') (k : ℕ) : del G h lam k ≤ del G h lam' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [del_zero, del_zero]
    · rw [del_succ, del_succ]
      refine Nat.add_le_add (Nat.add_le_add_right ?_ _)
        (sum_le_sum fun i hi => Nat.mul_le_mul_left _ (ih i (mem_range.1 hi)))
      unfold dd
      split_ifs
      · exact le_rfl
      · exact Nat.sub_le_sub_right
          (Nat.add_le_add (ih k (Nat.lt_succ_self k)) (Nat.mul_le_mul_right _ hl)) _

theorem dd_mono {lam' : ℕ} (hl : lam ≤ lam') (k : ℕ) : dd G h lam k ≤ dd G h lam' k := by
  unfold dd
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le_sub_right (Nat.add_le_add (del_mono hl k) (Nat.mul_le_mul_right _ hl)) _

theorem dvd_del {t : ℕ} (hh : t ∣ h) (hl : t ∣ lam) (k : ℕ) : t ∣ del G h lam k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [del_zero]; exact dvd_zero t
    · rw [del_succ]
      refine dvd_add (dvd_add ?_ (hh.mul_left 2))
        (dvd_sum fun i hi => (ih i (mem_range.1 hi)).mul_left _)
      unfold dd
      split_ifs
      · exact dvd_zero t
      · exact Nat.dvd_sub (dvd_add (ih k (Nat.lt_succ_self k)) (hl.mul_right _)) hh

theorem dvd_dd {t : ℕ} (hh : t ∣ h) (hl : t ∣ lam) (k : ℕ) : t ∣ dd G h lam k := by
  unfold dd
  split_ifs
  · exact dvd_zero t
  · exact Nat.dvd_sub (dvd_add (dvd_del hh hl k) (hl.mul_right _)) hh

theorem sum_mul_factorial (k : ℕ) :
    1 + ∑ i ∈ range (k + 1), i * (i + 1).factorial ≤ (k + 2).factorial := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [sum_range_succ, Nat.factorial_succ (k + 2)]
    have : 0 < (k + 2).factorial := Nat.factorial_pos _
    have e : (k + 1 + 1).factorial = (k + 2).factorial := rfl
    rw [e]
    nlinarith

/-- **(6.1)**, in the form `R Δ_k ≤ 3 (k + 1)! λ G_k`. -/
theorem del_le {t R : ℕ} (hR : 3 * t.factorial ≤ R) (hl : 2 * h * R ≤ lam)
    (hG1 : ∀ i, 1 ≤ i → i < t → 1 ≤ G i) (hG : ∀ i, 1 ≤ i → i + 1 < t → R * G i ≤ G (i + 1))
    (k : ℕ) (hk : k < t) : R * del G h lam k ≤ 3 * (k + 1).factorial * (lam * G k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [del_zero]; simp
    · have hGk := hG1 (k + 1) (by omega) hk
      have a1 : R * (2 * h) ≤ lam * G (k + 1) :=
        calc R * (2 * h) = 2 * h * R := by ring
          _ ≤ lam := hl
          _ ≤ lam * G (k + 1) := Nat.le_mul_of_pos_right _ hGk
      have a2 : R * dd G h lam k ≤ 2 * (lam * G (k + 1)) := by
        rcases Nat.eq_zero_or_pos k with c | c
        · subst c; rw [dd_zero]; simp
        · have b1 := ih k (Nat.lt_succ_self k) (by omega)
          have b2 : 3 * (k + 1).factorial ≤ R :=
            (Nat.mul_le_mul_left 3 (Nat.factorial_le (by omega))).trans hR
          have b3 : R * del G h lam k ≤ R * (lam * G k) := b1.trans (Nat.mul_le_mul_right _ b2)
          have b4 : R * dd G h lam k ≤ R * (del G h lam k + lam * G k) := by
            refine Nat.mul_le_mul_left R ?_
            rw [dd, ite_eq_right (by omega)]
            exact Nat.sub_le _ _
          have b5 := Nat.mul_le_mul_left lam (hG k c hk)
          nlinarith
      have a3 : R * ∑ i ∈ range (k + 1), i * (G (k + 1) / G i) * del G h lam i ≤
          ∑ i ∈ range (k + 1), i * (3 * (i + 1).factorial * (lam * G (k + 1))) := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.1 hi
        calc R * (i * (G (k + 1) / G i) * del G h lam i)
            = i * (G (k + 1) / G i) * (R * del G h lam i) := by ring
          _ ≤ i * (G (k + 1) / G i) * (3 * (i + 1).factorial * (lam * G i)) :=
              Nat.mul_le_mul_left _ (ih i hi' (by omega))
          _ = i * (3 * (i + 1).factorial * (lam * (G (k + 1) / G i * G i))) := by ring
          _ ≤ _ := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
              exact Nat.div_mul_le_self _ _
      have a4 : ∑ i ∈ range (k + 1), i * (3 * (i + 1).factorial * (lam * G (k + 1))) =
          3 * (lam * G (k + 1)) * ∑ i ∈ range (k + 1), i * (i + 1).factorial := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      have a5 := Nat.mul_le_mul_left (3 * (lam * G (k + 1))) (sum_mul_factorial k)
      rw [a4] at a3
      rw [del_succ, mul_add, mul_add]
      show _ ≤ 3 * (k + 2).factorial * _
      nlinarith

/-- `D_k ≤ 2 λ G_k`. -/
theorem dd_le {t R : ℕ} (hR0 : 0 < R) (hR : 3 * t.factorial ≤ R) (hl : 2 * h * R ≤ lam)
    (hG1 : ∀ i, 1 ≤ i → i < t → 1 ≤ G i) (hG : ∀ i, 1 ≤ i → i + 1 < t → R * G i ≤ G (i + 1))
    (k : ℕ) (hk : k < t) : dd G h lam k ≤ 2 * (lam * G k) := by
  rcases Nat.eq_zero_or_pos k with c | c
  · subst c; rw [dd_zero]; exact Nat.zero_le _
  · have b1 := del_le hR hl hG1 hG k hk
    have b2 : 3 * (k + 1).factorial ≤ R :=
      (Nat.mul_le_mul_left 3 (Nat.factorial_le (by omega))).trans hR
    have b3 := Nat.le_of_mul_le_mul_left (b1.trans (Nat.mul_le_mul_right _ b2)) hR0
    rw [dd, ite_eq_right (by omega)]
    omega

end DistinctSizeFractionalFamilies
