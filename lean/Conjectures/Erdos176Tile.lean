import Conjectures.Erdos176Assign

/-!
# From grid blocks to arbitrary lengths

A full block crossing a grid boundary is charged to the increase in
the integer quotient. This avoids enumerating the boundary pieces.
-/

namespace E176.Family
open Finset
noncomputable section

def lineSum (X : ℤ → ℝ) (a : ℤ) (d m : ℕ) := ∑ j ∈ range m, X (pt a d j)

lemma split_sum (X : ℤ → ℝ) (a : ℤ) (d b m : ℕ) :
    lineSum X a d (b+m) = lineSum X a d b + lineSum X (pt a d b) d m := by
  unfold lineSum
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun j _ => congrArg X ?_
  unfold pt
  push_cast
  ring

lemma trivial_sum {X : ℤ → ℝ} (hx : ∀ n, X n = 1 ∨ X n = -1) (a : ℤ) (d m : ℕ) :
    |lineSum X a d m| ≤ m := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range m, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rcases hx (pt a d i) with h|h <;> simp [h]
    _ = _ := by simp

variable (F : Family) {X : ℤ → ℝ} {η : ℝ} {i d : ℕ}

def slot (i : ℕ) (a : ℤ) := a / ((F.g (i+2)).A:ℤ)

theorem mono_slot (i : ℕ) (a : ℤ) (d : ℕ) : Monotone (fun j => F.slot i (pt a d j)) := by
  intro j k hk
  apply Int.ediv_le_ediv (by exact_mod_cast (F.g (i+2)).ha : (0:ℤ) < (F.g (i+2)).A)
  unfold pt
  gcongr

lemma slot_le (i : ℕ) (a : ℤ) (d m : ℕ) : F.slot i a ≤ F.slot i (pt a d m) := by
  simpa [pt] using F.mono_slot i a d (Nat.zero_le m)

theorem block_bound (he : 0 < η) (hx : ∀ n, X n = 1 ∨ X n = -1)
    (h : ∀ a, F.flat i a d → |∑ j : Fin (F.B i), X (pt a d j.val)| < η * F.B i)
    (a : ℤ) : |lineSum X a d (F.B i)| ≤ η * F.B i +
        F.B i * ((F.slot i (pt a d (F.B i)):ℝ) - F.slot i a) := by
  have hs := F.slot_le i a d (F.B i)
  rcases hs.eq_or_lt with e|e
  · have hf : F.flat i a d := by
      intro j
      exact (F.slot_le i a d j.val).antisymm'
        ((F.mono_slot i a d j.isLt.le).trans e.ge)
    have hh := h a hf
    rw [Fin.sum_univ_eq_sum_range (fun j => X (pt a d j))] at hh
    rw [e,sub_self,mul_zero,add_zero]
    exact hh.le
  have hr : (F.slot i a:ℝ) + 1 ≤ F.slot i (pt a d (F.B i)) := by
    exact_mod_cast Int.add_one_le_of_lt e
  refine (trivial_sum hx a d (F.B i)).trans ?_
  exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans
    (le_add_of_nonneg_left (by positivity))

theorem tiled (he : 0 < η) (hx : ∀ n, X n = 1 ∨ X n = -1)
    (h : ∀ a, F.flat i a d → |∑ j : Fin (F.B i), X (pt a d j.val)| < η * F.B i)
    (a : ℤ) (m : ℕ) : |lineSum X a d m| ≤ η*m +
      F.B i * (1 + (F.slot i (pt a d m):ℝ) - F.slot i a) := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    have hp := (F.g i).hb
    by_cases hm : m < F.B i
    · have hu : (F.slot i a:ℝ) ≤ F.slot i (pt a d m) := by exact_mod_cast F.slot_le i a d m
      have hv : 1 ≤ 1 + (F.slot i (pt a d m):ℝ) - F.slot i a := by linarith
      refine (trivial_sum hx a d m).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact (show (m:ℝ) ≤ F.B i by exact_mod_cast hm.le).trans
        (le_mul_of_one_le_right (by positivity) hv)
    let r := m - F.B i
    have hr : r < m := by unfold r; omega
    have hm' : F.B i + r = m := by unfold r; omega
    have hi := ih r hr (pt a d (F.B i))
    have heq : pt (pt a d (F.B i)) d r = pt a d m := by
      rw [← hm']
      unfold pt
      push_cast
      ring
    rw [heq] at hi
    have hb := F.block_bound he hx h a
    have hs := split_sum X a d (F.B i) r
    rw [hm'] at hs
    rw [hs]
    refine le_trans (abs_add_le _ _) ((add_le_add hb hi).trans ?_)
    have em : (F.B i:ℝ) + r = m := by exact_mod_cast hm'
    exact le_of_eq (by linear_combination η*em)

lemma slot_bound (i : ℕ) (a : ℤ) (d m : ℕ) :
    1 + (F.slot i (pt a d m):ℝ) - F.slot i a <
      2 + (m:ℝ) * d / (F.g (i+2)).A := by
  have hf (x : ℤ) : F.slot i x = ⌊(x:ℝ)/(F.g (i+2)).A⌋ := by
    rw [slot,Int.floor_div_natCast,Int.floor_intCast]
  rw [hf,hf]
  have h := Int.floor_le ((pt a d m:ℝ)/(F.g (i+2)).A)
  unfold pt at *
  push_cast at *
  rw [add_div] at h ⊢
  linarith [Int.lt_floor_add_one ((a:ℝ)/(F.g (i+2)).A)]

theorem long_sum {M : ℕ} (hm : 0 < M) (he : 0 < η) (hx : ∀ n, X n = 1 ∨ X n = -1)
    (h : ∀ a, F.flat i a d → |∑ j : Fin (F.B i), X (pt a d j.val)| < η * F.B i)
    (hd : F.Step i d) (gap : M*F.B i*(F.g (i+1)).A ≤ (F.g (i+2)).A)
    (a : ℤ) (m : ℕ) (hl : M * F.B i ≤ m) :
    |∑ j : Fin m, X (pt a d j.val)| < (η + 3/M) * m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => X (pt a d j))]
  have hp := (F.g i).hb
  have hbp : (0:ℝ) < F.B i := by exact_mod_cast (show 0 < F.B i by omega)
  have ha := (F.g (i+2)).ha
  refine lt_of_le_of_lt (F.tiled he hx h a m) ?_
  refine lt_of_lt_of_le (add_lt_add_right
    (mul_lt_mul_of_pos_left (F.slot_bound i a d m) hbp) _) ?_
  have h₁ : (M:ℝ)*F.B i ≤ m := by exact_mod_cast hl
  have h₂ : (M:ℝ)*F.B i*d ≤ (F.g (i+2)).A := by
    exact_mod_cast (Nat.mul_le_mul_left _ hd.2.le).trans gap
  have h₃ : (F.B i:ℝ) ≤ (m:ℝ)/M := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h₁
  have h₄ : (F.B i:ℝ) * (m * (d:ℝ) / (F.g (i+2)).A) ≤ m / (M:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)]
  rw [show (η + 3/M) * m = η * m + 3 * ((m:ℝ) / M) by ring]
  linarith

end
end E176.Family
