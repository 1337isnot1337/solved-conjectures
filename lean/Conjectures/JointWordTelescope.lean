import Conjectures.JointWordMovingProbe

/-! Evaluate a cycle length modulo a chosen modulus by adding a
telescoping difference to each edge. Reindexing by the transposition
separates two correction terms from the original edge sum. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

def reads (m : ℕ) (R : Perm (Fin (N+1))) (p k : Fin (N+1)) : ZMod m :=
  if R.SameCycle p k then 1 else 0

theorem reads_step (m : ℕ) (R : Perm (Fin (N+1))) (p k) :
    reads m R p (R k) = reads m R p k := by simp only [reads,sameCycle_apply_right]

theorem reads_sum (m : ℕ) (R : Perm (Fin (N+1))) (p) :
    ∑ k, reads m R p k = (cycleLength R p : ZMod m) := by
  simp only [reads,← sum_filter, sum_const, nsmul_eq_mul, mul_one, cycleLength]

variable (f : Fin (N+1) → ZMod m)

theorem reads_telescopes (R : Perm (Fin (N+1))) (p) :
    (∑ k, reads m R p (R k) * (1 + f k - f (R k))) = (cycleLength R p : ZMod m) := by
  have ht := Equiv.sum_comp R (fun k => reads m R p k * f k)
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
  rw [ht]
  simp only [reads_step,add_sub_cancel_right,reads_sum]

def edgeSum (R P : Perm (Fin (N+1))) (p : Fin (N+1)) : ZMod m :=
  ∑ k, reads m P p (R k) * (1 + f k - f (R k))

theorem crossed_sum (R : Perm (Fin (N+1))) (x y p) :
    (cycleLength (R * swap x y) p : ZMod m) =
      ∑ k, reads m (R * swap x y) p (R k) * (1 + f (swap x y k) - f (R k)) := by
  rw [← reads_telescopes f,← Equiv.sum_comp (swap x y)]
  simp only [mul_apply,swap_apply_self]

theorem one_crossing (R : Perm (Fin (N+1))) (h : x ≠ y) (p) :
    (cycleLength (R * swap x y) p : ZMod m) =
      edgeSum f R (R * swap x y) p +
      reads m (R * swap x y) p y * (f y - f x) +
      reads m (R * swap x y) p (R y) * (f x - f y) := by
  let D := reads m (R * swap x y) p
  have atY : D (R x) = D y := by
    simpa only [mul_apply,swap_apply_right] using reads_step m (R * swap x y) p y
  have hh (k) :
      D (R k) * (1 + f (swap x y k) - f (R k)) =
        D (R k) * (1 + f k - f (R k)) +
        (if k = x then D y * (f y - f x) else 0) +
        (if k = y then D (R y) * (f x - f y) else 0) := by
    by_cases hx : k = x
    · subst k
      simp only [swap_apply_left,ite_true,h,ite_false,atY]
      ring
    by_cases hy : k = y
    · subst k
      simp only [swap_apply_right,ite_true,hx,ite_false]
      ring
    simp only [swap_apply_of_ne_of_ne hx hy,hx,hy,ite_false,add_zero]
  rw [crossed_sum f]
  change (∑ k, D (R k) * (1 + f (swap x y k) - f (R k))) = _
  simp only [hh,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rfl


end
end FerayNonpower.Joint
