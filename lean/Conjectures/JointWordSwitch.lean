import Conjectures.JointWordPhase

/-! A right transposition of a generator acts at all its occurrences across
all circuits. A negative occurrence inserts the transposition after the step.
The full prefix must therefore be used at a negative wrap. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

namespace Circuits

variable {I A V : Type*} [DecidableEq V]
  {c : Circuits I A} {target : A → Bool}
  (ht : ∀ a, target (c.flip a) = !target a)
  (g : {a // target a = true} → Perm V)
  (b : {a // target a = true}) (u v : V)

/-- Update the input at one target name. -/
def change (a : {a // target a = true}) : Perm V :=
  if a.val = b.val then g a * swap u v else g a

theorem change_twice :
    Function.Involutive (fun f : {a // target a = true} → Perm V => change f b u v) := by
  intro f
  funext a
  by_cases ha : a.val = b.val <;> simp [change,ha,mul_assoc,swap_mul_self]

theorem changed_step (a : A) :
    follow ht (change g b u v) a =
    if a = b.val then swap u v * follow ht g a
    else if a = c.flip b.val then follow ht g a * swap u v
    else follow ht g a := by
  cases ha : target a with
  | true =>
    have ne : a ≠ c.flip b.val := by
      intro e
      rw [e,ht,b.property] at ha
      contradiction
    let z : {a // target a = true} := ⟨a,ha⟩
    rw [ite_eq_right ne, follow_target ht _ z, follow_target ht g z]
    by_cases he : a = b.val
    · simp only [change,z,ite_eq_left he,← Perm.inv_def,mul_inv_rev,swap_inv]
    · simp only [change,z,ite_eq_right he]
  | false =>
    have ne : a ≠ b.val := fun e => by rw [e,b.property] at ha; contradiction
    let z : {a // target a = true} := ⟨c.flip a,by rw [ht,ha]; rfl⟩
    have hs (f : {a // target a = true} → Perm V) : follow ht f a = f z := by
      simpa only [z,c.invol a] using follow_source ht f z
    rw [ite_eq_right ne, hs, hs]
    unfold change
    exact if_congr (show c.flip a = b.val ↔ a = c.flip b.val from
      ⟨fun h => (c.invol a).symm.trans (congrArg c.flip h),
        fun h => (congrArg c.flip h).trans (c.invol _)⟩) rfl rfl

/-- The cut at step k uses the original prefix through k+1 in the
negative case and through k in the positive case. Unused letters do nothing. -/
def cut (i : I) (k : ℕ) : Perm V :=
  if c.forward i k = b.val then
    swap ((walk ht g i (k+1)).symm u) ((walk ht g i (k+1)).symm v)
  else if c.forward i k = c.flip b.val then
    swap ((walk ht g i k).symm u) ((walk ht g i k).symm v)
  else 1

def insertions (i : I) : ℕ → Perm V
  | 0 => 1
  | k + 1 => cut ht g b u v i k * insertions i k

theorem changed_walk (i : I) (k : ℕ) :
    walk ht (change g b u v) i k =
    walk ht g i k * insertions ht g b u v i k := by
  induction k with
  | zero => simp [walk,insertions]
  | succ k ih =>
    rw [walk, ih, changed_step, insertions, ← mul_assoc, ← mul_assoc]
    congr 1
    unfold cut
    by_cases hn : c.forward i k = b.val
    · rw [ite_eq_left hn,ite_eq_left hn, mul_assoc, ← walk, swap_mul_eq_mul_swap]
      rfl
    · rw [ite_eq_right hn,ite_eq_right hn,walk]
      by_cases hp : c.forward i k = c.flip b.val
      · rw [ite_eq_left hp,ite_eq_left hp,mul_assoc,swap_mul_eq_mul_swap,mul_assoc]
        rfl
      · rw [ite_eq_right hp,ite_eq_right hp,mul_one]

/-- One update acts simultaneously on the products on every circuit.
The observable may depend jointly on all of them. -/
theorem stationary [Fintype A] [Fintype V] (L : I → ℕ) (F : (I → Perm V) → ℝ) :
    ∑ f : {a // target a = true} → Perm V,
      (F (fun i => walk ht f i (L i) * insertions ht f b u v i (L i)) -
        F (fun i => walk ht f i (L i))) = 0 := by
  let e := Function.Involutive.toPerm _ (change_twice b u v)
  simp only [← changed_walk, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp e (fun g => F (fun i => walk ht g i (L i))))

end Circuits

end
end FerayNonpower.Joint
