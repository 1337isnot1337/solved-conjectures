import Conjectures.CompoundTraceJSVMinors

/-!
# Reversible routing of an incomplete matching towards a perfect one

The first permutation carries the moving hole. The second records the
unused edges and the edges already removed from the first. Its entry at
the starting column tells us which row to insert at the current hole.
-/

namespace CompoundTrace.RandomTape.JSV
open Equiv Equiv.Perm Finset

abbrev Track (n : ℕ) := Fin n × Duo n

variable {n : ℕ}

def follow (a : Fin n) (s : Track n) := s.2.1.symm (s.2.2 a)

def advance (a : Fin n) (s : Track n) : Track n :=
  let y := follow a s
  (y,s.2.1 * swap s.1 y,s.2.2 * swap a y)

def back (a : Fin n) (s : Track n) : Track n :=
  let x := follow s.1 s
  (x,s.2.1 * swap x s.1,s.2.2 * swap a s.1)

theorem advance_back (a : Fin n) (s : Track n) : back a (advance a s) = s := by
  have prev : follow (advance a s).1 (advance a s) = s.1 := by
    apply (advance a s).2.1.injective
    rw [follow,apply_symm_apply]
    simp [advance,follow]
  unfold back
  dsimp only
  rw [prev]
  simp [advance,mul_assoc]

theorem back_advance (a : Fin n) (s : Track n) : advance a (back a s) = s := by
  have curr : follow a (back a s) = s.1 := by
    apply (back a s).2.1.injective
    rw [follow,apply_symm_apply]
    simp [back,follow]
  unfold advance
  dsimp only
  rw [curr]
  simp [back,mul_assoc]

def walk (a : Fin n) (p : Duo n) (t : ℕ) := (advance a)^[t] (a,p)

theorem walk_injective (a : Fin n) (t : ℕ) : Function.Injective (fun p => walk a p t) := by
  intro p q eq
  have hi := (Function.LeftInverse.injective (advance_back a)).iterate t
  exact congrArg Prod.snd (hi eq)

theorem walk_step (a : Fin n) (p : Duo n) (t : ℕ) :
    walk a p (t+1) = advance a (walk a p t) := Function.iterate_succ_apply' _ _ _

theorem walk_hole (a : Fin n) (p : Duo n) (t : ℕ) :
    (walk a p t).2.1 (walk a p t).1 = p.1 a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk_step]; simpa [advance] using ih

noncomputable section

def flow (M : Input n) (a : Fin n) (s : Track n) :=
  cut M s.1 s.2.1 * cut M a s.2.2 * edge M s.1 (s.2.2 a)

variable (M : Input n)

theorem flow_start (a : Fin n) (p : Duo n) :
    flow M a (walk a p 0) = cut M a p.1 * full M p.2 := by
  rw [full_eq M a,← mul_assoc]
  rfl

private def localFlow (a : Fin n) (s : Track n) (j : Fin n) :=
  (if j = s.1 then edge M j (s.2.2 a) else edge M j (s.2.1 j)) *
    (if j = a then 1 else edge M j (s.2.2 j))

private theorem flow_prod (a : Fin n) (s : Track n) :
    flow M a s = ∏ j, localFlow M a s j := by
  unfold localFlow flow cut
  rw [prod_mul_distrib,mul_right_comm]
  congr 1
  rw [← prod_erase_mul univ _ (mem_univ s.1),ite_eq_left rfl,mul_one,
    ← prod_erase_mul univ (fun j => if j = s.1 then edge M j (s.2.2 a)
      else edge M j (s.2.1 j)) (mem_univ s.1),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1,
    ite_eq_right (mem_erase.mp hj).1]

theorem advance_flow {a : Fin n} {s : Track n} (ha : follow a s ≠ a) :
    flow M a (advance a s) = flow M a s := by
  let y := follow a s
  have e : s.2.1 y = s.2.2 a := apply_symm_apply _ _
  rw [flow_prod,flow_prod]
  apply prod_congr rfl
  intro j _
  change localFlow M a (y,s.2.1 * swap s.1 y,s.2.2 * swap a y) j = _
  have ya : y ≠ a := ha
  by_cases jy : j = y
  · subst j
    by_cases ys : y = s.1
    · simp [localFlow,ys,show s.1 ≠ a from ys ▸ ya,mul_comm]
    simp [localFlow,ya,ys,e,mul_comm]
  by_cases js : j = s.1
  · subst j
    by_cases sa : s.1 = a
    · simp [localFlow,sa,Ne.symm ya,e]
    simp [localFlow,jy,sa,swap_apply_of_ne_of_ne sa jy,e]
  by_cases ja : j = a
  · exact congrArg₂ (· * ·) (by
      simp [js,jy,swap_apply_of_ne_of_ne js jy]) (by simp [ja])
  simp [localFlow,js,jy,ja,swap_apply_of_ne_of_ne js jy,swap_apply_of_ne_of_ne ja jy]

end
end CompoundTrace.RandomTape.JSV
