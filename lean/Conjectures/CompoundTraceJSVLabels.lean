import Conjectures.CompoundTraceJSVTransfer
import Conjectures.CompoundTraceJSVKernel

/-! # Binary proposal labels for the one-ended matching chain -/

namespace CompoundTrace.RandomTape.JSV
open Finset

def labelBits (n : ℕ) := (n*n).size

abbrev Label (n : ℕ) := Fin (2^labelBits n)

theorem label_bound (n : ℕ) : 2^labelBits n ≤ 2*(n*n+1) := by
  rcases e : labelBits n with _|k
  · rw [pow_zero]; omega
  have h : k < (n*n).size := by change k < labelBits n; rw [e]; omega
  have h' := Nat.lt_size.mp h
  rw [pow_succ]
  omega

variable {n : ℕ}

def code (p : Fin n × Fin n) : Label n :=
  ⟨(finProdFinEquiv p).val,lt_trans (finProdFinEquiv p).isLt (Nat.lt_size_self _)⟩

theorem code_injective : Function.Injective (code (n:=n)) := by
  intro p q h
  exact finProdFinEquiv.injective (Fin.ext (congrArg (fun j : Label n => j.val) h))

def flip (j : Label n) (s : State n) :=
  if h : j.val < n*n then
    let p : Fin n × Fin n := finProdFinEquiv.symm ⟨j.val,h⟩
    move p.1 p.2 s
  else s

theorem flip_code (p : Fin n × Fin n) (s : State n) : flip (code p) s = move p.1 p.2 s := by
  rw [flip,dite_eq_left (show (code p).val < n*n from (finProdFinEquiv p).isLt)]
  change move (finProdFinEquiv.symm (finProdFinEquiv p)).1
    (finProdFinEquiv.symm (finProdFinEquiv p)).2 s = _
  rw [Equiv.symm_apply_apply]

theorem flip_invol (j : Label n) : Function.Involutive (flip j) := by
  intro s
  by_cases h : j.val < n*n
  · simp only [flip,dite_eq_left h]
    exact move_twice _ _ _
  simp [flip,h]

noncomputable section

namespace Balanced

variable {M : Input n} {H : Holes n} (b : Balanced M H)

def chain : Chain (State n) (Label n) where
  μ s := activity M H s / mass M H
  pos s := div_pos (b.activity_pos s) b.mass_pos
  one := by rw [← sum_div]; exact div_self b.mass_pos.ne'
  flip := flip
  invol := flip_invol

theorem compare_energy (g : State n → ℝ) :
    energy M H g / mass M H ≤
      ∑ s, ∑ j, min (b.chain.μ s) (b.chain.μ (flip j s)) * (g s - g (flip j s))^2 := by
  rw [energy,sum_div]
  apply sum_le_sum
  intro s _
  let f (j : Label n) := min (b.chain.μ s) (b.chain.μ (flip j s)) * (g s - g (flip j s))^2
  have nn (j : Label n) : 0 ≤ f j :=
    mul_nonneg (le_min (b.chain.pos _).le (b.chain.pos _).le) (sq_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image (code (n:=n)))) (fun j _ _ => nn j))
  rw [sum_image code_injective.injOn,Fintype.sum_prod_type]
  simp only [localEnergy,sum_div,flip_code,chain,min_div_div_right b.mass_pos.le,cost,
    div_mul_eq_mul_div]
  exact le_rfl

end Balanced
end
end CompoundTrace.RandomTape.JSV
