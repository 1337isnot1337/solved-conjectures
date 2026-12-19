import Conjectures.CompoundTraceBound

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

/-- A binary magnitude bound on every nonzero entry. -/
structure Binary (E : I → I → ℝ) (b : ℕ) : Prop where
  nn : Positive E
  lower : ∀ i j, 0 < E i j → (2 ^ b : ℝ)⁻¹ ≤ E i j
  upper : ∀ i j, E i j ≤ 2 ^ b

def height (n b : ℕ) := n * (b+n+1)

def budget (n b : ℕ) : ℝ := 2 ^ height n b

theorem budget_ge (n b : ℕ) : 1 ≤ budget n b := one_le_pow₀ (by norm_num)

theorem budget_pos (n b : ℕ) : 0 < budget n b := zero_lt_one.trans_le (budget_ge n b)

theorem height_eq (n b : ℕ) :
    budget n b = 2 ^ n * ((2 ^ n)^n * (2 ^ b)^n) := by
  rw [budget,height,← pow_mul,← pow_mul,← pow_add,← pow_add]
  ring_nf

theorem factorial_upper (n : ℕ) : (n.factorial : ℝ) ≤ (2 ^ n)^n := by
  have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left h n)

theorem Binary.upper_root (h : Binary E b) (k : Degree I) :
    rho E k ≤ budget (Fintype.card I) b := by
  have h2 : (1:ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  refine row_bound (compound_nn h.nn k) (budget_pos _ _).le fun x => ?_
  refine (sum_le_sum (s:=univ) (fun y _ => entry_bound h.nn h2 h.upper x y)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,height_eq]
  have hf : (Fintype.card (Face I k) : ℝ) ≤ 2 ^ Fintype.card I := by
    exact_mod_cast (face_bound k)
  exact mul_le_mul hf (mul_le_mul_of_nonneg_right (factorial_upper _) (by positivity))
    (by positivity) (by positivity)

theorem below_trace (h : Binary E b) (ht : 0 < (compound E m).trace) :
    ((2 ^ b : ℝ) ^ Fintype.card I)⁻¹ ≤ (compound E m).trace := by
  obtain ⟨x,e,he⟩ := get_cycle h.nn ht
  refine le_trans ?_ (cycle_trace h.nn x e)
  refine le_trans ?_ (prod_le_prod₀ (s:=univ) (f:=fun _ : active x => (2^b : ℝ)⁻¹)
    (g:=fun j : active x => E (e j) j)
    (fun _ _ => by positivity) (fun j _ => h.lower _ _ (he j)))
  rw [prod_const,card_univ,Fintype.card_coe,active_card,inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_of_lt_succ m.isLt)

end
end CompoundTrace
