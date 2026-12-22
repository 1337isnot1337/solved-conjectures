import Conjectures.CompoundTraceJSVPoincare
import Conjectures.CompoundTraceJSVEstimator

/-!
# Exact initial parameters and a lower bound for the starting state

All walks can start at the identity permutation. Even at the last
temperature, its stationary probability is at least 2 to the negative
of a polynomial in the input dimensions.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset Equiv Equiv.Perm

def first (n : ℕ) : Estimate n := ⟨n.factorial,fun _ _ => n⟩

def origin (n : ℕ) : State n := (none,1)

def startBits (n h : ℕ) := 3 + 2*n + n*(n+h)

variable {n : ℕ}

def unitInput (n : ℕ) : Input n := fun _ _ => 1

theorem unit_total (n : ℕ) : total (unitInput n) = (n.factorial:ℝ) := by
  simp [total,unitInput,full,edge,Matching,Fintype.card_perm]

private theorem unit_open (x v : Fin n) (σ : Matching n) :
    openWeight (unitInput n) x v σ = if σ x = v then 1 else 0 := by
  simp [openWeight,cut,edge,unitInput]

theorem unit_minor (x v : Fin n) : n * minor (unitInput n) x v = total (unitInput n) := by
  have const (w : Fin n) : minor (unitInput n) x w = minor (unitInput n) x v := by
    apply Fintype.sum_equiv (Equiv.mulLeft (swap w v))
    intro σ
    rw [unit_open,unit_open]
    have eq : (swap w v * σ) x = v ↔ σ x = w := by
      rw [mul_apply,← (swap w v).injective.eq_iff (a:=σ x) (b:=w),swap_apply_left]
    simp only [Equiv.coe_mulLeft,eq]
  calc
    _ = ∑ _ : Fin n, minor (unitInput n) x v := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ w, minor (unitInput n) x w := sum_congr rfl fun w _ => (const w).symm
    _ = _ := by
      unfold minor
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      simp [unit_open,full,unitInput,edge]

theorem first_valid (n T : ℕ) : (first n).Valid (unitInput n) T 0 := by
  have h : 0 ≤ total (unitInput n) := by rw [unit_total]; positivity
  have eq (x v : Fin n) :
      (first n).holes x v * minor (unitInput n) x v = total (unitInput n) := by
    simpa [first,Estimate.holes] using unit_minor x v
  constructor
  · refine ⟨fun _ _ => le_rfl,?_,?_,?_⟩
    · intro x v
      have np := Fin.pos x
      simp [first,Estimate.holes,np]
    · intro x v; rw [eq]; linarith
    intro x v; rw [eq]; linarith
  simp [first,unit_total]

theorem fullNat_le {M : Input n} {h : ℕ} (hu : ∀ i j, M i j ≤ 2^h) (σ : Matching n) :
    fullNat M σ ≤ 2^(n*h) := by
  refine (prod_le_prod₀ (s:=univ) (f:=fun j => M (σ j) j)
    (fun _ _ => Nat.zero_le _) (fun j _ => hu (σ j) j)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm]

theorem total_le {M : Input n} {h : ℕ} (hu : ∀ i j, M i j ≤ 2^h) :
    total M ≤ (2:ℝ)^(n*(n+h)) := by
  have count : Fintype.card (Matching n) ≤ 2^(n*n) := by
    have le := Fintype.card_le_of_injective (fun σ : Matching n => ⇑σ)
      (fun _ _ e => Equiv.ext (congrFun e))
    rw [Fintype.card_fun,Fintype.card_fin] at le
    rw [pow_mul]
    exact le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have e (σ : Matching n) : full M σ ≤ (2:ℝ)^(n*h) := by
    rw [← cast_fullNat]
    exact_mod_cast fullNat_le hu σ
  refine (sum_le_sum (s:=univ) (fun σ _ => e σ)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.mul_add,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

theorem Balanced.origin_lower {M : Input n} {H : Holes n} (b : Balanced M H)
    {h : ℕ} (hu : ∀ i j, M i j ≤ 2^h) :
    1/(2:ℝ)^startBits n h ≤ b.chain.μ (origin n) := by
  have bound : 1 + 4 * (n:ℝ)^2 ≤ (2:ℝ)^(3+2*n) := by
    have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [pow_add,mul_comm 2 n,pow_mul]
    have he := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    have he' : (1:ℝ) ≤ (2^n)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  have e : mass M H ≤ (2:ℝ)^startBits n h := by
    rw [startBits,pow_add]
    exact b.mass_upper.trans (mul_le_mul bound (total_le hu) b.total_pos.le (by positivity))
  have h1 : 1 ≤ full M 1 := one_le_prod₀ fun i _ => by
    unfold edge
    exact_mod_cast b.pos i i
  change 1 / _ ≤ full M 1 / mass M H
  exact div_le_div₀ (b.full_pos _).le h1 b.mass_pos e

end CompoundTrace.RandomTape.JSV
