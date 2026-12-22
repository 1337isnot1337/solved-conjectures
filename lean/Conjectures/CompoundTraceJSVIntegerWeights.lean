import Conjectures.CompoundTraceJSVStart

/-!
# Integer evaluation of the unnormalized Metropolis weights

A common denominator for the hole parameters cancels from every
acceptance probability. The normalizing sum over all matchings
appears only in the specification.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

def coeff (x : Estimate n) (c : Cell n) := x.H c.1 c.2

def common (x : Estimate n) := ∏ c, (coeff x c).den

def share (x : Estimate n) (c : Cell n) :=
  ∏ d, if d = c then (coeff x d).num.natAbs else (coeff x d).den

def cutNat (M : Input n) (a : Fin n) (σ : Matching n) :=
  ∏ i, if i = a then 1 else M (σ i) i

def weight (M : Input n) (x : Estimate n) (s : State n) : ℕ :=
  match s.1 with
  | none => common x * fullNat M s.2
  | some a => share x (a,s.2 a) * cutNat M a s.2

theorem common_pos (x : Estimate n) : 0 < common x :=
  prod_pos fun _ _ => Rat.den_pos _

theorem share_exact (x : Estimate n) (c : Cell n) (hc : 0 ≤ coeff x c) :
    (share x c:ℚ) = (common x:ℚ) * coeff x c := by
  have hn : ((coeff x c).num.natAbs : ℚ) = ((coeff x c).num : ℚ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hc)]
  have e : ∏ d ∈ univ.erase c,
      (if d = c then (coeff x d).num.natAbs else (coeff x d).den) =
      ∏ d ∈ univ.erase c, (coeff x d).den :=
    prod_congr rfl fun _ h => ite_eq_right (mem_erase.mp h).1
  unfold share common
  rw [← mul_prod_erase _ _ (mem_univ c),ite_eq_left rfl,e,
    ← mul_prod_erase univ (fun d => (coeff x d).den) (mem_univ c),Nat.cast_mul,Nat.cast_mul,hn]
  have h : ((coeff x c).num:ℚ) = coeff x c * (coeff x c).den :=
    (div_eq_iff (by exact_mod_cast (coeff x c).den_ne_zero)).mp (Rat.num_div_den _)
  rw [h]
  ring

namespace Balanced

variable {M : Input n} {x : Estimate n} (b : Balanced M x.holes)
include b

theorem weight_eq (s : State n) :
    (weight M x s:ℝ) = (common x:ℝ) * activity M x.holes s := by
  rcases s with ⟨_|a,σ⟩
  · simp only [weight,activity,Nat.cast_mul,cast_fullNat]
  have h : 0 ≤ x.H a (σ a) := by
    have hi := (b.weights a (σ a)).le
    unfold Estimate.holes at hi
    exact_mod_cast hi
  have e : (share x (a,σ a):ℝ) = (common x:ℝ) * (x.H a (σ a):ℝ) := by
    exact_mod_cast share_exact x (a,σ a) h
  simp only [weight,activity,openMass,Nat.cast_mul,e,mul_assoc,Estimate.holes,cutNat,cut,
    Nat.cast_prod,Nat.cast_ite,Nat.cast_one,edge]

theorem weight_pos (s : State n) : 0 < weight M x s := by
  have hr : 0 < (weight M x s:ℝ) := by
    rw [b.weight_eq]
    exact mul_pos (by exact_mod_cast common_pos x) (b.activity_pos _)
  exact_mod_cast hr

theorem weight_law (s : State n) :
    b.chain.μ s = (weight M x s:ℝ) / ∑ r, (weight M x r:ℝ) := by
  have hc : (common x:ℝ) ≠ 0 := by exact_mod_cast (common_pos x).ne'
  simp only [b.weight_eq,← mul_sum,mul_div_mul_left _ _ hc]
  rfl

end Balanced
def weightBits (n h b : ℕ) := n*n*b + n*h + 1

theorem weight_bound {M : Input n} {x : Estimate n} {h b : ℕ}
    (hu : ∀ i j, M i j ≤ 2^h)
    (hw : ∀ i j, (x.H i j).num.natAbs.size ≤ b ∧ (x.H i j).den.size ≤ b)
    (s : State n) : (weight M x s).size ≤ weightBits n h b := by
  have cols (f : Cell n → ℕ) (hf : ∀ c, (f c).size ≤ b) : ∏ c, f c ≤ 2^(n*n*b) := by
    refine (prod_le_prod₀ (s:=univ) (f:=f) (fun _ _ => Nat.zero_le _)
      (fun c _ => (Nat.size_le.mp (hf c)).le)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← pow_mul,mul_comm]
  have lim : weight M x s ≤ 2^(n*n*b+n*h) := by
    rw [pow_add]
    rcases s with ⟨_|a,σ⟩
    · exact Nat.mul_le_mul (cols _ fun _ => (hw _ _).2) (fullNat_le hu σ)
    apply Nat.mul_le_mul
    · apply cols
      intro c
      split
      · exact (hw _ _).1
      exact (hw _ _).2
    unfold cutNat
    rw [show (2:ℕ)^(n*h) = ∏ _ : Fin n, (2:ℕ)^h by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm]]
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    split
    · exact Nat.one_le_two_pow
    exact hu _ _
  exact (Nat.size_le_size lim).trans_eq Nat.size_pow

end CompoundTrace.RandomTape.JSV
