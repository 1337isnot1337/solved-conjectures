import Conjectures.UlamPairFitA
import Conjectures.UlamPairLevel
import Conjectures.UlamPairHeavy
import Conjectures.UlamEmbedDefs

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable {t c : ℝ} {z : ℕ}

theorem remaining {B : System (Fin n)} {U : Finset (Fin n)}
    (u : Budget n m t r s h) (size : B.card = m)
    (cap : ∀ v, (degree B v:ℝ) ≤ n*(log n)^2) (few : U.card ≤ r*(s+2)) :
    m ≤ 2*(avoid B U).card := by
  have loss := avoid_loss B U
  have b : (2:ℝ)*(∑ v ∈ U, (degree B v:ℝ)) ≤ m := by
    apply le_trans _ u.del
    have le : (U.card:ℝ) ≤ r*((s:ℝ)+2) := by exact_mod_cast few
    rw [show 2*(r:ℝ)*(s+2)*(n*(log n)^2) = 2*(r*((s:ℝ)+2)*(n*(log n)^2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ _ ∈ U, ((n:ℝ)*(log n)^2) := sum_le_sum fun v _ => cap v
      _ = U.card*((n:ℝ)*(log n)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right le (by positivity)
  have a : 2*(∑ v ∈ U, degree B v) ≤ m := by exact_mod_cast b
  omega

theorem trimmed {A B Q R F : System (Fin n)} {T : Finset (Fin n)}
    {p : Equiv.Perm (Fin n)} {g : Finset (Fin n) → Finset (Fin n)}
    (u : Budget n m t r s h) (pc : 0 < c) (hc : c ≤ 1)
    (rich : Rich A Q T h) (fan : Fan B R g z) (pz : 0 < z) (sz : z ≤ s)
    (sub : F ⊆ Q) (into : Carries p F R)
    (dis : (↑F : Set _).PairwiseDisjoint (fun e : Finset (Fin n) => g (e.map p.toEmbedding)))
    (len : c*t*log n/(denom n t + 2*log z) ≤ F.card) :
    Hit A B (c/3*t*log n/denom n t) := by
  let b := ⌈t*log n⌉₊
  obtain ⟨G,gf,ge⟩ := exists_subset_card_eq (min_le_left F.card b)
  have enough : G.card*z ≤ h := by
    rw [ge]
    exact (Nat.mul_le_mul (min_le_right _ _) sz).trans u.trim
  have tight : c*(t*log n)/(denom n t + 2*log z) ≤ G.card := by
    rw [ge,Nat.cast_min]
    refine le_min (by rw [← mul_assoc]; exact len) ?_
    have a : 1 ≤ (z:ℝ) := by exact_mod_cast pz
    have d : 1 ≤ denom n t + 2*log z := by linarith [denom_one n t,log_nonneg a]
    refine le_trans (div_le_self ?_ d) ?_
    · exact mul_nonneg pc.le (zero_le_one.trans u.big.unit)
    exact le_trans (mul_le_of_le_one_left (zero_le_one.trans u.big.unit) hc) (Nat.le_ceil _)
  have lifted := lift (p:=p) rich fan (gf.trans sub) enough
    (fun e he => into e (gf he)) (fun _ i _ j ne => dis (gf i) (gf j) ne)
  refine lifted.mono ?_
  rw [mul_assoc (c/3)]
  exact price pc (by exact_mod_cast pz : 1 ≤ (z:ℝ)) (denom_one n t)
    (zero_le_one.trans u.big.unit) tight

end Pairs

end
end Ulam
