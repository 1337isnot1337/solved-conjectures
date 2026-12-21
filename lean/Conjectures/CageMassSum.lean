import Conjectures.CageMassWeights

namespace MooreGap.Cage.Mass
open Finset Roots Real
noncomputable section

variable {t : ℝ}

theorem term_bound (ht : 0 ≤ t) (le : t ≤ 3/4) (j : ℕ) :
    |term t j| ≤ (3/4:ℝ)^j := by
  rw [term]
  split
  · rw [abs_of_nonneg (pow_nonneg ht _)]
    exact pow_le_pow_left₀ ht le _
  · rw [abs_zero]
    positivity

theorem extend (ht : 0 ≤ t) (le : t ≤ 3/4) (j : ℕ) (i : Fin 256) :
    total t j i - 2*(3/4:ℝ)^j ≤ total t (j+1) i := by
  have b := mul_le_mul (w_mul i j) (term_bound ht le j) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  rw [total,total,sum_range_succ,mul_add,← mul_assoc (w i) (p j _)]
  exact sub_le_iff_le_add'.mpr (by linarith only [(abs_le.mp b).1])

theorem all_lower (ht : 0 ≤ t) (le : t ≤ 3/4) {m : ℕ} (hm : 256 ≤ m) :
    257-1/1000 ≤ ∑ i, total t m i := by
  have b : 257 - 2048*((3/4:ℝ)^256 - (3/4:ℝ)^m) ≤ ∑ i, total t m i := by
    induction m,hm using Nat.le_induction with
    | base => simp only [sub_self,mul_zero,sub_zero,first,le_refl]
    | succ n _ ih =>
      have e := sum_le_sum (s:=univ) (fun i _ => extend ht le n i)
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
      rw [pow_succ (3/4:ℝ) n]
      norm_num at e
      linarith only [e,ih]
  exact le_trans (by
    have e : 2048*(3/4:ℝ)^256 ≤ 1/1000 := by norm_num
    linarith only [e,pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) m]) b

theorem even_sum (ht : 0 ≤ t) (ts : t^2 ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range (2*n), ((j:ℝ)+1)*term t j ≤ 6 - (4*n+6)*t^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ]
    have e : term t (2*n) = t^(2*n) := ite_eq_left (even_two_mul _)
    have o : term t (2*n+1) = 0 := ite_eq_right (by simp)
    rw [o,mul_zero,add_zero,e,pow_add]
    push_cast
    have h := mul_le_mul_of_nonneg_left ts
      (by positivity : (0:ℝ) ≤ (4*((n:ℝ)+1)+6)*t^(2*n))
    linarith only [ih,h]

theorem upper (ht : 0 ≤ t) (ts : t^2 ≤ 1/2) (m : ℕ) (i : Fin 256) :
    total t m i ≤ w i * 6 := by
  have nn (j : ℕ) : 0 ≤ term t j := by rw [term]; split <;> positivity
  apply mul_le_mul_of_nonneg_left _ (w_pos i).le
  calc
    _ ≤ ∑ j ∈ range m, ((j:ℝ)+1)*term t j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (p_abs (abs_alpha i) j)) (nn j)
    _ ≤ ∑ j ∈ range (2*m), ((j:ℝ)+1)*term t j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
        mul_nonneg (by positivity) (nn j)
    _ ≤ _ := (even_sum ht ts m).trans (sub_le_self _ (by positivity))

theorem end_mass (ht : 0 ≤ t) (ts : t^2 ≤ 1/2) (m : ℕ) :
    total t m 0 ≤ 182/100000 ∧ total t m (Fin.rev (0:Fin 256)) ≤ 182/100000 := by
  have e : w 0 * 6 ≤ 182/100000 := by
    have bound : sin (theta (0:Fin 256)) ≤ 3.15/257 := by
      refine (sin_le (theta_pos _).le).trans ?_
      norm_num [theta]
      linarith [pi_lt_d2]
    have b := pow_le_pow_left₀ (sine_pos (0:Fin 256)).le bound 2
    rw [w,weight]
    norm_num at b ⊢
    linarith only [b]
  have eq : w (Fin.rev (0:Fin 256)) = w 0 := by rw [w,w,← weight_rev]
  exact ⟨(upper ht ts m _).trans e,(upper ht ts m _).trans (by rw [eq];exact e)⟩

end
end MooreGap.Cage.Mass
