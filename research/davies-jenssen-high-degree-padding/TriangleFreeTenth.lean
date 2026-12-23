import TriangleFreeCounts

/-!
# The independence ratio at density at least one tenth

The only external mathematical input is the same Radziszowski–Kreher
edge inequality used by the published proof. All calculations are rational.
-/

open Finset SimpleGraph

namespace TriangleFreeIndependenceRatio.Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma price_nonneg (d : ℕ) : 0 ≤ price d := by
  have := x_pos
  have := z_pos
  unfold price
  positivity

private lemma price_step (d : ℕ) (hd : 8 ≤ d) :
    price (d+1) ≤ 6/5 * price d := by
  have h : z ^ (d+1-1) = z ^ (d-1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    simp
  unfold price
  rw [h]
  have hv := pow_nonneg z_pos.le (d-1)
  generalize z ^ (d-1) = y at hv ⊢
  norm_num [z, x]
  nlinarith

private lemma tail (d : ℕ) (hd : 8 ≤ d) :
    26*x + 433/40 + d * price d < 7/40 * (2:ℚ)^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [price, z, x]
  | succ d hd ih =>
    have h : (8 : ℚ) ≤ d := by exact_mod_cast hd
    have hcost : ((d:ℚ)+1) * price (d+1) ≤ 2 * d * price d := by
      calc
        _ ≤ ((d:ℚ)+1) * (6/5 * price d) :=
          mul_le_mul_of_nonneg_left (price_step d hd) (by positivity)
        _ = (((d:ℚ)+1) * (6/5)) * price d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (price_nonneg d)
    rw [pow_succ, Nat.cast_succ]
    linarith [x_pos]

/-- Pointwise inequality for the doubled residual edge estimate. -/
lemma scalar (d : ℕ) :
    26*x + 433/40 + d * price d <
      12 * (x + z^d) + 7/40 * (2:ℚ)^d := by
  by_cases h : 8 ≤ d
  · have hz := pow_pos z_pos d
    linarith [tail d h, x_pos]
  · interval_cases d <;> norm_num [price, z, x]

def mass (G : SimpleGraph V) := ∑ I ∈ indepSets G, (I.card : ℚ)
def vertices (G : SimpleGraph V) :=
  ∑ K ∈ indepSets G, ∑ v ∈ avail G K, (x + z ^ (nbr G K v).card)
def cost (G : SimpleGraph V) :=
  ∑ K ∈ indepSets G, ∑ v ∈ avail G K, (nbr G K v).card * price (nbr G K v).card

lemma residual_sum (hRK : RadziszowskiKreherBound.{u}) (hG : G.CliqueFree 3) :
    12 * vertices G + 26 * ((1-x) * mass G) ≤
      cost G + (indepSets G).card * (26 * (G.indepNum : ℚ)) := by
  have h : total G (fun J => 12 * ((avail G J).card : ℚ) + 26 * (J.card : ℚ)) ≤
      total G (fun J => (∑ v ∈ avail G J, ((nbr G J v).card : ℚ)) +
        26 * (G.indepNum : ℚ)) := by
    refine total_mono fun J hJ => ?_
    exact_mod_cast rk_residual hRK hG hJ
  rw [total_add, total_add, total_mul, total_mul, total_const, total_size, total_avail hG] at h
  exact h.trans (add_le_add_left (total_degree_le G) _)

lemma sum_twos (hG : G.CliqueFree 3) :
    ∑ K ∈ indepSets G, ∑ v ∈ avail G K, (2:ℚ) ^ (nbr G K v).card =
      (indepSets G).card * (Fintype.card V : ℚ) - mass G := by
  have h : ∑ K ∈ indepSets G, ∑ v ∈ avail G K, (2:ℚ) ^ (nbr G K v).card =
      ∑ K ∈ indepSets G, (((univ \ K).card : ℕ) : ℚ) := by
    exact_mod_cast sum_pow_nbr hG
  rw [h, mass, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun K _ => ?_
  rw [card_sdiff_of_subset (subset_univ K), card_univ, Nat.cast_sub (card_le_univ K)]

lemma sum_scalar [Nonempty V] (hG : G.CliqueFree 3) :
    (26*x + 433/40) * mass G + cost G <
      12 * vertices G + 7/40 * ((indepSets G).card * (Fintype.card V : ℚ) - mass G) := by
  have hm : mass G = ∑ K ∈ indepSets G, ∑ _v ∈ avail G K, (1:ℚ) := by
    simp only [mass, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (sum_card_avail (G := G)).symm
  rw [← sum_twos hG, hm, vertices, cost]
  simp only [mul_sum, mul_one, ← sum_add_distrib]
  obtain ⟨I, hi, v, hv, _⟩ := exists_low_degree hG
  refine sum_lt_sum (fun K _ => sum_le_sum fun u _ => (scalar (nbr G K u).card).le)
    ⟨I, hi, ?_⟩
  exact sum_lt_sum (fun u _ => (scalar (nbr G I u).card).le)
    ⟨v, hv, scalar (nbr G I v).card⟩

/-- The strengthened linear estimate, conditional on the published edge bound. -/
theorem linear_bound_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    1480 * meanIndepSize G < 7 * (Fintype.card V : ℚ) + 1040 * (G.indepNum : ℚ) := by
  have hN : (0:ℚ) < ((indepSets G).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets⟩
  have hmean : meanIndepSize G = mass G / (indepSets G).card := by
    simp [meanIndepSize, mass]
  rw [hmean, mul_div_assoc', div_lt_iff₀ hN]
  linarith only [residual_sum hRK hG, sum_scalar hG]

/-- Equivalent count with denominators cleared. -/
theorem linear_bound_nat_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    1480 * ∑ I ∈ indepSets G, I.card <
      (7 * Fintype.card V + 1040 * G.indepNum) * (indepSets G).card := by
  have hN : (0:ℚ) < ((indepSets G).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets⟩
  have h := linear_bound_of_radziszowskiKreher hRK hG
  rw [meanIndepSize, mul_div_assoc', div_lt_iff₀ hN] at h
  exact_mod_cast h

/-- At independence density at least one tenth the four-thirds inequality
holds strictly, with the same external input as the linear estimate. -/
theorem four_thirds_of_density_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3)
    (hdens : (1 : ℚ) / 10 ≤ (G.indepNum : ℚ) / (Fintype.card V : ℚ)) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by norm_num) hn] at hdens
  linarith [linear_bound_of_radziszowskiKreher hRK hG]

#print axioms TriangleFreeIndependenceRatio.Thinning.linear_bound_of_radziszowskiKreher
#print axioms TriangleFreeIndependenceRatio.Thinning.linear_bound_nat_of_radziszowskiKreher
#print axioms TriangleFreeIndependenceRatio.Thinning.four_thirds_of_density_of_radziszowskiKreher

end
end TriangleFreeIndependenceRatio.Thinning
