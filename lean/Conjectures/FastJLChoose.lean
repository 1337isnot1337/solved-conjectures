import Conjectures.FastJLShuffle
import Conjectures.FastJLExponential

/-! Elementary estimates for drawing slots without replacement. -/
namespace FastJL
open Real Equiv Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {N t u B : ℕ}

theorem choose_bound (N : ℕ) (ht : 0 < t) :
    (N.choose t:ℝ) ≤ (4*(N:ℝ)/t)^t := by
  have hh := pow_div_factorial_le_exp (t:ℝ) (by positivity) t
  have hp : exp (t:ℝ) ≤ (4:ℝ)^t := by
    simpa only [← exp_nat_mul,mul_one] using (show exp 1 ^ t ≤ (4:ℝ)^t from
      pow_le_pow_left₀ (exp_pos _).le exp_one_four _)
  refine (Nat.choose_le_pow_div _ _).trans ?_
  calc
    _ = (↑t^t / t.factorial:ℝ) * ((N:ℝ)/t)^t := by rw [div_pow]; field_simp
    _ ≤ (4:ℝ)^t * ((N:ℝ)/t)^t := mul_le_mul_of_nonneg_right (hh.trans hp) (by positivity)
    _ = _ := by rw [← mul_pow,mul_div_assoc]

theorem choose_fraction (hn : 0 < N) (ht : 2*t ≤ N) (u : ℕ) :
    (u.choose t:ℝ) / (N.choose t:ℝ) ≤ (2*(u:ℝ)/N)^t := by
  have hc : 0 < (N.choose t:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ N)
  have hh : (N:ℝ)/2 ≤ (↑(N+1-t:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ (N+1-t)*2 by omega)
  rw [div_le_iff₀ hc]
  refine (Nat.choose_le_pow_div _ _).trans ?_
  have h₁ : ((N:ℝ)/2)^t / t.factorial ≤ (N.choose t:ℝ) :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (by positivity))
      (Nat.pow_le_choose _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [← mul_div_assoc,← mul_pow,show 2*(u:ℝ)/N*(N/2) = (u:ℝ) by field_simp]

theorem many_crossings (s w : Finset I) (ht : 0 < t)
    (hn : 2*t ≤ Fintype.card I) :
    avg (fun e : Perm I => hit (t ≤ (s.filter fun i => e i ∈ w).card)) ≤
      (4*(s.card:ℝ)/t)^t * (2*(w.card:ℝ)/Fintype.card I)^t := by
  let P (z : Finset I) (e : Perm I) := z.map e.toEmbedding ⊆ w
  let S := powersetCard t s
  have h₁ : ∀ e : Perm I, t ≤ (s.filter fun i => e i ∈ w).card → ∃ z ∈ S, P z e := by
    intro e he
    obtain ⟨z,hz,hc⟩ := exists_subset_card_eq he
    refine ⟨z,mem_powersetCard.mpr ⟨hz.trans (filter_subset _ _),hc⟩,?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (mem_filter.mp (hz hi)).2
  refine le_trans (avg_mono (fun e => hit_mono (h₁ e))) ((event_union S P).trans ?_)
  have h₂ (z : Finset I) (hz : z ∈ S) :
      avg (fun e => hit (P z e)) ≤ (2*(w.card:ℝ)/Fintype.card I)^t := by
    rw [show (fun e => hit (P z e)) = (fun e : Perm I => hit (z.map e.toEmbedding ⊆ w)) from rfl,
      images_ratio,(mem_powersetCard.mp hz).2]
    exact choose_fraction (by omega) hn w.card
  refine (sum_le_sum h₂).trans ?_
  rw [sum_const,nsmul_eq_mul,show S.card = s.card.choose t from card_powersetCard _ _]
  exact mul_le_mul_of_nonneg_right (choose_bound _ ht) (by positivity)

end
end FastJL
