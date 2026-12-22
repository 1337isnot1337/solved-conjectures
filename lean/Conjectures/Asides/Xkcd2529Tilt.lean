import Conjectures.Asides.Xkcd2529Deficit

/-! # Giving a penalty to every marble missed by the best line -/

namespace MarbleWalk.Perfect
open Finset Filter Topology
open scoped Classical
noncomputable section

def fee (t : ℝ) (N k : ℕ) (w : Path) := Real.exp (-t*(missing N k w:ℝ))
def Z (N : ℕ) (t : ℝ) (k : ℕ) := ∑ w ∈ space (N*k), fee t N k w

variable {N : ℕ} {t : ℝ}

theorem Z_sub (hN : 0 < N) (ht : 0 ≤ t) (k m : ℕ) :
    Z N t (k+m) ≤ Z N t k * Z N t m := by
  unfold Z
  rw [sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← sum_product']
  apply Bridges.sum_cover (fun p => join p.1 p.2)
  · exact fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  intro w hw
  have hs := mem_space.mp hw
  have hs' := hs
  rw [Nat.mul_add] at hs'
  obtain ⟨a,b,ha,hb,rfl⟩ := cut hs'
  have g := maximum_join hN ha hb hs
  have e : missing N k a + missing N m b ≤ missing N (k+m) (join a b) := by
    have := maximum_le N k a
    have := maximum_le N m b
    unfold missing
    omega
  refine ⟨(a,b),mem_product.mpr ⟨mem_space.mpr ha,mem_space.mpr hb⟩,rfl,?_⟩
  dsimp only [fee]
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr e) (neg_nonpos.mpr ht)

theorem near_bound (N k j : ℕ) (ht : 0 ≤ t) :
    (near N k j:ℝ) ≤ Real.exp (t*j) * Z N t k := by
  let A := (space (N*k)).filter fun w => k ≤ maximum N k w + j
  rw [Z,Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show A ⊆ space (N*k) from filter_subset _ _)
    (f := fun w => Real.exp (t*j) * fee t N k w) fun w _ _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  change (A.card:ℝ) ≤ _
  rw [← mul_one (A.card:ℝ),← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun w hw => ?_
  have h : missing N k w ≤ j := by have := (mem_filter.mp hw).2; unfold missing; omega
  rw [fee,← Real.exp_add,Real.one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) ht]

theorem Z_limit (N k : ℕ) :
    Tendsto (fun t : ℝ => Z N t k) atTop (𝓝 (H N k:ℝ)) := by
  have e : (H N k:ℝ) = ∑ w ∈ space (N*k), if maximum N k w = k then (1:ℝ) else 0 := by
    simp only [H,count,sum_boole]
  rw [e]
  unfold Z
  apply tendsto_finsetSum
  intro w _
  by_cases hw : maximum N k w = k
  · simp [hw,fee,missing]
  have hm : (0:ℝ) < missing N k w := by
    exact_mod_cast (show 0 < missing N k w by have := maximum_le N k w; unfold missing; omega)
  rw [ite_eq_right hw]
  simp only [fee,neg_mul]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hm)

theorem H_one (hN : 0 < N) (k : ℕ) : (1:ℝ) ≤ H N k := by exact_mod_cast H_pos hN k

theorem Z_one (hN : 0 < N) (ht : 0 ≤ t) (k : ℕ) : 1 ≤ Z N t k := by
  have h := near_bound N k 0 ht
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] at h
  exact (H_one hN k).trans ((Nat.cast_le.mpr (H_le _ _ _)).trans h)

theorem log_sub {g : ℕ → ℝ} (hg : ∀ k, 1 ≤ g k) (h : ∀ k m, g (k+m) ≤ g k * g m) :
    Subadditive (fun k => Real.log (g k)) := by
  have hp (k) := zero_lt_one.trans_le (hg k)
  intro k m
  rw [← Real.log_mul (hp k).ne' (hp m).ne']
  exact Real.log_le_log (hp _) (h _ _)

theorem log_bdd {g : ℕ → ℝ} (hg : ∀ k, 1 ≤ g k) :
    BddBelow (Set.range fun k : ℕ => Real.log (g k) / k) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,rfl⟩
  exact div_nonneg (Real.log_nonneg (hg k)) (Nat.cast_nonneg _)

theorem H_sub (hN : 0 < N) : Subadditive (fun k => Real.log (H N k)) :=
  log_sub (H_one hN) (fun k m => by exact_mod_cast submult hN k m)

theorem Z_log_sub (hN : 0 < N) (ht : 0 ≤ t) : Subadditive (fun k => Real.log (Z N t k)) :=
  log_sub (Z_one hN ht) (Z_sub hN ht)

end
end MarbleWalk.Perfect
