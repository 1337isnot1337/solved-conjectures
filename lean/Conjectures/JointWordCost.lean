import Conjectures.JointWordFiber

/-! A bound for a product of tests on disjoint blocks of marks. Each block
may have a different length. Its collisions are estimated under independent
labels within that block, even when the palette is shared. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I J K V C : Type*} {M : ℝ}

theorem block_product_change (S : Finset J) (f g : J → ℝ) (hM : 1 ≤ M)
    (hf : ∀ j ∈ S, |f j| ≤ M) (hg : ∀ j ∈ S, |g j| ≤ M) :
    |(∏ j ∈ S, f j) - ∏ j ∈ S, g j| ≤ M^S.card * ∑ j ∈ S, |f j - g j| := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsub := subset_insert i S
    have hm : 0 ≤ M := zero_le_one.trans hM
    have hp : 0 ≤ M^S.card := by positivity
    have ht := ih (fun j hj => hf j (hsub hj)) (fun j hj => hg j (hsub hj))
    have hu : |∏ j ∈ S, g j| ≤ M^S.card := by
      rw [Finset.abs_prod,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => hg j (hsub hj)
    have ha := mul_le_mul (hf i (mem_insert_self _ _)) ht (abs_nonneg _) hm
    have hb := mul_le_mul_of_nonneg_left
      (hu.trans (le_mul_of_one_le_right hp hM)) (abs_nonneg (f i - g i))
    rw [← abs_mul] at ha hb
    rw [prod_insert hi,prod_insert hi,Finset.sum_insert hi,card_insert_of_notMem hi,pow_succ]
    convert (abs_add_le _ _).trans (add_le_add ha hb) using 2 <;> ring

theorem pair_sum [Fintype V] (S : Finset J) (f : J → V → V → ℝ) :
    pairMean (fun x y => ∑ j ∈ S, f j x y) = ∑ j ∈ S, pairMean (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [pairMean,uniformMean]
  | @insert i S hi ih =>
    simp only [pairMean] at ih ⊢
    simp only [Finset.sum_insert hi,mean_add,ih]

variable [Fintype I] [Fintype K] [Fintype V] [Nonempty V]

theorem block_mean (e : K ↪ I) (F : (K → V) → (K → V) → ℝ) :
    pairMean (fun x y => F (x ∘ e) (y ∘ e)) = pairMean F := by
  unfold pairMean
  simp_rw [mean_restrict e (F _)]
  exact mean_restrict e (fun x => uniformMean (F x))

def loss (d : V → C) (M ρ : ℝ) (x y : K → V) :=
  ρ + 2 * M * (if ¬ Function.Injective (bothRows (d ∘ x) (d ∘ y)) then 1 else 0)

theorem loss_bound {d : V → C} {ρ : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ ρ) (hd : Thin d ρ)
    (e : K ↪ I) :
    pairMean (fun x y => loss d M ρ (x ∘ e) (y ∘ e)) ≤
      (1 + 2 * M * (2 * (Fintype.card K : ℝ))^2) * ρ := by
  rw [block_mean]
  unfold loss pairMean
  simp only [mean_add,mean_const,mean_smul]
  have hh := mul_le_mul_of_nonneg_left (both_collisions (I := K) hp hd)
    (by positivity : 0 ≤ 2 * M)
  linarith only [hh]


end
end FerayNonpower.Joint
