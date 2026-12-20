import Conjectures.CliqueFreePackingDyadicCount

/-!
# Reduction to splitting a single graph

Combining the two deletion bounds with the splitting estimate
for a graph with large common neighborhoods gives the reduction
used by the descent. Isolated vertices may be left in place,
as they contribute no triangles.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} [Fintype I] {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B}
    {C X l Λ : ℝ} {r : ℕ} {t : ℤ}

def Splitting (r : ℕ) (C X Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ), LevelData H part w x y r Λ →
    ∀ (t : ℤ) (s : Split H w x y t) (l : ℝ), X ≤ l → l ≤ log (8*Λ) → s.size l →
      Thick s.G s.q (1/l) →
      ∃ s' : Split H w x y t, s'.size (√l) ∧ (1-loss C l)*s.mass ≤ s'.mass

def penalty (r : ℕ) := 12*(2*Sparse.factor r+1) + 288

theorem penalty_pos (r : ℕ) : 0 < penalty r := by
  unfold penalty
  have := Sparse.factor_pos r
  positivity

private theorem penalty_le (r : ℕ) (hl : 32 ≤ l) :
    12*deletionFee r l + 288*log l/l ≤ loss (penalty r) l := by
  have hp : 0 < l := by linarith
  have hl' : 1 ≤ log l := by
    have e := log_le_log (show (0:ℝ) < 2*2 by norm_num) (show 2*2 ≤ l by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at e
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have a : √l ≤ l := sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have b : 1/l^2 ≤ log l/√l := div_le_div₀ (zero_le_one.trans hl') hl' (sqrt_pos.mpr hp) (by nlinarith)
  have c : log l/l ≤ log l/√l :=
    div_le_div_of_nonneg_left (by linarith) (sqrt_pos.mpr hp) a
  have f := Sparse.factor_pos r
  rw [loss,penalty,deletionFee]
  have d := mul_le_mul_of_nonneg_left b (show 0 ≤ 12*(2*Sparse.factor r+1) by positivity)
  simp only [div_eq_mul_inv] at d c ⊢
  linarith only [c,d]

private theorem compose {T T' S M δ : ℝ} (p : 0 ≤ δ) (old : T ≤ T'+M) (cost : 0 ≤ M)
    (ht : 0 ≤ T) (hs : 0 ≤ S) (step : (1-δ)*T' ≤ S) : (1-δ)*T ≤ S+M := by
  by_cases small : 0 ≤ 1-δ
  · linarith only [mul_le_mul_of_nonneg_left old small,mul_nonneg p cost,step]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge small) ht).trans (add_nonneg hs cost)

variable [Fintype B] [DecidableEq I] [DecidableEq B]

theorem Splitting.one (split : Splitting r C X Λ) (data : LevelData H part w x y r Λ)
    (hc : 0 ≤ C) (s : Split H w x y t) (hl : 32 ≤ l) (hx : X ≤ l)
    (hl' : l ≤ log (8*Λ)) (cap : s.size l) :
    ∃ s' : Split H w x y t, s'.size (√l) ∧
      (1-loss C l)*s.mass ≤ s'.mass + (6*deletionFee r l*s.credit (middle x t) +
        6*(1/l)*(dyadic t*edgeTotal (s.clean l).G (s.clean l).q)) := by
  have hp : 0 < l := by linarith
  have hw := fun i => (data.weight i).1
  let z := s.clean l
  have size : z.size l := s.restrict_size hw cap (s.clean_le l)
  obtain ⟨K,sub,thick,pay⟩ := prune_edges z.G (z.q_pos hw) (by positivity : 0 ≤ 1/l)
  obtain ⟨s',cap',h⟩ := split H part w x y data t (z.restrict sub) l hx hl'
    (z.restrict_size hw size sub) thick
  have lower : z.mass ≤ (z.restrict sub).mass + 6*(1/l)*(dyadic t*edgeTotal z.G z.q) := by
    change dyadic t*triangleTotal z.G z.q ≤ dyadic t*triangleTotal K z.q + _
    linarith only [mul_le_mul_of_nonneg_left pay (dyadic_pos t).le]
  have bound := s.clean_loss data hl hl' cap
  change s.mass ≤ z.mass + _ at bound
  refine ⟨s',cap',compose (loss_nonneg hc (by linarith)) ?_ ?_ (s.mass_nonneg hw)
    (s'.mass_nonneg hw) h⟩
  · change s.mass ≤ (z.restrict sub).mass + (_ + 6*(1/l)*(dyadic t*edgeTotal z.G z.q))
    linarith only [bound,lower]
  have n : 0 ≤ s.credit (middle x t) := by
    refine mul_nonneg (dyadic_pos _).le (sum_nonneg fun i _ => ?_)
    split
    · exact mul_nonneg (s.q_pos hw i).le (s.degree_nonneg hw i)
    exact le_rfl
  have f := Sparse.factor_pos r
  have e := edgeTotal_nonneg (s.clean l).G ((s.clean l).q_pos hw)
  have b := dyadic_pos t
  unfold deletionFee
  positivity

theorem Splitting.reduction (split : Splitting r C X Λ) (hc : 0 ≤ C) :
    Reduction r (C + penalty r) (max 32 X) Λ := by
  intro I B _ _ _ _ H part w x y data F l hl hl' cap
  obtain ⟨h32,hx⟩ := max_le_iff.mp hl
  have hp : 0 < l := by linarith
  have hw := fun i => (data.weight i).1
  have all (t : ℤ) : ∃ s : Split H w x y t, t ∈ levels w x y →
      s.size (√l) ∧ (1-loss C l)*(F t).mass ≤ s.mass +
        (6*deletionFee r l*(F t).credit (middle x t) +
          6*(1/l)*(dyadic t*edgeTotal (F.clean l t).G (F.clean l t).q)) := by
    by_cases h : t ∈ levels w x y
    · obtain ⟨s,a,b⟩ := split.one data hc (F t) h32 hx hl' (cap t h)
      exact ⟨s,fun _ => ⟨a,b⟩⟩
    exact ⟨F t,fun ht => (h ht).elim⟩
  choose F' pay using all
  refine ⟨F',fun t ht => (pay t ht).1,?_⟩
  have h := sum_le_sum (s:=levels w x y) fun t ht => (pay t ht).2
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have fee : 0 ≤ 6*deletionFee r l := by
    have := Sparse.factor_pos r
    unfold deletionFee
    positivity
  have m := mul_le_mul_of_nonneg_left (F.middle_cost hw data.price) fee
  have e := mul_le_mul_of_nonneg_left (F.clean_edges hw data.price h32)
    (show 0 ≤ 6*(1/l) by positivity)
  have nn := edgeMass_nonneg H hw data.price
  have cost := mul_le_mul_of_nonneg_right (penalty_le r h32) nn
  have p := mul_nonneg (loss_nonneg (penalty_pos r).le (show 1 ≤ l by linarith))
    (F.total_nonneg hw)
  have c := mul_nonneg (loss_nonneg hc (show 1 ≤ l by linarith)) nn
  rw [show loss (C + penalty r) l = loss C l + loss (penalty r) l by unfold loss; ring]
  unfold Family.total at p ⊢
  simp only [div_eq_mul_inv] at h e cost ⊢
  linarith only [h,m,e,cost,p,c]

theorem packing_of_splitting (hc : 0 ≤ C)
    (split : ∀ᶠ Λ : ℝ in atTop, Splitting r C X Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in atTop, Packing (r+2) c d :=
  packing_of_reduction (X:=max 32 X) (add_nonneg hc (penalty_pos r).le)
    (split.mono fun _ h => h.reduction hc)

end Dual

end
end CliqueFreePacking.Drift
