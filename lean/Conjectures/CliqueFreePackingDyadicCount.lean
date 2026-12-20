import Conjectures.CliqueFreePackingPruneEdges

/-!
# Counting levels after low-price deletion

Every retained edge has an endpoint with price between b/l⁴
and 2b. A given endpoint lies in at most 12 log l such intervals.
Thus directed edge mass after deletion is at most 48 log l
times the original edge budget.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I : Type} {H : SimpleGraph I} {w x y : I → ℝ} {l : ℝ}
    {t u : ℤ} {i : I}

def eligible (x : I → ℝ) (l : ℝ) (t : ℤ) (i : I) :=
  1/l^4*dyadic t ≤ x i ∧ x i < 2*dyadic t

private theorem width (hl : 32 ≤ l) (a : eligible x l t i) (b : eligible x l u i) :
    (u : ℝ) + 1 - (t : ℝ) ≤ 12*log l := by
  have hp : 0 < l := by linarith
  have h2 : 1/2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have ub : log 2 ≤ log l := log_le_log (by norm_num) (by linarith)
  have h := log_le_log (mul_pos (by positivity) (dyadic_pos u)) (b.1.trans a.2.le)
  rw [log_mul (by positivity) (dyadic_pos _).ne',log_div (by norm_num) (by positivity),
    log_one,log_pow,log_mul (by norm_num) (dyadic_pos _).ne',dyadic,dyadic,log_zpow,log_zpow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < log 2 by linarith)
  linarith only [h,ub,mul_le_mul_of_nonneg_left h2 (log_nonneg (by linarith : 1 ≤ l))]

theorem eligible_count (hl : 32 ≤ l) (x : I → ℝ) (i : I) (S : Finset ℤ) :
    ((S.filter fun t => eligible x l t i).card : ℝ) ≤ 12*log l := by
  let D := S.filter fun t => eligible x l t i
  by_cases ne : D.Nonempty
  · let a := D.min' ne
    let b := D.max' ne
    have ha : a ∈ D := min'_mem _ _
    have hb : b ∈ D := max'_mem _ _
    have ab : a ≤ b := min'_le _ _ hb
    have sub : D ⊆ Ico a (b+1) := fun t ht =>
      mem_Ico.mpr ⟨min'_le _ _ ht,Int.lt_add_one_iff.mpr (le_max' _ _ ht)⟩
    have cast : ((Ico a (b+1)).card : ℝ) = (b:ℝ)+1-(a:ℝ) := by
      rw [← Int.cast_natCast,Int.card_Ico_of_le a (b+1) (by omega)]
      push_cast
      rfl
    refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
    rw [cast]
    exact width hl (mem_filter.mp ha).2 (mem_filter.mp hb).2
  change (D.card : ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (log_nonneg (by linarith))

namespace Split

variable (s : Split H w x y t)

theorem clean_endpoint (l : ℝ) {i j : s.V} (e : (s.cleanGraph l).Adj i j) :
    eligible x l t (s.proj i) ∨ eligible x l t (s.proj j) := by
  rcases (s.edge.map i j e.1).2.2.2.2 with a|a
  · exact .inl ⟨le_of_not_gt e.2.1,a⟩
  exact .inr ⟨le_of_not_gt e.2.2,a⟩

theorem clean_edges (hw : ∀ i, 0 < w i) (l : ℝ) :
    dyadic t*edgeTotal (s.clean l).G (s.clean l).q ≤
      2*(s.clean l).credit (eligible x l t) := by
  let a (i j : s.V) := if eligible x l t (s.proj i) then dyadic t*s.q i*s.q j else 0
  have e : (s.clean l).credit (eligible x l t) = arcs (s.cleanGraph l) a :=
    (s.clean l).credit_eq _
  rw [e,two_mul]
  conv_rhs => rhs; rw [← arcs_flip _ a]
  change dyadic t*edgeTotal (s.cleanGraph l) s.q ≤ _
  simp only [edgeTotal,arcs,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have n (u v : s.V) : 0 ≤ a u v := by
    unfold a
    split
    · exact mul_nonneg (mul_nonneg (dyadic_pos _).le (s.q_pos hw _).le) (s.q_pos hw _).le
    exact le_rfl
  rcases s.clean_endpoint l (adjacent.mp hj) with hi|hj'
  · have h : a i j = dyadic t*s.q i*s.q j := ite_eq_left hi
    linarith only [h,n j i]
  have h : a j i = dyadic t*s.q j*s.q i := ite_eq_left hj'
  linarith only [h,n i j]

end Split

variable [Fintype I]

def Family.clean (F : Family H w x y) (l : ℝ) : Family H w x y :=
  fun t => (F t).clean l

theorem Family.clean_edges (F : Family H w x y) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (hl : 32 ≤ l) :
    (∑ t ∈ levels w x y, dyadic t*edgeTotal (F.clean l t).G (F.clean l t).q) ≤
      48*log l*edgeMass H w x := by
  have h := sum_le_sum (s:=levels w x y) fun t _ => (F t).clean_edges hw l
  rw [← mul_sum] at h
  have e := (F.clean l).credits hw hx (eligible x l) (fun i => eligible_count hl x i _)
  refine h.trans ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_))
  ring

end Dual

end
end CliqueFreePacking.Drift
