import Conjectures.ErdosFaudreeOrdmanPurchase
import Conjectures.ErdosFaudreeOrdmanNine

/-! For every positive error there is a finite nonnegative combination
of admissible profiles with exact edge totals. This is the fractional
profile step, before passing to partitions of finite graphs. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {x : I → ℝ}

private theorem cost_continuous : Continuous (cost (I:=I)) := by
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))

omit [Fintype I] in
private theorem pad {S : C → Finset I} {M : I → I → ℝ} {s t : ℝ}
    (h : Buys S M s) (hle : s ≤ t) : Buys S M t := by
  simpa only [add_zero,add_sub_cancel] using h.add (Buys.free (sub_nonneg.mpr hle))

theorem exact_budget (hx : ∀ i, 0 < x i) (sx : ∑ i, x i = 1) {F : ℝ} (hp : 0 < F)
    (bound : ∀ Y, Dual S Y → bilinear x Y x / 2 ≤ F)
    {ε : ℝ} (he : 0 < ε) : Buys S (demand S x) (F + ε) := by
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hd'' : δ ≤ ε := min_le_left _ _
  let β := (1-δ)*F
  have hb : 0 ≤ β := mul_nonneg (by linarith) hp.le
  let D := demand S x
  let P := F⁻¹ • D
  let R (M : I → I → ℝ) := D - β • M
  have cont : Continuous R := continuous_const.sub (continuous_id.const_smul β)
  have eq : R P = δ • D := by
    unfold R P β
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,sub_smul,one_smul,sub_sub_cancel]
  have small : cost (R P) < ε := by
    have hc : cost (δ • D) = δ * cost D := by
      simp only [cost,Pi.smul_apply,smul_eq_mul,← mul_sum]
      ring
    rw [eq,hc]
    have := mul_le_mul_of_nonneg_left (cost_le S hx sx) hd.le
    change δ * cost D ≤ _ at this
    linarith
  have low : ∀ᶠ M in 𝓝 P, ∀ i j, meet S i j → 0 < R M i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : meet S i j
    · have pos : 0 < R P i j := by
        rw [eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
        unfold D
        rw [demand_apply,ite_eq_left hij]
        exact mul_pos hd (mul_pos (hx i) (hx j))
      have hc : Continuous (fun M => R M i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp cont)
      exact (hc.continuousAt.eventually (lt_mem_nhds pos)).mono fun M h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have goal : ∀ᶠ M in 𝓝 P, cost (R M) < ε :=
    (cost_continuous.comp cont).continuousAt.eventually (gt_mem_nhds small)
  have frequent : ∃ᶠ M in 𝓝 P, Buys S M 1 :=
    mem_closure_iff_frequently.mp (closed_budget S x hp bound)
  obtain ⟨M,hM,hpos,cheap⟩ := (frequent.and_eventually (low.and goal)).exists
  have fixed : symmetrize S (R M) = R M := by
    unfold R D
    rw [map_sub,map_smul,demand_fixed,hM.fixed]
  have hn (i j : I) : 0 ≤ R M i j := by
    by_cases hij : meet S i j
    · exact (hpos i j hij).le
    · rw [← fixed,symmetrize_apply,ite_eq_right hij]
  have extra := fill S hn
  rw [fixed] at extra
  have paid := (hM.scale hb).add extra
  rw [show β • M + R M = D from add_sub_cancel _ _,mul_one] at paid
  exact pad paid (add_le_add (mul_le_of_le_one_left hp.le (sub_le_self _ hd.le)) cheap.le)

variable [Fintype C]

theorem profile_bound (S : C → Finset I) (hx : ∀ i, 0 < x i)
    (sx : ∑ i, x i = 1) {ε : ℝ} (he : 0 < ε) :
    Buys S (demand S x) (1/8 + (Fintype.card C:ℝ)/270 + ε) :=
  exact_budget hx sx (by positivity) (fun _ h => h.objective hx sx) he

theorem nine (S : C → Finset I) (hq : 9 ≤ Fintype.card C) (hx : ∀ i, 0 < x i)
    (sx : ∑ i, x i = 1) : ∃ t < (Fintype.card C:ℝ)/56, Buys S (demand S x) t := by
  let q : ℝ := Fintype.card C
  have hq' : 9 ≤ q := by unfold q; exact_mod_cast hq
  let ε := (q/56 - (1/8+q/270))/2
  have he : 0 < ε := by unfold ε; linarith
  exact ⟨1/8+q/270+ε,by change _ < q/56; unfold ε; linarith,profile_bound S hx sx he⟩

end
end ErdosFaudreeOrdmanRectangle.Profiles
