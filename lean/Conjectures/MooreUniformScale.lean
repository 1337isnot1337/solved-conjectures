import Conjectures.MooreUniformTerms
import Conjectures.MooreSeriesResult
import Conjectures.MooreLatticeResult
import Conjectures.MooreLimitMain

/-! With rational limiting weights, a nonzero second correction in
their weighted trace rules out the limiting factor distribution. -/

namespace MooreGap.Uniform
open Filter Real Topology Roots Series
noncomputable section

theorem correction {d : ℕ → ℕ} {r : ℕ → ℝ} {R : ℕ → Multiset ℝ}
    (grow : Tendsto d atTop atTop) (nn : ∀ n, 0 ≤ r n)
    (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε)
    (bound : ∀ n, ∀ x ∈ R n, |F ((d n:ℝ)-1) 5 x| ≤ r n)
    (size : ∀ᶠ n in atTop, (d n - 1)^(5-1) ≤ (R n).card)
    (tr : ∀ᶠ n in atTop, ∀ j < 5, ((R n).map (P ((d n:ℝ)-1) j)).sum +
      P ((d n:ℝ)-1) j (d n) = (((R n).card:ℝ)+1)*(if Even j then 1 else 0))
    (split : ∀ n, ∃ A : Multiset (Finset ℝ), (∀ S ∈ A, Factor.Valid S) ∧
      R n = (A.map Finset.val).sum) : False := by
  obtain ⟨C,b,hC,all⟩ := Limit.assignment (by decide : 4 ≤ 5) grow nn gap bound
  obtain ⟨K,_,expansion⟩ := Series.series
  choose T valid eq using split
  let t := fun n => Limit.scale (d n)
  have large : Tendsto t atTop atTop := sqrt_growth grow
  have prop := proportions large (all.mono fun _ h => h.1)
    (moments (by decide : 4 ≤ 5) grow size tr)
  have zero : Tendsto (fun n => K / t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have sub : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  suffices hc : weight ∈ Submodule.span ℝ ((fun v : Fin 5 → ℚ => fun i => (v i:ℝ)) ''
      {v | Lattice.Good (u : Filter ℕ) t (fun n => center (t n)) v}) by
    have bad : (5/324:ℝ) = 0 := by
      refine Lattice.obstruction (b:=-(∑ i : Fin 5,weight i * weight i))
        (large.mono_left sub) (fun _ h => h) rational hc ?_
      exact Eventually.of_forall fun n => by rw [sum_center _ _ weight_rev,weighted_B]
    norm_num at bad
  refine membership (u:=u) (T:=T) (L:=fun n => log (t n)) (ones _ _) (zero.mono_left sub)
    ((Limit.log_small hC nn grow gap).mono_left sub) (fun i => (prop i).mono_left sub) ?_
  apply Filter.Eventually.filter_mono sub
  filter_upwards [all,large.eventually expansion,grow.eventually_ge_atTop 2,
    large.eventually_gt_atTop 0,gap (1/2) (by norm_num)] with n h he hn pos le
  refine ⟨eq n,fun S hs => ?_⟩
  have incl (x : ℝ) (hx : x ∈ S) : x ∈ R n := by
    rw [eq n]
    exact Limit.mem_roots _ S hs x hx
  refine ⟨valid n S hs,h.2.2 S incl,?_⟩
  intro x hx
  have sq : t n ^ 2 = (d n:ℝ)-1 := Limit.scale_sq (by omega)
  have big : (2:ℝ) ≤ d n := by exact_mod_cast hn
  rw [← sqrt_eq_rpow] at le
  have sm : r n ≤ 2*t n := le.trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have e := he (b n x) x (by rw [sq];exact (bound n x (incl x hx)).trans sm) (h.1 x (incl x hx))
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg (t n))).trans (by
    apply le_of_eq
    field_simp)

end
end MooreGap.Uniform
