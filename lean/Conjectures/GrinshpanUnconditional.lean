import Conjectures.GrinshpanTerminalBound
import Conjectures.GrinshpanVandermonde

/-!
# Grinshpan's coefficient theorem

For a normalized univalent f, shrink the source by r < 1 and choose c > 0
small enough that g(z) = c f(rz) maps the unit disk into itself. The
normalized terminal function K(g)/(cr) is approximable by formal direct
chains. Letting r tend to one and c tend to zero recovers f.

This proves the coefficientwise radial approximation needed by the
analytic inequality. It does not require a representation theorem for
continuously driven slits.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set PowerSeries Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} {a c ε : ℝ} {P n k r : ℕ}

private def shrink (f : ℂ → ℂ) (a c : ℝ) (z : ℂ) := (c:ℂ)*f ((a:ℂ)*z)

private theorem small (h : DiskMap f 1) (ha : a ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ c ∈ Ioc (0:ℝ) ε, MapsTo (shrink f a c) (ball 0 1) (ball 0 1) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) a).exists_bound_of_continuousOn
    (h.hol.continuousOn.mono (closedBall_subset_ball ha.2))
  let c := min ε (1/(|M|+1))
  have hc : 0 < c := lt_min hε (by positivity)
  refine ⟨c,⟨hc,min_le_left _ _⟩,?_⟩
  intro z hz
  have hz' : (a:ℂ)*z ∈ closedBall (0:ℂ) a := by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1.le]
    exact mul_le_of_le_one_right ha.1.le (mem_ball_zero_iff.mp hz).le
  rw [mem_ball_zero_iff,shrink,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  have hb := (le_div_iff₀ (by positivity : 0 < |M|+1)).mp
    (show c ≤ 1/(|M|+1) from min_le_right _ _)
  exact (mul_lt_mul_of_pos_left ((hM _ hz').trans_lt (by linarith [le_abs_self M] :
    M < |M|+1)) hc).trans_le hb

private theorem shrunk (h : DiskMap f 1) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hc : 0 < c)
    (hm : MapsTo (shrink f a c) (ball 0 1) (ball 0 1)) :
    DifferentiableOn ℂ (terminal (shrink f a c) (c*a) 1) (ball 0 1) ∧
      Approximable (terminal (shrink f a c) (c*a) 1) := by
  have hR : 1 < 1/a := (lt_div_iff₀ ha.1).mpr (by simpa using ha.2)
  have hu : MapsTo (fun z => (a:ℂ)*z) (ball 0 (1/a)) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1.le]
    exact (lt_div_iff₀' ha.1).mp (mem_ball_zero_iff.mp hz)
  have hg : DiskMap (shrink f a c) (1/a) := by
    refine ⟨(h.hol.comp (by fun_prop) hu).const_mul (c:ℂ),?_⟩
    intro z hz w hw he
    have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hn' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.1.ne'
    exact mul_left_cancel₀ hn' (h.inj (hu hz) (hu hw) (mul_left_cancel₀ hn he))
  have hd : deriv (shrink f a c) 0 = ((c*a:ℝ):ℂ) := by
    have hh := (h.hol.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasDerivAt
    have ht := hh.comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).const_mul (a:ℂ)) (by simp)
    simpa only [h₁,mul_one,one_mul,Complex.ofReal_mul,shrink] using!
      (ht.const_mul (c:ℂ)).deriv
  refine ⟨?_,hg.terminal_approximation hR hm (by simp [shrink,h₀]) hd (mul_pos hc ha.1)⟩
  unfold terminal
  simpa only [one_mul,mul_one,Function.comp_def] using!
    (koebeMap_holomorphic.comp (hg.hol.mono (ball_subset_ball hR.le)) hm).div_const
      ((c*a:ℝ):ℂ)

private theorem recover (h : DiskMap f 1) {A B : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 1)) (hb : Tendsto B atTop (𝓝 0)) (hp : ∀ i, 0 < B i) :
    TendstoLocallyUniformlyOn (fun i => terminal (shrink f (A i) (B i)) (B i*A i) 1)
      f atTop (ball 0 1) := by
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hu : Tendsto (fun p : ℕ × ℂ => (A p.1:ℂ)) l (𝓝 1) := by
    simpa using! (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).comp
      (tendsto_fst (g:=𝓝 z))
  have hv : Tendsto (fun p : ℕ × ℂ => (B p.1:ℂ)) l (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.continuousAt.tendsto.comp hb).comp
      (tendsto_fst (g:=𝓝 z))
  have hw : Tendsto (fun p : ℕ × ℂ => (A p.1:ℂ)*p.2) l (𝓝 z) := by
    simpa using hu.mul (tendsto_snd (f:=(atTop : Filter ℕ)) (g:=𝓝 z))
  have hc := (h.hol.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto
  have ht := hc.comp hw
  have hq := ht.div (hu.mul (((hv.mul ht).const_sub 1).pow 2)) (by simp)
  simp only [zero_mul,sub_zero,one_pow,mul_one,div_one] at hq
  have he : Tendsto
      (fun p : ℕ × ℂ => terminal (shrink f (A p.1) (B p.1)) (B p.1*A p.1) 1 p.2)
      l (𝓝 (f z)) := by
    apply hq.congr'
    filter_upwards with p
    have hn : (B p.1:ℂ) ≠ 0 := by exact_mod_cast (hp p.1).ne'
    simp only [Function.comp_apply,Pi.div_apply,terminal,shrink,
      koebeMap,one_mul,mul_one,Complex.ofReal_mul,div_eq_mul_inv,mul_inv_rev]
    field_simp
  exact ((hc.comp (tendsto_snd (f:=(atTop : Filter ℕ)))).prodMk_nhds he).mono_right
    (nhds_le_uniformity _)

/-- Normalized univalent maps are coefficientwise limits of direct chains. -/
theorem approximable (h : DiskMap f 1) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 1) :
    Approximable f := by
  let η := fun i : ℕ => 1/((i:ℝ)+1)
  let A := fun i => 1-η i/2
  have hη (i : ℕ) : 0 < η i := by unfold η; positivity
  have ha (i : ℕ) : A i ∈ Ioo (0:ℝ) 1 := by
    have hn : η i ≤ 1 := by
      rw [show η i = 1/((i:ℝ)+1) from rfl,div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold A
    constructor <;> linarith [hη i]
  choose B hb hm using fun i => small h (ha i) (hη i)
  have hlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto A atTop (𝓝 1) := by simpa [A] using (hlim.div_const 2).const_sub 1
  have hB : Tendsto B atTop (𝓝 0) := squeeze_zero (fun i => (hb i).1.le) (fun i => (hb i).2) hlim
  have hs (i : ℕ) := shrunk h h₀ h₁ (ha i) (hb i).1 (hm i)
  exact Approximable.limit h.hol (fun i => (hs i).1)
    (recover h hA hB (fun i => (hb i).1)) (fun i => (hs i).2)

/-- Radial density after subtracting the center value and dividing by
the first derivative of an arbitrary univalent disk map. -/
theorem radialDensity : RadialDensity := by
  intro g hg hi
  have hv := (DiskMap.mk hg hi).regular (mem_ball_self zero_lt_one)
  have hf : DiskMap (normalize g) 1 := by
    refine ⟨(hg.sub (differentiableOn_const _)).div_const _,?_⟩
    intro x hx y hy he
    exact hi hx hy (sub_left_inj.mp ((div_left_inj' hv).mp he))
  apply approximable hf
  · simp [normalize]
  unfold normalize
  rw [deriv_div_const,deriv_sub_const,div_self hv]

/-- The sharp polynomial composition bound on the full univalent class. -/
theorem grinshpan (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : Set.InjOn f (ball 0 1))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (f z)) 0 / n.factorial‖ ≤
      ∑ j ∈ Finset.Icc 1 P, weight n P j * ‖iteratedDeriv j (fun z => q.eval (f z)) 0 /
        j.factorial‖ := analytic_polynomial radialDensity hf hi q hq hn

theorem determinant (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : Set.InjOn f (ball 0 1))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 1) (hk : 0 < k) (hn : k+r < n) :
    ‖(responseMatrix (taylor f) k r n).det‖ ≤ weight n (k+r) k := by
  have h₀ : constantCoeff (taylor f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [taylor_coeff,hf₀]
  have h₁ : coeff 1 (taylor f) = 1 := by simp [taylor_coeff,hf₁]
  have he (i : ℕ) (hi : i ≤ k+r) :
      coeff i (initial (taylor f) ((rev (taylor f))^k) (k+r)) = if i = k then 1 else 0 := by
    rw [initial_low h₀ hi,initial_subst h₀,subst_pow (HasSubst.of_constantCoeff_zero' h₀),
      rev_left h₀ h₁,coeff_X_pow]
  rw [det_response h₀ h₁ (rev_const _) (rev_linear h₀ h₁) he]
  obtain ⟨_,_,ha⟩ := approximable ⟨hf,hi⟩ hf₀ hf₁
  let q := trunc (k+r+1) ((rev (taylor f))^k)
  have hq : q.natDegree ≤ k+r := Nat.le_of_lt_succ (natDegree_trunc_lt _ _)
  have hb := ha.bound q hq hn
  unfold q at hb
  rw [poly] at hb
  have hu : k ∈ Finset.Icc 1 (k+r) := Finset.mem_Icc.mpr ⟨hk,by omega⟩
  rw [Finset.sum_eq_single_of_mem k hu] at hb
  · rw [he k (by omega),ite_eq_left rfl,norm_one,mul_one] at hb
    exact hb
  intro i hi' hi
  rw [he i (Finset.mem_Icc.mp hi').2,ite_eq_right hi,norm_zero,mul_zero]

theorem several_variables (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : Set.InjOn f (ball 0 1))
    (hf₀ : f 0 = 0) (hf₁ : deriv f 0 = 1) (hk : 0 < k) (hn : k+r < n) :
    ‖MvPowerSeries.coeff (exponents k r n) (alternant (taylor f) k r)‖ ≤ weight n (k+r) k := by
  rw [alternant_norm]
  exact determinant hf hi hf₀ hf₁ hk hn

end
end Grinshpan.Flow.Radial.Loewner
