import Conjectures.GrinshpanRootFlow

/-!
# Classical coefficient estimates for the logarithmic flow

Approximation by direct radial chains gives a uniform inverse coefficient
bound. Inverting again gives a uniform bound for each direct coefficient,
without needing the sharp constant in advance. The two energy estimates
can therefore be used at every terminal time.
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries MeasureTheory Filter Generating Radial
open scoped Topology
noncomputable section

variable {f : ℝ → Series} {x t : ℝ}

private theorem reverse_reverse {F : Series} (h₀ : constantCoeff F = 0) (h₁ : coeff 1 F = 1) :
    rev (rev F) = F := by
  have h := rev_linear h₀ h₁
  conv_lhs => rw [rev,dite_eq_left h]
  change reversion (rev F) h = F
  symm
  apply (initial_inverse_iff (rev_const _) h).mp
  intro n
  rw [initial_subst (rev_const _),rev_right h₀ h₁]

/-- The required bounds may depend on the coefficient index. -/
theorem uniform (hf : LocallyAC f) (ha : ∀ t ≤ 0, ∃ G d, Approximates G d (f t)) :
    SeriesAC f := by
  intro n
  refine ⟨hf n,?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose! B hB using ih
    refine ⟨‖coeff n (X:Series)‖ +
      ∑ i ∈ range n, B i * coeff n (positiveInverse^i),fun t ht => ?_⟩
    obtain ⟨_,_,h⟩ := ha t ht
    obtain ⟨h₀,h₁⟩ := h.normalized
    have he := rev_coeff (rev_const _) (rev_linear h₀ h₁) n
    rw [reverse_reverse h₀ h₁] at he
    rw [← he]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le_of_le _ fun i hi => ?_))
    rw [norm_mul]
    have hb := hB i (mem_range.mp hi) t ht
    exact mul_le_mul hb (h.major.pow _ _) (norm_nonneg _) ((norm_nonneg _).trans hb)

private theorem shift_ac {u : ℝ → ℂ} (h : BoundedAC u) (ht : t ≤ 0) :
    BoundedAC (fun x => u (x+t)) := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨fun x hx => ?_,B,fun y hy => hB (y+t) (add_nonpos hy ht)⟩
  have hac := (absolutelyContinuousOnInterval_iff _ _ _).mp (h.ac (x+t) (add_nonpos hx ht))
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := hac ε hε
  refine ⟨δ,hδ,?_⟩
  rintro ⟨n,I⟩ hI hdist
  let J : ℕ → ℝ × ℝ := fun i => ((I i).1+t,(I i).2+t)
  apply hc (n,J)
  · have hm {y : ℝ} (hy : y ∈ Set.uIcc x 0) : y+t ∈ Set.uIcc (x+t) 0 := by
      rw [Set.uIcc_of_le hx] at hy
      rw [Set.uIcc_of_le (add_nonpos hx ht)]
      exact ⟨add_le_add_left hy.1 _,add_nonpos hy.2 ht⟩
    refine ⟨fun i hi => ⟨hm (hI.1 i hi).1,hm (hI.1 i hi).2⟩,?_⟩
    have hs (i : ℕ) {y : ℝ} (hy : y ∈ Set.uIoc (J i).1 (J i).2) :
        y-t ∈ Set.uIoc (I i).1 (I i).2 := by
      simp only [J,Set.mem_uIoc] at hy ⊢
      rcases hy with ⟨hl,hu⟩|⟨hl,hu⟩
      · exact Or.inl ⟨by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
    intro i hi j hj hne
    exact Set.disjoint_left.mpr fun _ hy hz =>
      Set.disjoint_left.mp (hI.2 hi hj hne) (hs i hy) (hs j hz)
  · simpa only [J,dist_add_right] using hdist

private theorem shift_derivative {u : ℝ → ℂ} {z : ℂ} (h : HasDerivAt u z (x+t)) :
    HasDerivAt (fun y => u (y+t)) z x := by
  simpa only [Function.comp_def,one_smul] using
    h.scomp x ((hasDerivAt_id' x).add_const t)

structure DirectFlow (f : ℝ → Series) : Prop where
  ac : LocallyAC f
  approx : ∀ t ≤ 0, ∃ G d, Approximates G d (f t)
  pde : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t

theorem DirectFlow.normalized (h : DirectFlow f) (ht : t ≤ 0) :
    constantCoeff (f t) = 0 ∧ coeff 1 (f t) = 1 := by
  obtain ⟨_,_,hh⟩ := h.approx t ht
  exact hh.normalized

private theorem DirectFlow.steps (h : DirectFlow f) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l,
      (∃ z, Recurrence (logCoeff (f t)) z l ∧ ∀ j,
        HasDerivAt (fun x => logCoeff (f x) j) (((j:ℝ)+1) • z j) t) ∧
      (∃ z, Reciprocal (inverseCoeff (f t)) z l ∧ ∀ j,
        HasDerivAt (fun x => inverseCoeff (f x) j) (z j) t) := by
  have hf := uniform h.ac h.approx
  have reg {g : ℝ → Series} (hg : SeriesAC g) : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → Regular g t :=
    LocallyAC.regular (fun j => (hg j).ac)
  have hn : ∀ᵐ x ∂volume, x ≠ (0:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [h.pde,reg (root_ac hf),reg (reciprocal_ac hf),reg (logarithm_ac hf),hn]
    with t he hc hr hl hn ht
  obtain ⟨l,hu,hp⟩ := he ht
  refine ⟨l,root_equations (hc ht) (hr ht) (hl ht) ?_ hu hp⟩
  filter_upwards [Iio_mem_nhds (lt_of_le_of_ne ht hn)] with x hx
  exact h.normalized hx.le

theorem DirectFlow.estimates (h : DirectFlow f) (ht : t ≤ 0) :
    Root.Hyp (root (f t)) (tail (f t)) (coeff 2 (f t) / 2) := by
  have hf := uniform h.ac h.approx
  have hs := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h.steps
  obtain ⟨h₀,h₁⟩ := h.normalized ht
  have hm (n : ℕ) : 0 ≤ balance (logCoeff (f t)) n := by
    have hb (j : ℕ) := shift_ac (logarithm_ac hf (j+1)) ht
    have : 0 ≤ balance (logCoeff (f (0+t))) n := by
      apply milin (R := fun x => logCoeff (f (x+t))) hb _ n
      filter_upwards [hs] with x hx hx0
      obtain ⟨l,⟨z,hz,hd⟩,_⟩ := hx (add_nonpos hx0 ht)
      exact ⟨z,l,hz,fun j => shift_derivative (hd j)⟩
    simpa only [zero_add] using this
  obtain ⟨hp,hd⟩ := robertson (root_zero _) (logarithmic h₀ h₁) hm
  refine ⟨root_zero _,hp,hd,?_,?_⟩
  · rw [expand_reciprocal h₀ h₁,reciprocal_mul h₀ h₁]
  have ha : Root.Area (-(inverseCoeff (f (0+t)) 0)) (tail (f (0+t))) := by
    apply area (U := fun x => inverseCoeff (f (x+t)))
      (fun j => shift_ac (reciprocal_ac hf (j+1)) ht)
    filter_upwards [hs] with x hx hx0
    obtain ⟨l,_,z,hz,hd⟩ := hx (add_nonpos hx0 ht)
    exact ⟨z,l,hz,fun j => shift_derivative (hd j)⟩
  simpa only [zero_add,reciprocal_one h₀ h₁,neg_div,neg_neg] using ha

theorem DirectFlow.logFlow (h : DirectFlow f) : LogFlow f :=
  h.ac.flow h.approx (fun _ ht => ⟨_,_,root_sq (h.normalized ht).2,h.estimates ht⟩) h.pde

theorem DirectFlow.polynomial {P n : ℕ} (h : DirectFlow f)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (f 0))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (f 0))‖ :=
  Weinstein.terminal_polynomial h.ac h.approx h.logFlow.root h.pde ho q hq hn

end
end Grinshpan.Flow.Milin
