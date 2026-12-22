import Conjectures.GrinshpanRadialInverse
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A single radial segment in Koebe coordinates

During a constant-control segment the normalized series W satisfies
W = D (1−λ(1−x)W)² for a fixed normalized series D. Since D has zero
constant term, each coefficient depends smoothly on x by triangular
recursion. Differentiating this identity gives the direct radial equation.
-/

namespace Grinshpan.Flow.Radial.Loewner
open PowerSeries Set Filter
open scoped Topology
noncomputable section

structure ImplicitFlow (D : PowerSeries ℂ) (l : ℂ) (W : ℝ → PowerSeries ℂ)
    (b c : ℝ) : Prop where
  zero : constantCoeff D = 0
  linear : coeff 1 D = 1
  equation : ∀ x ∈ Icc b c, W x = D * (1-C (l*((1-x:ℝ):ℂ))*W x)^2

namespace ImplicitFlow
variable {D : PowerSeries ℂ} {l : ℂ} {W : ℝ → PowerSeries ℂ} {b c x : ℝ}

theorem normalized (h : ImplicitFlow D l W b c) (hx : x ∈ Icc b c) :
    constantCoeff (W x) = 0 ∧ coeff 1 (W x) = 1 := by
  have hz : constantCoeff (W x) = 0 := by
    rw [h.equation x hx,map_mul,h.zero,zero_mul]
  refine ⟨hz,?_⟩
  rw [h.equation x hx,coeff_one_mul]
  simp [h.zero,h.linear,hz]

theorem smooth (h : ImplicitFlow D l W b c) (n : ℕ) :
    ContDiffOn ℝ 1 (fun x => coeff n (W x)) (Icc b c) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let U := fun x : ℝ => 1-C (l*((1-x:ℝ):ℂ))*W x
    have hu (j : ℕ) (hj : j < n) : ContDiffOn ℝ 1 (fun x => coeff j (U x)) (Icc b c) := by
      simp only [U,map_sub,coeff_C_mul]
      have hc : ContDiffOn ℝ 1 (fun x : ℝ => l*Complex.ofRealCLM (1-x)) (Icc b c) := by
        fun_prop
      exact contDiffOn_const.sub (hc.mul (ih j hj))
    suffices ContDiffOn ℝ 1 (fun x => coeff n (D * (U x)^2)) (Icc b c) from
      this.congr fun x hx => congrArg (coeff n) (h.equation x hx)
    simp only [sq,coeff_mul]
    apply ContDiffOn.sum
    intro p hp
    by_cases h₀ : p.1 = 0
    · simp only [h₀,coeff_zero_eq_constantCoeff_apply,h.zero,zero_mul]
      exact contDiffOn_const
    have he := Finset.mem_antidiagonal.mp hp
    apply contDiffOn_const.mul
    apply ContDiffOn.sum
    intro q hq
    have hf := Finset.mem_antidiagonal.mp hq
    exact (hu q.1 (by omega)).mul (hu q.2 (by omega))

private theorem product {F G : ℝ → PowerSeries ℂ} {A B : PowerSeries ℂ}
    (hf : ∀ n, HasDerivAt (fun t => coeff n (F t)) (coeff n A) x)
    (hg : ∀ n, HasDerivAt (fun t => coeff n (G t)) (coeff n B) x) (n : ℕ) :
    HasDerivAt (fun t => coeff n (F t * G t)) (coeff n (A*G x+F x*B)) x := by
  simp only [map_add,coeff_mul,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun ij _ => (hf ij.1).mul (hg ij.2))

theorem equation_deriv (h : ImplicitFlow D l W b c) (hx : x ∈ Ioo b c) :
    (1-C (-l*((1-x:ℝ):ℂ))*W x)*velocity W x = -(C (2*(-l))*W x^2) := by
  have hs : Icc b c ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  let A := fun y : ℝ => l*((1-y:ℝ):ℂ)
  let U := fun y => 1-C (A y)*W y
  let B := C l * W x - C (A x) * velocity W x
  have hw (n : ℕ) : HasDerivAt (fun y => coeff n (W y)) (coeff n (velocity W x)) x := by
    rw [velocity,coeff_mk]
    exact ((h.smooth n).differentiableOn (by decide) |>.differentiableAt hs).hasDerivAt
  have ha : HasDerivAt A (-l) x := by
    simpa [A] using (((hasDerivAt_id' x).const_sub 1).ofReal_comp.const_mul l)
  have hu (n : ℕ) : HasDerivAt (fun y => coeff n (U y)) (coeff n B) x := by
    simp only [U,B,map_sub,coeff_C_mul]
    simpa only [neg_mul,neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using!
      ((ha.mul (hw n)).const_sub (coeff n (1:PowerSeries ℂ)))
  have hd (n : ℕ) : HasDerivAt (fun _ : ℝ => coeff n D)
      (coeff n (0:PowerSeries ℂ)) x := by rw [map_zero]; exact hasDerivAt_const _ _
  have he : velocity W x = D * (B*U x + U x*B) := by
    ext n
    have hf := product hd (product hu hu) n
    simp only [zero_mul,zero_add] at hf
    apply (hw n).unique
    apply hf.congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    exact congrArg (coeff n) (by rw [h.equation y hy,sq])
  have hh : W x = D * U x ^ 2 := h.equation _ (Ioo_subset_Icc_self hx)
  rw [neg_mul,map_neg,neg_mul,sub_neg_eq_add,mul_neg,map_neg,map_mul C 2 l,map_ofNat,neg_mul,neg_neg]
  unfold B U A at he
  unfold U A at hh
  linear_combination (1-C (l*((1-x:ℝ):ℂ))*W x)*he -
    2*(C l * W x - C (l*((1-x:ℝ):ℂ)) * velocity W x)*hh

end ImplicitFlow
end
end Grinshpan.Flow.Radial.Loewner
