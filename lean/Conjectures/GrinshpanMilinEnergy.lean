import Conjectures.GrinshpanLebedevMilin
import Conjectures.GrinshpanWeinsteinPositive

/-!
# The weighted logarithmic coefficient inequality

Use the previously constructed b = 0 weights with p = 1.
The normalized logarithmic equation has no source term after
the first index. This gives an exact telescoping identity.
-/

namespace Grinshpan.Flow.Milin
open Finset Generating MeasureTheory Filter
open scoped Topology
noncomputable section

theorem ac_sum {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ) {x : ℝ}
    (h : ∀ j ∈ s, AbsolutelyContinuousOnInterval (u j) x 0) :
    AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, u j t) x 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem nonnegative {F : ℝ → ℝ}
    (hac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval F x 0)
    (hi : Tendsto F atBot (𝓝 0))
    (hd : ∀ᵐ x ∂volume, x ≤ (0:ℝ) → 0 ≤ deriv F x) : 0 ≤ F 0 := by
  refine le_of_tendsto hi ((eventually_le_atBot (0:ℝ)).mono fun x hx => ?_)
  rw [← sub_nonneg,← (hac x hx).integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hx
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hd] with t ht hx'
  exact ht hx'.2

private def d (j : ℕ) : ℝ := (j:ℝ)+1

def Recurrence (r z : ℕ → ℂ) (l : ℂ) :=
  ‖l‖ = 1 ∧ r 0 + z 0 = l ∧ ∀ j, r (j+1) + z (j+1) = l * (r j - z j)

private theorem local_identity {D : ℝ} (hd : 0 < D) (u z : ℂ) (A B : ℝ) :
    D⁻¹ * ((D*A-D*B)*deficit u + (A+B)*rate D u z) =
      (A * deficit (u+z) - B * deficit (u-z)) + (A-B)*‖z‖^2 := by
  have hf := forward D u z
  have hb := backward hd D u z
  rw [div_self hd.ne',one_smul,show D^2/D = D by field_simp] at hb
  field_simp
  linear_combination -A * hf + B * hb

private theorem increase {r z : ℕ → ℂ} {l : ℂ} {T : ℕ → ℝ} {m : ℕ}
    (hr : Recurrence r z l) (hw : Weights T m) :
    0 ≤ ∑ j ∈ range (m+1), (d j)⁻¹ * ((d j*T j-d j*T (j+1))*deficit (r j) +
      (T j+T (j+1))*rate (d j) (r j) (z j)) := by
  have hp (j : ℕ) : 0 < d j := by unfold d; positivity
  have ht : (∑ j ∈ range (m+1), T j * deficit (r j+z j)) =
      ∑ j ∈ range (m+1), T (j+1) * deficit (r j-z j) := by
    rw [shift (fun j => deficit (r j-z j)) m hw.end_zero,sum_range_succ',hr.2.1]
    have hl : deficit l = 0 := by simp [deficit,hr.1]
    rw [hl,mul_zero,add_zero]
    exact sum_congr rfl fun j _ => by rw [hr.2.2 j,phase hr.1]
  simp only [local_identity (hp _),sum_add_distrib,sum_sub_distrib,ht,sub_self,zero_add]
  refine sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  exact (hw.decreasing j (Nat.le_of_lt_succ (mem_range.mp hj))).2

private def energy (m : ℕ) (R : ℝ → ℕ → ℂ) (T : ℝ → ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ range (m+1), (d j)⁻¹ * ((T t j+T t (j+1))*deficit (R t j))

variable {R : ℝ → ℕ → ℂ} {T : ℝ → ℕ → ℝ} {m : ℕ}

private theorem energy_nonneg (hw : WeightCurve (scaledData Nat.zero_lt_one) m T)
    (hb : ∀ j, BoundedAC (fun t => R t j))
    (he : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Recurrence (R t) z l ∧
      ∀ j, HasDerivAt (fun x => R x j) (((j:ℝ)+1) • z j) t) :
    0 ≤ energy m R T 0 := by
  have hd (j : ℕ) : (scaledData Nat.zero_lt_one).d j = d j := by
    change ((1:ℕ):ℝ)+j = (j:ℝ)+1
    rw [Nat.cast_one,add_comm]
  have hd' (j : ℕ) : (scaledData Nat.zero_lt_one).e j = d j := hd j
  apply nonnegative
  · intro x hx
    unfold energy
    apply ac_sum (range (m+1)) (fun j t =>
      (d j)⁻¹ * ((T t j+T t (j+1))*deficit (R t j)))
    intro j hj
    have hj' := mem_range.mp hj
    have hc : AbsolutelyContinuousOnInterval (fun _ => (d j)⁻¹) x 0 :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.mul (((hw.ac j (by omega) x hx).add (hw.ac (j+1) (by omega) x hx)).mul
      ((hb j).deficit_ac hx))
  · have hterm (j : ℕ) (hj : j ∈ range (m+1)) :
        Tendsto (fun t => (d j)⁻¹ * ((T t j+T t (j+1))*deficit (R t j))) atBot (𝓝 0) := by
      have hj' := mem_range.mp hj
      have h := (hw.decay j (by omega)).add (hw.decay (j+1) (by omega))
      rw [zero_add] at h
      have ht := h.zero_mul_isBoundedUnder_le (g := fun t => deficit (R t j))
        (hb j).deficit_bounded
      simpa only [mul_zero] using ht.const_mul (d j)⁻¹
    unfold energy
    simpa only [sum_const_zero] using tendsto_finsetSum _ hterm
  · filter_upwards [he,hw.steps] with t h ht ht0
    obtain ⟨z,l,hr,hz⟩ := h ht0
    obtain ⟨hw',ht'⟩ := ht ht0
    refine (increase hr hw').trans_eq ?_
    symm
    apply HasDerivAt.deriv
    unfold energy
    apply HasDerivAt.fun_sum
    intro j hj
    have hwj := ht' j (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [hd,hd'] at hwj
    exact (hwj.mul (deficit_deriv (hz j))).const_mul _

/-- The logarithmic inequalities follow for every length, including zero. -/
theorem milin (hb : ∀ j, BoundedAC (fun t => R t j))
    (he : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Recurrence (R t) z l ∧
      ∀ j, HasDerivAt (fun x => R x j) (((j:ℝ)+1) • z j) t) (n : ℕ) :
    0 ≤ balance (R 0) n := by
  cases n with
  | zero => simp [balance]
  | succ n =>
    have h := Weinstein.direct_curve Weinstein.positive Nat.zero_lt_one n
    refine (energy_nonneg h hb he).trans_eq ?_
    unfold energy balance
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [h.terminal j (by omega),show n+1-j=n-j+1 by omega,Nat.cast_succ,d]
    ring

end
end Grinshpan.Flow.Milin
