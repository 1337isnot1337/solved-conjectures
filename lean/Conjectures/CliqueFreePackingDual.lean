import Conjectures.CliqueFreePackingTransfer
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation for a family of operations

The family of columns may be infinite. We use the open set of
budgets strictly above some finite nonnegative combination.
Strict slack in the dual bound then suffices to recover a finite
family of operations, without a closedness argument.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I A : Type}

def achievable (C : A → I → ℝ) : Set (I → ℝ) :=
  {z | ∃ (J : Type) (fj : Fintype J),
    letI := fj
    ∃ (op : J → A) (rate : J → ℝ), (∀ j, 0 ≤ rate j) ∧
      ∀ i, ∑ j, rate j*C (op j) i < z i}

theorem positive (C : A → I → ℝ) {z : I → ℝ} (hz : ∀ i, 0 < z i) : z ∈ achievable C := by
  refine ⟨Empty,inferInstance,Empty.elim,fun _ => 0,fun _ => le_rfl,fun i => ?_⟩
  simpa using hz i

theorem available (C : A → I → ℝ) (a : A) {t : ℝ} (ht : 0 ≤ t) :
    (1 : I → ℝ) + t • C a ∈ achievable C := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => t,fun _ => ht,fun i => ?_⟩
  simp

theorem convex (C : A → I → ℝ) : Convex ℝ (achievable C) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨J,fj,X,p,hp,px⟩ := hx
  obtain ⟨K,fk,Y,q,hq,qy⟩ := hy
  refine ⟨J ⊕ K,inferInstance,Sum.elim X Y,Sum.elim (fun j => a*p j) (fun k => b*q k),?_,?_⟩
  · rintro (j|k)
    · exact mul_nonneg ha (hp j)
    exact mul_nonneg hb (hq k)
  intro i
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with e|e
  · have h : 0 < b := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (px i).le ha)
      (mul_lt_mul_of_pos_left (qy i) h)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (px i) e)
    (mul_le_mul_of_nonneg_left (qy i).le hb)

variable [Fintype I]

theorem opened (C : A → I → ℝ) : IsOpen (achievable C) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨J,fj,op,rate,hr,h⟩ := hz
  let u (i : I) := {v : I → ℝ | ∑ j, rate j*C (op j) i < v i}
  refine ⟨⋂ i, u i,?_,isOpen_iInter_of_finite (fun i => ?_),Set.mem_iInter.mpr h⟩
  · exact fun _ hv => ⟨J,fj,op,rate,hr,Set.mem_iInter.mp hv⟩
  exact isOpen_lt continuous_const (continuous_apply i)

omit [Fintype I] in
private theorem ray {C : A → I → ℝ} {z : I → ℝ} (f : StrongDual ℝ (I → ℝ))
    (sep : ∀ y ∈ achievable C, f z < f y) {v : I → ℝ}
    (ok : ∀ t : ℝ, 0 ≤ t → (1 : I → ℝ) + t • v ∈ achievable C) : 0 ≤ f v := by
  have h1 := sep 1 (positive C (fun _ => zero_lt_one))
  by_contra! neg
  have h := sep _ (ok ((f z - f 1) / f v)
    (div_nonneg_of_nonpos (sub_nonpos.mpr h1.le) neg.le))
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ neg.ne] at h
  linarith

private theorem expand (f : StrongDual ℝ (I → ℝ)) (z : I → ℝ) :
    f z = ∑ i, f (Pi.single i 1) * z i := by
  have e : (∑ i, z i • Pi.single i (1 : ℝ)) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem of_dual {C : A → I → ℝ} {z : I → ℝ}
    (dual : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∀ a, 0 ≤ ∑ i, x i * C a i) →
      (∑ i, x i * z i) ≤ 0 → x = 0) : z ∈ achievable C := by
  by_contra absent
  obtain ⟨f,sep⟩ := geometric_hahn_banach_point_open (convex C) (opened C) absent
  have h1 := sep 1 (positive C fun _ => zero_lt_one)
  have nonpos : f z ≤ 0 := by
    by_contra! hz
    have hf := hz.trans h1
    have h := sep ((f z/f 1) • (1 : I → ℝ)) (positive C (by
      intro i
      simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      positivity))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hf.ne'] at h
    exact (lt_irrefl _) h
  have hn (i : I) : 0 ≤ f (Pi.single i 1) := by
    apply ray f sep
    intro t ht
    apply positive
    intro j
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split <;> positivity
  have zero := dual _ hn (fun a => by
    rw [← expand]
    exact ray f sep (fun _ ht => available C a ht))
    (by rw [← expand]; exact nonpos)
  rw [expand f z,expand f 1] at h1
  have e (i : I) : f (Pi.single i 1) = 0 := congrFun zero i
  simp [e] at h1

end Dual

end
end CliqueFreePacking.Drift
