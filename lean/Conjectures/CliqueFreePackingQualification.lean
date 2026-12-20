import Conjectures.CliqueFreePackingTriangleKeep

/-!
# From stochastic kernels to one split graph

The labeling bound is applied separately at each vertex. Its
two charges are the mass of incidences failing the reverse test
and the mean L¹ distance between rows at triangle corners.
We use unnormalized ordered triangle mass throughout.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V I : Type} {G : SimpleGraph V} {q : V → ℝ} {l C : ℝ}
    {K : V → V → V → ℝ}

section Rows
variable [Fintype V]

def failure (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) (l : ℝ) :=
  ∑ i, ∑ j, arcMass G q i j * ∑ z, K i j z*reject (qualifies K q l) i j z

def variation (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) :=
  ∑ i, ∑ j, ∑ k, term G q i j k * Coupling.distance (K i) j k

theorem labels (hq : ∀ i, 0 < q i) (rows : Stochastic K) (G : SimpleGraph V) (l : ℝ) :
    ∃ Y : V → V → V,
      (∑ i, Coupling.bill univ (unary G q (qualifies K q l) i) (term G q i) (Y i)) ≤
        failure G q K l + variation G q K := by
  let Q := qualifies K q l
  have choose (i : V) : ∃ f : V → V,
      Coupling.bill univ (unary G q Q i) (term G q i) f ≤
        ∑ j, ((∑ z, K i j z*unary G q Q i j z) + ∑ k, term G q i j k*Coupling.distance (K i) j k) := by
    let _ : Nonempty V := ⟨i⟩
    exact Coupling.label (fun j _ z => rows.nonneg i j z) (fun j _ => rows.unit i j)
      (fun j _ k _ => term_nonneg hq G i j k) _
  choose Y cost using choose
  refine ⟨Y,(sum_le_sum (s:=univ) (fun i _ => cost i)).trans (le_of_eq ?_)⟩
  rw [failure,variation,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold unary Q; ring

theorem qualified (hq : ∀ i, 0 < q i) (rows : Stochastic K) (G : SimpleGraph V) (l : ℝ) :
    ∃ Y : V → V → V, triangleTotal G q ≤
      triangleTotal (copies G Y (qualifies K q l)) (q ∘ Prod.fst) +
        6*(failure G q K l + variation G q K) := by
  obtain ⟨Y,h⟩ := labels hq rows G l
  exact ⟨Y,(retention hq G Y _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _)⟩

end Rows

variable {H : SimpleGraph I} {w x y : I → ℝ} {t : ℤ}

theorem Split.from_kernel (s : Split H w x y t) (hw : ∀ i, 0 < w i)
    {K : s.V → s.V → s.V → ℝ} (rows : Stochastic K)
    (small : failure s.G s.q K l + variation s.G s.q K ≤ loss C l * triangleTotal s.G s.q) :
    ∃ s' : Split H w x y t, s'.size (√l) ∧ (1-loss (6*C) l)*s.mass ≤ s'.mass := by
  obtain ⟨Y,h⟩ := qualified (s.q_pos hw) rows s.G l
  refine ⟨_,s.label_size rows Y l,?_⟩
  rw [s.label_mass,show s.mass = dyadic t * triangleTotal s.G s.q from rfl,← mul_assoc,
    mul_comm (1-loss (6*C) l),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (dyadic_pos _).le
  rw [show loss (6*C) l = 6*loss C l by unfold loss; ring]
  linarith only [h,small]

end Dual

end
end CliqueFreePacking.Drift
