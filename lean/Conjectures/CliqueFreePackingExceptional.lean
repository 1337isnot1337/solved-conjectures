import Conjectures.CliqueFreePackingLeakage

/-!
# Exceptional rows of the walk

The first cross test bounds the vertex weight of neighbors
that see too much of the expanded set. The second test turns
that weight into the incidence measure of the triangle law.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V I B : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B} {r : ℕ} {t : ℤ}
    {l Λ : ℝ}

def exceptional (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) (v : V) :=
  (neighbors G v).filter fun u => l^8 < intoSet G q (expand G q l v ⌈l⌉₊) u

theorem exceptional_sub (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) (v : V) :
    exceptional G q l v ⊆ neighbors G v := filter_subset _ _

theorem exceptional_cost (G : SimpleGraph V) (hq : ∀ i, 0 < q i) (l : ℝ) (v : V) :
    l^8*(∑ u ∈ exceptional G q l v, q u) ≤
      Sparse.cross G q (neighbors G v) (expand G q l v ⌈l⌉₊) := by
  rw [cross_into,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (exceptional_sub G q l v) ?_)
  · refine sum_le_sum fun u hu => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.le (hq u).le
  exact fun i _ _ => mul_nonneg (hq i).le (sum_nonneg fun j _ => (hq j).le)

def rareFee (r : ℕ) := 4*Sparse.factor r*(80*Sparse.factor r+1)+1

theorem rareFee_ge (r : ℕ) : 1 ≤ rareFee r := by
  have := Sparse.factor_pos r
  exact le_add_of_nonneg_left (by positivity)

private theorem rare_calc {s d m : ℝ} (hl : 32 ≤ l) (hd : 0 ≤ d) (sub : s ≤ d)
    (pair : m ≤ s*d)
    (cost : l^8*s ≤ 2*Sparse.factor r*2*(20*l^2)*d + exp (-3*(20*l^2)))
    (small : m ≤ 2*Sparse.factor r*2*l*s + exp (-3*l)) :
    l*m ≤ rareFee r*(1/l)*d := by
  have hp : 0 < l := by linarith
  have h1 : 1 ≤ l := by linarith
  have hf := Sparse.factor_pos r
  have fee := rareFee_ge r
  suffices h : m ≤ rareFee r*(1/l^2)*d by
    refine (mul_le_mul_of_nonneg_left h hp.le).trans (le_of_eq ?_)
    field_simp
  by_cases tiny : d ≤ 1/l^2
  · refine pair.trans (mul_le_mul_of_nonneg_right (sub.trans (tiny.trans ?_)) hd)
    exact le_mul_of_one_le_left (by positivity) fee
  have err := (error_small hl).trans (show (1/l^2)^2 ≤ 1/l^2*d by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge tiny) (by positivity))
  have cost' : exp (-3*(20*l^2)) ≤ l^2*d := by
    refine (exp_le_exp.mpr (by nlinarith : -3*(20*l^2) ≤ -3*l)).trans (err.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hd
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h1)).trans
      (by rw [div_one]; exact one_le_pow₀ h1)
  have mass : l*s ≤ (80*Sparse.factor r+1)*(1/l^2)*d := by
    have h : s ≤ (80*Sparse.factor r+1)*(1/l^6)*d := by
      apply le_of_mul_le_mul_left _ (show 0 < l^8 by positivity)
      have eq : l^8*((80*Sparse.factor r+1)*(1/l^6)*d) =
          (80*Sparse.factor r+1)*l^2*d := by field_simp
      rw [eq]
      linarith only [cost,cost']
    refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
    have a : l*(1/l^6) ≤ 1/l^2 := by
      field_simp
      exact one_le_pow₀ h1
    linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (80*Sparse.factor r+1)*d by positivity)]
  unfold rareFee
  linarith only [small,err,mul_le_mul_of_nonneg_left mass hf.le]

variable [Fintype I]

theorem Split.exceptional_bound (s : Split H w x y t) (data : LevelData H part w x y r Λ)
    (hl : 32 ≤ l) (hl' : l ≤ log (8*Λ)) (cap : s.size l) (v : s.V) :
    l*Sparse.cross s.G s.q (exceptional s.G s.q l v) (neighbors s.G v) ≤
      rareFee r*(1/l)*s.degree v := by
  let D := expand s.G s.q l v ⌈l⌉₊
  let N := neighbors s.G v
  let E := exceptional s.G s.q l v
  have mat := s.original.matching data.matching
  have hw := fun i => (data.weight i).1
  have hq := s.q_pos hw
  have sub := exceptional_sub s.G s.q l v
  have inc := expansion_includes s.G s.q l v ⌈l⌉₊
  have mass : (∑ u ∈ E, s.q u) ≤ s.degree v :=
    sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => (hq u).le)
  have hD := (expansion_mass hq cap hl v ⌈l⌉₊).trans (growth_final hl)
  have scope := expansion_scope hq cap hl hl' mat v
  have high : 20*l^2 ≤ 20*(log (8*Λ))^2 := by nlinarith
  have ge : l ≤ 20*l^2 := by nlinarith
  have hN : (∑ u ∈ N, s.q u) ≤ exp (20*l^2) := (cap v).trans (exp_le_exp.mpr ge)
  have good (i : s.V) (hi : i ∈ D) : Good w x y (s.proj i) := by
    obtain ⟨j,hj⟩ := expand_neighbor (by linarith : 0 < l) hi
    exact s.neighbor_good (adjacent.mpr hj)
  refine rare_calc hl (s.degree_nonneg hw v) mass
    (cross_product s.G (fun i => (hq i).le) E N) ?_ ?_
  · refine (exceptional_cost s.G hq l v).trans ?_
    exact data.cross (dyadic_pos t) s.G s.proj s.edge N D (20*l^2) 2
      (by rw [union_eq_right.mpr inc]; exact scope)
      (by rw [union_eq_right.mpr inc]; exact good)
      (hl.trans ge) high (by norm_num) le_rfl hN hD (fun _ _ => .inl rfl)
  exact data.cross (dyadic_pos t) s.G s.proj s.edge E N l 2
    (scope.subset (union_subset (sub.trans inc) inc))
    (fun i hi => good i (union_subset (sub.trans inc) inc hi))
    hl (ge.trans high) (by norm_num) le_rfl (mass.trans (cap v)) (cap v) (fun _ _ => .inl rfl)

end Dual

end
end CliqueFreePacking.Drift
