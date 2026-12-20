import Conjectures.CliqueFreePackingSplits

/-!
# Middle vertices pay for the last generation of triangles

A vertex has a middle price at only one level. Every surviving
triangle has a middle vertex. Summing the weighted degrees there
gives a uniform bound once the neighborhood weights are bounded.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I : Type} {H : SimpleGraph I} {w x y : I → ℝ} {t u : ℤ} {i j k : I} {l : ℝ}

def middle (x : I → ℝ) (t : ℤ) (i : I) := dyadic t ≤ x i ∧ x i < 2*dyadic t

theorem dyadic_step (h : t < u) : 2*dyadic t ≤ dyadic u := by
  have e := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show t+1 ≤ u by omega)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] at e
  exact e

theorem middle_unique (a : middle x t i) (b : middle x u i) : t = u := by
  rcases lt_trichotomy t u with e|e|e
  · exact ((a.2.trans_le ((dyadic_step e).trans b.1)).false).elim
  · exact e
  exact ((b.2.trans_le ((dyadic_step e).trans a.1)).false).elim

theorem middle_of_agree (a : agree (dyadic t) x i j) (b : agree (dyadic t) x i k)
    (c : agree (dyadic t) x j k) : middle x t i ∨ middle x t j ∨ middle x t k := by
  by_cases hi : dyadic t ≤ x i
  · by_cases hi' : x i < 2*dyadic t
    · exact .inl ⟨hi,hi'⟩
    rcases c.1 with hj|hk
    · exact .inr (.inl ⟨hj,a.2.resolve_left hi'⟩)
    exact .inr (.inr ⟨hk,b.2.resolve_left hi'⟩)
  rcases c.2 with hj|hk
  · exact .inr (.inl ⟨a.1.resolve_left hi,hj⟩)
  exact .inr (.inr ⟨b.1.resolve_left hi,hk⟩)

namespace Split

variable (s : Split H w x y t)

def central (i j k : s.V) :=
  if middle x t (s.proj i) then term s.G s.q i j k else 0

theorem tri_middle {i j k : s.V} (tri : Tri s.G i j k) :
    middle x t (s.proj i) ∨ middle x t (s.proj j) ∨ middle x t (s.proj k) :=
  middle_of_agree (s.edge.map _ _ tri.1).2.2.2 (s.edge.map _ _ tri.2.1).2.2.2
    (s.edge.map _ _ tri.2.2).2.2.2

theorem central_nonneg (hw : ∀ i, 0 < w i) (i j k : s.V) : 0 ≤ s.central i j k := by
  unfold central
  split
  · exact term_nonneg (s.q_pos hw) _ _ _ _
  exact le_rfl

theorem central_bound (hw : ∀ i, 0 < w i) (i j k : s.V) :
    term s.G s.q i j k ≤ s.central i j k + s.central j i k + s.central k i j := by
  have a := s.central_nonneg hw i j k
  have b := s.central_nonneg hw j i k
  have c := s.central_nonneg hw k i j
  by_cases h : Tri s.G i j k
  · rcases s.tri_middle h with hi|hj|hk
    · have e : s.central i j k = term s.G s.q i j k := ite_eq_left hi
      linarith only [e,b,c]
    · have e : s.central j i k = term s.G s.q j i k := ite_eq_left hj
      rw [term_swap s.G s.q j] at e
      linarith only [a,e,c]
    have e : s.central k i j = term s.G s.q k i j := ite_eq_left hk
    rw [term_swap s.G s.q k,term_flip s.G s.q i k] at e
    linarith only [a,b,e]
  rw [term,ite_eq_right h]
  exact add_nonneg (add_nonneg a b) c

theorem central_sum (hw : ∀ i, 0 < w i) :
    (∑ i, ∑ j, ∑ k, term s.G s.q i j k) ≤
    3*(∑ i, ∑ j, ∑ k, s.central i j k) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => s.central_bound hw i j k
  have swap : (∑ i, ∑ j, ∑ k, s.central j i k) =
      ∑ i, ∑ j, ∑ k, s.central i j k := sum_comm
  have rotate : (∑ i, ∑ j, ∑ k, s.central k i j) =
      ∑ i, ∑ j, ∑ k, s.central j i k :=
    sum_congr rfl fun _ _ => sum_comm
  simp only [sum_add_distrib,rotate,swap] at h
  linarith only [h]

theorem central_cost (hw : ∀ i, 0 < w i) (cap : s.size l) (i : s.V) :
    ∑ j, ∑ k, s.central i j k ≤
      exp l * (if middle x t (s.proj i) then s.q i*s.degree i else 0) := by
  by_cases h : middle x t (s.proj i)
  · simp only [central,ite_eq_left h,ordered_sum,triangles]
    have q := s.q_pos hw i
    have eq : exp l * (s.q i*s.degree i) =
        s.q i * ∑ j ∈ neighbors s.G i, s.q j * exp l := by
      rw [← sum_mul,degree,load]
      ring
    rw [eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) q.le
    exact mul_le_mul_of_nonneg_left ((common_le (fun v => (s.q_pos hw v).le) s.G i j).trans
      (cap i)) (s.q_pos hw j).le
  simp [central,h]

theorem mass_le (hw : ∀ i, 0 < w i) (cap : s.size l) :
    s.mass ≤ 3*exp l*s.credit (middle x t) := by
  have b := sum_le_sum (s:=univ) fun i _ => s.central_cost hw cap i
  rw [← mul_sum] at b
  rw [mass,credit]
  refine (mul_le_mul_of_nonneg_left ((s.central_sum hw).trans
    (mul_le_mul_of_nonneg_left b (by norm_num))) (dyadic_pos t).le).trans (le_of_eq ?_)
  ring

end Split

variable [Fintype I]

theorem Family.middle_cost (F : Family H w x y) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) :
    ∑ t ∈ levels w x y, (F t).credit (middle x t) ≤ 2*edgeMass H w x := by
  rw [← one_mul (2*edgeMass H w x)]
  refine F.credits hw hx (middle x) ?_
  intro i
  rw [Nat.cast_le_one]
  exact card_le_one.mpr fun _ ha _ hb => middle_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem Family.final_mass (F : Family H w x y) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (cap : F.size l) : F.total ≤ 6*exp l*edgeMass H w x := by
  have h := sum_le_sum (s:=levels w x y) fun t ht => (F t).mass_le hw (cap t ht)
  rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (F.middle_cost hw hx)
    (by positivity : 0 ≤ 3*exp l)).trans (le_of_eq ?_))
  ring

end Dual

end
end CliqueFreePacking.Drift
