import Conjectures.Erdos104UnitCircles.TwoSites

/-!
# Unit circles through three points under curve restrictions

Erdős problem 104 asks for the number `U(P)` of unit circles that contain at least three points of a set
`P` of `n` points in the plane. The modules in this folder prove the written results for sets with points
on algebraic curves. Three published incidence theorems enter as explicit hypotheses:

* `RazSharirDeZeeuw`: Theorem 1.1 of Raz, Sharir and de Zeeuw, arXiv:1504.05012;
* `SolymosiZahl`: Theorems 1.3 and 1.4 of Solymosi and Zahl, arXiv:2211.13294;
* `SharirZahl`: Theorem 1.3 of Sharir and Zahl, arXiv:1604.07877.

## Main results

All points on curves (`Algebraic.lean`):

* `card_unitCircles_le_degree`: `U(P) ≤ K * D ^ (39 / 2) * n ^ (11 / 6)` with an absolute constant `K` if
  `P` lies on the zero set of a nonzero polynomial of degree at most `D`.
* `card_unitCircles_le_fixed`: `U(P) ≤ K * n ^ (12 / 7)` in the same situation, where `K` depends on `D`.
* `card_unitCircles_le_cover` and `card_unitCircles_le_cover_add`: the bound
  `K * m ^ (9 / 7) * n ^ (12 / 7)` for points on `m ≤ n` curves of degree at most `d`, with an
  additional term for points outside the curves.
* `unitCircles_isLittleO`: `U(P) = o(n ^ 2)` if `m = o(n ^ (2 / 9))` curves of degree at most `d` cover all
  but `o(n)` of the points.

Two points on curves and a free third point (`TwoSites.lean`):

* `card_unitCirclesThrough_le`: at most `K * n ^ (15 / 8 + ε)` unit circles contain different points
  `r ∈ R`, `s ∈ S` and `p ∈ P`, where `R` and `S` lie on curves of degree at most `D`, `P` is arbitrary, and
  `K` depends on `D` and `ε`.
* `card_unitCircles_two_on_curve_le`: the same bound for the unit circles that contain at least three
  points of `P`, at least two of them on a given curve of degree at most `D`.

The dual form is `card_triplePoints_le`: it bounds the points that lie on three different unit circles
centered at points of `R`, `S` and `P`.

The sets of circles are finite by `unitCircles_finite` and `unitCirclesThrough_finite`.
-/

/-! ### The dual formulation -/

section Extra

open MvPolynomial Finset

namespace Erdos104UnitCircles

/-- The points at distance one from pairwise different points `r ∈ R`, `s ∈ S` and `p ∈ P`. They are the
common points of three different unit circles centered at `r`, `s` and `p`. -/
def triplePoints (R S P : Finset Plane) : Set Plane :=
  {c | ∃ r ∈ R, ∃ s ∈ S, ∃ p ∈ P, r ≠ s ∧ r ≠ p ∧ s ≠ p ∧
    c ∈ Metric.sphere r 1 ∧ c ∈ Metric.sphere s 1 ∧ c ∈ Metric.sphere p 1}

/-- Three different points determine the center of a unit circle through them. -/
lemma center_eq {x y w c c' : Plane} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h : ∀ i, ![x, y, w] i ∈ Metric.sphere c 1) (h' : ∀ i, ![x, y, w] i ∈ Metric.sphere c' 1) : c = c' :=
  toC_injective (unit_center_unique (p := fun i => toC (![x, y, w] i))
    (toC_injective.comp (injective_three hxy hxw hyw)) (fun i => (norm_toC _ _).trans (h i))
    fun i => (norm_toC _ _).trans (h' i))

/-- The common points of three unit circles correspond to the unit circles through three points. -/
theorem ncard_triplePoints (R S P : Finset Plane) :
    (triplePoints R S P).ncard = (unitCirclesThrough R S P).ncard := by
  refine Set.ncard_congr (fun c _ => Metric.sphere c 1) ?_ ?_ ?_
  · rintro c ⟨r, hr, s, hs, p, hp, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨c, rfl⟩, r, hr, s, hs, p, hp, h1, h2, h3, Metric.mem_sphere_comm.mp h4,
      Metric.mem_sphere_comm.mp h5, Metric.mem_sphere_comm.mp h6⟩
  · rintro c c' ⟨r, -, s, -, p, -, h1, h2, h3, h4, h5, h6⟩ - he
    have h : ∀ i, ![r, s, p] i ∈ Metric.sphere c 1 := by
      intro i
      fin_cases i
      exacts [Metric.mem_sphere_comm.mp h4, Metric.mem_sphere_comm.mp h5, Metric.mem_sphere_comm.mp h6]
    exact center_eq h1 h2 h3 h fun i => he ▸ h i
  · rintro C ⟨⟨c, rfl⟩, r, hr, s, hs, p, hp, h1, h2, h3, h4, h5, h6⟩
    exact ⟨c, ⟨r, hr, s, hs, p, hp, h1, h2, h3, Metric.mem_sphere_comm.mp h4,
      Metric.mem_sphere_comm.mp h5, Metric.mem_sphere_comm.mp h6⟩, rfl⟩

/-- **The dual formulation.** For each `D` and `ε > 0` there is a constant `K` such that the following
holds. Consider unit circles with centers in `R`, `S` and `P`, at most `n` centers in each set, where `R` and
`S` lie on curves of degree at most `D` and `P` is arbitrary. Then at most `K * n ^ (15 / 8 + ε)` points lie on
three different circles, one from each family. -/
theorem card_triplePoints_le (h₁ : SolymosiZahl) (h₂ : RazSharirDeZeeuw) (h₃ : SharirZahl) (D : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, ∀ Q Q' : MvPolynomial (Fin 2) ℝ, Q ≠ 0 → Q' ≠ 0 →
      Q.totalDegree ≤ D → Q'.totalDegree ≤ D → ∀ (n : ℕ) (R S P : Finset Plane), #R ≤ n → #S ≤ n → #P ≤ n →
        (∀ r ∈ R, eval r Q = 0) → (∀ s ∈ S, eval s Q' = 0) →
          ((triplePoints R S P).ncard : ℝ) ≤ K * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
  simpa only [ncard_triplePoints] using card_unitCirclesThrough_le h₁ h₂ h₃ D hε

/-- Three different points of a unit circle determine exactly one unit circle. -/
theorem unitCircles_triple [DecidableEq Plane] {x y w c : Plane} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h : ∀ i, ![x, y, w] i ∈ Metric.sphere c 1) : unitCircles {x, y, w} = {Metric.sphere c 1} := by
  have h3 : ((({x, y, w} : Finset Plane) : Set Plane)).ncard = 3 := by
    rw [Set.ncard_coe_finset, Finset.card_eq_three]
    exact ⟨x, y, w, hxy, hxw, hyw, rfl⟩
  ext C
  constructor
  · rintro ⟨⟨c', rfl⟩, hC⟩
    have he := Set.inter_eq_left.mp (Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h3.trans_le hC)
      (Finset.finite_toSet _))
    rw [Set.mem_singleton_iff, center_eq hxy hxw hyw h fun i => he (by fin_cases i <;> simp)]
  · rintro rfl
    refine ⟨⟨c, rfl⟩, ?_⟩
    rw [Set.inter_eq_left.mpr, h3]
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h 0, h 1, h 2]

end Erdos104UnitCircles

end Extra
