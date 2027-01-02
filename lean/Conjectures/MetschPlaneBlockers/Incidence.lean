import Conjectures.MetschPlaneBlockers.Points

/-!
# Double counting in a finite projective space

* `sum_supersets`: summing a point function over the subspaces `W`,
  `P < W ≤ U`, `dim W = dim P + 1`.
* `sum_deg`: the degrees of the points in a family of lines add up to
  `(q + 1)` times the size of the family.
* `sum_deg_line`: for a line `l` outside the family, the degrees of the points of
  `l` add up to the numbers of members of the family in the planes through `l`.
-/

namespace MetschPlaneBlockers

open Module

section Incidence

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [FiniteDimensional K V]

omit [Fintype K] [Fintype V] in
theorem finrank_sup_point {P : Submodule K V} {y : Projectivization K V}
    (hy : ¬ y.submodule ≤ P) : finrank K ↥(P ⊔ y.submodule) = finrank K P + 1 := by
  have hyP : y.rep ∉ P := fun h => hy (by
    rw [y.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact h)
  rw [y.submodule_eq, finrank_sup_span_singleton hyP]

omit [Fintype K] [Fintype V] in
theorem finrank_sup_two_points {x y : Projectivization K V} (hxy : x ≠ y) :
    finrank K ↥(x.submodule ⊔ y.submodule) = 2 := by
  rw [finrank_sup_point, x.finrank_submodule]
  intro h
  apply hxy
  apply Projectivization.submodule_injective
  exact (Submodule.eq_of_le_of_finrank_eq h (by rw [x.finrank_submodule,
    y.finrank_submodule])).symm

omit [Fintype K] in
open Classical in
/-- Number of the subspaces `W ∈ supersets P U k` through a point `y` of `U`. -/
theorem card_supersets_through {P U : Submodule K V} {k : ℕ} (hP : finrank K P = k)
    {y : Projectivization K V} (hyU : y.submodule ≤ U) (hyP : ¬ y.submodule ≤ P) (hPU : P ≤ U) :
    ((supersets P U k).filter fun W => y.submodule ≤ W).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨P ⊔ y.submodule, ?_⟩
  ext W
  simp only [Finset.mem_filter, mem_supersets, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hW, hPW, -⟩, hyW⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hPW hyW)
    rw [finrank_sup_point hyP, hP, hW]
  · rintro rfl
    exact ⟨⟨by rw [finrank_sup_point hyP, hP], le_sup_left, sup_le hPU hyU⟩, le_sup_right⟩

omit [Fintype K] in
/-- Summing a point function over the subspaces through `P`. -/
theorem sum_supersets {P U : Submodule K V} {k : ℕ} (hP : finrank K P = k) (hPU : P ≤ U)
    (f : Projectivization K V → ℤ) :
    ∑ W ∈ supersets P U k, ∑ y ∈ ptSet W, f y =
      ∑ y ∈ ptSet U, f y + (((supersets P U k).card : ℤ) - 1) * ∑ y ∈ ptSet P, f y := by
  classical
  have h1 : ∀ W ∈ supersets P U k, ∑ y ∈ ptSet W, f y =
      ∑ y ∈ ptSet U, if y.submodule ≤ W then f y else 0 := by
    intro W hW
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext y
    simp only [mem_ptSet, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (mem_supersets.mp hW).2.2, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ y ∈ ptSet U, (∑ W ∈ supersets P U k, if y.submodule ≤ W then f y else 0) =
      f y + (if y.submodule ≤ P then (((supersets P U k).card : ℤ) - 1) * f y else 0) := by
    intro y hy
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hyP : y.submodule ≤ P
    · simp only [hyP, ↓reduceIte]
      have : (supersets P U k).filter (fun W => y.submodule ≤ W) = supersets P U k := by
        apply Finset.filter_true_of_mem
        intro W hW; exact hyP.trans (mem_supersets.mp hW).2.1
      rw [this]; ring
    · simp only [hyP, ↓reduceIte]
      rw [card_supersets_through hP (mem_ptSet.mp hy) hyP hPU]; simp
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_filter, mem_ptSet]
  exact ⟨fun h => h.2, fun h => ⟨h.trans hPU, h⟩⟩

variable (B : Finset (Submodule K V))

open Classical in
/-- The degree `d_x` of a point: the number of members of `B` through it. -/
noncomputable def deg (x : Projectivization K V) : ℕ := (B.filter fun m => x.submodule ≤ m).card

open Classical in
/-- The number of members of `B` in a subspace. -/
noncomputable def chosenIn (π : Submodule K V) : ℕ := (B.filter fun m => m ≤ π).card

/-- `∑ₓ d_x = (q + 1)|B|`. -/
theorem sum_deg (hS : IsLineFamily B) :
    ∑ x, deg B x = (Fintype.card K + 1) * B.card := by
  classical
  simp only [deg, Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.card_filter, ← card_ptSet_line (hS m hm)]
  simp only [ptSet]

omit [Fintype K] in
/-- For a line `l ∉ B`, the degrees of the points of `l` add up to the sum, over
the planes `π ⊃ l`, of the numbers of members of `B` in `π`. -/
theorem sum_deg_line (hS : IsLineFamily B) {l : Submodule K V}
    (hl : finrank K l = 2) (hlB : l ∉ B) :
    ∑ x ∈ ptSet l, deg B x = ∑ π ∈ supersets l ⊤ 2, chosenIn B π := by
  classical
  simp only [deg, chosenIn, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := supersets l ⊤ 2)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.card_filter, ← Finset.card_filter]
  have hm2 := hS m hm
  have hml : m ≠ l := fun h => hlB (h ▸ hm)
  by_cases hbot : m ⊓ l = ⊥
  · have e1 : (ptSet l).filter (fun x => x.submodule ≤ m) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x hx hxm
      have : x.submodule ≤ m ⊓ l := le_inf hxm (mem_ptSet.mp hx)
      rw [hbot, le_bot_iff] at this
      have h1 := x.finrank_submodule
      rw [this, finrank_bot] at h1
      exact absurd h1 (by norm_num)
    have e2 : (supersets l ⊤ 2).filter (fun π => m ≤ π) = ∅ := by
      apply Finset.filter_false_of_mem
      intro π hπ hmπ
      obtain ⟨hπ3, hlπ, -⟩ := mem_supersets.mp hπ
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq m l
      rw [hbot, finrank_bot, hm2, hl] at h1
      have h2 := Submodule.finrank_mono (sup_le hmπ hlπ)
      omega
    simp [e1, e2]
  · have hpos : 0 < finrank K ↥(m ⊓ l) := by
      rw [Nat.pos_iff_ne_zero]; intro h
      exact hbot (Submodule.finrank_eq_zero.mp h)
    have hne2 : finrank K ↥(m ⊓ l) ≠ 2 := by
      intro h
      apply hml
      have hm' := Submodule.eq_of_le_of_finrank_eq (inf_le_left : m ⊓ l ≤ m) (by rw [h, hm2])
      have hl' := Submodule.eq_of_le_of_finrank_eq (inf_le_right : m ⊓ l ≤ l) (by rw [h, hl])
      rw [← hm', hl']
    have hle2 : finrank K ↥(m ⊓ l) ≤ 2 := hm2 ▸ Submodule.finrank_mono inf_le_left
    have h1 : finrank K ↥(m ⊓ l) = 1 := by omega
    have e1 : ((ptSet l).filter (fun x => x.submodule ≤ m)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Projectivization.mk'' (m ⊓ l) h1, ?_⟩
      ext x
      simp only [Finset.mem_filter, mem_ptSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxm⟩
        apply Projectivization.submodule_injective
        rw [Projectivization.submodule_mk'']
        exact Submodule.eq_of_le_of_finrank_eq (le_inf hxm hxl) (by rw [h1, x.finrank_submodule])
      · rintro rfl
        rw [Projectivization.submodule_mk'']
        exact ⟨inf_le_right, inf_le_left⟩
    have h3 : finrank K ↥(m ⊔ l) = 3 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq m l
      rw [h1, hm2, hl] at this; omega
    have e2 : ((supersets l ⊤ 2).filter (fun π => m ≤ π)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨m ⊔ l, ?_⟩
      ext π
      simp only [Finset.mem_filter, mem_supersets, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hπ3, hlπ, -⟩, hmπ⟩
        exact (Submodule.eq_of_le_of_finrank_eq (sup_le hmπ hlπ) (by rw [h3, hπ3])).symm
      · rintro rfl
        exact ⟨⟨h3, le_sup_right, le_top⟩, le_sup_left⟩
    rw [e1, e2]

end Incidence

end MetschPlaneBlockers
