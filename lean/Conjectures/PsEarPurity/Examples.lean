import Conjectures.PsEarPurity.NormalForm
import Conjectures.PsEarPurity.Obstructions
import Mathlib.Order.Interval.Finset.Nat

/-!
# The two families of counterexamples

The vertices are natural numbers. The first family has `d + 4` vertices in dimension `d - 1 ≥ 5`,
the second one has `d + 3` vertices in dimension `d - 1 ≥ 6`.
-/

namespace PsEarPurity

open Finset Polynomial

section TwoBalls

variable {V : Type*} [DecidableEq V] {d : ℕ} {L0 CL DL : List (Finset V)} {A U : Finset V}

/-- A sphere and two balls whose intersections with the earlier pieces are their boundaries. -/
theorem hasEars_two (h0 : Blocks L0) (hA : Blocks (A :: CL)) (hU : Blocks (U :: DL))
    (r0 : rank L0 = d) (rA : #A + rank CL = d) (rU : #U + rank DL = d)
    (bA : ∀ s ∈ ball A CL, s ∈ joinBoundaries L0 ↔ ¬ A ⊆ s)
    (bU : ∀ s ∈ ball U DL, s ∈ joinBoundaries L0 ∪ ball A CL ↔ ¬ U ⊆ s) :
    HasEars d 2 (joinBoundaries L0 ∪ ball A CL ∪ ball U DL) := by
  have hint : ∀ {E : Finset V} {L : List (Finset V)} {Δ : Finset (Finset V)}, Blocks (E :: L) →
      (∀ s ∈ ball E L, s ∈ Δ ↔ ¬ E ⊆ s) →
      ball E L ∩ Δ = join (simplexBoundary E) (joinBoundaries L) := by
    intro E L Δ hB hb
    ext s
    rw [mem_ballBoundary hB, mem_inter]
    exact and_congr_right (hb s)
  refine ⟨fun j => if j = 0 then joinBoundaries L0 else if j = 1 then ball A CL else ball U DL,
    ?_, ?_, ?_⟩
  · simp [range_add_one, biUnion_insert, union_comm, union_left_comm]
  · exact ⟨L0, h0, rfl, (isPureComplex_joinBoundaries h0).2 r0⟩
  · intro j h1 h2
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · refine ⟨A, CL, hA, rfl, ?_, (isPureComplex_ball hA).2 rA⟩
      rw [← hint hA bA]
      simp
    · refine ⟨U, DL, hU, rfl, ?_, (isPureComplex_ball hU).2 rU⟩
      rw [← hint hU bU]
      simp [range_add_one, biUnion_insert, union_comm]

/-- The h-vector of a sphere with two balls. -/
theorem hVector_two (h0 : Blocks L0) (hA : Blocks (A :: CL)) (hU : Blocks (U :: DL))
    (r0 : rank L0 = d) (rA : #A + rank CL = d) (rU : #U + rank DL = d)
    (bA : ∀ s ∈ ball A CL, s ∈ joinBoundaries L0 ↔ ¬ A ⊆ s)
    (bU : ∀ s ∈ ball U DL, s ∈ joinBoundaries L0 ∪ ball A CL ↔ ¬ U ⊆ s) {j : ℕ} (hj : j ≤ d) :
    hVector d (joinBoundaries L0 ∪ ball A CL ∪ ball U DL) j =
      ((L0.map fun B => br #B).prod + X ^ #A * (CL.map fun B => br #B).prod +
        X ^ #U * (DL.map fun B => br #B).prod).coeff j := by
  have hb : ∀ {E : Finset V} {L : List (Finset V)}, Blocks (E :: L) → #E + rank L = d →
      ∀ s ∈ ball E L, #s ≤ d := by
    intro E L hB hr s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_join.1 hs
    have h1 := card_le_card (mem_powerset.1 ha)
    have h2 := card_le_rank hB.tail hb
    exact (card_union_le _ _).trans (by omega)
  rw [← coeff_hPoly _ hj, hPoly_union_ball hU rU bU, hPoly_union_ball hA rA bA,
    ← hPoly_joinBoundaries h0, r0]
  intro s hs
  rcases mem_union.1 hs with hs | hs
  · rcases mem_union.1 hs with hs | hs
    · exact r0 ▸ card_le_rank h0 hs
    · exact hb hA rA s hs
  · exact hb hU rU s hs

end TwoBalls

theorem coeff_X_pow_mul_br (k n j : ℕ) :
    (X ^ k * br n).coeff j = if k ≤ j ∧ j < k + n then 1 else 0 := by
  rw [coeff_X_pow_mul', br, finsetSum_coeff]
  simp only [coeff_X_pow, sum_ite_eq, mem_range]
  by_cases h1 : k ≤ j
  · have h2 : j - k < n ↔ j < k + n := by omega
    simp [h1, h2]
  · simp [h1]

theorem coeff_eq_one {k n j : ℕ} (h : k ≤ j ∧ j < k + n) : (X ^ k * br n).coeff j = 1 := by
  rw [coeff_X_pow_mul_br, ite_eq_left h]

theorem coeff_eq_zero {k n j : ℕ} (h : j < k ∨ k + n ≤ j) : (X ^ k * br n).coeff j = 0 := by
  rw [coeff_X_pow_mul_br, ite_eq_right (by omega)]

theorem br_three : br 3 = 1 + X + X ^ 2 := by simp [br, sum_range_succ]

theorem br_four : br 4 = 1 + X + X ^ 2 + X ^ 3 := by simp [br, sum_range_succ]

/-- A set that lacks a member of `B` does not contain `B`. -/
theorem not_subset_of {B s : Finset ℕ} (x : ℕ) (hx : x ∈ B) (hs : x ∉ s) : ¬ B ⊆ s :=
  fun h => hs (h hx)

/-- A set of at least two vertices is not contained in a set with one vertex. -/
theorem not_subset_singleton {B : Finset ℕ} {y z : ℕ} (x : ℕ) (hy : y ∈ B) (hz : z ∈ B)
    (h : y ≠ z) : ¬ B ⊆ {x} :=
  fun hB => h ((mem_singleton.1 (hB hy)).trans (mem_singleton.1 (hB hz)).symm)

theorem blocks_two {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    Blocks [A, B] := by
  refine ⟨?_, ?_⟩
  · simp [hA, hB]
  · simp [hAB]

theorem blocks_three {A B C : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : Blocks [A, B, C] := by
  refine ⟨?_, ?_⟩
  · simp [hA, hB, hC]
  · simp [hAB, hAC, hBC]

/-- Membership in a complex given by a vertex set and nonfaces, with the vertex set described by a
predicate. -/
theorem subset_iff_forall {s W : Finset ℕ} {p : ℕ → Prop} (h : ∀ x, x ∈ W ↔ p x) :
    s ⊆ W ↔ ∀ x ∈ s, p x :=
  forall₂_congr fun x _ => h x

/-! ### Circuit elimination -/

/-- A minimal nonface: a set of vertices that is not a face, all of whose proper subsets are
faces. For the complex of independent sets of a matroid without loops these are the circuits. -/
def IsMinimalNonface (Δ : Finset (Finset ℕ)) (s : Finset ℕ) : Prop :=
  s ⊆ vertices Δ ∧ s ∉ Δ ∧ ∀ t, t ⊂ s → t ∈ Δ

/-- The circuit elimination property of matroids: if two different minimal nonfaces share `x`, then
their union without `x` is not a face. -/
def CircuitElimination (Δ : Finset (Finset ℕ)) : Prop :=
  ∀ s t, IsMinimalNonface Δ s → IsMinimalNonface Δ t → s ≠ t → ∀ x ∈ s ∩ t, (s ∪ t).erase x ∉ Δ

/-- A proper subset `t` of `s` consists of members of `s` and lacks one. -/
theorem mem_and_exists_of_ssubset {s t : Finset ℕ} (h : t ⊂ s) :
    (∀ x ∈ t, x ∈ s) ∧ ∃ x ∈ s, x ∉ t :=
  ⟨fun _ hx => h.1 hx, exists_of_ssubset h⟩

/-! ### Four variables, from dimension five on

In the notation of the page `B = {0,1,2}`, `C = {3,4,5}`, `D = {6,…,d+2}`, `a = d+3`, `b = 0`,
`u = 1`, `c = 3`, `K = {6,7,8}` and `v = 6`. -/

/-- The blocks `B`, `C`, `D` of the sphere. -/
def sphereFour (d : ℕ) : List (Finset ℕ) := [{0, 1, 2}, {3, 4, 5}, Ico 6 (d + 3)]

/-- The boundary blocks `K` and `Q` of the first ball, whose core is `{a}`. -/
def firstFour (d : ℕ) : List (Finset ℕ) := [{6, 7, 8}, {1, 2, 4, 5} ∪ Ico 9 (d + 3)]

/-- The boundary block `F` of the second ball, whose core is `{a, b}`. -/
def secondFour (d : ℕ) : List (Finset ℕ) := [{2, 4, 5} ∪ Ico 7 (d + 3)]

/-- The complex of dimension `d - 1` with `d + 4` vertices: the sphere and the two balls. -/
def exampleFour (d : ℕ) : Finset (Finset ℕ) :=
  joinBoundaries (sphereFour d) ∪ ball {d + 3} (firstFour d) ∪ ball {d + 3, 0} (secondFour d)

section Four

variable {d : ℕ}

theorem blocks_sphereFour (hd : 6 ≤ d) : Blocks (sphereFour d) := by
  refine blocks_three ⟨0, by simp⟩ ⟨3, by simp⟩ ⟨6, by simp; omega⟩ ?_ ?_ ?_ <;>
  · rw [Finset.disjoint_left]
    intro x
    simp only [mem_insert, mem_singleton, mem_Ico]
    omega

theorem blocks_firstFour (hd : 6 ≤ d) : Blocks ({d + 3} :: firstFour d) := by
  refine blocks_three ⟨d + 3, by simp⟩ ⟨6, by simp⟩ ⟨1, by simp⟩ ?_ ?_ ?_ <;>
  · rw [Finset.disjoint_left]
    intro x
    simp only [mem_insert, mem_singleton, mem_Ico, mem_union]
    omega

theorem blocks_secondFour (hd : 6 ≤ d) : Blocks ({d + 3, 0} :: secondFour d) := by
  refine blocks_two ⟨0, by simp⟩ ⟨2, by simp⟩ ?_
  rw [Finset.disjoint_left]
  intro x
  simp only [mem_insert, mem_singleton, mem_Ico, mem_union]
  omega

theorem mem_sphereFour (hd : 6 ≤ d) {s : Finset ℕ} : s ∈ joinBoundaries (sphereFour d) ↔
    (∀ x ∈ s, x < d + 3) ∧ ¬ {0, 1, 2} ⊆ s ∧ ¬ {3, 4, 5} ⊆ s ∧ ¬ Ico 6 (d + 3) ⊆ s := by
  rw [mem_joinBoundaries (blocks_sphereFour hd)]
  simp only [sphereFour, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

theorem mem_firstFour (hd : 6 ≤ d) {s : Finset ℕ} : s ∈ ball {d + 3} (firstFour d) ↔
    (∀ x ∈ s, x < d + 4 ∧ x ≠ 0 ∧ x ≠ 3) ∧ ¬ {6, 7, 8} ⊆ s ∧
      ¬ {1, 2, 4, 5} ∪ Ico 9 (d + 3) ⊆ s := by
  rw [ball, mem_ball (blocks_firstFour hd)]
  simp only [firstFour, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

theorem mem_secondFour (hd : 6 ≤ d) {s : Finset ℕ} : s ∈ ball {d + 3, 0} (secondFour d) ↔
    (∀ x ∈ s, x < d + 4 ∧ x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 6) ∧ ¬ {2, 4, 5} ∪ Ico 7 (d + 3) ⊆ s := by
  rw [ball, mem_ball (blocks_secondFour hd)]
  simp only [secondFour, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

/-- The first ball meets the sphere in the faces that omit `a`. -/
theorem boundary_firstFour (hd : 6 ≤ d) : ∀ s ∈ ball {d + 3} (firstFour d),
    s ∈ joinBoundaries (sphereFour d) ↔ ¬ {d + 3} ⊆ s := by
  intro s hs
  rw [mem_firstFour hd] at hs
  rw [mem_sphereFour hd, singleton_subset_iff]
  refine ⟨fun h ha => absurd (h.1 _ ha) (by omega), fun ha => ⟨fun x hx => ?_, ?_, ?_, ?_⟩⟩
  · have h1 := (hs.1 x hx).1
    have h2 : x ≠ d + 3 := fun h => ha (h ▸ hx)
    omega
  · exact not_subset_of 0 (by simp) fun h => (hs.1 0 h).2.1 rfl
  · exact not_subset_of 3 (by simp) fun h => (hs.1 3 h).2.2 rfl
  · refine fun h => hs.2.1 (Subset.trans (fun x hx => ?_) h)
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Ico]
    omega

/-- The second ball meets the union of the sphere and the first ball in the faces that omit `a` or
`b`. -/
theorem boundary_secondFour (hd : 6 ≤ d) : ∀ s ∈ ball {d + 3, 0} (secondFour d),
    s ∈ joinBoundaries (sphereFour d) ∪ ball {d + 3} (firstFour d) ↔ ¬ {d + 3, 0} ⊆ s := by
  intro s hs
  rw [mem_secondFour hd] at hs
  rw [mem_union, mem_sphereFour hd, mem_firstFour hd,
    show {d + 3, 0} ⊆ s ↔ d + 3 ∈ s ∧ 0 ∈ s by rw [insert_subset_iff, singleton_subset_iff]]
  have n1 : 1 ∉ s := fun h => (hs.1 1 h).2.1 rfl
  have n3 : 3 ∉ s := fun h => (hs.1 3 h).2.2.1 rfl
  have n6 : 6 ∉ s := fun h => (hs.1 6 h).2.2.2 rfl
  constructor
  · rintro (h | h) ⟨ha, hb⟩
    · exact absurd (h.1 _ ha) (by omega)
    · exact (h.1 0 hb).2.1 rfl
  · intro hab
    by_cases ha : d + 3 ∈ s
    · refine Or.inr ⟨fun x hx => ⟨(hs.1 x hx).1, ?_, ?_⟩, not_subset_of 6 (by simp) n6,
        not_subset_of 1 (by simp) n1⟩
      · rintro rfl
        exact hab ⟨ha, hx⟩
      · rintro rfl
        exact n3 hx
    · refine Or.inl ⟨fun x hx => ?_, not_subset_of 1 (by simp) n1, not_subset_of 3 (by simp) n3,
        not_subset_of 6 (by simp; omega) n6⟩
      have h1 := (hs.1 x hx).1
      have h2 : x ≠ d + 3 := fun h => ha (h ▸ hx)
      omega

theorem card_firstFour (hd : 6 ≤ d) : #({1, 2, 4, 5} ∪ Ico 9 (d + 3)) = d - 2 := by
  rw [card_union_of_disjoint (by simp [Finset.disjoint_left]), Nat.card_Ico,
    show #({1, 2, 4, 5} : Finset ℕ) = 4 from rfl]
  omega

theorem card_secondFour (hd : 6 ≤ d) : #({2, 4, 5} ∪ Ico 7 (d + 3)) = d - 1 := by
  rw [card_union_of_disjoint (by simp [Finset.disjoint_left]), Nat.card_Ico,
    show #({2, 4, 5} : Finset ℕ) = 3 from rfl]
  omega

theorem card_coreFour (d : ℕ) : #({d + 3, 0} : Finset ℕ) = 2 := card_pair (by omega)

theorem rank_sphereFour (hd : 6 ≤ d) : rank (sphereFour d) = d := by
  simp only [rank, sphereFour, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.card_Ico, show #({0, 1, 2} : Finset ℕ) = 3 from rfl,
    show #({3, 4, 5} : Finset ℕ) = 3 from rfl]
  omega

theorem rank_firstFour (hd : 6 ≤ d) : #({d + 3} : Finset ℕ) + rank (firstFour d) = d := by
  simp only [rank, firstFour, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    card_firstFour hd, card_singleton, show #({6, 7, 8} : Finset ℕ) = 3 from rfl]
  omega

theorem rank_secondFour (hd : 6 ≤ d) : #({d + 3, 0} : Finset ℕ) + rank (secondFour d) = d := by
  simp only [rank, secondFour, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    card_secondFour hd, card_coreFour]
  omega

/-- The complex has an ear decomposition with two balls. -/
theorem hasEars_exampleFour (hd : 6 ≤ d) : HasEars d 2 (exampleFour d) :=
  hasEars_two (blocks_sphereFour hd) (blocks_firstFour hd) (blocks_secondFour hd)
    (rank_sphereFour hd) (rank_firstFour hd) (rank_secondFour hd) (boundary_firstFour hd)
    (boundary_secondFour hd)

theorem vertices_exampleFour (hd : 6 ≤ d) : vertices (exampleFour d) = range (d + 4) := by
  ext x
  simp only [vertices, mem_biUnion, id, mem_range, exampleFour, mem_union, mem_sphereFour hd,
    mem_firstFour hd, mem_secondFour hd]
  constructor
  · rintro ⟨s, (h | h) | h, hx⟩
    · exact (h.1 x hx).trans (by omega)
    · exact (h.1 x hx).1
    · exact (h.1 x hx).1
  · intro hx
    refine ⟨{x}, Or.inl ?_, mem_singleton_self x⟩
    by_cases h : x = d + 3
    · refine Or.inr ⟨fun y hy => ?_, not_subset_singleton (y := 6) (z := 7) x (by simp) (by simp)
        (by decide), not_subset_singleton (y := 1) (z := 2) x (by simp) (by simp) (by decide)⟩
      rw [mem_singleton] at hy
      omega
    · refine Or.inl ⟨fun y hy => ?_, not_subset_singleton (y := 0) (z := 1) x (by simp) (by simp)
        (by decide), not_subset_singleton (y := 3) (z := 4) x (by simp) (by simp) (by decide),
        not_subset_singleton (y := 6) (z := 7) x (by simp; omega) (by simp; omega) (by decide)⟩
      rw [mem_singleton] at hy
      omega

theorem card_vertices_exampleFour (hd : 6 ≤ d) : #(vertices (exampleFour d)) = d + 4 := by
  rw [vertices_exampleFour hd, card_range]

/-- The h-polynomial `[3]^2 [d-3] + t [3] [d-2] + t^2 [d-1]`. -/
theorem hVector_exampleFour (hd : 6 ≤ d) {j : ℕ} (hj : j ≤ d) :
    hVector d (exampleFour d) j =
      (br 3 ^ 2 * br (d - 3) + X * br 3 * br (d - 2) + X ^ 2 * br (d - 1)).coeff j := by
  rw [exampleFour, hVector_two (blocks_sphereFour hd) (blocks_firstFour hd) (blocks_secondFour hd)
    (rank_sphereFour hd) (rank_firstFour hd) (rank_secondFour hd) (boundary_firstFour hd)
    (boundary_secondFour hd) hj]
  refine congrArg (fun p : ℤ[X] => p.coeff j) ?_
  simp only [sphereFour, firstFour, secondFour, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, card_firstFour hd, card_secondFour hd, card_coreFour, card_singleton,
    Nat.card_Ico, show #({0, 1, 2} : Finset ℕ) = 3 from rfl,
    show #({3, 4, 5} : Finset ℕ) = 3 from rfl, show #({6, 7, 8} : Finset ℕ) = 3 from rfl,
    show d + 3 - 6 = d - 3 by omega]
  ring

theorem hVector_exampleFour_eq (hd : 6 ≤ d) {j : ℕ} (hj : j ≤ d) :
    hVector d (exampleFour d) j =
      (X ^ 0 * br (d - 3)).coeff j + 2 * (X ^ 1 * br (d - 3)).coeff j +
      3 * (X ^ 2 * br (d - 3)).coeff j + 2 * (X ^ 3 * br (d - 3)).coeff j +
      (X ^ 4 * br (d - 3)).coeff j + (X ^ 1 * br (d - 2)).coeff j +
      (X ^ 2 * br (d - 2)).coeff j + (X ^ 3 * br (d - 2)).coeff j +
      (X ^ 2 * br (d - 1)).coeff j := by
  have h : br 3 ^ 2 * br (d - 3) + X * br 3 * br (d - 2) + X ^ 2 * br (d - 1) =
      X ^ 0 * br (d - 3) + C 2 * (X ^ 1 * br (d - 3)) + C 3 * (X ^ 2 * br (d - 3)) +
      C 2 * (X ^ 3 * br (d - 3)) + X ^ 4 * br (d - 3) + X ^ 1 * br (d - 2) +
      X ^ 2 * br (d - 2) + X ^ 3 * br (d - 2) + X ^ 2 * br (d - 1) := by
    rw [br_three, show (C 2 : ℤ[X]) = 2 from rfl, show (C 3 : ℤ[X]) = 3 from rfl]
    ring
  rw [hVector_exampleFour hd hj, h]
  simp only [coeff_add, coeff_C_mul]

/-- The first three and the last four entries of the h-vector. -/
theorem hVector_exampleFour_values (hd : 6 ≤ d) :
    hVector d (exampleFour d) 0 = 1 ∧ hVector d (exampleFour d) 1 = 4 ∧
    hVector d (exampleFour d) 2 = 9 ∧
    hVector d (exampleFour d) (d - 3) = (if d = 6 then 11 else 12) ∧
    hVector d (exampleFour d) (d - 2) = 10 ∧ hVector d (exampleFour d) (d - 1) = 6 ∧
    hVector d (exampleFour d) d = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hVector_exampleFour_eq hd (by omega)] <;>
    try split_ifs with h
  all_goals simp (disch := omega) only [coeff_eq_one, coeff_eq_zero]
  all_goals norm_num

/-- For `d = 6` the h-vector is `(1, 4, 9, 11, 10, 6, 3)`. -/
theorem hVector_exampleFour_six :
    (List.range 7).map (hVector 6 (exampleFour 6)) = [1, 4, 9, 11, 10, 6, 3] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hVector_exampleFour_values (d := 6) le_rfl
  simp only [Nat.reduceSub, ite_true] at h3 h4 h5
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6]

/-- The h-vector is not a pure O-sequence. -/
theorem not_isPureOSequence_exampleFour (hd : 6 ≤ d) :
    ¬ IsPureOSequence d (hVector d (exampleFour d)) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hVector_exampleFour_values hd
  refine not_isPureOSequence_four hd h1 h2 ?_ h4 h5 h6
  rw [h3]
  split_ifs with h
  · exact Or.inl le_rfl
  · exact Or.inr ⟨by omega, le_rfl⟩

/-- `{a, c}` and `C` are minimal nonfaces, and their union without `c` is a face. -/
theorem not_circuitElimination_exampleFour (hd : 6 ≤ d) :
    ¬ CircuitElimination (exampleFour d) := by
  intro h
  have hmem : ∀ s, s ∈ exampleFour d ↔ _ := fun s => by
    rw [exampleFour, mem_union, mem_union, mem_sphereFour hd, mem_firstFour hd, mem_secondFour hd]
  refine h {d + 3, 3} {3, 4, 5} ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ 3 (by simp) ?_
  · rw [vertices_exampleFour hd]
    intro x
    simp only [mem_insert, mem_singleton, mem_range]
    omega
  · rw [hmem]
    rintro ((h | h) | h)
    · exact absurd (h.1 (d + 3) (by simp)) (by omega)
    · exact (h.1 3 (by simp)).2.2 rfl
    · exact (h.1 3 (by simp)).2.2.1 rfl
  · intro t ht
    obtain ⟨hts, x, hx, hxt⟩ := mem_and_exists_of_ssubset ht
    simp only [mem_insert, mem_singleton] at hts hx
    have hn : ∀ y, y ≠ d + 3 → y ≠ 3 → y ∉ t := fun y h1 h2 h3 => (hts y h3).elim h1 h2
    rw [hmem]
    rcases hx with rfl | rfl
    · refine Or.inl (Or.inl ⟨fun y hy => ?_, not_subset_of 0 (by simp) (hn 0 (by omega) (by omega)),
        not_subset_of 4 (by simp) (hn 4 (by omega) (by omega)),
        not_subset_of 6 (by simp; omega) (hn 6 (by omega) (by omega))⟩)
      have h1 : y ≠ d + 3 := fun h => hxt (h ▸ hy)
      have := hts y hy
      omega
    · refine Or.inl (Or.inr ⟨fun y hy => ?_, not_subset_of 6 (by simp) (hn 6 (by omega) (by omega)),
        not_subset_of 1 (by simp) (hn 1 (by omega) (by omega))⟩)
      have h1 : y ≠ 3 := fun h => hxt (h ▸ hy)
      have := hts y hy
      omega
  · rw [vertices_exampleFour hd]
    intro x
    simp only [mem_insert, mem_singleton, mem_range]
    omega
  · rw [hmem]
    rintro ((h | h) | h)
    · exact h.2.2.1 Subset.rfl
    · exact (h.1 3 (by simp)).2.2 rfl
    · exact (h.1 3 (by simp)).2.2.1 rfl
  · intro t ht
    obtain ⟨hts, x, hx, hxt⟩ := mem_and_exists_of_ssubset ht
    simp only [mem_insert, mem_singleton] at hts
    have hn : ∀ y, y < 3 ∨ 5 < y → y ∉ t := fun y h1 h2 => by
      have := hts y h2
      omega
    rw [hmem]
    refine Or.inl (Or.inl ⟨fun y hy => ?_, not_subset_of 0 (by simp) (hn 0 (by omega)),
      not_subset_of x hx hxt, not_subset_of 6 (by simp; omega) (hn 6 (by omega))⟩)
    have := hts y hy
    omega
  · intro h1
    have h2 : 4 ∈ ({d + 3, 3} : Finset ℕ) := h1 ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h2
    omega
  · rw [hmem]
    refine Or.inl (Or.inr ⟨fun y hy => ?_, not_subset_of 6 (by simp) ?_,
      not_subset_of 1 (by simp) ?_⟩)
    · simp only [mem_erase, mem_union, mem_insert, mem_singleton] at hy
      omega
    · simp only [mem_erase, mem_union, mem_insert, mem_singleton]
      omega
    · simp only [mem_erase, mem_union, mem_insert, mem_singleton]
      omega

end Four

/-! ### Three variables, from dimension six on

In the notation of the page `B = {0,1,2}`, `D = {3,…,d+1}`, `a = d+2`, `b = 0`, `u = 1`,
`K = {3,4,5,6}` and `v = 3`. -/

/-- The blocks `B` and `D` of the sphere. -/
def sphereThree (d : ℕ) : List (Finset ℕ) := [{0, 1, 2}, Ico 3 (d + 2)]

/-- The boundary blocks `K` and `Q` of the first ball, whose core is `{a}`. -/
def firstThree (d : ℕ) : List (Finset ℕ) := [{3, 4, 5, 6}, {1, 2} ∪ Ico 7 (d + 2)]

/-- The boundary block `F` of the second ball, whose core is `{a, b}`. -/
def secondThree (d : ℕ) : List (Finset ℕ) := [{2} ∪ Ico 4 (d + 2)]

/-- The complex of dimension `d - 1` with `d + 3` vertices: the sphere and the two balls. -/
def exampleThree (d : ℕ) : Finset (Finset ℕ) :=
  joinBoundaries (sphereThree d) ∪ ball {d + 2} (firstThree d) ∪ ball {d + 2, 0} (secondThree d)

section Three

variable {d : ℕ}

theorem blocks_sphereThree (hd : 7 ≤ d) : Blocks (sphereThree d) := by
  refine blocks_two ⟨0, by simp⟩ ⟨3, by simp; omega⟩ ?_
  rw [Finset.disjoint_left]
  intro x
  simp only [mem_insert, mem_singleton, mem_Ico]
  omega

theorem blocks_firstThree (hd : 7 ≤ d) : Blocks ({d + 2} :: firstThree d) := by
  refine blocks_three ⟨d + 2, by simp⟩ ⟨3, by simp⟩ ⟨1, by simp⟩ ?_ ?_ ?_ <;>
  · rw [Finset.disjoint_left]
    intro x
    simp only [mem_insert, mem_singleton, mem_Ico, mem_union]
    omega

theorem blocks_secondThree (hd : 7 ≤ d) : Blocks ({d + 2, 0} :: secondThree d) := by
  refine blocks_two ⟨0, by simp⟩ ⟨2, by simp⟩ ?_
  rw [Finset.disjoint_left]
  intro x
  simp only [mem_insert, mem_singleton, mem_Ico, mem_union]
  omega

theorem mem_sphereThree (hd : 7 ≤ d) {s : Finset ℕ} : s ∈ joinBoundaries (sphereThree d) ↔
    (∀ x ∈ s, x < d + 2) ∧ ¬ {0, 1, 2} ⊆ s ∧ ¬ Ico 3 (d + 2) ⊆ s := by
  rw [mem_joinBoundaries (blocks_sphereThree hd)]
  simp only [sphereThree, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

theorem mem_firstThree (hd : 7 ≤ d) {s : Finset ℕ} : s ∈ ball {d + 2} (firstThree d) ↔
    (∀ x ∈ s, x < d + 3 ∧ x ≠ 0) ∧ ¬ {3, 4, 5, 6} ⊆ s ∧ ¬ {1, 2} ∪ Ico 7 (d + 2) ⊆ s := by
  rw [ball, mem_ball (blocks_firstThree hd)]
  simp only [firstThree, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

theorem mem_secondThree (hd : 7 ≤ d) {s : Finset ℕ} : s ∈ ball {d + 2, 0} (secondThree d) ↔
    (∀ x ∈ s, x < d + 3 ∧ x ≠ 1 ∧ x ≠ 3) ∧ ¬ {2} ∪ Ico 4 (d + 2) ⊆ s := by
  rw [ball, mem_ball (blocks_secondThree hd)]
  simp only [secondThree, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  refine and_congr_left fun _ => subset_iff_forall fun x => ?_
  simp only [verts_cons, verts_nil, mem_insert, mem_singleton, mem_Ico, mem_union, notMem_empty,
    or_false]
  omega

/-- The first ball meets the sphere in the faces that omit `a`. -/
theorem boundary_firstThree (hd : 7 ≤ d) : ∀ s ∈ ball {d + 2} (firstThree d),
    s ∈ joinBoundaries (sphereThree d) ↔ ¬ {d + 2} ⊆ s := by
  intro s hs
  rw [mem_firstThree hd] at hs
  rw [mem_sphereThree hd, singleton_subset_iff]
  refine ⟨fun h ha => absurd (h.1 _ ha) (by omega), fun ha => ⟨fun x hx => ?_, ?_, ?_⟩⟩
  · have h1 := (hs.1 x hx).1
    have h2 : x ≠ d + 2 := fun h => ha (h ▸ hx)
    omega
  · exact not_subset_of 0 (by simp) fun h => (hs.1 0 h).2 rfl
  · refine fun h => hs.2.1 (Subset.trans (fun x hx => ?_) h)
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Ico]
    omega

/-- The second ball meets the union of the sphere and the first ball in the faces that omit `a` or
`b`. -/
theorem boundary_secondThree (hd : 7 ≤ d) : ∀ s ∈ ball {d + 2, 0} (secondThree d),
    s ∈ joinBoundaries (sphereThree d) ∪ ball {d + 2} (firstThree d) ↔ ¬ {d + 2, 0} ⊆ s := by
  intro s hs
  rw [mem_secondThree hd] at hs
  rw [mem_union, mem_sphereThree hd, mem_firstThree hd,
    show {d + 2, 0} ⊆ s ↔ d + 2 ∈ s ∧ 0 ∈ s by rw [insert_subset_iff, singleton_subset_iff]]
  have n1 : 1 ∉ s := fun h => (hs.1 1 h).2.1 rfl
  have n3 : 3 ∉ s := fun h => (hs.1 3 h).2.2 rfl
  constructor
  · rintro (h | h) ⟨ha, hb⟩
    · exact absurd (h.1 _ ha) (by omega)
    · exact (h.1 0 hb).2 rfl
  · intro hab
    by_cases ha : d + 2 ∈ s
    · refine Or.inr ⟨fun x hx => ⟨(hs.1 x hx).1, ?_⟩, not_subset_of 3 (by simp) n3,
        not_subset_of 1 (by simp) n1⟩
      rintro rfl
      exact hab ⟨ha, hx⟩
    · refine Or.inl ⟨fun x hx => ?_, not_subset_of 1 (by simp) n1,
        not_subset_of 3 (by simp; omega) n3⟩
      have h1 := (hs.1 x hx).1
      have h2 : x ≠ d + 2 := fun h => ha (h ▸ hx)
      omega

theorem card_firstThree (hd : 7 ≤ d) : #({1, 2} ∪ Ico 7 (d + 2)) = d - 3 := by
  rw [card_union_of_disjoint (by simp [Finset.disjoint_left]), Nat.card_Ico,
    show #({1, 2} : Finset ℕ) = 2 from rfl]
  omega

theorem card_secondThree (hd : 7 ≤ d) : #({2} ∪ Ico 4 (d + 2)) = d - 1 := by
  rw [card_union_of_disjoint (by simp), Nat.card_Ico, card_singleton]
  omega

theorem card_coreThree (d : ℕ) : #({d + 2, 0} : Finset ℕ) = 2 := card_pair (by omega)

theorem rank_sphereThree (hd : 7 ≤ d) : rank (sphereThree d) = d := by
  simp only [rank, sphereThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.card_Ico, show #({0, 1, 2} : Finset ℕ) = 3 from rfl]
  omega

theorem rank_firstThree (hd : 7 ≤ d) : #({d + 2} : Finset ℕ) + rank (firstThree d) = d := by
  simp only [rank, firstThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    card_firstThree hd, card_singleton, show #({3, 4, 5, 6} : Finset ℕ) = 4 from rfl]
  omega

theorem rank_secondThree (hd : 7 ≤ d) : #({d + 2, 0} : Finset ℕ) + rank (secondThree d) = d := by
  simp only [rank, secondThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    card_secondThree hd, card_coreThree]
  omega

/-- The complex has an ear decomposition with two balls. -/
theorem hasEars_exampleThree (hd : 7 ≤ d) : HasEars d 2 (exampleThree d) :=
  hasEars_two (blocks_sphereThree hd) (blocks_firstThree hd) (blocks_secondThree hd)
    (rank_sphereThree hd) (rank_firstThree hd) (rank_secondThree hd) (boundary_firstThree hd)
    (boundary_secondThree hd)

theorem vertices_exampleThree (hd : 7 ≤ d) : vertices (exampleThree d) = range (d + 3) := by
  ext x
  simp only [vertices, mem_biUnion, id, mem_range, exampleThree, mem_union, mem_sphereThree hd,
    mem_firstThree hd, mem_secondThree hd]
  constructor
  · rintro ⟨s, (h | h) | h, hx⟩
    · exact (h.1 x hx).trans (by omega)
    · exact (h.1 x hx).1
    · exact (h.1 x hx).1
  · intro hx
    refine ⟨{x}, Or.inl ?_, mem_singleton_self x⟩
    by_cases h : x = d + 2
    · refine Or.inr ⟨fun y hy => ?_, not_subset_singleton (y := 3) (z := 4) x (by simp) (by simp)
        (by decide), not_subset_singleton (y := 1) (z := 2) x (by simp) (by simp) (by decide)⟩
      rw [mem_singleton] at hy
      omega
    · refine Or.inl ⟨fun y hy => ?_, not_subset_singleton (y := 0) (z := 1) x (by simp) (by simp)
        (by decide),
        not_subset_singleton (y := 3) (z := 4) x (by simp; omega) (by simp; omega) (by decide)⟩
      rw [mem_singleton] at hy
      omega

theorem card_vertices_exampleThree (hd : 7 ≤ d) : #(vertices (exampleThree d)) = d + 3 := by
  rw [vertices_exampleThree hd, card_range]

/-- The h-polynomial `[3] [d-1] + t [4] [d-3] + t^2 [d-1]`. -/
theorem hVector_exampleThree (hd : 7 ≤ d) {j : ℕ} (hj : j ≤ d) :
    hVector d (exampleThree d) j =
      (br 3 * br (d - 1) + X * br 4 * br (d - 3) + X ^ 2 * br (d - 1)).coeff j := by
  rw [exampleThree, hVector_two (blocks_sphereThree hd) (blocks_firstThree hd)
    (blocks_secondThree hd) (rank_sphereThree hd) (rank_firstThree hd) (rank_secondThree hd)
    (boundary_firstThree hd) (boundary_secondThree hd) hj]
  refine congrArg (fun p : ℤ[X] => p.coeff j) ?_
  simp only [sphereThree, firstThree, secondThree, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, card_firstThree hd, card_secondThree hd, card_coreThree, card_singleton,
    Nat.card_Ico, show #({0, 1, 2} : Finset ℕ) = 3 from rfl,
    show #({3, 4, 5, 6} : Finset ℕ) = 4 from rfl, show d + 2 - 3 = d - 1 by omega]
  ring

theorem hVector_exampleThree_eq (hd : 7 ≤ d) {j : ℕ} (hj : j ≤ d) :
    hVector d (exampleThree d) j =
      (X ^ 0 * br (d - 1)).coeff j + (X ^ 1 * br (d - 1)).coeff j +
      2 * (X ^ 2 * br (d - 1)).coeff j + (X ^ 1 * br (d - 3)).coeff j +
      (X ^ 2 * br (d - 3)).coeff j + (X ^ 3 * br (d - 3)).coeff j +
      (X ^ 4 * br (d - 3)).coeff j := by
  have h : br 3 * br (d - 1) + X * br 4 * br (d - 3) + X ^ 2 * br (d - 1) =
      X ^ 0 * br (d - 1) + X ^ 1 * br (d - 1) + C 2 * (X ^ 2 * br (d - 1)) +
      X ^ 1 * br (d - 3) + X ^ 2 * br (d - 3) + X ^ 3 * br (d - 3) + X ^ 4 * br (d - 3) := by
    rw [br_three, br_four, show (C 2 : ℤ[X]) = 2 from rfl]
    ring
  rw [hVector_exampleThree hd hj, h]
  simp only [coeff_add, coeff_C_mul]

/-- The first five and the last three entries of the h-vector. -/
theorem hVector_exampleThree_values (hd : 7 ≤ d) :
    hVector d (exampleThree d) 0 = 1 ∧ hVector d (exampleThree d) 1 = 3 ∧
    hVector d (exampleThree d) 2 = 6 ∧ hVector d (exampleThree d) 3 = 7 ∧
    hVector d (exampleThree d) 4 = 8 ∧ hVector d (exampleThree d) (d - 2) = 7 ∧
    hVector d (exampleThree d) (d - 1) = 5 ∧ hVector d (exampleThree d) d = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hVector_exampleThree_eq hd (by omega)]
  all_goals simp (disch := omega) only [coeff_eq_one, coeff_eq_zero]
  all_goals norm_num

/-- For `d = 7` the h-vector is `(1, 3, 6, 7, 8, 7, 5, 3)`. -/
theorem hVector_exampleThree_seven :
    (List.range 8).map (hVector 7 (exampleThree 7)) = [1, 3, 6, 7, 8, 7, 5, 3] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hVector_exampleThree_values (d := 7) le_rfl
  simp only [Nat.reduceSub] at h5 h6
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7]

/-- The h-vector is not a pure O-sequence. -/
theorem not_isPureOSequence_exampleThree (hd : 7 ≤ d) :
    ¬ IsPureOSequence d (hVector d (exampleThree d)) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hVector_exampleThree_values hd
  exact not_isPureOSequence_three hd h1 h2 h3 h4 h5 h6 h7

/-- `D` and `{a} ∪ K` are minimal nonfaces, and their union without `v` is a face. -/
theorem not_circuitElimination_exampleThree (hd : 7 ≤ d) :
    ¬ CircuitElimination (exampleThree d) := by
  intro h
  have hmem : ∀ s, s ∈ exampleThree d ↔ _ := fun s => by
    rw [exampleThree, mem_union, mem_union, mem_sphereThree hd, mem_firstThree hd,
      mem_secondThree hd]
  refine h (Ico 3 (d + 2)) {d + 2, 3, 4, 5, 6} ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ 3 (by simp; omega) ?_
  · rw [vertices_exampleThree hd]
    intro x
    simp only [mem_Ico, mem_range]
    omega
  · rw [hmem]
    rintro ((h | h) | h)
    · exact h.2.2 Subset.rfl
    · refine h.2.1 fun x => ?_
      simp only [mem_insert, mem_singleton, mem_Ico]
      omega
    · exact (h.1 3 (by simp; omega)).2.2 rfl
  · intro t ht
    obtain ⟨hts, x, hx, hxt⟩ := mem_and_exists_of_ssubset ht
    simp only [mem_Ico] at hts
    rw [hmem]
    exact Or.inl (Or.inl ⟨fun y hy => (hts y hy).2,
      not_subset_of 0 (by simp) fun h => absurd (hts 0 h).1 (by omega), not_subset_of x hx hxt⟩)
  · rw [vertices_exampleThree hd]
    intro x
    simp only [mem_insert, mem_singleton, mem_range]
    omega
  · rw [hmem]
    rintro ((h | h) | h)
    · exact absurd (h.1 (d + 2) (by simp)) (by omega)
    · refine h.2.1 fun x => ?_
      simp only [mem_insert, mem_singleton]
      omega
    · exact (h.1 3 (by simp)).2.2 rfl
  · intro t ht
    obtain ⟨hts, x, hx, hxt⟩ := mem_and_exists_of_ssubset ht
    simp only [mem_insert, mem_singleton] at hts hx
    have hn : ∀ y, y ≠ d + 2 → y < 3 ∨ 6 < y → y ∉ t := fun y h1 h2 h3 => by
      have := hts y h3
      omega
    rw [hmem]
    by_cases hxa : x = d + 2
    · subst hxa
      refine Or.inl (Or.inl ⟨fun y hy => ?_, not_subset_of 0 (by simp) (hn 0 (by omega) (by omega)),
        not_subset_of 7 (by simp; omega) (hn 7 (by omega) (by omega))⟩)
      have h1 : y ≠ d + 2 := fun h => hxt (h ▸ hy)
      have := hts y hy
      omega
    · refine Or.inl (Or.inr ⟨fun y hy => ?_, not_subset_of x ?_ hxt,
        not_subset_of 1 (by simp) (hn 1 (by omega) (by omega))⟩)
      · have := hts y hy
        omega
      · simp only [mem_insert, mem_singleton]
        omega
  · intro h1
    have h2 : d + 2 ∈ Ico 3 (d + 2) := h1 ▸ (by simp)
    simp at h2
  · rw [hmem]
    refine Or.inl (Or.inr ⟨fun y hy => ?_, not_subset_of 3 (by simp) ?_,
      not_subset_of 1 (by simp) ?_⟩)
    · simp only [mem_erase, mem_union, mem_insert, mem_singleton, mem_Ico] at hy
      omega
    · simp
    · simp only [mem_erase, mem_union, mem_insert, mem_singleton, mem_Ico]
      omega

end Three

end PsEarPurity
