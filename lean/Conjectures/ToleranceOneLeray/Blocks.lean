import Conjectures.ToleranceOneLeray.Product

/-!
# Joins of boundaries of simplices

For disjoint sets `P i` the join of the boundaries of the simplices on these sets carries a cycle.
Its value is nonzero exactly on the sets that omit one point of every `P i`.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- The sets `P i` without the point `x i`, for `i ∈ T`. -/
def omitted {ι : Type*} (P : ι → Finset V) (T : Finset ι) (x : ι → V) : Finset V :=
  T.biUnion fun i => (P i).erase (x i)

/-- `ω` is a cycle, and its support consists of the unions of the sets `P i` without one point. -/
structure IsBlockCycle [LinearOrder V] {ι : Type*} (P : ι → Finset V) (T : Finset ι)
    (ω : Finset V → k) : Prop where
  cycle : boundary (sg k V) ω = 0
  supp : ∀ F, ω F ≠ 0 → ∃ x : ι → V, (∀ i ∈ T, x i ∈ P i) ∧ F = omitted P T x
  ne_zero : ∀ x : ι → V, (∀ i ∈ T, x i ∈ P i) → ω (omitted P T x) ≠ 0

omit [Fintype V] in
theorem omitted_subset {ι : Type*} (P : ι → Finset V) (T : Finset ι) (x : ι → V) :
    omitted P T x ⊆ T.biUnion P := biUnion_mono fun _ _ => erase_subset _ _

omit [Fintype V] in
theorem omitted_congr {ι : Type*} (P : ι → Finset V) (T : Finset ι) {x y : ι → V}
    (h : ∀ i ∈ T, x i = y i) : omitted P T x = omitted P T y :=
  biUnion_congr rfl fun i hi => by rw [h i hi]

theorem totalBd_mul (ε : V → Finset V → k) (f g : Finset V → k) (A G : Finset V) :
    totalBd ε (fun A G => f A * g G) A G =
      boundary ε f A * g G + (-1) ^ #A * (f A * boundary ε g G) := by
  change boundary ε (fun A' => f A' * g G) A + (-1) ^ #A * boundary ε (fun G' => f A * g G') G = _
  simp only [boundary_apply, sum_mul, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem boundary_single {ε : V → Finset V → k} (hε : Inc ε) (P A : Finset V) :
    boundary ε (Pi.single P 1) A ≠ 0 ↔ ∃ x ∈ P, A = P.erase x := by
  constructor
  · intro h
    by_contra h'
    refine h (boundary_eq_zero fun u hu => Pi.single_eq_of_ne ?_ _)
    rintro rfl
    exact h' ⟨u, mem_insert_self _ _, (erase_insert hu).symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [boundary_apply, sum_eq_single x]
    · rw [insert_erase hx, Pi.single_eq_same, mul_one]
      exact hε.ne _ _ (notMem_erase _ _)
    · intro u hu hux
      rw [Pi.single_eq_of_ne, mul_zero]
      intro h
      have := mem_insert_self u (P.erase x)
      rw [h] at this
      exact (mem_compl.mp hu) (mem_erase.mpr ⟨hux, this⟩)
    · simp

/-- One more block: the new cycle is the boundary of a chain `β` that contains the whole block. -/
theorem exists_block_insert [LinearOrder V] {ι : Type*} [DecidableEq ι] {P : ι → Finset V}
    {T : Finset ι} {i : ι} (hi : i ∉ T) (hP : ∀ j ∈ T, Disjoint (P i) (P j)) {ω : Finset V → k}
    (hω : IsBlockCycle P T ω) :
    ∃ β : Finset V → k, IsBlockCycle P (insert i T) (boundary (sg k V) β) ∧
      ∀ F, β F ≠ 0 → ∃ x : ι → V, (∀ j ∈ T, x j ∈ P j) ∧ F = P i ∪ omitted P T x := by
  have hd : ∀ x, Disjoint (omitted P T x) (P i) := fun x =>
    ((disjoint_biUnion_right _ _ _).mpr hP).symm.mono_left (omitted_subset P T x)
  have hins : ∀ x : ι → V, omitted P (insert i T) x = (P i).erase (x i) ∪ omitted P T x :=
    fun x => biUnion_insert
  have hcut : ∀ A x, A ⊆ P i → (A ∪ omitted P T x) ∩ P i = A ∧
      (A ∪ omitted P T x) \ P i = omitted P T x := fun A x hA => by
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hA, disjoint_iff_inter_eq_empty.mp (hd x),
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hA, empty_union,
        sdiff_eq_self_of_disjoint (hd x)]
  let p : Finset V → Finset V → k := fun A G => (Pi.single (P i) 1 : Finset V → k) A * ω G
  have hp : ∀ A G, p A G ≠ 0 → A = P i ∧ ω G ≠ 0 := fun A G h => by
    refine ⟨?_, right_ne_zero_of_mul h⟩
    by_contra h'
    exact h (by simp [p, h'])
  have hb : boundary (sg k V) (cross (sg k V) (P i) p) = cross (sg k V) (P i)
      fun A G => boundary (sg k V) (Pi.single (P i) 1) A * ω G := by
    rw [boundary_cross]
    · congr 1
      funext A G
      rw [totalBd_mul, hω.cycle]; simp
    · intro A G h
      obtain ⟨rfl, h2⟩ := hp A G h
      obtain ⟨x, -, rfl⟩ := hω.supp G h2
      exact ⟨subset_rfl, hd x⟩
  refine ⟨cross (sg k V) (P i) p, ⟨boundary_boundary inc_sg _, fun F hF => ?_, fun x hx => ?_⟩,
    fun F hF => ?_⟩
  · rw [hb] at hF
    have h1 := right_ne_zero_of_mul hF
    obtain ⟨y, hy, h2⟩ := (boundary_single inc_sg _ _).mp (left_ne_zero_of_mul h1)
    obtain ⟨x, hx, h3⟩ := hω.supp _ (right_ne_zero_of_mul h1)
    have hne : ∀ j ∈ T, j ≠ i := fun j hj e => hi (e ▸ hj)
    refine ⟨Function.update x i y, fun j hj => ?_, ?_⟩
    · rcases mem_insert.mp hj with rfl | hj
      · simpa using hy
      · rw [Function.update_of_ne (hne j hj)]; exact hx j hj
    · rw [hins, Function.update_self, ← h2,
        omitted_congr P T (y := x) fun j hj => Function.update_of_ne (hne j hj) _ _, ← h3,
        union_comm, sdiff_union_inter]
  · rw [hb, hins, cross, (hcut _ x (erase_subset _ _)).1, (hcut _ x (erase_subset _ _)).2]
    refine mul_ne_zero (crossSign_ne_zero _ _) (mul_ne_zero ?_ ?_)
    · exact (boundary_single inc_sg _ _).mpr ⟨x i, hx i (mem_insert_self _ _), rfl⟩
    · exact hω.ne_zero x fun j hj => hx j (mem_insert_of_mem hj)
  · obtain ⟨h1, h2⟩ := hp _ _ (right_ne_zero_of_mul hF)
    obtain ⟨x, hx, h3⟩ := hω.supp _ h2
    exact ⟨x, hx, by rw [← h1, ← h3, union_comm, sdiff_union_inter]⟩

theorem exists_blockCycle [LinearOrder V] {ι : Type*} [DecidableEq ι] {P : ι → Finset V}
    (x₀ : ι → V) (T : Finset ι) (hP : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (P i) (P j)) :
    ∃ ω : Finset V → k, IsBlockCycle P T ω := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨Pi.single ∅ 1, ⟨funext fun F => boundary_eq_zero fun u _ => ?_, fun F hF => ?_, ?_⟩⟩
    · simp
    · have : F = ∅ := by by_contra h; simp [h] at hF
      exact ⟨x₀, by simp, by simp [this, omitted]⟩
    · intro x _; simp [omitted]
  | insert i T hi ih =>
    obtain ⟨ω, hω⟩ := ih fun a ha b hb => hP a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    obtain ⟨β, hβ, -⟩ := exists_block_insert hi (fun j hj => hP i (mem_insert_self _ _) j
      (mem_insert_of_mem hj) fun e => hi (e ▸ hj)) hω
    exact ⟨_, hβ⟩

omit [Fintype V] in
theorem card_omitted {ι : Type*} [DecidableEq ι] {P : ι → Finset V} {T : Finset ι}
    (hP : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (P i) (P j)) {x : ι → V} (hx : ∀ i ∈ T, x i ∈ P i) :
    #(omitted P T x) = ∑ i ∈ T, (#(P i) - 1) := by
  rw [omitted, card_biUnion fun i hi j hj hij =>
    (hP i hi j hj hij).mono (erase_subset _ _) (erase_subset _ _)]
  exact sum_congr rfl fun i hi => card_erase_of_mem (hx i hi)

end ToleranceOneLeray
