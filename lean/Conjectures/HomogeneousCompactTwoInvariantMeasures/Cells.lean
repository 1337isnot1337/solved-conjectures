import Conjectures.HomogeneousCompactTwoInvariantMeasures.Clopen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# The Cantor set `B`, its cells and the types of the cells

`B` is the product `{0,1} × ∏ n, {0, …, 2 ^ (n + 2)}`. The cell `cell n x` of level `n` is the set
of all points that agree with `x` in the coordinates `0, …, n`, and `ty n x` is its type. A cell of
level `n` contains `K n = 2 ^ (n + 2)` cells of level `n + 1` of the same type and one of the other
type. Numbers `c n s` that satisfy the corresponding recursion are the values of a measure on the
cells (`exists_measure_of_rec`).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HomogeneousCompactTwoInvariantMeasures

/-- A cell of level `n` contains `K n` cells of level `n + 1` of the same type. This is `k_{n+1}` in
the written proof. -/
def K (n : ℕ) : ℕ := 2 ^ (n + 2)

lemma four_le_K (n : ℕ) : 4 ≤ K n := by
  unfold K
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The number of values of the coordinate `n`. -/
def width : ℕ → ℕ
  | 0 => 2
  | n + 1 => K n + 1

instance neZero_width : ∀ n, NeZero (width n)
  | 0 => ⟨by simp [width]⟩
  | _ + 1 => ⟨by simp [width]⟩

/-- The Cantor set of the construction. -/
abbrev B : Type := ∀ n, Fin (width n)

instance : ZeroDimensionalSpace B := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (PiNat.isTopologicalBasis_cylinders fun n ↦ Fin (width n))
  rintro s ⟨x, n, rfl⟩
  refine ⟨?_, PiNat.isOpen_cylinder _ x n⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun i _ ↦ isClosed_discrete _

/-- The type of the cell of level `n` that contains `x`. -/
def ty : ℕ → B → Bool
  | 0, x => decide (x 0 ≠ 0)
  | n + 1, x => xor (ty n x) (decide (x (n + 1) = 0))

/-- The cell of level `n` that contains `x`. -/
def cell (n : ℕ) (x : B) : Set B := {y | ∀ i ≤ n, y i = x i}

lemma mem_cell_self (n : ℕ) (x : B) : x ∈ cell n x := fun _ _ ↦ rfl

lemma mem_cell_comm {n : ℕ} {x y : B} : y ∈ cell n x ↔ x ∈ cell n y :=
  ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩

lemma cell_eq_of_mem {n : ℕ} {x y : B} (h : y ∈ cell n x) : cell n y = cell n x := by
  ext z
  exact ⟨fun hz i hi ↦ (hz i hi).trans (h i hi), fun hz i hi ↦ (hz i hi).trans (h i hi).symm⟩

lemma cell_anti {m n : ℕ} (h : m ≤ n) (x : B) : cell n x ⊆ cell m x :=
  fun _ hy i hi ↦ hy i (hi.trans h)

lemma cell_eq_cylinder (n : ℕ) (x : B) : cell n x = PiNat.cylinder x (n + 1) := by
  ext y
  simp [cell, PiNat.cylinder]

lemma isClopen_cell (n : ℕ) (x : B) : IsClopen (cell n x) := by
  rw [cell_eq_cylinder]
  refine ⟨?_, PiNat.isOpen_cylinder _ x _⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun i _ ↦ isClosed_discrete _

lemma cell_mem_nhds (n : ℕ) (x : B) : cell n x ∈ 𝓝 x :=
  (isClopen_cell n x).isOpen.mem_nhds (mem_cell_self n x)

lemma exists_cell_subset {x : B} {U : Set B} (hU : U ∈ 𝓝 x) : ∃ n, cell n x ⊆ U := by
  obtain ⟨V, ⟨y, n, rfl⟩, hx, hV⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun n ↦ Fin (width n)).mem_nhds_iff.1 hU
  refine ⟨n, fun z hz ↦ hV ?_⟩
  exact fun i hi ↦ (hz i hi.le).trans (hx i hi)

lemma nhds_hasBasis_cell (x : B) : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) fun n ↦ cell n x :=
  ⟨fun _ ↦ ⟨fun h ↦ (exists_cell_subset h).imp fun _ hn ↦ ⟨trivial, hn⟩,
    fun ⟨n, _, hn⟩ ↦ mem_of_superset (cell_mem_nhds n x) hn⟩⟩

lemma exists_cell_notMem {x y : B} (h : x ≠ y) : ∃ n, y ∉ cell n x := by
  obtain ⟨n, hn⟩ := exists_cell_subset (isOpen_compl_singleton.mem_nhds h : ({y}ᶜ : Set B) ∈ 𝓝 x)
  exact ⟨n, fun hy ↦ hn hy rfl⟩

lemma ty_eq_of_mem {n : ℕ} {x y : B} (h : y ∈ cell n x) : ty n y = ty n x := by
  induction n with
  | zero => simp [ty, h 0 le_rfl]
  | succ n ih => rw [ty, ty, ih (cell_anti n.le_succ x h), h (n + 1) le_rfl]

/-- `U` is a union of cells of level `n`. -/
def Sat (n : ℕ) (U : Set B) : Prop := ∀ x ∈ U, cell n x ⊆ U

lemma Sat.mono {m n : ℕ} (h : m ≤ n) {U : Set B} (hU : Sat m U) : Sat n U :=
  fun x hx ↦ (cell_anti h x).trans (hU x hx)

lemma Sat.mem_iff {n : ℕ} {U : Set B} (hU : Sat n U) {x y : B} (h : y ∈ cell n x) :
    y ∈ U ↔ x ∈ U :=
  ⟨fun hy ↦ hU y hy (mem_cell_comm.1 h), fun hx ↦ hU x hx h⟩

lemma sat_cell (n : ℕ) (x : B) : Sat n (cell n x) := fun _ hy ↦ (cell_eq_of_mem hy).subset

lemma Sat.isOpen {n : ℕ} {U : Set B} (hU : Sat n U) : IsOpen U :=
  isOpen_iff_mem_nhds.2 fun x hx ↦ mem_of_superset (cell_mem_nhds n x) (hU x hx)

lemma Sat.compl {n : ℕ} {U : Set B} (hU : Sat n U) : Sat n Uᶜ :=
  fun _ hx _ hy hy' ↦ hx ((hU.mem_iff hy).1 hy')

lemma Sat.isClopen {n : ℕ} {U : Set B} (hU : Sat n U) : IsClopen U :=
  ⟨⟨hU.compl.isOpen⟩, hU.isOpen⟩

/-- Every clopen set is a union of cells of level `n` for all large `n`. -/
lemma exists_sat {U : Set B} (hU : IsClopen U) : ∃ n, Sat n U := by
  have h1 : ∀ x : B, ∃ n, (x ∈ U ∧ cell n x ⊆ U) ∨ (x ∉ U ∧ cell n x ⊆ Uᶜ) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := exists_cell_subset (hU.isOpen.mem_nhds hx)
      exact ⟨n, Or.inl ⟨hx, hn⟩⟩
    · obtain ⟨n, hn⟩ := exists_cell_subset (hU.compl.isOpen.mem_nhds hx)
      exact ⟨n, Or.inr ⟨hx, hn⟩⟩
  choose N hN using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ cell (N x) x)
    fun x _ ↦ cell_mem_nhds _ x
  refine ⟨t.sup N, fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  have hy' : y ∈ cell (N z) z := fun i hi ↦
    (hy i (hi.trans (Finset.le_sup (f := N) hz))).trans (hxz i hi)
  rcases hN z with h | h
  · exact h.2 hy'
  · exact absurd hx (h.2 hxz)

/-! ### Representatives of the cells -/

/-- The point with the coordinates of `r` up to `n` and the coordinates of `x` after `n`. -/
def glue (n : ℕ) (r x : B) : B := fun i ↦ if i ≤ n then r i else x i

lemma glue_mem_cell (n : ℕ) (r x : B) : glue n r x ∈ cell n r := fun i hi ↦ by simp [glue, hi]

lemma glue_of_lt {n i : ℕ} (h : n < i) (r x : B) : glue n r x i = x i := by simp [glue, h]

/-- The representatives of the cells of level `n`: the points whose coordinates after `n` vanish. -/
def Rep (n : ℕ) : Type := {r : B // ∀ i, n < i → r i = 0}

/-- The representative of the cell of level `n` that contains `x`. -/
def rp (n : ℕ) (x : B) : Rep n := ⟨glue n x 0, fun _ hi ↦ glue_of_lt hi _ _⟩

lemma rp_mem_cell (n : ℕ) (x : B) : (rp n x).1 ∈ cell n x := glue_mem_cell n x 0

lemma rp_eq_iff {n : ℕ} {x : B} {r : Rep n} : rp n x = r ↔ x ∈ cell n r.1 := by
  constructor
  · rintro rfl
    exact mem_cell_comm.1 (rp_mem_cell n x)
  · intro h
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i ≤ n
    · rw [rp_mem_cell n x i hi, h i hi]
    · rw [(rp n x).2 i (not_le.1 hi), r.2 i (not_le.1 hi)]

lemma rp_eq_rp_iff {n : ℕ} {x y : B} : rp n x = rp n y ↔ x ∈ cell n y := by
  rw [rp_eq_iff, cell_eq_of_mem (rp_mem_cell n y)]

lemma rp_val {n : ℕ} (r : Rep n) : rp n r.1 = r := rp_eq_iff.2 (mem_cell_self _ _)

instance (n : ℕ) : Finite (Rep n) := by
  refine Finite.of_injective (fun (r : Rep n) (i : Fin (n + 1)) ↦ r.1 i) fun r s h ↦ ?_
  refine Subtype.ext (funext fun i ↦ ?_)
  by_cases hi : i ≤ n
  · exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [r.2 i (not_le.1 hi), s.2 i (not_le.1 hi)]

noncomputable instance (n : ℕ) : Fintype (Rep n) := Fintype.ofFinite _

noncomputable instance (n : ℕ) : DecidableEq (Rep n) := Classical.decEq _

/-- A cell of level `n + 1` is a cell of level `n` with a value of the coordinate `n + 1`. -/
def repEquiv (n : ℕ) : Rep n × Fin (width (n + 1)) ≃ Rep (n + 1) where
  toFun p := ⟨Function.update p.1.1 (n + 1) p.2, fun i hi ↦ by
    rw [Function.update_of_ne (by omega)]
    exact p.1.2 i (by omega)⟩
  invFun s := (rp n s.1, s.1 (n + 1))
  left_inv p := by
    refine Prod.ext (rp_eq_iff.2 fun i hi ↦ ?_) ?_
    · exact Function.update_of_ne (by omega) _ _
    · exact Function.update_self _ _ _
  right_inv s := by
    refine Subtype.ext (funext fun i ↦ ?_)
    rcases lt_trichotomy i (n + 1) with h | rfl | h
    · refine (Function.update_of_ne h.ne _ _).trans ?_
      exact rp_mem_cell n s.1 i (by omega)
    · exact Function.update_self _ _ _
    · refine (Function.update_of_ne h.ne' _ _).trans ?_
      rw [s.2 i h]
      exact (rp n s.1).2 i (by omega)

lemma repEquiv_mem_cell (n : ℕ) (r : Rep n) (j : Fin (width (n + 1))) :
    (repEquiv n (r, j)).1 ∈ cell n r.1 :=
  fun i hi ↦ Function.update_of_ne (by omega) _ _

lemma ty_repEquiv (n : ℕ) (r : Rep n) (j : Fin (width (n + 1))) :
    ty (n + 1) (repEquiv n (r, j)).1 = xor (ty n r.1) (decide (j = 0)) := by
  rw [ty, ty_eq_of_mem (repEquiv_mem_cell n r j)]
  congr 2
  have h : (repEquiv n (r, j)).1 (n + 1) = j := Function.update_self _ _ _
  rw [h]

/-- The sum over the subcells of a cell. -/
lemma sum_subcells (n : ℕ) (r : Rep n) (c : Bool → ℝ) :
    ∑ j, c (ty (n + 1) (repEquiv n (r, j)).1) = K n * c (ty n r.1) + c (!ty n r.1) := by
  simp_rw [ty_repEquiv]
  change ∑ j : Fin (K n + 1), c (xor (ty n r.1) (decide (j = 0))) = _
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, add_comm]

/-! ### Measures with given values on cells -/

open Classical in
/-- The sum of the values `c (type)` over the cells of level `n` that are contained in `U`. -/
noncomputable def tot (c : Bool → ℝ) (n : ℕ) (U : Set B) : ℝ :=
  ∑ r : Rep n, if r.1 ∈ U then c (ty n r.1) else 0

/-- The recursion for the values of a measure on the cells. -/
def IsRec (c : ℕ → Bool → ℝ) : Prop := ∀ n s, c n s = K n * c (n + 1) s + c (n + 1) (!s)

lemma tot_subcells (c : Bool → ℝ) {n : ℕ} {U : Set B} (hU : Sat n U) :
    tot c (n + 1) U = tot (fun s ↦ K n * c s + c (!s)) n U := by
  classical
  rw [tot, tot, ← (repEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hU.mem_iff (repEquiv_mem_cell n r _)]
  split_ifs
  · rw [sum_subcells]
  · simp

lemma tot_succ {c : ℕ → Bool → ℝ} (hc : IsRec c) {n : ℕ} {U : Set B} (hU : Sat n U) :
    tot (c (n + 1)) (n + 1) U = tot (c n) n U := by
  rw [tot_subcells _ hU, ← show c n = _ from funext (hc n)]

lemma tot_eq {c : ℕ → Bool → ℝ} (hc : IsRec c) {m n : ℕ} (h : m ≤ n) {U : Set B} (hU : Sat m U) :
    tot (c n) n U = tot (c m) m U := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [tot_succ hc (hU.mono hn), ih]

lemma tot_union (c : Bool → ℝ) (n : ℕ) {U V : Set B} (h : Disjoint U V) :
    tot c n (U ∪ V) = tot c n U + tot c n V := by
  classical
  rw [tot, tot, tot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h1 : r.1 ∈ U
  · simp [h1, disjoint_left.1 h h1]
  · simp [h1]

lemma tot_nonneg {c : Bool → ℝ} (hc : ∀ s, 0 ≤ c s) (n : ℕ) (U : Set B) : 0 ≤ tot c n U := by
  classical
  exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> simp [hc]

lemma tot_cell (c : Bool → ℝ) (n : ℕ) (x : B) : tot c n (cell n x) = c (ty n x) := by
  classical
  rw [tot, Finset.sum_eq_single (rp n x)]
  · rw [ite_eq_left (rp_mem_cell n x), ty_eq_of_mem (rp_mem_cell n x)]
  · intro r _ hr
    rw [ite_eq_right]
    exact fun h ↦ hr (rp_eq_iff.2 (mem_cell_comm.1 h)).symm
  · simp

/-- If the measure of a cell of level `n` depends only on its type, then the measure of a union of
such cells is a sum. -/
lemma measureReal_eq_tot {μ : Measure B} [IsFiniteMeasure μ] {c : Bool → ℝ} {n : ℕ}
    (h : ∀ x, μ.real (cell n x) = c (ty n x)) {U : Set B} (hU : Sat n U) :
    μ.real U = tot c n U := by
  classical
  have h1 : U = ⋃ r ∈ Finset.univ.filter (fun r : Rep n ↦ r.1 ∈ U), cell n r.1 := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun hx ↦ ⟨rp n x, hU x hx (rp_mem_cell n x), mem_cell_comm.1 (rp_mem_cell n x)⟩, ?_⟩
    rintro ⟨r, hr, hx⟩
    exact hU _ hr hx
  conv_lhs => rw [h1]
  rw [measureReal_biUnion_finset, Finset.sum_filter, tot]
  · exact Finset.sum_congr rfl fun r _ ↦ by rw [h]
  · intro r _ s _ hrs
    exact disjoint_left.2 fun x hx hx' ↦ hrs ((rp_eq_iff.2 hx).symm.trans (rp_eq_iff.2 hx'))
  · exact fun r _ ↦ (isClopen_cell n r.1).isOpen.measurableSet

/-- Finite Borel measures on `B` are regular. -/
instance regular_of_finite (μ : Measure B) [IsFiniteMeasure μ] : μ.Regular := by
  let := metrizableSpaceMetric B
  infer_instance

/-- Two finite measures on `B` that agree on all cells of large level are equal. -/
lemma ext_of_cell {μ ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N : ℕ)
    {c : ℕ → Bool → ℝ} (h1 : ∀ n ≥ N, ∀ x, μ.real (cell n x) = c n (ty n x))
    (h2 : ∀ n ≥ N, ∀ x, ν.real (cell n x) = c n (ty n x)) : μ = ν := by
  refine ext_of_clopen fun V hV ↦ ?_
  obtain ⟨n, hn⟩ := exists_sat hV
  have hn' := hn.mono (le_max_left n N)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (measureReal_eq_tot (h1 _ (le_max_right n N)) hn').trans
    (measureReal_eq_tot (h2 _ (le_max_right n N)) hn').symm

/-- Nonnegative numbers that satisfy the recursion are the values of a measure on the cells. -/
theorem exists_measure_of_rec {c : ℕ → Bool → ℝ} (hc : IsRec c) (h0 : ∀ n s, 0 ≤ c n s) :
    ∃ μ : Measure B, IsFiniteMeasure μ ∧ ∀ n x, μ.real (cell n x) = c n (ty n x) := by
  classical
  let F : Set B → ℝ≥0 := fun U ↦
    if h : ∃ n, Sat n U then (tot (c h.choose) h.choose U).toNNReal else 0
  have hF : ∀ n U, Sat n U → F U = (tot (c n) n U).toNNReal := by
    intro n U hU
    have h : ∃ n, Sat n U := ⟨n, hU⟩
    simp only [F, dite_eq_left h]
    rw [← tot_eq hc (le_max_left n h.choose) hU,
      ← tot_eq hc (le_max_right n h.choose) h.choose_spec]
  obtain ⟨μ, h1, h2⟩ := exists_regular_of_clopen F (by
    intro U V hU hV hUV
    obtain ⟨m, hm⟩ := exists_sat hU
    obtain ⟨n, hn⟩ := exists_sat hV
    have hm' := hm.mono (le_max_left m n)
    have hn' := hn.mono (le_max_right m n)
    have hs : Sat (max m n) (U ∪ V) := by
      rintro x (hx | hx)
      · exact (hm' x hx).trans subset_union_left
      · exact (hn' x hx).trans subset_union_right
    rw [hF _ _ hs, hF _ _ hm', hF _ _ hn', tot_union _ _ hUV,
      Real.toNNReal_add (tot_nonneg (h0 _) _ _) (tot_nonneg (h0 _) _ _)])
  refine ⟨μ, ⟨by rw [h2 _ isClopen_univ]; exact ENNReal.coe_lt_top⟩, fun n x ↦ ?_⟩
  rw [Measure.real, h2 _ (isClopen_cell n x), hF n _ (sat_cell n x), tot_cell]
  simp [h0]

end HomogeneousCompactTwoInvariantMeasures
