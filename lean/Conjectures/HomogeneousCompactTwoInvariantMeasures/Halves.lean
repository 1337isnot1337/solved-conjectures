import Conjectures.HomogeneousCompactTwoInvariantMeasures.Group

/-!
# The two halves at a point

Lemma 2 of the written proof: for every point `x` of `B` the complement of `x` is divided into two
open sets `Lft x` and `(Lft x ∪ {x})ᶜ`. Both have `x` in their closure, both have values in the
group `Gam`, and the elements of `Λ` respect these halves near the points. The predicate `Side x S`
collects the properties of a half that are used later. The complement of `x` also has them.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HomogeneousCompactTwoInvariantMeasures

/-- `S` is a set with `x ∉ S` that is clopen away from `x`, has `x` in its closure, and whose parts
near `x` have values in the group `Gam`. -/
structure Side (x : B) (S : Set B) : Prop where
  notMem : x ∉ S
  clopen : ∀ n, IsClopen (S \ cell n x)
  nonempty : ∀ n, (S ∩ cell n x).Nonempty
  val : ∀ n, v (S ∩ cell n x) ∈ Gam

lemma Side.isOpen {x : B} {S : Set B} (h : Side x S) : IsOpen S := by
  have : S = ⋃ n, S \ cell n x := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_cell_notMem (x := x) (y := y) (by rintro rfl; exact h.notMem hy)
      exact mem_iUnion.2 ⟨n, hy, hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      exact hn.1
  rw [this]
  exact isOpen_iUnion fun n ↦ (h.clopen n).isOpen

lemma v_union {E F : Set B} (h : Disjoint E F) (hF : MeasurableSet F) : v (E ∪ F) = v E + v F :=
  funext fun _ ↦ measureReal_union h hF

lemma v_inter_add_diff (E : Set B) {F : Set B} (hF : MeasurableSet F) :
    v (E ∩ F) + v (E \ F) = v E :=
  funext fun _ ↦ measureReal_inter_add_sdiff hF

lemma measurableSet_cell (n : ℕ) (x : B) : MeasurableSet (cell n x) :=
  (isClopen_cell n x).isOpen.measurableSet

/-- It is enough to check the properties of a side at large levels. -/
lemma Side.of_large {x : B} {S : Set B} (N : ℕ) (h0 : x ∉ S)
    (h1 : ∀ n ≥ N, IsClopen (S \ cell n x)) (h2 : ∀ n ≥ N, (S ∩ cell n x).Nonempty)
    (h3 : ∀ n ≥ N, v (S ∩ cell n x) ∈ Gam) : Side x S := by
  have h4 : ∀ n, S ∩ cell n x = S ∩ cell (max n N) x ∪ (S \ cell (max n N) x) ∩ cell n x := by
    intro n
    have := cell_anti (le_max_left n N) x
    ext y
    by_cases hy : y ∈ cell (max n N) x
    · simp [hy, this hy]
    · simp [hy]
  refine ⟨h0, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have : S \ cell n x = (S \ cell (max n N) x) \ cell n x := by
      have := cell_anti (le_max_left n N) x
      ext y
      exact ⟨fun hy ↦ ⟨⟨hy.1, fun h ↦ hy.2 (this h)⟩, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
    rw [this]
    exact (h1 _ (le_max_right n N)).diff (isClopen_cell n x)
  · exact (h2 _ (le_max_right n N)).mono
      (inter_subset_inter_right _ (cell_anti (le_max_left n N) x))
  · have h5 := (h1 _ (le_max_right n N)).inter (isClopen_cell n x)
    rw [h4, v_union _ h5.isOpen.measurableSet]
    · exact Gam.add_mem (h3 _ (le_max_right n N)) (v_mem_Gam h5)
    · exact disjoint_left.2 fun y hy hy' ↦ hy'.1.2 hy.2

lemma v_singleton (x : B) : v {x} = 0 :=
  funext fun t ↦ by rw [v, Measure.real, measure_singleton_m]; rfl

lemma v_diff_singleton (E : Set B) (x : B) : v (E \ {x}) = v E := by
  have h1 := v_inter_add_diff E (measurableSet_singleton x)
  have h2 : v (E ∩ {x}) = 0 := funext fun t ↦
    le_antisymm ((v_mono inter_subset_right t).trans_eq (congrFun (v_singleton x) t))
      measureReal_nonneg
  rwa [h2, zero_add] at h1

/-- Every cell contains a point outside the next cell. -/
lemma exists_mem_diff (n : ℕ) (x : B) : ∃ y ∈ cell n x, y ∉ cell (n + 1) x := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (width (n + 1)), j ≠ x (n + 1) := by
    have : Nontrivial (Fin (width (n + 1))) := Fin.nontrivial_iff_two_le.2 (by
      have := four_le_K n
      simp only [width]
      omega)
    exact exists_ne _
  refine ⟨Function.update x (n + 1) j, fun i hi ↦ Function.update_of_ne (by omega) _ _, fun h ↦ ?_⟩
  exact hj (by simpa using h (n + 1) le_rfl)

/-- The complement of a point is a side. -/
lemma side_compl (x : B) : Side x {x}ᶜ := by
  refine ⟨by simp, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have : {x}ᶜ \ cell n x = (cell n x)ᶜ := by
      ext y
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rintro rfl
      exact h (mem_cell_self n y)
    rw [this]
    exact (isClopen_cell n x).compl
  · obtain ⟨y, hy, hy'⟩ := exists_mem_diff n x
    refine ⟨y, ?_, hy⟩
    rintro rfl
    exact hy' (mem_cell_self _ _)
  · have : {x}ᶜ ∩ cell n x = cell n x \ {x} := by
      ext y
      simp [and_comm]
    rw [this, v_diff_singleton]
    exact v_mem_Gam (isClopen_cell n x)

/-- The construction of the halves at one point. -/
lemma exists_half (x : B) : ∃ L, Side x L ∧ Side x (L ∪ {x})ᶜ := by
  have h1 : ∀ n, ∃ k > n, ∀ t, v (cell k x) t < v (cell n x \ cell (n + 1) x) t := by
    intro n
    have h2 : ∀ t, 0 < v (cell n x \ cell (n + 1) x) t := by
      obtain ⟨y, hy, hy'⟩ := exists_mem_diff n x
      exact v_pos ((isClopen_cell n x).diff (isClopen_cell _ x)).isOpen ⟨y, hy, hy'⟩
    have h3 : ∀ t, ∀ᶠ k in atTop, v (cell k x) t < v (cell n x \ cell (n + 1) x) t := fun t ↦
      (tendsto_a.eventually_lt_const (h2 t)).mono fun k hk ↦ (v_cell_le k x t).trans_lt hk
    obtain ⟨k, hk1, hk2, hk3⟩ := ((eventually_gt_atTop n).and ((h3 false).and (h3 true))).exists
    exact ⟨k, hk1, fun t ↦ by cases t <;> assumption⟩
  choose f hf hf' using h1
  let p : ℕ → ℕ := fun j ↦ f^[j] 0
  have hp : ∀ j, p (j + 1) = f (p j) := fun j ↦ Function.iterate_succ_apply' f j 0
  have hpm : StrictMono p := strictMono_nat_of_lt_succ fun j ↦ by rw [hp]; exact hf _
  let D : ℕ → Set B := fun j ↦ cell (p j) x \ cell (p (j + 1)) x
  have hDc : ∀ j, IsClopen (D j) := fun j ↦ (isClopen_cell _ x).diff (isClopen_cell _ x)
  have hvD : ∀ j, v (D j) = v (cell (p j) x) - v (cell (p (j + 1)) x) := fun j ↦
    v_diff (measurableSet_cell _ x) (cell_anti (hpm.monotone j.le_succ) x)
  have hDlt : ∀ j t, v (cell (p (j + 1)) x) t < v (D j) t := by
    intro j t
    have := hf' (p j) t
    rw [← hp] at this
    refine this.trans_le (v_mono (sdiff_subset_sdiff_right (cell_anti ?_ x)) t)
    exact hpm j.lt_succ_self
  have hO : ∀ j, ∃ O ⊆ D j, IsClopen O ∧ v O = v (D (j + 1)) := by
    intro j
    refine exists_clopen_subset (hDc j) (v_mem_Gam (hDc _)) (fun t ↦ ?_) fun t ↦ ?_
    · exact (v_cell_pos _ x t).trans (hDlt (j + 1) t)
    · exact (v_mono sdiff_subset t).trans_lt (hDlt j t)
  choose O hOD hOc hvO using hO
  have hDd : ∀ {i j y}, y ∈ D i → y ∈ D j → i = j := by
    have key : ∀ {i j y}, y ∈ D i → y ∈ D j → ¬ i < j := fun hi hj hij ↦
      hi.2 (cell_anti (hpm.monotone hij) x hj.1)
    intro i j y hi hj
    exact le_antisymm (not_lt.1 (key hj hi)) (not_lt.1 (key hi hj))
  let L : Set B := ⋃ j, O j
  have hxL : x ∉ L := fun h ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (hOD j hj).2 (mem_cell_self _ x)
  have hOsub : ∀ j, O j ⊆ cell j x := fun j ↦
    ((hOD j).trans sdiff_subset).trans (cell_anti hpm.le_apply x)
  have hLc : ∀ n, IsClopen (L \ cell n x) := by
    intro n
    have : L \ cell n x = ⋃ j ∈ Finset.range n, O j \ cell n x := by
      ext y
      simp only [L, mem_iUnion, Set.mem_sdiff, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨⟨j, hj⟩, hy⟩
        exact ⟨j, not_le.1 fun h ↦ hy (cell_anti h x (hOsub j hj)), hj, hy⟩
      · rintro ⟨j, -, hj, hy⟩
        exact ⟨⟨j, hj⟩, hy⟩
    rw [this]
    exact isClopen_biUnion_finset fun j _ ↦ (hOc j).diff (isClopen_cell n x)
  have hLm : MeasurableSet L := MeasurableSet.iUnion fun j ↦ (hOc j).isOpen.measurableSet
  have hvL' : ∀ n, v (L \ cell (p n) x) = v (cell (p 1) x) - v (cell (p (n + 1)) x) := by
    intro n
    induction n with
    | zero =>
      have : L \ cell (p 0) x = ∅ := by
        refine sdiff_eq_empty.2 (iUnion_subset fun j ↦ ?_)
        exact ((hOD j).trans sdiff_subset).trans (cell_anti (hpm.monotone (Nat.zero_le j)) x)
      rw [this, sub_self]
      exact funext fun t ↦ measureReal_empty
    | succ n ih =>
      have : L \ cell (p (n + 1)) x = L \ cell (p n) x ∪ O n := by
        ext y
        constructor
        · rintro ⟨hy, hy'⟩
          by_cases h : y ∈ cell (p n) x
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
            rw [← hDd (hOD j hj) ⟨h, hy'⟩]
            exact Or.inr hj
          · exact Or.inl ⟨hy, h⟩
        · rintro (⟨hy, hy'⟩ | hy)
          · exact ⟨hy, fun h ↦ hy' (cell_anti (hpm.monotone n.le_succ) x h)⟩
          · exact ⟨mem_iUnion.2 ⟨n, hy⟩, (hOD n hy).2⟩
      rw [this, v_union _ (hOc n).isOpen.measurableSet, ih, hvO, hvD, sub_add_sub_cancel]
      exact disjoint_left.2 fun y hy hy' ↦ hy.2 (hOD n hy').1
  have hvL : v L = v (cell (p 1) x) := by
    funext t
    have h1 : Tendsto (fun n ↦ v (cell (p n) x) t) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ v_cell_le (p n) x t)
        (tendsto_a.comp hpm.tendsto_atTop)
    have h2 : Tendsto (fun n ↦ v (L \ cell (p n) x) t) atTop (𝓝 (v (cell (p 1) x) t)) := by
      simp_rw [hvL', Pi.sub_apply]
      simpa using ((h1.comp (tendsto_add_atTop_nat 1)).const_sub (v (cell (p 1) x) t))
    have h3 : Tendsto (fun n ↦ v (L ∩ cell (p n) x) t) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ v_mono inter_subset_right t) h1
    have h4 := h3.add h2
    have h5 : ∀ n, v (L ∩ cell (p n) x) t + v (L \ cell (p n) x) t = v L t := fun n ↦
      congrFun (v_inter_add_diff L (measurableSet_cell (p n) x)) t
    simp_rw [h5, zero_add] at h4
    exact tendsto_nhds_unique tendsto_const_nhds h4
  have hLv : ∀ n, v (L ∩ cell n x) ∈ Gam := by
    intro n
    rw [eq_sub_of_add_eq (v_inter_add_diff L (measurableSet_cell n x)), hvL]
    exact Gam.sub_mem (v_mem_Gam (isClopen_cell _ x)) (v_mem_Gam (hLc n))
  refine ⟨L, ⟨hxL, hLc, fun n ↦ ?_, hLv⟩, ⟨by simp, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · have : (O n).Nonempty := by
      by_contra h
      have h1 := hvO n
      rw [not_nonempty_iff_eq_empty.1 h] at h1
      have h2 := (v_cell_pos _ x true).trans (hDlt (n + 1) true)
      rw [← h1] at h2
      simp [v] at h2
    obtain ⟨y, hy⟩ := this
    exact ⟨y, mem_iUnion.2 ⟨n, hy⟩, hOsub n hy⟩
  · have : (L ∪ {x})ᶜ \ cell n x = (L \ cell n x ∪ cell n x)ᶜ := by
      ext y
      by_cases hy : y ∈ cell n x
      · simp [hy]
      · have : y ≠ x := by rintro rfl; exact hy (mem_cell_self n y)
        simp [hy, this]
    rw [this]
    exact ((hLc n).union (isClopen_cell n x)).compl
  · have : (D n \ O n).Nonempty := by
      by_contra h
      have h1 : v (D n) true ≤ v (O n) true :=
        v_mono (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)) true
      rw [hvO] at h1
      exact absurd h1 (not_le.2 ((v_mono sdiff_subset true).trans_lt (hDlt n true)))
    obtain ⟨y, hy, hy'⟩ := this
    refine ⟨y, ?_, cell_anti hpm.le_apply x hy.1⟩
    rintro (h | rfl)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rw [hDd (hOD j hj) hy] at hj
      exact hy' hj
    · exact hy.2 (mem_cell_self _ _)
  · have : (L ∪ {x})ᶜ ∩ cell n x = (cell n x \ (L ∩ cell n x)) \ {x} := by
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_union, Set.mem_sdiff]
      tauto
    rw [this, v_diff_singleton, v_diff (hLm.inter (measurableSet_cell n x)) inter_subset_right]
    exact Gam.sub_mem (v_mem_Gam (isClopen_cell n x)) (hLv n)

lemma v_preimage {g : B ≃ₜ B} (hg : g ∈ Lam) {E : Set B} (hE : MeasurableSet E) :
    v (g ⁻¹' E) = v E := by
  funext t
  rw [v, v, ← map_measureReal_apply g.continuous.measurable hE, map_m t hg]

/-- The elements of `Λ` map sides to sides. -/
lemma Side.map {x : B} {S : Set B} (h : Side x S) {g : B ≃ₜ B} (hg : g ∈ Lam) :
    Side (g x) (g.symm ⁻¹' S) := by
  obtain ⟨N, hN⟩ := hg
  have hg' : g.symm ∈ Lam := Lam.inv_mem ⟨N, hN⟩
  have h1 : ∀ n ≥ N, cell n (g x) = g.symm ⁻¹' cell n x := by
    intro n hn
    ext y
    rw [mem_preimage, ← (hN.mono hn).mem_cell_iff (y := g.symm y), g.apply_symm_apply]
  refine Side.of_large N (by simpa using h.notMem) (fun n hn ↦ ?_) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · rw [h1 n hn, ← preimage_sdiff]
    exact (h.clopen n).preimage g.symm.continuous
  · rw [h1 n hn, ← preimage_inter]
    exact (h.nonempty n).preimage g.symm.surjective
  · rw [h1 n hn, ← preimage_inter, v_preimage hg'
      (h.isOpen.measurableSet.inter (measurableSet_cell n x))]
    exact h.val n

/-- **Lemma 2.** The complement of every point is divided into two halves, and the elements of `Λ`
respect the halves near the points. -/
theorem exists_halves : ∃ L : B → Set B, (∀ x, Side x (L x) ∧ Side x (L x ∪ {x})ᶜ) ∧
    ∀ g ∈ Lam, ∀ x, ∃ n, ∀ y ∈ cell n x, (g y ∈ L (g x) ↔ y ∈ L x) := by
  choose H hH using exists_half
  let o : B → B := fun x ↦ (Quotient.mk orb x).out
  have ho : ∀ x, ∃ g ∈ Lam, g (o x) = x := fun x ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk orb x))
  choose q hq hqo using ho
  refine ⟨fun x ↦ (q x).symm ⁻¹' H (o x), fun x ↦ ⟨?_, ?_⟩, fun g hg x ↦ ?_⟩
  · have := (hH (o x)).1.map (hq x)
    rwa [hqo] at this
  · have := (hH (o x)).2.map (hq x)
    rw [hqo] at this
    convert this using 1
    ext y
    simp only [mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff, Homeomorph.symm_apply_eq,
      hqo]
  · have h1 : o (g x) = o x := congrArg Quotient.out (mk_orb hg x)
    have h2 : (g * q x) (o x) = q (g x) (o x) := by
      rw [Homeomorph.mul_apply, hqo]
      conv_rhs => rw [← h1, hqo]
    obtain ⟨n, hn⟩ := eq_on_cell (Lam.mul_mem hg (hq x)) (hq (g x)) h2
    have h3 : (q x).symm ⁻¹' cell n (o x) ∈ 𝓝 x := by
      refine (q x).symm.continuous.continuousAt.preimage_mem_nhds ?_
      have : (q x).symm x = o x := by rw [Homeomorph.symm_apply_eq, hqo]
      rw [this]
      exact cell_mem_nhds _ _
    obtain ⟨k, hk⟩ := exists_cell_subset h3
    refine ⟨k, fun y hy ↦ ?_⟩
    have h4 := hn _ (hk hy)
    rw [Homeomorph.mul_apply, Homeomorph.apply_symm_apply] at h4
    rw [mem_preimage, mem_preimage, h1, h4, Homeomorph.symm_apply_apply]

/-- The left half at the point `x`. -/
noncomputable def Lft : B → Set B := exists_halves.choose

lemma side_left (x : B) : Side x (Lft x) := (exists_halves.choose_spec.1 x).1

lemma side_right (x : B) : Side x (Lft x ∪ {x})ᶜ := (exists_halves.choose_spec.1 x).2

lemma mem_left_iff {g : B ≃ₜ B} (hg : g ∈ Lam) (x : B) :
    ∃ n, ∀ y ∈ cell n x, (g y ∈ Lft (g x) ↔ y ∈ Lft x) := exists_halves.choose_spec.2 g hg x

end HomogeneousCompactTwoInvariantMeasures
