import Conjectures.PositiveOperatorRange.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.TietzeExtension

/-!
# The operator on the circle

For irrational `α` the operator `T f = f + f ∘ φ`, where `φ x = x + α` on the circle, is positive
and order-continuous. Every nonnegative element of `L0` is the supremum of a nondecreasing sequence
in its range, but the range is not the whole space.
-/

namespace PositiveOperatorRange

open Set Filter Topology

/-- The circle `ℝ / ℤ`. -/
abbrev Circle1 : Type := AddCircle (1 : ℝ)

/-- The operator `T f = f + f ∘ φ` on `L0` of the circle, where `φ x = x + α`. -/
noncomputable def rotSum (α : ℝ) : L0 Circle1 →ₗ[ℝ] L0 Circle1 :=
  LinearMap.id + comp (fun x => x + (α : Circle1)) (Homeomorph.addRight (α : Circle1)).continuous
    (Homeomorph.addRight (α : Circle1)).isOpenMap

theorem BP.rot {f : Circle1 → ℝ} (hf : BP f) (a : Circle1) : BP (fun x => f (x + a)) :=
  hf.comp (Homeomorph.addRight a).continuous (Homeomorph.addRight a).isOpenMap

theorem eventually_rot {p : Circle1 → Prop} (hp : ∀ᶠ x in residual Circle1, p x) (a : Circle1) :
    ∀ᶠ x in residual Circle1, p (x + a) :=
  tendsto_residual_of_isOpenMap (Homeomorph.addRight a).continuous (Homeomorph.addRight a).isOpenMap
    hp

theorem rotSum_mk (α : ℝ) {f : Circle1 → ℝ} (hf : BP f) :
    rotSum α (mk f hf) = mk (fun x => f x + f (x + α)) (hf.add (hf.rot α)) := rfl

theorem rotSum_apply (α : ℝ) (u : L0 Circle1) :
    rotSum α u = u + comp (fun x => x + (α : Circle1))
      (Homeomorph.addRight (α : Circle1)).continuous
      (Homeomorph.addRight (α : Circle1)).isOpenMap u := rfl

theorem rotSum_mono (α : ℝ) : Monotone (rotSum α) := fun _ _ h =>
  add_le_add h (comp_mono _ _ h)

/-- The operator is positive. -/
theorem rotSum_nonneg (α : ℝ) {u : L0 Circle1} (hu : 0 ≤ u) : 0 ≤ rotSum α u := by
  simpa using rotSum_mono α hu

/-- Composition with a rotation preserves all suprema. -/
theorem isLUB_comp_rot (a : Circle1) {A : Set (L0 Circle1)} {s : L0 Circle1} (hs : IsLUB A s) :
    IsLUB (comp (fun x => x + a) (Homeomorph.addRight a).continuous
      (Homeomorph.addRight a).isOpenMap '' A)
      (comp (fun x => x + a) (Homeomorph.addRight a).continuous
        (Homeomorph.addRight a).isOpenMap s) := by
  have hinv : ∀ (b : Circle1) (u : L0 Circle1),
      comp (fun x => x + b) (Homeomorph.addRight b).continuous (Homeomorph.addRight b).isOpenMap
        (comp (fun x => x + -b) (Homeomorph.addRight (-b)).continuous
          (Homeomorph.addRight (-b)).isOpenMap u) = u := by
    intro b u
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    exact (mk_eq (hf := ((hf.rot (-b)).rot b)) (hg := hf)).2 (.of_forall fun x => by simp)
  have hinv' : ∀ u : L0 Circle1,
      comp (fun x => x + -a) (Homeomorph.addRight (-a)).continuous
        (Homeomorph.addRight (-a)).isOpenMap
        (comp (fun x => x + a) (Homeomorph.addRight a).continuous
          (Homeomorph.addRight a).isOpenMap u) = u := by
    intro u
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    exact (mk_eq (hf := ((hf.rot a).rot (-a))) (hg := hf)).2 (.of_forall fun x => by simp)
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact comp_mono _ _ (hs.1 hu)
  · intro w hw
    rw [← hinv a w]
    refine comp_mono _ _ (hs.2 fun u hu => ?_)
    rw [← hinv' u]
    exact comp_mono _ _ (hw ⟨u, hu, rfl⟩)

/-- The operator is order-continuous: it preserves the supremum of every upwards-directed set that
has one. -/
theorem rotSum_orderContinuous (α : ℝ) {A : Set (L0 Circle1)} (hA : DirectedOn (· ≤ ·) A)
    {s : L0 Circle1} (hs : IsLUB A s) : IsLUB (rotSum α '' A) (rotSum α s) := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact rotSum_mono α (hs.1 hu)
  · intro w hw
    rw [rotSum_apply, ← le_sub_iff_add_le']
    refine (isLUB_comp_rot (α : Circle1) hs).2 ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine hs.2 fun u hu => ?_
    rw [le_sub_iff_add_le]
    obtain ⟨z, hz, huz, hvz⟩ := hA u hu v hv
    exact (add_le_add huz (comp_mono _ _ hvz)).trans (hw ⟨z, hz, rfl⟩)

/-! ### Orbits of an irrational rotation -/

/-- The points of an orbit of an irrational rotation are distinct. -/
theorem nsmul_ne_zero {α : ℝ} (hα : Irrational α) {m : ℕ} (hm : m ≠ 0) :
    m • (α : Circle1) ≠ 0 := by
  intro h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have := (hα.natCast_mul hm).ne_int n
  simp at hn
  exact this hn.symm

/-- Every orbit of the rotation by `2α` meets every nonempty open set. -/
theorem exists_orbit_mem {α : ℝ} (hα : Irrational α) {U : Set Circle1} (hU : IsOpen U)
    (hne : U.Nonempty) (z : Circle1) : ∃ m : ℕ, z + (2 * m) • (α : Circle1) ∈ U := by
  have h2 : Irrational ((2 * α : ℝ) / 1) := by
    simpa using hα.natCast_mul (m := 2) two_ne_zero
  have hd := denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 h2)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨m, hm⟩ := hd.exists_mem_open (hU.preimage (continuous_const_add z)) ⟨-z + u, by simpa⟩
  refine ⟨m, ?_⟩
  have h3 : ((2 * α : ℝ) : Circle1) = 2 • (α : Circle1) := by
    rw [← AddCircle.coe_nsmul]; simp
  rw [h3, smul_smul, mul_comm] at hm
  exact hm

/-! ### Part (a) -/

/-- The lemma in the proof of part (a). For a nonempty open set `U` and a real number `c` there are
a nonempty open set `V ⊆ U`, a set `V' ⊆ U` disjoint from `V` and a function `h` with the Baire
property such that `h + h ∘ φ = c 1_{V ∪ V'}`. -/
theorem exists_two_step {α : ℝ} (hα : Irrational α) {U : Set Circle1} (hU : IsOpen U)
    (hne : U.Nonempty) (c : ℝ) :
    ∃ V V' : Set Circle1, ∃ h : Circle1 → ℝ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V' ⊆ U ∧
      Disjoint V V' ∧ BP h ∧
      ∀ y, h y + h (y + α) = (V ∪ V').indicator (fun _ => c) y := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm⟩ := exists_orbit_mem hα hU ⟨x, hx⟩ (x + α)
  set a : Circle1 := (α : Circle1) with ha
  set n := 2 * m + 1 with hn
  have hxn : x + n • a ∈ U := by
    rw [hn, add_smul, one_smul, add_comm (_ • a), ← add_assoc]; exact hm
  have hneq : x ≠ x + n • a := fun h => nsmul_ne_zero hα (m := n) (by omega) (by simpa using h)
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hneq
  let V : Set Circle1 := (A ∩ U) ∩ (fun y => y + n • a) ⁻¹' (B ∩ U)
  let V' : Set Circle1 := (fun y => y - n • a) ⁻¹' V
  have hV : IsOpen V :=
    (hA.inter hU).inter ((hB.inter hU).preimage (continuous_add_const (n • a)))
  let F : ℕ → Circle1 → ℝ := fun j y => V.indicator (fun _ => (1 : ℝ)) (y - j • a)
  have hF : ∀ j, BP (F j) := by
    intro j
    have h0 : BP (V.indicator fun _ => (1 : ℝ)) := by
      borelize Circle1
      exact (measurable_const.indicator hV.measurableSet).eventuallyMeasurable
    simpa [F, sub_eq_add_neg] using h0.rot (-(j • a))
  have hsum : ∀ k, BP fun y => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * F (j + 1) y := by
    intro k
    induction k with
    | zero => simpa using BP.const 0
    | succ k ih => simpa [Finset.sum_range_succ] using ih.add ((hF (k + 1)).const_mul _)
  have hshift : ∀ j y, F (j + 1) (y + a) = F j y := by
    intro j y
    simp only [F]
    congr 1
    rw [add_smul, one_smul]; abel
  have htel : ∀ k y, (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * F (j + 1) y) +
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * F (j + 1) (y + a)) = F 0 y - (-1) ^ k * F k y := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hshift k y, pow_succ]
      linear_combination ih
  have hdisj : Disjoint V V' := by
    rw [Set.disjoint_left]
    intro y hy hy'
    have h1 : (y - n • a) + n • a ∈ B := hy'.2.1
    rw [sub_add_cancel] at h1
    exact Set.disjoint_left.1 hAB hy.1.1 h1
  refine ⟨V, V', fun y => c * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * F (j + 1) y, hV,
    ⟨x, ⟨hxA, hx⟩, hxB, hxn⟩, fun y hy => hy.1.2, fun y hy => ?_, hdisj, (hsum n).const_mul c,
    fun y => ?_⟩
  · have h1 : (y - n • a) + n • a ∈ U := hy.2.2
    rwa [sub_add_cancel] at h1
  · rw [← mul_add, htel, (show Odd n from ⟨m, hn⟩).neg_one_pow]
    have h0 : F 0 y = V.indicator (fun _ => 1) y := by simp [F]
    have h1 : F n y = V'.indicator (fun _ => 1) y := rfl
    rw [h0, h1]
    by_cases hy : y ∈ V
    · have hy' : y ∉ V' := Set.disjoint_left.1 hdisj hy
      simp [hy, hy']
    · by_cases hy' : y ∈ V' <;> simp [hy, hy']

/-- One step of the recursion in the proof of part (a): if `T H ≤ g`, then there is `H'` with
`T H ≤ T H' ≤ g` such that `g - T H' ≤ ε` on a comeager subset of a nonempty open subset of `W`. -/
theorem exists_next {α : ℝ} (hα : Irrational α) {g H : Circle1 → ℝ} (hg : BP g) (hH : BP H)
    (hle : ∀ᶠ y in residual Circle1, H y + H (y + α) ≤ g y) {W : Set Circle1} (hW : IsOpen W)
    (hne : W.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ H' : Circle1 → ℝ, BP H' ∧
      (∀ᶠ y in residual Circle1, H' y + H' (y + α) ≤ g y) ∧
      (∀ y, H y + H (y + α) ≤ H' y + H' (y + α)) ∧
      ∃ V ⊆ W, IsOpen V ∧ V.Nonempty ∧
        ∀ᶠ y in residual Circle1, y ∈ V → g y - (H' y + H' (y + α)) ≤ ε := by
  have hr : BP fun y => g y - (H y + H (y + α)) := hg.sub (hH.add (hH.rot α))
  obtain ⟨m, U, hUW, hU, hUne, hUA⟩ := exists_open_of_cover
    (A := fun m : ℕ => (fun y => g y - (H y + H (y + α))) ⁻¹' Ico (m * ε) ((m + 1) * ε))
    (fun m => hr.preimage measurableSet_Ico) hW hne (hle.mono fun y hy _ => by
      have h0 : 0 ≤ (g y - (H y + H (y + α))) / ε := div_nonneg (by linarith) hε.le
      exact ⟨⌊(g y - (H y + H (y + α))) / ε⌋₊, (le_div_iff₀ hε).1 (Nat.floor_le h0),
        (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one _)⟩)
  have hc : 0 ≤ (m : ℝ) * ε := by positivity
  obtain ⟨V, V', h, hV, hVne, hVU, hV'U, -, hh, hTh⟩ := exists_two_step hα hU hUne (m * ε)
  have hsplit : ∀ y, (H y + h y) + (H (y + α) + h (y + α)) =
      (H y + H (y + α)) + (V ∪ V').indicator (fun _ => (m : ℝ) * ε) y := by
    intro y; rw [← hTh]; ring
  refine ⟨fun y => H y + h y, hH.add hh, ?_, fun y => ?_, V, hVU.trans hUW, hV, hVne, ?_⟩
  · filter_upwards [hle, hUA] with y h1 h2
    rw [hsplit]
    by_cases hy : y ∈ V ∪ V'
    · have := (h2 (union_subset hVU hV'U hy)).1
      rw [indicator_of_mem hy]
      linarith
    · simpa [indicator_of_notMem hy] using h1
  · rw [hsplit]
    have := indicator_nonneg (s := V ∪ V') (f := fun _ => (m : ℝ) * ε) (fun _ _ => hc) y
    linarith
  · filter_upwards [hUA] with y h2 hy
    have := (h2 (hVU hy)).2
    rw [hsplit, indicator_of_mem (mem_union_left _ hy)]
    linarith

/-- There is a sequence of nonempty open sets such that every nonempty open set contains terms of
the sequence with arbitrarily large index. -/
theorem exists_open_seq : ∃ W : ℕ → Set Circle1, (∀ k, IsOpen (W k) ∧ (W k).Nonempty) ∧
    ∀ U : Set Circle1, IsOpen U → U.Nonempty → ∀ K : ℕ, ∃ k ≥ K, W k ⊆ U := by
  have hb := TopologicalSpace.isBasis_countableBasis Circle1
  obtain ⟨B, hB⟩ := (TopologicalSpace.countable_countableBasis Circle1).exists_eq_range
    (let ⟨V, hV, _⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : Circle1)) isOpen_univ; ⟨V, hV⟩)
  have hBmem : ∀ i, B i ∈ TopologicalSpace.countableBasis Circle1 := fun i =>
    hB ▸ mem_range_self i
  refine ⟨fun k => B k.unpair.1, fun k => ⟨hb.isOpen (hBmem _),
    TopologicalSpace.nonempty_of_mem_countableBasis (hBmem _)⟩, fun U hU ⟨x, hx⟩ K => ?_⟩
  obtain ⟨V, hV, -, hVU⟩ := hb.exists_subset_of_mem_open hx hU
  rw [hB] at hV
  obtain ⟨i, rfl⟩ := hV
  exact ⟨Nat.pair i K, Nat.right_le_pair i K, by simpa using hVU⟩

/-- Part (a) of the theorem: every `g ≥ 0` is the supremum of a nondecreasing sequence in the range
of the operator. -/
theorem exists_monotone_seq {α : ℝ} (hα : Irrational α) {g : L0 Circle1} (hg : 0 ≤ g) :
    ∃ u : ℕ → L0 Circle1, Monotone u ∧ (∀ n, u n ∈ range (rotSum α)) ∧ IsLUB (range u) g := by
  obtain ⟨g, hgB, rfl⟩ := exists_rep g
  have hg0 : ∀ᶠ y in residual Circle1, 0 ≤ g y := (mk_le (hf := BP.const 0)).1 hg
  obtain ⟨W, hW, hWU⟩ := exists_open_seq
  let St := {H : Circle1 → ℝ // BP H ∧ ∀ᶠ y in residual Circle1, H y + H (y + α) ≤ g y}
  have step : ∀ (k : ℕ) (H : St), ∃ H' : St,
      (∀ y, H.1 y + H.1 (y + α) ≤ H'.1 y + H'.1 (y + α)) ∧
      ∃ V ⊆ W k, IsOpen V ∧ V.Nonempty ∧
        ∀ᶠ y in residual Circle1, y ∈ V → g y - (H'.1 y + H'.1 (y + α)) ≤ (1 / 2) ^ k := by
    intro k H
    obtain ⟨H', h1, h2, h3, h4⟩ := exists_next hα hgB H.2.1 H.2.2 (hW k).1 (hW k).2
      (ε := (1 / 2) ^ k) (by positivity)
    exact ⟨⟨H', h1, h2⟩, h3, h4⟩
  choose next hmono hsmall using step
  let S : ℕ → St := fun k =>
    Nat.rec ⟨fun _ => 0, BP.const 0, by simpa using hg0⟩ (fun k H => next k H) k
  have hS : ∀ k, S (k + 1) = next k (S k) := fun _ => rfl
  refine ⟨fun k => rotSum α (mk (S k).1 (S k).2.1), monotone_nat_of_le_succ fun k => ?_,
    fun k => ⟨_, rfl⟩, ?_, ?_⟩
  · rw [rotSum_mk, rotSum_mk]
    exact mk_le.2 (.of_forall fun y => by rw [hS]; exact hmono k (S k) y)
  · rintro _ ⟨k, rfl⟩
    exact (mk_le (hf := (S k).2.1.add ((S k).2.1.rot α))).2 (S k).2.2
  · intro w hw
    obtain ⟨w, hwB, rfl⟩ := exists_rep w
    have hw' : ∀ k, ∀ᶠ y in residual Circle1, (S k).1 y + (S k).1 (y + α) ≤ w y :=
      fun k => (mk_le (hf := (S k).2.1.add ((S k).2.1.rot α))).1 (hw ⟨k, rfl⟩)
    have key : ∀ j : ℕ, ∀ᶠ y in residual Circle1,
        y ∉ (fun y => g y - w y) ⁻¹' Ioi (1 / ((j : ℝ) + 1)) := by
      intro j
      refine eventually_notMem ((hgB.sub hwB).preimage measurableSet_Ioi) fun U hU hUne hUj => ?_
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨k, hkK, hkU⟩ := hWU U hU hUne K
      obtain ⟨V, hVW, hV, hVne, hVs⟩ := hsmall k (S k)
      obtain ⟨y, hyV, h1, h2, h3⟩ :=
        exists_mem_of_eventually (hUj.and (hVs.and (hw' (k + 1)))) hV hVne
      have h1 : 1 / ((j : ℝ) + 1) < g y - w y := h1 (hkU (hVW hyV))
      have h2 := h2 hyV
      rw [hS] at h3
      have h4 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
      linarith
    refine mk_le.2 ((eventually_countable_forall.2 key).mono fun y hy => ?_)
    by_contra hlt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    exact hy j hj

/-! ### Part (b) -/

/-- The alternating sum `S_n g (x) = ∑_{j < n} (-1)^j g (φ^j x)`. -/
noncomputable def altSum (α : ℝ) (n : ℕ) (g : Circle1 → ℝ) (x : Circle1) : ℝ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * g (x + j • (α : Circle1))

/-- Step 1 in the proof of part (b). -/
theorem exists_unbounded_altSum {α : ℝ} (hα : Irrational α) :
    ∃ g : C(Circle1, ℝ), ∀ U : Set Circle1, IsOpen U → U.Nonempty → ∀ M : ℕ,
      ∃ n, Even n ∧ ∃ x ∈ U, x + n • (α : Circle1) ∈ U ∧ (M : ℝ) < |altSum α n g x| := by
  let O : Set Circle1 → ℕ → Set C(Circle1, ℝ) := fun U M =>
    {g | ∃ n, Even n ∧ ∃ x ∈ U, x + n • (α : Circle1) ∈ U ∧ (M : ℝ) < |altSum α n g x|}
  have hopen : ∀ U M, IsOpen (O U M) := by
    intro U M
    have : O U M = ⋃ n : ℕ, ⋃ (_ : Even n), ⋃ x ∈ U, ⋃ (_ : x + n • (α : Circle1) ∈ U),
        {g : C(Circle1, ℝ) | (M : ℝ) < |altSum α n g x|} := by
      ext g; simp only [O, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_biUnion fun x _ =>
      isOpen_iUnion fun _ => isOpen_lt continuous_const ?_
    unfold altSum
    fun_prop
  have hdense : ∀ U, IsOpen U → U.Nonempty → ∀ M, Dense (O U M) := by
    intro U hU hne M
    rw [Metric.dense_iff]
    intro g₀ r hr
    obtain ⟨x, hx⟩ := hne
    obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / (r / 2))
    obtain ⟨m, hm⟩ := exists_orbit_mem hα hU ⟨x, hx⟩ (x + (2 * K) • (α : Circle1))
    set n := 2 * K + 2 * m with hn
    have hxn : x + n • (α : Circle1) ∈ U := by rwa [hn, add_smul, ← add_assoc]
    have hnM : (M : ℝ) < n * (r / 2) := by
      rw [div_lt_iff₀ (by positivity)] at hK
      have : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    let e : Fin n → Circle1 := fun j => x + (j : ℕ) • (α : Circle1)
    have he : Function.Injective e := by
      have aux : ∀ i j : ℕ, i < j → x + i • (α : Circle1) ≠ x + j • (α : Circle1) := by
        intro i j hij h
        refine nsmul_ne_zero hα (m := j - i) (by omega) ?_
        have h := add_left_cancel h
        have h' : j • (α : Circle1) = (j - i) • (α : Circle1) + i • (α : Circle1) := by
          rw [← add_smul]; congr 1; omega
        rw [h'] at h
        simpa using h
      intro i j h
      rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
      · exact (aux _ _ hij h).elim
      · exact Fin.ext hij
      · exact (aux _ _ hij h.symm).elim
    have hemb : IsClosedEmbedding e :=
      .of_continuous_injective_isClosedMap continuous_of_discreteTopology he
        fun s _ => (s.toFinite.image e).isClosed
    obtain ⟨g₁, hg₁, hge⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
      (⟨fun j : Fin n => (-1) ^ (j : ℕ) * (r / 2), continuous_of_discreteTopology⟩ : C(Fin n, ℝ))
      (t := Icc (-(r / 2)) (r / 2)) (fun j => by
        rcases neg_one_pow_eq_or ℝ (j : ℕ) with h | h <;>
          simp only [ContinuousMap.coe_mk, h] <;> constructor <;> linarith)
      ⟨0, by constructor <;> linarith⟩ hemb
    have hval : ∀ j < n, g₁ (x + j • (α : Circle1)) = (-1) ^ j * (r / 2) :=
      fun j hj => congrFun hge ⟨j, hj⟩
    have hS : altSum α n g₁ x = n * (r / 2) := by
      unfold altSum
      rw [Finset.sum_congr rfl fun j hj => by
        rw [hval j (Finset.mem_range.1 hj), ← mul_assoc, ← mul_pow]]
      simp
    have hadd : ∀ s : ℝ, altSum α n (g₀ + s • g₁ : C(Circle1, ℝ)) x =
        altSum α n g₀ x + s * altSum α n g₁ x := by
      intro s
      simp only [altSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp; ring
    have hball : ∀ s : ℝ, |s| = 1 → g₀ + s • g₁ ∈ Metric.ball g₀ r := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs,
        one_mul]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_)
        (half_lt_self hr)
      exact abs_le.2 (hg₁ y)
    by_cases hc : (M : ℝ) < |altSum α n g₀ x + n * (r / 2)|
    · refine ⟨g₀ + (1 : ℝ) • g₁, hball 1 (by simp), n, ⟨K + m, by omega⟩, x, hx, hxn, ?_⟩
      rw [hadd, hS, one_mul]; exact hc
    · refine ⟨g₀ + (-1 : ℝ) • g₁, hball (-1) (by simp), n, ⟨K + m, by omega⟩, x, hx, hxn, ?_⟩
      rw [hadd, hS]
      have h1 := (abs_le.1 (not_lt.1 hc)).2
      rw [lt_abs]; right; linarith
  have hb := TopologicalSpace.isBasis_countableBasis Circle1
  have := (TopologicalSpace.countable_countableBasis Circle1).to_subtype
  have hD : Dense (⋂ p : TopologicalSpace.countableBasis Circle1 × ℕ, O p.1 p.2) :=
    dense_iInter_of_isOpen (fun p => hopen _ _) fun p => hdense _ (hb.isOpen p.1.2)
      (TopologicalSpace.nonempty_of_mem_countableBasis p.1.2) _
  obtain ⟨g, hg⟩ := hD.nonempty
  refine ⟨g, fun U hU ⟨x, hx⟩ M => ?_⟩
  obtain ⟨V, hV, -, hVU⟩ := hb.exists_subset_of_mem_open hx hU
  obtain ⟨n, hn, y, hy, hyn, hM⟩ := mem_iInter.1 hg (⟨V, hV⟩, M)
  exact ⟨n, hn, y, hVU hy, hVU hyn, hM⟩

/-- Along an orbit on which `f + f ∘ φ = g`, the values of `f` are given by alternating sums
of `g`. -/
theorem orbit_formula {α : ℝ} {f g : Circle1 → ℝ} {x : Circle1}
    (h : ∀ j : ℕ, f (x + j • (α : Circle1)) + f (x + j • (α : Circle1) + α) =
      g (x + j • (α : Circle1))) (n : ℕ) :
    f (x + n • (α : Circle1)) = (-1) ^ n * (f x - altSum α n g x) := by
  induction n with
  | zero => simp [altSum]
  | succ n ih =>
    have h1 : x + (n + 1) • (α : Circle1) = x + n • (α : Circle1) + α := by
      rw [add_smul, one_smul, add_assoc]
    have h2 := h n
    have h3 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [h1]
    unfold altSum at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination h2 - ih - g (x + n • (α : Circle1)) * h3

/-- Step 2 in the proof of part (b): a function as in Step 1 does not belong to the range. -/
theorem notMem_range_of_unbounded {α : ℝ} {g : C(Circle1, ℝ)}
    (hg : ∀ U : Set Circle1, IsOpen U → U.Nonempty → ∀ M : ℕ,
      ∃ n, Even n ∧ ∃ x ∈ U, x + n • (α : Circle1) ∈ U ∧ (M : ℝ) < |altSum α n g x|) :
    mk g (BP.of_continuous g.continuous) ∉ range (rotSum α) := by
  rintro ⟨u, hu⟩
  obtain ⟨f, hf, rfl⟩ := exists_rep u
  have hfg : ∀ᶠ x in residual Circle1, f x + f (x + α) = g x :=
    (mk_eq (hf := hf.add (hf.rot α))).1 hu
  obtain ⟨M, U, -, hU, hUne, hUM⟩ := exists_open_of_cover
    (A := fun M : ℕ => f ⁻¹' Icc (-(M : ℝ)) M) (fun M => hf.preimage measurableSet_Icc)
    isOpen_univ univ_nonempty (.of_forall fun y _ => by
      obtain ⟨M, hM⟩ := exists_nat_ge |f y|
      exact ⟨M, abs_le.1 hM⟩)
  obtain ⟨n, hn, x₀, hx₀, hx₀n, hM⟩ := hg U hU hUne (2 * M)
  have hO : IsOpen {x | x ∈ U ∧ x + n • (α : Circle1) ∈ U ∧
      ((2 * M : ℕ) : ℝ) < |altSum α n g x|} := by
    have hlt : IsOpen {x | ((2 * M : ℕ) : ℝ) < |altSum α n g x|} := by
      refine isOpen_lt continuous_const ?_
      unfold altSum
      fun_prop
    exact hU.inter ((hU.preimage (continuous_add_const _)).inter hlt)
  obtain ⟨x, ⟨hxU, hxn, hxM⟩, h1, h2, h3⟩ := exists_mem_of_eventually
    ((eventually_countable_forall.2 fun j : ℕ => eventually_rot hfg (j • (α : Circle1))).and
      (hUM.and (eventually_rot hUM (n • (α : Circle1))))) hO ⟨x₀, hx₀, hx₀n, hM⟩
  have h4 := orbit_formula h1 n
  rw [hn.neg_one_pow, one_mul] at h4
  have h2 := h2 hxU
  have h3 := h3 hxn
  simp only [mem_preimage, h4, mem_Icc] at h2 h3
  push_cast at hxM
  rcases lt_abs.1 hxM with h | h <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Part (b) of the theorem: the range of the operator is not the whole space. -/
theorem range_ne_univ {α : ℝ} (hα : Irrational α) : range (rotSum α) ≠ univ := by
  obtain ⟨g, hg⟩ := exists_unbounded_altSum hα
  intro h
  exact notMem_range_of_unbounded hg (h ▸ mem_univ _)

/-! ### Consequences -/

/-- The whole space is the only sequentially order-closed linear subspace that contains the
range. -/
theorem eq_top_of_seqOrderClosed {α : ℝ} (hα : Irrational α) {S : Submodule ℝ (L0 Circle1)}
    (hS : SeqOrderClosed (S : Set (L0 Circle1))) (hT : LinearMap.range (rotSum α) ≤ S) :
    S = ⊤ := by
  have hpos : ∀ g : L0 Circle1, 0 ≤ g → g ∈ S := by
    intro g hg
    obtain ⟨u, hu, hur, hlub⟩ := exists_monotone_seq hα hg
    exact hS.1 u hu (fun n => hT (hur n)) g hlub
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨v, w, hv, hw, rfl⟩ := exists_nonneg_sub g
  exact S.sub_mem (hpos v hv) (hpos w hw)

/-- The whole space is the only order-closed linear subspace that contains the range. -/
theorem eq_top_of_orderClosed {α : ℝ} (hα : Irrational α) {S : Submodule ℝ (L0 Circle1)}
    (hS : OrderClosed (S : Set (L0 Circle1))) (hT : LinearMap.range (rotSum α) ≤ S) : S = ⊤ :=
  eq_top_of_seqOrderClosed hα hS.seqOrderClosed hT

/-- The range of the operator is not sequentially order-closed. -/
theorem not_seqOrderClosed_range {α : ℝ} (hα : Irrational α) :
    ¬ SeqOrderClosed (range (rotSum α)) := by
  intro h
  refine range_ne_univ hα ?_
  rw [← LinearMap.coe_range] at h ⊢
  rw [eq_top_of_seqOrderClosed hα h le_rfl, Submodule.top_coe]

end PositiveOperatorRange
