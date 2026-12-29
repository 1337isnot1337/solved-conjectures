import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dyadic content

The content of a subset of a finite power of the line is the infimum of `∑ 2^(-dℓ)` over all covers
by half-open dyadic cubes of levels `ℓ ≥ 0`. It is countably subadditive and continuous along
increasing unions of arbitrary sets, and it detects the Hausdorff dimension.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A dyadic cube, given by its level and its integer position. -/
abbrev Cube (ι : Type*) := ℕ × (ι → ℤ)

/-- The position of the dyadic cube of level `ℓ` that contains `x`. -/
def idx (ℓ : ℕ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊x i * 2 ^ ℓ⌋

/-- The half-open dyadic cube as a set. -/
def cset (q : Cube ι) : Set (ι → ℝ) := {x | idx q.1 x = q.2}

/-- The weight `2^(-dℓ)`. -/
def wt (d : ℝ) (ℓ : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(d * ℓ)))

/-- The total weight of a family of cubes. -/
def W (d : ℝ) : Measure (Cube ι) := Measure.sum fun q => wt d q.1 • Measure.dirac q

/-- The dyadic content. -/
def content (d : ℝ) (E : Set (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ (C : Set (Cube ι)) (_ : E ⊆ ⋃ q ∈ C, cset q), W d C

theorem wt_ne_top (d : ℝ) (ℓ : ℕ) : wt d ℓ ≠ ∞ := ENNReal.ofReal_ne_top

omit [Fintype ι] in
theorem idx_of_le {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {x y : ι → ℝ} (e : idx ℓ' x = idx ℓ' y) :
    idx ℓ x = idx ℓ y := by
  have key : ∀ z : ι → ℝ, ∀ i, ⌊z i * 2 ^ ℓ⌋ = ⌊z i * 2 ^ ℓ'⌋ / ((2 ^ (ℓ' - ℓ) : ℕ) : ℤ) := by
    intro z i
    rw [← Int.floor_div_natCast]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]; push_cast; rw [pow_add]; field_simp
  funext i
  have := congrFun e i
  simp only [idx] at this ⊢
  rw [key, key, this]

omit [Fintype ι] in
theorem cset_subset {q q' : Cube ι} (h : q.1 ≤ q'.1) {x : ι → ℝ} (hx : x ∈ cset q)
    (hx' : x ∈ cset q') : cset q' ⊆ cset q := by
  intro y hy
  have : idx q'.1 y = idx q'.1 x := hy.trans hx'.symm
  exact (idx_of_le h this).trans hx

omit [Fintype ι] in
theorem cset_nonempty (q : Cube ι) : (cset q).Nonempty :=
  ⟨fun i => (q.2 i : ℝ) / 2 ^ q.1, by ext i; simp [idx]⟩

omit [Fintype ι] in
theorem cset_inj {q q' : Cube ι} (h : q.1 = q'.1) {x : ι → ℝ} (hx : x ∈ cset q)
    (hx' : x ∈ cset q') : q = q' := by
  refine Prod.ext h ?_
  rw [← show idx q.1 x = q.2 from hx, ← show idx q'.1 x = q'.2 from hx', h]

theorem W_apply (d : ℝ) (C : Set (Cube ι)) : W d C = ∑' q, C.indicator (fun q => wt d q.1) q := by
  rw [W, Measure.sum_apply _ C.to_countable.measurableSet]
  refine tsum_congr fun q => ?_
  rw [Measure.smul_apply, Measure.dirac_apply]
  by_cases h : q ∈ C <;> simp [h]

theorem W_singleton (d : ℝ) (q : Cube ι) : W d {q} = wt d q.1 := by
  rw [W_apply, tsum_eq_single q]
  · simp
  · intro b hb; simp [hb]

omit [Fintype ι] in
theorem content_le (d : ℝ) {E : Set (ι → ℝ)} {C : Set (Cube ι)} (h : E ⊆ ⋃ q ∈ C, cset q) :
    content d E ≤ W d C := iInf₂_le C h

omit [Fintype ι] in
theorem content_mono (d : ℝ) {E F : Set (ι → ℝ)} (h : E ⊆ F) : content d E ≤ content d F :=
  le_iInf₂ fun _ hC => content_le d (h.trans hC)

theorem content_cset_le (d : ℝ) (q : Cube ι) : content d (cset q) ≤ wt d q.1 := by
  rw [← W_singleton]; exact content_le d (by simp)

omit [Fintype ι] in
theorem exists_cover {d : ℝ} {E : Set (ι → ℝ)} {c : ℝ≥0∞} (h : content d E < c) :
    ∃ C : Set (Cube ι), E ⊆ ⋃ q ∈ C, cset q ∧ W d C < c := by
  simpa [content, iInf_lt_iff] using h

omit [Fintype ι] in
theorem content_iUnion_le (d : ℝ) (E : ℕ → Set (ι → ℝ)) :
    content d (⋃ n, E n) ≤ ∑' n, content d (E n) := by
  by_cases htop : ∑' n, content d (E n) = ∞
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ
  have h1 : ∀ n, ∃ C : Set (Cube ι), E n ⊆ ⋃ q ∈ C, cset q ∧ W d C < content d (E n) + δ n :=
    fun n => exists_cover (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top htop n)
      (ENNReal.coe_pos.2 (hδ n)).ne')
  choose C hC hW using h1
  calc content d (⋃ n, E n) ≤ W d (⋃ n, C n) := by
        refine content_le d (iUnion_subset fun n x hx => ?_)
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC n hx)
        exact mem_iUnion₂.2 ⟨q, mem_iUnion.2 ⟨n, hq⟩, hxq⟩
    _ ≤ ∑' n, W d (C n) := measure_iUnion_le _
    _ ≤ ∑' n, (content d (E n) + δ n) := ENNReal.tsum_le_tsum fun n => (hW n).le
    _ ≤ _ := by rw [ENNReal.tsum_add]; gcongr

omit [Fintype ι] in
theorem content_union_le (d : ℝ) (E F : Set (ι → ℝ)) :
    content d (E ∪ F) ≤ content d E + content d F := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have h2 := ENNReal.add_ne_top.1 htop.ne
  have he : (ε / 2 : ℝ≥0∞) ≠ 0 := by simp [hε.ne']
  obtain ⟨C, hC, hW⟩ := exists_cover (ENNReal.lt_add_right h2.1 he)
  obtain ⟨C', hC', hW'⟩ := exists_cover (ENNReal.lt_add_right h2.2 he)
  calc content d (E ∪ F) ≤ W d (C ∪ C') := by
        refine content_le d ?_
        rw [biUnion_union]; exact union_subset_union hC hC'
    _ ≤ W d C + W d C' := measure_union_le _ _
    _ ≤ (content d E + ε / 2) + (content d F + ε / 2) := add_le_add hW.le hW'.le
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

/-- **Increasing sets.** The content is continuous along increasing unions of arbitrary sets. -/
theorem content_iUnion_of_monotone (d : ℝ) {E : ℕ → Set (ι → ℝ)} (hE : Monotone E) :
    content d (⋃ n, E n) ≤ ⨆ n, content d (E n) := by
  classical
  by_cases htop : ⨆ n, content d (E n) = ∞
  · rw [htop]; exact le_top
  have hfin : ∀ n, content d (E n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top htop (le_iSup (fun n => content d (E n)) n)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ
  have h1 : ∀ n, ∃ C : Set (Cube ι), E n ⊆ ⋃ q ∈ C, cset q ∧ W d C < content d (E n) + δ n :=
    fun n => exists_cover (ENNReal.lt_add_right (hfin n) (ENNReal.coe_pos.2 (hδ n)).ne')
  choose C hC hW using h1
  have ms : ∀ S : Set (Cube ι), MeasurableSet S := fun S => S.to_countable.measurableSet
  set Q : Set (Cube ι) := {q | (∃ n, q ∈ C n) ∧
    ∀ q', (∃ n, q' ∈ C n) → q'.1 < q.1 → Disjoint (cset q') (cset q)} with hQ
  have hQinj : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ x, x ∈ cset q → x ∈ cset q' → q = q' := by
    intro q hq q' hq' x hx hx'
    rcases lt_trichotomy q.1 q'.1 with h | h | h
    · exact absurd hx' (disjoint_left.1 (hq'.2 q hq.1 h) hx)
    · exact cset_inj h hx hx'
    · exact absurd hx (disjoint_left.1 (hq.2 q' hq'.1 h) hx')
  set A : ℕ → Set (Cube ι) := fun n => {q | q ∈ Q ∧ ∃ j ≤ n, q ∈ C j} with hA
  have hAmono : Monotone A := fun m n h q hq => ⟨hq.1, hq.2.imp fun j hj => ⟨hj.1.trans h, hj.2⟩⟩
  have hAU : ⋃ n, A n = Q := by
    ext q; constructor
    · rintro h; obtain ⟨n, hn⟩ := mem_iUnion.1 h; exact hn.1
    · intro h; obtain ⟨n, hn⟩ := h.1; exact mem_iUnion.2 ⟨n, h, n, le_rfl, hn⟩
  -- optimality of subfamilies
  have hopt : ∀ n, ∀ S ⊆ C n, W d S ≤ content d (E n ∩ ⋃ q ∈ S, cset q) + δ n := by
    intro n S hS
    have hlt : W d (C n \ S) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin n, ENNReal.coe_ne_top⟩)
      ((measure_mono sdiff_subset).trans (hW n).le)
    have a1 : content d (E n) ≤ content d (E n ∩ ⋃ q ∈ S, cset q) + W d (C n \ S) := by
      calc content d (E n) ≤ content d ((E n ∩ ⋃ q ∈ S, cset q) ∪ (⋃ q ∈ C n \ S, cset q)) := by
            refine content_mono d fun x hx => ?_
            obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC n hx)
            by_cases h : q ∈ S
            · exact Or.inl ⟨hx, mem_iUnion₂.2 ⟨q, h, hxq⟩⟩
            · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, h⟩, hxq⟩)
        _ ≤ _ := (content_union_le d _ _).trans (by gcongr; exact content_le d subset_rfl)
    have a2 : W d S + W d (C n \ S) = W d (C n) := by
      rw [← measure_union disjoint_sdiff_right (ms _), union_sdiff_cancel hS]
    have a3 : W d S + W d (C n \ S) ≤
        (content d (E n ∩ ⋃ q ∈ S, cset q) + δ n) + W d (C n \ S) := by
      rw [a2]
      refine (hW n).le.trans ?_
      calc _ ≤ content d (E n ∩ ⋃ q ∈ S, cset q) + W d (C n \ S) + δ n := by gcongr
        _ = _ := by ring
    exact (ENNReal.add_le_add_iff_right hlt).1 a3
  have hclaim : ∀ n, W d (A n) ≤
      content d (E n ∩ ⋃ q ∈ A n, cset q) + ∑ j ∈ Finset.range (n + 1), (δ j : ℝ≥0∞) := by
    intro n
    induction n with
    | zero =>
      simpa using hopt 0 (A 0) fun q hq => by
        obtain ⟨j, hj, hq'⟩ := hq.2
        rwa [Nat.le_zero.1 hj] at hq'
    | succ n ih =>
      set a : Set (Cube ι) := {q | q ∈ C (n + 1) ∧ ∃ q' ∈ A n, cset q ⊆ cset q'} with ha
      set b : Set (Cube ι) := {q | q ∈ C (n + 1) ∧ q ∈ Q ∧ q ∉ A n} with hb
      have hab : Disjoint b a := by
        rw [disjoint_left]
        rintro q ⟨-, hq, hqn⟩ ⟨-, q', hq', hs⟩
        obtain ⟨x, hx⟩ := cset_nonempty q
        exact hqn (hQinj q hq q' hq'.1 x hx (hs hx) ▸ hq')
      have hAb : A (n + 1) = A n ∪ b := by
        ext q; constructor
        · intro hq
          by_cases h : q ∈ A n
          · exact Or.inl h
          · obtain ⟨j, hj, hqj⟩ := hq.2
            rcases Nat.le_succ_iff.1 hj with h' | h'
            · exact absurd ⟨hq.1, j, h', hqj⟩ h
            · subst h'; exact Or.inr ⟨hqj, hq.1, h⟩
        · rintro (h | h)
          · exact hAmono n.le_succ h
          · exact ⟨h.2.1, n + 1, le_rfl, h.1⟩
      have hAbd : Disjoint (A n) b := by
        rw [disjoint_left]; exact fun q h h' => h'.2.2 h
      have h3 : content d (E n ∩ ⋃ q ∈ A n, cset q) ≤ W d a := by
        refine content_le d fun x hx => ?_
        obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 hx.2
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC (n + 1) (hE n.le_succ hx.1))
        rcases lt_or_ge q.1 q'.1 with h | h
        · exact absurd hxq' (disjoint_left.1 (hq'.1.2 q ⟨_, hq⟩ h) hxq)
        · exact mem_iUnion₂.2 ⟨q, ⟨hq, q', hq', cset_subset h hxq' hxq⟩, hxq⟩
      have h4 := hopt (n + 1) (b ∪ a) (union_subset (fun q h => h.1) fun q h => h.1)
      rw [measure_union hab (ms _)] at h4
      have h5 : content d (E (n + 1) ∩ ⋃ q ∈ b ∪ a, cset q) ≤
          content d (E (n + 1) ∩ ⋃ q ∈ A (n + 1), cset q) := by
        refine content_mono d (inter_subset_inter_right _ (iUnion₂_subset fun q hq => ?_))
        rcases hq with h | h
        · exact subset_iUnion₂_of_subset q (hAb ▸ Or.inr h) subset_rfl
        · obtain ⟨q', hq', hs⟩ := h.2
          exact subset_iUnion₂_of_subset q' (hAmono n.le_succ hq') hs
      rw [Finset.sum_range_succ, hAb, measure_union hAbd (ms _), ← hAb]
      calc W d (A n) + W d b
          ≤ (W d a + ∑ j ∈ Finset.range (n + 1), (δ j : ℝ≥0∞)) + W d b := by
            gcongr; exact ih.trans (by gcongr)
        _ = (W d b + W d a) + ∑ j ∈ Finset.range (n + 1), (δ j : ℝ≥0∞) := by ring
        _ ≤ (content d (E (n + 1) ∩ ⋃ q ∈ A (n + 1), cset q) + δ (n + 1)) +
            ∑ j ∈ Finset.range (n + 1), (δ j : ℝ≥0∞) :=
          add_le_add (h4.trans (add_le_add h5 le_rfl)) le_rfl
        _ = _ := by ring
  have hcov : (⋃ n, E n) ⊆ ⋃ q ∈ Q, cset q := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC n hn)
    have hex : ∃ ℓ, ∃ q : Cube ι, q.1 = ℓ ∧ (∃ n, q ∈ C n) ∧ x ∈ cset q := ⟨_, q, rfl, ⟨n, hq⟩, hxq⟩
    obtain ⟨q₀, e, h0, hx0⟩ := Nat.find_spec hex
    refine mem_iUnion₂.2 ⟨q₀, ⟨h0, fun q' hq' hlt => ?_⟩, hx0⟩
    rw [disjoint_left]
    intro y hy hy0
    exact Nat.find_min hex (e ▸ hlt) ⟨q', rfl, hq', cset_subset hlt.le hy hy0 hx0⟩
  calc content d (⋃ n, E n) ≤ W d Q := content_le d hcov
    _ = ⨆ n, W d (A n) := by rw [← hAU, hAmono.measure_iUnion]
    _ ≤ _ := iSup_le fun n => (hclaim n).trans <| add_le_add
        ((content_mono d inter_subset_left).trans (le_iSup (fun n => content d (E n)) n))
        ((ENNReal.sum_le_tsum _).trans hδε.le)

end

end MauldinMatrixSubrings
