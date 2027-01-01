import Conjectures.MinimalSpanningForests.Isoperimetry
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Groups without invariant random spanning trees

Let a group `Γ` contain a copy of `F₂ × ℤ`, and let `G` be a locally finite graph with vertex set
`Γ` that is invariant under left translations. Then no random spanning tree of `G` has an invariant
law (Pemantle and Peres 2000). The written proof cites theorems on treeable equivalence relations.
The proof here is direct: the uniform measures on the tree paths from `1` to `zⁿ` have almost
invariant averages under `F₂`, which contradicts the paradoxical decomposition of `F₂`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open WiredMinimalSpanningForestEnds (sub LocallyFinite)

namespace MinimalSpanningForests

/-! ## The vertices between two vertices of a tree -/

section Between

variable {V : Type*}

/-- The graph without the edges at `v`. -/
def offV (T : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := T.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- The vertices `v` such that all paths from `x` to `y` pass through `v`. -/
def btw (T : SimpleGraph V) (x y : V) : Set V := {v | v = x ∨ v = y ∨ ¬ (offV T v).Reachable x y}

lemma btw_symm (T : SimpleGraph V) (x y : V) : btw T x y = btw T y x := by
  ext v
  exact ⟨fun h ↦ or_left_comm.1 (h.imp id fun h ↦ h.imp id fun h h' ↦ h h'.symm),
    fun h ↦ or_left_comm.1 (h.imp id fun h ↦ h.imp id fun h h' ↦ h h'.symm)⟩

lemma btw_subset (T : SimpleGraph V) (x y x' y' : V) :
    btw T x y ⊆ btw T x' y' ∪ (btw T x x' ∪ btw T y y') := by
  intro v hv
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  simp only [btw, mem_ofPred, not_or, not_not] at h1 h2 h3
  rcases hv with rfl | rfl | hv
  · exact h2.1 rfl
  · exact h3.1 rfl
  · exact hv (h2.2.2.trans (h1.2.2.trans h3.2.2.symm))

lemma reachable_offV {T : SimpleGraph V} {v x y : V} (p : T.Walk x y) (h : v ∉ p.support) :
    (offV T v).Reachable x y := by
  induction p with
  | nil => exact .rfl
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h
    have hb : b ≠ v := by rintro rfl; exact h.2 q.start_mem_support
    exact (SimpleGraph.Adj.reachable
      (⟨hab, Ne.symm h.1, hb⟩ : (offV T v).Adj a b)).trans (ih h.2)

lemma btw_subset_support {T : SimpleGraph V} {x y : V} (p : T.Walk x y) :
    btw T x y ⊆ {v | v ∈ p.support} := by
  rintro v (rfl | rfl | h)
  · exact p.start_mem_support
  · exact p.end_mem_support
  · by_contra hv; exact h (reachable_offV p hv)

lemma support_subset_btw {T : SimpleGraph V} (hT : T.IsAcyclic) {x y : V} (p : T.Walk x y)
    (hp : p.IsPath) : {v | v ∈ p.support} ⊆ btw T x y := by
  classical
  intro v hv
  by_contra hcon
  simp only [btw, mem_ofPred, not_or, not_not] at hcon
  obtain ⟨h1, h2, ⟨q⟩⟩ := hcon
  have hle : offV T v ≤ T := fun _ _ h ↦ h.1
  have hq : ∀ {a b : V} (q : (offV T v).Walk a b), a ≠ v → v ∉ q.support := by
    intro a b q ha
    induction q with
    | nil => simpa using ha.symm
    | cons hab q ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨ha.symm, ih hab.2.2⟩
  have h3 : p = ((q.mapLe hle).toPath : T.Walk x y) :=
    congrArg Subtype.val ((hT.subsingleton_path x y).elim ⟨p, hp⟩ (q.mapLe hle).toPath)
  rw [h3] at hv
  have h4 := SimpleGraph.Walk.support_toPath_subset_support _ hv
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at h4
  exact hq q (Ne.symm h1) h4

lemma btw_map {T T' : SimpleGraph V} (e : V ≃ V) (h : ∀ a b, T'.Adj a b ↔ T.Adj (e a) (e b))
    (x y v : V) : v ∈ btw T' x y ↔ e v ∈ btw T (e x) (e y) := by
  let i : offV T' v ≃g offV T (e v) := ⟨e, fun {a b} ↦ by
    change T.Adj (e a) (e b) ∧ e a ≠ e v ∧ e b ≠ e v ↔ T'.Adj a b ∧ a ≠ v ∧ b ≠ v
    rw [h, e.injective.ne_iff, e.injective.ne_iff]⟩
  have hi : (offV T (e v)).Reachable (e x) (e y) ↔ (offV T' v).Reachable x y :=
    SimpleGraph.Iso.reachable_iff (φ := i)
  change _ ∨ _ ∨ _ ↔ _ ∨ _ ∨ _
  rw [hi, e.injective.eq_iff, e.injective.eq_iff]

/-- The number of vertices of `W` between `x` and `y`. -/
noncomputable def cnt (T : SimpleGraph V) (x y : V) (W : Set V) : ℝ≥0∞ :=
  ∑' v, (btw T x y ∩ W).indicator 1 v

lemma cnt_mono (T : SimpleGraph V) (x y : V) {W W' : Set V} (h : W ⊆ W') :
    cnt T x y W ≤ cnt T x y W' :=
  ENNReal.tsum_le_tsum fun _ ↦ indicator_le_indicator_of_subset
    (inter_subset_inter_right _ h) (fun _ ↦ zero_le) _

lemma cnt_add (T : SimpleGraph V) (x y : V) {W W' : Set V} (h : Disjoint W W') :
    cnt T x y W + cnt T x y W' = cnt T x y (W ∪ W') := by
  rw [cnt, cnt, cnt, ← ENNReal.tsum_add]
  refine tsum_congr fun v ↦ ?_
  rw [inter_union_distrib_left, indicator_union_of_disjoint
    (h.mono inter_subset_right inter_subset_right)]

lemma cnt_symm (T : SimpleGraph V) (x y : V) (W : Set V) : cnt T x y W = cnt T y x W := by
  rw [cnt, btw_symm]; rfl

lemma cnt_le (T : SimpleGraph V) (x y x' y' : V) (W : Set V) :
    cnt T x y W ≤ cnt T x' y' W + (cnt T x x' univ + cnt T y y' univ) := by
  classical
  rw [cnt, cnt, cnt, cnt, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun v ↦ ?_
  by_cases hv : v ∈ btw T x y ∩ W
  swap
  · rw [indicator_of_notMem hv]; exact zero_le
  rw [indicator_of_mem hv]
  rcases btw_subset T x y x' y' hv.1 with h | h | h
  · rw [indicator_of_mem (show v ∈ btw T x' y' ∩ W from ⟨h, hv.2⟩)]; exact le_self_add
  · rw [indicator_of_mem (show v ∈ btw T x x' ∩ univ from ⟨h, trivial⟩)]
    exact le_self_add.trans le_add_self
  · rw [indicator_of_mem (show v ∈ btw T y y' ∩ univ from ⟨h, trivial⟩)]
    exact le_add_self.trans le_add_self

lemma cnt_univ (T : SimpleGraph V) (x y : V) : cnt T x y univ = (btw T x y).encard := by
  rw [cnt, inter_univ, ← tsum_subtype]; exact ENNReal.tsum_set_one _

lemma cnt_map {T T' : SimpleGraph V} (e : V ≃ V) (h : ∀ a b, T'.Adj a b ↔ T.Adj (e a) (e b))
    (x y : V) (W : Set V) : cnt T (e x) (e y) W = cnt T' x y (e ⁻¹' W) := by
  classical
  rw [cnt, cnt, ← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  simp only [indicator_apply, mem_inter_iff, btw_map e h, mem_preimage, Pi.one_apply]

lemma measurable_cnt [Countable V] {Ω : Type*} [MeasurableSpace Ω] {T : Ω → SimpleGraph V}
    (hT : ∀ x y, MeasurableSet {ω | (T ω).Adj x y}) (x y : V) (W : Set V) :
    Measurable fun ω ↦ cnt (T ω) x y W := by
  classical
  have hv : ∀ v, MeasurableSet {ω | v ∈ btw (T ω) x y ∩ W} := by
    intro v
    have h1 : MeasurableSet {ω | (offV (T ω) v).Reachable x y} := by
      refine measurableSet_reachable (fun a b ↦ ?_) x y
      exact (hT a b).inter (.const _)
    have : {ω | v ∈ btw (T ω) x y ∩ W} =
        ({ω | v = x ∨ v = y} ∪ {ω | (offV (T ω) v).Reachable x y}ᶜ) ∩ {_ω | v ∈ W} := by
      ext ω; simp only [btw, mem_inter_iff, mem_union, mem_ofPred, mem_compl_iff, or_assoc]
    rw [this]
    exact ((MeasurableSet.const _).union h1.compl).inter (.const _)
  refine Measurable.tsum fun v ↦ ?_
  have : (fun ω ↦ (btw (T ω) x y ∩ W).indicator (1 : V → ℝ≥0∞) v) =
      {ω | v ∈ btw (T ω) x y ∩ W}.indicator 1 := by
    ext ω; simp only [indicator_apply, mem_ofPred]; rfl
  rw [this]
  exact measurable_one.indicator (hv v)

end Between

/-! ## Invariant random spanning trees -/

section Invariant

variable {V : Type*} {G : SimpleGraph V}

/-- The translate of a set of edges. -/
def pull (t : G ≃g G) (A : Set G.edgeSet) : Set G.edgeSet := {e | t.mapEdgeSet e ∈ A}

lemma sub_pull (t : G ≃g G) (A : Set G.edgeSet) (a b : V) :
    (sub G (pull t A)).Adj a b ↔ (sub G A).Adj (t a) (t b) :=
  ⟨fun ⟨h, h'⟩ ↦ ⟨t.map_rel_iff'.2 h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨t.map_rel_iff'.1 h, h'⟩⟩

lemma measurable_pull (t : G ≃g G) : Measurable (pull t) :=
  measurable_set_iff.2 fun e ↦ measurable_set_mem (t.mapEdgeSet e)

lemma measurableSet_sub_adj (x y : V) :
    MeasurableSet {A : Set G.edgeSet | (sub G A).Adj x y} := by
  by_cases h : G.Adj x y
  · have : {A : Set G.edgeSet | (sub G A).Adj x y} = {A | (⟨s(x, y), h⟩ : G.edgeSet) ∈ A} := by
      ext A; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h, h'⟩⟩
    rw [this]; exact measurableSet_setOfPred.2 (measurable_set_mem _)
  · have : {A : Set G.edgeSet | (sub G A).Adj x y} = ∅ := by
      ext A; exact ⟨fun ⟨h', _⟩ ↦ h h', fun h' ↦ h'.elim⟩
    rw [this]; exact .empty

/-- In a locally finite graph there are finitely many vertices at bounded distance. -/
lemma finite_walks (hG : LocallyFinite G) (x : V) (n : ℕ) :
    {y | ∃ p : G.Walk x y, p.length ≤ n}.Finite := by
  induction n generalizing x with
  | zero =>
    refine (finite_singleton x).subset ?_
    rintro y ⟨p, hp⟩
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  | succ n ih =>
    refine ((finite_singleton x).union ((hG x).biUnion fun z _ ↦ ih z)).subset ?_
    rintro y ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ z _ h q =>
      refine Or.inr (mem_iUnion₂.2 ⟨z, h, q, ?_⟩)
      rw [SimpleGraph.Walk.length_cons] at hp; omega

/-- The proportion of `W` among the vertices between `x` and `y`. -/
noncomputable def prop (T : SimpleGraph V) (x y : V) (W : Set V) : ℝ≥0∞ :=
  cnt T x y W / cnt T x y univ

lemma cnt_tree {T : SimpleGraph V} (hT : T.IsTree) (x y : V) :
    cnt T x y univ ≠ 0 ∧ cnt T x y univ ≠ ∞ := by
  rw [cnt_univ]
  constructor
  · rw [ne_eq, ENat.toENNReal_eq_zero, encard_eq_zero]
    exact Set.Nonempty.ne_empty ⟨x, show x ∈ btw T x y from Or.inl rfl⟩
  · obtain ⟨p⟩ := hT.connected.preconnected x y
    have : (btw T x y).Finite := (List.finite_toSet p.support).subset (btw_subset_support p)
    rw [ne_eq, ENat.toENNReal_eq_top, encard_eq_top_iff]; exact not_not.2 this

lemma prop_le_one (T : SimpleGraph V) (x y : V) (W : Set V) : prop T x y W ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact cnt_mono T x y (subset_univ W))

/-- The proportions for two pairs of vertices with a small distance are close. -/
lemma prop_le {T : SimpleGraph V} (hT : T.IsTree) (x y x' y' : V) (W : Set V) :
    prop T x y W ≤ prop T x' y' W +
      2 * (cnt T x x' univ + cnt T y y' univ) / cnt T x y univ := by
  set c := cnt T x y univ
  set e := cnt T x x' univ + cnt T y y' univ
  obtain ⟨c0, c1⟩ : c ≠ 0 ∧ c ≠ ∞ := cnt_tree hT x y
  obtain ⟨d0, d1⟩ := cnt_tree hT x' y'
  have h1 : cnt T x y W ≤ cnt T x' y' W + e := cnt_le T x y x' y' W
  have h2 : cnt T x' y' univ ≤ c + e := by
    have := cnt_le T x' y' x y univ
    rwa [cnt_symm T x' x, cnt_symm T y' y] at this
  have h3 : cnt T x' y' W ≤ prop T x' y' W * c + e := by
    calc cnt T x' y' W = prop T x' y' W * cnt T x' y' univ := (ENNReal.div_mul_cancel d0 d1).symm
      _ ≤ prop T x' y' W * (c + e) := mul_le_mul_right h2 _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left zero_le (prop_le_one T x' y' W))
  refine ENNReal.div_le_of_le_mul ?_
  rw [add_mul, ENNReal.div_mul_cancel c0 c1, two_mul, ← add_assoc]
  exact h1.trans (add_le_add h3 le_rfl)

end Invariant

lemma inv_ofReal (n : ℕ) [n.AtLeastTwo] (hn : (0 : ℝ) < (OfNat.ofNat n : ℝ)) :
    (1 / (OfNat.ofNat n : ℝ≥0∞)) = ENNReal.ofReal (1 / (OfNat.ofNat n : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The sets of a paradoxical decomposition: the vertices whose coordinate starts with `s`. -/
def Ws {Γ : Type*} (c : Γ → F2) (s : Fin 2 × Bool) : Set Γ := {v | down (c v)⁻¹ s}

/-- **Section 10.** No random spanning tree of `G` has a law that is invariant under a group that
contains `F₂ × ℤ`. -/
theorem no_invariant_spanning_tree {Γ : Type*} [Group Γ] [Countable Γ] {G : SimpleGraph Γ}
    (hG : LocallyFinite G) (t : Γ → (G ≃g G)) (ht : ∀ g x, t g x = g * x) (ι : F2 →* Γ)
    (hι : Function.Injective ι) (z : Γ) (hz : ∀ g, z * ι g = ι g * z)
    (hz' : Function.Injective fun n : ℕ ↦ z ^ n) (ν : Measure (Set G.edgeSet))
    [IsProbabilityMeasure ν] (h1 : ∀ᵐ A ∂ν, (sub G A).IsTree)
    (h2 : ∀ g, ν.map (pull (t g)) = ν) : False := by
  classical
  let C : Γ → Γ → Set Γ → Set G.edgeSet → ℝ≥0∞ := fun x y W A ↦ cnt (sub G A) x y W
  let P : Γ → Γ → Set Γ → Set G.edgeSet → ℝ≥0∞ := fun x y W A ↦ prop (sub G A) x y W
  have mC : ∀ x y W, Measurable (C x y W) := measurable_cnt measurableSet_sub_adj
  have mP : ∀ x y W, Measurable (P x y W) := fun x y W ↦ (mC x y W).div (mC x y univ)
  have hC : ∀ g x y W A, C (g * x) (g * y) W A = C x y ((g * ·) ⁻¹' W) (pull (t g) A) := by
    intro g x y W A
    have := cnt_map (T := sub G A) (T' := sub G (pull (t g) A)) (Equiv.mulLeft g) (fun a b ↦ by
      rw [sub_pull, ht, ht]; rfl) x y W
    exact this
  have hP : ∀ g x y W, ∫⁻ A, P (g * x) (g * y) W A ∂ν = ∫⁻ A, P x y ((g * ·) ⁻¹' W) A ∂ν := by
    intro g x y W
    have e : ∀ A, P (g * x) (g * y) W A = P x y ((g * ·) ⁻¹' W) (pull (t g) A) := fun A ↦
      congrArg₂ (· / ·) (hC g x y W A) (hC g x y univ A)
    simp only [e]
    rw [← lintegral_map (mP _ _ _) (measurable_pull _), h2]
  -- the free group acts freely, so there is an equivariant coordinate
  obtain ⟨c, hc⟩ : ∃ c : Γ → F2, ∀ g v, c (ι g * v) = g * c v := by
    let r : Setoid Γ := QuotientGroup.rightRel ι.range
    have h : ∀ v, ∃ g, v = ι g * (Quotient.mk r v).out := fun v ↦ by
      have h3 : r (Quotient.mk r v).out v := Quotient.exact (Quotient.out_eq _)
      obtain ⟨g, hg⟩ := QuotientGroup.rightRel_apply.1 h3
      exact ⟨g, by rw [hg, inv_mul_cancel_right]⟩
    choose c hc using h
    refine ⟨c, fun g v ↦ hι ?_⟩
    have h3 : Quotient.mk r (ι g * v) = Quotient.mk r v := Quotient.sound
      (QuotientGroup.rightRel_apply.2 ⟨g⁻¹, by rw [map_inv, mul_inv_rev, mul_inv_cancel_left]⟩)
    have h4 := hc (ι g * v)
    rw [h3] at h4
    rw [map_mul]
    nth_rewrite 1 [hc v] at h4
    rw [← mul_assoc] at h4
    exact (mul_right_cancel h4).symm
  have hdisj : ∀ s s', s ≠ s' → Disjoint (Ws c s) (Ws c s') := fun s s' h ↦
    disjoint_left.2 fun v h3 h4 ↦ h (down_unique h3 h4)
  -- a bound for the distances that has a large probability
  have hR : ∀ x y, ∃ R : ℕ, ν {A | (R : ℝ≥0∞) < C x y univ A} ≤ 1 / 16 := by
    intro x y
    have hlim := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun n : ℕ ↦ {A | (n : ℝ≥0∞) < C x y univ A})
      (fun n ↦ (measurableSet_lt measurable_const (mC _ _ _)).nullMeasurableSet)
      (fun m n h A (hA : (n : ℝ≥0∞) < _) ↦
        show (m : ℝ≥0∞) < _ from lt_of_le_of_lt (Nat.cast_le.2 h) hA) ⟨0, measure_ne_top _ _⟩
    have h0 : ν (⋂ n : ℕ, {A | (n : ℝ≥0∞) < C x y univ A}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h1)
      intro A hA hT
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (cnt_tree hT x y).2
      exact (mem_iInter.1 hA n).not_gt hn
    rw [h0] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 16 by simp)).exists
    exact ⟨n, hn.le⟩
  choose R hR using hR
  let R0 : ℕ := R 1 (ι (lt' (0, true))) + R 1 (ι (lt' (1, true)))
  let K : ℕ := 32 * (R0 + 1)
  -- the path to `z ^ n` is long
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ᵐ A ∂ν, (K : ℝ≥0∞) ≤ C 1 (z ^ n) univ A := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, z ^ n ∉ {y | ∃ p : G.Walk 1 y, p.length ≤ K} := by
      by_contra hcon
      push Not at hcon
      exact infinite_of_injective_forall_mem hz' hcon (finite_walks hG 1 K)
    refine ⟨n, h1.mono fun A hT ↦ ?_⟩
    obtain ⟨p, hp⟩ := (hT.connected.preconnected 1 (z ^ n)).exists_isPath
    have h3 : K < p.length := by
      by_contra hle
      refine hn ⟨p.mapLe (WiredMinimalSpanningForestEnds.sub_le A), ?_⟩
      rw [SimpleGraph.Walk.length_mapLe]; exact not_lt.1 hle
    change (K : ℝ≥0∞) ≤ cnt _ _ _ _
    rw [cnt_univ]
    have h4 : (p.support.toFinset : Set Γ) ⊆ btw (sub G A) 1 (z ^ n) := fun v hv ↦
      support_subset_btw hT.isAcyclic p hp (List.mem_toFinset.1 hv)
    have h5 := encard_le_encard h4
    rw [encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hp.support_nodup,
      SimpleGraph.Walk.length_support] at h5
    refine le_trans ?_ (ENat.toENNReal_le.2 h5)
    rw [ENat.toENNReal_coe]
    exact Nat.cast_le.2 (by omega)
  let F : Set Γ → ℝ≥0∞ := fun W ↦ ∫⁻ A, P 1 (z ^ n) W A ∂ν
  have hzn : ∀ g, z ^ n * ι g = ι g * z ^ n := fun g ↦ by
    have : Commute z (ι g) := hz g
    exact (this.pow_left n).eq
  have hF1 : ∀ W, 1 ≤ F W + F Wᶜ := by
    intro W
    rw [← lintegral_add_left (mP _ _ _)]
    have : ∫⁻ _ : Set G.edgeSet, 1 ∂ν = 1 := by rw [lintegral_one, measure_univ]
    rw [← this]
    refine lintegral_mono_ae (h1.mono fun A hT ↦ le_of_eq ?_)
    obtain ⟨c0, c1⟩ := cnt_tree hT 1 (z ^ n)
    change 1 = cnt _ _ _ _ / _ + cnt _ _ _ _ / _
    rw [ENNReal.div_add_div_same, cnt_add _ _ _ disjoint_compl_right, union_compl_self,
      ENNReal.div_self c0 c1]
  -- almost invariance
  have hF2 : ∀ i : Fin 2, ∀ W, F W ≤ F ((ι (lt' (i, true)) * ·) ⁻¹' W) + 1 / 4 := by
    intro i W
    set g := ι (lt' (i, true))
    let E : Set (Set G.edgeSet) := {A | (R 1 g : ℝ≥0∞) < C 1 g univ A} ∪
      {A | (R 1 g : ℝ≥0∞) < C (z ^ n) (g * z ^ n) univ A}
    have mE : MeasurableSet E := (measurableSet_lt measurable_const (mC _ _ _)).union
      (measurableSet_lt measurable_const (mC _ _ _))
    have hE : ν E ≤ 1 / 16 + 1 / 16 := by
      refine (measure_union_le _ _).trans (add_le_add (hR 1 g) ?_)
      have e : {A | (R 1 g : ℝ≥0∞) < C (z ^ n) (g * z ^ n) univ A} =
          pull (t (z ^ n)) ⁻¹' {A | (R 1 g : ℝ≥0∞) < C 1 g univ A} := by
        ext A
        have := hC (z ^ n) 1 g univ A
        rw [mul_one, hzn, preimage_univ] at this
        change (R 1 g : ℝ≥0∞) < C (z ^ n) (g * z ^ n) univ A ↔
          (R 1 g : ℝ≥0∞) < C 1 g univ (pull (t (z ^ n)) A)
        rw [this]
      rw [e, ← Measure.map_apply (measurable_pull _) (measurableSet_lt measurable_const (mC _ _ _)),
        h2]
      exact hR 1 g
    have hpt : ∀ᵐ A ∂ν, P 1 (z ^ n) W A ≤
        P (g * 1) (g * z ^ n) W A + (1 / 8 + E.indicator 1 A) := by
      filter_upwards [h1, hn] with A hT hK
      by_cases hA : A ∈ E
      · rw [indicator_of_mem hA]
        exact (prop_le_one _ _ _ _).trans (le_add_self.trans le_add_self)
      · rw [indicator_of_notMem hA, add_zero]
        simp only [E, mem_union, mem_ofPred, not_or, not_lt] at hA
        refine (prop_le hT 1 (z ^ n) (g * 1) (g * z ^ n) W).trans (add_le_add le_rfl ?_)
        rw [mul_one]
        have hRg : (R 1 g : ℝ≥0∞) ≤ R0 := Nat.cast_le.2 (by
          fin_cases i
          exacts [Nat.le_add_right _ _, Nat.le_add_left _ _])
        refine ENNReal.div_le_of_le_mul ?_
        refine (mul_le_mul_right (add_le_add (hA.1.trans hRg) (hA.2.trans hRg)) 2).trans ?_
        refine le_trans ?_ (mul_le_mul_right hK _)
        have hKe : (K : ℝ≥0∞) = 8 * (4 * (R0 + 1)) := by
          change ((32 * (R0 + 1) : ℕ) : ℝ≥0∞) = _
          push_cast; ring
        rw [hKe, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
        exact_mod_cast (by omega : 2 * (R0 + R0) ≤ 4 * (R0 + 1))
    have h3 := lintegral_mono_ae hpt
    rw [lintegral_add_left (mP _ _ _), hP, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_indicator_one mE] at h3
    refine h3.trans (add_le_add le_rfl ?_)
    refine (add_le_add le_rfl hE).trans (le_of_eq ?_)
    rw [inv_ofReal 8 (by norm_num), inv_ofReal 16 (by norm_num), inv_ofReal 4 (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have hF3 : ∀ i : Fin 2, 1 ≤ F (Ws c (i, true)) + F (Ws c (i, false)) + 1 / 4 := by
    intro i
    refine (hF1 (Ws c (i, true))).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((hF2 i _).trans (add_le_add (lintegral_mono fun A ↦ ?_) le_rfl))
    refine ENNReal.div_le_div_right (cnt_mono _ _ _ fun v hv ↦ ?_) _
    have h3 := down_of_not_down (g := (c (ι (lt' (i, true)) * v))⁻¹) hv
    rw [hc, mul_inv_rev, inv_mul_cancel_right] at h3
    exact h3
  have hF4 : F (Ws c (0, true)) + F (Ws c (0, false)) +
      (F (Ws c (1, true)) + F (Ws c (1, false))) ≤ 1 := by
    have hadd : ∀ W W', Disjoint W W' → F W + F W' = F (W ∪ W') := fun W W' h ↦ by
      rw [← lintegral_add_left (mP _ _ _)]
      refine lintegral_congr fun A ↦ ?_
      change cnt _ _ _ _ / _ + cnt _ _ _ _ / _ = cnt _ _ _ _ / _
      rw [ENNReal.div_add_div_same, cnt_add _ _ _ h]
    rw [hadd _ _ (hdisj _ _ (by decide)), hadd _ _ (hdisj _ _ (by decide)), hadd]
    · refine (lintegral_mono fun A ↦ prop_le_one _ _ _ _).trans ?_
      rw [lintegral_one, measure_univ]
    · exact Disjoint.union_left
        (Disjoint.union_right (hdisj _ _ (by decide)) (hdisj _ _ (by decide)))
        (Disjoint.union_right (hdisj _ _ (by decide)) (hdisj _ _ (by decide)))
  have h3 := add_le_add (hF3 0) (hF3 1)
  rw [add_add_add_comm] at h3
  have h4 := h3.trans (add_le_add hF4 le_rfl)
  rw [inv_ofReal 4 (by norm_num), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  norm_num at h4

end MinimalSpanningForests
