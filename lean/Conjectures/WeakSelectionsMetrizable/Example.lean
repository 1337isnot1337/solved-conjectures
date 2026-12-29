import Conjectures.WeakSelectionsMetrizable.Transversal
import Conjectures.WeakSelectionsMetrizable.Cuts
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Cardinality

/-!
# A zero-dimensional metrizable space that is not strongly zero-dimensional

The written proof of Theorem 2 cites Roy and Kulesza for a metrizable space with a base of clopen
sets and positive covering dimension. Here such a space is constructed. The construction follows
`results/metric-completions-ind/PROOF.md` for `n = 1` (cuts in the line, labels with a Bernstein
type set `B`, hedgehog coordinates), with the line in place of the interval.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

/-- A space is zero-dimensional if it has a base of clopen sets. -/
def ZeroDim (X : Type u) [TopologicalSpace X] : Prop :=
  TopologicalSpace.IsTopologicalBasis {C : Set X | IsClopen C}

section ZeroDim
variable {X : Type u} [TopologicalSpace X]

theorem zeroDim_iff : ZeroDim X ↔
    ∀ x, ∀ O : Set X, IsOpen O → x ∈ O → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ O := by
  constructor
  · intro h x O hO hx
    obtain ⟨C, h1, h2, h3⟩ := h.exists_subset_of_mem_open hx hO
    exact ⟨C, h1, h2, h3⟩
  · intro h
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun C hC => hC.isOpen) ?_
    intro x O hx hO
    obtain ⟨C, h1, h2, h3⟩ := h x O hO hx
    exact ⟨C, h1, h2, h3⟩

/-- Clopen sets of `X` refine the preimages of neighbourhoods under `f`. -/
def Fine {Z : Type v} [TopologicalSpace Z] (f : X → Z) : Prop :=
  ∀ x, ∀ O : Set Z, IsOpen O → f x ∈ O → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ f ⁻¹' O

theorem Fine.prodMk {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {f : X → Z}
    {g : X → Z'} (hf : Fine f) (hg : Fine g) : Fine fun x => (f x, g x) := by
  intro x O hO hx
  obtain ⟨O1, O2, h1, h2, hx1, hx2, h12⟩ := isOpen_prod_iff.1 hO _ _ hx
  obtain ⟨C, c1, c2, c3⟩ := hf x O1 h1 hx1
  obtain ⟨C', c1', c2', c3'⟩ := hg x O2 h2 hx2
  exact ⟨C ∩ C', c1.inter c1', ⟨c2, c2'⟩, fun y hy => h12 ⟨c3 hy.1, c3' hy.2⟩⟩

theorem Fine.pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {f : ∀ i, X → Z i}
    (hf : ∀ i, Fine (f i)) : Fine fun x i => f i x := by
  intro x O hO hx
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hO _ hx
  have : ∀ i, ∃ C, IsClopen C ∧ x ∈ C ∧ (i ∈ I → C ⊆ f i ⁻¹' u i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨C, c1, c2, c3⟩ := hf i x (u i) (hu i hi).1 (hu i hi).2
      exact ⟨C, c1, c2, fun _ => c3⟩
    · exact ⟨univ, isClopen_univ, mem_univ _, fun h => absurd h hi⟩
  choose C c1 c2 c3 using this
  exact ⟨⋂ i ∈ I, C i, isClopen_biInter_finset fun i _ => c1 i, mem_iInter₂.2 fun i _ => c2 i,
    fun y hy => hI fun i hi => c3 i hi (mem_iInter₂.1 hy i hi)⟩

theorem Fine.of_discrete {D : Type v} [TopologicalSpace D] [DiscreteTopology D] {f : X → D}
    (hf : Continuous f) : Fine f := fun x _ _ hx =>
  ⟨f ⁻¹' {f x}, (isClopen_discrete _).preimage hf, rfl, fun y hy => by
    rw [mem_preimage, show f y = f x from hy]; exact hx⟩

theorem Fine.zeroDim {Z : Type v} [TopologicalSpace Z] {f : X → Z} (hf : Fine f)
    (hi : IsInducing f) : ZeroDim X := by
  refine zeroDim_iff.2 fun x O hO hx => ?_
  obtain ⟨O', hO', rfl⟩ := hi.isOpen_iff.1 hO
  exact hf x O' hO' hx

theorem ZeroDim.fine {Z : Type v} [TopologicalSpace Z] (hZ : ZeroDim Z) {f : X → Z}
    (hf : Continuous f) : Fine f := by
  intro x O hO hx
  obtain ⟨C, h1, h2, h3⟩ := zeroDim_iff.1 hZ _ O hO hx
  exact ⟨f ⁻¹' C, h1.preimage hf, h2, preimage_mono h3⟩

/-- Zero-dimensionality passes to subspaces of products with `D^ℕ`. -/
theorem ZeroDim.of_isInducing (hX : ZeroDim X) {D : Type v} [TopologicalSpace D]
    [DiscreteTopology D] {E : Type*} [TopologicalSpace E] {g : E → X × (ℕ → D)}
    (hg : IsInducing g) : ZeroDim E :=
  ((hX.fine (continuous_fst.comp hg.continuous)).prodMk (Fine.pi fun i =>
    Fine.of_discrete ((continuous_apply i).comp (continuous_snd.comp hg.continuous)))).zeroDim hg

end ZeroDim

/-- The label sets: there are a discrete space `D` and sets `B i ⊆ D^ℕ` such that for every family
`(R p)` of closed subsets of `(D^ℕ)^ℕ` whose members have no point with `i`-th coordinate in
`B i`, there is a label outside `B i` that is not the `i`-th coordinate of a point of a member. -/
theorem exists_labels (P : Type u) : ∃ (D : Type u) (_ : TopologicalSpace D)
    (_ : DiscreteTopology D) (B : ℕ → Set (ℕ → D)), ∀ (i : ℕ) (R : P → Set (ℕ → ℕ → D)),
      (∀ p, IsClosed (R p)) → (∀ p, ∀ b ∈ R p, b i ∉ B i) →
        ∃ c, c ∉ B i ∧ ∀ p, ∀ b ∈ R p, b i ≠ c := by
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric P
  obtain ⟨D, hD, hP, ⟨s⟩⟩ := exists_big P
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨c⟩ := embedding_prod (embedding_prod hP embedding_nat) (embedding_tuples (D := D))
  let h : (ℕ → D) → (ℕ → ℕ → D) := fun y i j => y (Nat.pair i j)
  have hh : Continuous h := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hsurj : ∀ b, ∃ y, h y = b := fun b =>
    ⟨fun n => b n.unpair.1 n.unpair.2, by funext i j; simp [h]⟩
  let G : (P → Set (ℕ → ℕ → D)) → Set (P × (ℕ → D)) := fun R => {q | h q.2 ∈ R q.1}
  have hG : ∀ R, (∀ p, IsClosed (R p)) → IsClosed (G R) := by
    intro R hR
    rw [← isOpen_compl_iff, isOpen_prod_iff]
    intro p y hy
    exact ⟨{p}, (h ⁻¹' R p)ᶜ, isOpen_discrete _, ((hR p).preimage hh).isOpen_compl, rfl, hy, by
      rintro ⟨p', y'⟩ ⟨rfl, h2⟩; exact h2⟩
  let y : (P → Set (ℕ → ℕ → D)) → (ℕ → D) := fun R => s (c '' code (G R))
  have hy : ∀ R R', (∀ p, IsClosed (R p)) → (∀ p, IsClosed (R' p)) → y R = y R' → R = R' := by
    intro R R' hR hR' e
    have := code_injOn (hG R hR) (hG R' hR') (c.injective.image_injective (s.injective e))
    funext p
    ext b
    obtain ⟨z, rfl⟩ := hsurj b
    exact iff_of_eq (congrArg ((p, z) ∈ ·) this)
  refine ⟨D, inferInstance, inferInstance, fun i => {a | ∃ R : P → Set (ℕ → ℕ → D),
    (∀ p, IsClosed (R p)) ∧ a = y R ∧ ∃ p, ∃ b ∈ R p, b i = y R}, fun i R hR hB => ?_⟩
  have key : ∀ p, ∀ b ∈ R p, b i ≠ y R := fun p b hb e =>
    hB p b hb ⟨R, hR, e, p, b, hb, e⟩
  refine ⟨y R, ?_, key⟩
  rintro ⟨R', hR', e, p, b, hb, he⟩
  obtain rfl := hy R R' hR hR' e
  exact key p b hb he

section Sequence
variable {C : Type u} [TopologicalSpace C]

/-- A sequence `b` of labels is admissible at `x` if its `i`-th label is outside `B i` for
`x ∈ U i` and in `B i` for `x` on the boundary of `U i`. -/
def Adm (U : ℕ → Set ℝ) (B : ℕ → Set C) (x : ℝ) (b : ℕ → C) : Prop :=
  ∀ i, (x ∈ U i → b i ∉ B i) ∧ (x ∈ frontier (U i) → b i ∈ B i)

/-- The first `i` labels of `a`, followed by the labels of `b`. -/
def splice (i : ℕ) (a b : ℕ → C) : ℕ → C := fun j => if j < i then a j else b j

/-- The labels are chosen one after the other. -/
theorem exists_good_seq {P : Type v} {B : ℕ → Set C}
    (hB : ∀ (i : ℕ) (R : P → Set (ℕ → C)), (∀ p, IsClosed (R p)) →
      (∀ p, ∀ b ∈ R p, b i ∉ B i) → ∃ c, c ∉ B i ∧ ∀ p, ∀ b ∈ R p, b i ≠ c)
    {U : ℕ → Set ℝ} (hU : ∀ i, IsOpen (U i))
    (hcut : ∀ j i, j < i → Disjoint (closure (U i)) (frontier (U j)))
    (ξ : P → ℝ) (F : P → Set (ℕ → C)) (h1 : ∀ p b, Adm U B (ξ p) b → b ∉ F p)
    (h2 : ∀ p i a, ξ p ∈ frontier (U i) → IsClosed {b | splice i a b ∈ F p}) :
    ∃ a : ℕ → C, (∀ i, a i ∉ B i) ∧ ∀ p, a ∉ F p := by
  classical
  -- one step
  have step : ∀ (i : ℕ) (a : ℕ → C), ∃ c, (∀ j < i, a j ∉ B j) → c ∉ B i ∧
      ∀ p, ξ p ∈ frontier (U i) → ∀ b, b i = c → splice i a b ∉ F p := by
    intro i a
    by_cases ha : ∀ j < i, a j ∉ B j
    · have r1 : ∀ p, IsClosed {b | ξ p ∈ frontier (U i) ∧ splice i a b ∈ F p} := by
        intro p
        by_cases hp : ξ p ∈ frontier (U i)
        · simpa [hp] using h2 p i a hp
        · simp [hp]
      have r2 : ∀ p, ∀ b ∈ {b | ξ p ∈ frontier (U i) ∧ splice i a b ∈ F p}, b i ∉ B i := by
        rintro p b ⟨hp, hF⟩ hb
        refine h1 p _ (fun j => ?_) hF
        rcases lt_trichotomy j i with hj | rfl | hj
        · have e : splice i a b j = a j := ite_eq_left hj
          rw [e]
          exact ⟨fun _ => ha j hj, fun hf =>
            ((hcut j i hj).le_bot ⟨frontier_subset_closure hp, hf⟩).elim⟩
        · have e : splice j a b j = b j := ite_eq_right (lt_irrefl j)
          rw [e]
          exact ⟨fun hx => absurd hp (by rw [(hU j).frontier_eq]; exact fun h => h.2 hx),
            fun _ => hb⟩
        · have hx : ξ p ∉ closure (U j) := fun h => (hcut i j hj).le_bot ⟨h, hp⟩
          exact ⟨fun h => absurd (subset_closure h) hx,
            fun h => absurd (frontier_subset_closure h) hx⟩
      obtain ⟨c, hc, hc'⟩ := hB i _ r1 r2
      exact ⟨c, fun _ => ⟨hc, fun p hp b hb hF => hc' p b ⟨hp, hF⟩ hb⟩⟩
    · obtain ⟨c, -⟩ := hB i (fun _ => ∅) (fun _ => isClosed_empty) (by simp)
      exact ⟨c, fun h => absurd h ha⟩
  choose S hS using step
  -- `T i` contains the first `i` labels
  let T : ℕ → ℕ → C := fun i => Nat.rec (fun _ => S 0 fun _ => (hB 0 (fun _ => ∅)
    (fun _ => isClosed_empty) (by simp)).choose) (fun i t => splice i t fun _ => S i t) i
  have hT : ∀ i, T (i + 1) = splice i (T i) fun _ => S i (T i) := fun i => rfl
  have hstab : ∀ j i, j < i → T i j = T (j + 1) j := by
    intro j i hji
    induction i, Nat.succ_le_of_lt hji using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hj : j < i := hi
      rw [hT, ← ih hj]
      exact ite_eq_left hj
  let a : ℕ → C := fun i => T (i + 1) i
  have ha : ∀ i, a i = S i (T i) := by
    intro i
    change T (i + 1) i = _
    rw [hT]
    exact ite_eq_right (lt_irrefl i)
  have hTa : ∀ i j, j < i → T i j = a j := fun i j h => hstab j i h
  have haB : ∀ i, a i ∉ B i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [ha]
      exact (hS i (T i) fun j hj => by rw [hTa i j hj]; exact ih j hj).1
  refine ⟨a, haB, fun p => ?_⟩
  by_cases hp : ∃ i, ξ p ∈ frontier (U i)
  · obtain ⟨i, hi⟩ := hp
    have := (hS i (T i) fun j hj => by rw [hTa i j hj]; exact haB j).2 p hi a (ha i)
    have e : splice i (T i) a = a := by
      funext j
      by_cases hj : j < i
      · exact (ite_eq_left hj).trans (hTa i j hj)
      · exact ite_eq_right hj
    rwa [e] at this
  · exact h1 p a fun i => ⟨fun _ => haB i, fun h => absurd ⟨i, h⟩ hp⟩

end Sequence

section Hedgehog
variable {C : Type u}

/-- The hedgehog with spines indexed by `C`, inside `ℓ²(C)`. -/
abbrev Hedge (C : Type u) : Type u := lp (fun _ : C => ℝ) 2

open Classical in
/-- The point at distance `t` from the centre on the spine `c`. -/
noncomputable def spine (c : C) (t : ℝ) : Hedge C := lp.single 2 c t

theorem spine_zero (c : C) : spine c 0 = 0 := by
  classical exact lp.single_zero _ _

theorem norm_spine (c : C) (t : ℝ) : ‖spine c t‖ = |t| := by
  classical
  exact (lp.norm_single (E := fun _ : C => ℝ) (p := 2) (by norm_num) c t).trans
    (Real.norm_eq_abs t)

theorem continuous_spine (c : C) : Continuous (spine c) := by
  classical
  exact (lp.isometry_single (E := fun _ : C => ℝ) (p := 2) c).continuous

theorem spine_pos_iff (c c' : C) (t : ℝ) : 0 < spine c t c' ↔ 0 < t ∧ c = c' := by
  classical
  unfold spine
  by_cases h : c = c'
  · subst h; simp
  · have e : (lp.single 2 c t : Hedge C) c' = 0 :=
      lp.single_apply_ne (E := fun _ : C => ℝ) 2 c t (Ne.symm h)
    simp only [h, and_false, iff_false, not_lt]
    exact e.le

theorem isOpen_spine (c : C) : IsOpen {v : Hedge C | 0 < v c} :=
  isOpen_lt continuous_const (lp.evalCLM ℝ (fun _ : C => ℝ) 2 c).continuous

variable [TopologicalSpace C]

/-- The distance to the complement of `U i`. -/
noncomputable def dst (U : ℕ → Set ℝ) (i : ℕ) (x : ℝ) : ℝ := Metric.infDist x (U i)ᶜ

/-- The hedgehog coordinates of a point `x` with labels `b`. -/
noncomputable def hedge (U : ℕ → Set ℝ) (x : ℝ) (b : ℕ → C) : ℕ → Hedge C :=
  fun i => spine (b i) (dst U i x)

/-- The factor for one sequence of cuts consists of the labels and the hedgehog coordinates. -/
abbrev Factor (C : Type u) : Type u := (ℕ → C) × (ℕ → Hedge C)

/-- `w` is the point given by `x` and an admissible sequence of labels. -/
def Good (U : ℕ → Set ℝ) (B : ℕ → Set C) (x : ℝ) (w : Factor C) : Prop :=
  Adm U B x w.1 ∧ w.2 = hedge U x w.1

theorem continuous_dst (U : ℕ → Set ℝ) (i : ℕ) : Continuous (dst U i) :=
  Metric.continuous_infDist_pt _

omit [TopologicalSpace C] in
theorem continuous_hedge (U : ℕ → Set ℝ) (b : ℕ → C) : Continuous fun x => hedge U x b :=
  continuous_pi fun i => (continuous_spine (b i)).comp (continuous_dst U i)

variable {U : ℕ → Set ℝ} (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i)ᶜ.Nonempty)
include hU hne

theorem dst_pos_iff (i : ℕ) (x : ℝ) : 0 < dst U i x ↔ x ∈ U i := by
  rw [dst, ← (hU i).isClosed_compl.notMem_iff_infDist_pos (hne i), notMem_compl_iff]

theorem dst_eq_zero {i : ℕ} {x : ℝ} (h : x ∉ U i) : dst U i x = 0 :=
  le_antisymm (not_lt.1 fun h' => h ((dst_pos_iff hU hne i x).1 h')) Metric.infDist_nonneg

/-- At a boundary point of `U i` the coordinates depend continuously on the labels from `i` on. -/
theorem continuous_splice (hcut : ∀ j i, j < i → Disjoint (closure (U i)) (frontier (U j)))
    {i : ℕ} {x : ℝ} (hx : x ∈ frontier (U i)) (a : ℕ → C) :
    Continuous fun b : ℕ → C => ((splice i a b, hedge U x (splice i a b)) : Factor C) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun j => ?_)
  · by_cases hj : j < i
    · simp only [splice, hj, ite_true]; exact continuous_const
    · simp only [splice, hj, ite_false]; exact continuous_apply j
  · by_cases hj : j < i
    · simp only [hedge, splice, hj, ite_true]; exact continuous_const
    · have h0 : dst U j x = 0 := by
        refine dst_eq_zero hU hne fun h => ?_
        rcases Nat.eq_or_lt_of_not_lt hj with rfl | hj
        · rw [(hU _).frontier_eq] at hx; exact hx.2 h
        · exact (hcut i j hj).le_bot ⟨subset_closure h, hx⟩
      simp only [hedge, h0, spine_zero]
      exact continuous_const

variable {Y : Type v} [TopologicalSpace Y] {B : ℕ → Set C} {X : Y → ℝ} (hX : Continuous X)
  {w : Y → Factor C} (hw : Continuous w) (hgood : ∀ y, Good U B (X y) (w y))

omit [TopologicalSpace C] [TopologicalSpace Y] in
include hgood in
theorem good_open_iff (y : Y) (i : ℕ) (c : C) :
    0 < (w y).2 i c ↔ X y ∈ U i ∧ (w y).1 i = c := by
  rw [(hgood y).2]
  refine (spine_pos_iff _ _ _).trans ?_
  exact and_congr (dst_pos_iff hU hne i _) Iff.rfl

variable [T2Space C]
include hX hw hgood

/-- The basic clopen sets: the points over `U i` whose `i`-th label is `c ∉ B i`. -/
theorem isClopen_label (i : ℕ) {c : C} (hc : c ∉ B i) :
    IsClopen {y | X y ∈ U i ∧ (w y).1 i = c} := by
  constructor
  · have : {y | X y ∈ U i ∧ (w y).1 i = c} = X ⁻¹' closure (U i) ∩ {y | (w y).1 i = c} := by
      ext y
      refine ⟨fun h => ⟨subset_closure h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      by_contra hn
      have hf : X y ∈ frontier (U i) := by rw [(hU i).frontier_eq]; exact ⟨h.1, hn⟩
      have := ((hgood y).1 i).2 hf
      rw [h.2] at this
      exact hc this
    rw [this]
    exact (isClosed_closure.preimage hX).inter (isClosed_eq
      ((continuous_apply i).comp (continuous_fst.comp hw)) continuous_const)
  · have : {y | X y ∈ U i ∧ (w y).1 i = c} = {y | 0 < (w y).2 i c} := by
      ext y
      exact (good_open_iff hU hne hgood y i c).symm
    rw [this]
    exact (isOpen_spine c).preimage ((continuous_apply i).comp (continuous_snd.comp hw))

theorem isClopen_label_lt (i : ℕ) {c : C} (hc : c ∉ B i) {r : ℝ} (hr : r ∉ U i) :
    IsClopen ({y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | X y < r}) := by
  have h := isClopen_label hU hne hX hw hgood i hc
  refine ⟨?_, h.isOpen.inter (isOpen_lt hX continuous_const)⟩
  have : {y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | X y < r} =
      {y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | X y ≤ r} := by
    ext y
    refine and_congr_right fun hy => ⟨fun h => mem_ofPred.2 (le_of_lt (mem_ofPred.1 h)),
      fun h =>
      mem_ofPred.2 (lt_of_le_of_ne (mem_ofPred.1 h) ?_)⟩
    rintro rfl
    exact hr hy.1
  rw [this]
  exact h.isClosed.inter (isClosed_le hX continuous_const)

theorem isClopen_label_gt (i : ℕ) {c : C} (hc : c ∉ B i) {r : ℝ} (hr : r ∉ U i) :
    IsClopen ({y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | r < X y}) := by
  have h := isClopen_label hU hne hX hw hgood i hc
  refine ⟨?_, h.isOpen.inter (isOpen_lt continuous_const hX)⟩
  have : {y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | r < X y} =
      {y | X y ∈ U i ∧ (w y).1 i = c} ∩ {y | r ≤ X y} := by
    ext y
    refine and_congr_right fun hy => ⟨fun h => mem_ofPred.2 (le_of_lt (mem_ofPred.1 h)),
      fun h =>
      mem_ofPred.2 (lt_of_le_of_ne (mem_ofPred.1 h) ?_)⟩
    rintro rfl
    exact hr hy.1
  rw [this]
  exact h.isClosed.inter (isClosed_le continuous_const hX)

theorem exists_clopen_lt {y : Y} {i : ℕ} (hy : X y ∈ U i) {r : ℝ} (hr : r ∉ U i)
    (hyr : X y < r) : ∃ Q, IsClopen Q ∧ y ∈ Q ∧ ∀ z ∈ Q, X z < r :=
  ⟨_, isClopen_label_lt hU hne hX hw hgood i (((hgood y).1 i).1 hy) hr, ⟨⟨hy, rfl⟩, hyr⟩,
    fun _ hz => hz.2⟩

theorem exists_clopen_gt {y : Y} {i : ℕ} (hy : X y ∈ U i) {r : ℝ} (hr : r ∉ U i)
    (hyr : r < X y) : ∃ Q, IsClopen Q ∧ y ∈ Q ∧ ∀ z ∈ Q, r < X z :=
  ⟨_, isClopen_label_gt hU hne hX hw hgood i (((hgood y).1 i).1 hy) hr, ⟨⟨hy, rfl⟩, hyr⟩,
    fun _ hz => hz.2⟩

/-- If `X` is fine and the labels are fine, then the hedgehog coordinates are fine. -/
theorem fine_hedge (hXf : Fine X) (i : ℕ) : Fine fun y => (w y).2 i := by
  intro y O hO hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hy
  have hval : ∀ z, (w z).2 i = spine ((w z).1 i) (dst U i (X z)) := fun z => by
    rw [(hgood z).2]; rfl
  obtain ⟨Q, q1, q2, q3⟩ := hXf y (dst U i ⁻¹' Metric.ball (dst U i (X y)) ε)
    (Metric.isOpen_ball.preimage (continuous_dst U i)) (Metric.mem_ball_self hε)
  by_cases hyU : X y ∈ U i
  · refine ⟨Q ∩ {z | X z ∈ U i ∧ (w z).1 i = (w y).1 i}, q1.inter (isClopen_label hU hne hX hw
      hgood i (((hgood y).1 i).1 hyU)), ⟨q2, hyU, rfl⟩, ?_⟩
    rintro z ⟨hz, -, hzl⟩
    refine hb ?_
    classical
    have hzQ : dist (dst U i (X z)) (dst U i (X y)) < ε := q3 hz
    rw [Metric.mem_ball]
    dsimp only
    rw [hval z, hval y, hzl]
    exact ((lp.isometry_single (E := fun _ : C => ℝ) (p := 2) ((w y).1 i)).dist_eq _ _).trans_lt
      hzQ
  · refine ⟨Q, q1, q2, fun z hz => hb ?_⟩
    have hzQ : dist (dst U i (X z)) (dst U i (X y)) < ε := q3 hz
    rw [Metric.mem_ball]
    dsimp only
    rw [hval z, hval y, dst_eq_zero hU hne hyU, spine_zero, dist_zero_right, norm_spine]
    rwa [dst_eq_zero hU hne hyU, Real.dist_eq, sub_zero] at hzQ

end Hedgehog

/-- **Roy's theorem** (existence of a metrizable space with `ind = 0` and `dim > 0`): there is a
nonempty metrizable space with a base of clopen sets in which two disjoint closed sets are not
separated by a clopen set. -/
theorem exists_zeroDim_not_separated : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TopologicalSpace.MetrizableSpace Y ∧ Nonempty Y ∧ ZeroDim Y ∧ ¬ ClopenSeparated Y := by
  classical
  obtain ⟨U, hU, hne, hfin, hcut, hsep⟩ := exists_cuts
  obtain ⟨D0, tD0, dD0, B0, hB0⟩ := exists_labels ℝ
  obtain ⟨D1, tD1, dD1, B1, hB1⟩ := exists_labels (ℝ × (ℕ → ℕ → D0))
  let Z := ℝ × Factor (ℕ → D0) × Factor (ℕ → D1)
  let Y : Set Z := {z | Good (U false) B0 z.1 z.2.1 ∧ Good (U true) B1 z.1 z.2.2}
  let sec : ℝ → (ℕ → ℕ → D0) → (ℕ → ℕ → D1) → Z := fun x a b =>
    (x, (a, hedge (U false) x a), (b, hedge (U true) x b))
  have hXc : Continuous fun y : Y => y.1.1 := continuous_fst.comp continuous_subtype_val
  have hw0 : Continuous fun y : Y => y.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hw1 : Continuous fun y : Y => y.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  -- every open set that contains `Y` contains a copy of the line
  have hline : ∀ W : Set Z, IsOpen W → Y ⊆ W → ∃ a b, (∀ i, a i ∉ B0 i) ∧ (∀ i, b i ∉ B1 i) ∧
      ∀ x, sec x a b ∈ W := by
    intro W hW hYW
    obtain ⟨b, hb, hb'⟩ := exists_good_seq hB1 (hU true) (hcut true) (fun p => p.1)
      (fun p => {b | Adm (U false) B0 p.1 p.2 ∧ sec p.1 p.2 b ∉ W})
      (by rintro ⟨x, a⟩ b hadm ⟨h1, h2⟩
          exact h2 (hYW ⟨⟨h1, rfl⟩, ⟨hadm, rfl⟩⟩))
      (by rintro ⟨x, a⟩ i a' hx
          by_cases h : Adm (U false) B0 x a
          · have hc : Continuous fun b => sec x a (splice i a' b) :=
              continuous_const.prodMk (continuous_const.prodMk
                (continuous_splice (hU true) (hne true) (hcut true) hx a'))
            have e : {b | splice i a' b ∈ {b | Adm (U false) B0 x a ∧ sec x a b ∉ W}} =
                (fun b => sec x a (splice i a' b)) ⁻¹' Wᶜ := by ext b; simp [h]
            exact e ▸ hW.isClosed_compl.preimage hc
          · simp [h])
    obtain ⟨a, ha, ha'⟩ := exists_good_seq hB0 (hU false) (hcut false) (fun x => x)
      (fun x => {a | sec x a b ∉ W})
      (fun x a hadm h2 => hb' (x, a) ⟨hadm, h2⟩)
      (by intro x i a' hx
          have hc : Continuous fun a => sec x (splice i a' a) b :=
            continuous_const.prodMk
              ((continuous_splice (hU false) (hne false) (hcut false) hx a').prodMk
                continuous_const)
          exact hW.isClosed_compl.preimage hc)
    exact ⟨a, b, ha, hb, fun x => not_not.1 (ha' x)⟩
  have hsecY : ∀ a b, (∀ i, a i ∉ B0 i) → (∀ i, b i ∉ B1 i) → ∀ x,
      (∀ k i, x ∉ frontier (U k i)) → sec x a b ∈ Y := fun a b ha hb x hx =>
    ⟨⟨fun i => ⟨fun _ => ha i, fun h => absurd h (hx _ _)⟩, rfl⟩,
      ⟨fun i => ⟨fun _ => hb i, fun h => absurd h (hx _ _)⟩, rfl⟩⟩
  have hcount : (⋃ k, ⋃ i, frontier (U k i)).Countable :=
    countable_iUnion fun k => countable_iUnion fun i => (hfin k i).countable
  have hpt : ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, ∀ k i, x ∉ frontier (U k i) := by
    intro a b hab
    by_contra hn
    push Not at hn
    refine (Cardinal.Real.Ioo_countable_iff.1 (hcount.mono fun x hx => ?_)).not_gt hab
    obtain ⟨k, i, h⟩ := hn x hx
    exact mem_iUnion₂.2 ⟨k, i, h⟩
  refine ⟨Y, inferInstance, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · obtain ⟨a, b, ha, hb, -⟩ := hline univ isOpen_univ (subset_univ _)
    obtain ⟨x, -, hx⟩ := hpt 0 1 zero_lt_one
    exact ⟨⟨_, hsecY a b ha hb x hx⟩⟩
  · -- small clopen neighbourhoods
    have hlt : ∀ (y : Y) (ε : ℝ), 0 < ε → ∃ Q, IsClopen Q ∧ y ∈ Q ∧
        ∀ z ∈ Q, z.1.1 < y.1.1 + ε := by
      intro y ε hε
      obtain ⟨i, h1, h2⟩ := hsep y.1.1 (y.1.1 + ε) (by linarith)
      obtain ⟨k, hk⟩ := h2 y.1.1
      obtain ⟨r, hr, hrU⟩ := h1 k
      have : ∃ Q, IsClopen Q ∧ y ∈ Q ∧ ∀ z ∈ Q, z.1.1 < r := by
        cases k with
        | false =>
          exact exists_clopen_lt (hU false) (hne false) hXc hw0 (fun y => y.2.1) hk
            hrU hr.1
        | true => exact exists_clopen_lt (hU true) (hne true) hXc hw1 (fun y => y.2.2) hk hrU hr.1
      obtain ⟨Q, q1, q2, q3⟩ := this
      exact ⟨Q, q1, q2, fun z hz => (q3 z hz).trans hr.2⟩
    have hgt : ∀ (y : Y) (ε : ℝ), 0 < ε → ∃ Q, IsClopen Q ∧ y ∈ Q ∧
        ∀ z ∈ Q, y.1.1 - ε < z.1.1 := by
      intro y ε hε
      obtain ⟨i, h1, h2⟩ := hsep (y.1.1 - ε) y.1.1 (by linarith)
      obtain ⟨k, hk⟩ := h2 y.1.1
      obtain ⟨r, hr, hrU⟩ := h1 k
      have : ∃ Q, IsClopen Q ∧ y ∈ Q ∧ ∀ z ∈ Q, r < z.1.1 := by
        cases k with
        | false =>
          exact exists_clopen_gt (hU false) (hne false) hXc hw0 (fun y => y.2.1) hk
            hrU hr.2
        | true => exact exists_clopen_gt (hU true) (hne true) hXc hw1 (fun y => y.2.2) hk hrU hr.2
      obtain ⟨Q, q1, q2, q3⟩ := this
      exact ⟨Q, q1, q2, fun z hz => hr.1.trans (q3 z hz)⟩
    have hXf : Fine fun y : Y => y.1.1 := by
      intro y O hO hy
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hy
      obtain ⟨Q, q1, q2, q3⟩ := hlt y ε hε
      obtain ⟨Q', q1', q2', q3'⟩ := hgt y ε hε
      refine ⟨Q ∩ Q', q1.inter q1', ⟨q2, q2'⟩, fun z hz => hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [q3 z hz.1, q3' z hz.2]
    have hf0 : Fine fun y : Y => y.1.2.1 := Fine.prodMk
      (Fine.pi fun i => Fine.pi fun j => Fine.of_discrete ((continuous_apply j).comp
        ((continuous_apply i).comp (continuous_fst.comp hw0))))
      (Fine.pi fun i => fine_hedge (hU false) (hne false) hXc hw0 (fun y => y.2.1) hXf i)
    have hf1 : Fine fun y : Y => y.1.2.2 := Fine.prodMk
      (Fine.pi fun i => Fine.pi fun j => Fine.of_discrete ((continuous_apply j).comp
        ((continuous_apply i).comp (continuous_fst.comp hw1))))
      (Fine.pi fun i => fine_hedge (hU true) (hne true) hXc hw1 (fun y => y.2.2) hXf i)
    exact (hXf.prodMk (hf0.prodMk hf1)).zeroDim (f := Subtype.val) IsInducing.subtypeVal
  · intro hcl
    obtain ⟨C, hC, hA, hB⟩ := hcl {y | y.1.1 ≤ 0} {y | 1 ≤ y.1.1} (isClosed_le hXc continuous_const)
      (isClosed_le continuous_const hXc) (disjoint_left.2 fun y h1 h2 => by
        have h1' : y.1.1 ≤ 0 := h1
        have h2' : 1 ≤ y.1.1 := h2
        linarith)
    obtain ⟨G, H, hG, hH, hCG, hCH, hGH⟩ : SeparatedNhds (Subtype.val '' C) (Subtype.val '' Cᶜ) :=
      separatedNhds_iff_disjoint.2 (completely_normal (X := Z)
        (disjoint_closure_val hC.compl.isOpen disjoint_compl_right)
        (disjoint_closure_val hC.isOpen disjoint_compl_left).symm)
    obtain ⟨a, b, ha, hb, hab⟩ := hline (G ∪ H) (hG.union hH) (by
      intro z hz
      by_cases h : (⟨z, hz⟩ : Y) ∈ C
      · exact Or.inl (hCG ⟨_, h, rfl⟩)
      · exact Or.inr (hCH ⟨_, h, rfl⟩))
    have hc : Continuous fun x => sec x a b :=
      continuous_id.prodMk ((continuous_const.prodMk (continuous_hedge _ a)).prodMk
        (continuous_const.prodMk (continuous_hedge _ b)))
    obtain ⟨x0, hx0, hf0⟩ := hpt (-1) 0 (by norm_num)
    obtain ⟨x1, hx1, hf1⟩ := hpt 1 2 (by norm_num)
    have h0 : sec x0 a b ∈ G := hCG ⟨⟨_, hsecY a b ha hb x0 hf0⟩, hA (le_of_lt hx0.2), rfl⟩
    have h1 : sec x1 a b ∈ H := hCH ⟨⟨_, hsecY a b ha hb x1 hf1⟩,
      fun h => hB.le_bot ⟨h, le_of_lt hx1.1⟩, rfl⟩
    obtain ⟨x, -, hxG, hxH⟩ := isPreconnected_univ (α := ℝ) _ _ (hG.preimage hc) (hH.preimage hc)
      (fun x _ => hab x) ⟨x0, mem_univ _, h0⟩ ⟨x1, mem_univ _, h1⟩
    exact hGH.le_bot ⟨hxG, hxH⟩

end WeakSelectionsMetrizable
