import Conjectures.FreeGroupsSuitableSets.Scattered
import Mathlib.Order.CompleteLattice.PiLex
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.T5

/-!
# Theorem 3: a linearly ordered compact space

`LexCube` is the set `[0,1]^{ω₁}` with the lexicographic order and the order topology. It is a
connected compact space, and neither `F(X)` nor `A(X)` has a suitable set (`theorem_3`).

`cyl t a` is the interval of all points that agree with `t` below `a`. It is `I_{t|_a}` in the
written proof.
-/

open Set Filter Topology Cardinal
open EGHShelahGraphAvoidance (Omega1 mk_omega1 exists_upper countable_Iio countable_Iic)

namespace FreeGroupsSuitableSets

/-! ## The space -/

/-- The set `[0,1]^{ω₁}` with the lexicographic order. -/
def LexCube : Type := Lex (Omega1 → Icc (0 : ℝ) 1)

namespace LexCube

noncomputable instance : CompleteLinearOrder LexCube :=
  inferInstanceAs (CompleteLinearOrder (Lex (Omega1 → Icc (0 : ℝ) 1)))

/-- The order topology. -/
noncomputable instance : TopologicalSpace LexCube := Preorder.topology LexCube

instance : OrderTopology LexCube := ⟨rfl⟩

/-- The coordinates of a point. -/
def coord (x : LexCube) (β : Omega1) : Icc (0 : ℝ) 1 := x β

/-- The point with given coordinates. -/
def mk (t : Omega1 → Icc (0 : ℝ) 1) : LexCube := toLex t

@[simp] theorem coord_mk (t : Omega1 → Icc (0 : ℝ) 1) (β : Omega1) : (mk t).coord β = t β := rfl

theorem lt_iff {x y : LexCube} :
    x < y ↔ ∃ i, (∀ j < i, x.coord j = y.coord j) ∧ x.coord i < y.coord i := Iff.rfl

instance : DenselyOrdered LexCube :=
  inferInstanceAs (DenselyOrdered (Lex (Omega1 → Icc (0 : ℝ) 1)))

instance : Nonempty LexCube := ⟨⊥⟩

instance : ConnectedSpace LexCube where
  toNonempty := inferInstance

/-- The points that agree with `t` below `a`. -/
def cyl (t : Omega1 → Icc (0 : ℝ) 1) (a : Omega1) : Set LexCube := {x | ∀ β < a, x.coord β = t β}

theorem ordConnected_cyl (t : Omega1 → Icc (0 : ℝ) 1) (a : Omega1) : (cyl t a).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  by_contra h
  have hne : {β | β < a ∧ z.coord β ≠ t β}.Nonempty := by
    simpa [cyl, Set.Nonempty, exists_prop] using h
  obtain ⟨β, ⟨hβ, hzβ⟩, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min _ hne
  have h1 γ (hγ : γ < β) : z.coord γ = t γ := by
    by_contra h2
    exact hmin γ ⟨hγ.trans hβ, h2⟩ hγ
  rcases lt_or_gt_of_ne hzβ with h2 | h2
  · refine hz.1.not_gt (lt_iff.2 ⟨β, fun γ hγ => ?_, ?_⟩)
    · rw [h1 γ hγ, hx γ (hγ.trans hβ)]
    · rwa [hx β hβ]
  · refine hz.2.not_gt (lt_iff.2 ⟨β, fun γ hγ => ?_, ?_⟩)
    · rw [h1 γ hγ, hy γ (hγ.trans hβ)]
    · rwa [hy β hβ]

theorem exists_lt_cyl (t : Omega1 → Icc (0 : ℝ) 1) (a : Omega1) :
    ∃ x ∈ cyl t a, ∃ y ∈ cyl t a, x < y := by
  classical
  refine ⟨mk fun β => if β < a then t β else 0, fun β hβ => ite_eq_left hβ,
    mk fun β => if β < a then t β else 1, fun β hβ => ite_eq_left hβ,
    lt_iff.2 ⟨a, fun β hβ => ?_, ?_⟩⟩
  · simp [hβ]
  · simp

/-- Every nonempty open interval contains some `cyl t' a'`, and `t'` extends the common part of the
endpoints. -/
theorem exists_cyl_subset {x y : LexCube} (h : x < y) (a : Omega1)
    (ha : ∀ β < a, x.coord β = y.coord β) :
    ∃ t' a', a ≤ a' ∧ (∀ β < a, t' β = x.coord β) ∧ cyl t' a' ⊆ Ioo x y := by
  classical
  obtain ⟨i, h1, h2⟩ := lt_iff.1 h
  obtain ⟨c, h3, h4⟩ := exists_between h2
  obtain ⟨a', ha'⟩ := exists_upper {i} (countable_singleton i)
  have hi : i < a' := ha' i rfl
  have hai : a ≤ i := not_lt.1 fun h' => h2.ne (ha i h')
  have hne {β} (hβ : β < i) : Function.update x.coord i c β = x.coord β :=
    Function.update_of_ne hβ.ne _ _
  refine ⟨Function.update x.coord i c, a', hai.trans hi.le, fun β hβ => hne (hβ.trans_le hai),
    fun z hz => ⟨lt_iff.2 ⟨i, fun j hj => ?_, ?_⟩, lt_iff.2 ⟨i, fun j hj => ?_, ?_⟩⟩⟩
  · rw [hz j (hj.trans hi), hne hj]
  · rw [hz i hi, Function.update_self]; exact h3
  · rw [hz j (hj.trans hi), hne hj, h1 j hj]
  · rw [hz i hi, Function.update_self]; exact h4

end LexCube

open LexCube

/-! ## The partial sums -/

/-- The partial sum `F_s(y) = ∑_{x ≤ y} s(x)`. -/
noncomputable def partialSum (s : FreeTopAbGroup LexCube) (y : LexCube) : ℤ :=
  s.coeff.sum fun x k => if x ≤ y then k else 0

theorem partialSum_eq {s : FreeTopAbGroup LexCube} {w y : LexCube} (h : w ≤ y)
    (hs : ∀ x, w < x → x ≤ y → s.coeff x = 0) : partialSum s y = partialSum s w := by
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h1 : x ≤ w
  · simp [h1, h1.trans h]
  · by_cases h2 : x ≤ y
    · exact (Finsupp.mem_support_iff.1 hx (hs x (not_le.1 h1) h2)).elim
    · simp [h1, h2]

theorem partialSum_add {s : FreeTopAbGroup LexCube} {w z : LexCube} (h : w < z)
    (hs : ∀ x, w < x → x < z → s.coeff x = 0) :
    partialSum s z = partialSum s w + s.coeff z := by
  classical
  have h1 : s.coeff z = s.coeff.sum fun x k => if x = z then k else 0 := by
    rw [Finsupp.sum_ite_eq']
    by_cases hz : z ∈ s.coeff.support
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, Finsupp.notMem_support_iff.1 hz]
  rw [h1, partialSum, partialSum, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h1 : x ≤ w
  · simp [h1, h1.trans h.le, (h1.trans_lt h).ne]
  · rcases lt_trichotomy x z with h2 | h2 | h2
    · exact (Finsupp.mem_support_iff.1 hx (hs x (not_le.1 h1) h2)).elim
    · simp [h2, h.not_ge]
    · simp [h1, h2.not_ge, h2.ne']

/-- One step in the construction of the branch. Every `cyl t a` contains a smaller one on which the
partial sum of some `s ∈ S` is a constant `c ≠ 0`, and which contains no point of the support of
`s`, while the support meets `cyl t a`. -/
theorem exists_step_cyl {S : ℕ → Set (FreeTopAbGroup LexCube)} (hS : IsThin S)
    (t : Omega1 → Icc (0 : ℝ) 1) (a : Omega1) :
    ∃ s ∈ ⋃ n, S n, ∃ t' a', a ≤ a' ∧ (∀ β < a, t' β = t β) ∧
      (∃ x ∈ cyl t a, s.coeff x ≠ 0) ∧ (∀ x ∈ cyl t' a', s.coeff x = 0) ∧
        ∃ c ≠ 0, ∀ y ∈ cyl t' a', partialSum s y = c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_lt_cyl t a
  obtain ⟨m, hm⟩ := exists_between hpq
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_Ioo (a := p) (b := q)).isClosed_compl (isClosed_singleton (x := m))
    (disjoint_singleton_right.2 fun h => h hm)
  obtain ⟨n, s, hs, hne⟩ := hS.exists_pair_ne f.continuous (x := m) (by simp [hf1 rfl])
  obtain ⟨z, hz, hzs⟩ : ∃ z ∈ Ioo p q, s.coeff z ≠ 0 := by
    by_contra! h
    refine hne (Finset.sum_eq_zero fun x hx => ?_)
    by_cases h1 : x ∈ Ioo p q
    · exact (Finsupp.mem_support_iff.1 hx (h x h1)).elim
    · change _ * f x = 0
      rw [hf0 h1]; simp
  have hsub : Icc p q ⊆ cyl t a := (ordConnected_cyl t a).out hp hq
  have hfin : {x | s.coeff x ≠ 0}.Finite :=
    s.coeff.support.finite_toSet.subset fun x hx => Finsupp.mem_support_iff.2 hx
  obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ : ∃ w ∈ Ico p z, ∀ x, w < x → x < z → s.coeff x = 0 := by
    obtain ⟨w, hw, hmax⟩ := (((hfin.inter_of_left (Ico p z)).insert p)).exists_maximal
      (insert_nonempty _ _)
    have h1 : w ∈ Ico p z := by
      rcases hw with rfl | h
      · exact ⟨le_rfl, hz.1⟩
      · exact h.2
    refine ⟨w, h1, fun x h2 h3 => ?_⟩
    by_contra h4
    exact h2.not_ge (hmax (.inr ⟨h4, h1.1.trans h2.le, h3⟩) h2.le)
  obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ : ∃ v ∈ Ioc z q, ∀ x, z < x → x < v → s.coeff x = 0 := by
    obtain ⟨v, hv, hmin⟩ := (((hfin.inter_of_left (Ioc z q)).insert q)).exists_minimal
      (insert_nonempty _ _)
    have h1 : v ∈ Ioc z q := by
      rcases hv with rfl | h
      · exact ⟨hz.2, le_rfl⟩
      · exact h.2
    refine ⟨v, h1, fun x h2 h3 => ?_⟩
    by_contra h4
    exact h3.not_ge (hmin (.inr ⟨h4, h2, h3.le.trans h1.2⟩) h3.le)
  have hzc : z ∈ cyl t a := hsub ⟨hz.1.le, hz.2.le⟩
  have hwc : w ∈ cyl t a := hsub ⟨hw1, (hw2.trans hz.2).le⟩
  have hvc : v ∈ cyl t a := hsub ⟨(hz.1.trans hv1).le, hv2⟩
  refine ⟨s, mem_iUnion.2 ⟨n, hs⟩, ?_⟩
  by_cases h0 : partialSum s w = 0
  · obtain ⟨t', a', h1, h2, h3⟩ := exists_cyl_subset hv1 a fun β hβ => by rw [hzc β hβ, hvc β hβ]
    refine ⟨t', a', h1, fun β hβ => (h2 β hβ).trans (hzc β hβ), ⟨z, hzc, hzs⟩,
      fun x hx => hv x (h3 hx).1 (h3 hx).2, s.coeff z, hzs, fun y hy => ?_⟩
    rw [partialSum_eq (h3 hy).1.le fun x h4 h5 => hv x h4 (h5.trans_lt (h3 hy).2),
      partialSum_add hw2 hw, h0, zero_add]
  · obtain ⟨t', a', h1, h2, h3⟩ := exists_cyl_subset hw2 a fun β hβ => by rw [hwc β hβ, hzc β hβ]
    exact ⟨t', a', h1, fun β hβ => (h2 β hβ).trans (hwc β hβ), ⟨z, hzc, hzs⟩,
      fun x hx => hw x (h3 hx).1 (h3 hx).2, partialSum s w, h0, fun y hy =>
        partialSum_eq (h3 hy).1.le fun x h4 h5 => hw x h4 (h5.trans_lt (h3 hy).2)⟩

/-- The branch of length `ω₁`. -/
theorem exists_branch_cyl {S : ℕ → Set (FreeTopAbGroup LexCube)} (hS : IsThin S) :
    ∃ (t : Omega1 → Omega1 → Icc (0 : ℝ) 1) (a : Omega1 → Omega1)
      (s : Omega1 → FreeTopAbGroup LexCube), (∀ ξ, s ξ ∈ ⋃ n, S n) ∧
      (∀ η ξ, η < ξ → cyl (t ξ) (a ξ) ⊆ cyl (t η) (a η)) ∧
      (∀ η ξ, η < ξ → ∃ x ∈ cyl (t η) (a η), (s ξ).coeff x ≠ 0) ∧
      (∀ ξ, ∀ x ∈ cyl (t ξ) (a ξ), (s ξ).coeff x = 0) ∧
      ∀ ξ, ∃ c ≠ 0, ∀ y ∈ cyl (t ξ) (a ξ), partialSum (s ξ) y = c := by
  classical
  let V := (Omega1 → Icc (0 : ℝ) 1) × Omega1 × FreeTopAbGroup LexCube
  let R : Omega1 → (Omega1 → V) → V → Prop := fun ξ f v =>
    v.2.2 ∈ ⋃ n, S n ∧ (∀ η < ξ, (f η).2.1 ≤ v.2.1 ∧ ∀ β < (f η).2.1, v.1 β = (f η).1 β) ∧
      (∀ η < ξ, ∃ x ∈ cyl (f η).1 (f η).2.1, v.2.2.coeff x ≠ 0) ∧
      (∀ x ∈ cyl v.1 v.2.1, v.2.2.coeff x = 0) ∧
      ∃ c ≠ 0, ∀ y ∈ cyl v.1 v.2.1, partialSum v.2.2 y = c
  have : Nonempty V := ⟨(fun _ => 0, Classical.arbitrary _, 1)⟩
  obtain ⟨f, hf⟩ := exists_recursion (R := R) (fun ξ f g v hfg h =>
    ⟨h.1, fun η hη => hfg η hη ▸ h.2.1 η hη, fun η hη => hfg η hη ▸ h.2.2.1 η hη, h.2.2.2⟩)
    fun ξ f hf => by
      obtain ⟨a, ha⟩ := exists_upper ((fun η => (f η).2.1) '' Iio ξ) ((countable_Iio ξ).image _)
      let t : Omega1 → Icc (0 : ℝ) 1 := fun β =>
        if h : ∃ η < ξ, β < (f η).2.1 then (f h.choose).1 β else 0
      have ht η (hη : η < ξ) β (hβ : β < (f η).2.1) : t β = (f η).1 β := by
        have h : ∃ η < ξ, β < (f η).2.1 := ⟨η, hη, hβ⟩
        have h1 : t β = (f h.choose).1 β := dite_eq_left h
        rw [h1]
        obtain ⟨h2, h3⟩ := h.choose_spec
        rcases lt_trichotomy h.choose η with h4 | h4 | h4
        · exact (((hf η hη).2.1 _ h4).2 β h3).symm
        · rw [h4]
        · exact ((hf _ h2).2.1 η h4).2 β hβ
      have hle η (hη : η < ξ) : (f η).2.1 < a := ha _ ⟨η, hη, rfl⟩
      obtain ⟨s, hs, t', a', h1, h2, ⟨x, hx, hxs⟩, h4, h5⟩ := exists_step_cyl hS t a
      refine ⟨(t', a', s), hs, fun η hη => ⟨(hle η hη).le.trans h1, fun β hβ => ?_⟩,
        fun η hη => ⟨x, fun β hβ => ?_, hxs⟩, h4, h5⟩
      · exact (h2 β (hβ.trans (hle η hη))).trans (ht η hη β hβ)
      · exact (hx β (hβ.trans (hle η hη))).trans (ht η hη β hβ)
  refine ⟨fun ξ => (f ξ).1, fun ξ => (f ξ).2.1, fun ξ => (f ξ).2.2, fun ξ => (hf ξ).1,
    fun η ξ h x hx β hβ => ?_, fun η ξ h => (hf ξ).2.2.1 η h, fun ξ => (hf ξ).2.2.2.1,
    fun ξ => (hf ξ).2.2.2.2⟩
  obtain ⟨h1, h2⟩ := (hf ξ).2.1 η h
  exact (hx β (hβ.trans_le h1)).trans (h2 β hβ)

/-- The space of Theorem 3 has no thin set. -/
theorem not_isThin_lexCube (S : ℕ → Set (FreeTopAbGroup LexCube)) : ¬ IsThin S := by
  classical
  intro hS
  obtain ⟨t, a, s, hs, hmono, hmeet, hzero, hc⟩ := exists_branch_cyl hS
  have hsinj : Function.Injective s := by
    have h (η ξ : Omega1) (hlt : η < ξ) : s η ≠ s ξ := fun h => by
      obtain ⟨x, hx, h1⟩ := hmeet η ξ hlt
      exact h1 (h ▸ hzero η x hx)
    intro η ξ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact h η ξ h1 heq
    · exact h ξ η h1 heq.symm
  obtain ⟨n, hn⟩ : ∃ n, ¬ {ξ | s ξ ∈ S n}.Countable := by
    by_contra! h
    refine not_countable_omega1 ((countable_iUnion h).mono fun ξ _ => ?_)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hs ξ)
    exact mem_iUnion.2 ⟨n, hn⟩
  have hinf : {ξ | s ξ ∈ S n}.Infinite := fun h => hn h.countable
  let e : ℕ ↪ {ξ | s ξ ∈ S n} := hinf.natEmbedding
  obtain ⟨η, hη⟩ := exists_upper (range fun i => (e i : Omega1)) (countable_range _)
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_lt_cyl (t η) (a η)
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := p))
    (isClosed_Ici (a := q)) (disjoint_left.2 fun x h1 h2 => hpq.not_ge (le_trans h2 h1))
  have hpair (i : ℕ) : pair g (s (e i)) =
      ((chi univ (s (e i)) - partialSum (s (e i)) p : ℤ) : ℝ) := by
    have hsub : Icc p q ⊆ cyl (t (e i)) (a (e i)) :=
      ((ordConnected_cyl _ _).out hp hq).trans (hmono _ _ (hη _ ⟨i, rfl⟩))
    rw [pair, chi, partialSum, ← Finsupp.sum_sub, Finsupp.sum, Finsupp.sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases h1 : x ≤ p
    · rw [hg0 h1]; simp [h1]
    · by_cases h2 : q ≤ x
      · rw [hg1 h2]; simp [h1]
      · exact (Finsupp.mem_support_iff.1 hx
          (hzero _ x (hsub ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩))).elim
  have h1 := ((lemma_2 hS isClopen_univ univ_nonempty).1 n).union
    (hS.finite_pair g.continuous one_pos n)
  have h3 : (fun i => s (e i)) '' (univ : Set ℕ) ⊆ {s | s ∈ S n ∧ chi univ s ≠ 0} ∪
      {s | s ∈ S n ∧ 1 ≤ |pair g s|} := ?_
  · exact infinite_univ ((h1.subset h3).of_finite_image
      (hsinj.comp (Subtype.val_injective.comp e.injective)).injOn)
  · rintro _ ⟨i, -, rfl⟩
    by_cases h2 : chi univ (s (e i)) = 0
    · refine .inr ⟨(e i).2, ?_⟩
      obtain ⟨c, hc0, hc⟩ := hc (e i)
      rw [hpair, h2, hc p (hmono _ _ (hη _ ⟨i, rfl⟩) hp), ← Int.cast_abs, zero_sub, abs_neg]
      exact_mod_cast Int.one_le_abs hc0
    · exact .inl ⟨(e i).2, h2⟩

/-- **Theorem 3.** The set `[0,1]^{ω₁}` with the lexicographic order is a connected compact
Hausdorff space in its order topology, and neither `F(X)` nor `A(X)` has a suitable set. -/
theorem theorem_3 : OrderTopology LexCube ∧ CompactSpace LexCube ∧ T2Space LexCube ∧
    ConnectedSpace LexCube ∧ (¬ ∃ S : Set (FreeTopGroup LexCube), IsSuitable S) ∧
      ¬ ∃ S : Set (FreeTopAbGroup LexCube), IsSuitable S := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := lemma_1 (.inl h)
    exact not_isThin_lexCube S hS
  · obtain ⟨S, hS⟩ := lemma_1 (.inr h)
    exact not_isThin_lexCube S hS

end FreeGroupsSuitableSets
