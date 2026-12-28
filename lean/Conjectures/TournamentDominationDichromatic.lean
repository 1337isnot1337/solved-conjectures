import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Domination in tournaments and the fractional dichromatic number

Colinot and Newman (arXiv 2609.35186v2, Section 5.1) conjectured that every tournament `T`
satisfies `γ⁺(T) ≤ ⌊χ_f(T)⌋ + 1` (Conjecture 4) and `γ⁺(T) ≤ ⌈χ_f(T)⌉` (Conjecture 5).  Here
`γ⁺` is the least size of a dominating set and `χ_f` is the fractional dichromatic number.  Both
are false.  The written proof is `results/tournament-domination-fractional-dichromatic/PROOF.md`.

Digraphs are Mathlib's `Digraph`.  Main statements:

* `lemma_2`: a semicomplete digraph can be replaced by a tournament with the same (magic)
  domination number and no larger fractional dichromatic number;
* `lemma_3`: the resulting sum construction for finitely many tournaments;
* `theorem_1_part_1`, `theorem_1_part_2`, `theorem_1_part_3`: the three parts of Theorem 1;
* `conjecture_4_false`, `conjecture_5_false`: the two disproofs;
* `difference_unbounded`, `no_additive_constant`, `three_halves_le`: the consequences for bounds
  of the form `a χ_f(T) + b`;
* `residueJoin_spec`, `propertyStar_19`, `propertyStar_67`, `explicit_114`, `explicit_670`: the
  explicit examples of Section 3.

The written proof of Lemma 2 orients the arcs between copies at random.  Here they are given by
the explicit relation of `exists_copies`, so no counting of outcomes is needed.
-/

namespace TournamentDominationDichromatic

open Finset

universe u

variable {V W : Type u}

/-! ## Definitions -/

/-- A semicomplete digraph: no loops, and at least one arc between two distinct vertices. -/
structure IsSemicomplete (D : Digraph V) : Prop where
  loopless : ∀ v, ¬ D.Adj v v
  total : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- A tournament: no loops and exactly one arc between two distinct vertices.  (`asymm` with
`u = v` excludes loops.) -/
structure IsTournament (D : Digraph V) : Prop where
  asymm : ∀ u v, D.Adj u v → ¬ D.Adj v u
  total : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- `S` is acyclic in `D`: the digraph induced on `S` has no closed directed walk of positive
length, equivalently no directed cycle. -/
def IsAcyclicSet (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) v v

open scoped Classical in
/-- A fractional cover: nonnegative weights on the acyclic vertex sets (all other sets get
weight 0) such that every vertex lies in sets of total weight at least 1. -/
structure IsFractionalCover [Fintype V] (D : Digraph V) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  acyclic : ∀ S, ¬ IsAcyclicSet D S → w S = 0
  covers : ∀ v, 1 ≤ ∑ S : Finset V, if v ∈ S then w S else 0

/-- The fractional dichromatic number: the least total weight of a fractional cover.
`exists_cover_eq` shows that the infimum is attained if `D` has no loops. -/
noncomputable def fracDichromatic [Fintype V] (D : Digraph V) : ℝ :=
  sInf {c | ∃ w, IsFractionalCover D w ∧ ∑ S, w S = c}

/-- `X` is dominating: every vertex outside `X` has an in-neighbour in `X`. -/
def IsDominating (D : Digraph V) (X : Finset V) : Prop :=
  ∀ v, v ∉ X → ∃ x ∈ X, D.Adj x v

/-- The domination number `γ⁺`: the least size of a dominating set. -/
noncomputable def domNum (D : Digraph V) : ℕ :=
  sInf {k | ∃ X : Finset V, IsDominating D X ∧ X.card = k}

/-- No vertex has arcs to all vertices of `X`. -/
def IsMagicSet (D : Digraph V) (X : Finset V) : Prop :=
  ¬ ∃ v, ∀ x ∈ X, D.Adj v x

/-- The magic domination number `γ*`: the least size of a set `X` such that no vertex has arcs
to all vertices of `X`. -/
noncomputable def magicNum (D : Digraph V) : ℕ :=
  sInf {k | ∃ X : Finset V, IsMagicSet D X ∧ X.card = k}

/-! ## Basic facts -/

theorem IsTournament.loopless {D : Digraph V} (h : IsTournament D) (v : V) : ¬ D.Adj v v :=
  fun hv => h.asymm v v hv hv

theorem IsTournament.semicomplete {D : Digraph V} (h : IsTournament D) : IsSemicomplete D :=
  ⟨h.loopless, h.total⟩

/-- In a tournament the acyclic sets are the transitive ones. -/
theorem IsTournament.isAcyclicSet_iff {D : Digraph V} (h : IsTournament D) (S : Finset V) :
    IsAcyclicSet D S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, D.Adj a b → D.Adj b c → D.Adj a c := by
  constructor
  · intro hS a ha b hb c hc hab hbc
    by_cases hac : a = c
    · subst hac
      exact absurd hbc (h.asymm _ _ hab)
    · refine (h.total a c hac).resolve_right fun hca => hS a ?_
      exact ((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail ⟨hc, ha, hca⟩
  · intro hS v hv
    have key : ∀ b, Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) v b →
        v ∈ S ∧ b ∈ S ∧ D.Adj v b := by
      intro b hb
      induction hb with
      | single h1 => exact h1
      | tail _ h2 ih => exact ⟨ih.1, h2.2.1, hS _ ih.1 _ ih.2.1 _ h2.2.1 ih.2.2 h2.2.2⟩
    exact h.loopless v (key v hv).2.2

/-- In a semicomplete digraph an acyclic set contains no two vertices joined in both directions,
and the arcs inside it are transitive.  So it induces a transitive tournament. -/
theorem IsSemicomplete.transitive_of_isAcyclicSet {D : Digraph V} (h : IsSemicomplete D)
    {S : Finset V} (hS : IsAcyclicSet D S) :
    (∀ a ∈ S, ∀ b ∈ S, D.Adj a b → ¬ D.Adj b a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, D.Adj a b → D.Adj b c → D.Adj a c := by
  have h2 : ∀ a ∈ S, ∀ b ∈ S, D.Adj a b → ¬ D.Adj b a := fun a ha b hb hab hba =>
    hS a ((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, ha, hba⟩)
  refine ⟨h2, fun a ha b hb c hc hab hbc => (h.total a c ?_).resolve_right fun hca => hS a ?_⟩
  · rintro rfl
    exact h2 a ha b hb hab hbc
  · exact ((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail ⟨hc, ha, hca⟩

/-- In a tournament a set is dominating if and only if no vertex has arcs to all of it. -/
theorem IsTournament.isDominating_iff {D : Digraph V} (h : IsTournament D) (X : Finset V) :
    IsDominating D X ↔ IsMagicSet D X := by
  constructor
  · rintro hX ⟨v, hv⟩
    have hvX : v ∉ X := fun hm => h.loopless v (hv v hm)
    obtain ⟨x, hx, hxv⟩ := hX v hvX
    exact h.asymm _ _ hxv (hv x hx)
  · intro hX v hvX
    by_contra hcon
    push Not at hcon
    refine hX ⟨v, fun x hx => (h.total v x ?_).resolve_right (hcon x hx)⟩
    rintro rfl
    exact hvX hx

/-- In a tournament the two domination numbers agree. -/
theorem IsTournament.magicNum_eq {D : Digraph V} (h : IsTournament D) :
    magicNum D = domNum D := by
  simp only [magicNum, domNum, h.isDominating_iff]

theorem exists_magicSet [Fintype V] {D : Digraph V} (h : ∀ v, ¬ D.Adj v v) :
    ∃ X : Finset V, IsMagicSet D X ∧ X.card = magicNum D :=
  Nat.sInf_mem (s := {k | ∃ X : Finset V, IsMagicSet D X ∧ X.card = k})
    ⟨_, univ, fun ⟨v, hv⟩ => h v (hv v (mem_univ v)), rfl⟩

theorem magicNum_le {D : Digraph V} {X : Finset V} (h : IsMagicSet D X) :
    magicNum D ≤ X.card := Nat.sInf_le ⟨X, h, rfl⟩

theorem exists_beats_of_card_lt {D : Digraph V} {X : Finset V} (h : X.card < magicNum D) :
    ∃ v, ∀ x ∈ X, D.Adj v x := by
  by_contra hcon
  exact absurd (magicNum_le (D := D) (X := X) hcon) (by omega)

theorem le_magicNum [Fintype V] {D : Digraph V} (hl : ∀ v, ¬ D.Adj v v) {k : ℕ}
    (h : ∀ X : Finset V, X.card < k → ∃ v, ∀ x ∈ X, D.Adj v x) : k ≤ magicNum D := by
  obtain ⟨X, hX, hc⟩ := exists_magicSet hl
  by_contra hcon
  exact hX (h X (by omega))

/-- The minimum in the definition of `domNum` is attained. -/
theorem exists_dominating [Fintype V] (D : Digraph V) :
    ∃ X : Finset V, IsDominating D X ∧ X.card = domNum D :=
  Nat.sInf_mem (s := {k | ∃ X : Finset V, IsDominating D X ∧ X.card = k})
    ⟨_, univ, fun v hv => absurd (mem_univ v) hv, rfl⟩

/-- A set is acyclic if its arcs increase for some transitive irreflexive relation. -/
theorem isAcyclicSet_of_lt {D : Digraph V} {S : Finset V} (r : V → V → Prop)
    (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a)
    (h : ∀ a ∈ S, ∀ b ∈ S, D.Adj a b → r a b) : IsAcyclicSet D S := by
  intro v hv
  have key : ∀ b, Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) v b → r v b := by
    intro b hb
    induction hb with
    | single h1 => exact h _ h1.1 _ h1.2.1 h1.2.2
    | tail _ h2 ih => exact htr _ _ _ ih (h _ h2.1 _ h2.2.1 h2.2.2)
  exact hirr v (key v hv)

theorem isAcyclicSet_map {D : Digraph V} {E : Digraph W} (f : V ↪ W)
    (hf : ∀ a b, E.Adj (f a) (f b) → D.Adj a b) {S : Finset V} (hS : IsAcyclicSet D S) :
    IsAcyclicSet E (S.map f) := by
  refine isAcyclicSet_of_lt (fun x y => ∃ a b, f a = x ∧ f b = y ∧
    Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) a b) ?_ ?_ ?_
  · rintro _ _ _ ⟨a, b, rfl, rfl, h⟩ ⟨b', c, hb, rfl, h'⟩
    cases f.injective hb
    exact ⟨a, c, rfl, rfl, h.trans h'⟩
  · rintro _ ⟨a, b, rfl, hb, h⟩
    cases f.injective hb
    exact hS _ h
  · intro x hx y hy h
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact ⟨a, b, rfl, rfl, .single ⟨ha, hb, hf _ _ h⟩⟩

/-! ## Fractional covers -/

section covers

variable [Fintype V] [Fintype W]

theorem bddBelow_covers (D : Digraph V) :
    BddBelow {c | ∃ w, IsFractionalCover D w ∧ ∑ S, w S = c} :=
  ⟨0, by rintro c ⟨w, hw, rfl⟩; exact sum_nonneg fun S _ => hw.nonneg S⟩

open scoped Classical in
/-- An indexed family of acyclic sets with weights that covers every vertex bounds the fractional
dichromatic number by its total weight. -/
theorem fracDichromatic_le_of_family {ι : Type*} [Fintype ι] (D : Digraph V)
    (F : ι → Finset V) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hF : ∀ i, c i ≠ 0 → IsAcyclicSet D (F i))
    (hcov : ∀ v, 1 ≤ ∑ i, if v ∈ F i then c i else 0) :
    fracDichromatic D ≤ ∑ i, c i := by
  refine csInf_le (bddBelow_covers D) ⟨fun S => ∑ i, if F i = S then c i else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S
    exact sum_nonneg fun i _ => by split_ifs <;> simp [hc]
  · intro S hS
    refine sum_eq_zero fun i _ => ?_
    split_ifs with h
    · by_contra h0
      exact hS (h ▸ hF i h0)
    · rfl
  · intro v
    refine (hcov v).trans (le_of_eq ?_)
    simp_rw [← sum_filter (s := (univ : Finset (Finset V)))]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [sum_ite_eq]
  · rw [sum_comm]
    simp

open scoped Classical in
/-- A fractional cover exists: give weight 1 to every acyclic set. -/
theorem exists_cover {D : Digraph V} (hD : ∀ v, ¬ D.Adj v v) : ∃ w, IsFractionalCover D w := by
  refine ⟨fun S => if IsAcyclicSet D S then 1 else 0, ⟨?_, ?_, ?_⟩⟩
  · intro S
    split_ifs <;> norm_num
  · intro S hS
    simp [hS]
  · intro v
    have hv : IsAcyclicSet D {v} := by
      refine isAcyclicSet_of_lt (fun _ _ => False) (by simp) (by simp) ?_
      intro a ha b hb hab
      rw [mem_singleton] at ha hb
      subst ha hb
      exact hD _ hab
    refine le_trans (by simp [hv]) (single_le_sum (s := univ)
      (f := fun S : Finset V => if v ∈ S then (if IsAcyclicSet D S then (1 : ℝ) else 0) else 0)
      (fun S _ => ?_) (mem_univ {v}))
    split_ifs <;> norm_num

/-- For a digraph without loops the infimum in the definition of the fractional dichromatic number
is a minimum. -/
theorem exists_cover_eq {D : Digraph V} (hD : ∀ v, ¬ D.Adj v v) :
    ∃ w, IsFractionalCover D w ∧ ∑ S, w S = fracDichromatic D := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_cover hD
  let K : Set (Finset V → ℝ) := {w | IsFractionalCover D w ∧ ∑ S, w S ≤ ∑ S, w₀ S}
  have hKeq : K = (⋂ S, {w | 0 ≤ w S}) ∩ (⋂ S, {w | ¬ IsAcyclicSet D S → w S = 0}) ∩
      (⋂ v, {w | 1 ≤ ∑ S : Finset V, if v ∈ S then w S else 0}) ∩
      {w | ∑ S, w S ≤ ∑ S, w₀ S} := by
    ext w
    simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨⟨h.nonneg, h.acyclic⟩, fun v => by convert h.covers v⟩, h'⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h2, fun v => by convert h3 v⟩, h4⟩
  have hclosed : IsClosed K := by
    rw [hKeq]
    refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)
    · refine isClosed_iInter fun S => ?_
      by_cases hS : IsAcyclicSet D S
      · simp [hS]
      · simpa [hS] using isClosed_eq (continuous_apply S) continuous_const
    · refine isClosed_iInter fun v => isClosed_le continuous_const ?_
      refine continuous_finsetSum _ fun S _ => ?_
      split_ifs
      · exact continuous_apply S
      · exact continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun S _ => continuous_apply S) continuous_const
  have hcomp : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Finset V → ℝ)) (b := fun _ => ∑ S, w₀ S)).of_isClosed_subset
      hclosed ?_
    rintro w ⟨h, h'⟩
    exact ⟨h.nonneg, fun S =>
      (single_le_sum (fun S _ => h.nonneg S) (mem_univ S)).trans h'⟩
  obtain ⟨w, hw, hmin⟩ := hcomp.exists_isMinOn ⟨w₀, hw₀, le_rfl⟩
    (f := fun w => ∑ S, w S) (continuous_finsetSum _ fun S _ => continuous_apply S).continuousOn
  refine ⟨w, hw.1, le_antisymm ?_ (csInf_le (bddBelow_covers D) ⟨w, hw.1, rfl⟩)⟩
  refine le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_
  rintro c ⟨w', hw', rfl⟩
  by_cases hle : ∑ S, w' S ≤ ∑ S, w₀ S
  · exact hmin ⟨hw', hle⟩
  · exact hw.2.trans (not_le.1 hle).le

theorem fracDichromatic_nonneg (D : Digraph V) : 0 ≤ fracDichromatic D :=
  Real.sInf_nonneg (by rintro c ⟨w, hw, rfl⟩; exact sum_nonneg fun S _ => hw.nonneg S)

end covers

/-! ## Section 1: from semicomplete digraphs to tournaments -/

/-- Replace every vertex of `D` by `N` copies in a transitive order.  Single arcs of `D` are
copied.  For a pair joined in both directions, the relation `R` on the copies decides; `pr` says
which of the two vertices comes first. -/
def blowup (D : Digraph V) (pr : V → V → Prop) {N : ℕ} (R : Fin N → Fin N → Prop) :
    Digraph (V × Fin N) where
  Adj x y := (x.1 = y.1 ∧ x.2 < y.2) ∨
    (D.Adj x.1 y.1 ∧
      (¬ D.Adj y.1 x.1 ∨ (pr x.1 y.1 ∧ R x.2 y.2) ∨ (pr y.1 x.1 ∧ ¬ R y.2 x.2)))

section blowup

variable {D : Digraph V} {pr : V → V → Prop} {N : ℕ} {R : Fin N → Fin N → Prop}

theorem blowup_isTournament (hD : IsSemicomplete D) (hpr : ∀ u v, u ≠ v → (pr u v ↔ ¬ pr v u)) :
    IsTournament (blowup D pr R) := by
  constructor
  · rintro ⟨u, i⟩ ⟨v, j⟩ h h'
    simp only [blowup] at h h'
    by_cases huv : u = v
    · subst huv
      have := hD.loopless u
      simp only [this, false_and, or_false, true_and] at h h'
      exact lt_asymm h h'
    · have h1 := hpr u v huv
      have h2 : v ≠ u := Ne.symm huv
      simp only [huv, h2, false_and, false_or] at h h'
      tauto
  · rintro ⟨u, i⟩ ⟨v, j⟩ hne
    simp only [blowup]
    by_cases huv : u = v
    · subst huv
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · have h1 := hpr u v huv
      have h2 := hD.total u v huv
      tauto

theorem blowup_fracDichromatic_le [Fintype V] (hD : IsSemicomplete D) :
    fracDichromatic (blowup D pr R) ≤ fracDichromatic D := by
  classical
  obtain ⟨w, hw, hsum⟩ := exists_cover_eq hD.loopless
  rw [← hsum]
  refine fracDichromatic_le_of_family _ (fun S => S ×ˢ univ) w hw.nonneg ?_ ?_
  · intro S hS0
    have hS : IsAcyclicSet D S := by
      by_contra h
      exact hS0 (hw.acyclic S h)
    let r : V → V → Prop := Relation.TransGen fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b
    refine isAcyclicSet_of_lt (fun x y => r x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) ?_ ?_ ?_
    · rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩ (h | ⟨h, h1⟩) (h' | ⟨h', h1'⟩)
      · exact Or.inl (h.trans h')
      · dsimp only at h'
        subst h'
        exact Or.inl h
      · dsimp only at h
        subst h
        exact Or.inl h'
      · exact Or.inr ⟨h.trans h', h1.trans h1'⟩
    · rintro ⟨a, i⟩ (h | ⟨_, h⟩)
      · exact hS a h
      · exact lt_irrefl _ h
    · rintro ⟨a, i⟩ ha ⟨b, j⟩ hb (h | h)
      · exact Or.inr h
      · exact Or.inl (.single ⟨(mem_product.1 ha).1, (mem_product.1 hb).1, h.1⟩)
  · rintro ⟨v, i⟩
    refine (hw.covers v).trans (le_of_eq (sum_congr rfl fun S _ => ?_))
    simp

/-- If every small set of copies is beaten by some copy, the blow-up keeps the magic domination
number. -/
theorem blowup_domNum [Fintype V] (hD : IsSemicomplete D)
    (hpr : ∀ u v, u ≠ v → (pr u v ↔ ¬ pr v u)) (hN : 0 < N)
    (hR : ∀ J : Finset (Fin N), J.card < magicNum D → ∃ i, ∀ j ∈ J, R i j ∧ ¬ R j i) :
    domNum (blowup D pr R) = magicNum D := by
  classical
  have hT := blowup_isTournament (R := R) hD hpr
  rw [← hT.magicNum_eq]
  apply le_antisymm
  · obtain ⟨X, hX, hc⟩ := exists_magicSet hD.loopless
    rw [← hc]
    refine (magicNum_le (X := X.image fun x => (x, (⟨0, hN⟩ : Fin N))) ?_).trans card_image_le
    rintro ⟨⟨v, i⟩, hv⟩
    refine hX ⟨v, fun x hx => ?_⟩
    rcases hv _ (mem_image_of_mem _ hx) with ⟨_, h⟩ | h
    · exact absurd h (Nat.not_lt_zero _)
    · exact h.1
  · refine le_magicNum hT.loopless fun X hX => ?_
    obtain ⟨u, hu⟩ := exists_beats_of_card_lt (D := D) (X := X.image Prod.fst)
      (card_image_le.trans_lt hX)
    obtain ⟨i, hi⟩ := hR (X.image Prod.snd) (card_image_le.trans_lt hX)
    refine ⟨(u, i), fun x hx => Or.inr ⟨hu _ (mem_image_of_mem _ hx), Or.inr ?_⟩⟩
    have h1 := hi _ (mem_image_of_mem _ hx)
    have h2 : u ≠ x.1 := by
      intro h
      have h3 := hu _ (mem_image_of_mem _ hx)
      rw [← h] at h3
      exact hD.loopless _ h3
    have h4 := hpr u x.1 h2
    dsimp only
    tauto

end blowup

/-- For every `k` there is a relation on a finite set of copies in which every set of at most `k`
copies is beaten by some copy.  A copy is a pair `(p, q)` of a point `p` among `k * k + 1` points
and a set `q` of at most `k` points; `(p, q)` is related to `(p', q')` if `p ∉ q'`. -/
theorem exists_copies (k : ℕ) : ∃ (N : ℕ) (R : Fin N → Fin N → Prop), 0 < N ∧
    ∀ J : Finset (Fin N), J.card ≤ k → ∃ i, ∀ j ∈ J, R i j ∧ ¬ R j i := by
  classical
  let I := Fin (k * k + 1) × {q : Finset (Fin (k * k + 1)) // q.card ≤ k}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i j => (e.symm i).1 ∉ (e.symm j).2.1,
    Fintype.card_pos_iff.2 ⟨(0, ⟨∅, by simp⟩)⟩, fun J hJ => ?_⟩
  have h1 : (J.biUnion fun j => (e.symm j).2.1).card < Fintype.card (Fin (k * k + 1)) := by
    rw [Fintype.card_fin, Nat.lt_succ_iff]
    exact (card_biUnion_le_card_mul _ _ k fun j _ => (e.symm j).2.2).trans
      (Nat.mul_le_mul_right k hJ)
  obtain ⟨p, hp⟩ : ∃ p, p ∉ J.biUnion fun j => (e.symm j).2.1 := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_iff_forall.2 hcon, card_univ] at h1
    exact lt_irrefl _ h1
  refine ⟨e (p, ⟨J.image fun j => (e.symm j).1, card_image_le.trans hJ⟩), fun j hj => ?_⟩
  simp only [Equiv.symm_apply_apply, not_not]
  exact ⟨fun h => hp (mem_biUnion.2 ⟨j, hj, h⟩), mem_image_of_mem _ hj⟩

/-- **Lemma 2.**  For every semicomplete digraph `D` there is a tournament `T` with
`γ⁺(T) = γ*(D)` whose fractional dichromatic number is at most that of `D`. -/
theorem lemma_2 [Fintype V] (D : Digraph V) (hD : IsSemicomplete D) :
    ∃ (N : ℕ) (T : Digraph (V × Fin N)), 0 < N ∧ IsTournament T ∧ domNum T = magicNum D ∧
      fracDichromatic T ≤ fracDichromatic D := by
  obtain ⟨N, R, hN, hR⟩ := exists_copies (magicNum D)
  let e := Fintype.equivFin V
  have hpr : ∀ u v, u ≠ v → (e u < e v ↔ ¬ e v < e u) := by
    intro u v h
    have h1 : e u ≠ e v := fun h' => h (e.injective h')
    rw [not_lt]
    exact ⟨le_of_lt, fun h2 => lt_of_le_of_ne h2 h1⟩
  exact ⟨N, blowup D (fun u v => e u < e v) R, hN, blowup_isTournament hD hpr,
    blowup_domNum hD hpr hN fun J hJ => hR J hJ.le, blowup_fracDichromatic_le hD⟩

/-- The disjoint union of two digraphs with arcs in both directions between the parts. -/
def join (A : Digraph V) (B : Digraph W) : Digraph (V ⊕ W) where
  Adj
    | .inl a, .inl a' => A.Adj a a'
    | .inr b, .inr b' => B.Adj b b'
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True

section join

variable {A : Digraph V} {B : Digraph W}

theorem join_isSemicomplete (hA : IsSemicomplete A) (hB : IsSemicomplete B) :
    IsSemicomplete (join A B) := by
  constructor
  · rintro (a | b)
    · exact hA.loopless a
    · exact hB.loopless b
  · rintro (a | b) (a' | b') h
    · exact hA.total a a' fun h' => h (by rw [h'])
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact hB.total b b' fun h' => h (by rw [h'])

variable [Fintype V] [Fintype W]

theorem join_magicNum (hA : IsSemicomplete A) (hB : IsSemicomplete B) :
    magicNum (join A B) = magicNum A + magicNum B := by
  classical
  apply le_antisymm
  · obtain ⟨X, hX, hXc⟩ := exists_magicSet hA.loopless
    obtain ⟨Y, hY, hYc⟩ := exists_magicSet hB.loopless
    rw [← hXc, ← hYc, ← card_disjSum]
    refine magicNum_le ?_
    rintro ⟨v | v, hv⟩
    · exact hX ⟨v, fun x hx => hv (.inl x) (inl_mem_disjSum.2 hx)⟩
    · exact hY ⟨v, fun x hx => hv (.inr x) (inr_mem_disjSum.2 hx)⟩
  · refine le_magicNum (join_isSemicomplete hA hB).loopless fun X hX => ?_
    have hc : X.toLeft.card + X.toRight.card = X.card := card_toLeft_add_card_toRight
    by_cases h : X.toLeft.card < magicNum A
    · obtain ⟨u, hu⟩ := exists_beats_of_card_lt h
      refine ⟨.inl u, ?_⟩
      rintro (x | x) hx
      · exact hu x (mem_toLeft.2 hx)
      · trivial
    · obtain ⟨u, hu⟩ := exists_beats_of_card_lt (D := B) (X := X.toRight) (by omega)
      refine ⟨.inr u, ?_⟩
      rintro (x | x) hx
      · trivial
      · exact hu x (mem_toRight.2 hx)

theorem join_fracDichromatic_le (hA : IsSemicomplete A) (hB : IsSemicomplete B) :
    fracDichromatic (join A B) ≤ fracDichromatic A + fracDichromatic B := by
  classical
  obtain ⟨w, hw, hwc⟩ := exists_cover_eq hA.loopless
  obtain ⟨z, hz, hzc⟩ := exists_cover_eq hB.loopless
  have h := fracDichromatic_le_of_family (join A B)
    (Sum.elim (fun S : Finset V => S.map .inl) (fun S : Finset W => S.map .inr))
    (Sum.elim w z) ?_ ?_ ?_
  · simpa [Fintype.sum_sum_type, hwc, hzc] using h
  · rintro (S | S)
    · exact hw.nonneg S
    · exact hz.nonneg S
  · rintro (S | S) hS
    · refine isAcyclicSet_map .inl (D := A) (fun _ _ h => h) ?_
      by_contra h
      exact hS (hw.acyclic S h)
    · refine isAcyclicSet_map .inr (D := B) (fun _ _ h => h) ?_
      by_contra h
      exact hS (hz.acyclic S h)
  · rintro (v | v)
    · refine (hw.covers v).trans (le_of_eq ?_)
      simp [Fintype.sum_sum_type]
    · refine (hz.covers v).trans (le_of_eq ?_)
      simp [Fintype.sum_sum_type]

end join

/-- Lemma 3 for two tournaments. -/
theorem lemma_3_two [Fintype V] [Fintype W] (A : Digraph V) (B : Digraph W)
    (hA : IsTournament A) (hB : IsTournament B) :
    ∃ (N : ℕ) (T : Digraph ((V ⊕ W) × Fin N)), 0 < N ∧ IsTournament T ∧
      domNum T = domNum A + domNum B ∧
      fracDichromatic T ≤ fracDichromatic A + fracDichromatic B := by
  obtain ⟨N, T, hN, hT, h1, h2⟩ :=
    lemma_2 (join A B) (join_isSemicomplete hA.semicomplete hB.semicomplete)
  refine ⟨N, T, hN, hT, ?_, h2.trans (join_fracDichromatic_le hA.semicomplete hB.semicomplete)⟩
  rw [h1, join_magicNum hA.semicomplete hB.semicomplete, hA.magicNum_eq, hB.magicNum_eq]

/-- **Lemma 3.**  For tournaments `A 0, …, A (t - 1)` there is a tournament whose domination
number is the sum of theirs and whose fractional dichromatic number is at most the sum of
theirs. -/
theorem lemma_3 {t : ℕ} (V : Fin t → Type u) [∀ i, Fintype (V i)] (A : ∀ i, Digraph (V i))
    (hA : ∀ i, IsTournament (A i)) :
    ∃ (W : Type u) (_ : Fintype W) (T : Digraph W), IsTournament T ∧
      domNum T = ∑ i, domNum (A i) ∧ fracDichromatic T ≤ ∑ i, fracDichromatic (A i) := by
  induction t with
  | zero =>
    refine ⟨PEmpty, inferInstance, ⟨fun _ _ => False⟩, ⟨by simp, by simp⟩, ?_, ?_⟩
    · rw [univ_eq_empty, sum_empty]
      exact Nat.le_zero.1 (Nat.sInf_le ⟨∅, fun v => v.elim, rfl⟩)
    · rw [univ_eq_empty, sum_empty]
      refine (fracDichromatic_le_of_family (ι := Fin 0) _ (fun _ => ∅) (fun _ => 0)
        (by simp) (by simp) fun v => v.elim).trans (by simp)
  | succ t ih =>
    obtain ⟨W, _, T, hT, h1, h2⟩ := ih (fun i => V i.succ) (fun i => A i.succ) fun i => hA i.succ
    obtain ⟨N, T', -, hT', h1', h2'⟩ := lemma_3_two (A 0) T (hA 0) hT
    refine ⟨(V 0 ⊕ W) × Fin N, inferInstance, T', hT', ?_, ?_⟩
    · rw [h1', h1, Fin.sum_univ_succ]
    · rw [Fin.sum_univ_succ]
      linarith

/-! ## Section 2: the building blocks -/

/-- The digraph on the residues modulo `n` with `x → y` if `y - x` is the residue of an element
of `S`. -/
def circulant (n : ℕ) (S : Finset ℕ) : Digraph (ZMod n) where
  Adj x y := ∃ s ∈ S, y = x + (s : ZMod n)

/-- The directed triangle. -/
def C₃ : Digraph (ZMod 3) := circulant 3 {1}

/-- The connection set `{1, …, m - 1} ∪ {m + 1}`. -/
def stepsA (m : ℕ) : Finset ℕ := Icc 1 (m - 1) ∪ {m + 1}

/-- The tournament `A_m` of Colinot and Newman on the residues modulo `2m + 1`. -/
def tournamentA (m : ℕ) : Digraph (ZMod (2 * m + 1)) := circulant (2 * m + 1) (stepsA m)

theorem mem_stepsA {m s : ℕ} : s ∈ stepsA m ↔ (1 ≤ s ∧ s ≤ m - 1) ∨ s = m + 1 := by
  simp [stepsA, or_comm]

theorem circulant_isTournament {n : ℕ} [NeZero n] {S : Finset ℕ}
    (h1 : ∀ s ∈ S, ∀ s' ∈ S, ¬ n ∣ s + s')
    (h2 : ∀ d, 0 < d → d < n → d ∈ S ∨ n - d ∈ S) : IsTournament (circulant n S) := by
  constructor
  · rintro x y ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    refine h1 s hs s' hs' ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    push_cast
    linear_combination -h
  · intro x y hxy
    have hd : ((y - x).val : ZMod n) = y - x := ZMod.natCast_zmod_val _
    have h0 : 0 < (y - x).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact fun h => hxy h.symm
    rcases h2 _ h0 (ZMod.val_lt _) with h | h
    · exact Or.inl ⟨_, h, by rw [hd]; ring⟩
    · refine Or.inr ⟨_, h, ?_⟩
      rw [Nat.cast_sub (ZMod.val_lt _).le, hd, ZMod.natCast_self]
      ring

/-- If all intervals of `L` consecutive residues are ordered by the arcs, equal weights on them
give a fractional cover of weight `n / L`. -/
theorem circulant_fracDichromatic_le {n L : ℕ} [NeZero n] {S : Finset ℕ} (hL : 0 < L)
    (hLn : L ≤ n)
    (h : ∀ s ∈ S, ∀ i < L, ∀ j < L, i + s ≡ j [MOD n] → i < j) :
    fracDichromatic (circulant n S) ≤ n / L := by
  classical
  have hinj : ∀ i < L, ∀ j < L, (i : ZMod n) = j → i = j := by
    intro i hi j hj hij
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 hij)
      (hi.trans_le hLn) (hj.trans_le hLn)
  refine (fracDichromatic_le_of_family (ι := ZMod n) _
    (fun x => (range L).image fun i : ℕ => x + (i : ZMod n)) (fun _ => 1 / L) ?_ ?_ ?_).trans ?_
  · intro _
    positivity
  · intro x _
    refine isAcyclicSet_of_lt (fun a b => ∃ i < L, ∃ j < L, a = x + (i : ZMod n) ∧
      b = x + (j : ZMod n) ∧ i < j) ?_ ?_ ?_
    · rintro _ _ _ ⟨i, hi, j, hj, rfl, rfl, hij⟩ ⟨j', hj', k, hk, h1, rfl, hjk⟩
      have := hinj _ hj _ hj' (add_left_cancel h1)
      exact ⟨i, hi, k, hk, rfl, rfl, by omega⟩
    · rintro _ ⟨i, hi, j, hj, rfl, h1, hij⟩
      have := hinj _ hi _ hj (add_left_cancel h1)
      omega
    · intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
      obtain ⟨s, hs, hab⟩ := hab
      rw [mem_range] at hi hj
      refine ⟨i, hi, j, hj, rfl, rfl, h s hs i hi j hj ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)⟩
      push_cast
      linear_combination -hab
  · intro v
    have hc : L ≤ (univ.filter fun x : ZMod n =>
        v ∈ (range L).image fun i : ℕ => x + (i : ZMod n)).card := by
      calc L = ((range L).image fun i : ℕ => v - (i : ZMod n)).card := by
            rw [card_image_of_injOn, card_range]
            intro i hi j hj hij
            exact hinj i (by simpa using hi) j (by simpa using hj) (sub_right_injective hij)
        _ ≤ _ := by
            refine card_le_card fun x hx => ?_
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
            exact mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨i, hi, by ring⟩⟩
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hsum : (1 : ℝ) ≤ ∑ x : ZMod n,
        if v ∈ (range L).image fun i : ℕ => x + (i : ZMod n) then 1 / (L : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hL', one_mul]
      exact_mod_cast hc
    convert hsum
  · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one_div]

theorem C₃_isTournament : IsTournament C₃ := by
  refine circulant_isTournament ?_ ?_
  · simp only [mem_singleton]
    rintro _ rfl _ rfl
    norm_num
  · intro d h1 h2
    simp only [mem_singleton]
    omega

theorem C₃_domNum : domNum C₃ = 2 := by
  rw [← C₃_isTournament.magicNum_eq]
  apply le_antisymm
  · refine (magicNum_le (X := {0, 1}) ?_).trans card_le_two
    rintro ⟨v, hv⟩
    obtain ⟨s, hs, h0⟩ := hv 0 (by simp)
    obtain ⟨s', hs', h1⟩ := hv 1 (by simp)
    rw [mem_singleton] at hs hs'
    subst hs hs'
    rw [← h0] at h1
    exact absurd h1 (by decide)
  · refine le_magicNum C₃_isTournament.loopless fun X hX => ?_
    have h1 : X.card = 0 ∨ X.card = 1 := by omega
    rcases h1 with h | h
    · rw [card_eq_zero] at h
      exact ⟨0, by simp [h]⟩
    · obtain ⟨y, rfl⟩ := card_eq_one.1 h
      refine ⟨y - 1, fun x hx => ⟨1, by simp, ?_⟩⟩
      rw [mem_singleton.1 hx]
      push_cast
      ring

theorem C₃_fracDichromatic_le : fracDichromatic C₃ ≤ 3 / 2 := by
  have h := circulant_fracDichromatic_le (n := 3) (L := 2) (S := {1}) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  · simp only [mem_singleton, Nat.ModEq]
    rintro _ rfl i hi j hj h
    omega

section tournamentA

variable {m : ℕ}

theorem tournamentA_isTournament (hm : 3 ≤ m) : IsTournament (tournamentA m) := by
  refine circulant_isTournament ?_ ?_
  · intro s hs s' hs' h
    rw [mem_stepsA] at hs hs'
    obtain ⟨c, hc⟩ := h
    have : c = 1 := by
      have h1 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        · omega
        · exact h
      have h2 : c < 2 := by
        by_contra h
        have := Nat.mul_le_mul_left (2 * m + 1) (not_lt.1 h)
        omega
      omega
    subst this
    omega
  · intro d h1 h2
    simp only [mem_stepsA]
    omega

/-- Every two vertices of `A_m` have a common in-neighbour. -/
theorem tournamentA_common (hm : 3 ≤ m) (y z : ZMod (2 * m + 1)) :
    ∃ u, (tournamentA m).Adj u y ∧ (tournamentA m).Adj u z := by
  have key : ∀ (y : ZMod (2 * m + 1)) (d : ℕ), d ≤ m →
      ∃ u, (tournamentA m).Adj u y ∧ (tournamentA m).Adj u (y + d) := by
    intro y d hd
    obtain ⟨s, h1, h2⟩ : ∃ s, s ∈ stepsA m ∧ s + d ∈ stepsA m := by
      simp only [mem_stepsA]
      by_cases h : d = m - 1
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    refine ⟨y - s, ⟨s, h1, by ring⟩, ⟨s + d, h2, ?_⟩⟩
    push_cast
    ring
  have hd : ((z - y).val : ZMod (2 * m + 1)) = z - y := ZMod.natCast_zmod_val _
  have hlt := ZMod.val_lt (z - y)
  by_cases h : (z - y).val ≤ m
  · obtain ⟨u, h1, h2⟩ := key y _ h
    exact ⟨u, h1, by rwa [hd, add_sub_cancel] at h2⟩
  · obtain ⟨u, h1, h2⟩ := key z (2 * m + 1 - (z - y).val) (by omega)
    refine ⟨u, ?_, h1⟩
    rw [Nat.cast_sub hlt.le, hd, ZMod.natCast_self] at h2
    convert h2 using 1
    ring

theorem tournamentA_domNum (hm : 3 ≤ m) : domNum (tournamentA m) = 3 := by
  have hT := tournamentA_isTournament hm
  apply le_antisymm
  · have hdom : IsDominating (tournamentA m) {0, 1, ((m + 1 : ℕ) : ZMod (2 * m + 1))} := ?_
    · exact (Nat.sInf_le ⟨_, hdom, rfl⟩ : domNum (tournamentA m) ≤ _).trans card_le_three
    intro v hv
    have hd : (v.val : ZMod (2 * m + 1)) = v := ZMod.natCast_zmod_val _
    have hlt := ZMod.val_lt v
    simp only [mem_insert, mem_singleton, not_or] at hv
    have h0 : v.val ≠ 0 := fun h => hv.1 ((ZMod.val_eq_zero v).1 h)
    have h1 : v.val ≠ m + 1 := fun h => hv.2.2 (by rw [← h, hd])
    by_cases h2 : v.val ≤ m - 1
    · exact ⟨0, by simp, v.val, mem_stepsA.2 (by omega), by rw [hd, zero_add]⟩
    by_cases h3 : v.val = m
    · refine ⟨1, by simp, m - 1, mem_stepsA.2 (by omega), ?_⟩
      rw [← hd, h3, Nat.cast_sub (by omega)]
      push_cast
      ring
    · refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)), by simp, v.val - (m + 1),
        mem_stepsA.2 (by omega), ?_⟩
      rw [Nat.cast_sub (by omega), hd]
      ring
  · rw [← hT.magicNum_eq]
    refine le_magicNum hT.loopless fun X hX => ?_
    obtain ⟨y, z, h⟩ : ∃ y z, X ⊆ {y, z} := by
      have h1 : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
      rcases h1 with h | h | h
      · exact ⟨0, 0, by simp [card_eq_zero.1 h]⟩
      · obtain ⟨y, rfl⟩ := card_eq_one.1 h
        exact ⟨y, y, by simp⟩
      · obtain ⟨y, z, -, rfl⟩ := card_eq_two.1 h
        exact ⟨y, z, Subset.rfl⟩
    obtain ⟨u, h1, h2⟩ := tournamentA_common hm y z
    refine ⟨u, fun x hx => ?_⟩
    have h3 := h hx
    rw [mem_insert, mem_singleton] at h3
    rcases h3 with rfl | rfl
    · exact h1
    · exact h2

theorem tournamentA_fracDichromatic_le (hm : 3 ≤ m) :
    fracDichromatic (tournamentA m) ≤ 2 + 1 / m := by
  have h := circulant_fracDichromatic_le (n := 2 * m + 1) (L := m) (S := stepsA m)
    (by omega) (by omega) ?_
  · refine h.trans (le_of_eq ?_)
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast
    field_simp
  · intro s hs i hi j hj hij
    rw [mem_stepsA] at hs
    have := Nat.ModEq.eq_of_lt_of_lt hij (by omega) (by omega)
    omega

end tournamentA

/-! ## Theorem 1 -/

/-- **Theorem 1, part 1.** -/
theorem theorem_1_part_1 : ∃ (V : Type) (_ : Fintype V) (T : Digraph V),
    IsTournament T ∧ domNum T = 4 ∧ fracDichromatic T ≤ 3 := by
  obtain ⟨N, T, -, hT, h1, h2⟩ := lemma_3_two C₃ C₃ C₃_isTournament C₃_isTournament
  refine ⟨_, inferInstance, T, hT, by rw [h1, C₃_domNum], ?_⟩
  linarith [C₃_fracDichromatic_le]

/-- **Theorem 1, part 2.** -/
theorem theorem_1_part_2 : ∃ (V : Type) (_ : Fintype V) (T : Digraph V),
    IsTournament T ∧ domNum T = 5 ∧ fracDichromatic T ≤ 23 / 6 := by
  obtain ⟨N, T, -, hT, h1, h2⟩ :=
    lemma_3_two C₃ (tournamentA 3) C₃_isTournament (tournamentA_isTournament le_rfl)
  refine ⟨_, inferInstance, T, hT, by rw [h1, C₃_domNum, tournamentA_domNum le_rfl], ?_⟩
  have h3 := tournamentA_fracDichromatic_le (m := 3) le_rfl
  push_cast at h3
  linarith [C₃_fracDichromatic_le]

/-- **Theorem 1, part 3.** -/
theorem theorem_1_part_3 (t m : ℕ) (_ht : 1 ≤ t) (hm : 3 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (T : Digraph V),
      IsTournament T ∧ domNum T = 3 * t ∧ fracDichromatic T ≤ t * (2 + 1 / m) := by
  obtain ⟨W, _, T, hT, h1, h2⟩ := lemma_3 (fun _ : Fin t => ZMod (2 * m + 1))
    (fun _ => tournamentA m) fun _ => tournamentA_isTournament hm
  refine ⟨W, _, T, hT, ?_, h2.trans ?_⟩
  · simp [h1, tournamentA_domNum hm, mul_comm]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (tournamentA_fracDichromatic_le hm) (Nat.cast_nonneg t)

theorem nonempty_of_domNum_pos {D : Digraph V} (h : domNum D ≠ 0) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  exact h (Nat.le_zero.1 (Nat.sInf_le ⟨∅, fun v => hV.elim v, rfl⟩))

/-- **Conjecture 4 of Colinot and Newman is false**: `γ⁺(T) ≤ ⌊χ_f(T)⌋ + 1` fails for some
tournament. -/
theorem conjecture_4_false : ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (T : Digraph V),
    IsTournament T → (domNum T : ℤ) ≤ ⌊fracDichromatic T⌋ + 1 := by
  intro h
  obtain ⟨V, _, T, hT, h1, h2⟩ := theorem_1_part_2
  have := nonempty_of_domNum_pos (D := T) (by omega)
  have h3 := h V T hT
  have h4 : ⌊fracDichromatic T⌋ < 4 := Int.floor_lt.2 (by push_cast; linarith)
  omega

/-- **Conjecture 5 of Colinot and Newman is false**: `γ⁺(T) ≤ ⌈χ_f(T)⌉` fails for some
tournament. -/
theorem conjecture_5_false : ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (T : Digraph V),
    IsTournament T → (domNum T : ℤ) ≤ ⌈fracDichromatic T⌉ := by
  intro h
  obtain ⟨V, _, T, hT, h1, h2⟩ := theorem_1_part_1
  have := nonempty_of_domNum_pos (D := T) (by omega)
  have h3 := h V T hT
  have h4 : ⌈fracDichromatic T⌉ ≤ 3 := Int.ceil_le.2 (by exact_mod_cast h2)
  omega

/-- The difference `γ⁺ - χ_f` is unbounded on tournaments. -/
theorem difference_unbounded (c : ℝ) : ∃ (V : Type) (_ : Fintype V) (T : Digraph V),
    IsTournament T ∧ c < domNum T - fracDichromatic T := by
  obtain ⟨t, ht⟩ := exists_nat_gt (3 / 2 * c)
  obtain ⟨V, i, T, hT, h1, h2⟩ := theorem_1_part_3 (t + 1) 3 (by omega) le_rfl
  refine ⟨V, i, T, hT, ?_⟩
  rw [h1]
  push_cast at h2 ⊢
  linarith

/-- No constant can replace the 1 in Conjecture 4. -/
theorem no_additive_constant (c : ℤ) : ∃ (V : Type) (_ : Fintype V) (T : Digraph V),
    IsTournament T ∧ ⌊fracDichromatic T⌋ + c < (domNum T : ℤ) := by
  obtain ⟨V, i, T, hT, h⟩ := difference_unbounded c
  refine ⟨V, i, T, hT, ?_⟩
  have h1 := Int.floor_le (fracDichromatic T)
  have h2 : ((⌊fracDichromatic T⌋ + c : ℤ) : ℝ) < ((domNum T : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- If `γ⁺(T) ≤ a χ_f(T) + b` for all tournaments, then `a ≥ 3/2`. -/
theorem three_halves_le (a b : ℝ) (h : ∀ (V : Type) [Fintype V] [Nonempty V] (T : Digraph V),
    IsTournament T → (domNum T : ℝ) ≤ a * fracDichromatic T + b) : 3 / 2 ≤ a := by
  have key : ∀ t m : ℕ, 1 ≤ t → 3 ≤ m → 0 ≤ a →
      (3 * t : ℝ) ≤ a * (t * (2 + 1 / m)) + b := by
    intro t m ht hm ha
    obtain ⟨V, _, T, hT, h1, h2⟩ := theorem_1_part_3 t m ht hm
    have := nonempty_of_domNum_pos (D := T) (by omega)
    have h3 := h V T hT
    rw [h1] at h3
    push_cast at h3
    exact h3.trans (by gcongr)
  have ha : 0 ≤ a := by
    by_contra hneg
    obtain ⟨t, ht⟩ := exists_nat_gt b
    obtain ⟨V, _, T, hT, h1, -⟩ := theorem_1_part_3 (t + 1) 3 (by omega) le_rfl
    have := nonempty_of_domNum_pos (D := T) (by omega)
    have h3 := h V T hT
    have h4 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (fracDichromatic_nonneg T)
    rw [h1] at h3
    push_cast at h3
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  by_contra hlt
  push Not at hlt
  -- choose `m` with `a (2 + 1 / m) < 3`, then `t` large
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (3 - 2 * a))
  have hpos : 0 < 3 - 2 * a := by linarith
  have hM : (0 : ℝ) < (m + 3 : ℕ) := by positivity
  have hm' : a * (1 / (m + 3 : ℕ)) < 3 - 2 * a := by
    rw [mul_one_div, div_lt_iff₀ hM]
    rw [div_lt_iff₀ hpos] at hm
    push_cast
    nlinarith
  obtain ⟨t, ht⟩ := exists_nat_gt (b / (3 - 2 * a - a * (1 / (m + 3 : ℕ))))
  rw [div_lt_iff₀ (by linarith)] at ht
  have h1 := key (t + 1) (m + 3) (by omega) (by omega) ha
  push_cast at h1 ht hm'
  nlinarith

/-! ## Section 3: explicit examples -/

/-- `x` is a nonzero square modulo `q`. -/
def IsNonzeroSquare {q : ℕ} (x : ZMod q) : Prop := x ≠ 0 ∧ IsSquare x

/-- Property (∗): for any `k` residues `j₁, …, j_k` modulo `q` there is a residue `i` such that
all `i - j_r` are nonzero squares. -/
def PropertyStar (q k : ℕ) : Prop :=
  ∀ j : Fin k → ZMod q, ∃ i : ZMod q, ∀ r, IsNonzeroSquare (i - j r)

/-- The explicit digraph of Section 3: `q` copies of each vertex of `A` and `B`, with
`(a, i) → (b, j)` if `i - j` is a nonzero square and `(b, j) → (a, i)` otherwise.  The second
coordinates are the residues `0, …, q - 1`. -/
def residueJoin (q : ℕ) (A : Digraph V) (B : Digraph W) : Digraph ((V ⊕ W) × Fin q) where
  Adj
    | (.inl a, i), (.inl a', j) => (a = a' ∧ i < j) ∨ A.Adj a a'
    | (.inr b, i), (.inr b', j) => (b = b' ∧ i < j) ∨ B.Adj b b'
    | (.inl _, i), (.inr _, j) => IsNonzeroSquare ((i : ℕ) - (j : ℕ) : ZMod q)
    | (.inr _, j), (.inl _, i) => ¬ IsNonzeroSquare ((i : ℕ) - (j : ℕ) : ZMod q)

/-- `residueJoin` is the blow-up of `join A B` in which the vertices of `A` come before those of
`B`. -/
theorem residueJoin_eq_blowup {q : ℕ} {A : Digraph V} {B : Digraph W} (hA : IsTournament A)
    (hB : IsTournament B) (pr : V ⊕ W → V ⊕ W → Prop) (h1 : ∀ a b, pr (.inl a) (.inr b))
    (h2 : ∀ a b, ¬ pr (.inr b) (.inl a)) :
    residueJoin q A B = blowup (join A B) pr
      fun i j => IsNonzeroSquare ((i : ℕ) - (j : ℕ) : ZMod q) := by
  ext ⟨x | x, i⟩ ⟨y | y, j⟩
  · have := hA.asymm x y
    simp only [residueJoin, blowup, join, Sum.inl.injEq]
    tauto
  · simp [residueJoin, blowup, join, h1, h2]
  · simp [residueJoin, blowup, join, h1, h2]
  · have := hB.asymm x y
    simp only [residueJoin, blowup, join, Sum.inr.injEq]
    tauto

/-- The general statement of Section 3. -/
theorem residueJoin_spec [Fintype V] [Fintype W] {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3)
    {A : Digraph V} {B : Digraph W} (hA : IsTournament A) (hB : IsTournament B)
    (hs : PropertyStar q (domNum A + domNum B - 1)) :
    IsTournament (residueJoin q A B) ∧ domNum (residueJoin q A B) = domNum A + domNum B ∧
      fracDichromatic (residueJoin q A B) ≤ fracDichromatic A + fracDichromatic B := by
  classical
  let e := Fintype.equivFin V
  let f := Fintype.equivFin W
  let pr : V ⊕ W → V ⊕ W → Prop := Sum.Lex (fun a b => e a < e b) (fun a b => f a < f b)
  have hpr : ∀ u v, u ≠ v → (pr u v ↔ ¬ pr v u) := by
    rintro (u | u) (v | v) h
    · have h1 : e u ≠ e v := fun h' => h (by rw [e.injective h'])
      simp only [pr, Sum.lex_inl_inl, not_lt]
      exact ⟨le_of_lt, fun h2 => lt_of_le_of_ne h2 h1⟩
    · simp [pr]
    · simp [pr]
    · have h1 : f u ≠ f v := fun h' => h (by rw [f.injective h'])
      simp only [pr, Sum.lex_inr_inr, not_lt]
      exact ⟨le_of_lt, fun h2 => lt_of_le_of_ne h2 h1⟩
  have hD := join_isSemicomplete hA.semicomplete hB.semicomplete
  have hγ : magicNum (join A B) = domNum A + domNum B := by
    rw [join_magicNum hA.semicomplete hB.semicomplete, hA.magicNum_eq, hB.magicNum_eq]
  rw [residueJoin_eq_blowup hA hB pr (fun a b => Sum.Lex.sep a b)
    fun a b => by simp [pr]]
  refine ⟨blowup_isTournament hD hpr, ?_, (blowup_fracDichromatic_le hD).trans
    (join_fracDichromatic_le hA.semicomplete hB.semicomplete)⟩
  rw [← hγ]
  refine blowup_domNum hD hpr (Fact.out : q.Prime).pos fun J hJ => ?_
  rw [hγ] at hJ
  -- list the at most `k` residues, repeating the first ones if there are fewer
  obtain ⟨j, hj⟩ : ∃ j : Fin (domNum A + domNum B - 1) → ZMod q,
      ∀ x ∈ J, ∃ r, j r = ((x : ℕ) : ZMod q) := by
    refine ⟨fun r => if h : (r : ℕ) < J.card then
      (((J.equivFin.symm ⟨r, h⟩ : J) : Fin q) : ℕ) else 0, fun x hx => ?_⟩
    refine ⟨⟨J.equivFin ⟨x, hx⟩, by have := (J.equivFin ⟨x, hx⟩).2; omega⟩, ?_⟩
    simp
  obtain ⟨i, hi⟩ := hs j
  refine ⟨⟨i.val, ZMod.val_lt i⟩, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := hj x hx
  have h1 := hi r
  rw [hr] at h1
  simp only [ZMod.natCast_zmod_val]
  refine ⟨h1, fun h2 => ?_⟩
  have h3 : IsSquare (-1 : ZMod q) := by
    have h4 := h2.2.div h1.2
    rwa [← neg_sub i, neg_div, div_self h1.1] at h4
  exact ZMod.exists_sq_eq_neg_one_iff.1 h3 hq

/-- A bit mask for the nonzero squares modulo `q`: bit `(i + q - j) % q` of `M`. -/
def beats (q M i j : ℕ) : Bool := M.testBit ((i + q - j) % q)

theorem isNonzeroSquare_of_beats {q M : ℕ} [NeZero q]
    (hM : ∀ d : Fin q, M.testBit d = true → ∃ y : Fin q, (d : ℕ) ≠ 0 ∧ (y * y : ℕ) % q = d)
    {i j : ℕ} (hj : j < q) (h : beats q M i j = true) :
    IsNonzeroSquare ((i : ZMod q) - (j : ZMod q)) := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : (((i + q - j) % q : ℕ) : ZMod q) = (i : ZMod q) - j := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
    simp
  obtain ⟨y, h0, hy⟩ := hM ⟨(i + q - j) % q, Nat.mod_lt _ hq⟩ h
  dsimp only at h0 hy
  rw [← hd]
  constructor
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => h0 (Nat.eq_zero_of_dvd_of_lt h' (Nat.mod_lt _ hq))
  · refine ⟨(y : ℕ), ?_⟩
    rw [← hy, ZMod.natCast_mod]
    push_cast
    rfl

/-- For `q ≡ 3 (mod 4)` property (∗) follows from the case in which two of the residues are 0 and
1.  Two different residues can be moved there by a map `x ↦ s x + c` with a nonzero square `s`,
and if the first two residues agree, a further one is added. -/
theorem star_reduction {q k : ℕ} [Fact q.Prime] (hq : q % 4 = 3)
    (h : ∀ j : Fin k → ZMod q, ∃ i : ZMod q, IsNonzeroSquare (i - 0) ∧ IsNonzeroSquare (i - 1) ∧
      ∀ r, IsNonzeroSquare (i - j r)) : PropertyStar q (k + 2) := by
  have main : ∀ (a s : ZMod q) (j : Fin k → ZMod q), IsNonzeroSquare s →
      ∃ i : ZMod q, IsNonzeroSquare (i - a) ∧ IsNonzeroSquare (i - (a + s)) ∧
        ∀ r, IsNonzeroSquare (i - j r) := by
    intro a s j hs
    obtain ⟨i, h0, h1, h2⟩ := h fun r => (j r - a) / s
    have scale : ∀ x, IsNonzeroSquare x → IsNonzeroSquare (s * x) := fun x hx =>
      ⟨mul_ne_zero hs.1 hx.1, hs.2.mul hx.2⟩
    refine ⟨a + s * i, ?_, ?_, fun r => ?_⟩
    · convert scale _ h0 using 1
      ring
    · convert scale _ h1 using 1
      ring
    · convert scale _ (h2 r) using 1
      have := hs.1
      field_simp
      ring
  intro j
  have hsq : ∀ x : ZMod q, x ≠ 0 → IsNonzeroSquare x ∨ IsNonzeroSquare (-x) := by
    intro x hx
    by_cases h1 : IsSquare x
    · exact Or.inl ⟨hx, h1⟩
    · have hneg : ¬ IsSquare (-1 : ZMod q) := fun h2 => ZMod.exists_sq_eq_neg_one_iff.1 h2 hq
      refine Or.inr ⟨neg_ne_zero.2 hx, ?_⟩
      rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.2 hx), ← neg_one_mul, map_mul,
        quadraticChar_neg_one_iff_not_isSquare.2 hneg, quadraticChar_neg_one_iff_not_isSquare.2 h1]
      norm_num
  have fin : ∀ i, IsNonzeroSquare (i - j 0) → IsNonzeroSquare (i - j 1) →
      (∀ r : Fin k, IsNonzeroSquare (i - j r.succ.succ)) → ∀ r, IsNonzeroSquare (i - j r) := by
    intro i h0 h1 h2 r
    refine Fin.cases h0 (fun r => Fin.cases h1 h2 r) r
  by_cases h01 : j 1 = j 0
  · obtain ⟨i, h0, -, h2⟩ := main (j 0) 1 (fun r => j r.succ.succ) ⟨one_ne_zero, IsSquare.one⟩
    exact ⟨i, fin i h0 (h01 ▸ h0) h2⟩
  · rcases hsq (j 1 - j 0) (sub_ne_zero.2 h01) with hs | hs
    · obtain ⟨i, h0, h1, h2⟩ := main (j 0) _ (fun r => j r.succ.succ) hs
      exact ⟨i, fin i h0 (by simpa using h1) h2⟩
    · obtain ⟨i, h0, h1, h2⟩ := main (j 1) _ (fun r => j r.succ.succ) hs
      exact ⟨i, fin i (by simpa using h1) h0 h2⟩

local instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- `q = 19` has property (∗) for `k = 3`. -/
theorem propertyStar_19 : PropertyStar 19 3 := by
  refine star_reduction (by norm_num) fun j => ?_
  have hM : ∀ d : Fin 19, (199410).testBit d = true →
      ∃ y : Fin 19, (d : ℕ) ≠ 0 ∧ (y * y : ℕ) % 19 = d := by decide +kernel
  have hc : ∀ x < 19, ∃ i ∈ [5, 6, 7, 17], beats 19 199410 i 0 = true ∧
      beats 19 199410 i 1 = true ∧ beats 19 199410 i x = true := by decide +kernel
  obtain ⟨i, -, h0, h1, h2⟩ := hc (j 0).val (ZMod.val_lt _)
  have g0 := isNonzeroSquare_of_beats hM (by norm_num) h0
  have g1 := isNonzeroSquare_of_beats hM (by norm_num) h1
  have g2 := isNonzeroSquare_of_beats hM (ZMod.val_lt _) h2
  rw [ZMod.natCast_zmod_val] at g2
  refine ⟨i, by simpa using g0, by simpa using g1, fun r => ?_⟩
  rwa [Subsingleton.elim r 0]

/-- `q = 67` has property (∗) for `k = 4`. -/
theorem propertyStar_67 : PropertyStar 67 4 := by
  refine star_reduction (by norm_num) fun j => ?_
  have hM : ∀ d : Fin 67, (61808106872519771730).testBit d = true →
      ∃ y : Fin 67, (d : ℕ) ≠ 0 ∧ (y * y : ℕ) % 67 = d := by decide +kernel
  have hc : ∀ x < 67, ∀ y < 67,
      ∃ i ∈ [10, 15, 16, 17, 22, 23, 24, 25, 26, 36, 37, 40, 55, 56, 60, 65],
        beats 67 61808106872519771730 i x = true ∧
        beats 67 61808106872519771730 i y = true := by decide +kernel
  have hc' : ∀ i ∈ [10, 15, 16, 17, 22, 23, 24, 25, 26, 36, 37, 40, 55, 56, 60, 65],
      beats 67 61808106872519771730 i 0 = true ∧
      beats 67 61808106872519771730 i 1 = true := by decide +kernel
  obtain ⟨i, hi, h2, h3⟩ := hc (j 0).val (ZMod.val_lt _) (j 1).val (ZMod.val_lt _)
  obtain ⟨h0, h1⟩ := hc' i hi
  have g0 := isNonzeroSquare_of_beats hM (by norm_num) h0
  have g1 := isNonzeroSquare_of_beats hM (by norm_num) h1
  have g2 := isNonzeroSquare_of_beats hM (ZMod.val_lt _) h2
  have g3 := isNonzeroSquare_of_beats hM (ZMod.val_lt _) h3
  rw [ZMod.natCast_zmod_val] at g2 g3
  refine ⟨i, by simpa using g0, by simpa using g1, fun r => ?_⟩
  fin_cases r
  · exact g2
  · exact g3

/-- The explicit tournament on 114 vertices, which contradicts Conjecture 5. -/
theorem explicit_114 :
    Fintype.card ((ZMod 3 ⊕ ZMod 3) × Fin 19) = 114 ∧ IsTournament (residueJoin 19 C₃ C₃) ∧
      domNum (residueJoin 19 C₃ C₃) = 4 ∧ fracDichromatic (residueJoin 19 C₃ C₃) ≤ 3 := by
  obtain ⟨h1, h2, h3⟩ := residueJoin_spec (q := 19) (by norm_num) C₃_isTournament C₃_isTournament
    (by rw [C₃_domNum]; exact propertyStar_19)
  refine ⟨by simp [ZMod.card], h1, by rw [h2, C₃_domNum], ?_⟩
  linarith [C₃_fracDichromatic_le]

/-- The explicit tournament on 670 vertices, which contradicts Conjecture 4. -/
theorem explicit_670 :
    Fintype.card ((ZMod 3 ⊕ ZMod (2 * 3 + 1)) × Fin 67) = 670 ∧
      IsTournament (residueJoin 67 C₃ (tournamentA 3)) ∧
      domNum (residueJoin 67 C₃ (tournamentA 3)) = 5 ∧
      fracDichromatic (residueJoin 67 C₃ (tournamentA 3)) ≤ 23 / 6 := by
  have hA := tournamentA_isTournament (m := 3) le_rfl
  have hγ := tournamentA_domNum (m := 3) le_rfl
  obtain ⟨h1, h2, h3⟩ := residueJoin_spec (q := 67) (by norm_num) C₃_isTournament hA
    (by rw [C₃_domNum, hγ]; exact propertyStar_67)
  refine ⟨by simp [ZMod.card], h1, by rw [h2, C₃_domNum, hγ], ?_⟩
  have h4 := tournamentA_fracDichromatic_le (m := 3) le_rfl
  push_cast at h4
  linarith [C₃_fracDichromatic_le]


/-- A digraph without loops and with at least one vertex has fractional dichromatic number at
least 1. -/
theorem one_le_fracDichromatic {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : ∀ v, ¬ D.Adj v v) : 1 ≤ fracDichromatic D := by
  classical
  obtain ⟨w, hw, h⟩ := exists_cover_eq hD
  rw [← h]
  obtain ⟨v⟩ := ‹Nonempty V›
  refine (hw.covers v).trans (sum_le_sum fun S _ => ?_)
  split_ifs
  · exact le_rfl
  · exact hw.nonneg S

/-- The bound `3 / 2` for the directed triangle is exact. -/
theorem C₃_fracDichromatic : fracDichromatic C₃ = 3 / 2 := by
  classical
  refine le_antisymm C₃_fracDichromatic_le ?_
  obtain ⟨w, hw, h⟩ := exists_cover_eq C₃_isTournament.loopless
  have huniv : ¬ IsAcyclicSet C₃ (univ : Finset (ZMod 3)) := by
    rw [C₃_isTournament.isAcyclicSet_iff]
    intro H
    have h01 : C₃.Adj 0 1 := ⟨1, by simp, by decide⟩
    have h12 : C₃.Adj 1 2 := ⟨1, by simp, by decide⟩
    have h20 : C₃.Adj 2 0 := ⟨1, by simp, by decide⟩
    exact C₃_isTournament.asymm _ _ h20
      (H 0 (mem_univ _) 1 (mem_univ _) 2 (mem_univ _) h01 h12)
  have hcard : ∀ S, (∑ v : ZMod 3, if v ∈ S then w S else 0) ≤ 2 * w S := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    by_cases hS : IsAcyclicSet C₃ S
    · have h1 : S.card < 3 := by
        have := card_lt_card (ssubset_univ_iff.2 (fun h' : S = univ => huniv (h' ▸ hS)))
        simpa [ZMod.card] using this
      have h2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : S.card ≤ 2)
      exact mul_le_mul_of_nonneg_right h2 (hw.nonneg S)
    · simp [hw.acyclic S hS]
  have h3 : (3 : ℝ) ≤ ∑ v : ZMod 3, ∑ S : Finset (ZMod 3), if v ∈ S then w S else 0 := by
    calc (3 : ℝ) = ∑ _v : ZMod 3, (1 : ℝ) := by simp [ZMod.card]
      _ ≤ _ := sum_le_sum fun v _ => by convert hw.covers v
  rw [sum_comm] at h3
  have h4 := h3.trans (sum_le_sum fun S _ => hcard S)
  rw [← mul_sum, h] at h4
  linarith

/-- `IsMagicSet` is the definition of a magic dominating set in the source: every vertex outside `X`
has a strict in-neighbour or a non-neighbour in `X`. -/
theorem isMagicSet_iff {V : Type*} {D : Digraph V} (hD : ∀ v, ¬ D.Adj v v) (X : Finset V) :
    IsMagicSet D X ↔ ∀ v, v ∉ X →
      ∃ x ∈ X, (D.Adj x v ∧ ¬ D.Adj v x) ∨ (¬ D.Adj x v ∧ ¬ D.Adj v x) := by
  constructor
  · intro h v _
    by_contra hcon
    push Not at hcon
    refine h ⟨v, fun x hx => ?_⟩
    have := hcon x hx
    tauto
  · rintro h ⟨v, hv⟩
    obtain ⟨x, hx, h'⟩ := h v fun hm => hD v (hv v hm)
    have := hv x hx
    tauto

end TournamentDominationDichromatic
