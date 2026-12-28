import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conflicts between four vertices

In a proper colouring of a complete graph, four vertices are in conflict when two disjoint edges
between them have the same colour.  Only the symmetry of this relation and the bound on the number
of completions of a triple are used.  This file counts conflicts with a selected set `R`.
-/

namespace LaneMorrisonIsolated

open Finset

/-- A symmetric relation on quadruples in which every triple has at most three completions. -/
structure Conflict (V : Type*) [Fintype V] where
  /-- The relation. -/
  Q : V → V → V → V → Prop
  swap12 : ∀ {a b c d}, Q a b c d → Q b a c d
  swap23 : ∀ {a b c d}, Q a b c d → Q a c b d
  swap34 : ∀ {a b c d}, Q a b c d → Q a b d c
  ne : ∀ {a b c d}, Q a b c d → a ≠ b
  card_le : ∀ a b c, ({d | Q a b c d} : Set V).ncard ≤ 3

namespace Conflict

open scoped Classical in
/-- Triples with the first two entries in prescribed sets. -/
lemma card_triple_le {V : Type*} [Fintype V] (P : V → V → V → Prop) (A B : Finset V)
    (h : ∀ a b, ({c | P a b c} : Set V).ncard ≤ 3) :
    #{t : V × V × V | t.1 ∈ A ∧ t.2.1 ∈ B ∧ P t.1 t.2.1 t.2.2} ≤ #A * #B * 3 := by
  have hsub : ({t : V × V × V | t.1 ∈ A ∧ t.2.1 ∈ B ∧ P t.1 t.2.1 t.2.2} : Finset _) ⊆
      (A ×ˢ B).biUnion fun q => ({c | P q.1 q.2 c} : Finset V).image fun c => (q.1, q.2, c) := by
    rintro ⟨a, b, c⟩ ht
    simp only [mem_filter, mem_univ, true_and] at ht
    exact mem_biUnion.2 ⟨(a, b), mem_product.2 ⟨ht.1, ht.2.1⟩,
      mem_image.2 ⟨c, by simpa using ht.2.2, rfl⟩⟩
  refine (card_le_card hsub).trans ?_
  rw [← card_product]
  refine card_biUnion_le_card_mul _ _ _ fun q _ => card_image_le.trans ?_
  have := h q.1 q.2
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this

open scoped Classical in
/-- Pairs with the first entry in a prescribed set. -/
lemma card_pair_le {V W : Type*} [Fintype V] [Fintype W] (P : W → V → Prop) (A : Finset W) {m : ℕ}
    (h : ∀ a ∈ A, #{c | P a c} ≤ m) : #{t : W × V | t.1 ∈ A ∧ P t.1 t.2} ≤ #A * m := by
  have hsub : ({t : W × V | t.1 ∈ A ∧ P t.1 t.2} : Finset _) ⊆
      A.biUnion fun a => ({c | P a c} : Finset V).image fun c => (a, c) := by
    rintro ⟨a, c⟩ ht
    simp only [mem_filter, mem_univ, true_and] at ht
    exact mem_biUnion.2 ⟨a, ht.1, mem_image.2 ⟨c, by simpa using ht.2, rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun a ha =>
    card_image_le.trans (h a ha))

variable {V : Type*} [Fintype V] (F : Conflict V)

open scoped Classical in
/-- The vertices in conflict with `x` and two selected vertices. -/
noncomputable def N (R : Finset V) (x : V) : Finset V := {y | ∃ a ∈ R, ∃ b ∈ R, F.Q a b x y}

open scoped Classical in
/-- The vertices in conflict with `x`, `v` and one selected vertex. -/
noncomputable def D (R : Finset V) (v x : V) : Finset V := {y | ∃ a ∈ R, F.Q a v x y}

open scoped Classical in
/-- The vertices killed by the choice of `x`. -/
noncomputable def K (R : Finset V) (x : V) : Finset V := insert x (F.N R x)

variable {F} {R R' : Finset V} {v x y : V}

lemma mem_N : y ∈ F.N R x ↔ ∃ a ∈ R, ∃ b ∈ R, F.Q a b x y := by simp [N]

lemma mem_D : y ∈ F.D R v x ↔ ∃ a ∈ R, F.Q a v x y := by simp [D]

lemma mem_K : y ∈ F.K R x ↔ y = x ∨ y ∈ F.N R x := by simp [K]

lemma mem_N_comm : y ∈ F.N R x ↔ x ∈ F.N R y := by
  simp only [mem_N]
  constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> exact ⟨a, ha, b, hb, F.swap34 h⟩

lemma mem_K_comm : y ∈ F.K R x ↔ x ∈ F.K R y := by
  rw [mem_K, mem_K, mem_N_comm, eq_comm]

lemma mem_D_comm : y ∈ F.D R v x ↔ x ∈ F.D R v y := by
  simp only [mem_D]
  constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, F.swap34 h⟩

lemma mem_D_rotate : y ∈ F.D R v x ↔ v ∈ F.D R y x := by
  simp only [mem_D]
  constructor <;> rintro ⟨a, ha, h⟩ <;>
    exact ⟨a, ha, F.swap23 (F.swap34 (F.swap23 h))⟩

lemma N_mono (h : R ⊆ R') : F.N R x ⊆ F.N R' x := fun y hy => by
  rw [mem_N] at hy ⊢
  obtain ⟨a, ha, b, hb, hQ⟩ := hy
  exact ⟨a, h ha, b, h hb, hQ⟩

lemma K_mono (h : R ⊆ R') : F.K R x ⊆ F.K R' x := fun y hy => by
  rw [mem_K] at hy ⊢
  exact hy.imp_right fun h' => N_mono h h'

open scoped Classical in
lemma card_D_le : #(F.D R v x) ≤ 3 * #R := by
  have hsub : F.D R v x ⊆ R.biUnion fun a => ({y | F.Q a v x y} : Finset V) := by
    intro y hy
    obtain ⟨a, ha, h⟩ := mem_D.1 hy
    exact mem_biUnion.2 ⟨a, ha, by simpa using h⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 3 fun a _ => ?_).trans
    (mul_comm _ _).le)
  have := F.card_le a v x
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this

open scoped Classical in
lemma card_N_le : #(F.N R x) ≤ 3 * #R ^ 2 := by
  have hsub : F.N R x ⊆ R.biUnion fun a => F.D R a x := by
    intro y hy
    obtain ⟨a, ha, b, hb, h⟩ := mem_N.1 hy
    exact mem_biUnion.2 ⟨b, hb, mem_D.2 ⟨a, ha, h⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun a _ => card_D_le).trans ?_)
  exact (by ring : #R * (3 * #R) = 3 * #R ^ 2).le

lemma card_K_le {s : ℕ} (hs : 1 ≤ s) (hR : #R ≤ s) : #(F.K R x) ≤ 4 * s ^ 2 := by
  classical
  have h1 : #(F.K R x) ≤ #(F.N R x) + 1 := by
    unfold K
    exact card_insert_le _ _
  have h2 := card_N_le (F := F) (R := R) (x := x)
  have h3 : #R ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hR 2
  nlinarith

/-! ### Triples -/

open scoped Classical in
/-- Ordered triples in conflict with `x`. -/
noncomputable def T4 (F : Conflict V) (x : V) : Finset (V × V × V) := {t | F.Q x t.1 t.2.1 t.2.2}

open scoped Classical in
/-- Ordered pairs in conflict with `x` and an element of `R`, together with that element. -/
noncomputable def T3 (F : Conflict V) (R : Finset V) (x : V) : Finset (V × V × V) :=
  {t | t.2.2 ∈ R ∧ F.Q x t.1 t.2.1 t.2.2}

open scoped Classical in
/-- Ordered pairs in conflict with `x` and `v`. -/
noncomputable def T2 (F : Conflict V) (v x : V) : Finset (V × V) := {t | F.Q x t.1 t.2 v}

/-- The first three coordinates of a triple. -/
def coord3 (t : V × V × V) : Fin 3 → V := ![t.1, t.2.1, t.2.2]

/-- The first two coordinates of a triple. -/
def coord2 (t : V × V × V) : Fin 2 → V := ![t.1, t.2.1]

lemma mem_T4 {t : V × V × V} : t ∈ F.T4 x ↔ F.Q x t.1 t.2.1 t.2.2 := by simp [T4]

lemma mem_T3 {t : V × V × V} : t ∈ F.T3 R x ↔ t.2.2 ∈ R ∧ F.Q x t.1 t.2.1 t.2.2 := by simp [T3]

lemma mem_T2 {t : V × V} : t ∈ F.T2 v x ↔ F.Q x t.1 t.2 v := by simp [T2]

/-- Triples of `T4 x`, up to a permutation of the coordinates. -/
private lemma card_T4_aux (s : Finset (V × V × V)) (f : V × V × V → V × V × V)
    (hf : Function.Injective f) (A B : Finset V)
    (h : ∀ t ∈ s, (f t).1 ∈ A ∧ (f t).2.1 ∈ B ∧ F.Q x (f t).1 (f t).2.1 (f t).2.2) :
    #s ≤ 3 * #A * #B := by
  classical
  refine (card_le_card_of_injOn f (fun t ht => ?_) hf.injOn).trans
    ((card_triple_le (fun a b c => F.Q x a b c) A B fun a b => F.card_le x a b).trans
      (by ring_nf; rfl))
  simpa using h t ht

lemma card_T4_le : #(F.T4 x) ≤ 3 * Fintype.card V ^ 2 := by
  refine (card_T4_aux (F := F) (x := x) _ id Function.injective_id univ univ
    fun t ht => ⟨mem_univ _, mem_univ _, mem_T4.1 ht⟩).trans (by rw [card_univ]; ring_nf; rfl)

omit [Fintype V] in
private lemma swap_inj : Function.Injective fun t : V × V × V => (t.1, t.2.2, t.2.1) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp_all

omit [Fintype V] in
private lemma rot_inj : Function.Injective fun t : V × V × V => (t.2.1, t.2.2, t.1) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp_all

variable [DecidableEq V]

lemma N_insert_subset : F.N (insert v R) x ⊆ F.N R x ∪ F.D R v x := by
  intro y hy
  obtain ⟨a, ha, b, hb, hQ⟩ := mem_N.1 hy
  rw [mem_union]
  rcases mem_insert.1 ha with rfl | ga <;> rcases mem_insert.1 hb with rfl | gb
  · exact absurd rfl (F.ne hQ)
  · exact Or.inr (mem_D.2 ⟨b, gb, F.swap12 hQ⟩)
  · exact Or.inr (mem_D.2 ⟨a, ga, hQ⟩)
  · exact Or.inl (mem_N.2 ⟨a, ga, b, gb, hQ⟩)

lemma card_T4_coord (A : Finset V) (j : Fin 3) :
    #{t ∈ F.T4 x | coord3 t j ∈ A} ≤ 3 * #A * Fintype.card V := by
  rw [← card_univ]
  have h1 : ∀ {a b c}, F.Q x a b c → F.Q x b a c := fun h => F.swap23 h
  have h2 : ∀ {a b c}, F.Q x a b c → F.Q x a c b := fun h => F.swap34 h
  fin_cases j
  · refine card_T4_aux (F := F) (x := x) _ id Function.injective_id A univ fun t ht => ?_
    obtain ⟨ht, hA⟩ := mem_filter.1 ht
    exact ⟨hA, mem_univ _, mem_T4.1 ht⟩
  · refine card_T4_aux (F := F) (x := x) _ _ rot_inj A univ fun t ht => ?_
    obtain ⟨ht, hA⟩ := mem_filter.1 ht
    exact ⟨hA, mem_univ _, h2 (h1 (mem_T4.1 ht))⟩
  · refine card_T4_aux (F := F) (x := x) _ _ (rot_inj.comp rot_inj) A univ fun t ht => ?_
    obtain ⟨ht, hA⟩ := mem_filter.1 ht
    exact ⟨hA, mem_univ _, h1 (h2 (mem_T4.1 ht))⟩

lemma card_T4_coord_coord (A : Finset V) {j j' : Fin 3} (hj : j ≠ j') :
    #{t ∈ F.T4 x | coord3 t j ∈ A ∧ coord3 t j' ∈ A} ≤ 3 * #A * #A := by
  have h1 : ∀ {a b c}, F.Q x a b c → F.Q x b a c := fun h => F.swap23 h
  have h2 : ∀ {a b c}, F.Q x a b c → F.Q x a c b := fun h => F.swap34 h
  have key : ∀ i i' : Fin 3, i < i' →
      #{t ∈ F.T4 x | coord3 t i ∈ A ∧ coord3 t i' ∈ A} ≤ 3 * #A * #A := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> try exact absurd hii (by decide)
    · refine card_T4_aux (F := F) (x := x) _ id Function.injective_id A A fun t ht => ?_
      obtain ⟨ht, hA, hB⟩ := mem_filter.1 ht
      exact ⟨hA, hB, mem_T4.1 ht⟩
    · refine card_T4_aux (F := F) (x := x) _ _ swap_inj A A fun t ht => ?_
      obtain ⟨ht, hA, hB⟩ := mem_filter.1 ht
      exact ⟨hA, hB, h2 (mem_T4.1 ht)⟩
    · refine card_T4_aux (F := F) (x := x) _ _ rot_inj A A fun t ht => ?_
      obtain ⟨ht, hA, hB⟩ := mem_filter.1 ht
      exact ⟨hA, hB, h2 (h1 (mem_T4.1 ht))⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact key j j' h
  · simpa only [and_comm] using key j' j h

lemma card_T3_coord (A : Finset V) (j : Fin 2) :
    #{t ∈ F.T3 R x | coord2 t j ∈ A} ≤ 3 * #A * #R := by
  have h1 : ∀ {a b c}, F.Q x a b c → F.Q x b a c := fun h => F.swap23 h
  have h2 : ∀ {a b c}, F.Q x a b c → F.Q x a c b := fun h => F.swap34 h
  fin_cases j
  · refine card_T4_aux (F := F) (x := x) _ _ swap_inj A R fun t ht => ?_
    obtain ⟨ht, hA⟩ := mem_filter.1 ht
    exact ⟨hA, (mem_T3.1 ht).1, h2 (mem_T3.1 ht).2⟩
  · refine card_T4_aux (F := F) (x := x) _ _ rot_inj A R fun t ht => ?_
    obtain ⟨ht, hA⟩ := mem_filter.1 ht
    exact ⟨hA, (mem_T3.1 ht).1, h2 (h1 (mem_T3.1 ht).2)⟩

omit [DecidableEq V] in
lemma card_T2_le : #(F.T2 v x) ≤ 3 * Fintype.card V := by
  refine le_trans (card_le_card fun t ht => ?_) ((card_pair_le (fun a c => F.Q x a c v) univ
    (m := 3) fun a _ => ?_).trans (by rw [card_univ, mul_comm]))
  · simpa using mem_T2.1 ht
  · classical
    have := F.card_le x a v
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
    refine le_trans (card_le_card fun c hc => ?_) this
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact F.swap34 hc

lemma T3_insert_subset : F.T3 (insert v R) x ⊆ F.T3 R x ∪ (F.T2 v x).image fun t => (t.1, t.2, v) := by
  rintro ⟨a, b, c⟩ ht
  obtain ⟨hc, hQ⟩ := mem_T3.1 ht
  rw [mem_union]
  rcases mem_insert.1 hc with h | h
  · obtain rfl : c = v := h
    exact Or.inr (mem_image.2 ⟨(a, b), mem_T2.2 hQ, rfl⟩)
  · exact Or.inl (mem_T3.2 ⟨h, hQ⟩)

/-! ### Sets without conflicts -/

omit [DecidableEq V] in
lemma Q_pairwise {a b c d : V} (h : F.Q a b c d) : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨F.ne h, F.ne (F.swap23 h), F.ne (F.swap23 (F.swap12 h))⟩

/-- A vertex which survives the choice of `v` has no conflict with three selected vertices. -/
lemma no_conflict_insert (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ¬ F.Q a b c x) (hx : x ∉ F.N R v) :
    ∀ a ∈ insert v R, ∀ b ∈ insert v R, ∀ c ∈ insert v R, ¬ F.Q a b c x := by
  intro a ha b hb c hc hQ
  obtain ⟨h1, h2, h3⟩ := Q_pairwise hQ
  rcases mem_insert.1 ha with ga | ga
  · subst ga
    have hb' := (mem_insert.1 hb).resolve_left h1.symm
    have hc' := (mem_insert.1 hc).resolve_left h2.symm
    exact hx (mem_N.2 ⟨b, hb', c, hc', F.swap23 (F.swap12 hQ)⟩)
  rcases mem_insert.1 hb with gb | gb
  · subst gb
    have hc' := (mem_insert.1 hc).resolve_left h3.symm
    exact hx (mem_N.2 ⟨a, ga, c, hc', F.swap23 hQ⟩)
  rcases mem_insert.1 hc with gc | gc
  · subst gc
    exact hx (mem_N.2 ⟨a, ga, b, gb, hQ⟩)
  · exact h a ga b gb c gc hQ

/-- A conflict-free set stays conflict-free when a vertex without conflicts is added. -/
lemma free_insert (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, ¬ F.Q a b c d)
    (hv : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ¬ F.Q a b c v) :
    ∀ a ∈ insert v R, ∀ b ∈ insert v R, ∀ c ∈ insert v R, ∀ d ∈ insert v R, ¬ F.Q a b c d := by
  intro a ha b hb c hc d hd
  have hvN : v ∉ F.N R v := fun hvN => by
    obtain ⟨a, -, b, -, hQ⟩ := mem_N.1 hvN
    exact F.ne (F.swap23 (F.swap12 (F.swap34 (F.swap23 hQ)))) rfl
  rcases mem_insert.1 hd with rfl | hd'
  · exact no_conflict_insert hv hvN a ha b hb c hc
  · refine no_conflict_insert (fun a ha b hb c hc => h a ha b hb c hc d hd') (fun hdN => ?_)
      a ha b hb c hc
    obtain ⟨a, ha, b, hb, hQ⟩ := mem_N.1 hdN
    exact hv a ha b hb d hd' (F.swap34 hQ)

/-! ### Simultaneous killing in `T3` -/

/-- The number of `(v, t)` with `t ∈ T3 R x` such that `v` kills both weighted entries of `t`. -/
noncomputable def O (F : Conflict V) (R : Finset V) (x : V) : ℕ :=
  ∑ v, #{t ∈ F.T3 R x | t.1 ∈ F.K R v ∧ t.2.1 ∈ F.K R v}

lemma O_mono (h : R ⊆ R') : F.O R x ≤ F.O R' x := by
  refine sum_le_sum fun v _ => card_le_card fun t ht => ?_
  obtain ⟨ht, h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_T3.2 ⟨h (mem_T3.1 ht).1, (mem_T3.1 ht).2⟩, K_mono h h1, K_mono h h2⟩

lemma sum_O_le {s : ℕ} (hs : 1 ≤ s) (hR : #R ≤ s) :
    ∑ x, F.O R x ≤ 48 * Fintype.card V * s ^ 5 := by
  classical
  unfold O
  rw [sum_comm]
  have h : ∀ v, ∑ x, #{t ∈ F.T3 R x | t.1 ∈ F.K R v ∧ t.2.1 ∈ F.K R v} ≤ 48 * s ^ 5 := by
    intro v
    let A : Finset (V × V × V) := F.K R v ×ˢ F.K R v ×ˢ R
    have h1 : ∑ x, #{t ∈ F.T3 R x | t.1 ∈ F.K R v ∧ t.2.1 ∈ F.K R v} =
        ∑ t : V × V × V, #{x | t ∈ A ∧ F.Q x t.1 t.2.1 t.2.2} := by
      simp only [card_filter]
      simp only [T3, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
      simp only [A, mem_product]
      by_cases a1 : t.2.2 ∈ R <;> by_cases a2 : F.Q x t.1 t.2.1 t.2.2 <;> simp [a1, a2]
    rw [h1]
    have h2 : ∀ t : V × V × V, #{x | t ∈ A ∧ F.Q x t.1 t.2.1 t.2.2} ≤ if t ∈ A then 3 else 0 := by
      intro t
      split_ifs with ht
      · have := F.card_le t.1 t.2.1 t.2.2
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
        refine le_trans (card_le_card fun c hc => ?_) this
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        exact F.swap34 (F.swap23 (F.swap12 hc.2))
      · simp [ht]
    refine (sum_le_sum fun t _ => h2 t).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
    simp only [A, card_product]
    have h3 := card_K_le (F := F) (x := v) hs hR
    calc #(F.K R v) * (#(F.K R v) * #R) * 3 ≤ 4 * s ^ 2 * (4 * s ^ 2 * s) * 3 := by gcongr
      _ = 48 * s ^ 5 := by ring
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact (by ring : Fintype.card V * (48 * s ^ 5) = 48 * Fintype.card V * s ^ 5).le

/-! ### Common conflict partners -/

/-- The number of common conflict partners of `x` and `u`. -/
noncomputable def cod (F : Conflict V) (R : Finset V) (x u : V) : ℕ := #(F.N R x ∩ F.N R u)

/-- The second moment of the numbers of common conflict partners. -/
noncomputable def P (F : Conflict V) (R : Finset V) (x : V) : ℕ := ∑ u, F.cod R x u ^ 2

/-- Double counting of pairs `(u, y)` with `y ∈ A` and `y ∈ S u`. -/
private lemma sum_card_inter (A : Finset V) (B T : V → Finset V) (h : ∀ u y, y ∈ B u ↔ u ∈ T y) {m : ℕ}
    (hT : ∀ y ∈ A, #(T y) ≤ m) : ∑ u, #(A ∩ B u) ≤ #A * m := by
  have h1 : ∑ u, #(A ∩ B u) = ∑ y ∈ A, #(T y) := by
    simp only [← filter_mem_eq_inter, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [h, sum_boole]
    simp
  rw [h1, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hT

/-- The new common partners of `x` and `u` after the choice of `v`. -/
noncomputable def newCod (F : Conflict V) (R : Finset V) (v x u : V) : ℕ :=
  #(F.D R v x ∩ F.N R u) + #(F.N R x ∩ F.D R v u) + #(F.D R v x ∩ F.D R v u)

lemma cod_insert_le (u : V) : F.cod (insert v R) x u ≤ F.cod R x u + F.newCod R v x u := by
  have hsub : F.N (insert v R) x ∩ F.N (insert v R) u ⊆
      (F.N R x ∩ F.N R u ∪ F.D R v x ∩ F.N R u) ∪
        (F.N R x ∩ F.D R v u ∪ F.D R v x ∩ F.D R v u) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_inter.1 hy
    rcases mem_union.1 (N_insert_subset h1) with h1 | h1 <;>
      rcases mem_union.1 (N_insert_subset h2) with h2 | h2
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨h1, h2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_inter.2 ⟨h1, h2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨h1, h2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_inter.2 ⟨h1, h2⟩))
  have a1 := (card_le_card hsub).trans (card_union_le _ _)
  have a2 := card_union_le (F.N R x ∩ F.N R u) (F.D R v x ∩ F.N R u)
  have a3 := card_union_le (F.N R x ∩ F.D R v u) (F.D R v x ∩ F.D R v u)
  unfold cod newCod
  omega

lemma cod_mono (h : R ⊆ R') (u : V) : F.cod R x u ≤ F.cod R' x u :=
  card_le_card (inter_subset_inter (N_mono h) (N_mono h))

section Bounds

variable {s : ℕ} (hs : 1 ≤ s) (hR : #R ≤ s)

include hR

omit [DecidableEq V] in
lemma card_D_le' : #(F.D R v x) ≤ 3 * s := card_D_le.trans (by omega)

omit [DecidableEq V] in
lemma card_N_le' : #(F.N R x) ≤ 3 * s ^ 2 :=
  card_N_le.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hR 2))

lemma cod_le (u : V) : F.cod R x u ≤ 3 * s ^ 2 :=
  (card_le_card inter_subset_left).trans (card_N_le' hR)

lemma sum_cod_le : ∑ u, F.cod R x u ≤ 9 * s ^ 4 := by
  refine (sum_card_inter (F.N R x) (F.N R) (F.N R) (fun u y => mem_N_comm)
    (m := 3 * s ^ 2) fun y _ => card_N_le' hR).trans ?_
  calc _ ≤ 3 * s ^ 2 * (3 * s ^ 2) := Nat.mul_le_mul_right _ (card_N_le' hR)
    _ = _ := by ring

lemma newCod_le (u : V) : F.newCod R v x u ≤ 9 * s := by
  have h1 := (card_le_card (inter_subset_left (s₁ := F.D R v x) (s₂ := F.N R u))).trans
    (card_D_le' hR)
  have h2 := (card_le_card (inter_subset_right (s₁ := F.N R x) (s₂ := F.D R v u))).trans
    (card_D_le' hR)
  have h3 := (card_le_card (inter_subset_left (s₁ := F.D R v x) (s₂ := F.D R v u))).trans
    (card_D_le' hR)
  unfold newCod
  omega

lemma sum_card_D_inter_D_le : ∑ u, #(F.D R v x ∩ F.D R v u) ≤ 9 * s ^ 2 := by
  refine (sum_card_inter (F.D R v x) (F.D R v) (F.D R v) (fun u y => mem_D_comm)
    (m := 3 * s) fun y _ => card_D_le' hR).trans ?_
  calc _ ≤ 3 * s * (3 * s) := Nat.mul_le_mul_right _ (card_D_le' hR)
    _ = _ := by ring

include hs in
lemma sum_newCod_le : ∑ u, F.newCod R v x u ≤ 27 * s ^ 3 := by
  unfold newCod
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∑ u, #(F.D R v x ∩ F.N R u) ≤ 9 * s ^ 3 := by
    refine (sum_card_inter (F.D R v x) (F.N R) (F.N R) (fun u y => mem_N_comm)
      (m := 3 * s ^ 2) fun y _ => card_N_le' hR).trans ?_
    calc _ ≤ 3 * s * (3 * s ^ 2) := Nat.mul_le_mul_right _ (card_D_le' hR)
      _ = _ := by ring
  have h2 : ∑ u, #(F.N R x ∩ F.D R v u) ≤ 9 * s ^ 3 := by
    refine (sum_card_inter (F.N R x) (F.D R v) (F.D R v) (fun u y => mem_D_comm)
      (m := 3 * s) fun y _ => card_D_le' hR).trans ?_
    calc _ ≤ 3 * s ^ 2 * (3 * s) := Nat.mul_le_mul_right _ (card_N_le' hR)
      _ = _ := by ring
  have h3 := sum_card_D_inter_D_le (F := F) (v := v) (x := x) hR
  have h4 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs (by norm_num)
  omega

/-- Summed over all choices of `v`, the first two kinds of new partners are few. -/
lemma sum_card_D_inter_N_le (u : V) : ∑ v, #(F.D R v x ∩ F.N R u) ≤ 9 * s ^ 3 := by
  have h := sum_card_inter (F.N R u) (fun v => F.D R v x) (fun y => F.D R y x)
    (fun v y => mem_D_rotate) (m := 3 * s) fun y _ => card_D_le' hR
  simp only [inter_comm (F.N R u)] at h
  refine h.trans ?_
  calc _ ≤ 3 * s ^ 2 * (3 * s) := Nat.mul_le_mul_right _ (card_N_le' hR)
    _ = _ := by ring

end Bounds

/-- The deterministic increase of `P` in one step. -/
lemma P_insert_le {s : ℕ} (hs : 1 ≤ s) (hR : #(insert v R) ≤ s) :
    F.P (insert v R) x ≤ F.P R x + 162 * s ^ 5 := by
  have hR' : #R ≤ s := (card_le_card (subset_insert _ _)).trans hR
  have h : ∀ u, F.cod (insert v R) x u ^ 2 ≤ F.cod R x u ^ 2 + 6 * s ^ 2 * F.newCod R v x u := by
    intro u
    have h1 := cod_insert_le (F := F) (R := R) (v := v) (x := x) u
    have h2 := cod_le (F := F) (x := x) hR u
    have h3 := cod_le (F := F) (x := x) hR' u
    nlinarith
  unfold P
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have := Nat.mul_le_mul_left (6 * s ^ 2) (sum_newCod_le (F := F) (v := v) (x := x) hs hR')
  calc _ ≤ ∑ u, F.cod R x u ^ 2 + 6 * s ^ 2 * (27 * s ^ 3) := Nat.add_le_add_left this _
    _ = _ := by ring

/-- The increase of `P` in the mean, when every vertex has probability at most `π`. -/
lemma sum_mul_P_insert_le {s : ℕ} (hs : 1 ≤ s) (hR : #R ≤ s) {p : V → ℝ} {π : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hπ : ∀ v, p v ≤ π) (hπ0 : 0 ≤ π) :
    ∑ v, p v * ((F.P (insert v R) x : ℝ) - F.P R x) ≤ 324 * π * s ^ 7 + 297 * s ^ 4 := by
  let e₁ : V → V → ℕ := fun v u => #(F.D R v x ∩ F.N R u) + #(F.N R x ∩ F.D R v u)
  let e₂ : V → V → ℕ := fun v u => #(F.D R v x ∩ F.D R v u)
  have h1 : ∀ v, (F.P (insert v R) x : ℝ) - F.P R x ≤
      ∑ u, 2 * (F.cod R x u : ℝ) * e₁ v u + 297 * s ^ 4 := by
    intro v
    have h2 : F.P (insert v R) x ≤ F.P R x + ∑ u, 2 * F.cod R x u * e₁ v u + 297 * s ^ 4 := by
      have h3 : ∀ u, F.cod (insert v R) x u ^ 2 ≤ F.cod R x u ^ 2 + 2 * F.cod R x u * e₁ v u +
          (6 * s ^ 2 * e₂ v u + 9 * s * F.newCod R v x u) := by
        intro u
        have a1 := cod_insert_le (F := F) (R := R) (v := v) (x := x) u
        have a2 := cod_le (F := F) (x := x) hR u
        have a3 := newCod_le (F := F) (v := v) (x := x) hR u
        have a4 : F.newCod R v x u = e₁ v u + e₂ v u := rfl
        have a5 := Nat.pow_le_pow_left a1 2
        have a6 := Nat.mul_le_mul_right (F.newCod R v x u) a3
        have a7 := Nat.mul_le_mul_right (e₂ v u) a2
        calc _ ≤ (F.cod R x u + F.newCod R v x u) ^ 2 := a5
          _ = F.cod R x u ^ 2 + 2 * F.cod R x u * e₁ v u + 2 * (F.cod R x u * e₂ v u) +
              F.newCod R v x u * F.newCod R v x u := by rw [a4]; ring
          _ ≤ F.cod R x u ^ 2 + 2 * F.cod R x u * e₁ v u + 2 * (3 * s ^ 2 * e₂ v u) +
              9 * s * F.newCod R v x u := by gcongr
          _ = _ := by ring
      unfold P
      refine (sum_le_sum fun u _ => h3 u).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      have a1 := Nat.mul_le_mul_left (6 * s ^ 2)
        (sum_card_D_inter_D_le (F := F) (v := v) (x := x) hR)
      have a2 := Nat.mul_le_mul_left (9 * s) (sum_newCod_le (F := F) (v := v) (x := x) hs hR)
      have a3 : 6 * s ^ 2 * (9 * s ^ 2) + 9 * s * (27 * s ^ 3) = 297 * s ^ 4 := by ring
      change 6 * s ^ 2 * ∑ u, e₂ v u ≤ _ at a1
      omega
    have h3 : (F.P (insert v R) x : ℝ) ≤ F.P R x + ∑ u, 2 * (F.cod R x u : ℝ) * e₁ v u +
        297 * s ^ 4 := by exact_mod_cast h2
    linarith
  have h2 : ∀ u, ∑ v, p v * (e₁ v u : ℝ) ≤ 18 * π * s ^ 3 := by
    intro u
    have a1 := sum_card_D_inter_N_le (F := F) (x := x) hR u
    have a2 := sum_card_D_inter_N_le (F := F) (x := u) hR x
    simp only [inter_comm _ (F.N R x)] at a2
    have a3 : ∑ v, e₁ v u ≤ 18 * s ^ 3 := by
      simp only [e₁]
      rw [sum_add_distrib]
      omega
    have a4 : (∑ v, (e₁ v u : ℝ)) ≤ 18 * s ^ 3 := by exact_mod_cast a3
    calc ∑ v, p v * (e₁ v u : ℝ) ≤ ∑ v, π * (e₁ v u : ℝ) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hπ v) (Nat.cast_nonneg _)
      _ = π * ∑ v, (e₁ v u : ℝ) := by rw [mul_sum]
      _ ≤ π * (18 * s ^ 3) := mul_le_mul_of_nonneg_left a4 hπ0
      _ = _ := by ring
  have h3 : (∑ u, (F.cod R x u : ℝ)) ≤ 9 * s ^ 4 := by
    exact_mod_cast sum_cod_le (F := F) (x := x) hR
  calc ∑ v, p v * ((F.P (insert v R) x : ℝ) - F.P R x)
      ≤ ∑ v, p v * (∑ u, 2 * (F.cod R x u : ℝ) * e₁ v u + 297 * s ^ 4) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (hp v)
    _ = ∑ u, 2 * (F.cod R x u : ℝ) * ∑ v, p v * (e₁ v u : ℝ) + 297 * s ^ 4 := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, hp1, one_mul]
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u, 2 * (F.cod R x u : ℝ) * (18 * π * s ^ 3) + 297 * s ^ 4 := by
        gcongr with u
        exact h2 u
    _ = 36 * π * s ^ 3 * ∑ u, (F.cod R x u : ℝ) + 297 * s ^ 4 := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun u _ => by ring
    _ ≤ 36 * π * s ^ 3 * (9 * s ^ 4) + 297 * s ^ 4 := by gcongr
    _ = _ := by ring

end Conflict

end LaneMorrisonIsolated
