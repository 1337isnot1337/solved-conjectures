/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see ChenPrescribedParityMarker/LICENSE.

Ported from integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean in this
repository (proof by Jaaaayden, written in an automated proving harness).  Changes: split into modules, narrow
imports and a new namespace.
-/
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected vertex sets and Menger's theorem

`Conn G S` says that the vertices of `S` are joined inside `S`.
-/

namespace ChenPrescribedParityMarker

def Conn {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v

lemma rtg_mono {V : Type*} {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) {u v : V}
    (p : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T) u v := by
  induction p with
  | refl => exact .refl
  | tail _ q ih => exact ih.tail ⟨q.1, h q.2.1, h q.2.2⟩

lemma rtg_symm {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u v) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) v u := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma conn_center {V : Type*} {G : SimpleGraph V} {S : Set V} (c : V)
    (h : ∀ u ∈ S, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) c u) : Conn G S :=
  fun u hu v hv => (rtg_symm (h u hu)).trans (h v hv)

lemma conn_sub {V : Type*} {G : SimpleGraph V} {S : Set V} (hS : Conn G S) (T : Set V)
    {a : V} (ha : a ∈ S) (haT : a ∈ T)
    (hc : ∀ a ∈ S, a ∈ T → ∀ b ∈ S, G.Adj a b → b ∈ T) : S ⊆ T := by
  intro v hv
  have p := hS a ha v hv
  induction p with
  | refl => exact haT
  | tail _ h ih => exact hc _ h.2.1 (ih h.2.1) _ h.2.2 h.1

lemma conn_singleton {V : Type*} {G : SimpleGraph V} (a : V) : Conn G {a} := by
  intro u hu v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; exact .refl

lemma conn_union {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {c : V} (h1 : c ∈ S) (h2 : c ∈ T) : Conn G (S ∪ T) := by
  apply conn_center c
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hS c h1 u hu)
  · exact rtg_mono Set.subset_union_right (hT c h2 u hu)

lemma conn_union_adj {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Conn G S) (hT : Conn G T)
    {a b : V} (h1 : a ∈ S) (h2 : b ∈ T) (hab : G.Adj a b) : Conn G (S ∪ T) := by
  apply conn_center a
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hS a h1 u hu)
  · exact Relation.ReflTransGen.head ⟨hab, Or.inl h1, Or.inr h2⟩
      (rtg_mono Set.subset_union_right (hT b h2 u hu))

lemma conn_biUnion {V ι : Type*} {G : SimpleGraph V} {P : Set V} {J : Set ι} {Q : ι → Set V}
    (hne : P.Nonempty)
    (hQ : ∀ j ∈ J, Conn G (P ∪ Q j)) (hP : Conn G P) : Conn G (P ∪ ⋃ j ∈ J, Q j) := by
  obtain ⟨p, hp⟩ := hne
  apply conn_center p
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hP p hp u hu)
  · simp only [Set.mem_iUnion] at hu
    obtain ⟨j, hj, hu⟩ := hu
    refine rtg_mono ?_ (hQ j hj p (Or.inl hp) u (Or.inr hu))
    apply Set.union_subset_union_right
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨j, hj, hx⟩

def Comp {V : Type*} (G : SimpleGraph V) (R : Set V) (c : V) : Set V :=
  {y | Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ R ∧ b ∈ R) c y}

lemma comp_sub {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} (hc : c ∈ R) :
    Comp G R c ⊆ R := by
  intro y hy
  induction hy with
  | refl => exact hc
  | tail _ h _ => exact h.2.2

lemma comp_self {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} : c ∈ Comp G R c :=
  Relation.ReflTransGen.refl

lemma comp_closed {V : Type*} {G : SimpleGraph V} {R : Set V} {c a b : V} (hc : c ∈ R)
    (ha : a ∈ Comp G R c) (hb : b ∈ R) (hab : G.Adj a b) : b ∈ Comp G R c :=
  Relation.ReflTransGen.tail ha ⟨hab, comp_sub hc ha, hb⟩

lemma comp_conn {V : Type*} {G : SimpleGraph V} {R : Set V} {c : V} : Conn G (Comp G R c) := by
  apply conn_center c
  intro u hu
  induction hu with
  | refl => exact .refl
  | tail h1 h ih => exact ih.tail ⟨h.1, h1, h1.tail h⟩

lemma conn_sub_comp {V : Type*} {G : SimpleGraph V} {R K : Set V} {c a : V} (hc : c ∈ R)
    (hK : Conn G K) (hKR : K ⊆ R) (ha : a ∈ K) (hac : a ∈ Comp G R c) : K ⊆ Comp G R c :=
  conn_sub hK _ ha hac (fun _ _ h _ hb hab => comp_closed hc h (hKR hb) hab)

open Classical in
noncomputable def bd {V : Type*} (G : SimpleGraph V) (Z : Set V) (U A : Finset V) : Finset V :=
  A.filter (fun a => a ∈ Z ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b)

lemma mem_bd {V : Type*} {G : SimpleGraph V} {Z : Set V} {U A : Finset V} {a : V} :
    a ∈ bd G Z U A ↔ a ∈ A ∧ (a ∈ Z ∨ ∃ b ∈ U, b ∉ A ∧ G.Adj a b) := by
  classical
  unfold bd; rw [Finset.mem_filter]

lemma bd_submod {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Z : Set V) (U A B : Finset V) :
    (bd G Z U (A ∪ B)).card + (bd G Z U (A ∩ B)).card ≤ (bd G Z U A).card + (bd G Z U B).card := by
  rw [← Finset.card_union_add_card_inter (bd G Z U (A ∪ B)),
    ← Finset.card_union_add_card_inter (bd G Z U A)]
  apply Nat.add_le_add <;> apply Finset.card_le_card <;> intro v
  · simp only [Finset.mem_union, Finset.mem_inter, mem_bd]
    grind
  · simp only [Finset.mem_union, Finset.mem_inter, mem_bd]
    grind

lemma menger_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Z : Set V) (n : ℕ) :
    ∀ (U X : Finset V), U.card = n → X ⊆ U →
    (∀ A : Finset V, A ⊆ U → X ⊆ A → X.card ≤ (bd G Z U A).card) →
    ∃ C : V → Set V, (∀ x ∈ X, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ Z, z ∈ C x) ∧ C x ⊆ U) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  induction n with
  | zero =>
    intro U X hU hX _
    have : U = ∅ := Finset.card_eq_zero.mp hU
    subst this
    have : X = ∅ := Finset.subset_empty.mp hX
    subst this
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ n ih =>
    intro U X hU hX hcut
    by_cases hXZ : ∀ x ∈ X, x ∈ Z
    · refine ⟨fun x => {x}, fun x hx => ⟨rfl, conn_singleton x, ⟨x, hXZ x hx, rfl⟩, ?_⟩, ?_⟩
      · simpa using hX hx
      · intro x _ y _ hxy; simpa using hxy
    push Not at hXZ
    obtain ⟨x, hx, hxZ⟩ := hXZ
    have hcX : (X.erase x).card + 1 = X.card := Finset.card_erase_add_one hx
    have hxU := hX hx
    have hUc : (U.erase x).card = n := by
      have := Finset.card_erase_add_one hxU; omega
    -- lower bound in U - x
    have low : ∀ A : Finset V, A ⊆ U.erase x → X.erase x ⊆ A →
        (X.erase x).card ≤ (bd G Z (U.erase x) A).card := by
      intro A hA hXA
      have h1 := hcut (insert x A) (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hxU
        · exact Finset.mem_of_mem_erase (hA hv)) (by
        intro v hv
        by_cases h : v = x
        · simp [h]
        · exact Finset.mem_insert_of_mem (hXA (Finset.mem_erase.mpr ⟨h, hv⟩)))
      have h2 : bd G Z U (insert x A) ⊆ insert x (bd G Z (U.erase x) A) := by
        intro v
        simp only [Finset.mem_insert, mem_bd, Finset.mem_erase]
        grind
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_insert_le x (bd G Z (U.erase x) A)
      omega
    by_cases hmove : ∃ u ∈ U, u ∉ X ∧ G.Adj x u ∧ ∀ A : Finset V, A ⊆ U.erase x →
        insert u (X.erase x) ⊆ A → (insert u (X.erase x)).card ≤ (bd G Z (U.erase x) A).card
    · obtain ⟨u, huU, huX, hxu, hA⟩ := hmove
      have hux : u ≠ x := fun h => huX (h ▸ hx)
      obtain ⟨C, hC, hD⟩ := ih (U.erase x) (insert u (X.erase x)) hUc (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_erase.mpr ⟨hux, huU⟩
        · exact Finset.erase_subset_erase x hX hv) hA
      have hxC : ∀ y ∈ insert u (X.erase x), x ∉ C y := by
        intro y hy h
        have := (hC y hy).2.2.2 h
        simp at this
      have key : ∀ y ∈ X, y ≠ x → Disjoint (insert x (C u)) (C y) := by
        intro y hy hyx
        have hy' : y ∈ insert u (X.erase x) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        rw [Set.disjoint_insert_left]
        exact ⟨hxC y hy', hD u (Finset.mem_insert_self _ _) y hy' (fun h => huX (h ▸ hy))⟩
      refine ⟨fun y => if y = x then insert x (C u) else C y, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          obtain ⟨h1, h2, ⟨z, hz, hzC⟩, h4⟩ := hC u (Finset.mem_insert_self _ _)
          simp only [ite_true]
          refine ⟨Set.mem_insert _ _, ?_, ⟨z, hz, Set.mem_insert_of_mem _ hzC⟩, ?_⟩
          · have := conn_union_adj (conn_singleton (G := G) y) h2 rfl h1 hxu
            simpa [Set.singleton_union] using this
          · intro v hv
            rcases hv with rfl | hv
            · exact hxU
            · exact Finset.mem_of_mem_erase (h4 hv)
        · simp only [ite_eq_right hyx]
          obtain ⟨h1, h2, h3, h4⟩ := hC y (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩))
          exact ⟨h1, h2, h3, fun v hv => Finset.mem_of_mem_erase (h4 hv)⟩
      · intro a ha b hb hab
        by_cases h1 : a = x
        · have h2 : b ≠ x := fun h => hab (h1.trans h.symm)
          simp only [ite_eq_left h1, ite_eq_right h2]
          exact key b hb h2
        · by_cases h2 : b = x
          · simp only [ite_eq_right h1, ite_eq_left h2]
            exact (key a ha h1).symm
          · simp only [ite_eq_right h1, ite_eq_right h2]
            exact hD a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1, ha⟩)) b
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hb⟩)) hab
    · exfalso
      push Not at hmove
      let F := (U.erase x).powerset.filter (fun A => X.erase x ⊆ A ∧
        (bd G Z (U.erase x) A).card ≤ (X.erase x).card)
      have hF : F.Nonempty := ⟨X.erase x, by
        simp only [F, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.erase_subset_erase x hX, le_rfl, Finset.card_le_card ?_⟩
        intro v hv; exact (mem_bd.mp hv).1⟩
      obtain ⟨A, hAF, hmax⟩ := Finset.exists_max_image F Finset.card hF
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hAF hmax
      obtain ⟨hAU, hXA, hAc⟩ := hAF
      have hnb : ∀ u ∈ U, G.Adj x u → u ∈ A := by
        intro u hu hxu
        by_cases huX : u ∈ X
        · exact hXA (Finset.mem_erase.mpr ⟨hxu.ne', huX⟩)
        obtain ⟨B, hBU, hXB, hBc⟩ := hmove u hu huX hxu
        rw [Finset.card_insert_of_notMem (by simp [huX])] at hBc
        have hXB' : X.erase x ⊆ B := (Finset.subset_insert _ _).trans hXB
        have h1 := bd_submod G Z (U.erase x) A B
        have h2 := low (A ∩ B) (Finset.inter_subset_left.trans hAU) (Finset.subset_inter hXA hXB')
        have h3 := hmax (A ∪ B) ⟨Finset.union_subset hAU hBU,
          hXA.trans Finset.subset_union_left, by omega⟩
        have h4 : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left h3
        rw [h4]
        exact Finset.mem_union_right _ (hXB (Finset.mem_insert_self _ _))
      have h1 := hcut (insert x A) (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hxU
        · exact Finset.mem_of_mem_erase (hAU hv)) (by
        intro v hv
        by_cases h : v = x
        · simp [h]
        · exact Finset.mem_insert_of_mem (hXA (Finset.mem_erase.mpr ⟨h, hv⟩)))
      have h2 : bd G Z U (insert x A) ⊆ bd G Z (U.erase x) A := by
        intro v
        simp only [Finset.mem_insert, mem_bd, Finset.mem_erase]
        grind
      have h3 := Finset.card_le_card h2
      omega

lemma menger {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Set V) (X : Finset V)
    (h : ∀ A : Finset V, X ⊆ A → X.card ≤ (bd G Z Finset.univ A).card) :
    ∃ C : V → Set V, (∀ x ∈ X, x ∈ C x ∧ Conn G (C x) ∧ (∃ z ∈ Z, z ∈ C x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (C x) (C y) := by
  classical
  obtain ⟨C, h1, h2⟩ := menger_aux G Z _ Finset.univ X rfl (Finset.subset_univ _)
    (fun A _ hA => h A hA)
  exact ⟨C, fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1, (h1 x hx).2.2.1⟩, h2⟩

end ChenPrescribedParityMarker
