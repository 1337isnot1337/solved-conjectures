import Conjectures.ConnectedEdgePartitions.Skeleton
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# The counting argument

The edges of the graph `G` are described by the type `BEdge`: every vertex `c` of `C` is
replaced by a block with three ports and two hubs. This file contains the combinatorial part of
the proof. Given a division of the edges into `2 * n - 1` connected parts with `s` edges, it
constructs a connected set `F` of edges of the skeleton with at most four vertices whose degree
is not two (`exists_near_cycle`).

The connectedness of a part is used only in the form of the hypothesis `tool`: if a part has an
edge in a set `Z` and an edge outside `Z`, then two such edges meet at a vertex.
-/

namespace ConnectedEdgePartitions

open Finset

/-- The edges of `G`. The hub `i` of the block `c` is a ladder with `M c i + 1` rungs in which
one more vertex is joined to both ends of the first rung. -/
inductive BEdge (C : Type) (M : C → Fin 2 → ℕ)
  /-- The edge from the port `k` of `c` to the class `A`. -/
  | port (c : C) (k : Fin 3)
  /-- The edge from the port `k` of `c` to the hub `i`. -/
  | hub (c : C) (k : Fin 3) (i : Fin 2)
  /-- A rung of the hub `i`. -/
  | rung (c : C) (i : Fin 2) (j : Fin (M c i + 1))
  /-- An edge of the hub `i` that ends at the rung `j` from below. -/
  | rail (c : C) (i : Fin 2) (j : Fin (M c i + 1)) (b : Bool)
  deriving DecidableEq

namespace BEdge

variable {C : Type} {M : C → Fin 2 → ℕ}

/-- The edges as a sum type. -/
def equiv : BEdge C M ≃ (Σ c : C, (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕
    (Σ i : Fin 2, Fin (M c i + 1) × Option Bool)) where
  toFun
    | port c k => ⟨c, .inl (.inl k)⟩
    | hub c k i => ⟨c, .inl (.inr (k, i))⟩
    | rung c i j => ⟨c, .inr ⟨i, j, none⟩⟩
    | rail c i j b => ⟨c, .inr ⟨i, j, some b⟩⟩
  invFun
    | ⟨c, .inl (.inl k)⟩ => port c k
    | ⟨c, .inl (.inr (k, i))⟩ => hub c k i
    | ⟨c, .inr ⟨i, j, none⟩⟩ => rung c i j
    | ⟨c, .inr ⟨i, j, some b⟩⟩ => rail c i j b
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨c, (k | ⟨k, i⟩) | ⟨i, j, _ | b⟩⟩ <;> rfl

instance [Fintype C] : Fintype (BEdge C M) := Fintype.ofEquiv _ equiv.symm

/-- Sums over all edges, block by block. -/
theorem sum_eq [Fintype C] (f : BEdge C M → ℕ) :
    ∑ e, f e = ∑ c, ((∑ k, f (port c k) + ∑ k, ∑ i, f (hub c k i)) +
      ∑ i, ∑ j, (f (rung c i j) + ∑ b, f (rail c i j b))) := by
  rw [← equiv.symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  rfl

/-- The block of an edge. -/
def block : BEdge C M → C
  | port c _ => c
  | hub c _ _ => c
  | rung c _ _ => c
  | rail c _ _ _ => c

/-- The edges between ports and the class `A`. -/
def IsPort : BEdge C M → Prop
  | port _ _ => True
  | _ => False

/-- The edges inside the hub `i` of the block `c`. -/
def Inner (c : C) (i : Fin 2) : BEdge C M → Prop
  | rung c' i' _ => c' = c ∧ i' = i
  | rail c' i' _ _ => c' = c ∧ i' = i
  | _ => False

/-- The edges at the port `k` of `c`. -/
def AtPort (c : C) (k : Fin 3) (e : BEdge C M) : Prop := e = port c k ∨ ∃ i, e = hub c k i

/-- The edges with an end in the hub `i` of `c`. -/
def InHub (c : C) (i : Fin 2) (e : BEdge C M) : Prop :=
  (∃ k, e = hub c k i) ∨ (∃ j, e = rung c i j) ∨ ∃ j b, e = rail c i j b

/-- A necessary condition for two edges to have a common end: they are at the same vertex of
`A`, at the same port or at the same hub. -/
def Meet {A : Type} (nb : C → Fin 3 → A) (e f : BEdge C M) : Prop :=
  (∃ c k c' k', nb c k = nb c' k' ∧ e = port c k ∧ f = port c' k') ∨
  (∃ c k, AtPort c k e ∧ AtPort c k f) ∨ ∃ c i, InHub c i e ∧ InHub c i f

/-- The number of edges of the block `c`, without the edges to the class `A`. -/
def size (M : C → Fin 2 → ℕ) (c : C) : ℕ := 6 + 3 * (M c 0 + 1) + 3 * (M c 1 + 1)

theorem card_blocks [Fintype C] (S : Finset C)
    [DecidablePred fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ S] :
    #{e : BEdge C M | ¬ e.IsPort ∧ e.block ∈ S} = ∑ c ∈ S, size M c := by
  classical
  rw [card_filter, sum_eq, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter (· ∉ S)), add_zero]
  · refine sum_congr rfl fun c hc => ?_
    simp [IsPort, block, hc, size]
    omega
  · intro c hc
    have hc : c ∉ S := by simpa using hc
    simp [IsPort, block, hc]

theorem card_ports [Fintype C] [DecidablePred (IsPort : BEdge C M → Prop)] :
    #{e : BEdge C M | e.IsPort} = 3 * Fintype.card C := by
  rw [card_filter, sum_eq]
  simp [IsPort, mul_comm]

theorem card_univ_eq [Fintype C] :
    Fintype.card (BEdge C M) = ∑ c, size M c + 3 * Fintype.card C := by
  classical
  have h := card_blocks (M := M) (univ : Finset C)
  have h' := card_ports (M := M) (C := C)
  have := card_filter_add_card_filter_not (s := (univ : Finset (BEdge C M))) fun e => e.IsPort
  simp only [mem_univ, and_true] at h
  rw [card_univ] at this
  omega

theorem card_side [Fintype C] (c : C) (i : Fin 2)
    [DecidablePred fun e : BEdge C M => e.block = c ∧ ¬ Inner c i e] :
    #{e : BEdge C M | e.block = c ∧ ¬ Inner c i e} = 9 + 3 * (M c (1 - i) + 1) := by
  classical
  rw [card_filter, sum_eq, sum_eq_single c]
  · fin_cases i <;> simp [Inner, block] <;> omega
  · intro c' _ h
    simp [block, h]
  · simp

end BEdge

open BEdge

section Argument

variable {A C Q : Type} [Fintype A] [Fintype C] [Fintype Q] [DecidableEq A] [DecidableEq C]
  [DecidableEq Q] {nb : C → Fin 3 → A} {M : C → Fin 2 → ℕ} {own : BEdge C M → Q}
  {s n : ℕ} {d : C → ℕ}

/-- The part `p` has two edges at the vertex `a` of `A`. -/
def Cross (nb : C → Fin 3 → A) (own : BEdge C M → Q) (p : Q) (a : A) : Prop :=
  ∃ c k c' k', (c, k) ≠ (c', k') ∧ nb c k = a ∧ nb c' k' = a ∧
    own (port c k) = p ∧ own (port c' k') = p

/-- The set `F` of edges of the skeleton. -/
def Link (nb : C → Fin 3 → A) (own : BEdge C M → Q) (c : C) (k : Fin 3) : Prop :=
  Cross nb own (own (port c k)) (nb c k) ∧ ∃ i, own (hub c k i) = own (port c k)

/-- The hypotheses of the counting argument. The numbers `d c` are the deficits. -/
structure Setup (nb : C → Fin 3 → A) (own : BEdge C M → Q) (s n : ℕ) (d : C → ℕ) : Prop where
  cardA : Fintype.card A = n
  cardC : Fintype.card C = n
  cardQ : Fintype.card Q + 1 = 2 * n
  two_le : 2 ≤ n
  cubic : ∀ a, #{p : C × Fin 3 | nb p.1 p.2 = a} = 3
  size_eq : ∀ c, d c + size M c = 2 * s
  low : ∀ c, 3 * n + 1 ≤ d c
  sum_eq : ∑ c, d c = s + 3 * n
  small : ∀ c i, 3 * (M c i + 1) + 10 ≤ s
  large : 3 * n < s
  part : ∀ p, #{e | own e = p} = s
  tool : ∀ (Z : BEdge C M → Prop) e e', own e = own e' → Z e → ¬ Z e' →
    ∃ f f', own f = own e ∧ own f' = own e ∧ Z f ∧ ¬ Z f' ∧ Meet nb f f'

/-- The sets of edges to which `tool` is applied. An edge from `A` to a port belongs to its end
in `A` if the part `p` has two edges there, and to its block otherwise. -/
def zone (nb : C → Fin 3 → A) (own : BEdge C M → Q) (p : Q) (TA : A → Prop) (TC : C → Prop) :
    BEdge C M → Prop
  | port c k => (Cross nb own p (nb c k) ∧ TA (nb c k)) ∨ (¬ Cross nb own p (nb c k) ∧ TC c)
  | hub c _ _ => TC c
  | rung c _ _ => TC c
  | rail c _ _ _ => TC c

omit [Fintype A] [Fintype C] [Fintype Q] [DecidableEq A] [DecidableEq C] [DecidableEq Q] in
theorem zone_of_not_port {p : Q} {TA : A → Prop} {TC : C → Prop} {e : BEdge C M}
    (h : ¬ e.IsPort) : zone nb own p TA TC e ↔ TC e.block := by
  cases e <;> first | exact absurd trivial h | exact Iff.rfl

namespace Setup

variable (H : Setup nb own s n d)
include H

theorem cross_unique {p q : Q} {a : A} (hp : Cross nb own p a) (hq : Cross nb own q a) :
    p = q := by
  by_contra hne
  obtain ⟨c1, k1, c2, k2, h12, a1, a2, o1, o2⟩ := hp
  obtain ⟨c3, k3, c4, k4, h34, a3, a4, o3, o4⟩ := hq
  have hsub : ({(c1, k1), (c2, k2)} ∪ {(c3, k3), (c4, k4)} : Finset (C × Fin 3)) ⊆
      univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a := by
    intro x hx
    simp only [mem_union, mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with (rfl | rfl) | rfl | rfl <;> assumption
  have hdisj : Disjoint ({(c1, k1), (c2, k2)} : Finset (C × Fin 3)) {(c3, k3), (c4, k4)} := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    have e1 : own (port x.1 x.2) = p := by rcases hx with rfl | rfl <;> assumption
    have e2 : own (port x.1 x.2) = q := by rcases hx' with rfl | rfl <;> assumption
    exact hne (e1.symm.trans e2)
  have := card_le_card hsub
  rw [H.cubic a, card_union_of_disjoint hdisj, card_pair h12, card_pair h34] at this
  omega

/-- If no link of the part `p` leaves the set given by `TA` and `TC`, then `p` lies completely
in the corresponding zone or completely outside. -/
theorem uniform {p : Q} {TA : A → Prop} {TC : C → Prop}
    (h : ∀ c k, own (port c k) = p → Link nb own c k → (TA (nb c k) ↔ TC c))
    {e e' : BEdge C M} (he : own e = p) (he' : own e' = p) (hz : zone nb own p TA TC e) :
    zone nb own p TA TC e' := by
  by_contra hz'
  obtain ⟨f, f', o, o', z, z', hm⟩ := H.tool _ e e' (he.trans he'.symm) hz hz'
  rw [he] at o o'
  rcases hm with ⟨c, k, c', k', hnb, rfl, rfl⟩ | ⟨c, k, h1, h2⟩ | ⟨c, i, h1, h2⟩
  · by_cases hcc : (c, k) = (c', k')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc
      exact z' z
    · have hx : Cross nb own p (nb c k) := ⟨c, k, c', k', hcc, rfl, hnb.symm, o, o'⟩
      simp only [zone, ← hnb, hx, true_and, not_true, false_and, or_false] at z z'
      exact z' z
  · have key : ∀ i, own (port c k) = p → own (hub c k i) = p →
        (zone nb own p TA TC (port c k) ↔ TC c) := by
      intro i o1 o2
      by_cases hx : Cross nb own p (nb c k)
      · have := h c k o1 ⟨by rwa [o1], i, o2.trans o1.symm⟩
        simp [zone, hx, this]
      · simp [zone, hx]
    rcases h1 with rfl | ⟨i, rfl⟩ <;> rcases h2 with rfl | ⟨i', rfl⟩
    · exact z' z
    · exact z' ((key i' o o').1 z)
    · exact z' ((key i o' o).2 z)
    · exact z' z
  · have e1 : ∀ g : BEdge C M, InHub c i g → (zone nb own p TA TC g ↔ TC c) := by
      rintro g (⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, b, rfl⟩) <;> exact Iff.rfl
    exact z' ((e1 _ h2).2 ((e1 _ h1).1 z))

omit [DecidableEq C] in
theorem exists_not_port (p : Q) : ∃ e, own e = p ∧ ¬ e.IsPort := by
  classical
  by_contra hno
  push Not at hno
  have : #{e | own e = p} ≤ #{e : BEdge C M | e.IsPort} :=
    card_le_card fun e he => by simpa using hno e (by simpa using he)
  rw [H.part, card_ports, H.cardC] at this
  have := H.large
  omega

/-- At most one part has all its edges in the block `c` or at vertices of `A`. -/
theorem block_unique {p q : Q} {c : C} (hp : ∀ e, own e = p → ¬ e.IsPort → e.block = c)
    (hq : ∀ e, own e = q → ¬ e.IsPort → e.block = c) : p = q := by
  classical
  by_contra hne
  have hdisj : Disjoint (univ.filter fun e => own e = p) (univ.filter fun e => own e = q) := by
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : (univ.filter fun e => own e = p) ∪ (univ.filter fun e => own e = q) ⊆
      (univ.filter fun e : BEdge C M => e.IsPort) ∪
        univ.filter fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ ({c} : Finset C) := by
    intro e he
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at he ⊢
    by_cases h : e.IsPort
    · exact .inl h
    · exact .inr ⟨h, he.elim (fun he => hp e he h) fun he => hq e he h⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdisj, H.part, H.part, card_ports, card_blocks, sum_singleton,
    H.cardC] at h1
  have := H.size_eq c
  have := H.low c
  omega

/-- A part without two edges at a vertex of `A` lies in one block. -/
theorem inside_block {p : Q} (hp : ∀ a, ¬ Cross nb own p a) {e e' : BEdge C M}
    (he : own e = p) (he' : own e' = p) : e'.block = e.block := by
  have key : ∀ f : BEdge C M, zone nb own p (fun _ => True) (· = e.block) f ↔
      f.block = e.block := by
    intro f
    cases f <;> simp [zone, block, hp]
  refine (key e').1 (H.uniform ?_ he he' ((key e).2 rfl))
  intro c k ho hl
  exact absurd (ho ▸ hl.1) (hp _)

/-- Claim 1. A part inside the block `c` blocks one of the ports of `c`. -/
theorem inside_degree {p : Q} (hp : ∀ a, ¬ Cross nb own p a) {e : BEdge C M}
    (he : own e = p) : ∃ k, ¬ Link nb own e.block k := by
  classical
  have hinner : ∀ i, ∃ f, own f = p ∧ Inner e.block i f := by
    intro i
    by_contra hno
    push Not at hno
    have : #{f | own f = p} ≤ #{f : BEdge C M | f.block = e.block ∧ ¬ Inner e.block i f} :=
      card_le_card fun f hf => by
        simp only [mem_filter, mem_univ, true_and] at hf ⊢
        exact ⟨H.inside_block hp he hf, hno f hf⟩
    rw [H.part, card_side] at this
    have := H.small e.block (1 - i)
    omega
  obtain ⟨f0, o0, h0⟩ := hinner 0
  obtain ⟨f1, o1, h1⟩ := hinner 1
  let Z : BEdge C M → Prop
    | port c k => own (hub c k 0) = p
    | hub _ _ i => i = 0
    | rung _ i _ => i = 0
    | rail _ i _ _ => i = 0
  have z0 : Z f0 := by cases f0 <;> simp_all [Inner, Z]
  have z1 : ¬ Z f1 := by cases f1 <;> simp_all [Inner, Z]
  obtain ⟨f, f', o, o', z, z', hm⟩ := H.tool Z f0 f1 (o0.trans o1.symm) z0 z1
  rw [o0] at o o'
  have hboth : ∃ c k, own (hub c k 0) = p ∧ own (hub c k 1) = p := by
    rcases hm with ⟨c, k, c', k', hnb, rfl, rfl⟩ | ⟨c, k, h1, h2⟩ | ⟨c, i, h1, h2⟩
    · by_cases hcc : (c, k) = (c', k')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc
        exact absurd z z'
      · exact absurd ⟨c, k, c', k', hcc, rfl, hnb.symm, o, o'⟩ (hp (nb c k))
    · refine ⟨c, k, ?_⟩
      have hi : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
      rcases h1 with rfl | ⟨i, rfl⟩ <;> rcases h2 with rfl | ⟨i', rfl⟩
      · exact absurd z z'
      · exact ⟨z, hi i' z' ▸ o'⟩
      · have z : i = 0 := z
        subst z
        exact absurd o z'
      · have z : i = 0 := z
        subst z
        exact ⟨o, hi i' z' ▸ o'⟩
    · have e1 : ∀ g : BEdge C M, InHub c i g → (Z g ↔ i = 0) := by
        rintro g (⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, b, rfl⟩) <;> exact Iff.rfl
      exact absurd ((e1 _ h2).2 ((e1 _ h1).1 z)) z'
  obtain ⟨c, k, h2, h3⟩ := hboth
  have hc : c = e.block := H.inside_block hp he h2
  subst hc
  refine ⟨k, ?_⟩
  rintro ⟨hx, i, hi⟩
  have : own (port e.block k) = p := by
    rw [← hi]
    fin_cases i <;> assumption
  exact hp _ (this ▸ hx)

/-- Claim 3. The set of links is connected and meets every block. -/
theorem link_connected {TA : A → Prop} {TC : C → Prop}
    (h : ∀ c k, Link nb own c k → (TA (nb c k) ↔ TC c)) {c c' : C} (hc : TC c) : TC c' := by
  classical
  by_contra hc'
  set S : Finset C := univ.filter TC with hS
  set P : Finset Q := univ.filter fun p => ∃ e, own e = p ∧ ¬ e.IsPort ∧ TC e.block with hP
  -- the parts in `P` contain all edges of the blocks in `S`, and otherwise only port edges
  have hcount : s * #P = ∑ c ∈ S, size M c + #{e | own e ∈ P ∧ e.IsPort} := by
    have h1 : #{e | own e ∈ P} = s * #P := by
      rw [card_eq_sum_card_fiberwise (f := own) (t := P) (fun e he => by simpa using he)]
      rw [sum_congr rfl (g := fun _ => s), sum_const, smul_eq_mul, mul_comm]
      intro p hp
      rw [← H.part p]
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
    rw [← h1, ← card_blocks, ← card_union_of_disjoint]
    · congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro he
        by_cases hport : e.IsPort
        · exact .inr ⟨he, hport⟩
        · refine .inl ⟨hport, ?_⟩
          obtain ⟨f, hf, hf', hf''⟩ := (mem_filter.1 he).2
          have := H.uniform (p := own e) (TA := TA) (TC := TC) (fun c k _ => h c k) hf rfl
            ((zone_of_not_port hf').2 hf'')
          simpa [hS] using (zone_of_not_port hport).1 this
      · rintro (⟨h1, h2⟩ | h1)
        · exact mem_filter.2 ⟨mem_univ _, e, rfl, h1, by simpa [hS] using h2⟩
        · exact h1.1
    · rw [disjoint_left]
      intro e h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h1.1 h2.2
  have ht : #{e | own e ∈ P ∧ e.IsPort} ≤ 3 * n := by
    rw [← H.cardC, ← card_ports (M := M)]
    exact card_le_card fun e he => by
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2
  have hsz : ∑ c ∈ S, d c + ∑ c ∈ S, size M c = 2 * s * #S := by
    rw [← sum_add_distrib, sum_congr rfl fun c _ => H.size_eq c, sum_const, smul_eq_mul, mul_comm]
  have hlow : 3 * n + 1 ≤ ∑ c ∈ S, d c :=
    (H.low c).trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (by simpa [hS] using hc))
  have hhigh : ∑ c ∈ S, d c + (3 * n + 1) ≤ s + 3 * n := by
    rw [← H.sum_eq, ← sum_add_sum_compl S d]
    refine Nat.add_le_add_left ((H.low c').trans ?_) _
    exact single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (by simpa [hS] using hc')
  generalize #{e | own e ∈ P ∧ e.IsPort} = t at hcount ht
  -- `∑ d - t` is a multiple of `s` strictly between `0` and `s`
  have h1 : s * #P < s * (2 * #S) := by linarith [mul_assoc 2 s #S, mul_left_comm 2 s #S]
  have h2 : s * (2 * #S) < s * (#P + 1) := by
    linarith [mul_assoc 2 s #S, mul_left_comm 2 s #S, mul_add s #P 1]
  have h3 := lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  have h4 := lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  omega

/-- Every block has a link. -/
theorem exists_link_C (c : C) : ∃ k, Link nb own c k := by
  by_contra hno
  push Not at hno
  have : 1 < Fintype.card C := by rw [H.cardC]; exact H.two_le
  obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card this c
  refine hc' (H.link_connected (TA := fun _ => False) (TC := (· = c)) ?_ rfl)
  intro c'' k hl
  simp only [false_iff]
  rintro rfl
  exact hno k hl

/-- Every vertex of `A` at which a part has two edges has a link. -/
theorem exists_link_A {p : Q} {a : A} (ha : Cross nb own p a) :
    ∃ c k, nb c k = a ∧ Link nb own c k := by
  by_contra hno
  push Not at hno
  obtain ⟨c, k, _, _, _, h1, _, h2, _⟩ := id ha
  obtain ⟨e, he, he'⟩ := H.exists_not_port p
  have := H.uniform (TA := (· = a)) (TC := fun _ => False) (p := p) (e := port c k) (e' := e)
    (fun c k _ hl => by simpa using fun h => hno c k h hl) h2 he
    (.inl ⟨h1 ▸ ha, h1⟩)
  exact (zone_of_not_port he').1 this

/-- Claim 4, first form. If `p` has two edges only at `a`, and `c` is the only block linked to
`a`, then `p` is in the block `c`. -/
theorem single {p : Q} {a : A} {c : C} (ha : Cross nb own p a)
    (hall : ∀ a', Cross nb own p a' → a' = a)
    (hc : ∀ c' k, nb c' k = a → Link nb own c' k → c' = c)
    (e : BEdge C M) (he : own e = p) (he' : ¬ e.IsPort) : e.block = c := by
  obtain ⟨c1, k1, _, _, _, h1, _, h2, _⟩ := id ha
  have := H.uniform (TA := (· = a)) (TC := (· = c)) (p := p) (e := port c1 k1) (e' := e)
    (fun c' k ho hl => ?_) h2 he (.inl ⟨h1 ▸ ha, h1⟩)
  · exact (zone_of_not_port he').1 this
  · have := hall _ (ho ▸ hl.1)
    simp only [this, true_iff]
    exact hc c' k this hl

/-- Claim 4, second form, for a part with two edges at each of two vertices of `A`. -/
theorem double {p : Q} {a a' : A} {c c' : C} (hne : a ≠ a') (ha : Cross nb own p a)
    (ha' : Cross nb own p a') (hall : ∀ b, Cross nb own p b → b = a ∨ b = a')
    (hc : ∀ c1 k, nb c1 k = a → Link nb own c1 k → c1 = c)
    (hc' : ∀ c1 k, nb c1 k = a' → Link nb own c1 k → c1 = c')
    (e : BEdge C M) (he : own e = p) (he' : ¬ e.IsPort) : e.block = c := by
  obtain ⟨c1, k1, _, _, _, h1, _, h2, _⟩ := id ha
  obtain ⟨c2, k2, _, _, _, h3, _, h4, _⟩ := id ha'
  by_cases hcc : c = c'
  · subst hcc
    have := H.uniform (TA := fun _ => True) (TC := (· = c)) (p := p) (e := port c1 k1) (e' := e)
      (fun c' k ho hl => ?_) h2 he (.inl ⟨h1 ▸ ha, trivial⟩)
    · exact (zone_of_not_port he').1 this
    · simp only [true_iff]
      exact (hall _ (ho ▸ hl.1)).elim (fun h => hc c' k h hl) fun h => hc' c' k h hl
  · exfalso
    have := H.uniform (TA := (· = a)) (TC := (· = c)) (p := p) (e := port c1 k1)
      (e' := port c2 k2) (fun c3 k ho hl => ?_) h2 h4 (.inl ⟨h1 ▸ ha, h1⟩)
    · rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (h.symm.trans h3)
      · exact h (h3 ▸ ha')
    · rcases hall _ (ho ▸ hl.1) with h | h
      · simp only [h, true_iff]
        exact hc _ _ h hl
      · have h5 := hc' _ _ h hl
        rw [h, h5]
        exact ⟨fun h => absurd h.symm hne, fun h => absurd h.symm hcc⟩

open scoped Classical in
/-- Claim 5 and the end of the counting argument. The links form a connected set of edges of the
skeleton, and at most four vertices have a number of links other than two. -/
theorem exists_near_cycle :
    #{a | degA nb (Link nb own) a ≠ 2} + #{c | degC (Link nb own) c ≠ 2} ≤ 4 := by
  -- the parts inside a block and their blocks
  set I : Finset Q := univ.filter fun p => ∀ a, ¬ Cross nb own p a with hI
  choose e he using fun p => (H.exists_not_port p)
  have hblock : ∀ p ∈ I, ∀ f, own f = p → ¬ f.IsPort → f.block = (e p).block := fun p hp f hf _ =>
    H.inside_block (mem_filter.1 hp).2 (he p).1 hf
  set J : Finset C := univ.filter fun c => c ∉ I.image fun p => (e p).block with hJ
  have hIJ : #I + #J = n := by
    have h1 : #(I.image fun p => (e p).block) = #I := by
      refine card_image_of_injOn fun p hp q hq h => ?_
      exact H.block_unique (hblock p hp) fun f hf hf' => (hblock q hq f hf hf').trans h.symm
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset C))
      fun c => c ∈ I.image fun p => (e p).block
    rw [filter_mem_eq_inter, univ_inter, h1, card_univ, H.cardC] at h2
    exact h2
  -- the vertices of `A` at which no part has two edges
  set U : Finset A := univ.filter fun a => ∀ p, ¬ Cross nb own p a with hU
  let N : Q → ℕ := fun p => #{a | Cross nb own p a}
  have hN : ∑ p ∈ Iᶜ, N p + #U = n := by
    have h1 : ∑ p ∈ Iᶜ, N p = ∑ p, N p := by
      refine sum_subset (subset_univ _) fun p _ hp => ?_
      have hp : p ∈ I := by simpa using hp
      exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => (mem_filter.1 hp).2 a)
    have h2 : ∑ p, N p = ∑ a, #{p | Cross nb own p a} := by
      simp only [N, card_filter]
      exact sum_comm
    have h3 : ∀ a, #{p | Cross nb own p a} + (if a ∈ U then 1 else 0) = 1 := by
      intro a
      by_cases ha : a ∈ U
      · rw [ite_eq_left ha, card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ => (mem_filter.1 ha).2 p)]
      · have : ∃ p, Cross nb own p a := by simpa [hU] using ha
        obtain ⟨p, hp⟩ := this
        rw [ite_eq_right ha, add_zero, card_eq_one]
        refine ⟨p, ?_⟩
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hq => H.cross_unique hq hp, fun h => h ▸ hp⟩
    have h4 := sum_congr rfl fun a (_ : a ∈ (univ : Finset A)) => h3 a
    rw [sum_add_distrib, sum_const, card_univ, H.cardA, smul_eq_mul, mul_one, ← card_filter,
      filter_mem_eq_inter, univ_inter] at h4
    rw [h1, h2, h4]
  have hNpos : ∀ p ∈ Iᶜ, 1 ≤ N p := by
    intro p hp
    have : ∃ a, Cross nb own p a := by simpa [hI] using hp
    obtain ⟨a, ha⟩ := this
    exact card_pos.2 ⟨a, by simpa using ha⟩
  -- the balance of formula (3)
  have hbal : ∑ p ∈ Iᶜ, (N p - 1) + #U + #J = 1 := by
    have h1 : ∑ p ∈ Iᶜ, (N p - 1) + #Iᶜ = ∑ p ∈ Iᶜ, N p := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun p hp => Nat.sub_add_cancel (hNpos p hp)
    have h2 := card_add_card_compl I
    have := H.cardQ
    omega
  have hmem : ∀ {p a}, Cross nb own p a → p ∈ Iᶜ := by
    intro p a h
    simp only [hI, mem_compl, mem_filter, mem_univ, true_and, not_forall, not_not]
    exact ⟨a, h⟩
  -- vertices of `A` of degree one
  have hdegA1 : ∀ a, degA nb (Link nb own) a = 1 → ∃ p c, Cross nb own p a ∧
      ∀ c' k, nb c' k = a → Link nb own c' k → c' = c := by
    intro a ha
    obtain ⟨⟨c, k⟩, hck⟩ := card_eq_one.1 ha
    have h1 : (c, k) ∈ univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a ∧ Link nb own p.1 p.2 := by
      rw [hck]; exact mem_singleton_self _
    obtain ⟨h1, h2⟩ := (mem_filter.1 h1).2
    refine ⟨_, c, h1 ▸ h2.1, fun c' k' h3 h4 => ?_⟩
    have : (c', k') ∈ univ.filter fun p : C × Fin 3 =>
        nb p.1 p.2 = a ∧ Link nb own p.1 p.2 := mem_filter.2 ⟨mem_univ _, h3, h4⟩
    rw [hck, mem_singleton] at this
    exact (Prod.mk.inj this).1
  -- a crossing part in a single block `c` shows that `c` is in `J`
  have hinJ : ∀ {p a c}, Cross nb own p a → (∀ f, own f = p → ¬ f.IsPort → f.block = c) →
      c ∈ J := by
    intro p a c hp hc
    simp only [hJ, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
    rintro q hq rfl
    have := H.block_unique hc (hblock q hq)
    subst this
    exact (mem_filter.1 hq).2 a hp
  have hone : ∀ {p a}, Cross nb own p a → N p = 1 → ∀ a', Cross nb own p a' → a' = a := by
    intro p a ha h1 a' ha'
    exact card_le_one.1 h1.le a' (by simpa using ha') a (by simpa using ha)
  have hle : ∀ p ∈ Iᶜ, N p - 1 ≤ ∑ p ∈ Iᶜ, (N p - 1) := fun p hp =>
    single_le_sum (f := fun p => N p - 1) (fun _ _ => Nat.zero_le _) hp
  set γ := #{a | degA nb (Link nb own) a = 1} with hγ
  have hγU : #U = 1 → γ = 0 := by
    intro hU1
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ ha => ?_)
    obtain ⟨p, c, hp, hc⟩ := hdegA1 a ha
    have h1 := hle p (hmem hp)
    have h2 := hNpos p (hmem hp)
    have := card_pos.2 ⟨c, hinJ hp (H.single hp (hone hp (by omega)) hc)⟩
    omega
  have hγ1 : γ ≤ 1 := by
    refine card_le_one.2 fun a ha a' ha' => ?_
    obtain ⟨p, c, hp, hc⟩ := hdegA1 a (mem_filter.1 ha).2
    obtain ⟨p', c', hp', hc'⟩ := hdegA1 a' (mem_filter.1 ha').2
    by_contra hne
    have n1 := hNpos p (hmem hp)
    have n2 := hNpos p' (hmem hp')
    have l1 := hle p (hmem hp)
    have l2 := hle p' (hmem hp')
    by_cases hN1 : N p = 1
    · have s1 := H.single hp (hone hp hN1) hc
      have j1 := hinJ hp s1
      have := card_pos.2 ⟨c, j1⟩
      have s2 := H.single hp' (hone hp' (by omega)) hc'
      have j2 := hinJ hp' s2
      have hcc : c = c' := card_le_one.1 (by omega) c j1 c' j2
      subst hcc
      have hpp := H.block_unique s1 s2
      subst hpp
      exact hne (hone hp hN1 a' hp').symm
    · by_cases hN2 : N p' = 1
      · have := card_pos.2 ⟨c', hinJ hp' (H.single hp' (hone hp' hN2) hc')⟩
        omega
      · have hpp : p = p' := by
          by_contra hpp
          have := sum_le_sum_of_subset (f := fun p => N p - 1)
            (s := {p, p'}) (t := Iᶜ) (by
              intro q hq
              simp only [mem_insert, mem_singleton] at hq
              rcases hq with rfl | rfl
              exacts [hmem hp, hmem hp'])
          rw [sum_pair hpp] at this
          omega
        subst hpp
        have hcard : #{b | Cross nb own p b} = 2 := by
          change N p = 2
          omega
        have hset : ({a, a'} : Finset A) = univ.filter fun b => Cross nb own p b := by
          refine eq_of_subset_of_card_le ?_ (by rw [hcard, card_pair hne])
          intro b hb
          simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl <;> simpa
        have hall : ∀ b, Cross nb own p b → b = a ∨ b = a' := by
          intro b hb
          have : b ∈ ({a, a'} : Finset A) := by rw [hset]; simpa using hb
          simpa using this
        have := card_pos.2 ⟨c, hinJ hp (H.double hne hp hp' hall hc hc')⟩
        omega
  -- the degrees
  have hA3 : ∀ a, degA nb (Link nb own) a ≤ 3 := by
    intro a
    refine le_trans (card_le_card fun p hp => ?_) (H.cubic a).le
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.1
  have hA0 : ∀ a, degA nb (Link nb own) a = 0 → a ∈ U := by
    intro a ha
    by_contra hU'
    have : ∃ p, Cross nb own p a := by simpa [hU] using hU'
    obtain ⟨p, hp⟩ := this
    obtain ⟨c, k, h1, h2⟩ := H.exists_link_A hp
    have : (c, k) ∈ univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a ∧ Link nb own p.1 p.2 :=
      mem_filter.2 ⟨mem_univ _, h1, h2⟩
    rw [card_eq_zero.1 ha] at this
    exact notMem_empty _ this
  have hC0 : ∀ c, 1 ≤ degC (Link nb own) c := by
    intro c
    obtain ⟨k, hk⟩ := H.exists_link_C c
    exact card_pos.2 ⟨k, by simpa using hk⟩
  have hC3 : ∀ c, degC (Link nb own) c ≤ 3 := fun c => (card_le_univ _).trans (by simp)
  have hCJ : ∀ c, degC (Link nb own) c = 3 → c ∈ J := by
    intro c hc
    simp only [hJ, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
    rintro p hp rfl
    obtain ⟨k, hk⟩ := H.inside_degree (mem_filter.1 hp).2 (he p).1
    have : univ.filter (fun k => Link nb own (e p).block k) ⊆ univ.erase k := by
      intro k' hk'
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      exact hk (mem_filter.1 hk').2
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    unfold degC at hc
    omega
  -- double counting of the links
  have hdc : ∑ a, degA nb (Link nb own) a = ∑ c, degC (Link nb own) c := by
    have h1 : ∑ c, degC (Link nb own) c =
        #{p : C × Fin 3 | Link nb own p.1 p.2} := by
      simp only [degC, card_filter, Fintype.sum_prod_type]
    rw [h1, card_eq_sum_card_fiberwise (f := fun p : C × Fin 3 => nb p.1 p.2) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun a _ => ?_
    rw [degA, filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have hbadA : #{a | degA nb (Link nb own) a ≠ 2} + 2 * n ≤
      ∑ a, degA nb (Link nb own) a + 3 * #U + 2 * γ := by
    have h1 : ∀ a, (if degA nb (Link nb own) a ≠ 2 then 1 else 0) + 2 ≤
        degA nb (Link nb own) a + 3 * (if a ∈ U then 1 else 0) +
          2 * (if degA nb (Link nb own) a = 1 then 1 else 0) := by
      intro a
      have h1 := hA3 a
      have h2 := hA0 a
      by_cases h3 : a ∈ U
      · simp only [h3, ite_true]; split_ifs <;> omega
      · have : degA nb (Link nb own) a ≠ 0 := fun h => h3 (h2 h)
        simp only [h3, ite_false]; split_ifs <;> omega
    have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset A)) => h1 a
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ, H.cardA,
      smul_eq_mul] at h2
    rw [filter_mem_eq_inter, univ_inter] at h2
    omega
  have hbadC : #{c | degC (Link nb own) c ≠ 2} + ∑ c, degC (Link nb own) c ≤
      2 * n + 2 * #J := by
    have h1 : ∀ c, (if degC (Link nb own) c ≠ 2 then 1 else 0) + degC (Link nb own) c ≤
        2 + 2 * (if c ∈ J then 1 else 0) := by
      intro c
      have h1 := hC3 c
      have h2 := hC0 c
      by_cases h3 : c ∈ J
      · simp only [h3, ite_true]; split_ifs <;> omega
      · have : degC (Link nb own) c ≠ 3 := fun h => h3 (hCJ c h)
        simp only [h3, ite_false]; split_ifs <;> omega
    have h2 := sum_le_sum fun c (_ : c ∈ (univ : Finset C)) => h1 c
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ, H.cardC,
      smul_eq_mul] at h2
    rw [filter_mem_eq_inter, univ_inter] at h2
    omega
  have : #U ≤ 1 := by omega
  rcases Nat.lt_or_ge 0 #U with h | h
  · have := hγU (by omega)
    omega
  · omega

end Setup

end Argument

end ConnectedEdgePartitions
