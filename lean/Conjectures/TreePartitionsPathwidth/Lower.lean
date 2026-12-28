import Conjectures.TreePartitionsPathwidth.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

/-!
# The lower bound

The graph is a grid of `2 * p` rows and `n` blocks of `h` columns, with additional vertices, the hubs.
In every row the blocks are divided into pairs of consecutive blocks, and every pair has a hub that is
adjacent to all vertices of the pair in this row. In every second row the pairs are shifted by one
block. So the hubs of two consecutive rows never end at the same place. This replaces the expanders of
the written proof.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

section Side

variable {X : Type*} {T : SimpleGraph X}

/-- The component of `T - xy` that contains `y`. -/
def side (T : SimpleGraph X) (x y : X) : Set X := {v | (T.deleteEdges {s(x, y)}).Reachable y v}

lemma mem_side_self (x y : X) : y ∈ side T x y := SimpleGraph.Reachable.refl _

lemma side_closed {x y u v : X} (hu : u ∈ side T x y) (huv : T.Adj u v) (he : s(u, v) ≠ s(x, y)) :
    v ∈ side T x y :=
  SimpleGraph.Reachable.trans hu (SimpleGraph.Adj.reachable
    ((SimpleGraph.deleteEdges_adj).2 ⟨huv, by simpa using he⟩))

/-- Induction over the nodes of `side T x y`. -/
lemma side_induction {x y : X} {P : X → Prop} (h0 : P y)
    (hs : ∀ u v, u ∈ side T x y → P u → T.Adj u v → s(u, v) ≠ s(x, y) → P v) :
    ∀ v ∈ side T x y, P v := by
  intro v hv
  obtain ⟨w⟩ := hv
  have key : ∀ a b (w : (T.deleteEdges {s(x, y)}).Walk a b), a ∈ side T x y → P a → P b := by
    intro a b w
    induction w with
    | nil => exact fun _ h => h
    | cons h w ih =>
      intro h1 h2
      obtain ⟨h3, h4⟩ := (SimpleGraph.deleteEdges_adj).1 h
      exact ih (side_closed h1 h3 (by simpa using h4)) (hs _ _ h1 h2 h3 (by simpa using h4))
  exact key _ _ w (mem_side_self x y) h0

lemma notMem_side (hT : T.IsTree) {x y : X} (h : T.Adj x y) : x ∉ side T x y := fun hx =>
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic h) hx.symm

lemma side_edge (hT : T.IsTree) {x y u v : X} (h : T.Adj x y) (hu : u ∈ side T x y)
    (hv : v ∉ side T x y) (huv : T.Adj u v) : u = y ∧ v = x := by
  by_contra hc
  refine hv (side_closed hu huv fun he => ?_)
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | h1
  · subst h1; exact notMem_side hT h hu
  · exact hc h1

lemma exists_side_mem (hT : T.IsTree) {y v : X} (hv : v ≠ y) : ∃ z, T.Adj y z ∧ v ∈ side T y z := by
  obtain ⟨w⟩ := hT.connected.preconnected y v
  have key : ∀ a b (w : T.Walk a b), (a = y ∨ ∃ z, T.Adj y z ∧ a ∈ side T y z) →
      (b = y ∨ ∃ z, T.Adj y z ∧ b ∈ side T y z) := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h w ih =>
      rename_i a b c
      intro h1
      refine ih ?_
      by_cases hb : b = y
      · exact Or.inl hb
      refine Or.inr ?_
      rcases h1 with rfl | ⟨z, hz, h1⟩
      · exact ⟨b, h, mem_side_self _ _⟩
      · refine ⟨z, hz, ?_⟩
        by_contra hc
        exact hb (side_edge hT hz h1 hc h).2
  exact (key _ _ w (Or.inl rfl)).resolve_left hv

lemma side_disjoint (hT : T.IsTree) {x y v : X} (h : T.Adj x y) (h1 : v ∈ side T x y) :
    v ∉ side T y x := by
  intro h2
  refine notMem_side hT h (SimpleGraph.Reachable.trans h1 ?_)
  have : side T y x = {v | (T.deleteEdges {s(x, y)}).Reachable x v} := by
    rw [side, Sym2.eq_swap]
  rw [this] at h2
  exact SimpleGraph.Reachable.symm h2

lemma side_subset (hT : T.IsTree) {x y z : X} (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : z ≠ x) :
    side T y z ⊆ side T x y := by
  refine side_induction ?_ ?_
  · refine side_closed (mem_side_self x y) hyz fun he => ?_
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hxy.ne h1.symm
    · exact hxz h1
  · intro u v hu hu' huv _
    by_contra hc
    have := (side_edge hT hxy hu' hc huv).1
    subst this
    exact notMem_side hT hyz hu

/-- A node such that every component of the rest of the tree has at most half of the weight. -/
lemma exists_centroid [Fintype X] (hT : T.IsTree) {ι : Type*} [Fintype ι] (φ : ι → X) :
    ∃ y, ∀ z, T.Adj y z → 2 * (univ.filter fun i => φ i ∈ side T y z).card ≤ Fintype.card ι := by
  let Heavy : X × X → Prop := fun e => T.Adj e.1 e.2 ∧
    Fintype.card ι < 2 * (univ.filter fun i => φ i ∈ side T e.1 e.2).card
  rcases (univ.filter Heavy).eq_empty_or_nonempty with he | hne
  · obtain ⟨y⟩ := hT.connected.nonempty
    refine ⟨y, fun z hz => ?_⟩
    by_contra hc
    exact filter_eq_empty_iff.1 he (mem_univ (y, z)) ⟨hz, by simpa using hc⟩
  · obtain ⟨⟨x, y⟩, hxy, hmin⟩ := exists_min_image _
      (fun e : X × X => (univ.filter fun v => v ∈ side T e.1 e.2).card) hne
    obtain ⟨hxy, hh⟩ := (mem_filter.1 hxy).2
    simp only at hxy hh
    refine ⟨y, fun z hz => ?_⟩
    by_contra hc
    by_cases hzx : z = x
    · subst hzx
      have hd : Disjoint (univ.filter fun i => φ i ∈ side T z y)
          (univ.filter fun i => φ i ∈ side T y z) := by
        rw [disjoint_filter]
        exact fun i _ h1 => side_disjoint hT hxy h1
      have h1 := card_union_of_disjoint hd
      have h2 := card_le_univ ((univ.filter fun i => φ i ∈ side T z y) ∪
          (univ.filter fun i => φ i ∈ side T y z))
      omega
    · have h1 := hmin (y, z) (mem_filter.2 ⟨mem_univ _, hz, by simpa using hc⟩)
      refine absurd h1 (not_le.2 (card_lt_card ?_))
      rw [ssubset_iff_of_subset fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact side_subset hT hxy hz hzx hv]
      exact ⟨y, by simp [mem_side_self], by simpa using notMem_side hT hz⟩

end Side

section Grid

variable (p n h : ℕ)

/-- The vertices: a grid with `2 * p` rows and `n` blocks of `h` columns, and hubs. -/
abbrev HubVertex : Type := (Fin (2 * p) × Fin n × Fin h) ⊕ (Fin (2 * p) × Fin (n + 1))

/-- Vertices in consecutive rows of a column are adjacent. In the row `r`, all vertices of the block
`t` are adjacent to the hub with the number `(t + r % 2) / 2`. -/
def hubGraph : SimpleGraph (HubVertex p n h) where
  Adj
    | .inl a, .inl b => a.2 = b.2 ∧ ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1)
    | .inl a, .inr b => a.1 = b.1 ∧ (b.2 : ℕ) = (a.2.1 + a.1 % 2) / 2
    | .inr b, .inl a => a.1 = b.1 ∧ (b.2 : ℕ) = (a.2.1 + a.1 % 2) / 2
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | a) (b | b) hab
    · exact ⟨hab.1.symm, hab.2.symm⟩
    · exact hab
    · exact hab
    · exact hab⟩
  loopless := ⟨by
    rintro (a | a) hab
    · have := hab.2; omega
    · exact hab⟩

variable {p n h}

lemma adj_grid {a b : Fin (2 * p) × Fin n × Fin h} : (hubGraph p n h).Adj (.inl a) (.inl b) ↔
    a.2 = b.2 ∧ ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1) := Iff.rfl

lemma adj_hub {a : Fin (2 * p) × Fin n × Fin h} {b : Fin (2 * p) × Fin (n + 1)} :
    (hubGraph p n h).Adj (.inl a) (.inr b) ↔ a.1 = b.1 ∧ (b.2 : ℕ) = (a.2.1 + a.1 % 2) / 2 := Iff.rfl

lemma not_adj_hubs {a b : Fin (2 * p) × Fin (n + 1)} :
    ¬ (hubGraph p n h).Adj (.inr a) (.inr b) := id

lemma hubGraph_degree {d : ℕ} (hd : 3 ≤ d) (hh : 2 * h ≤ d) (v : HubVertex p n h) :
    (univ.filter fun u => (hubGraph p n h).Adj v u).card ≤ d := by
  rcases v with ⟨r, t, s⟩ | ⟨r, i⟩
  · refine le_trans ?_ hd
    rw [← card_range 3]
    refine card_le_card_of_injOn (fun u => match u with
      | .inl b => if (b.1 : ℕ) = r + 1 then 0 else 1
      | .inr _ => 2) ?_ ?_
    · rintro (b | b) _
      · simp only; split_ifs <;> simp
      · simp
    · rintro (⟨r₁, b₁⟩ | ⟨r₁, i₁⟩) h1 (⟨r₂, b₂⟩ | ⟨r₂, i₂⟩) h2 h3
      all_goals
        replace h1 := (mem_filter.1 (mem_coe.1 h1)).2
        replace h2 := (mem_filter.1 (mem_coe.1 h2)).2
      · obtain ⟨h1, h1'⟩ := adj_grid.1 h1
        obtain ⟨h2, h2'⟩ := adj_grid.1 h2
        simp only at h1 h2 h1' h2' h3
        subst h1; subst h2
        have : r₁ = r₂ := by
          apply Fin.ext
          split_ifs at h3 <;> omega
        rw [this]
      · exact absurd h3 (by simp only; split_ifs <;> decide)
      · exact absurd h3 (by simp only; split_ifs <;> decide)
      · obtain ⟨h1, h1'⟩ := adj_hub.1 h1
        obtain ⟨h2, h2'⟩ := adj_hub.1 h2
        simp only at h1 h2 h1' h2'
        subst h1; subst h2
        rw [Fin.ext (h1'.trans h2'.symm)]
  · refine le_trans ?_ hh
    have : 2 * h = (range 2 ×ˢ range h).card := by simp
    rw [this]
    refine card_le_card_of_injOn (fun u => match u with
      | .inl b => (((b.2.1 : ℕ) + r % 2) % 2, (b.2.2 : ℕ))
      | .inr _ => (0, 0)) ?_ ?_
    · rintro (b | b) h1
      · simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨Nat.mod_lt _ (by norm_num), b.2.2.2⟩
      · exact absurd (mem_filter.1 (mem_coe.1 h1)).2 not_adj_hubs
    · rintro (⟨r₁, t₁, s₁⟩ | b₁) h1 (⟨r₂, t₂, s₂⟩ | b₂) h2 h3
      all_goals
        replace h1 := (mem_filter.1 (mem_coe.1 h1)).2
        replace h2 := (mem_filter.1 (mem_coe.1 h2)).2
      · obtain ⟨h1, h1'⟩ := adj_hub.1 h1.symm
        obtain ⟨h2, h2'⟩ := adj_hub.1 h2.symm
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' h3
        subst h1; subst h2
        have h4 : t₁ = t₂ := Fin.ext (by omega)
        rw [h4, Fin.ext h3.2]
      · exact absurd h2 not_adj_hubs
      · exact absurd h1 not_adj_hubs
      · exact absurd h1 not_adj_hubs

lemma hubGraph_pathwidthLE {k : ℕ} (hh : 0 < h) (hk : 4 * p ≤ k + 1) :
    PathwidthLE (hubGraph p n h) k := by
  -- the block `t` consists of the positions from `t * h` to `t * h + h - 1`
  have hdiv : ∀ (t : ℕ) (s : Fin h), (t * h + s) / h = t := fun t s => by
    rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt s.2, add_zero]
  let lo : HubVertex p n h → ℕ := fun v => match v with
    | .inl a => a.2.1 * h + a.2.2
    | .inr b => (2 * b.2 - b.1 % 2) * h
  let hi : HubVertex p n h → ℕ := fun v => match v with
    | .inl a => a.2.1 * h + a.2.2
    | .inr b => (2 * b.2 + 1 - b.1 % 2) * h + (h - 1)
  have hub : ∀ (r : Fin (2 * p)) (i : Fin (n + 1)) (j : ℕ), lo (.inr (r, i)) ≤ j → j ≤ hi (.inr (r, i)) →
      (i : ℕ) = (j / h + r % 2) / 2 := by
    intro r i j h1 h2
    have h3 : 2 * (i : ℕ) - r % 2 ≤ j / h := (Nat.le_div_iff_mul_le hh).2 h1
    have h4 : j / h < 2 * (i : ℕ) + 1 - r % 2 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hh, Nat.succ_mul]
      simp only [hi] at h2
      omega
    omega
  have hub' : ∀ (r : Fin (2 * p)) (i : Fin (n + 1)) (t : ℕ) (s : Fin h),
      (i : ℕ) = (t + r % 2) / 2 → lo (.inr (r, i)) ≤ t * h + s ∧ t * h + s ≤ hi (.inr (r, i)) := by
    intro r i t s h1
    have h2 := Nat.mul_le_mul_right h (by omega : 2 * (i : ℕ) - r % 2 ≤ t)
    have h3 := Nat.mul_le_mul_right h (by omega : t ≤ 2 * (i : ℕ) + 1 - r % 2)
    have h4 := s.2
    simp only [lo, hi]
    omega
  refine pathwidthLE_of_intervals lo hi ?_ ?_ ?_
  · rintro (a | b)
    · exact le_rfl
    · have := Nat.mul_le_mul_right h (by omega : 2 * (b.2 : ℕ) - b.1 % 2 ≤ 2 * b.2 + 1 - b.1 % 2)
      simp only [lo, hi]
      omega
  · rintro (a | a) (b | b) hab
    · have := (adj_grid.1 hab).1
      simp only [lo, hi, this, le_refl]
    · obtain ⟨h1, h2⟩ := adj_hub.1 hab
      rw [h1] at h2
      exact (hub' b.1 b.2 a.2.1 a.2.2 h2).2
    · obtain ⟨h1, h2⟩ := adj_hub.1 hab.symm
      rw [h1] at h2
      exact (hub' a.1 a.2 b.2.1 b.2.2 h2).1
    · exact absurd hab not_adj_hubs
  · intro j
    refine le_trans ?_ hk
    have : 4 * p = (range (2 * p) ×ˢ range 2).card := by simp; ring
    rw [this]
    refine card_le_card_of_injOn (fun u => match u with
      | .inl a => ((a.1 : ℕ), 0)
      | .inr b => ((b.1 : ℕ), 1)) ?_ ?_
    · rintro (a | b) _
      · simp
      · simp
    · rintro (⟨r₁, t₁, s₁⟩ | ⟨r₁, i₁⟩) h1 (⟨r₂, t₂, s₂⟩ | ⟨r₂, i₂⟩) h2 h3
      all_goals
        replace h1 := (mem_filter.1 (mem_coe.1 h1)).2
        replace h2 := (mem_filter.1 (mem_coe.1 h2)).2
        simp only [Prod.mk.injEq, and_true, zero_ne_one, one_ne_zero, and_false] at h3
      · simp only [lo, hi] at h1 h2
        have h4 : (t₁ : ℕ) * h + s₁ = t₂ * h + s₂ := by omega
        have h5 := congrArg (· / h) h4
        simp only [hdiv] at h5
        rw [h5] at h4
        rw [Fin.ext h3, Fin.ext h5, Fin.ext (Nat.add_left_cancel h4)]
      · have h4 := hub r₁ i₁ j h1.1 h1.2
        have h5 := hub r₂ i₂ j h2.1 h2.2
        rw [Fin.ext h3] at h4 ⊢
        rw [Fin.ext (h4.trans h5.symm)]

/-- **Proposition 9** in the version for this graph: if there are more than `2 * W` blocks, then a
tree-partition of width `W` satisfies `p * h ≤ 4 * W`. -/
lemma hubGraph_width {X : Type*} [Fintype X] {T : SimpleGraph X} {f : HubVertex p n h → X} {W : ℕ}
    (hf : IsTreePartition (hubGraph p n h) T f) (hW : WidthLE f W) (hh : 0 < h) (hp : 0 < p)
    (hn : 2 * W < n) : p * h ≤ 4 * W := by
  have hT := hf.isTree
  -- the hub of the block `t` in the row `r`
  let hub : Fin (2 * p) → Fin n → Fin (2 * p) × Fin (n + 1) := fun r t =>
    (r, ⟨((t : ℕ) + r % 2) / 2, by omega⟩)
  have hadj : ∀ r t s, (hubGraph p n h).Adj (.inl (r, t, s)) (.inr (hub r t)) := fun r t s =>
    adj_hub.2 ⟨rfl, rfl⟩
  obtain ⟨y, hy⟩ := exists_centroid hT
    (fun i : Fin (2 * p) × Fin n × Fin h => f (.inr (hub i.1 i.2.1)))
  -- a block that is not met by the bag of `y`
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin n, ∀ r, f (.inr (hub r t₀)) ≠ y ∧ ∀ s, f (.inl (r, t₀, s)) ≠ y := by
    by_contra hc
    push Not at hc
    let K : HubVertex p n h → Finset (Fin n) := fun v => univ.filter fun t =>
      ∃ r, v = .inr (hub r t) ∨ ∃ s, v = .inl (r, t, s)
    have hK : ∀ v, (K v).card ≤ 2 := by
      rintro (⟨r, t, s⟩ | ⟨r, i⟩)
      · refine (card_le_card (t := {t}) fun t' ht' => ?_).trans (by simp)
        obtain ⟨r', h1 | ⟨s', h1⟩⟩ := (mem_filter.1 ht').2
        · simp at h1
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
          rw [mem_singleton]; exact h1.2.1.symm
      · refine (card_le_card_of_injOn (t := range 2) (fun t : Fin n => ((t : ℕ) + r % 2) % 2)
          (fun t _ => by simpa using Nat.mod_lt _ two_pos) ?_).trans
            (card_range 2).le
        intro t₁ h1 t₂ h2 h3
        obtain ⟨r₁, h1 | ⟨s', h1⟩⟩ := (mem_filter.1 (mem_coe.1 h1)).2
        · obtain ⟨r₂, h2 | ⟨s', h2⟩⟩ := (mem_filter.1 (mem_coe.1 h2)).2
          · simp only [hub, Sum.inr.injEq, Prod.mk.injEq] at h1 h2 h3
            obtain ⟨rfl, rfl⟩ := h1
            obtain ⟨rfl, h2⟩ := h2
            have := Fin.mk.inj h2
            exact Fin.ext (by omega)
          · simp at h2
        · simp at h1
    have hall : (univ : Finset (Fin n)) ⊆ (univ.filter fun v => f v = y).biUnion K := by
      intro t _
      obtain ⟨r, h1⟩ := hc t
      rw [mem_biUnion]
      by_cases h2 : f (.inr (hub r t)) = y
      · exact ⟨_, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, r, Or.inl rfl⟩⟩
      · obtain ⟨s, h3⟩ := h1 h2
        exact ⟨_, mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, r, Or.inr ⟨s, rfl⟩⟩⟩
    have h1 := (card_le_card hall).trans (card_biUnion_le_card_mul _ _ 2 fun v _ => hK v)
    have h2 := hW y
    rw [card_univ, Fintype.card_fin] at h1
    omega
  let s₀ : Fin h := ⟨0, hh⟩
  obtain ⟨z, hz, hz₀⟩ := exists_side_mem hT ((ht₀ ⟨0, by omega⟩).2 s₀)
  let C : HubVertex p n h → Prop := fun v => f v ∈ side T y z
  let P : HubVertex p n h → Prop := fun v => f v = y ∨ f v = z
  have hcut : ∀ u v, (hubGraph p n h).Adj u v → C u → ¬ C v → P u ∧ P v := by
    intro u v huv hu hv
    rcases hf.edge u v huv with h1 | h1
    · exact absurd (by simpa only [C, h1] using hu) hv
    · obtain ⟨h2, h3⟩ := side_edge hT hz hu hv h1
      exact ⟨Or.inr h2, Or.inl h3⟩
  have hstay : ∀ u v, (hubGraph p n h).Adj u v → C u → f v ≠ y → C v := by
    intro u v huv hu hv
    by_contra hc
    rcases hf.edge u v huv with h1 | h1
    · exact hc (by simpa only [C, h1] using hu)
    · exact hv (side_edge hT hz hu hc h1).2
  have hPcard : (univ.filter P).card ≤ 2 * W := by
    have h1 : univ.filter P ⊆ (univ.filter fun v => f v = y) ∪ univ.filter fun v => f v = z := by
      intro v hv
      simpa [P] using hv
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := hW y
    have h4 := hW z
    omega
  -- the block `t₀` is contained in `C`
  have hblock : ∀ (r : ℕ) (hr : r < 2 * p), C (.inl (⟨r, hr⟩, t₀, s₀)) := by
    intro r
    induction r with
    | zero => exact fun _ => hz₀
    | succ r ih =>
      intro hr
      exact hstay (.inl (⟨r, by omega⟩, t₀, s₀)) _ (adj_grid.2 ⟨rfl, Or.inl rfl⟩) (ih (by omega)) ((ht₀ _).2 _)
  have hhub : ∀ r, C (.inr (hub r t₀)) := fun r =>
    hstay _ _ (hadj r t₀ s₀) (hblock r r.2) (ht₀ r).1
  let row : Fin p → Fin 2 → Fin (2 * p) := fun i δ => ⟨2 * i + δ, by omega⟩
  let g : Fin p → Finset (Fin (2 * p) × Fin n × Fin h) := fun i =>
    univ.filter fun a => (a.1 : ℕ) / 2 = i ∧ P (.inl a)
  -- a pair of rows with few vertices in the two bags has all its hubs in `C`
  have hfull : ∀ i, (g i).card < h → ∀ δ t, C (.inr (hub (row i δ) t)) := by
    intro i hi
    have hiff : ∀ t, C (.inr (hub (row i 0) t)) ↔ C (.inr (hub (row i 1) t)) := by
      intro t
      by_contra hc
      have hs : ∀ s, P (.inl (row i 0, t, s)) ∨ P (.inl (row i 1, t, s)) := by
        intro s
        by_contra hc'
        push Not at hc'
        obtain ⟨h0, h1⟩ := hc'
        have e1 := hadj (row i 0) t s
        have e2 := hadj (row i 1) t s
        have e3 : (hubGraph p n h).Adj (.inl (row i 0, t, s)) (.inl (row i 1, t, s)) :=
          adj_grid.2 ⟨rfl, Or.inl (by simp [row])⟩
        have key : ∀ u v, (hubGraph p n h).Adj u v → ¬ P u → (C u ↔ C v) := by
          intro u v huv hu
          constructor
          · intro h3; by_contra h4; exact hu (hcut u v huv h3 h4).1
          · intro h3; by_contra h4; exact hu (hcut v u huv.symm h3 h4).2
        exact hc (((key _ _ e1 h0).symm.trans (key _ _ e3 h0)).trans (key _ _ e2 h1))
      choose δ hδ using fun s => show ∃ δ : Fin 2, P (.inl (row i δ, t, s)) from
        (hs s).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
      refine absurd hi (not_lt.2 ?_)
      have h1 := card_le_card_of_injOn (s := (univ : Finset (Fin h))) (t := g i)
        (fun s => (row i (δ s), t, s)) (fun s _ => by
          have := (δ s).2
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, hδ s⟩)
          simp only [row]
          omega) (fun s _ s' _ h2 => by simpa using congrArg (fun a => a.2.2) h2)
      simpa using h1
    have hstep : ∀ t (ht : t + 1 < n), C (.inr (hub (row i 0) ⟨t, by omega⟩)) ↔
        C (.inr (hub (row i 0) ⟨t + 1, ht⟩)) := by
      intro t ht
      rcases Nat.mod_two_eq_zero_or_one t with h1 | h1
      · have : hub (row i 0) ⟨t, by omega⟩ = hub (row i 0) ⟨t + 1, ht⟩ := by
          simp only [hub, row, Prod.mk.injEq, true_and, Fin.mk.injEq, Fin.val_zero]
          omega
        rw [this]
      · have : hub (row i 1) ⟨t, by omega⟩ = hub (row i 1) ⟨t + 1, ht⟩ := by
          simp only [hub, row, Prod.mk.injEq, true_and, Fin.mk.injEq, Fin.val_one]
          omega
        rw [hiff, this, ← hiff]
    have h0 : ∀ t (ht : t < n), C (.inr (hub (row i 0) ⟨t, ht⟩)) ↔
        C (.inr (hub (row i 0) ⟨0, by omega⟩)) := by
      intro t
      induction t with
      | zero => exact fun _ => Iff.rfl
      | succ t ih => exact fun ht => (hstep t ht).symm.trans (ih (by omega))
    have hall : ∀ t : Fin n, C (.inr (hub (row i 0) t)) := fun t =>
      (h0 t t.2).2 ((h0 t₀ t₀.2).1 (hhub _))
    intro δ t
    fin_cases δ
    · exact hall t
    · exact (hiff t).1 (hall t)
  let F := univ.filter fun i => (g i).card < h
  have hF : 2 * F.card ≤ p := by
    have h1 : (F ×ˢ (univ : Finset (Fin 2 × Fin n × Fin h))).card ≤
        (univ.filter fun i : Fin (2 * p) × Fin n × Fin h => f (.inr (hub i.1 i.2.1)) ∈ side T y z).card := by
      refine card_le_card_of_injOn (fun a => (row a.1 a.2.1, a.2.2)) ?_ ?_
      · rintro ⟨i, δ, t, s⟩ ha
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _,
          hfull i (mem_filter.1 (mem_product.1 (mem_coe.1 ha)).1).2 δ t⟩)
      · rintro ⟨i, δ, a⟩ _ ⟨i', δ', a'⟩ _ h2
        simp only [row, Prod.mk.injEq, Fin.mk.injEq] at h2
        obtain ⟨h2, rfl⟩ := h2
        rw [show i = i' from Fin.ext (by omega), show δ = δ' from Fin.ext (by omega)]
    have h2 := hy z hz
    simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2
    have h3 : 0 < n * h := Nat.mul_pos (by omega) hh
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos two_pos h3)
    calc 2 * F.card * (2 * (n * h)) = 2 * (F.card * (2 * (n * h))) := by ring
      _ ≤ 2 * p * (n * h) := (Nat.mul_le_mul_left 2 h1).trans h2
      _ = p * (2 * (n * h)) := by ring
  have hG : (univ \ F).card * h ≤ 2 * W := by
    refine le_trans ?_ hPcard
    have h1 : (univ \ F).card * h ≤ ∑ i ∈ univ \ F, (g i).card := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun i hi => ?_
      simpa [F] using hi
    refine h1.trans ?_
    rw [← card_biUnion]
    · refine card_le_card_of_injOn (fun a => .inl a) ?_ (fun _ _ _ _ h2 => Sum.inl_injective h2)
      intro a ha
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 (mem_coe.1 ha)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.2⟩)
    · intro i _ j _ hij
      refine disjoint_left.2 ?_
      intro a h2 h3
      exact hij (Fin.ext ((mem_filter.1 h2).2.1.symm.trans (mem_filter.1 h3).2.1))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hG
  have h5 : p ≤ 2 * (p - F.card) := by omega
  calc p * h ≤ 2 * (p - F.card) * h := Nat.mul_le_mul_right _ h5
    _ = 2 * ((p - F.card) * h) := by ring
    _ ≤ 4 * W := by omega

end Grid

/-- The lower bound with the constant `1 / 96`. -/
lemma lower_aux {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), PathwidthLE G k ∧
      (∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) ∧
      ∀ (X : Type) [Fintype X] (T : SimpleGraph X) (f : Fin n → X) (W : ℕ),
        IsTreePartition G T f → WidthLE f W → k * d ≤ 96 * W := by
  let p := (k + 1) / 4
  let h := d / 2
  have hp : 0 < p := by omega
  have hh : 0 < h := by omega
  let e := Fintype.equivFin (HubVertex p (p * h) h)
  refine ⟨_, (hubGraph p (p * h) h).comap e.symm, ?_, ?_, ?_⟩
  · exact (hubGraph_pathwidthLE hh (by omega)).of_injective e.symm e.symm.injective fun _ _ h => h
  · intro v
    refine le_trans (card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn)
      (hubGraph_degree hd (by omega) (e.symm v))
    intro u hu
    simpa using hu
  · intro X _ T f W hf hW
    have hf' : IsTreePartition (hubGraph p (p * h) h) T (fun v => f (e v)) :=
      ⟨hf.isTree, fun u v huv => hf.edge _ _ (by simpa using huv)⟩
    have hW' : WidthLE (fun v => f (e v)) W := fun x => by
      refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) (hW x)
      intro u hu
      simpa using hu
    have h1 : p * h ≤ 4 * W := by
      by_contra hc
      exact hc (hubGraph_width hf' hW' hh hp (by omega))
    have h2 : k ≤ 8 * p := by omega
    have h3 : d ≤ 3 * h := by omega
    calc k * d ≤ 8 * p * (3 * h) := Nat.mul_le_mul h2 h3
      _ = 24 * (p * h) := by ring
      _ ≤ 96 * W := by omega

end TreePartitionsPathwidth
