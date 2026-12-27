import GPTwinDefs
import GPAnticomplete

/-!
# Detours and stopping points for a clique between two attachment vertices

In a spanning path with the clique between p and q, a crossing edge
from a at or before p to b at or after q lets us traverse the interval
from a to b with the clique omitted. Both old segments run backwards.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

/-- The detour begins at p and ends at q. The omitted vertices are X and
the two outer segments strictly beyond the endpoints of the crossing edge. -/
theorem ear_detour {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {p q a b : V} {X : Finset V} (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r)
    (pq : r p < r q) (block : ∀ y, y ∈ X ↔ r p < r y ∧ r y < r q)
    (ap : r a ≤ r p) (qb : r q ≤ r b)
    (edge : U a b) :
    let A := (univ \ X) \ (front r (r a) ∪ front (reverseRank r) (reverseRank r b))
    ∃ s, PathOrder U A s ∧ s p = 0 ∧ s q + 1 = A.card := by
  intro A
  let s (y : V) := if r y ≤ r p then r p - r y else r p + 1 - r a + (r b - r y)
  have bound (y : V) : r y < Fintype.card V := by simpa using ord.lt y (mem_univ _)
  have inside (y : V) : y ∈ A ↔ r a ≤ r y ∧ r y ≤ r b ∧ (r y ≤ r p ∨ r q ≤ r y) := by
    simp only [A, mem_sdiff, mem_univ, true_and, mem_union, mem_front, block, reverseRank]
    have := bound y
    have := bound b
    omega
  have lt (y : V) (hy : y ∈ A) : s y < r p + 1 - r a + (r b + 1 - r q) := by
    have := (inside y).mp hy
    unfold s
    split <;> omega
  have onto (i : ℕ) (hi : i < r p + 1 - r a + (r b + 1 - r q)) : ∃ y ∈ A, s y = i := by
    have := bound b
    by_cases first : i ≤ r p - r a
    · obtain ⟨y, _, ry⟩ := ord.onto (r p - i) (by rw [card_univ]; omega)
      exact ⟨y, (inside y).mpr (by omega), by unfold s; split <;> omega⟩
    obtain ⟨y, _, ry⟩ := ord.onto (r b - (i - (r p + 1 - r a))) (by rw [card_univ]; omega)
    exact ⟨y, (inside y).mpr (by omega), by unfold s; split <;> omega⟩
  have inj (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) (eq : s u = s v) : u = v := by
    have := (inside u).mp hu
    have := (inside v).mp hv
    apply ord.inj u (mem_univ _) v (mem_univ _)
    unfold s at eq
    split_ifs at eq <;> omega
  have size : A.card = r p + 1 - r a + (r b + 1 - r q) :=
    (card_bij (s := A) (t := range (r p + 1 - r a + (r b + 1 - r q))) (fun y _ => s y)
      (fun y hy => mem_range.mpr (lt y hy)) inj
      (fun i hi => let ⟨y, hy, eq⟩ := onto i (mem_range.mp hi); ⟨y, hy, eq⟩)).trans (card_range _)
  refine ⟨s, ⟨by rwa [size], by rwa [size], inj, ?_⟩, by simp [s], ?_⟩
  · intro u hu v hv step
    by_cases old : r v + 1 = r u
    · exact (sym _ _).mpr (ord.next v (mem_univ _) u (mem_univ _) old)
    have := (inside u).mp hu
    have := (inside v).mp hv
    have jump : r u = r a ∧ r v = r b := by
      unfold s at step
      split_ifs at step <;> omega
    rw [ord.inj u (mem_univ _) a (mem_univ _) jump.1,
      ord.inj v (mem_univ _) b (mem_univ _) jump.2]
    exact edge
  rw [size]
  unfold s
  split <;> omega

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {P X : Finset V} {x y p q : V} {t : ℕ} {s : V → ℕ}

/-- Deleting both attachment vertices costs at most two. The edge xy
is anticomplete to what remains, recovering both units of capacity. -/
private theorem first_cap (m : MissingDegree U t) (ear : Ear U X p q)
    (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y) (high : t ≤ cap U (univ \ X)) :
    t ≤ cap U (insert x (insert y ((univ \ X) \ {p}))) := by
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  let W := univ \ X
  let B := W \ {p,q}
  have sub : ({x,y} : Finset V) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  have apart : Disjoint ({x,y} : Finset V) B :=
    disjoint_left.mpr fun _ hz hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (sub hz)
  have sep (z) (hz : z ∈ ({x,y} : Finset V)) (b) (hb : b ∈ B) : ¬ U z b := by
    obtain ⟨win,out⟩ := mem_sdiff.mp hb
    rw [ear.adj z (sub hz) b]
    simp only [mem_insert, mem_singleton] at out
    exact fun h => out (h.resolve_left fun h' => (mem_sdiff.mp win).2 h'.1)
  have bound := cap_growth U D o B W sdiff_subset
  have dif : W \ B ⊆ {p,q} := by
    intro z hz
    obtain ⟨hw,out⟩ := mem_sdiff.mp hz
    exact by_contra fun h => out (mem_sdiff.mpr ⟨hw,h⟩)
  have two := (card_le_card dif).trans card_le_two
  have full := anticomplete_cap m.sym o apart sep
  rw [clique_cap m.sym m.loopless (fun a ha b hb => ear.cl a (sub ha) b (sub hb)),
    card_pair xy] at full
  have inc : ({x,y} : Finset V) ∪ B ⊆ insert x (insert y ((univ \ X) \ {p})) := by
    rw [insert_union, singleton_union]
    exact insert_subset_insert _ (insert_subset_insert _
      (sdiff_subset_sdiff (Subset.refl W) (singleton_subset_iff.mpr (mem_insert_self _ _))))
  obtain ⟨S, F, incl, of', tr, size⟩ := cap_attained U D o ({x,y} ∪ B)
  have := trans_bound of' (incl.trans inc) tr
  change t ≤ cap U W at high
  omega

/-- The first nonempty prefix with capacity at most t leaves exactly t,
since removing a single vertex can cost at most one. -/
theorem ear_prefix_cap (m : MissingDegree U t) (ear : Ear U X p q)
    (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y) (high : t ≤ cap U (univ \ X))
    (ord : PathOrder U P s) (hp : p ∈ P) (first : s p = 0)
    (endcap : cap U (insert x (insert y ((univ \ X) \ P))) ≤ t) :
    ∃ k, 0 < k ∧ k ≤ P.card ∧
      cap U (insert x (insert y ((univ \ X) \ before P s k))) = t := by
  classical
  let H := fun k => insert x (insert y ((univ \ X) \ before P s k))
  have finish : before P s P.card = P :=
    filter_eq_self.mpr fun v hv => ord.lt v hv
  have ex : ∃ j, 0 < j ∧ cap U (H j) ≤ t :=
    ⟨P.card, card_pos.mpr ⟨p,hp⟩, by simpa only [H, finish] using endcap⟩
  obtain ⟨pos, low⟩ := Nat.find_spec ex
  have le : Nat.find ex ≤ P.card := Nat.find_min' ex
    ⟨card_pos.mpr ⟨p,hp⟩, by simpa only [H, finish] using endcap⟩
  refine ⟨Nat.find ex, pos, le, le_antisymm low ?_⟩
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change t ≤ cap U (H (Nat.find ex))
  rw [eq, Nat.succ_eq_add_one] at le low ⊢
  by_cases zero : j = 0
  · have one : before P s 1 = {p} := by
      ext v
      simp only [before, mem_filter, mem_singleton]
      exact ⟨fun h => ord.inj v h.1 p hp (by have := h.2; omega),
        fun e => by subst v; exact ⟨hp, first.trans_lt Nat.one_pos⟩⟩
    simpa only [H, zero, Nat.zero_add, one] using first_cap m ear hx hy xy high
  have prev : t < cap U (H j) :=
    lt_of_not_ge fun h => Nat.find_min ex (show j < Nat.find ex by omega)
      ⟨Nat.pos_of_ne_zero zero, h⟩
  obtain ⟨v, hv, sv⟩ := ord.onto j le
  have sub : H (j+1) ⊆ H j := by
    apply insert_subset_insert
    apply insert_subset_insert
    apply sdiff_subset_sdiff (Subset.refl _)
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, Nat.lt_succ_of_lt (mem_filter.mp h).2⟩
  have dif : H j \ H (j+1) ⊆ {v} := by
    intro w hw
    obtain ⟨inside,out⟩ := mem_sdiff.mp hw
    simp only [H, mem_insert, mem_sdiff, mem_filter, before] at inside out
    rcases inside with wx | wy | ⟨wout, prev⟩
    · exact (out (.inl wx)).elim
    · exact (out (.inr (.inl wy))).elim
    have e : w ∈ P ∧ s w < j+1 :=
      by_contra fun h => out (.inr (.inr ⟨wout,h⟩))
    have lower : j ≤ s w := le_of_not_gt fun h => prev ⟨e.1,h⟩
    exact mem_singleton.mpr (ord.inj _ e.1 _ hv (by have := e.2; omega))
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have := cap_growth U D o _ _ sub
  have := (card_le_card dif).trans_eq (card_singleton _)
  omega

end GPInterval.Rank.Pair.Gap
