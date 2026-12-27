import GPDegreePath

/-!
# Compatible parity at the two ends of a spanning path

In a triangle-free graph each end segment of length at most four admits
the rank parity colouring. If edges between the segments have large enough
rank sum, they all have the same rank sum. This determines how to align
the two colourings.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {i : ℕ}

/-- An edge between equal parities at distance at most three would be a
loop or the third side of a triangle. -/
theorem rank_parity (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (a b : V) (close : r a ≤ r b + 3 ∧ r b ≤ r a + 3) (edge : U a b) :
    r a % 2 ≠ r b % 2 := by
  have two (u v : V) (step : r u + 2 = r v) : ¬ U v u := by
    have := ord.lt v (mem_univ _)
    obtain ⟨w, hw, eq⟩ := ord.onto (r u + 1) (by omega)
    exact tri u w v (ord.next u (mem_univ _) w hw eq.symm)
      (ord.next w hw v (mem_univ _) (by omega))
  intro eq
  have ne : r a ≠ r b := fun h => loopless b (ord.inj a (mem_univ _) b (mem_univ _) h ▸ edge)
  rcases (show r a + 2 = r b ∨ r b + 2 = r a by omega) with h | h
  · exact two a b h ((sym a b).mp edge)
  exact two b a h edge

/-- A cross edge of sum i+1 uses both innermost vertices. Any edge of
sum i would meet it and finish a triangle with a path edge. -/
private theorem end_sum (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) 3,
      U a b → i ≤ r a + reverseRank r b) :
    ∃ k : ℕ, ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) 3,
      U a b → r a + reverseRank r b = k := by
  have rev := reverse_order sym ord
  by_cases corner : ∃ u ∈ front r i, ∃ v ∈ front (reverseRank r) 3,
      U u v ∧ r u + reverseRank r v = i + 1
  · obtain ⟨u, hu, v, hv, uv, high⟩ := corner
    refine ⟨i + 1, ?_⟩
    intro a ha b hb ab
    have low := far a ha b hb ab
    simp only [mem_front] at ha hb hu hv
    by_contra ne
    rcases (show r a = r u ∨ reverseRank r b = reverseRank r v by omega) with h | h
    · have eq := ord.inj a (mem_univ _) u (mem_univ _) h
      subst a
      exact tri u b v ab (rev.next b (mem_univ _) v (mem_univ _) (by omega)) ((sym _ _).mp uv)
    have eq := rev.inj b (mem_univ _) v (mem_univ _) h
    subst b
    exact tri a u v (ord.next a (mem_univ _) u (mem_univ _) (by omega)) uv ((sym _ _).mp ab)
  refine ⟨i, ?_⟩
  intro a ha b hb ab
  have low := far a ha b hb ab
  have ne : r a + reverseRank r b ≠ i + 1 := fun h => corner ⟨a, ha, b, hb, ab, h⟩
  simp only [mem_front] at ha hb
  omega

/-- The first i and last three vertices together support a transitive
orientation, even when there are edges between them. -/
theorem end_parity [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x) (lo : 3 ≤ i) (hi : i ≤ 4)
    (span : i + 3 ≤ Fintype.card V)
    (far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) 3,
      U a b → i ≤ r a + reverseRank r b) :
    ∃ D, Orients U D ∧ TransitiveOn D (front r i ∪ front (reverseRank r) 3) := by
  obtain ⟨k, sum⟩ := end_sum sym ord tri far
  let f (u : V) := if r u < i then r u % 2 else (reverseRank r u + k + 1) % 2
  have small (u : V) : f u ≤ 1 := by unfold f; split <;> omega
  have left (u : V) (hu : u ∈ front r i) : f u = r u % 2 :=
    ite_eq_left (mem_front.mp hu)
  have right (u : V) (hu : u ∈ front (reverseRank r) 3) :
      f u = (reverseRank r u + k + 1) % 2 := by
    have h := mem_front.mp hu
    unfold reverseRank at h
    exact ite_eq_right (by omega)
  have cross (a : V) (ha : a ∈ front r i) (b : V) (hb : b ∈ front (reverseRank r) 3)
      (ab : U a b) : f a ≠ f b := by
    have := sum a ha b hb ab
    rw [left a ha, right b hb]
    omega
  let H := front r i ∪ front (reverseRank r) 3
  have change (a : V) (ha : a ∈ H) (b : V) (hb : b ∈ H) (ab : U a b) : f a ≠ f b := by
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · rw [left a ha, left b hb]
      simp only [mem_front] at ha hb
      exact rank_parity sym loopless ord tri a b (by omega) ab
    · exact cross a ha b hb ab
    · exact (cross b hb a ha ((sym a b).mp ab)).symm
    rw [right a ha, right b hb]
    simp only [mem_front] at ha hb
    have := rank_parity sym loopless (reverse_order sym ord) tri a b (by omega) ab
    omega
  obtain ⟨D, o, dec, _⟩ := key_order sym loopless f
  refine ⟨D, o, ?_⟩
  intro a ha b hb c hc ab bc
  have := change a ha b hb ((o _ _).1 ab)
  have := change b hb c hc ((o _ _).1 bc)
  have := dec a b ab
  have := dec b c bc
  have := small a
  omega

end GPInterval.Rank.Pair
