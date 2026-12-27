import GPDegreeDefs

/-!
# Capacity above the complement of an induced path

Add the path one vertex at a time to its complement. If the first
capacity reaching a missing score comes from adding x, the preceding
set cannot contain an induced three-vertex path. Otherwise the
single-neighbour condition on x permits the geodesic extension.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {X : Finset V}
    {s : V → ℕ} {t j : ℕ} {x : V}

/-- The complement of X together with its first j vertices. -/
def pathPrefix (X : Finset V) (s : V → ℕ) (j : ℕ) : Finset V :=
  univ \ (X \ before X s j)

theorem mem_pathPrefix : x ∈ pathPrefix X s j ↔ x ∉ X ∨ s x < j := by
  by_cases h : x ∈ X <;> simp [h, pathPrefix, before]

private theorem last_prefix (ord : PathOrder U X s) : pathPrefix X s X.card = univ := by
  apply eq_univ_of_forall
  intro u
  exact mem_pathPrefix.mpr (or_iff_not_imp_left.mpr fun hu => ord.lt _ (not_not.mp hu))

theorem pathPrefix_erase (ord : PathOrder U X s) (hx : x ∈ X) (pos : s x = j) :
    pathPrefix X s j = (pathPrefix X s (j+1)).erase x := by
  ext u
  rw [mem_erase, mem_pathPrefix, mem_pathPrefix]
  by_cases hu : u ∈ X
  · have eq : u = x ↔ s u = j :=
      ⟨fun h => by rwa [h], fun h => ord.inj _ hu _ hx (h.trans pos.symm)⟩
    simp only [hu, not_true_eq_false, false_or, ne_eq, eq]
    omega
  have ne : u ≠ x := fun e => hu (e.symm ▸ hx)
  simp [hu, ne]

/-- Stop just before the first capacity at least t. The next step
increases capacity by exactly one, and leaves a nonempty path. -/
private theorem capacity_crossing (m : MissingDegree U t) (ord : PathOrder U X s)
    (lo : cap U (univ \ X) < t) :
    ∃ j, j+1 < X.card ∧ cap U (pathPrefix X s j) < t ∧ cap U (pathPrefix X s (j+1)) = t := by
  classical
  let f (j : ℕ) := cap U (pathPrefix X s j)
  have endcap : f X.card = cap U univ := by simp only [f, last_prefix ord]
  have high := m.high
  have ex : ∃ j, t ≤ f j := ⟨X.card, by omega⟩
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    have h := Nat.find_spec ex
    rw [e] at h
    exact lo.not_ge (by simpa [f, pathPrefix, before] using h))
  have bound : j+1 ≤ X.card := by
    rw [← Nat.succ_eq_add_one, ← eq]
    exact Nat.find_min' ex (by omega)
  have low : f j < t := Nat.lt_of_not_ge (Nat.find_min ex (by omega))
  have reached : t ≤ f (j+1) := by rw [← Nat.succ_eq_add_one, ← eq]; exact Nat.find_spec ex
  obtain ⟨x, hx, pos⟩ := ord.onto j bound
  have old := pathPrefix_erase ord hx pos
  have sub : pathPrefix X s j ⊆ pathPrefix X s (j+1) := old ▸ erase_subset _ _
  have few : pathPrefix X s (j+1) \ pathPrefix X s j ⊆ {x} := by
    rw [old]
    intro u hu
    have ⟨mem, out⟩ := mem_sdiff.mp hu
    exact mem_singleton.mpr (by_contra fun ne => out (mem_erase.mpr ⟨ne, mem⟩))
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have step : f (j+1) ≤ f j + 1 :=
    (cap_growth U D o _ _ sub).trans (Nat.add_le_add_left ((card_le_card few).trans_eq
      (card_singleton x)) _)
  have exactCap : f (j+1) = t := by omega
  refine ⟨j, lt_of_le_of_ne bound ?_, low, exactCap⟩
  intro e
  rw [e, endcap] at exactCap
  omega

/-- In a missing-score crossing on an induced path, the set before
the crossing is a disjoint union of cliques. -/
theorem path_component_crossing (m : MissingDegree U t) (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z)
    (lo : cap U (univ \ X) < t) :
    ∃ j, j+1 < X.card ∧ cap U (pathPrefix X s (j+1)) = t ∧
      ¬ ContainsP3 U (pathPrefix X s j) := by
  obtain ⟨j, bound, low, eq⟩ := capacity_crossing m ord lo
  refine ⟨j, bound, eq, ?_⟩
  intro p3
  obtain ⟨x, hx, pos⟩ := ord.onto j (by omega)
  obtain ⟨a, ha, first⟩ := ord.onto (j+1) bound
  let A := X \ before X s (j+1)
  have inside (v : V) : v ∈ A ↔ v ∈ X ∧ j+1 ≤ s v := by
    by_cases h : v ∈ X <;> simp [A, h, before]
  have next : a ∈ A := (inside a).mpr ⟨ha, first.ge⟩
  have out : x ∉ A := by rw [inside]; omega
  have only (v : V) (hv : v ∈ A) : U x v ↔ v = a := by
    obtain ⟨mem, le⟩ := (inside v).mp hv
    refine ⟨fun e => ord.inj _ mem _ ha ?_, ?_⟩
    · have := induced x hx v mem e
      omega
    rintro rfl
    exact ord.next x hx _ mem (by omega)
  obtain ⟨q, hq, more⟩ := p3
  obtain ⟨_, o⟩ := simple_orientation U m.sym m.loopless
  obtain ⟨M, sub, ⟨_, oe, tr, _⟩, card⟩ := anchored_max o q (pathPrefix X s j)
  have gap : anchoredCap U q (pathPrefix X s j) < cap U (univ \ A) :=
    (card.symm.trans_le (trans_bound oe sub tr)).trans_lt (low.trans_eq eq.symm)
  have path := (path_parts ord bound.le).2.1
  apply m.miss
  rw [← eq]
  exact gate_with_bound m.sym m.loopless path next (by simp [first]) out only
    (pathPrefix_erase ord hx pos) hq ⟨q, hq, more⟩ gap

/-- A missing score above the exterior capacity forces the exterior
itself to contain no induced three-vertex path. -/
theorem path_component_outside (m : MissingDegree U t) (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z)
    (lo : cap U (univ \ X) < t) : ¬ ContainsP3 U (univ \ X) := by
  obtain ⟨j, _, _, no⟩ := path_component_crossing m ord induced lo
  have sub : univ \ X ⊆ pathPrefix X s j :=
    fun _ h => mem_pathPrefix.mpr (.inl (mem_sdiff.mp h).2)
  rintro ⟨a, ha, b, hb, c, hc, edges⟩
  exact no ⟨a, sub ha, b, sub hb, c, sub hc, edges⟩

end GPInterval.Rank.Pair
