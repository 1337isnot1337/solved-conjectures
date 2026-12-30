import Conjectures.OrderedStarCliques.TripleMax

/-!
# Ordered stars in overlapping graphs

Let `G i`, for `i` in a finite set of `s` colors, be simple graphs on the same `n` vertices. The
ordered pattern consists of vertices `w₁, …, w_{q+1}` and distinct colors `c₁, …, c_q` such that
`w_i w_j` is an edge of layer `c_i` whenever `i < j` (`HasOrderedPattern`).

* `ordered_star_bound` (Theorem 1): if `1 ≤ q ≤ s` and there is no ordered pattern, the layers have
  at most `s t(n, q)` edges in total, with equality exactly when all layers are the same balanced
  complete `q`-partite graph. `star_clique_max` and `star_clique_equality` are the
  resulting forms for Conjecture 7.1 of Chen, Liu, Qi and Yang. `star_colored_not_ordered` separates the two forbidden configurations.
* `near_extremal` (Theorem 2): the approximate structure of all systems with
  `s t(n, q) - o(n ^ 2)` edges, for `2 ≤ q ≤ s`. `modelSys_free` and `modelSys_total` show that the
  model systems have no ordered pattern and have the stated size.
* `triple_theorem` (Theorem 3): for fixed `q ≥ 2` and `s` and all large `n`, the exact maximum number
  of triples with no `F_{P,q+1}` and at most `s` pairwise disjoint triples, with all extremal
  systems. `cMax_eq_natDegree` and `cMax_eq_choose` concern the constant `c(s, q)`.
-/

namespace OrderedStarCliques

open Finset FullStarMatching

/-! ### Star-colored cliques -/

/-- Conjecture 7.1 of Chen, Liu, Qi and Yang with `q = r - 1`, together with its sharpness: the
maximum total number of edges of
`s ≥ q` graphs on `n` vertices without a star-colored clique on `q + 1` vertices is `s t(n, q)`. -/
theorem star_clique_max {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι)
    (n : ℕ) : IsGreatest {m | ∃ G : ι → SimpleGraph (Fin n), ¬ HasStarColoredClique q G ∧
      totalEdges G = m} (Fintype.card ι * SimpleGraph.turanNumber n q) := by
  constructor
  · let G : ι → SimpleGraph (Fin n) := fun _ => SimpleGraph.turanGraph n q
    have e : SimpleGraph.turanGraph n q ≃g SimpleGraph.turanGraph (Fintype.card (Fin n)) q := by
      rw [Fintype.card_fin]
    have hG : ¬ HasStarColoredClique q G := not_hasStarColoredClique_turan hq e fun _ => rfl
    refine ⟨G, hG, ?_⟩
    have h := (ordered_star_bound hq hqs fun h => hG (h.hasStarColoredClique hq)).2.2 ⟨_, ⟨e⟩, fun _ => rfl⟩
    simpa using h
  · rintro m ⟨G, hG, rfl⟩
    have h := (ordered_star_bound hq hqs fun h => hG (h.hasStarColoredClique hq)).1
    simpa using h

/-- The extremal systems are the same without a star-colored clique: all layers are one balanced
complete `q`-partite graph. -/
theorem star_clique_equality {V ι : Type*} [Fintype V] [Fintype ι] {q : ℕ} (hq : 1 ≤ q)
    (hqs : q ≤ Fintype.card ι) {G : ι → SimpleGraph V} (hG : ¬ HasStarColoredClique q G) :
    totalEdges G = Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q ↔
      ∃ H : SimpleGraph V, Nonempty (H ≃g SimpleGraph.turanGraph (Fintype.card V) q) ∧
        ∀ i, G i = H :=
  (ordered_star_bound hq hqs fun h => hG (h.hasStarColoredClique hq)).2

/-- Three layers on four vertices: layer `i` joins `i` to the next vertex of the directed triangle
`0, 1, 2` and to the vertex `3`. -/
def triangleSys (i : Fin 3) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(i.castSucc, (i + 1).castSucc), s(i.castSucc, 3)}

/-- The coloring of the clique on four vertices belonging to `triangleSys`. -/
def triangleCol (e : Sym2 (Fin 4)) : Fin 3 :=
  if e = s(0, 1) ∨ e = s(0, 3) then 0 else if e = s(1, 2) ∨ e = s(1, 3) then 1 else 2

/-- A clique whose color classes are stars need not contain the ordered pattern. -/
theorem star_colored_not_ordered :
    HasStarColoredClique 3 triangleSys ∧ ¬ HasOrderedPattern 3 triangleSys := by
  constructor
  · refine ⟨univ, triangleCol, by simp, ?_, ?_, ?_⟩
    · intro x _ y _ hxy
      refine ⟨?_, hxy⟩
      change s(x, y) = _ ∨ s(x, y) = _
      revert x y; decide
    · have h : {c | ∃ x ∈ (univ : Finset (Fin 4)), ∃ y ∈ (univ : Finset (Fin 4)), x ≠ y ∧
          triangleCol s(x, y) = c} = Set.univ := by
        refine Set.eq_univ_of_forall ?_
        change ∀ c, ∃ x ∈ (univ : Finset (Fin 4)), ∃ y ∈ (univ : Finset (Fin 4)), x ≠ y ∧
          triangleCol s(x, y) = c
        decide
      rw [h, Set.ncard_univ, Nat.card_fin]
    · decide
  · rintro ⟨w, c, hw, -, h⟩
    have key : ∀ i : Fin 3, ∀ x a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d →
        ¬ (((s(x, a) = s(i.castSucc, (i + 1).castSucc) ∨ s(x, a) = s(i.castSucc, 3)) ∧
          (s(x, b) = s(i.castSucc, (i + 1).castSucc) ∨ s(x, b) = s(i.castSucc, 3))) ∧
          (s(x, d) = s(i.castSucc, (i + 1).castSucc) ∨ s(x, d) = s(i.castSucc, 3))) := by decide
    have hs : ∀ j : Fin 4, 0 < j → (s(w 0, w j) = s((c 0).castSucc, (c 0 + 1).castSucc) ∨
        s(w 0, w j) = s((c 0).castSucc, 3)) := fun j hj => (h 0 j hj).1
    exact key (c 0) (w 0) (w 1) (w 2) (w 3) (hw.ne (by decide)) (hw.ne (by decide))
      (hw.ne (by decide)) ⟨⟨hs 1 (by decide), hs 2 (by decide)⟩, hs 3 (by decide)⟩

/-! ### Triples -/

/-- **Theorem 3.** Fix `q ≥ 2` and `s`. On every sufficiently large finite vertex set, `tripleMax`
is the largest size of a triple system without `F_{P,q+1}` and without `s + 1` disjoint triples, and
the systems of this size are exactly those described by `IsExtremal`. -/
theorem triple_theorem.{u} {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [DecidableEq V] [Fintype V], n₀ ≤ Fintype.card V →
      IsGreatest {m | ∃ H : Finset (Finset V), PAdmissible s q H ∧ H.card = m}
        (tripleMax s q (Fintype.card V)) ∧
      ∀ H : Finset (Finset V), PAdmissible s q H ∧ H.card = tripleMax s q (Fintype.card V) ↔
        IsExtremal s q H := by
  suffices hup : ∃ n₀ : ℕ, ∀ (V : Type u) [DecidableEq V] [Fintype V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), PAdmissible s q H → tripleMax s q (Fintype.card V) ≤ H.card →
        IsExtremal s q H by
    obtain ⟨n₀, hup⟩ := hup
    refine ⟨max n₀ s, fun V _ _ hV => ⟨⟨?_, ?_⟩, fun H => ⟨fun h => ?_, fun h => h.spec hq⟩⟩⟩
    · obtain ⟨H, hH⟩ := exists_isExtremal (V := V) hq ((le_max_right _ _).trans hV)
      exact ⟨H, hH.spec hq⟩
    · rintro m ⟨H, hH, rfl⟩
      by_contra! hlt
      exact hlt.ne' ((hup V ((le_max_left _ _).trans hV) H hH hlt.le).spec hq).2
    · exact hup V ((le_max_left _ _).trans hV) H h.1 h.2.ge
  rcases lt_trichotomy s q with h | h | h
  · refine ⟨2 * q * (10 * s ^ 2 + s ^ 3) + s * q * (2 * s + 1) + s + 1, fun V _ _ hV H hH hbig => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + s := ⟨Fintype.card V - s, by omega⟩
    have h1 := cover_big m s q
    rw [← hm] at h1
    rw [tripleMax, ite_eq_left h] at hbig
    obtain ⟨A, ⟨hA, hall⟩ | ⟨h2, -⟩⟩ := exists_centers (K := s * q * (2 * s + 1)) hq hH (by omega)
      (by rw [ite_eq_left h]; exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbig) _))
    · refine Or.inl ⟨h, A, hA, eq_of_subset_of_card_le
        (fun e he => mem_coverSys.2 ⟨hH.1 e he, hall e he⟩) ?_⟩
      rw [card_coverSys, hA]; exact hbig
    · omega
  · subst h
    obtain ⟨n₁, hn₁⟩ := upper_equal hq
    obtain ⟨n₂, hn₂⟩ := exists_fewer s (9 * s ^ 2) hq
    refine ⟨2 * s * (10 * s ^ 2 + s ^ 3) + (s - 1) * s * (2 * (s - 1) + 1) + s + 1 + n₁ + n₂,
      fun V _ _ hV H hH hbig => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + (s - 1) := ⟨Fintype.card V - (s - 1), by omega⟩
    have h1 := cover_big m (s - 1) s
    rw [← hm] at h1
    have hbig' := hbig
    rw [tripleMax, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hbig'
    obtain ⟨A, ⟨hA, hall⟩ | ⟨-, hA, hlow⟩⟩ := exists_centers (K := (s - 1) * s * (2 * (s - 1) + 1))
      hq hH (by omega) (by
        rw [ite_eq_right (lt_irrefl _), mul_comm s (s - 1)]
        exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbig') _))
    · exact hn₁ V H A hH.1 hH.2.1 hA hall (by rw [card_compl]; omega) hbig
    · have h2 : (coverSys A).card ≤ H.card := by rw [card_coverSys, hA]; exact hbig'
      exact Or.inr (Or.inl ⟨rfl, A, hA, eq_of_subset_of_card_le
        (hn₂ V (by omega) H A hH.1 hH.2.1 (by omega) hlow h2) h2⟩)
  · obtain ⟨n₁, hn₁⟩ := upper_more hq h
    refine ⟨2 * q * (10 * s ^ 2 + s ^ 3) + (3 * s ^ 2 * q + s * q ^ 2) + s + 1 + n₁,
      fun V _ _ hV H hH hbig => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + s := ⟨Fintype.card V - s, by omega⟩
    have h1 := turan_big (show 1 ≤ q by omega) m s
    rw [← hm] at h1
    have h2 : s * SimpleGraph.turanNumber m q ≤ H.card := by
      refine le_trans ?_ hbig
      rw [tripleMax, ite_eq_right (by omega), ite_eq_right (by omega),
        show Fintype.card V - s = m by omega]
      exact Nat.le_add_right _ _
    obtain ⟨A, ⟨hA, hall⟩ | ⟨h3, -⟩⟩ := exists_centers (K := 3 * s ^ 2 * q + s * q ^ 2) hq hH (by omega)
      (by rw [ite_eq_right (by omega)]
          exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _))
    · exact hn₁ V H A hH.1 hH.2.1 hA hall (by rw [card_compl]; omega) hbig
    · omega

end OrderedStarCliques
