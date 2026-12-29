import Conjectures.PsEarPurity.Examples
import Conjectures.PsEarPurity.Thresholds
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# PS ear-decomposable complexes whose h-vector is not a pure O-sequence

Klee and Nugent conjectured that the h-vector of every PS ear-decomposable simplicial complex is a
pure O-sequence. This file disproves the conjecture in every dimension at least five and determines
how small a counterexample can be in several respects.

* `not_kleeNugentConjecture`: the conjecture is false.
* `exists_counterexample`: for every `d ≥ 6` there is a counterexample of dimension `d - 1` with
  `d + 4` vertices and two balls after the initial sphere. For `d = 6` the h-vector is
  `(1, 4, 9, 11, 10, 6, 3)`.
* `exists_counterexample_three_variables`: for every `d ≥ 7` there is a counterexample of dimension
  `d - 1` with `d + 3` vertices and two balls. For `d = 7` the h-vector is
  `(1, 3, 6, 7, 8, 7, 5, 3)`.
* `isPureOSequence_of_boundaries_in_sphere`: the h-vector is pure if the boundaries of all balls lie
  in the initial sphere. In particular `two_le_of_not_isPureOSequence`: a counterexample needs at
  least two balls.
* `isPureOSequence_of_card_vertices_le`: the h-vector is pure if there are at most `d + 2` vertices.
* `HasEars.isPureOSequence_of_two`: with exactly two balls the h-vector is pure if `d ≤ 5` or if
  there are at most nine vertices. `sharp_thresholds` says that both bounds are best possible.

The definitions are in `Conjectures.PsEarPurity.Defs`. In all statements `d` is the dimension of the
complex plus one.
-/

namespace PsEarPurity

open Finset

/-- Conjecture 10 of Klee and Nugent: the h-vector of every PS ear-decomposable simplicial complex
is a pure O-sequence. -/
def KleeNugentConjecture : Prop :=
  ∀ (V : Type) [DecidableEq V] (d : ℕ) (Δ : Finset (Finset V)), IsPSEarDecomposable d Δ →
    IsPureOSequence d (hVector d Δ)

/-- **The counterexamples.** In every dimension `d - 1 ≥ 5` there is a complex with `d + 4` vertices
that has a PS ear decomposition with two balls and whose h-vector is not a pure O-sequence. Its
h-vector begins with `1, 4, 9` and ends with `11, 10, 6, 3` if `d = 6` and with `12, 10, 6, 3` if
`d ≥ 7`. The complex does not have the circuit elimination property of matroids. -/
theorem exists_counterexample {d : ℕ} (hd : 6 ≤ d) :
    ∃ Δ : Finset (Finset ℕ), HasEars d 2 Δ ∧ #(vertices Δ) = d + 4 ∧
      ¬ IsPureOSequence d (hVector d Δ) ∧
      (hVector d Δ 0 = 1 ∧ hVector d Δ 1 = 4 ∧ hVector d Δ 2 = 9 ∧
        hVector d Δ (d - 3) = (if d = 6 then 11 else 12) ∧ hVector d Δ (d - 2) = 10 ∧
        hVector d Δ (d - 1) = 6 ∧ hVector d Δ d = 3) ∧
      ¬ CircuitElimination Δ :=
  ⟨exampleFour d, hasEars_exampleFour hd, card_vertices_exampleFour hd,
    not_isPureOSequence_exampleFour hd, hVector_exampleFour_values hd,
    not_circuitElimination_exampleFour hd⟩

/-- The example of dimension five: ten vertices, two balls and h-vector
`(1, 4, 9, 11, 10, 6, 3)`. -/
theorem exists_counterexample_six :
    ∃ Δ : Finset (Finset ℕ), HasEars 6 2 Δ ∧ #(vertices Δ) = 10 ∧
      (List.range 7).map (hVector 6 Δ) = [1, 4, 9, 11, 10, 6, 3] ∧
      ¬ IsPureOSequence 6 (hVector 6 Δ) :=
  ⟨exampleFour 6, hasEars_exampleFour le_rfl, card_vertices_exampleFour le_rfl,
    hVector_exampleFour_six, not_isPureOSequence_exampleFour le_rfl⟩

/-- **The conjecture of Klee and Nugent is false.** -/
theorem not_kleeNugentConjecture : ¬ KleeNugentConjecture := by
  intro h
  exact not_isPureOSequence_exampleFour le_rfl
    (h ℕ 6 (exampleFour 6) ⟨2, hasEars_exampleFour le_rfl⟩)

/-- **Counterexamples in three variables.** For every `d ≥ 7` there is a complex of dimension
`d - 1` with `d + 3` vertices that has a PS ear decomposition with two balls and whose h-vector is
not a pure O-sequence. Its h-vector begins with `1, 3, 6, 7, 8` and ends with `7, 5, 3`. The complex
does not have the circuit elimination property of matroids. -/
theorem exists_counterexample_three_variables {d : ℕ} (hd : 7 ≤ d) :
    ∃ Δ : Finset (Finset ℕ), HasEars d 2 Δ ∧ #(vertices Δ) = d + 3 ∧
      ¬ IsPureOSequence d (hVector d Δ) ∧
      (hVector d Δ 0 = 1 ∧ hVector d Δ 1 = 3 ∧ hVector d Δ 2 = 6 ∧ hVector d Δ 3 = 7 ∧
        hVector d Δ 4 = 8 ∧ hVector d Δ (d - 2) = 7 ∧ hVector d Δ (d - 1) = 5 ∧
        hVector d Δ d = 3) ∧
      ¬ CircuitElimination Δ :=
  ⟨exampleThree d, hasEars_exampleThree hd, card_vertices_exampleThree hd,
    not_isPureOSequence_exampleThree hd, hVector_exampleThree_values hd,
    not_circuitElimination_exampleThree hd⟩

/-- The example of dimension six: ten vertices, two balls and h-vector
`(1, 3, 6, 7, 8, 7, 5, 3)`. -/
theorem exists_counterexample_seven :
    ∃ Δ : Finset (Finset ℕ), HasEars 7 2 Δ ∧ #(vertices Δ) = 10 ∧
      (List.range 8).map (hVector 7 Δ) = [1, 3, 6, 7, 8, 7, 5, 3] ∧
      ¬ IsPureOSequence 7 (hVector 7 Δ) :=
  ⟨exampleThree 7, hasEars_exampleThree le_rfl, card_vertices_exampleThree le_rfl,
    hVector_exampleThree_seven, not_isPureOSequence_exampleThree le_rfl⟩

section Bounds

variable {V : Type*} [DecidableEq V] {d t : ℕ} {Δ : Finset (Finset V)}

/-- A counterexample has at least two balls after the initial sphere. -/
theorem two_le_of_not_isPureOSequence (h : HasEars d t Δ)
    (hn : ¬ IsPureOSequence d (hVector d Δ)) : 2 ≤ t := by
  by_contra hcon
  exact hn (h.isPureOSequence_of_le_one (by omega))

/-- A counterexample of dimension `d - 1` has at least `d + 3` vertices. -/
theorem add_three_le_of_not_isPureOSequence (h : IsPSEarDecomposable d Δ)
    (hn : ¬ IsPureOSequence d (hVector d Δ)) : d + 3 ≤ #(vertices Δ) := by
  by_contra hcon
  exact hn (isPureOSequence_of_card_vertices_le h (by omega))

/-- A counterexample with exactly two balls has dimension at least five and at least ten
vertices. -/
theorem HasEars.six_le_and_ten_le (h : HasEars d 2 Δ) (hn : ¬ IsPureOSequence d (hVector d Δ)) :
    6 ≤ d ∧ 10 ≤ #(vertices Δ) := by
  constructor <;>
  · by_contra hcon
    exact hn (h.isPureOSequence_of_two (by omega))

end Bounds

/-- **Sharp size thresholds.** Every counterexample with exactly two balls has dimension at least
five and at least ten vertices, and one counterexample with exactly two balls has dimension five and
ten vertices. -/
theorem sharp_thresholds :
    (∀ (V : Type) [DecidableEq V] (d : ℕ) (Δ : Finset (Finset V)), HasEars d 2 Δ →
      ¬ IsPureOSequence d (hVector d Δ) → 6 ≤ d ∧ 10 ≤ #(vertices Δ)) ∧
    ∃ Δ : Finset (Finset ℕ), HasEars 6 2 Δ ∧ #(vertices Δ) = 10 ∧
      ¬ IsPureOSequence 6 (hVector 6 Δ) :=
  ⟨fun _ _ _ _ h hn => h.six_le_and_ten_le hn,
    exampleFour 6, hasEars_exampleFour le_rfl, card_vertices_exampleFour le_rfl,
    not_isPureOSequence_exampleFour le_rfl⟩

open Finset

variable {V : Type*} [DecidableEq V]

/-- The exchange property of matroids: a smaller face can be enlarged by a vertex of a larger one.
-/
theorem Multipartite.exchange {W : Finset V} {Δ : Finset (Finset V)} {l : List (Finset V)}
    (h : Multipartite W Δ l) {s t : Finset V} (hs : s ∈ Δ) (ht : t ∈ Δ) (hst : #s < #t) :
    ∃ x ∈ t, x ∉ s ∧ insert x s ∈ Δ := by
  rw [h.mem_iff] at hs ht
  by_contra hcon
  push Not at hcon
  have hbad : ∀ x ∈ t, x ∉ s → ∃ B ∈ l, W \ insert x s ⊆ B := by
    intro x hx hxs
    have h1 := hcon x hx hxs
    rw [h.mem_iff] at h1
    push Not at h1
    exact h1 (insert_subset (ht.1 hx) hs.1)
  obtain ⟨x, hx, hxs⟩ : ∃ x ∈ t, x ∉ s := by
    by_contra h1
    push Not at h1
    exact absurd (card_le_card h1) (by omega)
  obtain ⟨B, hB, hBx⟩ := hbad x hx hxs
  by_cases h2 : ∃ y ∈ t, y ∉ s ∧ y ≠ x
  · obtain ⟨y, hy, hys, hyx⟩ := h2
    obtain ⟨C, hC, hCy⟩ := hbad y hy hys
    have h3 : ∃ z ∈ W, z ∉ s ∧ z ≠ x ∧ z ≠ y := by
      by_contra h3
      push Not at h3
      have h4 : W \ s = {x, y} := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨a, b⟩
          by_cases c : z = x
          · exact Or.inl c
          · exact Or.inr (h3 z a b c)
        · rintro (rfl | rfl)
          · exact ⟨ht.1 hx, hxs⟩
          · exact ⟨ht.1 hy, hys⟩
      have h5 : #(W \ s) = 2 := by rw [h4, card_pair hyx.symm]
      have h6 := card_sdiff_add_card_eq_card hs.1
      have h7 := card_sdiff_add_card_eq_card ht.1
      have h8 : #(W \ t) ≤ 1 := by omega
      rcases Nat.lt_or_ge 0 #(W \ t) with h9 | h9
      · obtain ⟨w, hw⟩ := card_eq_one.1 (by omega : #(W \ t) = 1)
        have hwW : w ∈ verts l := by
          rw [h.verts_eq]
          exact (mem_sdiff.1 (hw ▸ mem_singleton_self w : w ∈ W \ t)).1
        obtain ⟨D, hD, hwD⟩ := mem_verts.1 hwW
        exact ht.2 D hD (by rw [hw]; exact singleton_subset_iff.2 hwD)
      · exact ht.2 B hB (by rw [card_eq_zero.1 (Nat.le_zero.1 h9)]; exact empty_subset _)
    obtain ⟨z, hz, hzs, hzx, hzy⟩ := h3
    have hzB : z ∈ B := hBx (by simp [hz, hzs, hzx])
    have hzC : z ∈ C := hCy (by simp [hz, hzs, hzy])
    have hxC : x ∈ C := hCy (by simp [ht.1 hx, hxs, hyx.symm])
    obtain rfl := h.blocks.eq_of_mem hB hC hzB hzC
    refine hs.2 B hB fun v hv => ?_
    rcases eq_or_ne v x with rfl | hvx
    · exact hxC
    · exact hBx (by simpa [hvx] using hv)
  · push Not at h2
    have h3 : t = insert x s := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_insert_of_notMem hxs]; omega)
      by_cases c : y ∈ s
      · exact mem_insert_of_mem c
      · rw [h2 y hy c]; exact mem_insert_self _ _
    exact ht.2 B hB (h3 ▸ hBx)

/-- A complex described by at least two parts is the complex of independent sets of a matroid on its
vertex set whose dual has rank two. -/
theorem Multipartite.exists_matroid {W : Finset V} {Δ : Finset (Finset V)} {l : List (Finset V)}
    (h : Multipartite W Δ l) :
    ∃ M : Matroid V, M.E = W ∧ (∀ s : Finset V, M.Indep s ↔ s ∈ Δ) ∧ M✶.eRank = 2 := by
  have hsub : ∀ ⦃s t : Finset V⦄, t ∈ Δ → s ⊆ t → s ∈ Δ := by
    intro s t ht hst
    rw [h.mem_iff] at ht ⊢
    exact ⟨hst.trans ht.1, fun B hB hs => ht.2 B hB ((sdiff_subset_sdiff Subset.rfl hst).trans hs)⟩
  obtain ⟨B, C, l', rfl⟩ : ∃ B C l', l = B :: C :: l' := by
    have h2 := h.two_le
    rcases l with _ | ⟨B, _ | ⟨C, l'⟩⟩
    · simp at h2
    · simp at h2
    · exact ⟨B, C, l', rfl⟩
  obtain ⟨p, hp⟩ := h.blocks.1 B (by simp)
  obtain ⟨q, hq⟩ := h.blocks.1 C (by simp)
  have hBC : Disjoint B C := h.blocks.disj (by simp)
  have hpq : p ≠ q := fun e => Finset.disjoint_left.1 hBC hp (e ▸ hq)
  have hpW : p ∈ W := h.verts_eq ▸ mem_verts.2 ⟨B, by simp, hp⟩
  have hqW : q ∈ W := h.verts_eq ▸ mem_verts.2 ⟨C, by simp, hq⟩
  have hpair : W \ (W \ {p, q}) = {p, q} :=
    Finset.sdiff_sdiff_eq_self (insert_subset hpW (singleton_subset_iff.2 hqW))
  have hface : W \ {p, q} ∈ Δ := by
    rw [h.mem_iff, hpair]
    refine ⟨sdiff_subset, fun D hD hs => ?_⟩
    have h1 := h.blocks.eq_of_mem (by simp) hD hp (hs (by simp))
    have h2 := h.blocks.eq_of_mem (by simp) hD hq (hs (by simp))
    exact hpq.elim (absurd (h1.trans h2.symm ▸ hp : p ∈ C) (Finset.disjoint_left.1 hBC hp))
  obtain ⟨M, hE, hM⟩ : ∃ M : Matroid V, M.E = W ∧ ∀ s : Finset V, M.Indep s ↔ s ∈ Δ :=
    ⟨(IndepMatroid.ofFinset (W : Set V) (· ∈ Δ) (hsub hface (empty_subset _)) hsub
      (fun _ _ hs ht hst => h.exchange hs ht hst)
      fun s hs => coe_subset.2 ((h.mem_iff s).1 hs).1).matroid, rfl, fun s => by
        rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]⟩
  refine ⟨M, hE, hM, ?_⟩
  have hbase : M.IsBase ((W \ {p, q} : Finset V) : Set V) := by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨(hM _).2 hface, fun t ht hst => ?_⟩
    have htW : t ⊆ W := hE ▸ ht.subset_ground
    obtain ⟨t, rfl⟩ := (W.finite_toSet.subset htW).exists_finset_coe
    rw [hM] at ht
    by_contra hne
    obtain ⟨x, hx, hxs⟩ := not_subset.1 fun h' => hne (coe_subset.2 h')
    have h1 : t ∈ Δ := ht
    rw [h.mem_iff] at h1
    have hxpq : x = p ∨ x = q := by
      have hxW := h1.1 hx
      simpa [hxW, or_iff_not_imp_left] using hxs
    have hrest : ∀ y ∈ W \ t, y = p ∨ y = q := by
      intro y hy
      by_contra hcon
      have := coe_subset.1 hst (show y ∈ W \ {p, q} by simpa [(mem_sdiff.1 hy).1] using hcon)
      exact (mem_sdiff.1 hy).2 this
    rcases hxpq with rfl | rfl
    · refine h1.2 C (by simp) fun y hy => ?_
      rcases hrest y hy with rfl | rfl
      · exact absurd hx (mem_sdiff.1 hy).2
      · exact hq
    · refine h1.2 B (by simp) fun y hy => ?_
      rcases hrest y hy with rfl | rfl
      · exact hp
      · exact absurd hx (mem_sdiff.1 hy).2
  rw [← hbase.compl_isBase_dual.encard_eq_eRank, hE, ← coe_sdiff, hpair,
    Set.encard_coe_eq_coe_finsetCard,
    card_pair hpq]
  rfl

/-- **Duals of rank-two matroids.** A PS ear-decomposable complex of dimension `d - 1` with `d + 2`
vertices is the complex of independent sets of a matroid whose dual has rank two. -/
theorem exists_matroid_of_card_vertices_eq {d : ℕ} {Δ : Finset (Finset V)}
    (h : IsPSEarDecomposable d Δ) (hn : #(vertices Δ) = d + 2) :
    ∃ M : Matroid V, M.E = vertices Δ ∧ (∀ s : Finset V, M.Indep s ↔ s ∈ Δ) ∧ M✶.eRank = 2 := by
  obtain ⟨l, hl, -⟩ := exists_multipartite_of_card_vertices_eq h hn
  exact hl.exists_matroid

end PsEarPurity
