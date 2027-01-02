import Conjectures.ChenPrescribedParityMarker.Parity

/-!
# Demands, packings and covers

The definitions used in the final statements, and their translation to lists of vertices.
-/

namespace ChenPrescribedParityMarker

variable {V ι : Type}

/-- A demand family is an injection `d : ι × Bool ↪ V`: the demand `i` joins `d (i, false)` and
`d (i, true)`, and all terminals are distinct.  A walk for the demand `i` is eligible if it is a
simple path and its length has the prescribed parity: even exactly when `even i = true`. -/
def Eligible (G : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool) (i : ι)
    (p : G.Walk (d (i, false)) (d (i, true))) : Prop :=
  p.IsPath ∧ (Even p.length ↔ even i = true)

/-- Eligible paths for `t` different demands such that every vertex lies on at most `k` of them. -/
def Packing (G : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool) (t k : ℕ) : Prop :=
  ∃ (I : Fin t ↪ ι) (P : ∀ j, G.Walk (d (I j, false)) (d (I j, true))),
    (∀ j, Eligible G d even (I j) (P j)) ∧
      ∀ v, Set.ncard {j | v ∈ (P j).support} ≤ k

/-- `S` meets every eligible path of every demand. -/
def Covers (G : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool) (S : Finset V) : Prop :=
  ∀ (i : ι) (p : G.Walk (d (i, false)) (d (i, true))), Eligible G d even i p → ∃ v ∈ S, v ∈ p.support

lemma eligible_pel {G : SimpleGraph V} {d : ι × Bool ↪ V} {even : ι → Bool} {i : ι}
    {p : G.Walk (d (i, false)) (d (i, true))} (h : Eligible G d even i p) :
    PEl G d even i p.support := by
  refine ⟨walk_lp p h.1, ?_⟩
  rw [← h.2, SimpleGraph.Walk.length_support, Nat.even_iff]; omega

lemma pel_eligible {G : SimpleGraph V} {d : ι × Bool ↪ V} {even : ι → Bool} {i : ι} {l : List V}
    (h : PEl G d even i l) : ∃ p : G.Walk (d (i, false)) (d (i, true)),
      Eligible G d even i p ∧ p.support = l := by
  obtain ⟨p, hp, hs⟩ := lp_walk l h.1
  refine ⟨p, ⟨hp, ?_⟩, hs⟩
  rw [← h.2, ← hs, SimpleGraph.Walk.length_support, Nat.even_iff]; omega

lemma covers_iff {G : SimpleGraph V} {d : ι × Bool ↪ V} {even : ι → Bool} {S : Finset V} :
    Covers G d even S ↔ PHit G d even S := by
  constructor
  · intro h i l hl
    obtain ⟨p, hp, rfl⟩ := pel_eligible hl
    exact h i p hp
  · intro h i p hp
    exact h i _ (eligible_pel hp)

lemma ncard_le_two {κ : Type} [Finite κ] (A : Set κ)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a = b ∨ a = c ∨ b = c) : A.ncard ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := (Set.two_lt_ncard (Set.toFinite _)).mp hcon
  rcases h a ha b hb c hc with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

lemma packing_of_hp {G : SimpleGraph V} {d : ι × Bool ↪ V} {even : ι → Bool} {I : Finset ι} {t : ℕ}
    (hI : I.card = t) (h : HP G d even I) : Packing G d even t 2 := by
  obtain ⟨p, hp, hp3⟩ := h
  let φ : Fin t ≃ I := (I.equivFinOfCardEq hI).symm
  have hex := fun j : Fin t => pel_eligible (hp (φ j).1 (φ j).2)
  choose P hP hPs using hex
  refine ⟨⟨fun j => (φ j).1, fun i j h => φ.injective (Subtype.ext h)⟩, P, hP, fun v => ?_⟩
  refine ncard_le_two _ ?_
  intro a ha b hb c hc
  simp only [Set.mem_ofPred_eq, hPs] at ha hb hc
  rcases hp3 v _ (φ a).2 _ (φ b).2 _ (φ c).2 ha hb hc with h | h | h
  · exact Or.inl (φ.injective (Subtype.ext h))
  · exact Or.inr (Or.inl (φ.injective (Subtype.ext h)))
  · exact Or.inr (Or.inr (φ.injective (Subtype.ext h)))

/-- **Chen's prescribed-parity exact-one-marker conjecture**, in terms of paths.  For every `t` there
is a bound such that every finite graph with distinct prescribed terminal pairs and one prescribed
parity for each pair has eligible paths for `t` different pairs with at most two through each
vertex, or a set of at most `bound` vertices that meets all eligible paths. -/
theorem parity_packing_or_cover (t : ℕ) : ∃ bound : ℕ, ∀ (V ι : Type) [Fintype V]
    (G : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool),
    Packing G d even t 2 ∨ ∃ S : Finset V, S.card ≤ bound ∧ Covers G d even S := by
  classical
  obtain ⟨f, hf⟩ := parity_sets t
  refine ⟨f, fun V ι _ G d even => ?_⟩
  have : Fintype ι := Fintype.ofInjective (fun i => d (i, false)) (fun i j h => by
    simpa using d.injective h)
  rcases hf V ι G d even with ⟨I, hI, hP⟩ | ⟨S, hS, hh⟩
  · exact Or.inl (packing_of_hp hI hP)
  · exact Or.inr ⟨S, hS, covers_iff.mpr hh⟩

/-- The parity-free theorem: the same statement for all simple paths between the terminals. -/
theorem parity_free_packing_or_cover (t : ℕ) : ∃ bound : ℕ, ∀ (V ι : Type) [Fintype V]
    (G : SimpleGraph V) (d : ι × Bool ↪ V),
    (∃ (I : Fin t ↪ ι) (P : ∀ j, G.Walk (d (I j, false)) (d (I j, true))),
      (∀ j, (P j).IsPath) ∧ ∀ v, Set.ncard {j | v ∈ (P j).support} ≤ 2) ∨
    ∃ S : Finset V, S.card ≤ bound ∧
      ∀ (i : ι) (p : G.Walk (d (i, false)) (d (i, true))), p.IsPath → ∃ v ∈ S, v ∈ p.support := by
  classical
  obtain ⟨f, hf⟩ := main_sets t
  refine ⟨f, fun V ι _ G d => ?_⟩
  have : Fintype ι := Fintype.ofInjective (fun i => d (i, false)) (fun i j h => by
    simpa using d.injective h)
  rcases hf V ι G d with ⟨I, hI, C, hC, hC3⟩ | ⟨S, hS, hh⟩
  · left
    let φ : Fin t ≃ I := (I.equivFinOfCardEq hI).symm
    have hex := fun j : Fin t => conn_path (hC (φ j).1 (φ j).2).1 (hC (φ j).1 (φ j).2).2.1
      (hC (φ j).1 (φ j).2).2.2
    choose P hP hPs using hex
    refine ⟨⟨fun j => (φ j).1, fun i j h => φ.injective (Subtype.ext h)⟩, P, hP, fun v => ?_⟩
    refine ncard_le_two _ ?_
    intro a ha b hb c hc
    rcases hC3 v _ (φ a).2 _ (φ b).2 _ (φ c).2 (hPs a v ha) (hPs b v hb) (hPs c v hc) with h | h | h
    · exact Or.inl (φ.injective (Subtype.ext h))
    · exact Or.inr (Or.inl (φ.injective (Subtype.ext h)))
    · exact Or.inr (Or.inr (φ.injective (Subtype.ext h)))
  · exact Or.inr ⟨S, hS, fun i p _ => hh i _ (walk_conn p) p.start_mem_support p.end_mem_support⟩

end ChenPrescribedParityMarker
