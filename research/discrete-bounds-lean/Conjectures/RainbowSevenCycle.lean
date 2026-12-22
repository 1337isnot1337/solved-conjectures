import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Compatible families and cut vertices

A compatible family of edges bounds the palette size from below. These notions
are monotone under taking subgraphs in the appropriate directions. A cycle
cannot have vertices in two sets separated by a single vertex.
-/

namespace RainbowSevenCycle

open SimpleGraph Finset

/-! ## Section 1: Core definitions and fundamental bounds -/

section CoreDefs

variable {V : Type*}

/-- Two edges lie on a common simple cycle of length `ℓ` in `G`. -/
def HasCommonCycle (G : SimpleGraph V) (ℓ : ℕ) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = ℓ ∧ e₁ ∈ c.edges ∧ e₂ ∈ c.edges

/-- A family of edges is `ℓ`-compatible if every two distinct edges lie on a common `ℓ`-cycle. -/
def IsCompatibleFamily (G : SimpleGraph V) (ℓ : ℕ) (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → HasCommonCycle G ℓ e₁ e₂

/-- An edge coloring makes every `ℓ`-cycle rainbow if no `ℓ`-cycle repeats a color. -/
def IsRainbowColoring {α : Type*} (G : SimpleGraph V) (ℓ : ℕ) (col : Sym2 V → α) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length = ℓ →
    ∀ e₁ ∈ c.edges, ∀ e₂ ∈ c.edges, e₁ ≠ e₂ → col e₁ ≠ col e₂

/-- Fundamental inequality `k_ℓ(G) ≤ χ_ℓ(G)`: every rainbow `ℓ`-cycle coloring uses at least
`|F|` distinct colors on any `ℓ`-compatible family `F`. -/
theorem card_le_palette_of_rainbow {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) (ℓ : ℕ) (F : Finset (Sym2 V))
    (hF : IsCompatibleFamily G ℓ F) (col : Sym2 V → α)
    (hcol : IsRainbowColoring G ℓ col) :
    F.card ≤ Fintype.card α := by
  have hinj : Set.InjOn col (F : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    obtain ⟨u, c, hc, hlen, h1, h2⟩ := hF.2 e₁ he₁ e₂ he₂ hne
    exact hcol u c hc hlen e₁ h1 e₂ h2 hne heq
  calc F.card
      = (F.image col).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card α := Finset.card_le_univ _

/-- Subgraph monotonicity for common `ℓ`-cycles. -/
theorem hasCommonCycle_mono {G H : SimpleGraph V} (hGH : G ≤ H) {ℓ : ℕ} {e₁ e₂ : Sym2 V}
    (h : HasCommonCycle G ℓ e₁ e₂) : HasCommonCycle H ℓ e₁ e₂ := by
  obtain ⟨u, c, hc, hlen, h1, h2⟩ := h
  refine ⟨u, c.mapLe hGH, ?_, ?_, ?_, ?_⟩
  · exact hc.mapLe hGH
  · simp [hlen]
  · simpa [SimpleGraph.Walk.edges_map] using h1
  · simpa [SimpleGraph.Walk.edges_map] using h2

/-- Subgraph monotonicity for `ℓ`-compatible families. -/
theorem isCompatibleFamily_mono {G H : SimpleGraph V} (hGH : G ≤ H) {ℓ : ℕ}
    {F : Finset (Sym2 V)} (hF : IsCompatibleFamily G ℓ F) :
    IsCompatibleFamily H ℓ F := by
  refine ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne => hasCommonCycle_mono hGH (hF.2 e₁ h1 e₂ h2 hne)⟩
  exact SimpleGraph.edgeSet_mono hGH (hF.1 e he)

/-- Subgraph anti-monotonicity for rainbow `ℓ`-cycle colorings. -/
theorem isRainbowColoring_anti {α : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) {ℓ : ℕ}
    {col : Sym2 V → α} (hcol : IsRainbowColoring H ℓ col) :
    IsRainbowColoring G ℓ col := by
  intro u c hc hlen e₁ h1 e₂ h2 hne
  exact hcol u (c.mapLe hGH) (hc.mapLe hGH) (by simp [hlen])
    e₁ (by simpa [SimpleGraph.Walk.edges_map] using h1)
    e₂ (by simpa [SimpleGraph.Walk.edges_map] using h2) hne

end CoreDefs

section CutVertex

variable {V : Type*}

private theorem chain_no_cross {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B) (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    ∀ L : List V, L.IsChain G.Adj → (∀ x ∈ L, x ∈ A ∨ x ∈ B) →
      ¬ ((∃ a ∈ L, a ∈ A) ∧ (∃ b ∈ L, b ∈ B))
  | [], _, _, ⟨⟨_, ha, _⟩, _⟩ => by simp at ha
  | [x], _, _, ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ => by
      simp at ha hb
      subst a
      subst b
      exact Set.disjoint_left.mp hAB hA hB
  | x :: y :: rest, hch, hcov, hboth => by
      rw [List.isChain_cons_cons] at hch
      have hsame : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
        rcases hcov x (by simp) with hxA | hxB <;> rcases hcov y (by simp) with hyA | hyB
        · exact .inl ⟨hxA, hyA⟩
        · exact (hno x hxA y hyB hch.1).elim
        · exact (hno y hyA x hxB hch.1.symm).elim
        · exact .inr ⟨hxB, hyB⟩
      apply chain_no_cross hAB hno (y :: rest) hch.2
        (fun w h => hcov w (List.mem_cons_of_mem _ h))
      rcases hboth with ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩
      constructor
      · rcases List.mem_cons.mp ha with rfl | ha'
        · rcases hsame with ⟨_, hyA⟩ | ⟨hxB, _⟩
          · exact ⟨y, List.mem_cons_self, hyA⟩
          · exact False.elim (Set.disjoint_left.mp hAB hA hxB)
        · exact ⟨a, ha', hA⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rcases hsame with ⟨hxA, _⟩ | ⟨_, hyB⟩
          · exact False.elim (Set.disjoint_left.mp hAB hxA hB)
          · exact ⟨y, List.mem_cons_self, hyB⟩
        · exact ⟨b, hb', hB⟩

/-- Delete the cut vertex, rotating the list at that position. The remaining
vertices form a single chain, so all must lie on the same side. -/
theorem cyclic_nodup_no_cross {G : SimpleGraph V} {A B : Set V} {v : V}
    (hAB : Disjoint A B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x = v)
    (L : List V) (hnodup : L.Nodup) (hch : L.IsChain G.Adj)
    (hwrap : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, G.Adj x y) :
    ¬ ((∃ a ∈ L, a ∈ A) ∧ (∃ b ∈ L, b ∈ B)) := by
  by_cases hc : ∀ x ∈ L, x ∈ A ∨ x ∈ B
  · exact chain_no_cross hAB hno L hch hc
  push Not at hc
  obtain ⟨x, hx, hxA, hxB⟩ := hc
  have he := ((hcov x).resolve_left hxA).resolve_left hxB
  subst x
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hx
  have hnd := List.nodup_append.mp hnodup
  have hv1 : v ∉ L₁ := fun h => hnd.2.2 v h v List.mem_cons_self rfl
  have hv2 : v ∉ L₂ := (List.nodup_cons.mp hnd.2.1).1
  have he' : (L₂ ++ L₁).IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hch.right_of_append.tail, hch.left_of_append, ?_⟩
    intro x hx y hy
    apply hwrap x _ y
    · cases L₁ with
      | nil => simp at hy
      | cons => simpa using hy
    · cases L₂ with
      | nil => simp at hx
      | cons => simpa [List.getLast?_append, List.getLast?_cons] using hx
  have hb : ∀ y ∈ L₂ ++ L₁, y ∈ A ∨ y ∈ B := by
    intro y hy
    have hv : y ≠ v := by
      rintro rfl
      exact (List.mem_append.mp hy).elim hv2 hv1
    exact (hcov y).imp_right fun h => h.resolve_right hv
  rintro ⟨⟨a, ha, haA⟩, ⟨b, hb', hbB⟩⟩
  have transfer : ∀ y ∈ L₁ ++ v :: L₂, y ≠ v → y ∈ L₂ ++ L₁ := by
    intro y hy hn
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    exact hy.elim Or.inr fun h => .inl (h.resolve_left hn)
  exact chain_no_cross hAB hno _ he' hb
    ⟨⟨a, transfer a ha (fun h => hxA (h ▸ haA)), haA⟩,
     ⟨b, transfer b hb' (fun h => hxB (h ▸ hbB)), hbB⟩⟩

end CutVertex

end RainbowSevenCycle
