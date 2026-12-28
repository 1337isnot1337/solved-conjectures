import Conjectures.GemHomThreshold.VC
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Positive homomorphism thresholds: definitions and odd closed walks

The homomorphism threshold of a pair of families of graphs, the families `{C₃, C₅, …, C_ℓ}`, the
odd girth, and the passage between odd cycles and odd closed walks. The threshold of a single
graph and the VC-dimension of a graph are those of `Conjectures.GemHomThreshold`.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

export GemHomThreshold (homSet homThreshold graphVCDim vcHomSet vcHomThreshold)

/-! ## Definitions -/

/-- A family of graphs. -/
abbrev Family := Set (Σ W : Type, SimpleGraph W)

/-- `G` contains no member of the family as a subgraph. -/
def FreeOf {V : Type*} (𝓕 : Family) (G : SimpleGraph V) : Prop := ∀ K ∈ 𝓕, K.2.Free G

/-- The family with the single member `H`. -/
def single {W : Type} (H : SimpleGraph W) : Family := {⟨W, H⟩}

/-- The family `𝒞_ℓ` of all odd cycles of length at most `ℓ`. -/
def oddCycles (ℓ : ℕ) : Family := {K | ∃ k, Odd k ∧ 3 ≤ k ∧ k ≤ ℓ ∧ K = ⟨Fin k, cycleGraph k⟩}

/-- The numbers `α ≥ 0` for which one finite `𝓕₂`-free graph `F` receives a homomorphism from
every finite `𝓕₁`-free graph `G` with minimum degree at least `α |G|`. -/
def famHomSet (𝓕₁ 𝓕₂ : Family) : Set ℝ :=
  {α | 0 ≤ α ∧ ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), FreeOf 𝓕₂ F ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], FreeOf 𝓕₁ G →
      α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F)}

/-- The homomorphism threshold `δ_hom(𝓕₁; 𝓕₂)`. -/
noncomputable def famHomThreshold (𝓕₁ 𝓕₂ : Family) : ℝ := sInf (famHomSet 𝓕₁ 𝓕₂)

/-- `g` is the length of a shortest odd cycle of `G`. -/
def IsOddGirth {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  IsLeast {n | Odd n ∧ ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = n} g

/-- `G` has no odd closed walk of length at most `n`. -/
def NoOdd {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ (a : V) (w : G.Walk a a), Odd w.length → n < w.length

/-! ## Elementary facts -/

theorem freeOf_single {V : Type*} {W : Type} {H : SimpleGraph W} {G : SimpleGraph V} :
    FreeOf (single H) G ↔ H.Free G := by
  simp [FreeOf, single]

/-- The threshold of `H` is the threshold of the pair `{H}, {H}`. -/
theorem famHomThreshold_single {W : Type} (H : SimpleGraph W) :
    famHomThreshold (single H) (single H) = homThreshold H := by
  simp only [famHomThreshold, famHomSet, freeOf_single, homThreshold, homSet]

/-- A walk whose bypass has the other parity contains an odd cycle that is not longer. -/
theorem bypass_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (Odd p.bypass.length ↔ Odd p.length) ∨
      ∃ (b : V) (c : G.Walk b b), c.IsCycle ∧ Odd c.length ∧ c.length ≤ p.length := by
  induction p with
  | nil => exact .inl Iff.rfl
  | @cons u v w h p ih =>
    rcases ih with ih | ⟨b, c, h1, h2, h3⟩
    swap
    · exact .inr ⟨b, c, h1, h2, h3.trans (by simp)⟩
    simp only [Walk.bypass]
    split_ifs with hs
    · have hl := congrArg Walk.length (p.bypass.take_spec hs)
      rw [Walk.length_append] at hl
      by_cases hq : Odd (p.bypass.takeUntil u hs).length
      · left
        rw [Walk.length_cons, Nat.odd_add_one, ← ih, ← hl]
        grind
      · right
        refine ⟨u, .cons h (p.bypass.takeUntil u hs), (Walk.cons_isCycle_iff _ _).2
          ⟨p.bypass_isPath.takeUntil hs, fun he => hq ?_⟩, ?_, ?_⟩
        · rw [(p.bypass_isPath.takeUntil hs).length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)]
          exact odd_one
        · rw [Walk.length_cons]
          exact Nat.odd_add_one.2 hq
        · have := p.length_bypass_le_length
          simp only [Walk.length_cons]
          omega
    · left
      simp only [Walk.length_cons, Nat.odd_add_one, ih]

/-- An odd closed walk contains an odd cycle that is not longer. -/
theorem exists_odd_cycle {V : Type*} {G : SimpleGraph V} {a : V} (w : G.Walk a a)
    (hw : Odd w.length) :
    ∃ (b : V) (c : G.Walk b b), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  classical
  refine (bypass_parity w).resolve_left fun h => ?_
  have := h.2 hw
  rw [Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 w.bypass_isPath)] at this
  simp at this

theorem NoOdd.mono {V : Type*} {G : SimpleGraph V} {m n : ℕ} (h : NoOdd G n) (hm : m ≤ n) :
    NoOdd G m := fun a w hw => hm.trans_lt (h a w hw)

theorem NoOdd.of_hom {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W} {n : ℕ}
    (h : NoOdd F n) (f : G →g F) : NoOdd G n := fun a w hw => by
  simpa using h _ (w.map f) (by simpa using hw)

theorem noOdd_iff_cycle {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    NoOdd G n ↔ ∀ (a : V) (w : G.Walk a a), w.IsCycle → Odd w.length → n < w.length := by
  refine ⟨fun h a w _ hw => h a w hw, fun h a w hw => ?_⟩
  obtain ⟨b, c, h1, h2, h3⟩ := exists_odd_cycle w hw
  exact (h b c h1 h2).trans_le h3

theorem IsOddGirth.odd {V : Type*} {G : SimpleGraph V} {g : ℕ} (h : IsOddGirth G g) : Odd g :=
  h.1.1

theorem IsOddGirth.three_le {V : Type*} {G : SimpleGraph V} {g : ℕ} (h : IsOddGirth G g) :
    3 ≤ g := by
  obtain ⟨_, a, w, hw, rfl⟩ := h.1
  exact hw.three_le_length

theorem isOddGirth_iff {V : Type*} {G : SimpleGraph V} {g : ℕ} : IsOddGirth G g ↔
    Odd g ∧ (∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = g) ∧ NoOdd G (g - 1) := by
  constructor
  · intro h
    refine ⟨h.odd, h.1.2, noOdd_iff_cycle.2 fun a w hc hw => ?_⟩
    have := h.2 ⟨hw, a, w, hc, rfl⟩
    have := h.three_le
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro n ⟨hn, a, w, -, rfl⟩
    have := h3 a w hn
    omega

/-- Every non-bipartite graph has an odd girth. -/
theorem exists_isOddGirth {V : Type*} {G : SimpleGraph V} (h : ¬ G.Colorable 2) :
    ∃ g, IsOddGirth G g := by
  classical
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨a, w, hw⟩ := h
  obtain ⟨b, c, h1, h2, -⟩ := exists_odd_cycle w (Nat.not_even_iff_odd.1 hw)
  have hne : ∃ n, Odd n ∧ ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = n :=
    ⟨_, h2, b, c, h1, rfl⟩
  exact ⟨Nat.find hne, Nat.find_spec hne, fun n hn => Nat.find_min' hne hn⟩

/-- A graph is `𝒞_ℓ`-free if and only if it has no odd closed walk of length at most `ℓ`. -/
theorem freeOf_oddCycles {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} :
    FreeOf (oddCycles ℓ) G ↔ NoOdd G ℓ := by
  rw [noOdd_iff_cycle]
  constructor
  · intro h a w hc hw
    by_contra hl
    exact h _ ⟨w.length, hw, hc.three_le_length, not_lt.1 hl, rfl⟩
      ((cycleGraph_isContained_iff hc.three_le_length).2 ⟨a, w, hc, rfl⟩)
  · rintro h _ ⟨k, hk, h3, hl, rfl⟩ hc
    obtain ⟨a, w, h1, rfl⟩ := (cycleGraph_isContained_iff h3).1 hc
    exact absurd (h a w h1 hk) (by omega)

/-- A graph without odd closed walks of length at most the odd girth of `H` is `H`-free. -/
theorem free_of_noOdd {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {g : ℕ}
    (hH : IsOddGirth H g) (hG : NoOdd G g) : H.Free G := by
  rintro ⟨f⟩
  obtain ⟨a, w, -, hw⟩ := hH.1.2
  have := hG _ (w.map f.toHom) (by simpa [hw] using hH.odd)
  simp [hw] at this

end HomomorphismThresholdPositivity
