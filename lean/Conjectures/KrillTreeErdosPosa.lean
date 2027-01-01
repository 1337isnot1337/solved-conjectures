import Conjectures.KrillTreeErdosPosa.TheoremB
import Conjectures.KrillTreeErdosPosa.TheoremD

/-!
# Trees, the `κ`-Erdős–Pósa property and the first `ω`-Erdős cardinal

Formalization of the results in `results/krill-tree-erdos-posa`, which answer Problems 1.13, 1.16,
1.17, 1.18 and 1.21 of T. Krill, *The Erdős–Pósa property for infinite graphs*. The main theorems
are `theoremA`, `theoremB`, `theoremC`, `theoremD_one`, `theoremD_two` and `theoremD_three`. This
file derives the answers to the problems. All vertex sets and cardinals belong to one universe `u`.

`Arrow κ` is the partition relation `κ → (ω)^{<ω}_2`, and `IsErdosCardinal lam` says that `lam` is
the least cardinal with this relation, the first `ω`-Erdős cardinal `κ(ω)`.
-/

universe u

namespace KrillTreeErdosPosa

open Cardinal SimpleGraph

/-- The partition relation fails for `κ` exactly if `κ` is smaller than the first `ω`-Erdős cardinal
or there is no such cardinal. -/
theorem not_arrow_iff {κ : Cardinal.{u}} :
    ¬ Arrow κ ↔ ∀ lam, IsErdosCardinal lam → κ < lam := by
  refine ⟨fun h lam hlam => not_le.1 fun hle => h (hlam.1.mono hle), fun h h' => ?_⟩
  obtain ⟨lam, hlam, hle⟩ := exists_isErdosCardinal h'
  exact (h lam hlam).not_ge hle

/-- **Problem 1.13** at one cardinal: there is a tree without the `κ`-EPP exactly for `κ < κ(ω)`. -/
theorem problem_1_13 {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ ¬ KappaEPP κ G) ↔
      ∀ lam, IsErdosCardinal lam → κ < lam :=
  ((theoremA hκ).out 5 1).trans not_arrow_iff

/-- **Problem 1.16** at one cardinal: there is a tree of size `κ` that is not a proper subgraph of
itself exactly for `κ < κ(ω)`. -/
theorem problem_1_16 {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ ¬ ProperSelf G) ↔
      ∀ lam, IsErdosCardinal lam → κ < lam :=
  ((theoremA hκ).out 6 1).trans not_arrow_iff

/-- **Problem 1.17** at one cardinal: there are `κ` trees of size at most `κ`, none of which embeds
in another, exactly for `κ < κ(ω)`. -/
theorem problem_1_17 {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) ≤ κ) ∧
      (∀ i, (G i).IsTree) ∧ Antichain G) ↔ ∀ lam, IsErdosCardinal lam → κ < lam := by
  rw [← not_arrow_iff]
  refine ⟨fun ⟨_, _, _, h1, h2⟩ h => not_antichain_of_arrow h h1 h2, fun h => ?_⟩
  obtain ⟨V, G, h1, h2, -, h3⟩ := exists_antichain hκ h
  exact ⟨V, G, fun i => (h1 i).le, h2, h3⟩

/-- **Problem 1.18** for Problem 1.13: requiring rayless trees changes nothing. -/
theorem problem_1_18_epp {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ ¬ KappaEPP κ G) ↔
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ ¬ KappaEPP κ G :=
  (theoremA hκ).out 4 5

/-- **Problem 1.18** for Problem 1.17: requiring rayless trees changes nothing. -/
theorem problem_1_18_antichain {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) ≤ κ) ∧
      (∀ i, (G i).IsTree) ∧ (∀ i, Rayless (G i)) ∧ Antichain G) ↔
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) ≤ κ) ∧
        (∀ i, (G i).IsTree) ∧ Antichain G := by
  refine ⟨fun ⟨V, G, h1, h2, _, h3⟩ => ⟨V, G, h1, h2, h3⟩, fun h => ?_⟩
  obtain ⟨V, G, h1, h2, h3, h4⟩ := exists_antichain hκ
    (not_arrow_iff.2 ((problem_1_17 hκ).1 h))
  exact ⟨V, G, fun i => (h1 i).le, h2, h3, h4⟩

/-- **Problem 1.18** for Problem 1.16: if the first `ω`-Erdős cardinal `lam` exists, every
uncountable cardinal below `lam` is the size of a tree that is not a proper subgraph of itself, but
for some strongly inaccessible `ρ < lam` every rayless tree of size at least `ρ` is a proper subgraph
of itself. -/
theorem problem_1_18_properSelf {lam : Cardinal.{u}} (hlam : IsErdosCardinal lam) :
    (∀ κ < lam, ℵ₀ < κ →
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ ¬ ProperSelf G) ∧
    ∃ ρ < lam, ρ.IsInaccessible ∧
      ∀ (V : Type u) (G : SimpleGraph V), G.IsTree → Rayless G → ρ ≤ #V → ProperSelf G := by
  refine ⟨fun κ hκ hκ' => (problem_1_16 hκ'.le).2 fun lam' h => ?_, ?_⟩
  · rwa [h.unique hlam]
  · obtain ⟨ρ, hρ, hlt⟩ := theoremB_lt hlam
    exact ⟨ρ, hlt, theoremB_isInaccessible hρ, fun V G h1 h2 h3 =>
      properSelf_of_RV hρ.1.1 hρ.1.2.1 (rv_iff.1 hρ.1.2.2) h1 h2 h3⟩

/-- Problem 1.13 has a positive answer if and only if there is no `ω`-Erdős cardinal. -/
theorem problem_1_13_iff :
    (∀ κ : Cardinal.{u}, ℵ₀ < κ →
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ ¬ KappaEPP κ G) ↔
      ¬ ∃ lam : Cardinal.{u}, IsErdosCardinal lam := by
  refine ⟨fun h ⟨lam, hlam⟩ => ?_, fun h κ hκ => (problem_1_13 hκ.le).2 fun lam hlam =>
    absurd ⟨lam, hlam⟩ h⟩
  exact ((problem_1_13 hlam.aleph0_lt.le).1 (h lam hlam.aleph0_lt) lam hlam).false

/-- Problem 1.16 has a positive answer if and only if there is no `ω`-Erdős cardinal. -/
theorem problem_1_16_iff :
    (∀ κ : Cardinal.{u}, ℵ₀ < κ →
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ ¬ ProperSelf G) ↔
      ¬ ∃ lam : Cardinal.{u}, IsErdosCardinal lam := by
  refine ⟨fun h ⟨lam, hlam⟩ => ?_, fun h κ hκ => (problem_1_16 hκ.le).2 fun lam hlam =>
    absurd ⟨lam, hlam⟩ h⟩
  exact ((problem_1_16 hlam.aleph0_lt.le).1 (h lam hlam.aleph0_lt) lam hlam).false

/-- Problem 1.17 has a positive answer if and only if there is no `ω`-Erdős cardinal. -/
theorem problem_1_17_iff :
    (∀ κ : Cardinal.{u}, ℵ₀ < κ →
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) ≤ κ) ∧
        (∀ i, (G i).IsTree) ∧ Antichain G) ↔
      ¬ ∃ lam : Cardinal.{u}, IsErdosCardinal lam := by
  refine ⟨fun h ⟨lam, hlam⟩ => ?_, fun h κ hκ => (problem_1_17 hκ.le).2 fun lam hlam =>
    absurd ⟨lam, hlam⟩ h⟩
  exact ((problem_1_17 hlam.aleph0_lt.le).1 (h lam hlam.aleph0_lt) lam hlam).false

/-- **Problem 1.21.** For infinite cardinals `μ < κ`, among graphs of size `κ`, neither of the
`κ`-EPP and the `μ`-EPP implies the other, and neither of the `κ`-EPP and the EPP implies the
other. -/
theorem problem_1_21 {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    (∃ (V : Type u) (G : SimpleGraph V), #V = κ ∧ KappaEPP κ G ∧ ¬ KappaEPP μ G ∧ ¬ EPP G) ∧
      ∃ (V : Type u) (G : SimpleGraph V), #V = κ ∧ KappaEPP μ G ∧ EPP G ∧ ¬ KappaEPP κ G := by
  refine ⟨theoremD_one hμ hμκ, ?_⟩
  obtain ⟨V, G, h1, h2, h3, h4⟩ := theoremD_two hμ hμκ
  exact ⟨V, G, h1, h3 μ hμ le_rfl, h2, h4⟩

/-- **Problem 1.21**, the finite property: some countably infinite graph has the `ℵ₀`-EPP but not
the EPP. -/
theorem problem_1_21_finite :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ₀ ∧ KappaEPP ℵ₀ G ∧ ¬ EPP G := by
  refine ⟨_, allCycles, ?_, theoremD_three⟩
  have : Infinite (Σ n : ULift.{u} ℕ, ULift.{u} (Fin (n.down + 3))) :=
    Infinite.of_injective (fun n : ℕ => ⟨⟨n⟩, ⟨0⟩⟩) fun a b h =>
      congrArg ULift.down (congrArg Sigma.fst h)
  exact mk_eq_aleph0 _

/-- Theorem C for `μ = ℵ₀`: for every uncountable `κ` there is a rayless tree of size `κ` that has
the `κ`-EPP but neither the `ℵ₀`-EPP nor the EPP. -/
theorem theoremC_aleph0 {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ #V = κ ∧ KappaEPP κ G ∧
      ¬ KappaEPP ℵ₀ G ∧ ¬ EPP G :=
  theoremC le_rfl hκ not_arrow_aleph0

/-- For trees the examples of Theorem C exist for given infinite `μ < κ` exactly if `μ < κ(ω)`. -/
theorem tree_separation_iff {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ KappaEPP κ G ∧
      ¬ KappaEPP μ G ∧ ¬ EPP G) ↔ ∀ lam, IsErdosCardinal lam → μ < lam := by
  rw [← not_arrow_iff]
  refine ⟨fun ⟨_, _, h1, _, _, h2, _⟩ h => h2 (kappaEPP_of_arrow h h1), fun h => ?_⟩
  obtain ⟨V, G, h1, -, h2, h3⟩ := theoremC hμ hμκ h
  exact ⟨V, G, h1, h2, h3⟩

end KrillTreeErdosPosa

namespace KrillTreeErdosPosa

open Cardinal SimpleGraph

/-- If `𝔯` exists, every rayless tree of size at least `𝔯` is a proper subgraph of itself. -/
theorem properSelf_of_isFirstRV {ρ : Cardinal.{u}} (hρ : IsFirstRV ρ) {V : Type u}
    {G : SimpleGraph V} (hG : G.IsTree) (hr : Rayless G) (hV : ρ ≤ #V) : ProperSelf G :=
  properSelf_of_RV hρ.1.1 hρ.1.2.1 (rv_iff.1 hρ.1.2.2) hG hr hV

/-- **Problem 1.21** for infinite `μ < κ`: the three properties are not
equivalent for all graphs of size at least `κ`. -/
theorem problem_1_21_not_equivalent {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    ¬ ∀ (V : Type u) (G : SimpleGraph V), κ ≤ #V →
      (KappaEPP κ G ↔ KappaEPP μ G) ∧ (KappaEPP μ G ↔ EPP G) := by
  intro h
  obtain ⟨V, G, h1, h2, h3, -⟩ := (problem_1_21 hμ hμκ).1
  exact h3 ((h V G h1.ge).1.1 h2)

/-- For every infinite `κ`, some graph of size `κ` has the `κ`-EPP but fails the finite EPP. -/
theorem exists_kappaEPP_not_EPP {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = κ ∧ KappaEPP κ G ∧ ¬ EPP G := by
  rcases hκ.eq_or_lt with h | h
  · subst κ
    exact problem_1_21_finite
  obtain ⟨V, G, hV, hk, -, hn⟩ := (problem_1_21 le_rfl h).1
  exact ⟨V, G, hV, hk, hn⟩

/-- **Problem 1.21** for all infinite `μ ≤ κ`, including `μ = κ`. -/
theorem problem_1_21_not_equivalent_le {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ ≤ κ) :
    ¬ ∀ (V : Type u) (G : SimpleGraph V), κ ≤ #V →
      (KappaEPP κ G ↔ KappaEPP μ G) ∧ (KappaEPP μ G ↔ EPP G) := by
  intro h
  obtain ⟨V, G, hV, hk, hn⟩ := exists_kappaEPP_not_EPP (hμ.trans hμκ)
  obtain ⟨h₁, h₂⟩ := h V G hV.ge
  exact hn (h₂.mp (h₁.mp hk))

end KrillTreeErdosPosa
