import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic

/-!
# Core definitions for rainbow seven-cycles and exact odd-cycle thresholds

Defines simple `ℓ`-cycles (`IsSimpleCycle`), pairwise edge compatibility (`Compatible`),
compatible edge families (`IsCompatibleFamily`) and `maxCompatible G ℓ` (`k_ℓ(G)`),
rainbow `ℓ`-cycle edge colorings (`IsRainbowColoring`) and `minRainbowColors G ℓ` (`χ_ℓ(G)`),
two-clique edit distance `twoCliqueEditDist G` (`D(G)`),
the extremal functions (`minMaxCompatible`, `minRainbowPalette`, `minMaxCompatibleGe`,
`minRainbowPaletteGe`, `M7`, `chiS7`), and the walk / joint-clique definitions used across
`WALKS.md`, `CLEANING.md`, `PROOF.md`, and `EXACT.md`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section Cycles

variable {V : Type*}

/-- Successor index modulo `ℓ` in `Fin ℓ`. -/
def finNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

/-- The `i`-th edge of a cyclic vertex map `c : Fin ℓ → V`. -/
def cycleEdge {ℓ : ℕ} (c : Fin ℓ → V) (i : Fin ℓ) : Sym2 V :=
  s(c i, c (finNext i))

/-- `IsSimpleCycle G ℓ c` holds when `ℓ ≥ 3`, `c : Fin ℓ → V` is injective,
and consecutive vertices modulo `ℓ` are adjacent in `G`. -/
def IsSimpleCycle (G : SimpleGraph V) (ℓ : ℕ) (c : Fin ℓ → V) : Prop :=
  3 ≤ ℓ ∧ Function.Injective c ∧ ∀ i : Fin ℓ, G.Adj (c i) (c (finNext i))

lemma finNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : finNext i ≠ i := by
  intro h
  have hv : (i.val + 1) % ℓ = i.val := congrArg Fin.val h
  by_cases hi : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hi] at hv
    omega
  · have : i.val + 1 = ℓ := by omega
    rw [this, Nat.mod_self] at hv
    omega

lemma finNext_finNext_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    finNext (finNext i) ≠ i := by
  intro h
  have hv : ((i.val + 1) % ℓ + 1) % ℓ = i.val := congrArg Fin.val h
  have hv2 : (i.val + 2) % ℓ = i.val := by
    have : ((i.val + 1) % ℓ + 1) % ℓ = (i.val + 1 + 1) % ℓ := by
      simp [Nat.add_mod]
    simpa [Nat.add_assoc] using this.symm.trans hv
  by_cases h1 : i.val + 2 < ℓ
  · rw [Nat.mod_eq_of_lt h1] at hv2
    omega
  · have h2 : i.val + 2 - ℓ < ℓ := by omega
    have h3 : (i.val + 2) % ℓ = i.val + 2 - ℓ := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    omega

/-- In a simple `ℓ`-cycle (`ℓ ≥ 3`), the `ℓ` edges are pairwise distinct. -/
lemma cycleEdge_injective {G : SimpleGraph V} {ℓ : ℕ} {c : Fin ℓ → V}
    (hc : IsSimpleCycle G ℓ c) : Function.Injective (cycleEdge c) := by
  rcases hc with ⟨hℓ, hinj, _⟩
  intro i j hij
  rw [cycleEdge, cycleEdge, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have hi : i = finNext j := hinj h1
    have hj : finNext i = j := hinj h2
    rw [hi] at hj
    exact absurd hj (finNext_finNext_ne_self hℓ j)

/-- Every edge of a simple cycle belongs to `G.edgeSet`. -/
lemma cycleEdge_mem_edgeSet {G : SimpleGraph V} {ℓ : ℕ} {c : Fin ℓ → V}
    (hc : IsSimpleCycle G ℓ c) (i : Fin ℓ) : cycleEdge c i ∈ G.edgeSet :=
  hc.2.2 i

/-- Two edges `e₁, e₂` are `ℓ`-compatible in `G` if they lie on a common simple `ℓ`-cycle. -/
def Compatible (G : SimpleGraph V) (ℓ : ℕ) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ c : Fin ℓ → V, IsSimpleCycle G ℓ c ∧
    (∃ i : Fin ℓ, cycleEdge c i = e₁) ∧ (∃ j : Fin ℓ, cycleEdge c j = e₂)

lemma Compatible.symm {G : SimpleGraph V} {ℓ : ℕ} {e₁ e₂ : Sym2 V}
    (h : Compatible G ℓ e₁ e₂) : Compatible G ℓ e₂ e₁ := by
  rcases h with ⟨c, hc, h1, h2⟩
  exact ⟨c, hc, h2, h1⟩

lemma Compatible.mono {G H : SimpleGraph V} (hHG : H ≤ G) {ℓ : ℕ} {e₁ e₂ : Sym2 V}
    (h : Compatible H ℓ e₁ e₂) : Compatible G ℓ e₁ e₂ := by
  rcases h with ⟨c, ⟨hℓ, hinj, hadj⟩, h1, h2⟩
  exact ⟨c, ⟨hℓ, hinj, fun i => hHG (hadj i)⟩, h1, h2⟩

/-- A finite set `F` of edges of `G` is `ℓ`-compatible if every two distinct edges in `F`
lie on a common simple `ℓ`-cycle of `G`. -/
def IsCompatibleFamily [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → Compatible G ℓ e₁ e₂

lemma IsCompatibleFamily.empty [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    IsCompatibleFamily G ℓ ∅ :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩

lemma IsCompatibleFamily.mono [Fintype V] {G H : SimpleGraph V} (hHG : H ≤ G)
    {ℓ : ℕ} {F : Finset (Sym2 V)} (hF : IsCompatibleFamily H ℓ F) :
    IsCompatibleFamily G ℓ F := by
  refine ⟨hF.1.trans (SimpleGraph.edgeFinset_mono hHG), ?_⟩
  intro e₁ h1 e₂ h2 hne
  exact (hF.2 e₁ h1 e₂ h2 hne).mono hHG

/-- `maxCompatible G ℓ` (`k_ℓ(G)`) is the maximum size of an `ℓ`-compatible edge family in `G`. -/
noncomputable def maxCompatible [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  (G.edgeFinset.powerset.filter (IsCompatibleFamily G ℓ)).sup Finset.card

lemma card_le_maxCompatible [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {F : Finset (Sym2 V)}
    (hF : IsCompatibleFamily G ℓ F) : F.card ≤ maxCompatible G ℓ := by
  apply Finset.le_sup (f := Finset.card)
  simp [Finset.mem_powerset, hF, hF.1]

lemma exists_maxCompatible_family [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ F : Finset (Sym2 V), IsCompatibleFamily G ℓ F ∧ F.card = maxCompatible G ℓ := by
  have hne : (G.edgeFinset.powerset.filter (IsCompatibleFamily G ℓ)).Nonempty :=
    ⟨∅, by simp [IsCompatibleFamily.empty]⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hFmem
  exact ⟨F, hFmem.2, hFmax.symm⟩

lemma maxCompatible_mono [Fintype V] {G H : SimpleGraph V} (hHG : H ≤ G) (ℓ : ℕ) :
    maxCompatible H ℓ ≤ maxCompatible G ℓ := by
  obtain ⟨F, hF, hcard⟩ := exists_maxCompatible_family H ℓ
  rw [← hcard]
  exact card_le_maxCompatible (hF.mono hHG)

lemma maxCompatible_le_edgeFinset_card [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    maxCompatible G ℓ ≤ G.edgeFinset.card := by
  obtain ⟨F, hF, hcard⟩ := exists_maxCompatible_family G ℓ
  rw [← hcard]
  exact Finset.card_le_card hF.1

/-- An edge coloring `col : Sym2 V → C` is rainbow for `ℓ`-cycles if every simple `ℓ`-cycle
in `G` receives `ℓ` pairwise distinct colors on its edges. -/
def IsRainbowColoring (G : SimpleGraph V) (ℓ : ℕ) (C : Type*) (col : Sym2 V → C) : Prop :=
  ∀ c : Fin ℓ → V, IsSimpleCycle G ℓ c → Function.Injective (fun i => col (cycleEdge c i))

lemma IsRainbowColoring.anti {G H : SimpleGraph V} (hHG : H ≤ G) {ℓ : ℕ} {C : Type*}
    {col : Sym2 V → C} (hcol : IsRainbowColoring G ℓ C col) :
    IsRainbowColoring H ℓ C col := by
  intro c ⟨hℓ, hinj, hadj⟩
  exact hcol c ⟨hℓ, hinj, fun i => hHG (hadj i)⟩

/-- Every finite graph admits a rainbow coloring with `Fintype.card (Sym2 V)` colors. -/
lemma exists_rainbowColoring [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ (m : ℕ) (col : Sym2 V → Fin m), IsRainbowColoring G ℓ (Fin m) col := by
  refine ⟨Fintype.card (Sym2 V), Fintype.equivFin (Sym2 V), ?_⟩
  intro c hc
  exact (Fintype.equivFin (Sym2 V)).injective.comp (cycleEdge_injective hc)

/-- `minRainbowColors G ℓ` (`χ_ℓ(G)`) is the least palette size admitting a rainbow `ℓ`-cycle coloring. -/
noncomputable def minRainbowColors [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ col : Sym2 V → Fin m, IsRainbowColoring G ℓ (Fin m) col}

lemma minRainbowColors_le_of_coloring [Fintype V] {G : SimpleGraph V} {ℓ m : ℕ}
    {col : Sym2 V → Fin m} (hcol : IsRainbowColoring G ℓ (Fin m) col) :
    minRainbowColors G ℓ ≤ m :=
  Nat.sInf_le ⟨col, hcol⟩

lemma exists_minRainbowColoring [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ col : Sym2 V → Fin (minRainbowColors G ℓ),
      IsRainbowColoring G ℓ (Fin (minRainbowColors G ℓ)) col := by
  have hne : {m : ℕ | ∃ col : Sym2 V → Fin m, IsRainbowColoring G ℓ (Fin m) col}.Nonempty := by
    obtain ⟨m, col, hcol⟩ := exists_rainbowColoring G ℓ
    exact ⟨m, col, hcol⟩
  exact Nat.sInf_mem hne

lemma minRainbowColors_mono [Fintype V] {G H : SimpleGraph V} (hHG : H ≤ G) (ℓ : ℕ) :
    minRainbowColors H ℓ ≤ minRainbowColors G ℓ := by
  obtain ⟨col, hcol⟩ := exists_minRainbowColoring G ℓ
  exact minRainbowColors_le_of_coloring (hcol.anti hHG)

/-- Fundamental inequality `k_ℓ(G) ≤ χ_ℓ(G)`: any rainbow `ℓ`-cycle coloring must assign
distinct colors to every pair of edges in an `ℓ`-compatible family. -/
theorem maxCompatible_le_minRainbowColors [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    maxCompatible G ℓ ≤ minRainbowColors G ℓ := by
  obtain ⟨F, hF, hFcard⟩ := exists_maxCompatible_family G ℓ
  obtain ⟨col, hcol⟩ := exists_minRainbowColoring G ℓ
  rw [← hFcard]
  have hinj : Set.InjOn col (F : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    obtain ⟨c, hc, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hF.2 e₁ h1 e₂ h2 hne
    have hij : i = j := hcol c hc (by simpa [hi, hj] using heq)
    exact hne (hi.symm.trans ((congrArg (cycleEdge c) hij).trans hj))
  calc
    F.card = (F.image col).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = minRainbowColors G ℓ := by simp

end Cycles

section EditDistance

variable {V : Type*} [Fintype V]

/-- The simple graph consisting of two vertex-disjoint cliques on `A` and `Aᶜ`. -/
def twoCliqueGraph (A : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∉ A ∧ v ∉ A))
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ => Or.inl ⟨hv, hu⟩) (fun ⟨hu, hv⟩ => Or.inr ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Number of edge additions and deletions between `G` and the two-clique graph on `(A, Aᶜ)`. -/
noncomputable def editDistToTwoCliques (G : SimpleGraph V) (A : Finset V) : ℕ :=
  (symmDiff G.edgeFinset (twoCliqueGraph A).edgeFinset).card

/-- `twoCliqueEditDist G` (`D(G)`) is the minimum number of edge edits making `G`
a vertex-disjoint union of two cliques on `V` (part sizes free). -/
noncomputable def twoCliqueEditDist (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ A : Finset V, editDistToTwoCliques G A = d}

lemma twoCliqueEditDist_le (G : SimpleGraph V) (A : Finset V) :
    twoCliqueEditDist G ≤ editDistToTwoCliques G A :=
  Nat.sInf_le ⟨A, rfl⟩

lemma exists_min_twoCliqueEditDist (G : SimpleGraph V) :
    ∃ A : Finset V, editDistToTwoCliques G A = twoCliqueEditDist G :=
  Nat.sInf_mem (s := {d : ℕ | ∃ A : Finset V, editDistToTwoCliques G A = d})
    ⟨editDistToTwoCliques G ∅, ∅, rfl⟩

end EditDistance

section ExtremalFunctions

/-- `minMaxCompatible n e ℓ` (`M_ℓ(n, e)`): minimum of `k_ℓ(G)` over `n`-vertex graphs with `e` edges. -/
noncomputable def minMaxCompatible (n e ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = e ∧ maxCompatible G ℓ = k}

/-- `minRainbowPalette n e ℓ` (`χ_S(n, e, C_ℓ)`): minimum of `χ_ℓ(G)` over `n`-vertex graphs with `e` edges. -/
noncomputable def minRainbowPalette (n e ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = e ∧ minRainbowColors G ℓ = k}

/-- Minimum of `k_ℓ(G)` over `n`-vertex graphs with at least `E` edges (`EXACT.md`). -/
noncomputable def minMaxCompatibleGe (n E ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card ∧ maxCompatible G ℓ = k}

/-- Minimum of `χ_ℓ(G)` over `n`-vertex graphs with at least `E` edges (`EXACT.md`). -/
noncomputable def minRainbowPaletteGe (n E ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card ∧ minRainbowColors G ℓ = k}

/-- Shorthand `M(n, e)` for length `7`. -/
noncomputable def M7 (n e : ℕ) : ℕ := minMaxCompatible n e 7

/-- Shorthand `χ_S(n, e, C_7)` for length `7`. -/
noncomputable def chiS7 (n e : ℕ) : ℕ := minRainbowPalette n e 7

theorem minMaxCompatible_le_minRainbowPalette {n e ℓ : ℕ}
    (hne : ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = e) :
    minMaxCompatible n e ℓ ≤ minRainbowPalette n e ℓ := by
  have hne' : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.edgeFinset.card = e ∧ minRainbowColors G ℓ = k}.Nonempty := by
    obtain ⟨G, hG⟩ := hne
    exact ⟨minRainbowColors G ℓ, G, hG, rfl⟩
  obtain ⟨G, hG, hmin⟩ := Nat.sInf_mem hne'
  unfold minMaxCompatible minRainbowPalette
  rw [← hmin]
  exact le_trans (Nat.sInf_le ⟨G, hG, rfl⟩) (maxCompatible_le_minRainbowColors G ℓ)

theorem minMaxCompatibleGe_le_minRainbowPaletteGe {n E ℓ : ℕ}
    (hne : ∃ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card) :
    minMaxCompatibleGe n E ℓ ≤ minRainbowPaletteGe n E ℓ := by
  have hne' : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      E ≤ G.edgeFinset.card ∧ minRainbowColors G ℓ = k}.Nonempty := by
    obtain ⟨G, hG⟩ := hne
    exact ⟨minRainbowColors G ℓ, G, hG, rfl⟩
  obtain ⟨G, hG, hmin⟩ := Nat.sInf_mem hne'
  unfold minMaxCompatibleGe minRainbowPaletteGe
  rw [← hmin]
  exact le_trans (Nat.sInf_le ⟨G, hG, rfl⟩) (maxCompatible_le_minRainbowColors G ℓ)

end ExtremalFunctions

section WalkDefs

variable {V : Type*} [Fintype V]

/-- Presence of a 2-walk between `u` and `v` in `G`. -/
def HasWalk2 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ z : V, G.Adj u z ∧ G.Adj z v

/-- Presence of a 3-walk between `u` and `v` in `G`. -/
def HasWalk3 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v

/-- A joint clique in `G` (`WALKS.md` §1): every pair (including a vertex with itself)
admits walks of lengths both 2 and 3 in the ambient graph `G`. -/
def IsJointClique (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, HasWalk2 G u v ∧ HasWalk3 G u v

/-- The auxiliary compatibility graph `Γ` on `V`: distinct vertices joined by a 2-walk or 3-walk. -/
def gammaGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (HasWalk2 G u v ∨ HasWalk3 G u v)
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun ⟨z, h1, h2⟩ => Or.inl ⟨z, h2.symm, h1.symm⟩)
      (fun ⟨x, y, h1, h2, h3⟩ => Or.inr ⟨y, x, h3.symm, h2.symm, h1.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Two edges `e₁, e₂` lie on a common closed 7-walk in `G`. -/
def OnClosedSevenWalk (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ w : Fin 7 → V,
    (∀ i : Fin 7, G.Adj (w i) (w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩)) ∧
    (∃ i : Fin 7, s(w i, w ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₁) ∧
    (∃ j : Fin 7, s(w j, w ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = e₂)

/-- A walk of length `r` represented as a function `Fin (r + 1) → V`. -/
def IsWalkOfLen (G : SimpleGraph V) (r : ℕ) (w : Fin (r + 1) → V) : Prop :=
  ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)

/-- The finite set of undirected edges traversed by a walk `w : Fin (r + 1) → V`. -/
noncomputable def walkEdgeFinset {r : ℕ} (w : Fin (r + 1) → V) : Finset (Sym2 V) :=
  Finset.univ.image (fun i : Fin r => s(w i.castSucc, w i.succ))

/-- Number of walks of length `r` from `u` to `v` in `G`. -/
noncomputable def walkCount (G : SimpleGraph V) (r : ℕ) (u v : V) : ℕ :=
  (Finset.univ.filter (fun w : Fin (r + 1) → V =>
    IsWalkOfLen G r w ∧ w 0 = u ∧ w (Fin.last r) = v)).card

/-- The walk-to-simple-7-cycle cleaning assertion proved in `CLEANING.md`. -/
def WalkToCycleCleaningProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
      ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, e₁ ≠ e₂ →
        OnClosedSevenWalk H e₁ e₂ → Compatible G 7 e₁ e₂

end WalkDefs

end RainbowSevenCycle
