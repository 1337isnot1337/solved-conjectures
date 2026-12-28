import Conjectures.FractionalErdosHajnal
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Classes of finite graphs and χ-boundedness

Definitions: finite graphs with their clique number, chromatic number and fractional chromatic
number, hereditary classes, and (polynomial) boundedness of the chromatic number and of the
fractional chromatic number by a function of the clique number. The fractional chromatic number is
the one of `Conjectures.FractionalErdosHajnal`.
-/

namespace FractionalChiBoundedness

open Finset SimpleGraph FractionalErdosHajnal

/-- A finite simple graph. -/
structure FinGraph where
  /-- The vertex type. -/
  V : Type
  [fin : Finite V]
  /-- The graph. -/
  G : SimpleGraph V

attribute [instance] FinGraph.fin

namespace FinGraph

/-- The clique number. -/
noncomputable def omega (G : FinGraph) : ℕ := G.G.cliqueNum

/-- The chromatic number. It is finite, so it is a natural number. -/
noncomputable def chi (G : FinGraph) : ℕ := G.G.chromaticNumber.toNat

/-- The fractional chromatic number. -/
noncomputable def chif (G : FinGraph) : ℝ := fracChromaticNumber G.G

/-- `G` is isomorphic to an induced subgraph of `H`. -/
def Induced (G H : FinGraph) : Prop := Nonempty (G.G ↪g H.G)

end FinGraph

/-- The class is closed under induced subgraphs (and isomorphism). -/
def IsHereditary (𝒢 : Set FinGraph) : Prop := ∀ H ∈ 𝒢, ∀ G : FinGraph, G.Induced H → G ∈ 𝒢

/-- The chromatic number is bounded by a function of the clique number. -/
def IsChiBounded (𝒢 : Set FinGraph) : Prop := ∃ f : ℕ → ℕ, ∀ G ∈ 𝒢, G.chi ≤ f G.omega

/-- The chromatic number is bounded by a polynomial in the clique number. -/
def IsPolyChiBounded (𝒢 : Set FinGraph) : Prop :=
  ∃ f : Polynomial ℝ, ∀ G ∈ 𝒢, (G.chi : ℝ) ≤ f.eval (G.omega : ℝ)

/-- The fractional chromatic number is bounded by a function of the clique number. -/
def IsFracChiBounded (𝒢 : Set FinGraph) : Prop := ∃ f : ℕ → ℝ, ∀ G ∈ 𝒢, G.chif ≤ f G.omega

/-- The fractional chromatic number is bounded by a polynomial in the clique number. -/
def IsPolyFracChiBounded (𝒢 : Set FinGraph) : Prop :=
  ∃ f : Polynomial ℝ, ∀ G ∈ 𝒢, G.chif ≤ f.eval (G.omega : ℝ)

/-- The class of all induced subgraphs of the graphs in `𝓗`. -/
def inducedClosure (𝓗 : Set FinGraph) : Set FinGraph := {G | ∃ H ∈ 𝓗, G.Induced H}

theorem inducedClosure_hereditary (𝓗 : Set FinGraph) : IsHereditary (inducedClosure 𝓗) :=
  fun _ ⟨K, hK, ⟨f⟩⟩ _ ⟨g⟩ => ⟨K, hK, ⟨f.comp g⟩⟩

namespace FinGraph

theorem Induced.refl (G : FinGraph) : G.Induced G := ⟨Embedding.refl⟩

theorem Induced.trans {G H K : FinGraph} (h : G.Induced H) (h' : H.Induced K) : G.Induced K := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  exact ⟨g.comp f⟩

theorem coe_chi (G : FinGraph) : (G.chi : ℕ∞) = G.G.chromaticNumber := by
  have := Fintype.ofFinite G.V
  exact ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.G.colorable_of_fintype⟩)

theorem chi_le_iff {G : FinGraph} {n : ℕ} : G.chi ≤ n ↔ G.G.Colorable n := by
  rw [← chromaticNumber_le_iff_colorable, ← coe_chi, Nat.cast_le]

theorem Induced.chi_le {G H : FinGraph} (h : G.Induced H) : G.chi ≤ H.chi := by
  obtain ⟨f⟩ := h
  exact chi_le_iff.2 ((chi_le_iff.1 le_rfl).of_hom f.toHom)

theorem Induced.omega_le {G H : FinGraph} (h : G.Induced H) : G.omega ≤ H.omega := by
  obtain ⟨f⟩ := h
  obtain ⟨s, hs⟩ := G.G.exists_isNClique_cliqueNum
  have h1 : H.G.IsClique ((s.map f.toEmbedding : Finset H.V) : Set H.V) := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    exact f.map_rel_iff.2 (hs.isClique ha' hb' fun h => hab (h ▸ rfl))
  have h2 := h1.card_le_cliqueNum
  rwa [card_map, hs.card_eq] at h2

theorem omega_le_chi (G : FinGraph) : G.omega ≤ G.chi := by
  obtain ⟨s, hs⟩ := G.G.exists_isNClique_cliqueNum
  have h := hs.isClique.card_le_of_colorable (chi_le_iff.1 le_rfl)
  rwa [hs.card_eq] at h

theorem chif_le_chi (G : FinGraph) : G.chif ≤ G.chi :=
  fracChromaticNumber_le_of_colorable (chi_le_iff.1 le_rfl)

/-- A weighted family of independent sets that covers every vertex with total weight at least one
bounds the fractional chromatic number. -/
theorem chif_le_of_family {Ω : Type*} [Fintype Ω] (G : FinGraph) (c : Ω → ℝ) (X : Ω → Set G.V)
    (h0 : ∀ i, 0 ≤ c i) (hX : ∀ i, c i ≠ 0 → G.G.IsIndepSet (X i))
    (h1 : ∀ v, 1 ≤ ∑ i, (X i).indicator (fun _ => c i) v) : G.chif ≤ ∑ i, c i := by
  classical
  have := Fintype.ofFinite G.V
  rw [chif, fracChromaticNumber_eq]
  let Y : Ω → Finset G.V := fun i => univ.filter (· ∈ X i)
  refine csInf_le (bddBelow_weights G.G)
    ⟨fun I => ∑ i, if Y i = I then c i else 0, ⟨fun I => ?_, fun I hI => ?_, fun v => ?_⟩, ?_⟩
  · exact sum_nonneg fun i _ => by split_ifs <;> [exact h0 i; exact le_rfl]
  · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hI
    obtain ⟨rfl, hc⟩ : Y i = I ∧ c i ≠ 0 := by simpa using hi
    simpa [Y] using hX i hc
  · refine (h1 v).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq]
    simp [Y, Set.indicator_apply]
  · rw [sum_comm]
    simp

theorem Induced.chif_le {G H : FinGraph} (h : G.Induced H) : G.chif ≤ H.chif := by
  classical
  obtain ⟨f⟩ := h
  have := Fintype.ofFinite H.V
  rw [chif, chif, fracChromaticNumber_eq H.G]
  refine le_csInf ⟨_, exists_fracColoring_of_colorable H.G.colorable_of_fintype⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  refine G.chif_le_of_family w (fun I => f ⁻¹' (I : Set H.V)) hw.1 (fun I hI => ?_) fun v => ?_
  · intro a ha b hb hab h
    exact hw.2.1 I hI ha hb (fun h' => hab (f.injective h')) (f.map_rel_iff.2 h)
  · refine (hw.2.2 (f v)).trans (le_of_eq ?_)
    rw [sum_filter]
    exact sum_congr rfl fun I _ => by simp [Set.indicator_apply]

theorem chi_eq_zero {G : FinGraph} (h : G.omega = 0) : G.chi = 0 := by
  have : IsEmpty G.V := by
    by_contra h'
    rw [not_isEmpty_iff] at h'
    exact cliqueNum_ne_zero_of_finite G.G h
  exact Nat.le_zero.1 (chi_le_iff.2 (Colorable.of_isEmpty _))

theorem chi_le_one {G : FinGraph} (h : G.omega = 1) : G.chi ≤ 1 := by
  classical
  refine chi_le_iff.2 ⟨Coloring.mk (fun _ => 0) fun {u v} huv _ => ?_⟩
  have h1 : G.G.IsClique (({u, v} : Finset G.V) : Set G.V) := by
    simpa [Set.pairwise_insert] using fun _ => ⟨huv, huv.symm⟩
  have h2 := h1.card_le_cliqueNum
  rw [card_pair huv.ne] at h2
  have : G.G.cliqueNum = 1 := h
  omega

/-- Between a clique with `n` vertices and the whole graph there is an induced subgraph with any
given chromatic number between `n` and the chromatic number of the graph. -/
theorem exists_induced_chi_eq (H : FinGraph) {k : ℕ} (h1 : H.omega ≤ k) (h2 : k ≤ H.chi) :
    ∃ G : FinGraph, G.Induced H ∧ G.omega = H.omega ∧ G.chi = k := by
  classical
  have := Fintype.ofFinite H.V
  obtain ⟨C, hC⟩ := H.G.exists_isNClique_cliqueNum
  let sub : Finset H.V → FinGraph := fun W => ⟨W, H.G.induce (W : Set H.V)⟩
  have hsub : ∀ W, (sub W).Induced H := fun W => ⟨Embedding.induce _⟩
  have homega : ∀ W, C ⊆ W → (sub W).omega = H.omega := by
    intro W hW
    refine le_antisymm (hsub W).omega_le ?_
    have hcl : (sub W).G.IsClique ((C.subtype (· ∈ W) : Finset W) : Set W) := by
      intro a ha b hb hab
      exact hC.isClique (mem_subtype.1 ha) (mem_subtype.1 hb) fun h => hab (Subtype.ext h)
    have h := hcl.card_le_cliqueNum
    rwa [card_subtype, filter_true_of_mem fun x hx => hW hx, hC.card_eq] at h
  have huniv : H.Induced (sub univ) :=
    ⟨⟨⟨fun v => ⟨v, mem_univ v⟩, fun _ _ h => congrArg Subtype.val h⟩, Iff.rfl⟩⟩
  obtain ⟨W, hW, hmin⟩ := exists_min_image (univ.filter fun W => C ⊆ W ∧ k ≤ (sub W).chi) card
    ⟨univ, by simpa using h2.trans huniv.chi_le⟩
  simp only [mem_filter, mem_univ, true_and] at hW hmin
  refine ⟨sub W, hsub W, homega W hW.1, le_antisymm ?_ hW.2⟩
  by_cases hWC : W ⊆ C
  · obtain rfl := Subset.antisymm hWC hW.1
    refine le_trans ?_ h1
    refine chi_le_iff.2 ?_
    have h := (sub W).G.colorable_of_fintype
    rwa [show Fintype.card (sub W).V = H.omega from (Fintype.card_coe W).trans hC.card_eq] at h
  obtain ⟨v, hv, hvC⟩ := not_subset.1 hWC
  have hlt : (sub (W.erase v)).chi < k := by
    by_contra! h
    have := hmin (W.erase v) ⟨fun x hx => mem_erase.2 ⟨fun h => hvC (h ▸ hx), hW.1 hx⟩, h⟩
    have := card_erase_lt_of_mem hv
    omega
  obtain ⟨c⟩ := chi_le_iff.1 (Nat.le_sub_one_of_lt hlt)
  have hcol := (Coloring.mk (G := (sub W).G) (fun x : W => if h : (x : H.V) = v then none else
      some (c ⟨x, mem_erase.2 ⟨h, x.2⟩⟩)) fun {x y} hxy he => by
    have hxy' : H.G.Adj x y := hxy
    split_ifs at he with h3 h4 h4
    · exact hxy'.ne (h3.trans h4.symm)
    · exact c.valid (v := ⟨x, mem_erase.2 ⟨h3, x.2⟩⟩) (w := ⟨y, mem_erase.2 ⟨h4, y.2⟩⟩) hxy
        (Option.some_injective _ he)).colorable
  refine chi_le_iff.2 (hcol.mono ?_)
  simp only [Fintype.card_option, Fintype.card_fin]
  omega

end FinGraph

end FractionalChiBoundedness
