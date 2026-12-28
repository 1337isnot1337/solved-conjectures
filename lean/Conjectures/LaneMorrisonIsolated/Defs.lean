import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Proper rainbow forcing and saturation: definitions

An edge-colouring of a graph on `V` is a function on `Sym2 V`; its values outside the edge set are
never used.  Copies are subgraphs, with no inducedness requirement.
-/

namespace LaneMorrisonIsolated

open SimpleGraph

/-- The colouring `c` is proper on `G`: two different edges at a vertex get different colours. -/
def IsProper {V C : Type*} (G : SimpleGraph V) (c : Sym2 V → C) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- The map `φ` is a rainbow copy of `H` in `G`: it is injective, it sends edges to edges, and
the images of different edges of `H` have different colours. -/
structure IsRainbowCopy {V W C : Type*} (G : SimpleGraph V) (c : Sym2 V → C)
    (H : SimpleGraph W) (φ : W → V) : Prop where
  inj : Function.Injective φ
  adj : ∀ ⦃a b⦄, H.Adj a b → G.Adj (φ a) (φ b)
  rainbow : ∀ ⦃a b a' b'⦄, H.Adj a b → H.Adj a' b' →
    c s(φ a, φ b) = c s(φ a', φ b') → s(a, b) = s(a', b')

/-- `G ⇒ H`: every proper edge-colouring of `G` contains a rainbow copy of `H`.  The colours are
natural numbers; `Forces.exists_copy` allows an arbitrary palette when `G` is finite. -/
def Forces {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ c : Sym2 V → ℕ, IsProper G c → ∃ φ : W → V, IsRainbowCopy G c H φ

/-- `G` is properly rainbow `H`-saturated: some proper colouring has no rainbow `H`, but adding
any missing edge gives a graph all of whose proper colourings contain a rainbow `H`. -/
def IsSaturated {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ Forces G H ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → Forces (G ⊔ edge u v) H

/-- The numbers of edges of the properly rainbow `H`-saturated graphs of order `n`. -/
def saturatedSizes {W : Type*} (n : ℕ) (H : SimpleGraph W) : Set ℕ :=
  {m | ∃ G : SimpleGraph (Fin n), IsSaturated G H ∧ G.edgeSet.ncard = m}

/-- The proper rainbow saturation number `sat*(n, H)`. -/
noncomputable def satNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf (saturatedSizes n H)

variable {V W U C : Type*}

lemma IsRainbowCopy.comp {G : SimpleGraph V} {c : Sym2 V → C} {H : SimpleGraph W}
    {K : SimpleGraph U} {φ : W → V} (h : IsRainbowCopy G c H φ) {ψ : U → W}
    (hψ : Function.Injective ψ) (hadj : ∀ ⦃a b⦄, K.Adj a b → H.Adj (ψ a) (ψ b)) :
    IsRainbowCopy G c K (φ ∘ ψ) where
  inj := h.inj.comp hψ
  adj _ _ hab := h.adj (hadj hab)
  rainbow a b a' b' hab hab' hc := by
    have := h.rainbow (hadj hab) (hadj hab') hc
    exact Sym2.map.injective hψ (by simpa using this)

/-- A graph which forces `H` contains a rainbow `H` under every proper colouring, whatever the
palette. -/
theorem Forces.exists_copy [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} (h : Forces G H)
    (c : Sym2 V → C) (hc : IsProper G c) : ∃ φ : W → V, IsRainbowCopy G c H φ := by
  classical
  have : Finite (Set.range c) := (Set.finite_range c).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  let c' : Sym2 V → ℕ := fun z => e ⟨c z, z, rfl⟩
  have hc' : ∀ x y, c' x = c' y ↔ c x = c y := by
    intro x y
    simp only [c', Fin.val_inj, e.injective.eq_iff]
    exact Subtype.mk_eq_mk
  obtain ⟨φ, hφ⟩ := h c' fun u v w huv huw hvw hcc => hc u v w huv huw hvw ((hc' _ _).1 hcc)
  exact ⟨φ, hφ.inj, hφ.adj, fun a b a' b' h1 h2 h3 => hφ.rainbow h1 h2 ((hc' _ _).2 h3)⟩

lemma IsProper.mono {G G' : SimpleGraph V} {c : Sym2 V → C} (h : IsProper G' c) (hG : G ≤ G') :
    IsProper G c := fun u v w huv huw => h u v w (hG huv) (hG huw)

/-- Forcing passes to larger hosts. -/
theorem Forces.of_embedding {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (h : Forces G H) (f : V → V') (hf : Function.Injective f)
    (hadj : ∀ ⦃a b⦄, G.Adj a b → G'.Adj (f a) (f b)) : Forces G' H := by
  intro c hc
  obtain ⟨φ, hφ⟩ := h (fun e => c (e.map f)) fun u v w huv huw hvw =>
    by simpa using hc _ _ _ (hadj huv) (hadj huw) (hf.ne hvw)
  exact ⟨f ∘ φ, hf.comp hφ.inj, fun a b hab => hadj (hφ.adj hab),
    fun a b a' b' h1 h2 h3 => hφ.rainbow h1 h2 (by simpa using h3)⟩

theorem Forces.mono {G G' : SimpleGraph V} {H : SimpleGraph W} (h : Forces G H) (hG : G ≤ G') :
    Forces G' H := h.of_embedding id Function.injective_id fun _ _ hab => hG hab

/-- Forcing passes to subgraphs of the target. -/
theorem Forces.of_target {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (h : Forces G H) (ψ : U → W) (hψ : Function.Injective ψ)
    (hadj : ∀ ⦃a b⦄, K.Adj a b → H.Adj (ψ a) (ψ b)) : Forces G K := fun c hc =>
  (h c hc).imp' (· ∘ ψ) fun _ hφ => hφ.comp hψ hadj

/-- Two targets with the same finite forcing hosts have the same saturated graphs. -/
theorem isSaturated_congr {H : SimpleGraph W} {K : SimpleGraph U}
    (h : ∀ G : SimpleGraph V, Forces G H ↔ Forces G K) (G : SimpleGraph V) :
    IsSaturated G H ↔ IsSaturated G K := by
  simp only [IsSaturated, h]

theorem satNumber_congr {H : SimpleGraph W} {K : SimpleGraph U} {n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), Forces G H ↔ Forces G K) :
    satNumber n H = satNumber n K := by
  simp only [satNumber, saturatedSizes, isSaturated_congr h]

/-- In a complete target, a copy is a set of pairwise adjacent vertices with different colours
on different pairs. -/
lemma isRainbowCopy_top {G : SimpleGraph V} {c : Sym2 V → C} {φ : W → V} :
    IsRainbowCopy G c (⊤ : SimpleGraph W) φ ↔ Function.Injective φ ∧
      (∀ a b, a ≠ b → G.Adj (φ a) (φ b)) ∧
      ∀ a b a' b', a ≠ b → a' ≠ b' → c s(φ a, φ b) = c s(φ a', φ b') → s(a, b) = s(a', b') :=
  ⟨fun h => ⟨h.inj, fun _ _ hab => h.adj hab, fun _ _ _ _ h1 h2 => h.rainbow h1 h2⟩,
    fun h => ⟨h.1, fun a b hab => h.2.1 a b hab, fun _ _ _ _ h1 h2 => h.2.2 _ _ _ _ h1 h2⟩⟩

end LaneMorrisonIsolated
