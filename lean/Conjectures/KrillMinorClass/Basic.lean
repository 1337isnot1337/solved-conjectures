import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Minors, topological minors and the Erdős–Pósa properties

Definitions for Krill's Problem 1.20, together with the elementary relations between copies,
topological minors and minors. Branch sets may be infinite.
-/

universe u v w

open Cardinal Set
open scoped SimpleGraph

namespace KrillMinorClass

/-- `B` is a family of branch sets showing that `G` is a minor of `Γ`: the sets are nonempty,
connected and pairwise disjoint, and adjacent vertices of `G` have branch sets joined by an edge.
(`SimpleGraph.Connected` includes nonemptiness.) -/
structure IsModel {V : Type u} {W : Type v} (G : SimpleGraph V) (Γ : SimpleGraph W)
    (B : V → Set W) : Prop where
  connected : ∀ x, (Γ.induce (B x)).Connected
  disjoint : ∀ x y, x ≠ y → Disjoint (B x) (B y)
  edge : ∀ x y, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, Γ.Adj a b

/-- `G` is a minor of `Γ`. -/
def IsMinor {V : Type u} {W : Type v} (G : SimpleGraph V) (Γ : SimpleGraph W) : Prop :=
  ∃ B : V → Set W, IsModel G Γ B

/-- `G` is a topological minor of `Γ`: there are distinct branch vertices `f x` and, for every
edge `xy`, a path between `f x` and `f y`, the same one for `yx`, that has no branch vertex except
its ends, such that two paths for different edges meet only in branch vertices. -/
def IsTopologicalMinor {V : Type u} {W : Type v} (G : SimpleGraph V) (Γ : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (p : ∀ x y, G.Adj x y → Γ.Walk (f x) (f y)),
    Function.Injective f ∧
    (∀ x y h, (p x y h).IsPath) ∧
    (∀ x y h, p y x h.symm = (p x y h).reverse) ∧
    (∀ x y h z, f z ∈ (p x y h).support → z = x ∨ z = y) ∧
    (∀ x y h x' y' h', s(x, y) ≠ s(x', y') →
      ∀ a ∈ (p x y h).support, a ∈ (p x' y' h').support → a ∈ range f)

/-- Connectedness of an induced subgraph, expressed by cuts. -/
theorem connected_iff_cut {W : Type v} (Γ : SimpleGraph W) (S : Set W) :
    (Γ.induce S).Connected ↔ S.Nonempty ∧ ∀ A : Set W, (∃ a ∈ S, a ∈ A) → (∃ b ∈ S, b ∉ A) →
      ∃ a ∈ S, a ∈ A ∧ ∃ b ∈ S, b ∉ A ∧ Γ.Adj a b := by
  constructor
  · intro h
    refine ⟨nonempty_coe_sort.1 h.nonempty, ?_⟩
    rintro A ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
    obtain ⟨p⟩ := h.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 ∈ A} haA hbA
    exact ⟨d.fst, d.fst.2, h1, d.snd, d.snd.2, h2, d.adj⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨a, ha⟩, ?_⟩
    by_contra! hc
    obtain ⟨⟨b, hb⟩, hab⟩ := hc
    obtain ⟨c, hc, ⟨hc', hcA⟩, d, hd, hdA, hcd⟩ :=
      h {x | ∃ hx : x ∈ S, (Γ.induce S).Reachable ⟨a, ha⟩ ⟨x, hx⟩}
        ⟨a, ha, ha, SimpleGraph.Reachable.refl _⟩ ⟨b, hb, fun ⟨_, h⟩ => hab h⟩
    refine hdA ⟨hd, hcA.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact hcd

/-- A connected set that meets `A` and has no edge leaving `A` is contained in `A`. -/
theorem subset_of_no_cut {W : Type v} {Γ : SimpleGraph W} {S A : Set W}
    (h : (Γ.induce S).Connected) (hA : ∃ a ∈ S, a ∈ A)
    (hc : ∀ a ∈ S, a ∈ A → ∀ b ∈ S, Γ.Adj a b → b ∈ A) : S ⊆ A := by
  intro b hb
  by_contra hbA
  obtain ⟨a, ha, haA, c, hcS, hcA, hac⟩ := ((connected_iff_cut Γ S).1 h).2 A hA ⟨b, hb, hbA⟩
  exact hcA (hc a ha haA c hcS hac)

theorem connected_image {W : Type v} {W' : Type w} {Γ : SimpleGraph W} {Γ' : SimpleGraph W'}
    (f : Γ →g Γ') {S : Set W} (h : (Γ.induce S).Connected) : (Γ'.induce (f '' S)).Connected := by
  rw [connected_iff_cut] at h ⊢
  refine ⟨h.1.image _, ?_⟩
  rintro A ⟨_, ⟨a, ha, rfl⟩, haA⟩ ⟨_, ⟨b, hb, rfl⟩, hbA⟩
  obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := h.2 (f ⁻¹' A) ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
  exact ⟨_, ⟨c, hc, rfl⟩, hcA, _, ⟨d, hd, rfl⟩, hdA, f.map_adj hcd⟩

theorem IsModel.image {V : Type u} {W : Type v} {W' : Type w} {G : SimpleGraph V}
    {Γ : SimpleGraph W} {Γ' : SimpleGraph W'} {B : V → Set W} (h : IsModel G Γ B) (f : Γ →g Γ')
    (hf : Function.Injective f) : IsModel G Γ' (fun x => f '' B x) where
  connected x := connected_image f (h.connected x)
  disjoint x y hxy := (disjoint_image_iff hf).2 (h.disjoint x y hxy)
  edge x y hxy := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.edge x y hxy
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, f.map_adj hab⟩

theorem IsMinor.mono {V : Type u} {W : Type v} {W' : Type w} {G : SimpleGraph V}
    {Γ : SimpleGraph W} {Γ' : SimpleGraph W'} (h : IsMinor G Γ) (hc : Γ ⊑ Γ') : IsMinor G Γ' := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨f⟩ := hc
  exact ⟨_, hB.image f.toHom f.injective⟩

/-- A graph that contains a copy of `G` contains `G` as a topological minor. -/
theorem IsTopologicalMinor.of_isContained {V : Type u} {W : Type v} {G : SimpleGraph V}
    {Γ : SimpleGraph W} (h : G ⊑ Γ) : IsTopologicalMinor G Γ := by
  obtain ⟨f⟩ := h
  refine ⟨f, fun x y h => (f.toHom.map_adj h).toWalk, f.injective, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simpa using fun h' => h.ne (f.injective h')
  · intro x y h
    simp [SimpleGraph.Adj.toWalk]
  · intro x y h z hz
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz.imp (fun h => f.injective h) (fun h => f.injective h)
  · intro x y h x' y' h' _ a ha _
    simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    exacts [⟨x, rfl⟩, ⟨y, rfl⟩]

theorem IsTopologicalMinor.mono {V : Type u} {W : Type v} {W' : Type w} {G : SimpleGraph V}
    {Γ : SimpleGraph W} {Γ' : SimpleGraph W'} (h : IsTopologicalMinor G Γ) (hc : Γ ⊑ Γ') :
    IsTopologicalMinor G Γ' := by
  obtain ⟨f, p, hf, h1, h2, h3, h4⟩ := h
  obtain ⟨g⟩ := hc
  have hg : Function.Injective g.toHom := g.injective
  refine ⟨fun x => g.toHom (f x), fun x y h => (p x y h).map g.toHom, hg.comp hf, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact SimpleGraph.Walk.IsPath.map hg (h1 x y h)
  · intro x y h
    simp [h2 x y h, SimpleGraph.Walk.reverse_map]
  · intro x y h z hz
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨a, ha, hz⟩ := hz
    exact h3 x y h z (hg hz ▸ ha)
  · intro x y h x' y' h' hne a ha ha'
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at ha ha'
    obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨c, hc, hcb⟩ := ha'
    obtain ⟨z, rfl⟩ := h4 x y h x' y' h' hne b hb (hg hcb ▸ hc)
    exact ⟨z, rfl⟩

/-- A path without its last vertex is connected. -/
theorem connected_path_sdiff_last {W : Type v} {Γ : SimpleGraph W} {a b : W} (p : Γ.Walk a b)
    (hp : p.IsPath) (hab : a ≠ b) : (Γ.induce {x | x ∈ p.support ∧ x ≠ b}).Connected := by
  induction p with
  | nil => exact absurd rfl hab
  | @cons a c b h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    by_cases hcb : c = b
    · subst hcb
      have hq : q = SimpleGraph.Walk.nil := SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
      subst hq
      rw [connected_iff_cut]
      refine ⟨⟨a, by simp [hab]⟩, ?_⟩
      rintro A ⟨x, ⟨hx, hx'⟩, hxA⟩ ⟨y, ⟨hy, hy'⟩, hyA⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, hx', hy'] at hx hy
      exact absurd (hy ▸ hx ▸ hxA) hyA
    · have ih := ((connected_iff_cut _ _).1 (ih hp.1 hcb)).2
      rw [connected_iff_cut]
      refine ⟨⟨a, by simp [hab]⟩, ?_⟩
      rintro A ⟨x, ⟨hx, hx'⟩, hxA⟩ ⟨y, ⟨hy, hy'⟩, hyA⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx hy
      by_cases hin : (∃ x, (x ∈ q.support ∧ x ≠ b) ∧ x ∈ A) ∧ ∃ x, (x ∈ q.support ∧ x ≠ b) ∧ x ∉ A
      · obtain ⟨x, hx, hxA, y, hy, hyA, hxy⟩ := ih A hin.1 hin.2
        exact ⟨x, ⟨by simp [hx.1], hx.2⟩, hxA, y, ⟨by simp [hy.1], hy.2⟩, hyA, hxy⟩
      · have hc : c ∈ q.support := q.start_mem_support
        have haS : a ∈ {x | x ∈ (SimpleGraph.Walk.cons h q).support ∧ x ≠ b} := by simp [hab]
        have hcS : c ∈ {x | x ∈ (SimpleGraph.Walk.cons h q).support ∧ x ≠ b} := by simp [hcb]
        by_cases haA : a ∈ A
        · refine ⟨a, haS, haA, c, hcS, fun hcA => hin ⟨⟨c, ⟨hc, hcb⟩, hcA⟩, y, ⟨?_, hy'⟩, hyA⟩, h⟩
          exact hy.resolve_left fun h => hyA (h ▸ haA)
        · refine ⟨c, hcS, ?_, a, haS, haA, h.symm⟩
          by_contra hcA
          exact hin ⟨⟨x, ⟨hx.resolve_left fun h => haA (h ▸ hxA), hx'⟩, hxA⟩, c, ⟨hc, hcb⟩, hcA⟩

/-- Connected sets that share a point have a connected union. -/
theorem connected_iUnion {W : Type v} {Γ : SimpleGraph W} {ι : Type w} (S : ι → Set W) (a : W)
    (h : ∀ i, (Γ.induce (S i)).Connected) (ha : ∀ i, a ∈ S i) :
    (Γ.induce ({a} ∪ ⋃ i, S i)).Connected := by
  rw [connected_iff_cut]
  refine ⟨⟨a, Or.inl rfl⟩, ?_⟩
  rintro A ⟨x, hx, hxA⟩ ⟨y, hy, hyA⟩
  have key : ∀ i, (∃ x ∈ S i, x ∈ A) → (∃ x ∈ S i, x ∉ A) →
      ∃ c ∈ {a} ∪ ⋃ i, S i, c ∈ A ∧ ∃ d ∈ {a} ∪ ⋃ i, S i, d ∉ A ∧ Γ.Adj c d := by
    intro i h1 h2
    obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := ((connected_iff_cut _ _).1 (h i)).2 A h1 h2
    exact ⟨c, Or.inr (mem_iUnion.2 ⟨i, hc⟩), hcA, d, Or.inr (mem_iUnion.2 ⟨i, hd⟩), hdA, hcd⟩
  by_cases haA : a ∈ A
  · rcases hy with hy | hy
    · exact absurd (hy ▸ haA) hyA
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact key i ⟨a, ha i, haA⟩ ⟨y, hi, hyA⟩
  · rcases hx with hx | hx
    · exact absurd (hx ▸ hxA) haA
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact key i ⟨x, hi, hxA⟩ ⟨a, ha i, haA⟩

/-- A topological minor is a minor. -/
theorem IsTopologicalMinor.isMinor {V : Type u} {W : Type v} {G : SimpleGraph V}
    {Γ : SimpleGraph W} (h : IsTopologicalMinor G Γ) : IsMinor G Γ := by
  obtain ⟨f, p, hf, h1, h2, h3, h4⟩ := h
  let r : V → V → Prop := WellOrderingRel
  -- the inner vertices of the path for `xy` go to the smaller end
  let S : ∀ x, {y // G.Adj x y ∧ r x y} → Set W :=
    fun x y => {a | a ∈ (p x y.1 y.2.1).support ∧ a ≠ f y.1}
  have hmem : ∀ x y (hy : G.Adj x y ∧ r x y), ∀ a ∈ S x ⟨y, hy⟩, a ∈ range f → a = f x := by
    rintro x y hy a ⟨ha, hay⟩ ⟨z, rfl⟩
    rcases h3 x y hy.1 z ha with rfl | rfl
    exacts [rfl, absurd rfl hay]
  refine ⟨fun x => {f x} ∪ ⋃ y, S x y, ⟨?_, ?_, ?_⟩⟩
  · intro x
    refine connected_iUnion _ _ (fun y => ?_) (fun y => ?_)
    · exact connected_path_sdiff_last _ (h1 _ _ _) fun h => y.2.1.ne (hf h)
    · exact ⟨SimpleGraph.Walk.start_mem_support _, fun h => y.2.1.ne (hf h)⟩
  · intro x y hxy
    rw [Set.disjoint_left]
    have hr : ∀ x a, a ∈ {f x} ∪ ⋃ y, S x y → a ∈ range f → a = f x := by
      rintro x a (rfl | ha) har
      · rfl
      · obtain ⟨⟨y, hy⟩, ha⟩ := mem_iUnion.1 ha
        exact hmem x y hy a ha har
    intro a hax hay
    by_cases har : a ∈ range f
    · exact hxy (hf ((hr x a hax har).symm.trans (hr y a hay har)))
    · rcases hax with rfl | hax
      · exact har ⟨x, rfl⟩
      rcases hay with rfl | hay
      · exact har ⟨y, rfl⟩
      obtain ⟨⟨x', hx⟩, hax⟩ := mem_iUnion.1 hax
      obtain ⟨⟨y', hy⟩, hay⟩ := mem_iUnion.1 hay
      refine har (h4 x x' hx.1 y y' hy.1 ?_ a hax.1 hay.1)
      intro he
      rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hxy h
      · subst h; subst h'
        exact asymm_of r hx.2 hy.2
  · -- the last edge of the path
    have key : ∀ x y, G.Adj x y → r x y →
        ∃ a ∈ {f x} ∪ ⋃ y, S x y, ∃ b ∈ {f y} ∪ ⋃ z, S y z, Γ.Adj a b := by
      intro x y h hr
      obtain ⟨d, hd, h1', h2'⟩ := (p x y h).exists_boundary_dart {a | a ≠ f y}
        (fun h' => h.ne (hf h')) (fun h => h rfl)
      refine ⟨d.fst, Or.inr (mem_iUnion.2 ⟨⟨y, h, hr⟩, ?_, h1'⟩), d.snd, Or.inl ?_, d.adj⟩
      · exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd
      · simpa using h2'
    intro x y h
    rcases trichotomous_of r x y with hr | rfl | hr
    · exact key x y h hr
    · exact absurd rfl h.ne
    · obtain ⟨a, ha, b, hb, hab⟩ := key y x h.symm hr
      exact ⟨b, hb, a, ha, hab.symm⟩

/-- A class of graphs, closed under isomorphism. -/
structure GraphClass : Type (u + 1) where
  /-- membership in the class -/
  Mem : ∀ {V : Type u}, SimpleGraph V → Prop
  iso : ∀ {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W), Nonempty (G ≃g H) → Mem G → Mem H

/-- The class `𝓜(G)` of graphs that contain `G` as a minor. -/
def minorClass {V : Type u} (G : SimpleGraph V) : GraphClass.{u} where
  Mem Γ := IsMinor G Γ
  iso _ _ := fun ⟨e⟩ h => h.mono ⟨e.toCopy⟩

/-- The class `𝓣(G)` of graphs that contain `G` as a topological minor. -/
def topologicalMinorClass {V : Type u} (G : SimpleGraph V) : GraphClass.{u} where
  Mem Γ := IsTopologicalMinor G Γ
  iso _ _ := fun ⟨e⟩ h => h.mono ⟨e.toCopy⟩

/-- `Γ` has a family of pairwise disjoint subgraphs from the class `𝒢`, indexed by `ι`. -/
def HasDisjoint (𝒢 : GraphClass.{u}) {W : Type u} (Γ : SimpleGraph W) (ι : Type v) : Prop :=
  ∃ H : ι → Γ.Subgraph, (∀ i, 𝒢.Mem (H i).coe) ∧ ∀ i j, i ≠ j → Disjoint (H i).verts (H j).verts

/-- `Γ - X` has no subgraph from the class `𝒢`. -/
def Hits (𝒢 : GraphClass.{u}) {W : Type u} (Γ : SimpleGraph W) (X : Set W) : Prop :=
  ∀ H : (Γ.induce Xᶜ).Subgraph, ¬ 𝒢.Mem H.coe

/-- The `κ`-Erdős–Pósa property of a class of graphs. -/
def HasKappaEPP (𝒢 : GraphClass.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ (W : Type u) (Γ : SimpleGraph W),
    (∃ ι : Type u, #ι = κ ∧ HasDisjoint 𝒢 Γ ι) ∨ ∃ X : Set W, #X < κ ∧ Hits 𝒢 Γ X

/-- The Erdős–Pósa property of a class of graphs. -/
def HasEPP (𝒢 : GraphClass.{u}) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k : ℕ) (W : Type u) (Γ : SimpleGraph W),
    HasDisjoint 𝒢 Γ (Fin k) ∨ ∃ X : Finset W, X.card ≤ f k ∧ Hits 𝒢 Γ (X : Set W)

end KrillMinorClass
