import Conjectures.KrillMinorClass.Basic
import Mathlib.Order.Zorn

/-!
# Graphs with fewer than `κ` vertices

If `κ` is uncountable and `G` has fewer than `κ` vertices, then the class of graphs with `G` as a
minor and the class of graphs with `G` as a topological minor have the `κ`-Erdős–Pósa property. So
the graph `G` in the main theorem has to depend on `κ`.
-/

universe u v w

open Cardinal Set
open scoped SimpleGraph

namespace KrillMinorClass

/-- If every graph in a class that is closed under supergraphs contains an induced subgraph from
the class with at most `ν` vertices, and `ν < κ`, then the class has the `κ`-Erdős–Pósa property. -/
theorem hasKappaEPP_of_small (𝒢 : GraphClass.{u}) {κ ν : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hν : ν < κ)
    (hmono : ∀ {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W), G ⊑ H → 𝒢.Mem G → 𝒢.Mem H)
    (hsmall : ∀ {W : Type u} (Γ : SimpleGraph W), 𝒢.Mem Γ →
      ∃ S : Set W, #S ≤ ν ∧ 𝒢.Mem (Γ.induce S)) : HasKappaEPP 𝒢 κ := by
  intro W Γ
  have hsub : ∀ S : Set W, 𝒢.Mem (Γ.induce S) → 𝒢.Mem ((⊤ : Γ.Subgraph).induce S).coe := by
    intro S hS
    refine hmono _ _ ⟨⟨⟨fun a => a, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩ hS
    · exact ⟨a.2, b.2, h⟩
    · exact Subtype.ext (congrArg (fun z : ((⊤ : Γ.Subgraph).induce S).verts => z.1) h)
  by_cases h0 : 𝒢.Mem (Γ.induce ∅)
  · exact Or.inl ⟨κ.out, mk_out κ, fun _ => _, fun _ => hsub ∅ h0, fun _ _ _ => by simp⟩
  -- a maximal disjoint family of small members of the class
  obtain ⟨F, hF, hmax⟩ := zorn_subset
    {F : Set (Set W) | (∀ S ∈ F, #S ≤ ν ∧ 𝒢.Mem (Γ.induce S)) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro S ⟨F, hF, hS⟩
      exact (hc hF).1 S hS
    · rintro S ⟨F, hF, hS⟩ T ⟨F', hF', hT⟩ hST
      rcases hchain.total hF hF' with h | h
      · exact (hc hF').2 S (h hS) T hT hST
      · exact (hc hF).2 S hS T (h hT) hST)
  by_cases hcard : κ ≤ #F
  · obtain ⟨p, hp, hpκ⟩ := le_mk_iff_exists_subset.1 hcard
    exact Or.inl ⟨p, hpκ, fun S => _, fun S => hsub S.1 (hF.1 _ (hp S.2)).2, fun S T h =>
      hF.2 _ (hp S.2) _ (hp T.2) fun h' => h (Subtype.ext h')⟩
  · refine Or.inr ⟨⋃ S : F, S.1, ?_, fun H hH => ?_⟩
    · refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt hκ (not_le.1 hcard) ?_)
      exact (ciSup_le' fun S : F => (hF.1 _ S.2).1).trans_lt hν
    · obtain ⟨S, hS, hSm⟩ := hsmall _ (hmono _ _ ⟨⟨H.hom, Subtype.val_injective⟩⟩ hH)
      have hT : 𝒢.Mem (Γ.induce (Subtype.val '' S)) := by
        refine hmono _ _ ⟨⟨⟨fun a => ⟨a.1.1, a.1, a.2, rfl⟩, fun {a b} h => h⟩, fun a b h => ?_⟩⟩ hSm
        exact Subtype.ext (Subtype.ext (congrArg (fun z : Subtype.val '' S => z.1) h))
      have hdis : ∀ T ∈ F, Disjoint T (Subtype.val '' S) := by
        intro T hTF
        rw [Set.disjoint_left]
        rintro _ ha ⟨a, -, rfl⟩
        exact a.2 (mem_iUnion.2 ⟨⟨T, hTF⟩, ha⟩)
      have hmem : Subtype.val '' S ∈ F := by
        refine hmax (y := insert (Subtype.val '' S) F) ⟨?_, ?_⟩ (subset_insert _ _)
          (mem_insert _ _)
        · rintro T (rfl | hTF)
          exacts [⟨mk_image_le.trans hS, hT⟩, hF.1 T hTF]
        · rintro T (rfl | hTF) T' (rfl | hTF') hne
          exacts [absurd rfl hne, (hdis T' hTF').symm, hdis T hTF, hF.2 T hTF T' hTF' hne]
      have hempty : Subtype.val '' S = ∅ := by
        simpa using hdis _ hmem
      exact h0 (hempty ▸ hT)

/-- Branch sets contained in `S` are branch sets in the subgraph induced by `S`. -/
theorem IsModel.induce {V : Type u} {W : Type v} {G : SimpleGraph V} {Γ : SimpleGraph W}
    {B : V → Set W} (h : IsModel G Γ B) {S : Set W} (hS : ∀ x, B x ⊆ S) :
    IsModel G (Γ.induce S) (fun x => Subtype.val ⁻¹' B x) where
  connected x := by
    have h1 := (connected_iff_cut _ _).1 (h.connected x)
    rw [connected_iff_cut]
    constructor
    · obtain ⟨a, ha⟩ := h1.1
      exact ⟨⟨a, hS x ha⟩, ha⟩
    · rintro A ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
      obtain ⟨_, hc, ⟨c, hcA, rfl⟩, d, hd, hdA, hcd⟩ := h1.2 (Subtype.val '' A)
        ⟨_, ha, a, haA, rfl⟩ ⟨_, hb, fun ⟨z, hz, h⟩ => hbA (Subtype.ext h ▸ hz)⟩
      exact ⟨c, hc, hcA, ⟨d, hS x hd⟩, hd, fun h => hdA ⟨_, h, rfl⟩, hcd⟩
  disjoint x y hxy := (h.disjoint x y hxy).preimage _
  edge x y hxy := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.edge x y hxy
    exact ⟨⟨a, hS x ha⟩, ha, ⟨b, hS y hb⟩, hb, hab⟩

/-- A graph with `G` as a minor has an induced subgraph of size at most `max |G| ℵ₀` with this
property. -/
theorem IsMinor.exists_small {V W : Type u} {G : SimpleGraph V} {Γ : SimpleGraph W}
    (h : IsMinor G Γ) : ∃ S : Set W, #S ≤ max #V ℵ₀ ∧ IsMinor G (Γ.induce S) := by
  classical
  obtain ⟨B, hB⟩ := h
  have hne : ∀ x, (B x).Nonempty := fun x => ((connected_iff_cut _ _).1 (hB.connected x)).1
  choose c hc using hne
  -- finite connected sets that join two points of a branch set
  have hpath : ∀ x, ∀ a ∈ B x, ∃ T : Set W, T.Finite ∧ T ⊆ B x ∧ c x ∈ T ∧ a ∈ T ∧
      (Γ.induce T).Connected := by
    intro x a ha
    obtain ⟨p⟩ := (hB.connected x).preconnected ⟨c x, hc x⟩ ⟨a, ha⟩
    let q := p.map (SimpleGraph.Embedding.induce (B x)).toHom
    refine ⟨{y | y ∈ q.support}, q.support.finite_toSet, ?_, q.start_mem_support,
      q.end_mem_support, q.connected_induce_support⟩
    intro y hy
    simp only [q, SimpleGraph.Walk.support_map, mem_ofPred_eq, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact z.2
  choose! T hTf hTB hTc hTa hTconn using hpath
  choose! a ha b hb hab using hB.edge
  -- the ends of the chosen edges in the branch set of `x`
  let D : V → V × Bool → W := fun x y =>
    if h : G.Adj x y.1 then (if y.2 then a x y.1 h else b y.1 x h.symm) else c x
  have hD : ∀ x y, D x y ∈ B x := by
    intro x y
    by_cases h : G.Adj x y.1
    · by_cases h' : y.2 = true
      · simpa [D, h, h'] using ha x y.1 h
      · simpa [D, h, h'] using hb y.1 x h.symm
    · simpa [D, h] using hc x
  let B' : V → Set W := fun x => {c x} ∪ ⋃ y, T x (D x y)
  have hB' : ∀ x, B' x ⊆ B x := by
    rintro x _ (rfl | hz)
    · exact hc x
    · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
      exact hTB x _ (hD x y) hy
  have hmem : ∀ x y, D x y ∈ B' x := fun x y =>
    Or.inr (mem_iUnion.2 ⟨y, hTa x _ (hD x y)⟩)
  have hmodel : IsModel G Γ B' := by
    refine ⟨fun x => connected_iUnion _ _ (fun y => hTconn x _ (hD x y)) fun y => hTc x _ (hD x y),
      fun x y hxy => (hB.disjoint x y hxy).mono (hB' x) (hB' y), fun x y hxy => ?_⟩
    refine ⟨D x (y, true), hmem _ _, D y (x, false), hmem _ _, ?_⟩
    simpa [D, hxy, hxy.symm] using hab x y hxy
  refine ⟨⋃ x, B' x, ?_, _, hmodel.induce fun x => subset_iUnion _ x⟩
  have hω : ℵ₀ ≤ max #V ℵ₀ := le_max_right _ _
  refine (mk_iUnion_le _).trans (mul_le_of_le hω (le_max_left _ _) (ciSup_le' fun x => ?_))
  refine (mk_union_le _ _).trans (add_le_of_le hω ?_ ?_)
  · simp
  · have : #(ULift.{u} (V × Bool)) ≤ max #V ℵ₀ := by
      simp only [mk_uLift, mk_prod, lift_id, lift_uzero, mk_bool, lift_ofNat]
      exact mul_le_of_le hω (le_max_left _ _) ((ofNat_lt_aleph0).le.trans hω)
    rw [← Equiv.ulift.{u}.surjective.iUnion_comp]
    refine (mk_iUnion_le _).trans (mul_le_of_le hω this (ciSup_le' fun y => ?_))
    exact (hTf x _ (hD x _)).lt_aleph0.le.trans hω

/-- A graph with `G` as a topological minor has an induced subgraph of size at most `max |G| ℵ₀`
with this property. -/
theorem IsTopologicalMinor.exists_small {V W : Type u} {G : SimpleGraph V} {Γ : SimpleGraph W}
    (h : IsTopologicalMinor G Γ) :
    ∃ S : Set W, #S ≤ max #V ℵ₀ ∧ IsTopologicalMinor G (Γ.induce S) := by
  obtain ⟨f, p, hf, h1, h2, h3, h4⟩ := h
  let S : Set W := range f ∪ ⋃ e : {e : V × V // G.Adj e.1 e.2}, {a | a ∈ (p _ _ e.2).support}
  have hS : ∀ x y h, ∀ a ∈ (p x y h).support, a ∈ S := fun x y h a ha =>
    Or.inr (mem_iUnion.2 ⟨⟨(x, y), h⟩, ha⟩)
  have hinj : Function.Injective (SimpleGraph.Embedding.induce (G := Γ) S).toHom :=
    Subtype.val_injective
  have hsupp : ∀ x y h (a : S), a ∈ ((p x y h).induce S (hS x y h)).support ↔
      a.1 ∈ (p x y h).support := by
    intro x y h a
    have h' : ((p x y h).induce S (hS x y h)).support.map Subtype.val = (p x y h).support :=
      (SimpleGraph.Walk.support_map _ _).symm.trans
        (congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.map_induce (p x y h) (hS x y h)))
    rw [← h']
    exact (List.mem_map_of_injective Subtype.val_injective).symm
  refine ⟨S, ?_, fun x => ⟨f x, Or.inl ⟨x, rfl⟩⟩, fun x y h => (p x y h).induce S (hS x y h),
    fun x y h => hf (congrArg Subtype.val h), ?_, ?_, ?_, ?_⟩
  · have hω : ℵ₀ ≤ max #V ℵ₀ := le_max_right _ _
    refine (mk_union_le _ _).trans (add_le_of_le hω (mk_range_le.trans (le_max_left _ _)) ?_)
    refine (mk_iUnion_le _).trans (mul_le_of_le hω ((mk_subtype_le _).trans ?_)
      (ciSup_le' fun e => ?_))
    · rw [mk_prod, lift_id]
      exact mul_le_of_le hω (le_max_left _ _) (le_max_left _ _)
    · exact (List.finite_toSet _).lt_aleph0.le.trans hω
  · intro x y h
    refine SimpleGraph.Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce S).toHom) ?_
    rw [SimpleGraph.Walk.map_induce]
    exact h1 x y h
  · intro x y h
    apply SimpleGraph.Walk.map_injective_of_injective hinj
    exact (SimpleGraph.Walk.map_induce _ _).trans ((h2 x y h).trans
      ((congrArg SimpleGraph.Walk.reverse (SimpleGraph.Walk.map_induce _ _)).symm.trans
        (SimpleGraph.Walk.reverse_map _ _)))
  · intro x y h z hz
    exact h3 x y h z ((hsupp x y h _).1 hz)
  · intro x y h x' y' h' hne a ha ha'
    obtain ⟨z, hz⟩ := h4 x y h x' y' h' hne a ((hsupp _ _ _ _).1 ha) ((hsupp _ _ _ _).1 ha')
    exact ⟨z, Subtype.ext hz⟩

/-- For uncountable `κ` and `|G| < κ`, both classes have the `κ`-Erdős–Pósa property. -/
theorem hasKappaEPP_of_card_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {V : Type u} (G : SimpleGraph V)
    (hG : #V < κ) :
    HasKappaEPP (topologicalMinorClass G) κ ∧ HasKappaEPP (minorClass G) κ :=
  ⟨hasKappaEPP_of_small _ hκ.le (max_lt hG hκ) (fun _ _ hc h => IsTopologicalMinor.mono h hc)
      fun _ h => IsTopologicalMinor.exists_small h,
    hasKappaEPP_of_small _ hκ.le (max_lt hG hκ) (fun _ _ hc h => IsMinor.mono h hc)
      fun _ h => IsMinor.exists_small h⟩

end KrillMinorClass
