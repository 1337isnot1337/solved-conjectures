import Conjectures.AcyclicGenusUniversal.Bridge
import Conjectures.AcyclicGenusUniversal.Gluing
import Conjectures.AcyclicGenusUniversal.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lemmas 3 and 4 of the written proof

* `isGreatest_maxAcyclic`: the number `a(g)` is a maximum.
* `lemma_three`: a graph of Euler genus at most `g` becomes planar after the removal of a finite set `S`
  such that all other vertices have at most three neighbours in `S`.
* `plusGraph_genus`: the graph `H⁺` has Euler genus at most `g`.
* `lemma_four`: a graph of Euler genus at most `g` has an acyclic colouring with `a(g) + 21` colours that
  has a closed filtration.
-/

namespace AcyclicGenusUniversal

open SimpleGraph TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

variable {V : Type*} {g : ℕ}

/-! ## The number `a(g)` -/

lemma HasAcyclicColoring.of_genus [Finite V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) :
    HasAcyclicColoring G (max 21 (6 * g)) := by
  obtain ⟨c, h, -⟩ := exists_coloring_genus (GenusAtMost.of_finite hG)
  exact ⟨c, h⟩

lemma bddAbove_genusNumbers (g : ℕ) : BddAbove (genusNumbers g) := by
  refine ⟨max 21 (6 * g), ?_⟩
  rintro k ⟨n, G, hG, hk⟩
  have h := acyclicChromaticNumber_le_iff.2 (HasAcyclicColoring.of_genus hG)
  rw [hk] at h
  exact Nat.cast_le.1 h

lemma mem_genusNumbers {n : ℕ} {G : SimpleGraph (Fin n)} (hG : EulerGenusAtMost G g) :
    ∃ k ∈ genusNumbers g, acyclicChromaticNumber G = k := by
  have h := acyclicChromaticNumber_le_iff.2 (HasAcyclicColoring.of_genus hG)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  exact ⟨k, ⟨n, G, hG, hk.symm⟩, hk.symm⟩

/-- `a(g)` is the largest acyclic chromatic number of a finite graph of Euler genus at most `g`. -/
theorem isGreatest_maxAcyclic (g : ℕ) : IsGreatest (genusNumbers g) (maxAcyclic g) := by
  obtain ⟨k, hk, -⟩ := mem_genusNumbers (planar_of_subsingleton (⊥ : SimpleGraph (Fin 0)) g)
  exact ⟨Nat.sSup_mem ⟨k, hk⟩ (bddAbove_genusNumbers g), fun k hk =>
    le_csSup (bddAbove_genusNumbers g) hk⟩

/-- Every finite graph of Euler genus at most `g` has an acyclic colouring with `a(g)` colours. -/
lemma HasAcyclicColoring.maxAcyclic [Finite V] {G : SimpleGraph V} (hG : EulerGenusAtMost G g) :
    HasAcyclicColoring G (maxAcyclic g) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let i : G ≃g G.map e.toEmbedding := Iso.map e G
  obtain ⟨k, hk, h⟩ := mem_genusNumbers (hG.mono i.symm.toEmbedding.isContained)
  have h1 : HasAcyclicColoring (G.map e.toEmbedding) (AcyclicGenusUniversal.maxAcyclic g) := by
    rw [← acyclicChromaticNumber_le_iff, h]
    exact Nat.cast_le.2 ((isGreatest_maxAcyclic g).2 hk)
  exact h1.of_isContained i.toEmbedding.isContained

/-! ## Lemma 3 -/

lemma GenusAtMost.induce {G : SimpleGraph V} (hG : GenusAtMost G g) (T : Set V) :
    GenusAtMost (G.induce T) g := by
  intro s
  refine (hG (s.map (Function.Embedding.subtype _))).mono ⟨⟨⟨fun x => ⟨x.1.1, ?_⟩, fun h => h⟩, ?_⟩⟩
  · exact Finset.mem_coe.2 (Finset.mem_map_of_mem _ x.2)
  · exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))

/-- A finite set whose removal leaves a planar graph. -/
lemma exists_planar_compl {G : SimpleGraph V} (g : ℕ) (hG : GenusAtMost G g) :
    ∃ S : Finset V, IsPlanar (G.induce (S : Set V)ᶜ) := by
  induction g generalizing V with
  | zero => exact ⟨∅, hG.induce _⟩
  | succ g ih =>
  by_cases h : IsPlanar G
  · exact ⟨∅, h.induce _⟩
  unfold IsPlanar GenusAtMost at h
  push Not at h
  obtain ⟨T, hT⟩ := h
  have h1 : GenusAtMost (G.induce (T : Set V)ᶜ) g := by
    intro s
    let s' : Finset V := s.map (Function.Embedding.subtype _)
    let T' : Set ((s' ∪ T : Finset V) : Set V) := {x | x.1 ∈ T}
    have h2 : ¬ EulerGenusAtMost ((G.induce ((s' ∪ T : Finset V) : Set V)).induce T') 0 := by
      refine fun h => hT (h.mono ⟨⟨⟨fun x => ⟨⟨x, ?_⟩, x.2⟩, fun h => h⟩, fun x y h => ?_⟩⟩)
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ x.2)
      · exact Subtype.ext (congrArg (fun x => x.1.1) h)
    refine (genus_cut (hG (s' ∪ T)) h2).mono ⟨⟨⟨fun x => ⟨⟨x.1.1, ?_⟩, x.1.2⟩, fun h => h⟩,
      fun x y h => ?_⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_map_of_mem _ x.2))
    · exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
  obtain ⟨S, hS⟩ := ih h1
  let S' : Finset V := S.map (Function.Embedding.subtype _)
  refine ⟨T ∪ S', fun s => ?_⟩
  have h3 : ∀ x : ↥((T ∪ S' : Finset V) : Set V)ᶜ, x.1 ∉ T := fun x h =>
    x.2 (Finset.mem_coe.2 (Finset.mem_union_left _ h))
  have h4 : ∀ x : ↥((T ∪ S' : Finset V) : Set V)ᶜ, (⟨x.1, h3 x⟩ : ↥((T : Set V)ᶜ)) ∉ S :=
    fun x h => x.2 (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_map_of_mem
      (Function.Embedding.subtype _) h)))
  let j : ↥((T ∪ S' : Finset V) : Set V)ᶜ → ↥((S : Set ↥((T : Set V)ᶜ))ᶜ) := fun x =>
    ⟨⟨x.1, h3 x⟩, fun h => h4 x (Finset.mem_coe.1 h)⟩
  refine (hS (s.image j)).mono ⟨⟨⟨fun x => ⟨j x.1, ?_⟩, fun h => h⟩, fun x y h => ?_⟩⟩
  · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)
  · exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1.1) h))

/-- The number of edges of the subgraph induced on a finite set. -/
noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : ℕ := Nat.card (G.induce (S : Set V)).edgeSet

lemma edgesIn_insert {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∉ S) :
    edgesIn G S + (nbr G S v).card ≤ edgesIn G (insert v S) := by
  let i : ↥(S : Set V) → ((insert v S : Finset V) : Set V) := fun x =>
    ⟨x, Finset.mem_coe.2 (Finset.mem_insert_of_mem x.2)⟩
  have hi : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun x => x.1) h)
  let v' : ((insert v S : Finset V) : Set V) := ⟨v, Finset.mem_coe.2 (Finset.mem_insert_self _ _)⟩
  have hv' : ∀ x, i x ≠ v' := fun x h => hv (by
    have h1 : x.1 = v := congrArg Subtype.val h
    exact h1 ▸ x.2)
  unfold edgesIn
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_sum]
  have hn : ∀ u : (nbr G S v : Set V), u.1 ∈ S ∧ G.Adj v u.1 := fun u =>
    mem_nbr.1 (Finset.mem_coe.1 u.2)
  let F : (G.induce (S : Set V)).edgeSet ⊕ (nbr G S v : Set V) →
      Sym2 ((insert v S : Finset V) : Set V) :=
    Sum.elim (fun e => Sym2.map i e.1) fun u => s(v', i ⟨u.1, (hn u).1⟩)
  have hF : ∀ x, F x ∈ (G.induce ((insert v S : Finset V) : Set V)).edgeSet := by
    rintro (⟨e, he⟩ | u)
    · induction e using Sym2.ind with | _ a b
      exact he
    · exact (hn u).2
  refine Nat.card_le_card_of_injective (fun x => ⟨F x, hF x⟩) fun x y h => ?_
  have h := congrArg Subtype.val h
  have hne : ∀ (e : (G.induce (S : Set V)).edgeSet) (u : (S : Set V)), Sym2.map i e.1 ≠ s(v', i u) := by
    rintro e u h
    have h1 : v' ∈ Sym2.map i e.1 := h ▸ Sym2.mem_mk_left _ _
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h1
    exact hv' a ha
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg _ (Subtype.ext (Sym2.map.injective hi h))
  · exact absurd h (hne x _)
  · exact absurd h.symm (hne y _)
  · have h1 := hi ((Sym2.congr_right).1 h)
    exact congrArg _ (Subtype.ext (congrArg (fun x => x.1) h1))

/-- **Lemma 3.** Let `G` be a finite or infinite graph of Euler genus at most `g`. Then there is a finite
set `S` of vertices such that `G - S` is planar and every vertex outside `S` has at most three neighbours
in `S`. -/
theorem lemma_three {G : SimpleGraph V} (hG : GenusAtMost G g) :
    ∃ S : Finset V, IsPlanar (G.induce (S : Set V)ᶜ) ∧ ∀ v ∉ S, (S.filter fun u => G.Adj v u).card ≤ 3 := by
  obtain ⟨S₀, hS₀⟩ := exists_planar_compl g hG
  have hbound : ∀ S : Finset V, edgesIn G S ≤ 3 * S.card + 3 * g := fun S => by
    have := card_edgeSet_le (hG S)
    rwa [Nat.card_coe_set_eq (S : Set V), Set.ncard_coe_finset] at this
  -- a superset of `S₀` with the least potential
  have hex : ∃ n, ∃ S, S₀ ⊆ S ∧ n + edgesIn G S = 3 * S.card + 3 * g :=
    ⟨3 * S₀.card + 3 * g - edgesIn G S₀, S₀, subset_rfl, Nat.sub_add_cancel (hbound S₀)⟩
  obtain ⟨S, hS, hn⟩ := Nat.find_spec hex
  refine ⟨S, fun s => ?_, fun v hv => ?_⟩
  · have h1 : ∀ x : ↥((S : Set V)ᶜ), x.1 ∈ (S₀ : Set V)ᶜ := fun x h => x.2 (hS h)
    refine (hS₀ (s.image fun x => ⟨x.1, h1 x⟩)).mono ⟨⟨⟨fun x => ⟨⟨x.1.1, h1 x.1⟩, ?_⟩, fun h => h⟩,
      fun x y h => ?_⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)
    · exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
  · by_contra h
    have h1 : 4 ≤ (nbr G S v).card := not_le.1 h
    have h2 := edgesIn_insert (G := G) hv
    have h3 := hbound (insert v S)
    rw [Finset.card_insert_of_notMem hv] at h3
    refine Nat.find_min hex (m := 3 * (S.card + 1) + 3 * g - edgesIn G (insert v S)) (by omega)
      ⟨insert v S, hS.trans (Finset.subset_insert _ _), ?_⟩
    rw [Finset.card_insert_of_notMem hv]
    omega

/-! ## Lemma 4 -/

/-- The graph `H⁺` on `S`: two vertices are adjacent if they are adjacent in `G` or have a common neighbour
outside `S`. -/
def plusGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph (S : Set V) where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ ∃ v ∉ S, G.Adj v x ∧ G.Adj v y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Adj.symm fun ⟨v, h, h1, h2⟩ => ⟨v, h, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph `H⁺` has Euler genus at most `g`. -/
theorem plusGraph_genus {G : SimpleGraph V} (hG : GenusAtMost G g) {S : Finset V}
    (hS : ∀ v ∉ S, (S.filter fun u => G.Adj v u).card ≤ 3) : EulerGenusAtMost (plusGraph G S) g := by
  -- a common neighbour outside `S` for each pair of vertices that has one
  let r : V × V → Finset V := fun p =>
    if h : ∃ v ∉ S, G.Adj v p.1 ∧ G.Adj v p.2 then {h.choose} else ∅
  let R : Finset V := (S ×ˢ S).biUnion r
  let W : Set V := ((S ∪ R : Finset V) : Set V)
  let A : SimpleGraph W :=
    { Adj := fun a b => G.Adj a b ∧ (a.1 ∈ S ∨ b.1 ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hA : EulerGenusAtMost A g :=
    (hG (S ∪ R)).mono (IsContained.of_le fun _ _ h => h.1)
  obtain ⟨A', hAA', hA', hring⟩ := exists_ring hA {a | a.1 ∉ S}
    (fun a ha b hb h => h.2.elim ha hb)
  let i : ↥(S : Set V) → W := fun x => ⟨x, Finset.mem_coe.2 (Finset.mem_union_left _ x.2)⟩
  refine hA'.mono ⟨⟨⟨i, fun {x y} h => ?_⟩, fun x y h => Subtype.ext (congrArg (fun x => x.1) h)⟩⟩
  obtain ⟨hxy, h⟩ := h
  by_cases h' : G.Adj x y
  · exact hAA' ⟨h', .inl x.2⟩
  have hv : ∃ v ∉ S, G.Adj v x.1 ∧ G.Adj v y.1 := h.resolve_left h'
  obtain ⟨hvS, hvx, hvy⟩ := hv.choose_spec
  set v := hv.choose
  have hvW : v ∈ W := Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨(x.1, y.1), Finset.mem_product.2 ⟨x.2, y.2⟩, by
      simp only [r]; rw [dite_eq_left hv]; exact Finset.mem_singleton_self _⟩))
  have hAv : ∀ {z}, A.Adj ⟨v, hvW⟩ z → z.1 ∈ S.filter fun u => G.Adj v u := fun h =>
    Finset.mem_filter.2 ⟨h.2.resolve_left hvS, h.1⟩
  have hx : A.Adj ⟨v, hvW⟩ (i x) := ⟨hvx, .inr x.2⟩
  have hy : A.Adj ⟨v, hvW⟩ (i y) := ⟨hvy, .inr y.2⟩
  have hyx : i y ≠ i x := fun h => hxy (Subtype.ext (congrArg Subtype.val h).symm)
  obtain ⟨a, h1, h2, h3, h4⟩ := hring ⟨v, hvW⟩ hvS (i x) hx (i y) hy hyx
  by_cases hya : i y = a
  · rw [hya]; exact h3
  obtain ⟨b, k1, k2, k3, k4⟩ := h4 (i y) hy hyx hya
  by_cases hyb : i y = b
  · rw [hyb]; exact k4
  exfalso
  have hne : ∀ {p q : W}, p ≠ q → p.1 ≠ q.1 := fun h h' => h (Subtype.ext h')
  have h5 : ({(i x).1, (i y).1, a.1, b.1} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨_, _, _, hne hya, hne hyb,
      hne k3.symm, rfl⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne hyx.symm, hne h2.symm, hne k2.symm⟩
  have h6 : ({(i x).1, (i y).1, a.1, b.1} : Finset V) ⊆ S.filter fun u => G.Adj v u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hAv hx
    · exact hAv hy
    · exact hAv h1
    · exact hAv k1
  have := Finset.card_le_card h6
  have := hS v hvS
  omega

/-- On a walk with two colours, two vertices whose colours differ from that of `x` have the same colour. -/
lemma TwoColoured.third {α : Type*} {G : SimpleGraph V} {c : V → α} {u v : V} {p : G.Walk u v}
    (h : TwoColoured c p) {x y z : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hz : z ∈ p.support)
    (hxy : c x ≠ c y) (hzx : c z ≠ c x) : c z = c y := by
  obtain ⟨a, b, h⟩ := h
  exact eq_of_two (h x hx) (h z hz) (h y hy) hzx.symm hxy

lemma TwoColoured.of_comp {α β : Type*} {G : SimpleGraph V} {c : V → α} {f : α → β}
    (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (h : TwoColoured (f ∘ c) p) :
    TwoColoured c p := by
  obtain ⟨x, -, y, -, h⟩ := (twoColoured_iff p).1 h
  exact ⟨c x, c y, fun z hz => (h z hz).imp (fun h => hf h) fun h => hf h⟩

/-- An acyclic colouring `c₁` of `H⁺` and an acyclic colouring `c₂` of `G - S` with a closed filtration
give a colouring of `G` with these properties. -/
theorem exists_combined {α β : Type*} {G : SimpleGraph V} {S : Finset V} {c₁ : ↥(S : Set V) → α}
    (h₁ : IsAcyclicColoring (plusGraph G S) c₁) {c₂ : ↥((S : Set V)ᶜ) → β}
    (h₂ : IsAcyclicColoring (G.induce (S : Set V)ᶜ) c₂)
    (hF : HasClosedFiltration (G.induce (S : Set V)ᶜ) c₂) :
    ∃ c : V → α ⊕ β, IsAcyclicColoring G c ∧ HasClosedFiltration G c := by
  let c : V → α ⊕ β := fun v => if h : v ∈ (S : Set V) then .inl (c₁ ⟨v, h⟩) else .inr (c₂ ⟨v, h⟩)
  have hin : ∀ {v} (h : v ∈ (S : Set V)), c v = .inl (c₁ ⟨v, h⟩) := fun h => dite_eq_left h
  have hout : ∀ {v} (h : v ∉ (S : Set V)), c v = .inr (c₂ ⟨v, h⟩) := fun h => dite_eq_right h
  have hio : ∀ {u v}, u ∈ S → v ∉ S → c u ≠ c v := fun hu hv h => by
    rw [hin (Finset.mem_coe.2 hu), hout (by simpa using hv)] at h
    exact Sum.inl_ne_inr h
  -- property (3)
  have h3 : ∀ v ∉ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → c x = c y → x = y := by
    intro v hv x hx y hy hvx hvy hxy
    by_contra hne
    rw [hin (Finset.mem_coe.2 hx), hin (Finset.mem_coe.2 hy)] at hxy
    exact h₁.1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨fun h => hne (congrArg Subtype.val h), .inr ⟨v, hv, hvx, hvy⟩⟩
      (Sum.inl.inj hxy)
  have hproper : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [hin (Finset.mem_coe.2 hu), hin (Finset.mem_coe.2 hv)]
      exact fun h => h₁.1 ⟨u, hu⟩ ⟨v, hv⟩ ⟨fun h => huv.ne (congrArg Subtype.val h), .inl huv⟩
        (Sum.inl.inj h)
    · exact hio hu hv
    · exact (hio hv hu).symm
    · rw [hout (by simpa using hu), hout (by simpa using hv)]
      exact fun h => h₂.1 ⟨u, _⟩ ⟨v, _⟩ huv (Sum.inr.inj h)
  -- a vertex outside `S` on a walk with two colours that meets `S`
  have hmix : ∀ {u v : V} {p : G.Walk u v}, TwoColoured c p → ∀ {s w y z : V}, s ∈ p.support → s ∈ S →
      w ∈ p.support → w ∉ S → y ∈ p.support → z ∈ p.support → y ≠ z → G.Adj w y → G.Adj w z →
      False := by
    intro u v p hp s w y z hs hsS hw hwS hy hz hyz hwy hwz
    have h4 : ∀ {y}, y ∈ p.support → G.Adj w y → y ∈ S ∧ c y = c s := by
      intro y hy hwy
      have h5 : c y = c s := hp.third hw hs hy (hio hsS hwS).symm (hproper _ _ hwy).symm
      refine ⟨by_contra fun h => hio hsS h h5.symm, h5⟩
    exact hyz (h3 w hwS y (h4 hy hwy).1 z (h4 hz hwz).1 hwy hwz ((h4 hy hwy).2.trans (h4 hz hwz).2.symm))
  -- the maps to the parts
  have hout2 : ∀ x₀ ∉ S, ∃ φ : V → ↥((S : Set V)ᶜ), (∀ x ∉ S, (φ x).1 = x) ∧
      ∀ x ∉ S, ∀ y ∉ S, c x = c y → c₂ (φ x) = c₂ (φ y) := by
    intro x₀ hx₀
    let φ : V → ↥((S : Set V)ᶜ) := fun x => if h : x ∈ (S : Set V)ᶜ then ⟨x, h⟩ else ⟨x₀, hx₀⟩
    have hφ : ∀ x (h : x ∈ (S : Set V)ᶜ), φ x = ⟨x, h⟩ := fun x h => dite_eq_left h
    refine ⟨φ, fun x hx => by rw [hφ x hx], fun x hx y hy h => ?_⟩
    rw [hφ x hx, hφ y hy]
    rw [hout (by simpa using hx), hout (by simpa using hy)] at h
    exact Sum.inr.inj h
  refine ⟨c, ⟨hproper, fun v p hp htwo => ?_⟩, ?_⟩
  · by_cases hs : ∃ s ∈ p.support, s ∈ S
    · obtain ⟨s, hs, hsS⟩ := hs
      by_cases hw : ∃ w ∈ p.support, w ∉ S
      · obtain ⟨w, hw, hwS⟩ := hw
        obtain ⟨y, hy, z, hz, hyz, h4, h5⟩ := exists_two_of_cycle hp hw
        exact hmix htwo hs hsS hw hwS hy hz hyz h4 h5
      · push Not at hw
        let φ : V → (S : Set V) := fun x => if h : x ∈ (S : Set V) then ⟨x, h⟩ else ⟨s, hsS⟩
        have hφ : ∀ x (h : x ∈ (S : Set V)), φ x = ⟨x, h⟩ := fun x h => dite_eq_left h
        refine not_twoColoured_cycle (H := plusGraph G S) (s := (S : Set V)) (φ := φ)
          (fun x hx y hy h => ?_) (fun x hx y hy h => ?_) h₁ (fun x hx y hy h => ?_) hw hp htwo
        · rw [hφ x hx, hφ y hy] at h
          exact congrArg Subtype.val h
        · rw [hφ x hx, hφ y hy]
          exact ⟨fun h' => h.ne (congrArg Subtype.val h'), .inl h⟩
        · rw [hφ x hx, hφ y hy]
          rw [hin hx, hin hy] at h
          exact Sum.inl.inj h
    · push Not at hs
      obtain ⟨φ, hφ, hφc⟩ := hout2 v (hs v p.start_mem_support)
      refine not_twoColoured_cycle (H := G.induce (S : Set V)ᶜ) (s := {x | x ∉ S}) (φ := φ)
        (fun x hx y hy h => ?_) (fun x hx y hy h => ?_) h₂ hφc hs hp htwo
      · rw [← hφ x hx, ← hφ y hy, h]
      · show G.Adj (φ x).1 (φ y).1
        rw [hφ x hx, hφ y hy]; exact h
  · obtain ⟨F, hF1, hF2, hF3⟩ := hF
    let F' : ℕ → Finset V := fun n => S ∪ (F n).map (Function.Embedding.subtype _)
    have hF' : ∀ n x (hx : x ∉ S), x ∈ F' n ↔ (⟨x, hx⟩ : ↥((S : Set V)ᶜ)) ∈ F n := by
      intro n x hx
      simp only [F', Finset.mem_union, Finset.mem_map, Function.Embedding.subtype_apply]
      constructor
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact absurd h hx
        · exact hy
      · exact fun h => .inr ⟨_, h, rfl⟩
    refine ⟨F', fun m n h => Finset.union_subset_union subset_rfl (Finset.map_subset_map.2 (hF1 h)),
      fun n u v p hp hu hv huv hl hinner htwo => ?_, fun v => ?_⟩
    · have hSF : ∀ {x}, x ∈ S → x ∈ (F' n : Set V) := fun h =>
        Finset.mem_coe.2 (Finset.mem_union_left _ h)
      by_cases hs : ∃ s ∈ p.support, s ∈ S
      · obtain ⟨s, hs, hsS⟩ := hs
        -- the second vertex of the path
        have hw := p.getVert_mem_support 1
        have hwu : p.getVert 1 ≠ u := fun h => by
          have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show 0 ≤ p.length by omega)
            (h.trans p.getVert_zero.symm)
          omega
        have hwv : p.getVert 1 ≠ v := fun h => by
          have := hp.getVert_injOn (show 1 ≤ p.length by omega) (show p.length ≤ p.length from le_rfl)
            (h.trans p.getVert_length.symm)
          omega
        obtain ⟨y, hy, z, hz, hyz, h4, h5⟩ := exists_two_of_path hp hw hwu hwv
        exact hmix htwo hs hsS hw (fun h => hinner _ hw hwu hwv (hSF h)) hy hz hyz h4 h5
      · push Not at hs
        obtain ⟨φ, hφ, hφc⟩ := hout2 u (hs u p.start_mem_support)
        have hφF : ∀ x ∉ S, φ x ∈ (F n : Set _) ↔ x ∈ (F' n : Set V) := fun x hx => by
          rw [Finset.mem_coe, Finset.mem_coe, hF' n x hx]
          rw [show φ x = ⟨x, hx⟩ from Subtype.ext (hφ x hx)]
        refine not_twoColoured_path (H := G.induce (S : Set V)ᶜ) (s := {x | x ∉ S}) (φ := φ)
          (fun x hx y hy h => ?_) (fun x hx y hy h => ?_) (hF2 n) hφc hs hp
          ((hφF u (hs u p.start_mem_support)).2 hu) ((hφF v (hs v p.end_mem_support)).2 hv) huv hl
          (fun x hx h4 h5 h6 => hinner x hx h4 h5 ((hφF x (hs x hx)).1 h6)) htwo
        · rw [← hφ x hx, ← hφ y hy, h]
        · show G.Adj (φ x).1 (φ y).1
          rw [hφ x hx, hφ y hy]; exact h
    · by_cases hv : v ∈ S
      · exact ⟨0, Finset.mem_union_left _ hv⟩
      · obtain ⟨n, hn⟩ := hF3 ⟨v, hv⟩
        exact ⟨n, (hF' n v hv).2 hn⟩

/-- **Lemma 4.** Every finite or countable graph of Euler genus at most `g` has an acyclic colouring with
`a(g) + 21` colours that has a closed filtration. -/
theorem lemma_four [Countable V] {G : SimpleGraph V} (hG : GenusAtMost G g) :
    ∃ c : V → Fin (maxAcyclic g + 21), IsAcyclicColoring G c ∧ HasClosedFiltration G c := by
  obtain ⟨S, h1, h2⟩ := lemma_three hG
  obtain ⟨c₁, hc₁⟩ := HasAcyclicColoring.maxAcyclic (plusGraph_genus hG h2)
  obtain ⟨c₂, hc₂, hF⟩ := lemma_two h1
  obtain ⟨c, ⟨h3, h4⟩, F, h5, h6, h7⟩ := exists_combined hc₁ hc₂ hF
  have hf := (finSumFinEquiv (m := maxAcyclic g) (n := 21)).injective
  exact ⟨finSumFinEquiv ∘ c, ⟨fun u v h h' => h3 u v h (hf h'), fun v p hp h => h4 v p hp (h.of_comp hf)⟩,
    F, h5, fun n u v p hp hu hv huv hl hin h => h6 n u v p hp hu hv huv hl hin (h.of_comp hf), h7⟩

end AcyclicGenusUniversal
