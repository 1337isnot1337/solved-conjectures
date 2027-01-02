import Conjectures.Erdos596EdgeRamsey.Engine
import Conjectures.Erdos596EdgeRamsey.ErdosRado
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Transferring the last forward edges

Sections 1–5 of `results/erdos-596-edge-ramsey/last-edges.md`: the theorem on last forward edges
(`last_forward_edges`) and its consequence for cones (`forced_cone`).
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal Set

universe u v

/-! ## The core statement for a directed relation on the smaller host -/

/-- After deleting the last forward edge at every vertex of `H`, the rest of `H` maps to related
pairs of one color, and every vertex that lost an edge has a successor in that color. The order of
the vertices of `H` is given by the injective function `ord`. -/
def LastEdgePattern {T C : Type*} {W : Type*} (fw : T → T → Prop) (H : SimpleGraph W)
    (c : T → T → C) : Prop :=
  ∃ (ord : W → ℕ) (a : W → T) (f : C), Function.Injective ord ∧
    (∀ p q r, H.Adj p q → H.Adj p r → ord p < ord q → ord q < ord r →
      fw (a p) (a q) ∧ c (a p) (a q) = f) ∧
    ∀ p q, H.Adj p q → ord p < ord q → ∃ b, fw (a p) b ∧ c (a p) b = f

theorem last_edges_core {I T Λ : Type u} {W : Type v} [Finite W] [Nonempty Λ] [Nonempty T]
    [LinearOrder I] [WellFoundedLT I]
    (hI : ∀ (f : I → I → Λ) (h : ℕ), ∃ (g : Fin h → I) (d : Λ), StrictMono g ∧
      ∀ i j, i < j → f (g i) (g j) = d)
    (fw : T → T → Prop) (H : SimpleGraph W)
    (hT : ∀ c : T → T → I → I → Λ, LastEdgePattern fw H c) :
    ∃ (V : Type u) (E : V → V → Prop) (π : V → I) (τ : V → V → T),
      (∀ x y, E x y → π x < π y) ∧
      (∀ x y z, E x y → E x z → E y z → fw (τ x z) (τ y z)) ∧
      ∀ c : V → V → Λ, ∃ (f : W → V) (d : Λ), Function.Injective f ∧ ∀ p q, H.Adj p q →
        (E (f p) (f q) ∧ c (f p) (f q) = d) ∨ (E (f q) (f p) ∧ c (f q) (f p) = d) := by
  classical
  obtain ⟨V, E, π, τ, hπ, htri, hsel⟩ := exists_layered_host (Λ := Λ) (wellFounded_lt (α := I))
    (fun t : T => t) fun _ _ t => {u | fw t u}
  refine ⟨V, E, π, τ, hπ, fun x y z h1 h2 h3 => (htri x y z h1 h2 h3).2, fun c => ?_⟩
  obtain ⟨blk, ent, m, hne, hlay, hent, hm, hmark, htrans⟩ := hsel c
  let M : T → T → I → I → Λ := fun t u i j =>
    if h : ∃ d, ∀ y ∈ blk j u, E (m i t) y ∧ c (m i t) y = d then h.choose
    else Classical.arbitrary Λ
  have hM : ∀ t u i j, fw t u → i < j →
      ∀ y ∈ blk j u, E (m i t) y ∧ c (m i t) y = M t u i j := by
    intro t u i j h h'
    have h1 := hmark i j t u h' h
    have h2 : M t u i j = h1.choose := dite_eq_left h1
    rw [h2]
    exact h1.choose_spec
  obtain ⟨ord, a, f, hord, hpat, hlast⟩ := hT M
  obtain ⟨h, hh⟩ : ∃ h : ℕ, ∀ p, ord p < h := by
    obtain ⟨b, hb⟩ := (finite_range ord).bddAbove
    exact ⟨b + 1, fun p => Nat.lt_succ_of_le (hb ⟨p, rfl⟩)⟩
  obtain ⟨g, d, hg, hgd⟩ := hI f h
  let i : W → I := fun p => g ⟨ord p, hh p⟩
  have hi : ∀ p q, ord p < ord q → i p < i q := fun p q h => hg h
  have hfi : ∀ p q, ord p < ord q → f (i p) (i q) = d := fun p q h => hgd _ _ h
  have key : ∀ p, ∃ x ∈ ent (i p) (a p), ∀ q, H.Adj p q → ord p < ord q →
      ∀ y ∈ blk (i q) (a q), E x y ∧ c x y = d := by
    intro p
    by_cases hp : ∃ q, H.Adj p q ∧ ord p < ord q
    · obtain ⟨L, hL, hLmax⟩ := (Set.toFinite {q | H.Adj p q ∧ ord p < ord q}).toFinset.exists_max_image
        ord ((Set.toFinite _).toFinset_nonempty.2 hp)
      simp only [Finite.mem_toFinset, mem_ofPred_eq] at hL hLmax
      obtain ⟨b, hb, hbf⟩ := hlast p L hL.1 hL.2
      have h1 := hM (a p) b (i p) (i L) hb (hi _ _ hL.2)
      rw [hbf, hfi _ _ hL.2] at h1
      obtain ⟨x, hx, hx1, hx2⟩ := htrans (i p) (i L) (a p) _ d b (a L) (hm _ _) h1
      refine ⟨x, hx, fun q hq hpq => ?_⟩
      by_cases hqL : q = L
      · subst hqL; exact hx1
      · have h2 : ord q < ord L := lt_of_le_of_ne (hLmax q ⟨hq, hpq⟩) fun h => hqL (hord h)
        obtain ⟨h3, h4⟩ := hpat p q L hq hL.1 hpq h2
        have h5 := hM (a p) (a q) (i p) (i q) h3 (hi _ _ hpq)
        rw [h4, hfi _ _ hpq] at h5
        exact hx2 (i q) (hi _ _ h2) (a q) d h5
    · exact ⟨_, hm _ _, fun q h1 h2 => absurd ⟨q, h1, h2⟩ hp⟩
  choose x hx hxe using key
  refine ⟨x, d, fun p q hpq => ?_, fun p q hpq => ?_⟩
  · have h1 : i p = i q := by
      rw [← hlay _ _ _ (hent _ _ (hx p)), hpq, hlay _ _ _ (hent _ _ (hx q))]
    have h2 := hg.injective h1
    exact hord (by simpa using h2)
  · rcases lt_or_gt_of_ne fun h => hpq.ne (hord h) with h | h
    · exact Or.inl (hxe p q hpq h _ (hent _ _ (hx q)))
    · exact Or.inr (hxe q p hpq.symm h _ (hent _ _ (hx p)))

/-! ## Order and cliques in a layered host -/

/-- A layered host has a well-order that refines the layers. -/
lemma exists_layer_order {V I : Type u} [LinearOrder I] [WellFoundedLT I] (π : V → I) :
    ∃ (_ : LinearOrder V) (_ : WellFoundedLT V), ∀ x y : V, π x < π y → x < y := by
  obtain ⟨o, ho⟩ := exists_wellFoundedLT V
  let j : V → I ×ₗ V := fun v => toLex (π v, v)
  have hj : Function.Injective j := fun x y h => congrArg (fun p => (ofLex p).2) h
  have hlt : ∀ x y, π x < π y → j x < j y := fun x y h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hw := InvImage.wf j (wellFounded_lt (α := I ×ₗ V))
  exact ⟨LinearOrder.lift' j hj, hw, hlt⟩

lemma fromRel_adj_of {V : Type*} {I : Type*} [Preorder I] {E : V → V → Prop} {π : V → I}
    (hπ : ∀ x y, E x y → π x < π y) {x y : V} (h : E x y) : (fromRel E).Adj x y :=
  (fromRel_adj _ _ _).2 ⟨fun e => (hπ x y h).ne (congrArg π e), Or.inl h⟩

/-- If the earlier neighbors of every vertex map to a graph without `K_{r+1}`, then the host has no
`K_{r+2}`. -/
lemma cliqueFree_of_earlier {V T I : Type*} [LinearOrder I] {E : V → V → Prop} {π : V → I}
    {τ : V → V → T} (hπ : ∀ x y, E x y → π x < π y) {A : SimpleGraph T}
    (hτ : ∀ x y z, E x y → E x z → E y z → A.Adj (τ x z) (τ y z)) {r : ℕ}
    (hA : A.CliqueFree (r + 1)) : (fromRel E).CliqueFree (r + 2) := by
  classical
  intro s hs
  have hs0 : s.Nonempty := Finset.card_pos.1 (by rw [hs.card_eq]; omega)
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image π hs0
  have h1 : ∀ x ∈ s.erase z, E x z := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rcases ((fromRel_adj _ _ _).1 (hs.isClique hx hz hne)).2 with h | h
    · exact h
    · exact absurd (hπ _ _ h) (not_lt.2 (hmax x hx))
  have h2 : ∀ x ∈ s.erase z, ∀ y ∈ s.erase z, x ≠ y → A.Adj (τ x z) (τ y z) := by
    intro x hx y hy hne
    rcases ((fromRel_adj _ _ _).1 (hs.isClique (Finset.mem_of_mem_erase hx)
      (Finset.mem_of_mem_erase hy) hne)).2 with h | h
    · exact hτ _ _ _ h (h1 x hx) (h1 y hy)
    · exact (hτ _ _ _ h (h1 y hy) (h1 x hx)).symm
  have hinj : Set.InjOn (fun x => τ x z) (s.erase z) := by
    intro x hx y hy h
    by_contra hne
    exact (h2 x hx y hy hne).ne h
  refine hA ((s.erase z).image fun x => τ x z) ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact h2 x hx y hy fun h => hab (by rw [h])
  · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hz, hs.card_eq]
    omega

/-- The symmetric coloring that gives `x ≤ y` the color `c x y`. -/
def orient {T C : Type*} [LinearOrder T] (c : T → T → C) (x y : T) : C :=
  if x ≤ y then c x y else c y x

lemma orient_of_lt {T C : Type*} [LinearOrder T] (c : T → T → C) {x y : T} (h : x < y) :
    orient c x y = c x y := ite_eq_left h.le

lemma orient_comm {T C : Type*} [LinearOrder T] (c : T → T → C) (x y : T) :
    orient c x y = orient c y x := by
  rcases lt_trichotomy x y with h | h | h
  · exact (orient_of_lt c h).trans (ite_eq_right h.not_ge).symm
  · rw [h]
  · exact (ite_eq_right h.not_ge).trans (orient_of_lt c h).symm

/-! ## The theorem of Section 1 -/

/-- The hypothesis of Section 1 for one coloring `c` of the edges of the well-ordered graph `T`.
The vertices of `H` are ordered by the injective function `ord`, and `a` and `f` are the labels and
the color. If `pq` is an edge of `H` with `q` after `p`, and `q` is not the last neighbor of `p`,
then `a p → a q` is a forward edge of color `f`. Every `p` with a later neighbor has some forward
edge `a p → b` of color `f`. -/
def LastForwardEdges {T C W : Type*} [LT T] (T' : SimpleGraph T) (H : SimpleGraph W)
    (c : T'.edgeSet → C) : Prop :=
  ∃ (ord : W → ℕ) (a : W → T) (f : C), Function.Injective ord ∧
    (∀ p q, H.Adj p q → ord p < ord q → (∃ r, H.Adj p r ∧ ord q < ord r) →
      a p < a q ∧ ∃ h : T'.Adj (a p) (a q), c ⟨s(a p, a q), h⟩ = f) ∧
    ∀ p, (∃ q, H.Adj p q ∧ ord p < ord q) →
      ∃ b, a p < b ∧ ∃ h : T'.Adj (a p) b, c ⟨s(a p, b), h⟩ = f

/-- **Theorem on last forward edges.** Let `L` be an infinite palette, `λ` its cardinality, `H` a
finite graph and `T'` a nonempty well-ordered graph. Suppose that for every coloring of the edges
of `T'` with `λ ^ (2 ^ λ)⁺` colors, `H` without its last forward edges maps to `T'` as in
`LastForwardEdges`. Then there is a well-ordered graph `G` that arrows `H` in `L`, such that the
earlier neighbors of each vertex have a map to `T'` that sends forward edges to forward edges. If
`T'` has no `K_{r+1}`, then `G` has no `K_{r+2}`. -/
theorem last_forward_edges {L C T : Type u} {W : Type v} [Finite W] (hL : ℵ₀ ≤ #L)
    (hC : #C = #L ^ Order.succ ((2 : Cardinal.{u}) ^ #L)) [Nonempty T] [LinearOrder T]
    [WellFoundedLT T] (T' : SimpleGraph T) (H : SimpleGraph W)
    (hT : ∀ c : T'.edgeSet → C, LastForwardEdges T' H c) :
    ∃ (V : Type u) (_ : LinearOrder V) (_ : WellFoundedLT V) (G : SimpleGraph V),
      Arrows G H L ∧
      (∀ z, ∃ φ : V → T, ∀ x y, x < y → y < z → G.Adj x z → G.Adj y z → G.Adj x y →
        φ x < φ y ∧ T'.Adj (φ x) (φ y)) ∧
      ∀ r : ℕ, T'.CliqueFree (r + 1) → G.CliqueFree (r + 2) := by
  have hL0 : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'
  let I : Type u := Ini (Order.succ ((2 : Cardinal.{u}) ^ #L))
  have hIc : #I = Order.succ ((2 : Cardinal.{u}) ^ #L) := mk_ini _
  have hIinf : ℵ₀ ≤ #I := by
    rw [hIc]; exact (hL.trans (cantor _).le).trans (Order.le_succ _)
  have hII : #(I → I → L) = #C := by
    have h1 : #(I → I → L) = #L ^ (#I * #I) := by
      rw [← power_def, ← power_def, ← power_mul, mul_comm]
    rw [h1, mul_eq_self hIinf, hIc, hC]
  obtain ⟨e⟩ := Cardinal.eq.1 hII
  have hcore : ∀ c : T → T → I → I → L,
      LastEdgePattern (fun x y => x < y ∧ T'.Adj x y) H c := by
    intro c
    have hC0 : Nonempty C := ⟨e fun _ _ => Classical.arbitrary L⟩
    obtain ⟨ord, a, f, h1, h2, h3⟩ := hT fun q =>
      Sym2.lift ⟨orient fun x y => e (c x y), orient_comm _⟩ q.1
    refine ⟨ord, a, e.symm f, h1, fun p q r hpq hpr h4 h5 => ?_, fun p q hpq h4 => ?_⟩
    · obtain ⟨h6, h7, h8⟩ := h2 p q hpq h4 ⟨r, hpr, h5⟩
      refine ⟨⟨h6, h7⟩, ?_⟩
      have h9 : e (c (a p) (a q)) = f := (orient_of_lt (fun x y => e (c x y)) h6).symm.trans h8
      rw [← h9, e.symm_apply_apply]
    · obtain ⟨b, h6, h7, h8⟩ := h3 p ⟨q, hpq, h4⟩
      refine ⟨b, ⟨h6, h7⟩, ?_⟩
      have h9 : e (c (a p) b) = f := (orient_of_lt (fun x y => e (c x y)) h6).symm.trans h8
      rw [← h9, e.symm_apply_apply]
  obtain ⟨V, E, π, τ, hπ, hτ, hc⟩ := last_edges_core (I := I) (erdosRado_pairs hL hIc)
    (fun x y => x < y ∧ T'.Adj x y) H hcore
  obtain ⟨_, _, hlt⟩ := exists_layer_order π
  have hE : ∀ x y, x < y → (fromRel E).Adj x y → E x y := fun x y h h' =>
    (((fromRel_adj _ _ _).1 h').2).resolve_right fun h'' => lt_asymm h (hlt _ _ (hπ _ _ h''))
  refine ⟨V, inferInstance, inferInstance, fromRel E,
    arrows_fromRel (fun x y h h' => lt_asymm (hπ _ _ h) (hπ _ _ h')) hc, fun z =>
      ⟨fun x => τ x z, fun x y h1 h2 h3 h4 h5 => ?_⟩, fun r hr => ?_⟩
  · exact hτ x y z (hE _ _ h1 h5) (hE _ _ (h1.trans h2) h3) (hE _ _ h2 h4)
  · exact cliqueFree_of_earlier hπ (fun x y z h1 h2 h3 => (hτ x y z h1 h2 h3).2) hr

/-! ## Cones -/

/-- `H` can be forced for every infinite palette by graphs without `K_r`. -/
def ForcedWithoutClique {W : Type v} (H : SimpleGraph W) (r : ℕ) : Prop :=
  ∀ L : Type u, ℵ₀ ≤ #L → ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree r ∧ Arrows G H L

lemma ForcedWithoutClique.mono {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} {r r' : ℕ}
    (h : ForcedWithoutClique.{u} H r) (hH : H' ⊑ H) (hr : r ≤ r') :
    ForcedWithoutClique.{u} H' r' := by
  intro L hL
  obtain ⟨V, G, h1, h2⟩ := h L hL
  exact ⟨V, G, h1.mono hr, h2.of_contained hH⟩

/-- The cone over `X`: a new vertex `none` joined to all vertices of `X`. -/
def cone {W : Type v} (X : SimpleGraph W) : SimpleGraph (Option W) where
  Adj
    | some x, some y => X.Adj x y
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := by
    constructor
    rintro (_ | x) (_ | y) h
    · exact h
    · trivial
    · trivial
    · exact X.symm.symm _ _ h
  loopless := by
    constructor
    rintro (_ | x) h
    · exact h
    · exact X.loopless.irrefl _ h

/-- Arrowing for colorings of the forward pairs of a linear order. -/
lemma Arrows.exists_oriented {V W : Type*} [LinearOrder V] {G : SimpleGraph V} {H : SimpleGraph W}
    {L : Type*} (h : Arrows G H L) (c : V → V → L) :
    ∃ (f : Copy H G) (d : L), ∀ x y, H.Adj x y → f x < f y → c (f x) (f y) = d := by
  obtain ⟨f, d, hd⟩ := h.exists_pair (orient c) (orient_comm c)
  exact ⟨f, d, fun x y hxy hlt => (orient_of_lt c hlt).symm.trans (hd x y hxy)⟩

/-- Ranks in a finite set: an injective map to a linear order has the same order as some injective
map to `ℕ` with values below the number of elements. -/
lemma exists_rank {W T : Type*} [Finite W] [LinearOrder T] (e : W → T)
    (he : Function.Injective e) : ∃ ord : W → ℕ, Function.Injective ord ∧
      (∀ p q, ord p < ord q ↔ e p < e q) ∧ ∀ p, ord p < Nat.card W := by
  classical
  have := Fintype.ofFinite W
  let ord : W → ℕ := fun w => (Finset.univ.filter fun w' => e w' < e w).card
  have h1 : ∀ p q, e p < e q → ord p < ord q := by
    intro p q h
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans h]
    exact ⟨p, by simpa using h, by simp⟩
  have h2 : ∀ p q, ord p < ord q ↔ e p < e q := fun p q =>
    ⟨fun h => by
      rcases lt_trichotomy (e p) (e q) with h' | h' | h'
      · exact h'
      · rw [he h'] at h; exact absurd h (lt_irrefl _)
      · exact absurd h (h1 _ _ h').not_gt, h1 p q⟩
  refine ⟨ord, fun p q h => ?_, h2, fun p => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne fun h' => hne (he h') with h' | h'
    · exact (h1 _ _ h').ne h
    · exact (h1 _ _ h').ne' h
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, Finset.mem_univ _, lt_irrefl _⟩)

/-- **Cones.** Let `X` be finite and not bipartite. If `X` can be forced for every infinite palette
without `K_{r+1}`, then the cone over `X` can be forced for every infinite palette without
`K_{r+2}`. -/
theorem forced_cone {W : Type v} [Finite W] {X : SimpleGraph W} (hX : ¬ X.Colorable 2) {r : ℕ}
    (h : ForcedWithoutClique.{u} X (r + 1)) : ForcedWithoutClique.{u} (cone X) (r + 2) := by
  classical
  intro L hL
  have hL0 : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'
  let I : Type u := Ini (Order.succ ((2 : Cardinal.{u}) ^ #L))
  have hIc : #I = Order.succ ((2 : Cardinal.{u}) ^ #L) := mk_ini _
  have hI0 : Nonempty I := mk_ne_zero_iff.1 (by rw [hIc]; exact ((cantor _).trans_le (Order.le_succ _)).ne_bot)
  have hCinf : ℵ₀ ≤ #((I → I → L) × Bool) := by
    have : Infinite L := infinite_iff.2 hL
    exact infinite_iff.1 inferInstance
  obtain ⟨T, T', hfree, harr⟩ := h _ hCinf
  obtain ⟨_, _⟩ := exists_wellFoundedLT T
  -- an edge of `X`, hence `T` is nonempty
  have hW0 : Nonempty W := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact hX ⟨Coloring.mk (fun x => isEmptyElim x) fun {x} => isEmptyElim x⟩
  have hT0 : Nonempty T := by
    have : Nonempty ((I → I → L) × Bool) := ⟨(fun _ _ => Classical.arbitrary L, true)⟩
    obtain ⟨f⟩ := harr.contained
    exact hW0.map f
  have hcore : ∀ c : T → T → I → I → L,
      LastEdgePattern (fun x y => x < y ∧ T'.Adj x y) (cone X) c := by
    intro c
    obtain ⟨e, ⟨f, bit⟩, he⟩ := harr.exists_oriented
      fun x y => (c x y, decide (∃ z, (y < z ∧ T'.Adj y z) ∧ c y z = c x y))
    have he1 : ∀ x y, X.Adj x y → e x < e y → c (e x) (e y) = f := fun x y h1 h2 =>
      congrArg Prod.fst (he x y h1 h2)
    -- a forward path with two edges
    obtain ⟨x, y, z, hxy, hyz, hlt1, hlt2⟩ : ∃ x y z, X.Adj x y ∧ X.Adj y z ∧ e x < e y ∧
        e y < e z := by
      by_contra hno
      push Not at hno
      refine hX ⟨Coloring.mk (fun x => if ∃ y, X.Adj x y ∧ e x < e y then (0 : Fin 2) else 1)
        fun {x y} hxy => ?_⟩
      rcases lt_or_gt_of_ne fun h' => hxy.ne (e.injective h') with h' | h'
      · rw [ite_eq_left ⟨y, hxy, h'⟩, ite_eq_right]
        · decide
        · rintro ⟨z, hz, hz'⟩
          exact absurd hz' (not_lt.2 (hno x y z hxy hz h'))
      · rw [ite_eq_left (c := ∃ z, X.Adj y z ∧ e y < e z) ⟨x, hxy.symm, h'⟩, ite_eq_right]
        · decide
        · rintro ⟨z, hz, hz'⟩
          exact absurd hz' (not_lt.2 (hno y x z hxy.symm hz h'))
    have hbit : bit = true := by
      have h1 := congrArg Prod.snd (he x y hxy hlt1)
      simp only at h1
      rw [← h1, decide_eq_true_iff]
      exact ⟨e z, ⟨hlt2, e.toHom.map_adj hyz⟩, by rw [he1 _ _ hyz hlt2, he1 _ _ hxy hlt1]⟩
    have hsucc : ∀ w w', X.Adj w w' → ∃ b, (e w < b ∧ T'.Adj (e w) b) ∧ c (e w) b = f := by
      intro w w' hw
      rcases lt_or_gt_of_ne fun h' => hw.ne (e.injective h') with h' | h'
      · exact ⟨e w', ⟨h', e.toHom.map_adj hw⟩, he1 _ _ hw h'⟩
      · have h1 := congrArg Prod.snd (he w' w hw.symm h')
        simp only [hbit, decide_eq_true_iff] at h1
        obtain ⟨b, hb, hb'⟩ := h1
        exact ⟨b, hb, hb'.trans (he1 _ _ hw.symm h')⟩
    obtain ⟨ord, ho1, ho2, ho3⟩ := exists_rank e e.injective
    let a : Option W → T := fun o => match o with
      | none => e x
      | some w => if ∃ w', X.Adj w w' then e w else e x
    refine ⟨fun o => o.elim (Nat.card W) ord, a, f, ?_, ?_, ?_⟩
    · rintro (_ | p) (_ | q) hpq
      · rfl
      · exact absurd hpq (ho3 q).ne'
      · exact absurd hpq (ho3 p).ne
      · exact congrArg some (ho1 hpq)
    · rintro (_ | p) (_ | q) r hpq hpr h1 h2
      · exact absurd h1 (lt_irrefl _)
      · exact absurd h1 (ho3 q).not_gt
      · rcases r with _ | r
        · exact absurd h2 (lt_irrefl _)
        · exact absurd h2 (ho3 r).not_gt
      · have h3 : X.Adj p q := hpq
        have h4 : a (some p) = e p := ite_eq_left ⟨q, h3⟩
        have h5 : a (some q) = e q := ite_eq_left ⟨p, h3.symm⟩
        rw [h4, h5]
        have h6 := (ho2 p q).1 h1
        exact ⟨⟨h6, e.toHom.map_adj h3⟩, he1 _ _ h3 h6⟩
    · rintro (_ | p) q hpq h1
      · rcases q with _ | q
        · exact absurd h1 (lt_irrefl _)
        · exact absurd h1 (ho3 q).not_gt
      · by_cases h2 : ∃ w', X.Adj p w'
        · have h4 : a (some p) = e p := ite_eq_left h2
          rw [h4]
          exact hsucc p _ h2.choose_spec
        · have h4 : a (some p) = e x := ite_eq_right h2
          rw [h4]
          exact hsucc x y hxy
  obtain ⟨V, E, π, τ, hπ, hτ, hc⟩ := last_edges_core (I := I) (erdosRado_pairs hL hIc)
    (fun x y => x < y ∧ T'.Adj x y) (cone X) hcore
  exact ⟨V, fromRel E, cliqueFree_of_earlier hπ (fun x y z h1 h2 h3 => (hτ x y z h1 h2 h3).2) hfree,
    arrows_fromRel (fun x y h h' => lt_asymm (hπ _ _ h) (hπ _ _ h')) hc⟩

end Erdos596EdgeRamsey
