import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The sharp threshold subgraph bound above Mantel's theorem

Lean version of `results/erdos-threshold-subgraphs/PROOF.md`.  A threshold subgraph is a
subgraph whose vertices carry natural weights such that a vertex set contains an edge
exactly when its weight exceeds a natural number `t`.  `tau G` is the largest number of
edges of a threshold subgraph of `G`, and `book G` is the maximum of
`d(u) + |N(u) ∩ N(v)|` over ordered adjacent pairs `(u, v)`.

`Fstrict n` is the minimum of `tau` over graphs on `Fin n` with `4m > n²`, and `Fplus n`
the minimum over graphs with `4m ≥ n² + 4`.  The main statements are `sharp_bounds`,
`finite_inequality`, `sharp_constant`, `weak_cutoff_constant`, `array_equality`,
`cycle_complement_equality` and `sharp_threshold_bound`.
-/

namespace ErdosThresholdSubgraphs

open Finset SimpleGraph

/-- `H` is a threshold subgraph of `G`. -/
def IsThresholdSubgraphOf {V : Type*} (H G : SimpleGraph V) : Prop :=
  H ≤ G ∧
  ∃ (w : V → ℕ) (t : ℕ), ∀ S : Finset V,
    (∃ u ∈ S, ∃ v ∈ S, H.Adj u v) ↔ t < ∑ x ∈ S, w x

/-- The number of edges. -/
noncomputable def edges {V : Type*} (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

/-- The degree of a vertex. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (u : V) : ℕ := (G.neighborSet u).ncard

/-- The number of common neighbours. -/
noncomputable def codeg {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  (G.commonNeighbors u v).ncard

/-- The sum of the squared degrees. -/
noncomputable def degreeSquareSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ x, deg G x ^ 2

open Classical in
/-- The maximum of `d(u) + b(u,v)` over ordered adjacent pairs; zero if there is no edge. -/
noncomputable def book {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ : Finset (V × V)).sup fun p => if G.Adj p.1 p.2 then deg G p.1 + codeg G p.1 p.2 else 0

/-- The largest number of edges in a threshold subgraph. -/
noncomputable def tau {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ H, IsThresholdSubgraphOf H G ∧ edges H = k}

section Basic

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma deg_eq [DecidableEq V] [DecidableRel G.Adj] (u : V) : deg G u = G.degree u := by
  rw [deg, ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

lemma codeg_eq [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    codeg G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  rw [codeg, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_commonNeighbors]

lemma edges_eq [DecidableEq V] [DecidableRel G.Adj] : edges G = G.edgeFinset.card := by
  rw [edges, ← Set.ncard_coe_finset, coe_edgeFinset]

omit [Fintype V] in
lemma bot_threshold : IsThresholdSubgraphOf (⊥ : SimpleGraph V) G :=
  ⟨bot_le, fun _ => 0, 0, fun S => by simp⟩

lemma tau_bddAbove : BddAbove {k | ∃ H, IsThresholdSubgraphOf H G ∧ edges H = k} := by
  refine ⟨edges G, ?_⟩
  rintro k ⟨H, hH, rfl⟩
  exact Set.ncard_le_ncard (edgeSet_mono hH.1) (Set.toFinite _)

lemma le_tau {H : SimpleGraph V} (h : IsThresholdSubgraphOf H G) : edges H ≤ tau G :=
  le_csSup (tau_bddAbove G) ⟨H, h, rfl⟩

omit [Fintype V] in
lemma tau_le {N : ℕ} (h : ∀ H, IsThresholdSubgraphOf H G → edges H ≤ N) : tau G ≤ N := by
  refine csSup_le ⟨_, ⊥, bot_threshold G, rfl⟩ ?_
  rintro k ⟨H, hH, rfl⟩
  exact h H hH

/-- The maximum defining `tau` is attained. -/
theorem exists_tau : ∃ H, IsThresholdSubgraphOf H G ∧ edges H = tau G :=
  Nat.sSup_mem (s := {k | ∃ H, IsThresholdSubgraphOf H G ∧ edges H = k})
    ⟨_, ⊥, bot_threshold G, rfl⟩ (tau_bddAbove G)

/-- Deleting edges cannot increase `tau`. -/
theorem tau_mono {G G' : SimpleGraph V} (h : G ≤ G') : tau G ≤ tau G' :=
  tau_le G fun _ hH => le_tau G' ⟨hH.1.trans h, hH.2⟩

lemma le_book {u v : V} (h : G.Adj u v) : deg G u + codeg G u v ≤ book G := by
  classical
  have := le_sup (s := (univ : Finset (V × V)))
    (f := fun p => if G.Adj p.1 p.2 then deg G p.1 + codeg G p.1 p.2 else 0) (mem_univ (u, v))
  simpa only [book, ite_eq_left h] using this

lemma book_le {N : ℕ} (h : ∀ u v, G.Adj u v → deg G u + codeg G u v ≤ N) : book G ≤ N := by
  classical
  refine Finset.sup_le fun p _ => ?_
  split_ifs with hp
  · exact h _ _ hp
  · exact Nat.zero_le _

lemma exists_book (h : ∃ u v, G.Adj u v) :
    ∃ u v, G.Adj u v ∧ book G = deg G u + codeg G u v := by
  classical
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨⟨u, v⟩, -, he⟩ := exists_mem_eq_sup (univ : Finset (V × V)) ⟨(a, b), mem_univ _⟩
    (fun p => if G.Adj p.1 p.2 then deg G p.1 + codeg G p.1 p.2 else 0)
  change book G = _ at he
  by_cases huv : G.Adj u v
  · exact ⟨u, v, huv, by simpa only [ite_eq_left huv] using he⟩
  · simp only [ite_eq_right huv] at he
    have h1 := le_book G hab
    exact ⟨a, b, hab, by omega⟩

end Basic

/-! ## Section 2: a star and the triangles on one edge -/

section Star

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- All edges at `u` together with the edges from `v` to the common neighbours. -/
theorem star_triangle {u v : V} (huv : G.Adj u v) :
    ∃ H, IsThresholdSubgraphOf H G ∧ edges H = deg G u + codeg G u v := by
  classical
  set N := G.neighborFinset u with hN
  set C := G.neighborFinset u ∩ G.neighborFinset v with hC
  set P := N \ insert v C with hP
  set H : SimpleGraph V :=
    { Adj := fun x y => (x = u ∧ y ∈ N) ∨ (y = u ∧ x ∈ N) ∨ (x = v ∧ y ∈ C) ∨ (y = v ∧ x ∈ C)
      symm := ⟨fun x y h => by tauto⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [N, C] at h⟩ }
    with hH
  have hadj : ∀ x y, H.Adj x y ↔
      (x = u ∧ y ∈ N) ∨ (y = u ∧ x ∈ N) ∨ (x = v ∧ y ∈ C) ∨ (y = v ∧ x ∈ C) := fun _ _ => Iff.rfl
  have hvu : v ≠ u := huv.ne'
  have huC : u ∉ C := by simp [C]
  have hvC : v ∉ C := by simp [C]
  have hvN : v ∈ N := by simpa [N] using huv
  have hCN : C ⊆ N := inter_subset_left
  have huN : u ∉ N := by simp [N]
  have huP : u ∉ P := fun h => huN (mem_sdiff.1 h).1
  have hvP : v ∉ P := by simp [P]
  set p := P.card with hp
  set R := p + C.card * (p + 1) + 1 with hR
  set w : V → ℕ := fun x =>
    if x = u then R else if x = v then R - p else if x ∈ C then p + 1
    else if x ∈ P then 1 else 0 with hw
  have wu : w u = R := by simp [w]
  have wv : w v = R - p := by simp [w, hvu]
  have wC : ∀ x ∈ C, w x = p + 1 := by
    intro x hx
    have h1 : x ≠ u := fun h => huC (h ▸ hx)
    have h2 : x ≠ v := fun h => hvC (h ▸ hx)
    simp [w, h1, h2, hx]
  have wP : ∀ x ∈ P, w x = 1 := by
    intro x hx
    have h1 : x ≠ u := fun h => huP (h ▸ hx)
    have h2 : x ≠ v := fun h => hvP (h ▸ hx)
    have h3 : x ∉ C := fun h => (mem_sdiff.1 hx).2 (mem_insert_of_mem h)
    simp [w, h1, h2, h3, hx]
  have w0 : ∀ x, x ≠ u → x ≠ v → x ∉ C → x ∉ P → w x = 0 := by
    intro x h1 h2 h3 h4
    simp [w, h1, h2, h3, h4]
  have hpR : p < R := by omega
  have hNw : ∀ y ∈ N, R < w u + w y := by
    intro y hy
    rw [wu]
    by_cases hyv : y = v
    · subst hyv; omega
    by_cases hyC : y ∈ C
    · rw [wC y hyC]; omega
    have : y ∈ P := mem_sdiff.2 ⟨hy, by simp [hyv, hyC]⟩
    rw [wP y this]; omega
  have hCw : ∀ y ∈ C, R < w v + w y := by
    intro y hy
    rw [wv, wC y hy]; omega
  have hsumP : ∑ x ∈ P, w x = p := by
    rw [sum_congr rfl wP, sum_const, smul_eq_mul, mul_one]
  have hsumC : ∑ x ∈ C, w x = C.card * (p + 1) := by
    rw [sum_congr rfl wC, sum_const, smul_eq_mul]
  have hbound : ∀ S T : Finset V, (∀ x ∈ S, x ∉ T → w x = 0) → ∑ x ∈ S, w x ≤ ∑ x ∈ T, w x := by
    intro S T h
    calc ∑ x ∈ S, w x = ∑ x ∈ S ∩ T, w x :=
          (sum_subset inter_subset_left fun x hx hx' =>
            h x hx fun hT => hx' (mem_inter.2 ⟨hx, hT⟩)).symm
      _ ≤ ∑ x ∈ T, w x := sum_le_sum_of_subset inter_subset_right
  refine ⟨H, ⟨?_, w, R, fun S => ⟨?_, ?_⟩⟩, ?_⟩
  · intro x y h
    rcases (hadj x y).1 h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa [N] using h
    · exact (by simpa [N] using h : G.Adj y x).symm
    · exact (mem_neighborFinset _ _ _).1 (mem_inter.1 h).2
    · exact ((mem_neighborFinset _ _ _).1 (mem_inter.1 h).2).symm
  · rintro ⟨x, hx, y, hy, h⟩
    have h2 : w x + w y ≤ ∑ z ∈ S, w z := by
      rw [← sum_pair h.ne]
      refine sum_le_sum_of_subset fun z hz => ?_
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    refine lt_of_lt_of_le ?_ h2
    rcases (hadj x y).1 h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hNw y h
    · rw [add_comm]; exact hNw x h
    · exact hCw y h
    · rw [add_comm]; exact hCw x h
  · intro hlt
    by_contra hno
    have hind : ∀ x ∈ S, ∀ y ∈ S, ¬H.Adj x y := fun x hx y hy h => hno ⟨x, hx, y, hy, h⟩
    refine absurd hlt (not_lt.2 ?_)
    by_cases huS : u ∈ S
    · refine (hbound S {u} fun x hx hxu => ?_).trans (by rw [sum_singleton, wu])
      rw [mem_singleton] at hxu
      have hxN : x ∉ N := fun h => hind u huS x hx ((hadj _ _).2 (Or.inl ⟨rfl, h⟩))
      exact w0 x hxu (fun h => hxN (h ▸ hvN)) (fun h => hxN (hCN h))
        (fun h => hxN (mem_sdiff.1 h).1)
    by_cases hvS : v ∈ S
    · refine (hbound S (insert v P) fun x hx hxT => ?_).trans
        (by rw [sum_insert hvP, wv, hsumP]; omega)
      rw [mem_insert, not_or] at hxT
      exact w0 x (fun h => huS (h ▸ hx)) hxT.1
        (fun h => hind v hvS x hx ((hadj _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))) hxT.2
    · have hdisj : Disjoint P C :=
        disjoint_left.2 fun x hx h => (mem_sdiff.1 hx).2 (mem_insert_of_mem h)
      refine (hbound S (P ∪ C) fun x hx hxT => ?_).trans
        (by rw [sum_union hdisj, hsumP, hsumC]; omega)
      rw [mem_union, not_or] at hxT
      exact w0 x (fun h => huS (h ▸ hx)) (fun h => hvS (h ▸ hx)) hxT.2 hxT.1
  · have hset : H.edgeSet = ↑(N.image (fun x => s(u, x)) ∪ C.image (fun x => s(v, x))) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeSet, hadj, coe_union, coe_image, Set.mem_union, Set.mem_image,
          mem_coe, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact Or.inl ⟨y, h, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨x, h, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨y, h, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨x, h, Or.inr ⟨rfl, rfl⟩⟩
        · rintro (⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact Or.inl ⟨rfl, hz⟩
          · exact Or.inr (Or.inl ⟨rfl, hz⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hz⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, hz⟩))
    have hinj : ∀ a : V, Function.Injective fun x => s(a, x) := fun a x y h =>
      Sym2.congr_right.1 h
    have hdisj : Disjoint (N.image fun x => s(u, x)) (C.image fun x => s(v, x)) := by
      refine disjoint_left.2 fun e h1 h2 => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨y, hy, h⟩ := mem_image.1 h2
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvu h
      · exact huC (h ▸ hy)
    rw [edges, hset, Set.ncard_coe_finset, card_union_of_disjoint hdisj,
      card_image_of_injective _ (hinj u), card_image_of_injective _ (hinj v), deg_eq,
      codeg_eq, ← card_neighborFinset_eq_degree]

theorem book_le_tau : book G ≤ tau G := by
  refine book_le G fun u v h => ?_
  obtain ⟨H, hH, he⟩ := star_triangle G h
  exact he ▸ le_tau G hH

lemma deg_le_book (u : V) : deg G u ≤ book G := by
  rcases Set.eq_empty_or_nonempty (G.neighborSet u) with h | ⟨v, hv⟩
  · simp [deg, h]
  · exact (Nat.le_add_right _ _).trans (le_book G hv)

/-- In a `K₄`-free graph no threshold subgraph beats the star and triangles on one edge. -/
theorem edges_le_book (hK : G.CliqueFree 4) {H : SimpleGraph V}
    (hH : IsThresholdSubgraphOf H G) : edges H ≤ book G := by
  classical
  obtain ⟨hle, w, t, hw⟩ := hH
  by_cases hne : H.edgeSet = ∅
  · simp [edges, hne]
  have : Nonempty V := by
    obtain ⟨e, -⟩ := Set.nonempty_iff_ne_empty.2 hne
    induction e using Sym2.ind with
    | _ x y => exact ⟨x⟩
  have pair : ∀ x y, x ≠ y → (H.Adj x y ↔ t < w x + w y) := by
    intro x y hxy
    rw [← sum_pair hxy, ← hw {x, y}]
    constructor
    · exact fun h => ⟨x, by simp, y, by simp, h⟩
    · rintro ⟨a, ha, b, hb, h⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (H.irrefl h).elim
      · exact h
      · exact h.symm
      · exact (H.irrefl h).elim
  have dom : ∀ a x y, H.Adj x y → a ≠ x → w y ≤ w a → H.Adj a x := by
    intro a x y h hax hle'
    refine (pair a x hax).2 ?_
    have := (pair x y h.ne).1 h
    omega
  obtain ⟨u, -, hu⟩ := exists_max_image univ w univ_nonempty
  have domu : ∀ x y, H.Adj x y → x ≠ u → H.Adj u x := fun x y h hx =>
    dom u x y h (Ne.symm hx) (hu y (mem_univ _))
  set X := univ.filter fun x => x ≠ u ∧ ∃ y, y ≠ u ∧ H.Adj x y with hX
  have hinj : ∀ a : V, Function.Injective fun x => s(a, x) := fun a x y h =>
    Sym2.congr_right.1 h
  have hstar : ∀ x y, H.Adj x y → x = u → s(x, y) ∈ (G.neighborFinset u).image (s(u, ·)) := by
    intro x y h hx
    subst hx
    exact mem_image_of_mem _ (by simpa using hle h)
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · have hsub : H.edgeSet ⊆ ↑((G.neighborFinset u).image (s(u, ·))) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        by_cases hx : x = u
        · exact hstar x y he hx
        by_cases hy : y = u
        · rw [Sym2.eq_swap]; exact hstar y x he.symm hy
        have : x ∈ X := mem_filter.2 ⟨mem_univ _, hx, y, hy, he⟩
        rw [hXe] at this
        simp at this
    refine le_trans ?_ (deg_le_book G u)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, card_image_of_injective _ (hinj u), deg_eq,
      card_neighborFinset_eq_degree]
  · obtain ⟨v, hvX, hv⟩ := exists_max_image X w hXne
    obtain ⟨-, hvu, z, hzu, hvz⟩ := mem_filter.1 hvX
    have huv : H.Adj u v := domu v z hvz hvu
    have hsub : H.edgeSet ⊆ ↑((G.neighborFinset u).image (s(u, ·)) ∪
        (G.neighborFinset u ∩ G.neighborFinset v).image (s(v, ·))) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        rw [coe_union]
        by_cases hx : x = u
        · exact Or.inl (hstar x y he hx)
        by_cases hy : y = u
        · rw [Sym2.eq_swap]; exact Or.inl (hstar y x he.symm hy)
        have hxX : x ∈ X := mem_filter.2 ⟨mem_univ _, hx, y, hy, he⟩
        have hyX : y ∈ X := mem_filter.2 ⟨mem_univ _, hy, x, hx, he.symm⟩
        have mem : ∀ a, H.Adj v a → a ≠ u → H.Adj u a →
            s(v, a) ∈ (G.neighborFinset u ∩ G.neighborFinset v).image (s(v, ·)) := by
          intro a h1 _ h3
          refine mem_image_of_mem _ (mem_inter.2 ⟨?_, ?_⟩)
          · simpa using hle h3
          · simpa using hle h1
        by_cases hxv : x = v
        · subst hxv
          exact Or.inr (mem y he hy (domu y x he.symm hy))
        by_cases hyv : y = v
        · subst hyv
          rw [Sym2.eq_swap]
          exact Or.inr (mem x he.symm hx (domu x y he hx))
        have h1 : H.Adj v x := dom v x y he (Ne.symm hxv) (hv y hyX)
        have h2 : H.Adj v y := dom v y x he.symm (Ne.symm hyv) (hv x hxX)
        have h3 : G.IsNClique 3 {v, x, y} :=
          is3Clique_triple_iff.2 ⟨hle h1, hle h2, hle he⟩
        refine (hK _ (h3.insert (a := u) fun b hb => ?_)).elim
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact hle huv
        · exact hle (domu _ _ he hx)
        · exact hle (domu _ _ he.symm hy)
    have hadj : G.Adj u v := hle huv
    refine le_trans ?_ (le_book G hadj)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (card_union_le _ _).trans (le_of_eq ?_)
    rw [card_image_of_injective _ (hinj u), card_image_of_injective _ (hinj v), deg_eq,
      codeg_eq, card_neighborFinset_eq_degree]

/-- `τ = M` for `K₄`-free graphs. -/
theorem tau_eq_book (hK : G.CliqueFree 4) : tau G = book G :=
  le_antisymm (tau_le G fun _ hH => edges_le_book G hK hH) (book_le_tau G)

end Star

/-! ## Section 3: counting each edge once -/

/-- One of the two other edges of a triangle whose edge `uv` has surplus `S ≥ 2`. -/
private lemma surplus_pos {S S₁ b b₁ h : ℚ} (hS : 2 ≤ S) (hSb : S ≤ 3 * b) (hh : 0 ≤ h)
    (hb₁ : 0 < b₁) (hb₁le : b₁ ≤ b + h) (h1 : 3 * h + 2 * S - 3 ≤ -S₁) :
    S₁ / b₁ ≤ -(S / b / 2) := by
  have hb : 0 < b := by linarith
  have hT : S₁ ≤ -(3 * h + S / 2) := by linarith
  have hprod : 0 ≤ h * (6 * b - S) := mul_nonneg hh (by linarith)
  rw [div_le_iff₀ hb₁, show -(S / b / 2) * b₁ = -(S * b₁) / (2 * b) by field_simp,
    le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hb₁le (show (0 : ℚ) ≤ S by linarith),
    mul_le_mul_of_nonneg_right hT (show (0 : ℚ) ≤ 2 * b by linarith)]

private lemma surplus_edge {du dv dw b b₁ b₂ n M K : ℕ} (hincl : du + dv + dw ≤ n + b + b₁ + b₂)
    (hu : du + b ≤ M) (hu1 : du + b₁ ≤ M) (hv : dv + b ≤ M) (hv2 : dv + b₂ ≤ M)
    (hK : 3 * M + n ≤ K + 1) (hS : K + 2 ≤ 3 * du + 3 * dv)
    (hSb : 3 * du + 3 * dv ≤ K + 3 * b) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ((3 * du + 3 * dv - K : ℚ)) / b + (3 * du + 3 * dw - K) / b₁ +
      (3 * dv + 3 * dw - K) / b₂ ≤ 0 := by
  have c1 : (du : ℚ) + dv + dw ≤ n + b + b₁ + b₂ := by exact_mod_cast hincl
  have c2 : (du : ℚ) + b ≤ M := by exact_mod_cast hu
  have c3 : (du : ℚ) + b₁ ≤ M := by exact_mod_cast hu1
  have c4 : (dv : ℚ) + b ≤ M := by exact_mod_cast hv
  have c5 : (dv : ℚ) + b₂ ≤ M := by exact_mod_cast hv2
  have c6 : 3 * (M : ℚ) + n ≤ K + 1 := by exact_mod_cast hK
  have c7 : (K : ℚ) + 2 ≤ 3 * du + 3 * dv := by exact_mod_cast hS
  have c8 : 3 * (du : ℚ) + 3 * dv ≤ K + 3 * b := by exact_mod_cast hSb
  -- here `h = M - du - b` for the edge `uw` and `h = M - dv - b` for the edge `vw`
  have k1 := surplus_pos (S := 3 * du + 3 * dv - K) (S₁ := 3 * du + 3 * dw - K) (b := b)
    (b₁ := b₁) (h := (M : ℚ) - du - b) (by linarith) (by linarith) (by linarith)
    (by exact_mod_cast hb₁) (by linarith) (by linarith)
  have k2 := surplus_pos (S := 3 * du + 3 * dv - K) (S₁ := 3 * dv + 3 * dw - K) (b := b)
    (b₁ := b₂) (h := (M : ℚ) - dv - b) (by linarith) (by linarith) (by linarith)
    (by exact_mod_cast hb₂) (by linarith) (by linarith)
  linarith

section Count

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private lemma surplus_sum [DecidableEq V] [DecidableRel G.Adj] (M K : ℕ)
    (hM : ∀ u v, G.Adj u v → G.degree u + (G.neighborFinset u ∩ G.neighborFinset v).card ≤ M)
    (hn : 3 * Fintype.card V ≤ K) (hK : 3 * M + Fintype.card V ≤ K + 1) (hmod : K % 3 ≤ 1) :
    ∑ u, ∑ v, (if G.Adj u v then (3 * G.degree u + 3 * G.degree v - K : ℚ) else 0) ≤ 0 := by
  set b : V → V → ℕ := fun u v => (G.neighborFinset u ∩ G.neighborFinset v).card with hb
  set S : V → V → ℚ := fun u v => (3 * G.degree u + 3 * G.degree v - K : ℚ) with hS
  set f : V → V → ℚ := fun u v => S u v / b u v with hf
  set T : V → V → V → Prop := fun u v w => G.Adj u v ∧ G.Adj u w ∧ G.Adj v w with hT
  have bcomm : ∀ u v, b u v = b v u := fun u v => by simp only [b, inter_comm]
  have fcomm : ∀ u v, f u v = f v u := fun u v => by
    simp only [f, S, bcomm u v]; ring
  have hunion : ∀ u v, (G.neighborFinset u ∪ G.neighborFinset v).card + b u v
      = G.degree u + G.degree v := fun u v => by
    simp only [b, card_union_add_card_inter, card_neighborFinset_eq_degree]
  have hdeg : ∀ u v, G.degree u + G.degree v ≤ Fintype.card V + b u v := fun u v => by
    have := hunion u v
    have := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
    omega
  have hincl : ∀ u v w,
      G.degree u + G.degree v + G.degree w ≤ Fintype.card V + b u v + b u w + b v w := by
    intro u v w
    have h1 := hunion u v
    have h2 := card_union_add_card_inter (G.neighborFinset u ∪ G.neighborFinset v)
      (G.neighborFinset w)
    have h3 : ((G.neighborFinset u ∪ G.neighborFinset v) ∩ G.neighborFinset w).card
        ≤ b u w + b v w := by
      rw [union_inter_distrib_right]; exact card_union_le _ _
    have h4 := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w)
    rw [card_neighborFinset_eq_degree] at h2
    omega
  have tri : ∀ u v w, T u v w → f u v + f u w + f v w ≤ 0 := by
    rintro u v w ⟨huv, huw, hvw⟩
    have pos : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → 0 < S x y →
        f x y + f x z + f y z ≤ 0 := by
      intro x y z hxy hxz hyz hpos
      have hpos' : K < 3 * G.degree x + 3 * G.degree y := by
        have : (K : ℚ) < 3 * G.degree x + 3 * G.degree y := by
          simp only [S] at hpos; linarith
        exact_mod_cast this
      have bpos : ∀ p q r, G.Adj p r → G.Adj q r → 0 < b p q := fun p q r h1 h2 =>
        card_pos.2 ⟨r, mem_inter.2 ⟨by simpa using h1, by simpa using h2⟩⟩
      have := hdeg x y
      exact surplus_edge (b := b x y) (b₁ := b x z) (b₂ := b y z) (hincl x y z)
        (hM x y hxy) (hM x z hxz)
        (by have := hM y x hxy.symm; rwa [inter_comm] at this) (hM y z hyz)
        hK (by omega) (by omega) (bpos x z y hxy hyz.symm) (bpos y z x hxy.symm hxz.symm)
    have nonpos : ∀ x y, S x y ≤ 0 → f x y ≤ 0 := fun x y h =>
      div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    by_cases h1 : 0 < S u v
    · exact pos u v w huv huw hvw h1
    by_cases h2 : 0 < S u w
    · have := pos u w v huw huv hvw.symm h2
      rw [fcomm w v] at this; linarith
    by_cases h3 : 0 < S v w
    · have := pos v w u hvw huv.symm huw.symm h3
      rw [fcomm v u, fcomm w u] at this; linarith
    linarith [nonpos u v (not_lt.1 h1), nonpos u w (not_lt.1 h2), nonpos v w (not_lt.1 h3)]
  classical
  set A := ∑ u, ∑ v, ∑ w, (if T u v w then f u v else 0) with hA
  have e2 : ∑ u, ∑ v, ∑ w, (if T u v w then f u w else 0) = A := by
    rw [hA]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => if_congr ?_ rfl rfl
    simp only [T, G.adj_comm v w]; tauto
  have e3 : ∑ u, ∑ v, ∑ w, (if T u v w then f v w else 0) = A := by
    rw [← e2, sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ =>
      if_congr ?_ rfl rfl
    simp only [T, G.adj_comm v u]; tauto
  have hA0 : A ≤ 0 := by
    have h : ∑ u, ∑ v, ∑ w, (if T u v w then f u v + f u w + f v w else 0) ≤ 0 :=
      sum_nonpos fun u _ => sum_nonpos fun v _ => sum_nonpos fun w _ => by
        split_ifs with h
        · exact tri u v w h
        · exact le_rfl
    simp only [ite_add_zero, sum_add_distrib] at h
    rw [e2, e3, ← hA] at h
    linarith
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) hA0
  by_cases huv : G.Adj u v
  · have hw : ∑ w, (if T u v w then f u v else 0) = (b u v : ℚ) * f u v := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext w
      simp [T, huv]
    rw [ite_eq_left huv, hw]
    change S u v ≤ _
    by_cases h0 : b u v = 0
    · have h1 := hdeg u v
      have : 3 * G.degree u + 3 * G.degree v ≤ K := by omega
      have : (3 * G.degree u + 3 * G.degree v : ℚ) ≤ K := by exact_mod_cast this
      simp only [h0, Nat.cast_zero, zero_mul, S]; linarith
    · have : (b u v : ℚ) ≠ 0 := by exact_mod_cast h0
      exact le_of_eq (by simp only [f]; field_simp)
  · have : ∀ w, ¬T u v w := fun w h => huv h.1
    simp [this, huv]

/-- `ε` is `0` if `3 ∣ n` and `1` otherwise. -/
def eps (n : ℕ) : ℕ := if n % 3 = 0 then 0 else 1

lemma sq_edges_le : 4 * edges G ^ 2 ≤ Fintype.card V * degreeSquareSum G := by
  classical
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges, card_univ, ← edges_eq] at h
  have : degreeSquareSum G = ∑ x, G.degree x ^ 2 :=
    sum_congr rfl fun x _ => by rw [deg_eq]
  rw [this]
  linarith

/-- The finite inequality `M ≥ Q/m - (n - ε)/3` above the Mantel bound, cleared of
denominators. -/
theorem degree_book (h : Fintype.card V ^ 2 < 4 * edges G) :
    3 * degreeSquareSum G + eps (Fintype.card V) * edges G ≤
      edges G * (3 * book G + Fintype.card V) := by
  classical
  set n := Fintype.card V with hn
  set m := edges G with hm
  set M := book G with hM
  set e := eps n with he
  have heps : e ≤ 1 ∧ e ≤ n := by
    simp only [e, eps]; split_ifs <;> omega
  set K := max (3 * n) (3 * M + n - e) with hK
  have hmod : K % 3 ≤ 1 := by
    have : (3 * M + n - e) % 3 ≤ 1 := by
      have := heps
      simp only [e, eps] at this ⊢
      split_ifs at this ⊢ <;> omega
    rcases max_cases (3 * n) (3 * M + n - e) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hK, h1] <;> omega
  have hsum := surplus_sum G M K
    (fun u v huv => by
      have := le_book G huv
      rwa [deg_eq, codeg_eq] at this)
    (le_max_left _ _) (by have := le_max_right (3 * n) (3 * M + n - e); omega) hmod
  have hQ : degreeSquareSum G = ∑ x, G.degree x ^ 2 :=
    sum_congr rfl fun x _ => by rw [deg_eq]
  have h1 : ∀ u, ∑ v, (if G.Adj u v then (3 * G.degree u + 3 * G.degree v - K : ℚ) else 0)
      = (3 * (G.degree u : ℚ) - K) * G.degree u +
        ∑ v, (if G.Adj u v then 3 * (G.degree v : ℚ) else 0) := by
    intro u
    have : ∀ v, (if G.Adj u v then (3 * G.degree u + 3 * G.degree v - K : ℚ) else 0)
        = (if G.Adj u v then (3 * (G.degree u : ℚ) - K) else 0)
          + (if G.Adj u v then 3 * (G.degree v : ℚ) else 0) := by
      intro v; split_ifs <;> ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, ← sum_filter, sum_const,
      ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have h2 : ∑ u, ∑ v, (if G.Adj u v then 3 * (G.degree v : ℚ) else 0)
      = ∑ v, 3 * (G.degree v : ℚ) * G.degree v := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun u => G.Adj u v) = G.neighborFinset v := by
      ext u; simp [G.adj_comm]
    rw [this, card_neighborFinset_eq_degree, mul_comm]
  have h3 : ∑ u, ∑ v, (if G.Adj u v then (3 * G.degree u + 3 * G.degree v - K : ℚ) else 0)
      = 6 * (degreeSquareSum G : ℚ) - 2 * m * K := by
    have hdeg : ∑ u, (G.degree u : ℚ) = 2 * m := by
      rw [hm, edges_eq]
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hQ' : ∑ u, (G.degree u : ℚ) ^ 2 = degreeSquareSum G := by
      rw [hQ]; push_cast; rfl
    rw [sum_congr rfl fun u _ => h1 u, sum_add_distrib, h2, ← sum_add_distrib, ← hQ',
      show (2 : ℚ) * m * K = (∑ u, (G.degree u : ℚ)) * K by rw [hdeg], sum_mul, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by ring
  have hmain : 3 * degreeSquareSum G ≤ m * K := by
    have : 3 * (degreeSquareSum G : ℚ) ≤ m * K := by
      rw [h3] at hsum; linarith
    exact_mod_cast this
  have hcs := sq_edges_le G
  rw [← hn, ← hm] at hcs
  have hm0 : 0 < m := by
    have := Nat.zero_le (n ^ 2); omega
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hcs
      simp only [zero_mul, nonpos_iff_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
        pow_eq_zero_iff, ne_eq, not_false_eq_true] at hcs
      omega
    · exact h0
  have hQbig : n * m < degreeSquareSum G := by
    have h4 : n * (n * m) < n * degreeSquareSum G := by
      refine lt_of_lt_of_le ?_ hcs
      calc n * (n * m) = n ^ 2 * m := by ring
        _ < 4 * m * m := Nat.mul_lt_mul_of_pos_right h hm0
        _ = 4 * m ^ 2 := by ring
    exact lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  have hKbig : 3 * n < K := by
    by_contra hc
    have : m * K ≤ m * (3 * n) := Nat.mul_le_mul_left _ (not_lt.1 hc)
    have : m * (3 * n) = 3 * (n * m) := by ring
    omega
  have hKeq : K = 3 * M + n - e := by
    rcases max_cases (3 * n) (3 * M + n - e) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hK, h1] at hKbig; omega
    · rw [hK, h1]
  have hKe : K + e = 3 * M + n := by omega
  calc 3 * degreeSquareSum G + e * m ≤ m * K + e * m := Nat.add_le_add_right hmain _
    _ = m * (K + e) := by ring
    _ = m * (3 * M + n) := by rw [hKe]

/-- `3M > 2n + ε`. -/
theorem book_lower (h : Fintype.card V ^ 2 < 4 * edges G) :
    2 * Fintype.card V + eps (Fintype.card V) < 3 * book G := by
  have h1 := degree_book G h
  have h2 := sq_edges_le G
  set n := Fintype.card V
  set m := edges G
  set M := book G
  set Q := degreeSquareSum G
  set e := eps n
  have hm0 : 0 < m := by
    have := Nat.zero_le (n ^ 2); omega
  by_contra hc
  have h3 : n * (3 * Q + e * m) ≤ n * (m * (3 * M + n)) := Nat.mul_le_mul_left _ h1
  have h4 : n * (m * (3 * M + n)) ≤ n * (m * (3 * n + e)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h5 : 3 * n ^ 2 * m < 12 * m ^ 2 := by
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < 3 * m by omega)
    nlinarith
  nlinarith

/-- `3M ≥ 2n + 2`, the integral form of the lower bound. -/
theorem book_lower' (h : Fintype.card V ^ 2 < 4 * edges G) :
    2 * Fintype.card V + 2 ≤ 3 * book G := by
  have h1 := book_lower G h
  simp only [eps] at h1
  split_ifs at h1 <;> omega

/-- The chain `τ ≥ M ≥ Q/m - (n-ε)/3 ≥ 4m/n - (n-ε)/3` of the written proof. -/
theorem finite_inequality (h : Fintype.card V ^ 2 < 4 * edges G) :
    (book G : ℚ) ≤ tau G ∧
    (degreeSquareSum G : ℚ) / edges G - (Fintype.card V - eps (Fintype.card V)) / 3
      ≤ book G ∧
    4 * (edges G : ℚ) / Fintype.card V - (Fintype.card V - eps (Fintype.card V)) / 3
      ≤ (degreeSquareSum G : ℚ) / edges G - (Fintype.card V - eps (Fintype.card V)) / 3 := by
  have h1 := degree_book G h
  have h2 := sq_edges_le G
  have hm0 : 0 < edges G := by
    have := Nat.zero_le (Fintype.card V ^ 2); omega
  have hn0 : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · rw [h0, zero_mul] at h2
      have := Nat.mul_le_mul_left (4 * edges G) hm0
      nlinarith
    · exact h0
  have hm : (0 : ℚ) < edges G := by exact_mod_cast hm0
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast hn0
  refine ⟨by exact_mod_cast book_le_tau G, ?_, ?_⟩
  · have : (3 * degreeSquareSum G + eps (Fintype.card V) * edges G : ℚ)
        ≤ edges G * (3 * book G + Fintype.card V) := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ hm]
    nlinarith
  · have : (4 * edges G ^ 2 : ℚ) ≤ Fintype.card V * degreeSquareSum G := by exact_mod_cast h2
    refine sub_le_sub_right ?_ _
    rw [div_le_div_iff₀ hn hm]
    nlinarith

/-- A maximum-degree star: `τ ≥ 2m/n` for every graph. -/
theorem two_edges_le : 2 * edges G ≤ Fintype.card V * tau G := by
  classical
  have h : ∑ v, G.degree v ≤ ∑ _v : V, tau G :=
    sum_le_sum fun v _ => by
      rw [← deg_eq]
      exact (deg_le_book G v).trans (book_le_tau G)
  rwa [sum_degrees_eq_twice_card_edges, ← edges_eq, sum_const, card_univ, smul_eq_mul] at h

end Count

/-! ## Section 4: examples at every order -/

section Blow

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
  (B : SimpleGraph W) [DecidableRel B.Adj] (c : V → W) (s : W → ℕ)

omit [Fintype W] in
lemma blow_count (hs : ∀ w, (univ.filter fun x => c x = w).card = s w) (T : Finset W) :
    (univ.filter fun x => c x ∈ T).card = ∑ w ∈ T, s w := by
  refine (card_eq_sum_card_fiberwise (f := c) (t := T) fun x hx => (mem_filter.1 hx).2).trans ?_
  refine sum_congr rfl fun w hw => ?_
  rw [filter_filter, ← hs w]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun h => h ▸ hw

lemma blow_deg (hs : ∀ w, (univ.filter fun x => c x = w).card = s w) (x : V) :
    deg (B.comap c) x = ∑ w ∈ B.neighborFinset (c x), s w := by
  classical
  rw [deg_eq, ← card_neighborFinset_eq_degree, ← blow_count c s hs]
  congr 1
  ext y
  simp

lemma blow_codeg (hs : ∀ w, (univ.filter fun x => c x = w).card = s w) (x y : V) :
    codeg (B.comap c) x y = ∑ w ∈ B.neighborFinset (c x) ∩ B.neighborFinset (c y), s w := by
  classical
  rw [codeg_eq, ← blow_count c s hs]
  congr 1
  ext z
  simp

omit [Fintype V] [Fintype W] [DecidableEq W] [DecidableRel B.Adj] in
lemma blow_cliqueFree {k : ℕ} (hB : B.CliqueFree k) : (B.comap c).CliqueFree k := by
  classical
  intro t ht
  refine hB (t.image c) ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    exact ht.isClique hx hy fun h => hab (h ▸ rfl)
  · rw [card_image_of_injOn, ht.card_eq]
    intro x hx y hy h
    by_contra hne
    have : B.Adj (c x) (c y) := ht.isClique hx hy hne
    exact this.ne h

/-- Vertices `Fin n` can be labelled with prescribed class sizes. -/
lemma exists_labelling (n : ℕ) (hn : ∑ w, s w = n) :
    ∃ c : Fin n → W, ∀ w, (univ.filter fun x => c x = w).card = s w := by
  have h : Fintype.card (Σ w, Fin (s w)) = n := by simpa using hn
  let e := Fintype.equivFinOfCardEq h
  refine ⟨fun x => (e.symm x).1, fun w => ?_⟩
  have : (univ.filter fun x => (e.symm x).1 = w) =
      (univ : Finset (Fin (s w))).image fun i => e ⟨w, i⟩ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl
      exact ⟨(e.symm x).2, by simp⟩
    · rintro ⟨i, rfl⟩
      simp
  rw [this, card_image_of_injective _ fun i j h => ?_, card_univ, Fintype.card_fin]
  have := e.injective h
  simpa using this

end Blow

/-- The triangular prism. -/
def prism : SimpleGraph (Fin 2 × Fin 3) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr ⟨h1.symm, h2.symm⟩]⟩
  loopless := ⟨fun p h => by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h rfl⟩

instance : DecidableRel prism.Adj := fun p q =>
  inferInstanceAs (Decidable ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)))

lemma prism_cliqueFree : prism.CliqueFree 4 := by
  intro t ht
  have h : ∀ a b c d : Fin 2 × Fin 3, prism.Adj a b → prism.Adj a c → prism.Adj a d →
      prism.Adj b c → prism.Adj b d → prism.Adj c d → False := by decide
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 ht.card_eq
  exact h a b c d (ht.isClique (by simp) (by simp) hab) (ht.isClique (by simp) (by simp) hac)
    (ht.isClique (by simp) (by simp) had) (ht.isClique (by simp) (by simp) hbc)
    (ht.isClique (by simp) (by simp) hbd) (ht.isClique (by simp) (by simp) hcd)

/-- The prism blow-up with top parts `a` and differences `e`: a `K₄`-free graph with
`4m + 2 ∑ eᵢ² = n² + D²` and `M ≤ A + t` whenever `t ≥ aₖ - eᵢ` for `i ≠ k`.  If all top
parts are nonempty then also `M ≥ A + aₖ - eᵢ`, so `M = A + maxₖ (aₖ - min_{i≠k} eᵢ)`. -/
theorem prism_example (n a₀ a₁ a₂ e₀ e₁ e₂ t : ℕ)
    (he₀ : e₀ ≤ a₀) (he₁ : e₁ ≤ a₁) (he₂ : e₂ ≤ a₂)
    (hD₀ : e₀ ≤ e₁ + e₂) (hD₁ : e₁ ≤ e₀ + e₂) (hD₂ : e₂ ≤ e₀ + e₁)
    (h01 : a₀ ≤ t + e₁) (h02 : a₀ ≤ t + e₂) (h10 : a₁ ≤ t + e₀) (h12 : a₁ ≤ t + e₂)
    (h20 : a₂ ≤ t + e₀) (h21 : a₂ ≤ t + e₁)
    (hn : 2 * (a₀ + a₁ + a₂) = n + (e₀ + e₁ + e₂)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ book G ≤ a₀ + a₁ + a₂ + t ∧
      4 * edges G + 2 * (e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2) = n ^ 2 + (e₀ + e₁ + e₂) ^ 2 ∧
      (0 < a₀ → 0 < a₁ → 0 < a₂ →
        a₀ + a₁ + a₂ + a₀ ≤ book G + e₁ ∧ a₀ + a₁ + a₂ + a₀ ≤ book G + e₂ ∧
        a₀ + a₁ + a₂ + a₁ ≤ book G + e₀ ∧ a₀ + a₁ + a₂ + a₁ ≤ book G + e₂ ∧
        a₀ + a₁ + a₂ + a₂ ≤ book G + e₀ ∧ a₀ + a₁ + a₂ + a₂ ≤ book G + e₁) := by
  classical
  obtain ⟨b₀, rfl⟩ := Nat.exists_eq_add_of_le he₀
  obtain ⟨b₁, rfl⟩ := Nat.exists_eq_add_of_le he₁
  obtain ⟨b₂, rfl⟩ := Nat.exists_eq_add_of_le he₂
  set s : Fin 2 × Fin 3 → ℕ := fun p =>
    ![![e₀ + b₀, e₁ + b₁, e₂ + b₂], ![b₀, b₁, b₂]] p.1 p.2 with hs
  have hsum : ∑ p, s p = n := by
    simp only [s, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp
    omega
  obtain ⟨c, hc⟩ := exists_labelling s n hsum
  have sumT : ∀ T : Finset (Fin 2 × Fin 3),
      ∑ p ∈ T, s p = ∑ p, if p ∈ T then s p else 0 := fun T => by
    rw [sum_ite_mem, univ_inter]
  have nb : ∀ p, (∑ q ∈ prism.neighborFinset p, s q)
      = ∑ q, if prism.Adj p q then s q else 0 := fun p => by
    rw [sumT]; simp only [mem_neighborFinset]
  have cb : ∀ p r, (∑ q ∈ prism.neighborFinset p ∩ prism.neighborFinset r, s q)
      = ∑ q, if prism.Adj p q ∧ prism.Adj r q then s q else 0 := fun p r => by
    rw [sumT]; simp only [mem_inter, mem_neighborFinset]
  refine ⟨prism.comap c, blow_cliqueFree _ _ prism_cliqueFree, ?_, ?_, ?_⟩
  · refine book_le _ fun x y hxy => ?_
    rw [blow_deg prism c s hc, blow_codeg prism c s hc, nb, cb]
    rw [comap_adj] at hxy
    generalize c x = p at hxy
    generalize c y = q at hxy
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [prism, s, Fintype.sum_prod_type, Fin.sum_univ_three] at hxy ⊢ <;> omega
  · have h2 := (prism.comap c).sum_degrees_eq_twice_card_edges
    rw [← edges_eq] at h2
    have h3 : ∑ x, (prism.comap c).degree x
        = ∑ p, s p * ∑ q, if prism.Adj p q then s q else 0 := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c) fun _ _ => mem_univ _]
      refine sum_congr rfl fun p _ => ?_
      rw [← hc p, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [← deg_eq, blow_deg prism c s hc, (mem_filter.1 hx).2, nb]
    have h4 : n = 2 * (b₀ + b₁ + b₂) + (e₀ + e₁ + e₂) := by omega
    have h5 : 4 * edges (prism.comap c)
        = 2 * ∑ p, s p * ∑ q, if prism.Adj p q then s q else 0 := by
      rw [← h3, h2]; ring
    rw [h5, h4]
    simp [prism, s, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · intro p₀ p₁ p₂
    have key : ∀ p q, 0 < s p → 0 < s q → prism.Adj p q →
        (∑ r, if prism.Adj p r then s r else 0) +
          (∑ r, if prism.Adj p r ∧ prism.Adj q r then s r else 0) ≤ book (prism.comap c) := by
      intro p q hp hq hpq
      rw [← hc p] at hp
      rw [← hc q] at hq
      obtain ⟨x, hx⟩ := card_pos.1 hp
      obtain ⟨y, hy⟩ := card_pos.1 hq
      rw [mem_filter] at hx hy
      have := le_book (prism.comap c) (u := x) (v := y)
        (by rw [comap_adj, hx.2, hy.2]; exact hpq)
      rwa [blow_deg prism c s hc, blow_codeg prism c s hc, nb, cb, hx.2, hy.2] at this
    have top : ∀ i j : Fin 3, i ≠ j → 0 < s (0, i) → 0 < s (0, j) →
        (∑ r, if prism.Adj (0, i) r then s r else 0) +
          (∑ r, if prism.Adj (0, i) r ∧ prism.Adj (0, j) r then s r else 0)
          ≤ book (prism.comap c) :=
      fun i j h hi hj => key _ _ hi hj (Or.inl ⟨rfl, h⟩)
    have q₀ : 0 < s (0, 0) := p₀
    have q₁ : 0 < s (0, 1) := p₁
    have q₂ : 0 < s (0, 2) := p₂
    have h01 := top 0 1 (by decide) q₀ q₁
    have h02 := top 0 2 (by decide) q₀ q₂
    have h10 := top 1 0 (by decide) q₁ q₀
    have h12 := top 1 2 (by decide) q₁ q₂
    have h20 := top 2 0 (by decide) q₂ q₀
    have h21 := top 2 1 (by decide) q₂ q₁
    generalize book (prism.comap c) = M at h01 h02 h10 h12 h20 h21 ⊢
    simp [prism, s, Fintype.sum_prod_type, Fin.sum_univ_three] at h01 h02 h10 h12 h20 h21
    omega

/-- Greedy choice of three parts in prescribed intervals. -/
private lemma fill {l₀ l₁ l₂ u₀ u₁ u₂ A : ℕ} (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (hl : l₀ + l₁ + l₂ ≤ A) (hu : A ≤ u₀ + u₁ + u₂) :
    ∃ a₀ a₁ a₂, a₀ + a₁ + a₂ = A ∧ l₀ ≤ a₀ ∧ a₀ ≤ u₀ ∧ l₁ ≤ a₁ ∧ a₁ ≤ u₁ ∧
      l₂ ≤ a₂ ∧ a₂ ≤ u₂ := by
  refine ⟨min u₀ (A - l₁ - l₂), min u₁ (A - min u₀ (A - l₁ - l₂) - l₂),
    A - min u₀ (A - l₁ - l₂) - min u₁ (A - min u₀ (A - l₁ - l₂) - l₂), ?_⟩
  omega

/-- Even order: `4m = n² + 4` and `τ ≤ ⌈(2n+5)/3⌉`. -/
theorem even_example (n : ℕ) (hn : 4 ≤ n) (he : n % 2 = 0) :
    ∃ G : SimpleGraph (Fin n), 4 * edges G = n ^ 2 + 4 ∧ G.CliqueFree 4 ∧
      tau G ≤ (2 * n + 7) / 3 := by
  set A := (n + 4) / 2 with hA
  set t := (A - 3 + 2) / 3 with ht
  obtain ⟨a₀, a₁, a₂, hs, h1, h2, h3, h4, h5, h6⟩ := fill (l₀ := 2) (l₁ := 1) (l₂ := 1)
    (u₀ := t + 1) (u₁ := t + 1) (u₂ := t + 1) (A := A)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨G, hK, hb, hm, -⟩ := prism_example n a₀ a₁ a₂ 2 1 1 t h1 h3 h5
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨G, by omega, hK, ?_⟩
  rw [tau_eq_book G hK]
  omega

/-- Odd order, strict cutoff: `4m = n² + 3` and `τ ≤ ⌈(2n+3)/3⌉`. -/
theorem odd_strict_example (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ G : SimpleGraph (Fin n), 4 * edges G = n ^ 2 + 3 ∧ G.CliqueFree 4 ∧
      tau G ≤ (2 * n + 5) / 3 := by
  set A := (n + 3) / 2 with hA
  set t := (A - 3 + 2) / 3 with ht
  obtain ⟨a₀, a₁, a₂, hs, h1, h2, h3, h4, h5, h6⟩ := fill (l₀ := 1) (l₁ := 1) (l₂ := 1)
    (u₀ := t + 1) (u₁ := t + 1) (u₂ := t + 1) (A := A)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨G, hK, hb, hm, -⟩ := prism_example n a₀ a₁ a₂ 1 1 1 t h1 h3 h5
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨G, by omega, hK, ?_⟩
  rw [tau_eq_book G hK]
  omega

/-- Odd order, cutoff `m ≥ n²/4 + 1`: `4m = n² + 7` and `τ ≤ ⌈(2n+6)/3⌉`. -/
theorem odd_plus_example (n : ℕ) (hn : 5 ≤ n) (ho : n % 2 = 1) :
    ∃ G : SimpleGraph (Fin n), 4 * edges G = n ^ 2 + 7 ∧ G.CliqueFree 4 ∧
      tau G ≤ (2 * n + 8) / 3 := by
  set A := (n + 5) / 2 with hA
  set t := (A - 4 + 2) / 3 with ht
  obtain ⟨a₀, a₁, a₂, hs, h1, h2, h3, h4, h5, h6⟩ := fill (l₀ := 1) (l₁ := 2) (l₂ := 2)
    (u₀ := t + 2) (u₁ := t + 1) (u₂ := t + 1) (A := A)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨G, hK, hb, hm, -⟩ := prism_example n a₀ a₁ a₂ 1 2 2 t h1 h3 h5
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨G, by omega, hK, ?_⟩
  rw [tau_eq_book G hK]
  omega

/-- At every order `n ≥ 4`, a graph with `m ≥ n²/4 + 1` and `τ ≤ ⌈2n/3⌉ + 2`. -/
theorem upper_example (n : ℕ) (hn : 4 ≤ n) :
    ∃ G : SimpleGraph (Fin n), n ^ 2 + 4 ≤ 4 * edges G ∧ G.CliqueFree 4 ∧
      tau G ≤ (2 * n + 2) / 3 + 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨G, h1, h2, h3⟩ := even_example n hn he
    exact ⟨G, h1.ge, h2, by omega⟩
  · obtain ⟨G, h1, h2, h3⟩ := odd_plus_example n (by omega) ho
    exact ⟨G, by omega, h2, by omega⟩

/-! ## The extremal functions -/

/-- The minimum of `τ` over graphs on `n` vertices with `m > n²/4`. -/
noncomputable def Fstrict (n : ℕ) : ℕ :=
  sInf {k | ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * edges G ∧ tau G = k}

/-- The minimum of `τ` over graphs on `n` vertices with `m ≥ n²/4 + 1`. -/
noncomputable def Fplus (n : ℕ) : ℕ :=
  sInf {k | ∃ G : SimpleGraph (Fin n), n ^ 2 + 4 ≤ 4 * edges G ∧ tau G = k}

/-- The lower bound for every graph above the Mantel bound. -/
theorem tau_lower {n : ℕ} (G : SimpleGraph (Fin n)) (h : n ^ 2 < 4 * edges G) :
    (2 * n + 4) / 3 ≤ tau G := by
  have h1 := book_lower' G (by simpa using h)
  have h2 := book_le_tau G
  rw [Fintype.card_fin] at h1
  omega

/-- The theorem of §1: `⌈(2n+2)/3⌉ ≤ F_>(n) ≤ F_+(n) ≤ ⌈2n/3⌉ + 2` for `n ≥ 4`. -/
theorem sharp_bounds (n : ℕ) (hn : 4 ≤ n) :
    (2 * n + 4) / 3 ≤ Fstrict n ∧ Fstrict n ≤ Fplus n ∧ Fplus n ≤ (2 * n + 2) / 3 + 2 := by
  obtain ⟨G, h1, -, h3⟩ := upper_example n hn
  have hne : {k | ∃ G : SimpleGraph (Fin n), n ^ 2 + 4 ≤ 4 * edges G ∧ tau G = k}.Nonempty :=
    ⟨_, G, h1, rfl⟩
  obtain ⟨G₂, h4, h5⟩ := Nat.sInf_mem hne
  change tau G₂ = Fplus n at h5
  have hmem : Fplus n ∈ {k | ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * edges G ∧ tau G = k} :=
    ⟨G₂, by omega, h5⟩
  refine ⟨?_, Nat.sInf_le hmem, (Nat.sInf_le ⟨G, h1, rfl⟩ : Fplus n ≤ tau G).trans h3⟩
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro k ⟨G', h, rfl⟩
  exact tau_lower G' h

/-- `F_>(3) = 3`. -/
theorem Fstrict_three : Fstrict 3 = 3 := by
  have htop : edges (⊤ : SimpleGraph (Fin 3)) = 3 := by
    rw [edges_eq]; decide
  have htau : ∀ G : SimpleGraph (Fin 3), 3 ^ 2 < 4 * edges G → tau G = 3 := by
    intro G h
    have hle : G.edgeSet.ncard ≤ edges (⊤ : SimpleGraph (Fin 3)) :=
      Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
    have h1 := tau_lower G h
    have h2 : tau G ≤ edges (⊤ : SimpleGraph (Fin 3)) := tau_le G fun H _ => by
      unfold edges
      exact Set.ncard_le_ncard (edgeSet_mono (le_top : H ≤ ⊤)) (Set.toFinite _)
    omega
  have h : (3 : ℕ) ^ 2 < 4 * edges (⊤ : SimpleGraph (Fin 3)) := by omega
  have hmem : 3 ∈ {k | ∃ G : SimpleGraph (Fin 3), 3 ^ 2 < 4 * edges G ∧ tau G = k} :=
    ⟨⊤, h, htau ⊤ h⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro k ⟨G, h, rfl⟩
  exact (htau G h).ge

/-- Either minimum can be taken at its least admissible edge count. -/
theorem delete_to_count {n m : ℕ} (G : SimpleGraph (Fin n)) (hm : m ≤ edges G) :
    ∃ G' ≤ G, edges G' = m ∧ tau G' ≤ tau G := by
  classical
  rw [edges_eq] at hm
  obtain ⟨E, hE, hcard⟩ := exists_subset_card_eq hm
  have hset : (fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet = E := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hE he))
  have hle : fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ G := by
    rw [← edgeSet_subset_edgeSet, hset]
    exact fun e he => mem_edgeFinset.1 (hE he)
  exact ⟨_, hle, by rw [edges, hset, Set.ncard_coe_finset, hcard], tau_mono hle⟩

/-! ## The sharp constant -/

/-- For every `c > 1/3` and all large `n` some graph with `m ≥ n²/4 + 1` has
`τ < (1 + c) n / 2`. -/
theorem constant_optimal (c : ℚ) (hc : 1 / 3 < c) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      n ^ 2 + 4 ≤ 4 * edges G ∧ (tau G : ℚ) < (1 + c) * n / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / (3 * c - 1))
  have hpos : (0 : ℚ) < 3 * c - 1 := by linarith
  refine ⟨max N 4, fun n hn => ?_⟩
  obtain ⟨G, h1, -, h3⟩ := upper_example n (le_trans (le_max_right _ _) hn)
  refine ⟨G, h1, ?_⟩
  have h4 : 3 * tau G ≤ 2 * n + 8 := by omega
  have h5 : 3 * (tau G : ℚ) ≤ 2 * n + 8 := by exact_mod_cast h4
  have h6 : (N : ℚ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  rw [div_lt_iff₀ hpos] at hN
  have h7 : (N : ℚ) * (3 * c - 1) ≤ n * (3 * c - 1) := mul_le_mul_of_nonneg_right h6 hpos.le
  linarith

/-- The sharp constant is `c = 1/3`, for either cutoff. -/
theorem sharp_constant :
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3) ∧
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 + 4 ≤ 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3) := by
  have low : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * edges G →
      (1 + 1 / 3 : ℚ) * n / 2 < tau G := by
    intro n G h
    have h1 := tau_lower G h
    have h2 : 2 * n < 3 * tau G := by omega
    have h3 : (2 * n : ℚ) < 3 * tau G := by exact_mod_cast h2
    linarith
  have up : ∀ c : ℚ, (∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 + 4 ≤ 4 * edges G →
      (1 + c) * n / 2 < tau G) → c ≤ 1 / 3 := by
    intro c h
    by_contra hc
    obtain ⟨N, hN⟩ := constant_optimal c (not_le.1 hc)
    obtain ⟨G, h1, h2⟩ := hN N le_rfl
    exact lt_asymm h2 (h N G h1)
  exact ⟨⟨low, fun c h => up c fun n G hG => h n G (by omega)⟩,
    ⟨fun n G h => low n G (by omega), fun c h => up c h⟩⟩

/-! ## The printed boundary `m = n²/4` -/

/-- The balanced complete bipartite graph has `4m = n²` and `τ = n/2`. -/
theorem bipartite_example (q : ℕ) :
    ∃ G : SimpleGraph (Fin (2 * q)), 4 * edges G = (2 * q) ^ 2 ∧ tau G = q := by
  classical
  obtain ⟨c, hc⟩ := exists_labelling (fun _ : Fin 2 => q) (2 * q) (by simp)
  set B : SimpleGraph (Fin 2) := ⊤ with hB
  have h2 : ∀ a : Fin 2, (B.neighborFinset a).card = 1 := by decide
  have hcommon : ∀ a b : Fin 2, a ≠ b → B.neighborFinset a ∩ B.neighborFinset b = ∅ := by
    decide
  have hd : ∀ x, deg (B.comap c) x = q := fun x => by
    rw [blow_deg B c _ hc, sum_const, h2, one_smul]
  have hK : (B.comap c).CliqueFree 4 :=
    blow_cliqueFree _ _ (cliqueFree_of_card_lt (by simp))
  have hsum := (B.comap c).sum_degrees_eq_twice_card_edges
  rw [← edges_eq, sum_congr rfl fun x _ => (deg_eq _ x).symm.trans (hd x), sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  refine ⟨B.comap c, ?_, ?_⟩
  · have : (2 * q) ^ 2 = 2 * (2 * q * q) := by ring
    omega
  · have hle : tau (B.comap c) ≤ q := by
      rw [tau_eq_book _ hK]
      refine book_le _ fun x y h => ?_
      rw [hd, blow_codeg B c _ hc, hcommon _ _ (show B.Adj (c x) (c y) from h).ne,
        sum_empty, add_zero]
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · omega
    · have h := two_edges_le (B.comap c)
      rw [Fintype.card_fin] at h
      have : 2 * q * q ≤ 2 * q * tau (B.comap c) := by omega
      exact le_antisymm hle (Nat.le_of_mul_le_mul_left this (by omega))

/-- With the weak cutoff `m ≥ n²/4` and weak conclusion `τ ≥ (1 + c) n / 2`, as printed in
Theorem 4.3 of the 1989 paper, the best uniform `c` is zero. -/
theorem weak_cutoff_constant :
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 ≤ 4 * edges G →
      (1 + c) * n / 2 ≤ tau G} 0 := by
  constructor
  · intro n G h
    have h1 := two_edges_le G
    rw [Fintype.card_fin] at h1
    have h2 : n * n ≤ n * (2 * tau G) := by nlinarith
    have h3 : n ≤ 2 * tau G := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · omega
      · exact Nat.le_of_mul_le_mul_left h2 h0
    have h4 : (n : ℚ) ≤ 2 * tau G := by exact_mod_cast h3
    linarith
  · intro c h
    obtain ⟨G, h1, h2⟩ := bipartite_example 1
    have := h 2 G (by omega)
    rw [h2] at this
    push_cast at this
    linarith

/-! ## Section 5: equality in the finite inequality -/

/-- The `3 × k` array: adjacent when both the row and the column differ. -/
def rook (k : ℕ) : SimpleGraph (Fin 3 × Fin k) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k : ℕ) : DecidableRel (rook k).Adj := fun p q =>
  inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ p.2 ≠ q.2))

/-- The Erdős–Faudree–Rousseau graph with `t` vertices in each cell. -/
def arrayGraph (k t : ℕ) : SimpleGraph ((Fin 3 × Fin k) × Fin t) :=
  (rook k).comap Prod.fst

/-- For `k ≥ 5` and `t ≥ 1` the array graph attains every inequality in the finite
bound: `τ = M = Q/m - n/3 = 4m/n - n/3`. -/
theorem array_equality (k t : ℕ) (hk : 5 ≤ k) (ht : 1 ≤ t) :
    let G := arrayGraph k t
    let n := 3 * k * t
    Fintype.card ((Fin 3 × Fin k) × Fin t) = n ∧
    (∀ x, deg G x = 2 * (k - 1) * t) ∧
    (∀ x y, G.Adj x y → codeg G x y = (k - 2) * t) ∧
    G.CliqueFree 4 ∧ n ^ 2 < 4 * edges G ∧
    tau G = (3 * k - 4) * t ∧ book G = tau G ∧
    (tau G : ℚ) = degreeSquareSum G / edges G - n / 3 ∧
    (tau G : ℚ) = 4 * edges G / n - n / 3 := by
  classical
  intro G n
  have hc : ∀ w : Fin 3 × Fin k,
      (univ.filter fun x : (Fin 3 × Fin k) × Fin t => x.1 = w).card = t := by
    intro w
    have : (univ.filter fun x : (Fin 3 × Fin k) × Fin t => x.1 = w)
        = {w} ×ˢ (univ : Finset (Fin t)) := by
      ext ⟨y, i⟩; simp [eq_comm]
    rw [this, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
  have hnb : ∀ p : Fin 3 × Fin k,
      (rook k).neighborFinset p = (univ.erase p.1) ×ˢ (univ.erase p.2) := by
    intro p
    ext q
    rw [mem_neighborFinset, mem_product, mem_erase, mem_erase]
    change p.1 ≠ q.1 ∧ p.2 ≠ q.2 ↔ _
    simp [ne_comm]
  have hd : ∀ x, deg G x = 2 * (k - 1) * t := by
    intro x
    change deg ((rook k).comap Prod.fst) x = _
    rw [blow_deg (rook k) Prod.fst (fun _ => t) hc, sum_const, hnb, card_product,
      card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  have hb : ∀ x y, G.Adj x y → codeg G x y = (k - 2) * t := by
    intro x y h
    change codeg ((rook k).comap Prod.fst) x y = _
    have h' : x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 := h
    have h3 : ∀ a b : Fin 3, a ≠ b → ((univ.erase a) ∩ (univ.erase b)).card = 1 := by decide
    have hk2 : ((univ.erase x.1.2) ∩ (univ.erase y.1.2)).card = k - 2 := by
      rw [erase_inter, univ_inter, card_erase_of_mem (mem_erase.2 ⟨h'.2, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    rw [blow_codeg (rook k) Prod.fst (fun _ => t) hc, sum_const, hnb, hnb,
      product_inter_product, card_product, h3 _ _ h'.1, hk2, one_mul, smul_eq_mul]
  have hK : G.CliqueFree 4 := by
    refine blow_cliqueFree _ _ ?_
    intro s hs
    have : (s.image Prod.fst).card = 4 := by
      rw [card_image_of_injOn, hs.card_eq]
      intro a ha b hb hab
      by_contra hne
      exact (hs.isClique ha hb hne).1 hab
    have h3 := card_le_univ (s.image Prod.fst)
    rw [this, Fintype.card_fin] at h3
    omega
  have hcard : Fintype.card ((Fin 3 × Fin k) × Fin t) = n := by
    simp [n]
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← edges_eq, sum_congr rfl fun x _ => (deg_eq _ x).symm.trans (hd x), sum_const,
    card_univ, hcard, smul_eq_mul] at hsum
  have hm : edges G = n * (k - 1) * t := by
    have : n * (2 * (k - 1) * t) = 2 * (n * (k - 1) * t) := by ring
    omega
  have hQ : degreeSquareSum G = n * (2 * (k - 1) * t) ^ 2 := by
    rw [degreeSquareSum, sum_congr rfl fun x _ => by rw [hd x], sum_const, card_univ, hcard,
      smul_eq_mul]
  have hbook : book G = (3 * k - 4) * t := by
    have hval : 2 * (k - 1) * t + (k - 2) * t = (3 * k - 4) * t := by
      rw [← add_mul]; congr 1; omega
    refine le_antisymm (book_le _ fun x y h => by rw [hd, hb x y h, hval]) ?_
    have hadj : G.Adj ((0, ⟨0, by omega⟩), ⟨0, ht⟩) ((1, ⟨1, by omega⟩), ⟨0, ht⟩) := by
      change (rook k).Adj _ _
      exact ⟨by simp, by simp [Fin.ext_iff]⟩
    have := le_book G hadj
    rwa [hd, hb _ _ hadj, hval] at this
  have htau : tau G = (3 * k - 4) * t := by rw [tau_eq_book G hK, hbook]
  have hn0 : 0 < n := by
    simp only [n]; positivity
  have hk1 : 0 < k - 1 := by omega
  have hm0 : 0 < edges G := by
    rw [hm]; positivity
  have hbig : n ^ 2 < 4 * edges G := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, show 5 + j - 1 = j + 4 by omega]
    simp only [n]
    have : 0 < t ^ 2 := by positivity
    nlinarith [Nat.mul_pos this (show 0 < 3 * (5 + j) * (j + 1) by positivity)]
  have hq1 : ((k - 1 : ℕ) : ℚ) = k - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hq4 : ((3 * k - 4 : ℕ) : ℚ) = 3 * k - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hn' : (n : ℚ) = 3 * k * t := by simp [n]
  have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hk0 : (k : ℚ) - 1 ≠ 0 := by
    have : (5 : ℚ) ≤ k := by exact_mod_cast hk
    intro h; linarith
  have ht0 : (t : ℚ) ≠ 0 := by
    have : t ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨hcard, hd, hb, hK, hbig, htau, by rw [hbook, htau], ?_, ?_⟩
  · rw [htau, hQ, hm]
    push_cast [hq1, hq4]
    rw [hn']
    have : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    field_simp
    ring
  · rw [htau, hm]
    push_cast [hq1, hq4]
    have h4 : 4 * ((n : ℚ) * (k - 1) * t) / n = 4 * (k - 1) * t := by
      field_simp
    rw [h4, hn']
    ring

/-- The complement of the seven-cycle. -/
def coC7 : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ j - i ≠ 1 ∧ i - j ≠ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel coC7.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ j - i ≠ 1 ∧ i - j ≠ 1))

/-- The correction for `3 ∤ n` is attained: `τ = M = 6 = 8 - (7 - 1)/3`. -/
theorem cycle_complement_equality :
    (∀ i, deg coC7 i = 4) ∧
    (∀ i : Fin 7, codeg coC7 i (i + 2) = 2 ∧ codeg coC7 i (i + 3) = 1) ∧
    coC7.CliqueFree 4 ∧ edges coC7 = 14 ∧ 7 ^ 2 < 4 * edges coC7 ∧
    tau coC7 = 6 ∧ book coC7 = 6 ∧
    (tau coC7 : ℚ) = 4 * edges coC7 / 7 - (7 - eps 7) / 3 ∧
    (tau coC7 : ℚ) = degreeSquareSum coC7 / edges coC7 - (7 - eps 7) / 3 := by
  have hd : ∀ i, deg coC7 i = 4 := by
    have : ∀ i, coC7.degree i = 4 := by decide
    exact fun i => (deg_eq _ i).trans (this i)
  have hb : ∀ i : Fin 7, codeg coC7 i (i + 2) = 2 ∧ codeg coC7 i (i + 3) = 1 := by
    have : ∀ i : Fin 7, (coC7.neighborFinset i ∩ coC7.neighborFinset (i + 2)).card = 2 ∧
        (coC7.neighborFinset i ∩ coC7.neighborFinset (i + 3)).card = 1 := by decide
    intro i
    rw [codeg_eq, codeg_eq]
    exact this i
  have hle : ∀ i j, coC7.Adj i j → (coC7.neighborFinset i ∩ coC7.neighborFinset j).card ≤ 2 := by
    decide
  have hK : coC7.CliqueFree 4 := by
    have h : ∀ a b c d : Fin 7, coC7.Adj a b → coC7.Adj a c → coC7.Adj a d →
        coC7.Adj b c → coC7.Adj b d → coC7.Adj c d → False := by decide
    intro t ht
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 ht.card_eq
    exact h a b c d (ht.isClique (by simp) (by simp) hab) (ht.isClique (by simp) (by simp) hac)
      (ht.isClique (by simp) (by simp) had) (ht.isClique (by simp) (by simp) hbc)
      (ht.isClique (by simp) (by simp) hbd) (ht.isClique (by simp) (by simp) hcd)
  have hm : edges coC7 = 14 := by
    rw [edges_eq]; decide
  have hbook : book coC7 = 6 := by
    refine le_antisymm (book_le _ fun i j h => ?_) ?_
    · have := hle i j h
      rw [hd, codeg_eq]
      omega
    · have hadj : coC7.Adj 0 2 := by decide
      have := le_book coC7 hadj
      rw [hd] at this
      have h2 := (hb 0).1
      rw [show (0 : Fin 7) + 2 = 2 by decide] at h2
      omega
  have htau : tau coC7 = 6 := by rw [tau_eq_book _ hK, hbook]
  have hQ : degreeSquareSum coC7 = 112 := by
    rw [degreeSquareSum, sum_congr rfl fun x _ => by rw [hd x]]
    rfl
  have he : eps 7 = 1 := rfl
  refine ⟨hd, hb, hK, hm, by omega, htau, hbook, ?_, ?_⟩
  · rw [htau, hm, he]; norm_num
  · rw [htau, hm, he, hQ]; norm_num

/-! ## The combined statement -/

/-- Both halves of the sharp threshold bound. -/
theorem sharp_threshold_bound :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * G.edgeSet.ncard →
      ∃ H : SimpleGraph (Fin n), IsThresholdSubgraphOf H G ∧ 2 * n < 3 * H.edgeSet.ncard) ∧
    (∀ n : ℕ, 6 ≤ n → ∃ G : SimpleGraph (Fin n),
      n ^ 2 + 4 ≤ 4 * G.edgeSet.ncard ∧
      ∀ H : SimpleGraph (Fin n), IsThresholdSubgraphOf H G →
        3 * H.edgeSet.ncard ≤ 2 * n + 26) := by
  constructor
  · intro n G h
    obtain ⟨H, hH, he⟩ := exists_tau G
    have h1 := tau_lower G h
    refine ⟨H, hH, ?_⟩
    change 2 * n < 3 * edges H
    omega
  · intro n hn
    obtain ⟨G, h1, -, h3⟩ := upper_example n (by omega)
    refine ⟨G, h1, fun H hH => ?_⟩
    have h2 := le_tau G hH
    change 3 * edges H ≤ 2 * n + 26
    omega

/-- The degree and common-neighbour inequality in the form used by the written summary. -/
theorem degree_book_bound (n : ℕ) (G : SimpleGraph (Fin n)) (h : n ^ 2 < 4 * G.edgeSet.ncard) :
    4 * G.edgeSet.ncard ^ 2 ≤ n * degreeSquareSum G ∧
    ∃ u v : Fin n, G.Adj u v ∧
      3 * degreeSquareSum G ≤
        G.edgeSet.ncard * (3 * ((G.neighborSet u).ncard + (G.commonNeighbors u v).ncard) + n) := by
  refine ⟨by simpa [edges] using sq_edges_le G, ?_⟩
  have hne : ∃ u v, G.Adj u v := by
    have : G.edgeSet.Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero fun h0 => ?_
      omega
    obtain ⟨e, he⟩ := this
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, y, he⟩
  obtain ⟨u, v, huv, hb⟩ := exists_book G hne
  refine ⟨u, v, huv, ?_⟩
  have h1 := degree_book G (by simpa [edges] using h)
  rw [hb, Fintype.card_fin] at h1
  exact le_trans (Nat.le_add_right _ _) h1

/-- The array graph is tripartite. -/
theorem arrayGraph_colorable (k t : ℕ) : (arrayGraph k t).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk (fun x => x.1.1) fun h => h.1⟩

/-- When `3 ∣ n` the book bound improves to `3M ≥ 2n + 3`. -/
theorem book_lower_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ^ 2 < 4 * edges G) (h3 : Fintype.card V % 3 = 0) :
    2 * Fintype.card V + 3 ≤ 3 * book G := by
  have := book_lower G h
  simp only [eps, h3, ite_true] at this
  omega

/-- With nonempty top parts, `τ = M = A + max (aₖ - rₖ)` is attained. -/
theorem prism_exact (n a₀ a₁ a₂ e₀ e₁ e₂ : ℕ)
    (he₀ : e₀ ≤ a₀) (he₁ : e₁ ≤ a₁) (he₂ : e₂ ≤ a₂)
    (hD₀ : e₀ ≤ e₁ + e₂) (hD₁ : e₁ ≤ e₀ + e₂) (hD₂ : e₂ ≤ e₀ + e₁)
    (p₀ : 0 < a₀) (p₁ : 0 < a₁) (p₂ : 0 < a₂)
    (hn : 2 * (a₀ + a₁ + a₂) = n + (e₀ + e₁ + e₂)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ tau G = book G ∧
      book G = a₀ + a₁ + a₂ +
        max (a₀ - min e₁ e₂) (max (a₁ - min e₀ e₂) (a₂ - min e₀ e₁)) ∧
      4 * edges G + 2 * (e₀ ^ 2 + e₁ ^ 2 + e₂ ^ 2) = n ^ 2 + (e₀ + e₁ + e₂) ^ 2 := by
  obtain ⟨G, hK, hle, hm, hlow⟩ := prism_example n a₀ a₁ a₂ e₀ e₁ e₂
    (max (a₀ - min e₁ e₂) (max (a₁ - min e₀ e₂) (a₂ - min e₀ e₁))) he₀ he₁ he₂ hD₀ hD₁ hD₂
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hlow p₀ p₁ p₂
  exact ⟨G, hK, tau_eq_book G hK, by omega, hm⟩

end ErdosThresholdSubgraphs
