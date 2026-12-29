import Conjectures.WeltonKhudairiTuiteTerminalSet.Metrics
import Conjectures.WeltonKhudairiTuiteTerminalSet.Transfer
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Defs

/-!
# The terminal-set conjecture of Welton, Khudairi and Tuite is false

* `exists_metric_no_terminal`: a finite metric space with distances two, three and four and without
  a terminal set.
* `transfer_metric`: every finite metric space with these distances embeds in a finite graph such
  that each set in general position has only internal witnesses on some isometric copy.
* `exists_graph_no_terminal`: a finite connected graph of diameter four without a terminal set.
* `exists_graph_no_terminal_of_large`: such graphs exist for every sufficiently large order.
* `terminal_set_conjecture_false`: the negated conjecture in terms of shortest paths.
* `exists_isTerminal_of_diam_le_three`: connected graphs of diameter at most three have terminal
  sets, so four is the least possible diameter.
* `positive_fraction_unwitnessed`: for every large order there is a graph of diameter four in which
  each set in general position leaves a fixed positive fraction of the vertices unwitnessed.
* `exists_square_no_layer`: a counterexample whose Cartesian square has no maximal set in general
  position inside a single layer.

No published theorem is assumed.
-/

namespace WeltonKhudairiTuiteTerminalSet

open SimpleGraph

/-! ### The metric -/

theorem exists_met : ∃ (M : Type) (_ : Fintype M) (d : M → M → ℕ), IsMet d ∧
    ∀ S : Set M, ¬ IsTerminal d S := by
  have hfin : Finite (Pt lift) := inferInstance
  refine ⟨Pt lift, Fintype.ofFinite _, dst lift, ⟨dst_self, dst_comm lift_isColouring,
    fun x y h => dst_vals lift_isColouring h⟩, ?_⟩
  rintro S ⟨hgp, hter⟩
  obtain ⟨x, hx, hno⟩ := dst_no_terminal lift_isColouring
    (fun T h1 h2 => lift_unwitnessed h1 h2) S (by
      rintro x hx y hy z hz ⟨h1, h2, h3⟩
      refine hgp x hx y hy z hz ?_ ?_ ?_ (by omega)
      · rintro rfl; rw [dst_self] at h1; omega
      · rintro rfl; rw [dst_self] at h2; omega
      · rintro rfl; rw [dst_self] at h3; omega)
  obtain ⟨y, hy, z, hz, hyz, he⟩ := hter x hx
  have h1 := dst_vals lift_isColouring (show x ≠ y from fun h => hx (h ▸ hy))
  have h2 := dst_vals lift_isColouring hyz
  have h3 := dst_vals lift_isColouring (show x ≠ z from fun h => hx (h ▸ hz))
  exact hno y hy z hz (by omega)

lemma isTerminal_cast {M : Type} {d : M → M → ℕ} {S : Set M} :
    IsTerminal (fun x y => (d x y : ℝ)) S ↔ IsTerminal d S := by
  simp only [IsTerminal, GeneralPosition, Witnesses]
  norm_cast

/-- **A finite metric with no terminal set.** Distances between distinct points are two, three
or four. -/
theorem exists_metric_no_terminal : ∃ (M : Type) (_ : Fintype M) (_ : MetricSpace M),
    (∀ x y : M, x ≠ y → dist x y = 2 ∨ dist x y = 3 ∨ dist x y = 4) ∧
      ∀ S : Set M, ¬ IsTerminal (dist : M → M → ℝ) S := by
  obtain ⟨M, hM, d, hd, hno⟩ := exists_met
  let inst : MetricSpace M :=
    { dist := fun x y => (d x y : ℝ)
      dist_self := fun x => by simp [hd.self]
      dist_comm := fun x y => by simp only [hd.symm x y]
      dist_triangle := fun x y z => by
        have : d x z ≤ d x y + d y z := by
          by_cases h1 : x = y
          · rw [h1]; omega
          by_cases h2 : y = z
          · rw [h2]; omega
          by_cases h3 : x = z
          · rw [h3, hd.self]; omega
          have := hd.vals _ _ h1; have := hd.vals _ _ h2; have := hd.vals _ _ h3
          omega
        exact_mod_cast this
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        have h1 : d x y = 0 := by exact_mod_cast h
        have := hd.vals _ _ hne
        omega }
  refine ⟨M, hM, inst, fun x y h => ?_, fun S h => hno S (isTerminal_cast.mp h)⟩
  change (d x y : ℝ) = 2 ∨ (d x y : ℝ) = 3 ∨ (d x y : ℝ) = 4
  exact_mod_cast hd.vals x y h

/-! ### The graph -/

/-- The construction applies to every finite metric with distances `2,3,4`. -/
lemma exists_data {M : Type} [Fintype M] {d : M → M → ℕ} (hd : IsMet d) :
    ∃ (D : Data M) (q : ℕ), D.d = d ∧ D.Large q := by
  classical
  set m := Fintype.card M with hm
  set j := 3240 * (m + 1) + 4 * m ^ 2 + m with hj
  clear_value j
  obtain ⟨R, hR⟩ := exists_small_clusters (V := Fin (2 ^ (4 * j)) × Fin (2 ^ (4 * j))) (4 * j)
    (by rw [Fintype.card_prod, Fintype.card_fin, ← pow_add]; congr 1; omega)
  set q := (4 * (4 * j) + 2) * (4 * (4 * j) + 2) with hq
  refine ⟨⟨d, hd, 10 * q + 2 * m, 2 ^ (4 * j), R, ⟨0, by positivity⟩⟩, q, rfl, hR, le_rfl, ?_⟩
  change 2 * m ^ 2 + m * (10 * q + 2 * m) + 10 * q + m ≤ 2 ^ (4 * j)
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : j ≤ 4 ^ j := (Nat.lt_pow_self (by norm_num)).le
  have h3 : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; rfl
  have h4 : 2 ^ (4 * j) = 4 ^ j * 4 ^ j := by
    rw [pow_mul, ← mul_pow]; rfl
  have h5 : q ≤ 324 * 4 ^ j := by
    calc q ≤ (18 * 2 ^ j) * (18 * 2 ^ j) := Nat.mul_le_mul (by omega) (by omega)
      _ = 324 * 4 ^ j := by rw [h3]; ring
  have h6 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  calc 2 * m ^ 2 + m * (10 * q + 2 * m) + 10 * q + m
      = 10 * (m + 1) * q + (4 * m ^ 2 + m) * 1 := by ring
    _ ≤ 10 * (m + 1) * (324 * 4 ^ j) + (4 * m ^ 2 + m) * 4 ^ j :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h5) (Nat.mul_le_mul_left _ h6)
    _ = (3240 * (m + 1) + 4 * m ^ 2 + m) * 4 ^ j := by ring
    _ ≤ 4 ^ j * 4 ^ j := Nat.mul_le_mul_right _ (hj ▸ h2)
    _ = _ := h4.symm

/-- **Transfer to a graph.** Every finite metric space `M` with distances two, three and four
between distinct points has a finite connected graph with all distances at most four such that every
set `S` in general position admits an isometric copy of `M` with this property: for every point of
the copy outside `S`, every pair of members of `S` witnessing it lies in the copy. Consequently a
terminal set of the graph restricts to a terminal set of `M` on that copy. -/
theorem transfer_metric (M : Type) [Fintype M] [MetricSpace M]
    (hM : ∀ x y : M, x ≠ y → dist x y = 2 ∨ dist x y = 3 ∨ dist x y = 4) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ (∀ u v, G.dist u v ≤ 4) ∧
      ∀ S : Set V, GeneralPosition G.dist S → ∃ f : M → V,
        (∀ a c, (G.dist (f a) (f c) : ℝ) = dist a c) ∧
        (∀ a, f a ∉ S → ∀ y ∈ S, ∀ z ∈ S, y ≠ z → G.dist (f a) z = G.dist (f a) y + G.dist y z →
          y ∈ Set.range f ∧ z ∈ Set.range f) ∧
        (IsTerminal G.dist S → IsTerminal (dist : M → M → ℝ) (f ⁻¹' S)) := by
  classical
  let d : M → M → ℕ := fun x y => ⌊dist x y⌋₊
  have hcast : ∀ x y, (d x y : ℝ) = dist x y := fun x y => by
    by_cases h : x = y
    · simp [d, h]
    · rcases hM x y h with h | h | h <;> simp [d, h]
  have hd : IsMet d := by
    refine ⟨fun x => by simp [d], fun x y => by simp only [d, _root_.dist_comm x y], fun x y h => ?_⟩
    have := hM x y h
    rw [← hcast] at this
    exact_mod_cast this
  obtain ⟨D, q, hDd, hD⟩ := exists_data hd
  refine ⟨D.Vx 2 0, Fintype.ofFinite _, D.graph 2 0, D.connected, D.dist_le_four, fun S hS => ?_⟩
  obtain ⟨θ, τ₀, h⟩ := Data.transfer hD two_pos hS
  obtain ⟨τ, hτ⟩ := exists_ne τ₀
  let f : M → D.Vx 2 0 := fun a => D.p ((θ, τ), a)
  have hiso : ∀ a c, ((D.graph 2 0).dist (f a) (f c) : ℝ) = dist a c := fun a c => by
    rw [D.dist_copy, hDd, hcast]
  have hf : ∀ a, f a ∉ S → ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
      (D.graph 2 0).dist (f a) z = (D.graph 2 0).dist (f a) y + (D.graph 2 0).dist y z →
      y ∈ Set.range f ∧ z ∈ Set.range f := fun a ha y hy z hz hyz he => by
    obtain ⟨c, e, h1, h2⟩ := h τ hτ a ha y hy z hz hyz he
    exact ⟨⟨c, h1.symm⟩, ⟨e, h2.symm⟩⟩
  have hinj : Function.Injective f := fun a c h =>
    congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))
  refine ⟨f, hiso, hf, fun hT => ⟨fun a ha c hc e he h1 h2 h3 => ?_, fun a ha => ?_⟩⟩
  · rw [← hiso, ← hiso, ← hiso]
    exact_mod_cast hT.1 _ ha _ hc _ he (hinj.ne h1) (hinj.ne h2) (hinj.ne h3)
  · obtain ⟨y, hy, z, hz, hyz, he⟩ := hT.2 (f a) ha
    obtain ⟨⟨c, rfl⟩, ⟨e, rfl⟩⟩ := hf a ha y hy z hz hyz he
    refine ⟨c, hy, e, hz, fun h => hyz (h ▸ rfl), ?_⟩
    rw [← hiso, ← hiso, ← hiso]
    exact_mod_cast he

/-! ### All large orders -/

lemma dist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.Connected) (hH : H.Connected) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [← hp, ← Walk.length_map e.toHom p]
    exact dist_le _
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
    have h := dist_le (p.map e.symm.toHom)
    rw [Walk.length_map, hp] at h
    simpa using h

lemma diam_eq_four {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (h4 : ∀ u v, G.dist u v ≤ 4) {a c : V} (h : G.dist a c = 4) : G.diam = 4 := by
  have : Nonempty V := ⟨a⟩
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    exact huv ▸ h4 u v
  · rw [← h]; exact dist_le_diam (connected_iff_ediam_ne_top.mp hG)

set_option synthInstance.maxSize 1000 in
/-- **A positive fraction of unwitnessed vertices.** There is `ε > 0` such that for every
sufficiently large `N` some connected graph with `N` vertices and diameter four has the following
property. Every set `S` in general position leaves at least `ε N` vertices outside `S` that it does
not witness. -/
theorem positive_fraction_unwitnessed : ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.diam = 4 ∧
      ∀ S : Set (Fin N), GeneralPosition G.dist S →
        ε * N ≤ ({x | x ∉ S ∧ ¬ Witnesses G.dist S x} : Set (Fin N)).ncard := by
  classical
  obtain ⟨M, _, d, hd, hM⟩ := exists_met
  obtain ⟨D, q, rfl, hD⟩ := exists_data hd
  -- the metric has a pair at distance four
  obtain ⟨a, c, hac⟩ : ∃ a c, D.d a c = 4 := by
    by_contra! hno
    obtain ⟨S, hS⟩ := exists_isTerminal_of_le_three (d := D.d)
      (fun x y h => by have := hd.vals x y h; omega) hd.symm (fun x y z => by
        by_cases h1 : x = y
        · rw [h1]; omega
        by_cases h2 : y = z
        · rw [h2]; omega
        by_cases h3 : x = z
        · rw [h3, hd.self]; omega
        have := hd.vals _ _ h1; have := hd.vals _ _ h2; have := hd.vals _ _ h3
        omega)
      (fun x y => by
        by_cases h : x = y
        · rw [h, hd.self]; omega
        · have := hd.vals x y h; have := hno x y; omega)
    exact hM S hS
  let A : ℕ := Fintype.card D.Choice * (Fintype.card D.Slot * (3 * (Fintype.card M + 1))) +
    Fintype.card D.Choice * Fintype.card M
  let B : ℕ := 5 * (D.n * D.n) + D.n * (3 * 2)
  have hcard : ∀ t r, Fintype.card (D.Vx t r) = B + r + t * A := fun t r => by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool,
      Fintype.card_option, A, B]
    ring
  have hchoice : Nonempty D.Choice := by
    have : Nonempty (D.Slot ↪ Fin D.n) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq]
      have := hD.n_large
      omega
    exact ⟨this.some, fun _ => (0, fun _ => true)⟩
  have hA : 0 < A := Nat.add_pos_right _ (Nat.mul_pos Fintype.card_pos
    (Fintype.card_pos_iff.mpr ⟨a⟩))
  refine ⟨1 / (2 * A), by positivity, 2 * B + 4 * A, fun N hN => ?_⟩
  -- the number of copies and of additional vertices
  set t := (N - B) / A with ht
  set r := (N - B) % A with hr
  have hdiv : A * t + r = N - B := Nat.div_add_mod _ _
  have hrA : r < A := Nat.mod_lt _ hA
  have ht2 : 2 ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hA]; omega
  have hN' : Fintype.card (D.Vx t r) = N := by rw [hcard, mul_comm t A]; omega
  have hG := D.connected (t := t) (r := r)
  let e := (D.graph t r).overFinIso hN'
  have hH : ((D.graph t r).overFin hN').Connected := e.connected_iff.mp hG
  have hdist := dist_iso e hG hH
  have hdist' : ∀ x y, ((D.graph t r).overFin hN').dist x y =
      (D.graph t r).dist (e.symm x) (e.symm y) := fun x y => by
    rw [← hdist, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨(D.graph t r).overFin hN', hH, ?_, fun S hS => ?_⟩
  · refine diam_eq_four hH (fun u v => hdist' u v ▸ D.dist_le_four _ _)
      (a := e (D.p ((hchoice.some, ⟨0, by omega⟩), a)))
      (c := e (D.p ((hchoice.some, ⟨0, by omega⟩), c))) ?_
    rw [hdist, D.dist_copy, hac]
  · obtain ⟨f, hf, hfS⟩ := Data.unwitnessed_of_no_terminal hD (by omega : 0 < t) hM
      (S := e ⁻¹' S) (fun x hx y hy z hz h1 h2 h3 => by
        rw [← hdist, ← hdist, ← hdist]
        exact hS _ hx _ hy _ hz (e.injective.ne h1) (e.injective.ne h2) (e.injective.ne h3))
    have hsub : Set.range (e ∘ f) ⊆ {x | x ∉ S ∧ ¬ Witnesses ((D.graph t r).overFin hN').dist S x} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨(hfS i).1, ?_⟩
      rintro ⟨y, hy, z, hz, hyz, he⟩
      refine (hfS i).2 ⟨e.symm y, ?_, e.symm z, ?_, e.symm.injective.ne hyz, ?_⟩
      · simpa using hy
      · simpa using hz
      · rw [hdist', hdist', hdist'] at he
        simpa using he
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective (e.injective.comp hf), Nat.card_eq_fintype_card,
      Fintype.card_fin] at h1
    have h2 : N ≤ 2 * A * (t - 1) := by
      obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [hs, mul_add] at hdiv
      rw [hs, Nat.add_sub_cancel, mul_assoc]
      omega
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have h3 : (N : ℝ) ≤ 2 * A * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    calc 1 / (2 * (A : ℝ)) * N ≤ ((t - 1 : ℕ) : ℝ) := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
      _ ≤ _ := by exact_mod_cast h1

/-! ### The conjecture -/

/-- **There is a finite connected graph of diameter four without a terminal set.** -/
theorem exists_graph_no_terminal : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected ∧ G.diam = 4 ∧
    ∀ S : Set (Fin N), ¬ IsTerminal G.dist S := by
  obtain ⟨ε, hε, N₀, h⟩ := positive_fraction_unwitnessed
  obtain ⟨G, h1, h2, h3⟩ := h (N₀ + 1) (by omega)
  refine ⟨_, G, h1, h2, fun S hS => ?_⟩
  have h4 := h3 S hS.1
  have h5 : ({x | x ∉ S ∧ ¬ Witnesses G.dist S x} : Set (Fin (N₀ + 1))) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hx.2 (hS.2 x hx.1)
  rw [h5, Set.ncard_empty] at h4
  have : 0 < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
  push_cast at h4 this
  linarith

/-- **The conjecture of Welton, Khudairi and Tuite is false**, in the words of the source: not every
finite graph, not even every connected one, has a maximal set in general position such that each
vertex outside it is the first vertex of a shortest path containing two members of the set. -/
theorem terminal_set_conjecture_false : ¬ ∀ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected →
    ∃ S : Set (Fin N), Maximal (GeneralPosition G.dist) S ∧
      ∀ x ∉ S, ∃ (v : Fin N) (p : G.Walk x v), p.length = G.dist x v ∧
        ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ p.support ∧ z ∈ p.support := by
  intro h
  obtain ⟨N, G, hG, -, hno⟩ := exists_graph_no_terminal
  obtain ⟨S, hS⟩ := h N G hG
  exact hno S ((isTerminal_iff hG S).mpr hS)

/-- Every finite connected graph of diameter at most three has a terminal set, so four is the least
diameter of a connected counterexample. -/
theorem exists_isTerminal_of_diam_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (h : G.diam ≤ 3) : ∃ S, IsTerminal G.dist S := by
  have := hG.nonempty
  exact exists_isTerminal_of_dist_le_three hG fun u v =>
    (dist_le_diam (connected_iff_ediam_ne_top.mp hG)).trans h

/-- In a complete graph the set of all vertices is terminal. -/
theorem isTerminal_univ_top (V : Type*) : IsTerminal (⊤ : SimpleGraph V).dist Set.univ := by
  refine ⟨fun x _ y _ z _ h1 h2 h3 => ?_, fun x hx => absurd (Set.mem_univ x) hx⟩
  rw [dist_top_of_ne h1, dist_top_of_ne h2, dist_top_of_ne h3]
  omega

/-- **Cartesian squares.** For some finite connected graph `G` of diameter four, no maximal set in
general position of the Cartesian square of `G` lies in a single layer, of either kind. -/
theorem exists_square_no_layer : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected ∧ G.diam = 4 ∧
    ∀ S : Set (Fin N × Fin N), Maximal (GeneralPosition (G □ G).dist) S →
      ∀ a, ¬ (∀ x ∈ S, x.2 = a) ∧ ¬ (∀ x ∈ S, x.1 = a) := by
  obtain ⟨N, G, hG, h4, hno⟩ := exists_graph_no_terminal
  have : Nontrivial (Fin N) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := hG.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [Subsingleton.elim u v, SimpleGraph.dist_self, h4] at huv
    omega
  exact ⟨N, G, hG, h4, fun S hS a => no_maximal_in_layer hG hno S hS a⟩

open SimpleGraph

/-! ### Further forms of the results -/

/-- Every sufficiently large order occurs: for all large `N` some connected graph with `N` vertices
and diameter four has no terminal set. -/
theorem exists_graph_no_terminal_of_large : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : SimpleGraph (Fin N),
    G.Connected ∧ G.diam = 4 ∧ ∀ S : Set (Fin N), ¬ IsTerminal G.dist S := by
  obtain ⟨ε, hε, N₀, h⟩ := positive_fraction_unwitnessed
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := h N (by omega)
  refine ⟨G, h1, h2, fun S hS => ?_⟩
  have h4 := h3 S hS.1
  have h5 : ({x | x ∉ S ∧ ¬ Witnesses G.dist S x} : Set (Fin N)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hx.2 (hS.2 x hx.1)
  rw [h5, Set.ncard_empty, Nat.cast_zero] at h4
  have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact absurd h4 (not_le.mpr (mul_pos hε this))

/-- The positive-fraction theorem in terms of shortest paths: at least `ε N` vertices outside `S`
are not the first vertex of any shortest path containing two members of `S`. -/
theorem positive_fraction_no_shortest_path : ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.diam = 4 ∧
      ∀ S : Set (Fin N), GeneralPosition G.dist S →
        ε * N ≤ ({x | x ∉ S ∧ ¬ ∃ (v : Fin N) (p : G.Walk x v), p.length = G.dist x v ∧
          ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ p.support ∧ z ∈ p.support} : Set (Fin N)).ncard := by
  obtain ⟨ε, hε, N₀, h⟩ := positive_fraction_unwitnessed
  refine ⟨ε, hε, N₀, fun N hN => ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := h N hN
  refine ⟨G, h1, h2, fun S hS => ?_⟩
  simpa only [witnesses_iff h1] using h3 S hS

/-- A finite connected graph without a terminal set has diameter at least four. -/
theorem four_le_diam_of_no_terminal {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hno : ∀ S : Set V, ¬ IsTerminal G.dist S) : 4 ≤ G.diam := by
  by_contra h
  obtain ⟨S, hS⟩ := exists_isTerminal_of_diam_le_three hG (by omega)
  exact hno S hS

end WeltonKhudairiTuiteTerminalSet
