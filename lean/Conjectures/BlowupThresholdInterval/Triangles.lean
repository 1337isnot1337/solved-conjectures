import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Few triangles, and a partition with few inner edges

A graph without a fixed three-colourable subgraph `H` has `o(n³)` triangles. With the triangle
removal lemma and the Andrásfai–Erdős–Sós theorem, both from Mathlib, such a graph of minimum
degree above `2n/5` is close to bipartite.
-/

namespace BlowupThresholdInterval

open SimpleGraph Finset

/-- Double counting: a dense relation `R ⊆ X × Y` with `X` large has `m` elements of `X` with a
positive proportion of common neighbours in `Y`. -/
theorem popular (c : ℝ) (hc : 0 < c) (m : ℕ) : ∃ c' : ℝ, 0 < c' ∧ ∃ n0 : ℕ,
    ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (R : X → Y → Prop)
      [∀ x y, Decidable (R x y)], n0 ≤ Fintype.card X →
      c * Fintype.card X * Fintype.card Y ≤ ∑ x, (#{y | R x y} : ℝ) →
      ∃ S : Finset X, #S = m ∧ c' * Fintype.card Y ≤ #{y | ∀ x ∈ S, R x y} := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_ge (4 * m / c + 1)
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℝ) ≤ 4 * m / c := by positivity
    linarith
  have hqm : 4 * m ≤ q * c := by
    have : 4 * m / c ≤ q := by linarith
    rwa [div_le_iff₀ hc] at this
  obtain ⟨n1, hn1⟩ := exists_nat_ge (2 * q / c)
  refine ⟨c / 4 / 2 ^ q, by positivity, n1 + m, ?_⟩
  intro X Y _ _ _ R _ hX hR
  have hX1 : 2 * q ≤ c * Fintype.card X := by
    have : (n1 + m : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
    have h2 : 2 * q / c ≤ Fintype.card X := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [div_le_iff₀ hc] at h2; linarith
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hY | hY
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X)) (n := m)
      (by rw [Finset.card_univ]; omega)
    exact ⟨S, hS, by simp [hY]⟩
  have hY' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  let X' : Finset X := {x | c / 2 * Fintype.card Y ≤ (#{y | R x y} : ℝ)}
  have hX' : (q : ℝ) ≤ #X' := by
    have h1 : ∑ x, (#{y | R x y} : ℝ) ≤
        ∑ x, ((if x ∈ X' then (Fintype.card Y : ℝ) else 0) + c / 2 * Fintype.card Y) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h
      · have : (#{y | R x y} : ℝ) ≤ Fintype.card Y := by exact_mod_cast Finset.card_le_univ _
        have : 0 ≤ c / 2 * Fintype.card Y := by positivity
        linarith
      · have : ¬ (c / 2 * Fintype.card Y ≤ (#{y | R x y} : ℝ)) := by simpa [X'] using h
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ] at h1
    have h2 : c / 2 * Fintype.card X * Fintype.card Y ≤ #X' * Fintype.card Y := by linarith
    have h3 := le_of_mul_le_mul_right h2 hY'
    linarith
  obtain ⟨X0, hX0, hX0c⟩ := Finset.exists_subset_card_eq (show q ≤ #X' by exact_mod_cast hX')
  let Y' : Finset Y := {y | m ≤ #{x ∈ X0 | R x y}}
  have hY'c : c / 4 * Fintype.card Y ≤ #Y' := by
    have h1 : (q : ℝ) * (c / 2 * Fintype.card Y) ≤ ∑ x ∈ X0, (#{y | R x y} : ℝ) := by
      rw [← hX0c, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      simpa [X'] using hX0 hx
    have h2 : ∑ x ∈ X0, (#{y | R x y} : ℝ) = ∑ y : Y, (#{x ∈ X0 | R x y} : ℝ) := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X0)
        (t := (univ : Finset Y)) R
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      exact_mod_cast this
    have h3 : ∑ y : Y, (#{x ∈ X0 | R x y} : ℝ) ≤
        ∑ y : Y, ((if y ∈ Y' then (q : ℝ) else 0) + m) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · have : (#{x ∈ X0 | R x y} : ℝ) ≤ q := by
          rw [← hX0c]; exact_mod_cast Finset.card_filter_le _ _
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · have : #{x ∈ X0 | R x y} < m := by simpa [Y'] using h
        have : (#{x ∈ X0 | R x y} : ℝ) < m := by exact_mod_cast this
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ] at h3
    have h4 : q * (c / 4 * Fintype.card Y) ≤ q * #Y' := by nlinarith
    exact le_of_mul_le_mul_left h4 hq0
  have hch : ∀ y ∈ Y', ∃ S ⊆ ({x ∈ X0 | R x y} : Finset X), #S = m := fun y hy =>
    Finset.exists_subset_card_eq (by simpa [Y'] using hy)
  choose! S hS hSm using hch
  obtain ⟨S0, -, hS0⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Y') (t := X0.powerset) (f := S) (b := c / 4 / 2 ^ q * Fintype.card Y)
    (fun y hy => Finset.mem_powerset.2 ((hS y hy).trans (Finset.filter_subset _ _)))
    ⟨∅, Finset.empty_mem_powerset _⟩ (by
      rw [Finset.card_powerset, hX0c, nsmul_eq_mul]
      push_cast
      calc (2 : ℝ) ^ q * (c / 4 / 2 ^ q * Fintype.card Y) = c / 4 * Fintype.card Y := by
            field_simp
        _ ≤ _ := hY'c)
  have hpos : 0 < c / 4 / 2 ^ q * Fintype.card Y := by positivity
  have hne : 0 < #{y ∈ Y' | S y = S0} := by
    have := hpos.trans_le hS0
    exact_mod_cast this
  obtain ⟨y0, hy0⟩ := Finset.card_pos.1 hne
  rw [Finset.mem_filter] at hy0
  refine ⟨S0, hy0.2 ▸ hSm y0 hy0.1, hS0.trans ?_⟩
  refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
  rw [Finset.mem_filter] at hy
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
  exact (Finset.mem_filter.1 (hS y hy.1 (hy.2 ▸ hx))).2

/-- A graph without a three-colourable `H` has fewer than `c n³` ordered triangles when `n` is
large. -/
theorem few_triangles {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.Colorable 3) (c : ℝ)
    (hc : 0 < c) : ∃ n0 : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n0 ≤ Fintype.card V → H.Free G →
      ∑ x : V, (#{p : V × V | G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2} : ℝ) <
        c * (Fintype.card V : ℝ) ^ 3 := by
  classical
  obtain ⟨col⟩ := hH
  set m := Fintype.card W + 1 with hm
  obtain ⟨c1, hc1, n1, h1⟩ := popular c hc m
  obtain ⟨c2, hc2, n2, h2⟩ := popular c1 hc1 m
  obtain ⟨n3, hn3⟩ := exists_nat_ge (m / c2)
  refine ⟨n1 + n2 + n3, ?_⟩
  intro V _ _ G _ hn hfree
  by_contra hcon
  push Not at hcon
  refine hfree ?_
  obtain ⟨S1, hS1, hE⟩ := h1 (X := V) (Y := V × V)
    (fun x p => G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2) (by omega) (by
      rw [Fintype.card_prod]; push_cast
      refine le_trans (le_of_eq (by ring)) hcon)
  obtain ⟨S2, hS2, hF⟩ := h2 (X := V) (Y := V)
    (fun y z => ∀ x ∈ S1, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) (by omega) (by
      rw [Fintype.card_prod] at hE
      push_cast at hE
      refine le_trans (le_of_eq (by ring)) (hE.trans (le_of_eq ?_))
      rw [Finset.card_filter, Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]; push_cast; rfl)
  obtain ⟨S3, hS3, hS3m⟩ := Finset.exists_subset_card_eq (n := m)
      (s := ({z | ∀ y ∈ S2, ∀ x ∈ S1, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z} : Finset V)) (by
    have : (m : ℝ) ≤ c2 * Fintype.card V := by
      have h : (n1 + n2 + n3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      have h' : m / c2 ≤ Fintype.card V := by
        linarith [(Nat.cast_nonneg n1 : (0 : ℝ) ≤ n1), (Nat.cast_nonneg n2 : (0 : ℝ) ≤ n2)]
      rw [div_le_iff₀ hc2] at h'; linarith
    exact_mod_cast this.trans hF)
  have hall : ∀ x ∈ S1, ∀ y ∈ S2, ∀ z ∈ S3, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z :=
    fun x hx y hy z hz => (Finset.mem_filter.1 (hS3 hz)).2 y hy x hx
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (show 0 < #S1 by omega)
  obtain ⟨y0, hy0⟩ := Finset.card_pos.1 (show 0 < #S2 by omega)
  obtain ⟨z0, hz0⟩ := Finset.card_pos.1 (show 0 < #S3 by omega)
  let S : Fin 3 → Finset V := ![S1, S2, S3]
  have hadj : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y := by
    intro i j hij x hx y hy
    fin_cases i <;> fin_cases j <;> simp [S] at hx hy hij
    · exact (hall x hx y hy z0 hz0).1
    · exact (hall x hx y0 hy0 y hy).2.1
    · exact (hall y hy x hx z0 hz0).1.symm
    · exact (hall x0 hx0 x hx y hy).2.2
    · exact (hall y hy y0 hy0 x hx).2.1.symm
    · exact (hall x0 hx0 y hy x hx).2.2.symm
  have hSc : ∀ i, Fintype.card W ≤ Fintype.card (S i) := by
    have : #(S 0) = m ∧ #(S 1) = m ∧ #(S 2) = m := ⟨hS1, hS2, hS3m⟩
    intro i
    rw [Fintype.card_coe]
    fin_cases i
    · exact (Nat.le_succ _).trans this.1.ge
    · exact (Nat.le_succ _).trans this.2.1.ge
    · exact (Nat.le_succ _).trans this.2.2.ge
  let e : ∀ i, W ↪ S i := fun i => (Function.Embedding.nonempty_of_card_le (hSc i)).some
  refine ⟨⟨⟨fun a => (e (col a) a : V), ?_⟩, ?_⟩⟩
  · intro a b hab
    exact hadj _ _ (col.valid hab) _ (e _ _).2 _ (e _ _).2
  · intro a b hab
    replace hab : (e (col a) a : V) = e (col b) b := hab
    by_cases hc : col a = col b
    · rw [← hc] at hab
      exact (e (col a)).injective (Subtype.ext hab)
    · exact ((hadj _ _ hc _ (e _ _).2 _ (e _ _).2).ne hab).elim

lemma card_cliqueFinset_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (#(G.cliqueFinset 3) : ℝ) ≤
      ∑ x : V, (#{p : V × V | G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2} : ℝ) := by
  have h : #(G.cliqueFinset 3) ≤
      #(Finset.univ.sigma fun x : V =>
        ({p : V × V | G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2} : Finset (V × V))) := by
    refine le_trans (Finset.card_le_card fun s hs => ?_) (Finset.card_image_le
      (f := fun t : (_ : V) × V × V => ({t.1, t.2.1, t.2.2} : Finset V)))
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := hs
    exact Finset.mem_image.2 ⟨⟨a, b, c⟩, by simp [h1, h2, h3], rfl⟩
  rw [Finset.card_sigma] at h
  exact_mod_cast h

/-- A large graph without a three-colourable `H`, of minimum degree at least `dn` with `d > 2/5`,
has a two-colouring of its vertices with at most `ε n²` ordered pairs of adjacent vertices of the
same colour. -/
theorem near_bipartite {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.Colorable 3) (d ε : ℝ)
    (hd : 2 / 5 < d) (hε : 0 < ε) : ∃ n0 : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n0 ≤ Fintype.card V → H.Free G →
      (∀ v, d * Fintype.card V ≤ G.degree v) →
      ∃ c : V → Bool, ∑ v : V, (#{u | G.Adj v u ∧ c u = c v} : ℝ) ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ 6 * δ ≤ ε ∧ δ ≤ 1 / 10 ∧ 3 * δ < d - 2 / 5 :=
    ⟨min (ε / 6) (min (1 / 10) ((d - 2 / 5) / 4)), by
      refine lt_min (by positivity) (lt_min (by norm_num) (by linarith)), by
      linarith [min_le_left (ε / 6) (min (1 / 10) ((d - 2 / 5) / 4))],
      (min_le_right _ _).trans (min_le_left _ _), by
      linarith [(min_le_right (ε / 6) _).trans (min_le_right (1 / 10) ((d - 2 / 5) / 4))]⟩
  obtain ⟨n0, hn0⟩ := few_triangles H hH (triangleRemovalBound (δ ^ 2))
    (triangleRemovalBound_pos (by positivity))
  refine ⟨n0 + 1, ?_⟩
  intro V _ _ G _ hn hfree hdeg
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hndef
  have hnpos : 0 < n := by
    have : 0 < Fintype.card V := by omega
    exact Nat.cast_pos.2 this
  obtain ⟨G', hle, _, hedge, hcf⟩ := triangle_removal (G := G) (ε := δ ^ 2)
    ((card_cliqueFinset_le G).trans_lt (hn0 G (by omega) hfree))
  -- `loss v` is the number of deleted edges at `v`
  let loss : V → ℝ := fun v => G.degree v - G'.degree v
  have hloss : ∀ v, (#{u | G.Adj v u ∧ ¬ G'.Adj v u} : ℝ) = loss v := by
    intro v
    have h1 : G'.neighborFinset v ⊆ G.neighborFinset v := fun u hu => by
      rw [mem_neighborFinset] at hu ⊢; exact hle hu
    have h2 := Finset.card_sdiff_add_card_eq_card h1
    have h3 : ({u | G.Adj v u ∧ ¬ G'.Adj v u} : Finset V) =
        G.neighborFinset v \ G'.neighborFinset v := by ext u; simp
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h2
    rw [h3]
    simp only [loss]
    rw [← h2]; push_cast; ring
  have hloss0 : ∀ v, 0 ≤ loss v := fun v => by rw [← hloss]; positivity
  have hsum : ∑ v, loss v ≤ 2 * δ ^ 2 * n ^ 2 := by
    simp only [loss, Finset.sum_sub_distrib]
    have h1 : ∑ v, (G.degree v : ℝ) = 2 * #G.edgeFinset := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v, (G'.degree v : ℝ) = 2 * #G'.edgeFinset := by
      exact_mod_cast G'.sum_degrees_eq_twice_card_edges
    rw [h1, h2]
    push_cast at hedge
    linarith
  let bad : Finset V := {v | δ * n < loss v}
  have hbad : (#bad : ℝ) ≤ 2 * δ * n := by
    have h1 : (#bad : ℝ) * (δ * n) ≤ ∑ v ∈ bad, loss v := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => (Finset.mem_filter.1 hv).2.le
    have h2 : ∑ v ∈ bad, loss v ≤ ∑ v, loss v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hloss0 v
    have h3 : (#bad : ℝ) * (δ * n) ≤ 2 * δ * n * (δ * n) := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  -- the graph on the good vertices is triangle-free of large minimum degree
  let g : Set V := {v | v ∉ bad}
  have hgdeg : ∀ v : g, (2 / 5 : ℝ) * n < (G'.induce g).degree v := by
    intro v
    have h1 : loss v ≤ δ * n := by
      have := v.2
      simpa [g, bad] using this
    have h2 : G'.degree v ≤ (G'.induce g).degree v + #bad := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← Finset.card_map (Function.Embedding.subtype (· ∈ g))]
      refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
      by_cases hub : u ∈ bad
      · exact Finset.mem_union_right _ hub
      · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨⟨u, hub⟩, ?_, rfl⟩)
        simpa using hu
    have h2' : (G'.degree v : ℝ) ≤ (G'.induce g).degree v + #bad := by exact_mod_cast h2
    have h3 := hdeg v
    simp only [loss] at h1
    nlinarith
  have hgne : Nonempty g := by
    by_contra hcon
    have : bad = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hv
      exact hcon ⟨⟨v, hv⟩⟩
    rw [this, Finset.card_univ] at hbad
    nlinarith
  have hcol : (G'.induce g).Colorable 2 := by
    refine colorable_of_cliqueFree_lt_minDegree (r := 2) (hcf.comap (Embedding.induce g).isContained) ?_
    obtain ⟨v, hv⟩ := (G'.induce g).exists_minimal_degree_vertex
    rw [hv, Nat.div_lt_iff_lt_mul (by norm_num)]
    have h1 := hgdeg v
    have h2 : (Fintype.card g : ℝ) ≤ n := by
      exact Nat.cast_le.2 (Fintype.card_subtype_le _)
    have h3 : (2 * Fintype.card g : ℝ) < (G'.induce g).degree v * 5 := by linarith
    exact_mod_cast h3
  obtain ⟨col⟩ := hcol
  let c : V → Bool := fun v => if h : v ∈ g then decide (col ⟨v, h⟩ = 0) else true
  refine ⟨c, ?_⟩
  have hstep : ∀ v, (#{u | G.Adj v u ∧ c u = c v} : ℝ) ≤
      loss v + #bad + if v ∈ bad then n else 0 := by
    intro v
    split_ifs with hv
    · have h1 : (#{u | G.Adj v u ∧ c u = c v} : ℝ) ≤ n :=
        Nat.cast_le.2 (Finset.card_le_univ _)
      linarith [hloss0 v, (Nat.cast_nonneg #bad : (0 : ℝ) ≤ #bad)]
    · rw [add_zero, ← hloss]
      norm_cast
      refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
      by_cases hub : u ∈ bad
      · exact Finset.mem_union_right _ hub
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h3 => ?_⟩)
        have hu' : u ∈ g := hub
        have hv' : v ∈ g := hv
        have h4 : col ⟨v, hv'⟩ ≠ col ⟨u, hu'⟩ := col.valid (by simpa using h3)
        simp only [c, hu', hv', dite_true, decide_eq_decide] at h2
        generalize col ⟨v, hv'⟩ = x at *
        generalize col ⟨u, hu'⟩ = y at *
        fin_cases x <;> fin_cases y <;> simp_all
  refine (Finset.sum_le_sum fun v _ => hstep v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, ← hndef]
  have h5 : (#bad : ℝ) * n ≤ 2 * δ * n * n := mul_le_mul_of_nonneg_right hbad hnpos.le
  have h6 : δ ^ 2 * n ^ 2 ≤ δ * n ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have h7 : 6 * δ * n ^ 2 ≤ ε * n ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
  nlinarith

end BlowupThresholdInterval
