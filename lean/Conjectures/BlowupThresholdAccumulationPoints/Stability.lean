import Conjectures.BlowupThresholdAccumulationPoints.Objects
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Data.Fintype.Pi

/-!
# Step 1 of the upper bound: stability

The written proof quotes the Erdős–Simonovits stability theorem. This file proves the case that is
needed, for graphs of large minimum degree, from the minimum-degree version of the Erdős–Stone
theorem in Mathlib: that theorem gives a large complete `m`-partite subgraph, and the parts are read
off from the neighbourhoods in it.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

/-- A weak form of the Kővári–Sós–Turán theorem: if `n` is large and a set `A` of vertices spans
more than `γ n²` ordered adjacent pairs, then it contains two sets of size `q` with all edges
between them. -/
lemma dense_pair {q : ℕ} (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ) : ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)),
      γ * (n : ℝ) ^ 2 < ∑ v ∈ A, (#{x ∈ A | G.Adj v x} : ℝ) →
      ∃ P Q : Finset (Fin n), P ⊆ A ∧ Q ⊆ A ∧ #P = q ∧ #Q = q ∧ ∀ v ∈ P, ∀ x ∈ Q, G.Adj v x := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_ge (4 * q / γ)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  rw [div_le_iff₀ hγ] at hL
  obtain ⟨n1, hn1⟩ := exists_nat_ge ((2 * L + 4 * (2 ^ L * q)) / γ)
  rw [div_le_iff₀ hγ] at hn1
  refine ⟨n1 + 1, fun n hn G _ A hA => ?_⟩
  have hnn : (n1 : ℝ) ≤ n := by exact_mod_cast (by omega : n1 ≤ n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : 2 * L + 4 * (2 ^ L * q) ≤ n * γ :=
    hn1.trans (mul_le_mul_of_nonneg_right hnn hγ.le)
  have hle : ∀ S : Finset (Fin n), (#S : ℝ) ≤ n := fun S => by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  -- many vertices of large degree in `A`
  let B : Finset (Fin n) := {v ∈ A | γ / 2 * n ≤ (#{x ∈ A | G.Adj v x} : ℝ)}
  have hB : (L : ℝ) < #B := by
    have h1 : ∑ v ∈ A, (#{x ∈ A | G.Adj v x} : ℝ) ≤
        ∑ v ∈ A, ((if γ / 2 * n ≤ (#{x ∈ A | G.Adj v x} : ℝ) then (n : ℝ) else 0) + γ / 2 * n) := by
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with h
      · have := hle {x ∈ A | G.Adj v x}
        have : 0 ≤ γ / 2 * n := by positivity
        linarith
      · linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at h1
    have h2 : (#A : ℝ) * (γ / 2 * n) ≤ n * (γ / 2 * n) :=
      mul_le_mul_of_nonneg_right (hle A) (by positivity)
    have h3 : γ / 2 * n * n < #B * n := by
      change _ ≤ (#B : ℝ) * n + _ at h1
      nlinarith
    have h4 : γ / 2 * n < #B := lt_of_mul_lt_mul_right h3 hn0.le
    have : (0 : ℝ) ≤ 2 ^ L * q := by positivity
    linarith
  obtain ⟨Λ, hΛ, hΛc⟩ := Finset.exists_subset_card_eq
    (show L ≤ #B by exact_mod_cast hB.le)
  let R : Finset (Fin n) := {x ∈ A | q ≤ #{v ∈ Λ | G.Adj v x}}
  have hR : (2 ^ L * q : ℝ) ≤ #R := by
    have h1 : ∑ v ∈ Λ, (#{x ∈ A | G.Adj v x} : ℝ) = ∑ x ∈ A, (#{v ∈ Λ | G.Adj v x} : ℝ) := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Λ) (t := A) (fun v x => G.Adj v x)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      exact_mod_cast this
    have h2 : (L : ℝ) * (γ / 2 * n) ≤ ∑ v ∈ Λ, (#{x ∈ A | G.Adj v x} : ℝ) := by
      rw [← hΛc, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => (Finset.mem_filter.1 (hΛ hv)).2
    have h3 : ∑ x ∈ A, (#{v ∈ Λ | G.Adj v x} : ℝ) ≤
        ∑ x ∈ A, ((if q ≤ #{v ∈ Λ | G.Adj v x} then (L : ℝ) else 0) + q) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h
      · have : #{v ∈ Λ | G.Adj v x} ≤ L := hΛc ▸ Finset.card_filter_le _ _
        have : (#{v ∈ Λ | G.Adj v x} : ℝ) ≤ L := by exact_mod_cast this
        linarith
      · have : (#{v ∈ Λ | G.Adj v x} : ℝ) ≤ q := by exact_mod_cast (not_le.1 h).le
        linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at h3
    change _ ≤ (#R : ℝ) * L + _ at h3
    have h4 : (#A : ℝ) * q ≤ n * q := mul_le_mul_of_nonneg_right (hle A) hq0.le
    have h5 : (n : ℝ) * (4 * q) ≤ n * (L * γ) := mul_le_mul_of_nonneg_left hL hn0.le
    have h6 : (γ / 4 * n) * L ≤ #R * L := by linarith
    have h7 := le_of_mul_le_mul_right h6 hL0
    linarith
  have hch : ∀ x ∈ R, ∃ S : Finset (Fin n), S ⊆ Λ ∧ #S = q ∧ ∀ v ∈ S, G.Adj v x := by
    intro x hx
    obtain ⟨S, h1, h2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hx).2
    exact ⟨S, h1.trans (Finset.filter_subset _ _), h2, fun v hv => (Finset.mem_filter.1 (h1 hv)).2⟩
  choose! s hs1 hs2 hs3 using hch
  obtain ⟨P, hP, hPc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := R) (t := Λ.powerset) (f := s) (n := q) (fun x hx => Finset.mem_powerset.2 (hs1 x hx))
    ⟨∅, Finset.empty_mem_powerset _⟩ (by
      rw [Finset.card_powerset, hΛc]; exact_mod_cast hR)
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hPc
  have hQR : ∀ x ∈ Q, x ∈ R ∧ s x = P := fun x hx => Finset.mem_filter.1 (hQ hx)
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (hQc ▸ hq)
  refine ⟨P, Q, ?_, fun x hx => (Finset.mem_filter.1 (hQR x hx).1).1, ?_, hQc, ?_⟩
  · exact (Finset.mem_powerset.1 hP).trans (hΛ.trans (Finset.filter_subset _ _))
  · rw [← (hQR x0 hx0).2]; exact hs2 _ (hQR x0 hx0).1
  · intro v hv x hx
    exact hs3 x (hQR x hx).1 v ((hQR x hx).2 ▸ hv)

/-- Large sets with all edges between them contain a complete multipartite graph. -/
lemma equipartite_of_sets {V : Type*} {G : SimpleGraph V} {l q : ℕ} (B : Fin l → Finset V)
    (hB : ∀ i, q ≤ #(B i)) (hG : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y) :
    completeEquipartiteGraph l q ⊑ G := by
  have : ∀ i, ∃ f : Fin q → V, Function.Injective f ∧ ∀ s, f s ∈ B i := by
    intro i
    obtain ⟨S, h1, h2⟩ := Finset.exists_subset_card_eq (hB i)
    exact ⟨fun s => (S.equivFinOfCardEq h2).symm s, fun a b h =>
      (S.equivFinOfCardEq h2).symm.injective (Subtype.ext h), fun s => h1 (Subtype.prop _)⟩
  choose f hf1 hf2 using this
  refine ⟨⟨⟨fun p => f p.1 p.2, ?_⟩, ?_⟩⟩
  · intro p p' h
    exact hG _ _ (completeEquipartiteGraph_adj.1 h) _ (hf2 _ _) _ (hf2 _ _)
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    change f i a = f j b at h
    by_cases hij : i = j
    · subst hij; rw [hf1 i h]
    · exact ((hG i j hij _ (hf2 _ _) _ (hf2 _ _)).ne h).elim

/-- The combinatorial core of the stability theorem. The graph contains a complete `m`-partite
graph with classes `κ j` of size `Θ`, but no complete `(m+1)`-partite graph with classes of size
`q`. Then the vertices outside a set `E` can be assigned to classes such that they miss at most `D`
vertices of each class other than their own. The first inequality bounds `E` when the vertices
`κ p` have large degree. -/
lemma exists_classes {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m Θ q D : ℕ} (hm : 2 ≤ m) (κ : Fin m × Fin Θ → V)
    (hκ : Function.Injective κ) (hκa : ∀ p p', p.1 ≠ p'.1 → G.Adj (κ p) (κ p'))
    (hfree : ¬ completeEquipartiteGraph (m + 1) q ⊑ G) :
    ∃ (c : V → Fin m) (E : Finset V),
      D * #E + ∑ p, G.degree (κ p) ≤ (D + m * Θ) * (Fintype.card (Fin m → Finset (Fin Θ)) * q) +
        Fintype.card V * ((m - 1) * Θ + q) ∧
      ∀ v ∉ E, ∀ j, j ≠ c v → Θ ≤ #{s | G.Adj v (κ (j, s))} + D := by
  classical
  let d : Fin m → V → Finset (Fin Θ) := fun j v => {s | G.Adj v (κ (j, s))}
  have hdT : ∀ j v, #(d j v) ≤ Θ := fun j v => (Finset.card_le_univ _).trans (by simp)
  -- few vertices see at least `q` vertices of each class
  let Big : Finset V := {v | ∀ j, q ≤ #(d j v)}
  have hBig : #Big ≤ Fintype.card (Fin m → Finset (Fin Θ)) * q := by
    by_contra hcon
    refine hfree ?_
    have h1 : ∀ v ∈ Big, ∃ S : Fin m → Finset (Fin Θ), ∀ j, S j ⊆ d j v ∧ #(S j) = q := by
      intro v hv
      have : ∀ j, ∃ S : Finset (Fin Θ), S ⊆ d j v ∧ #S = q := fun j =>
        Finset.exists_subset_card_eq ((Finset.mem_filter.1 hv).2 j)
      choose S hS using this
      exact ⟨S, hS⟩
    choose! S hS using h1
    obtain ⟨S0, -, hS0⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := Big) (t := (univ : Finset (Fin m → Finset (Fin Θ)))) (f := S) (n := q)
      (fun _ _ => Finset.mem_univ _) ⟨fun _ => ∅, Finset.mem_univ _⟩ (by
        rw [Finset.card_univ]; exact (not_le.1 hcon).le)
    rcases Nat.eq_zero_or_pos q with h0 | hq
    · exact equipartite_of_sets (fun _ => ∅) (by simp [h0]) (by simp)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (hq.trans_le hS0)
    have hv0' := Finset.mem_filter.1 hv0
    have hadj : ∀ v ∈ ({v ∈ Big | S v = S0} : Finset V), ∀ j, ∀ s ∈ S0 j, G.Adj v (κ (j, s)) := by
      intro v hv j s hs
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hv
      have := (hS v h2 j).1 (h3 ▸ hs)
      exact (Finset.mem_filter.1 this).2
    refine equipartite_of_sets
      (Fin.cons ({v ∈ Big | S v = S0} : Finset V) fun j => (S0 j).image fun s => κ (j, s)) ?_ ?_
    · refine Fin.cases ?_ fun j => ?_
      · simpa using hS0
      · rw [Fin.cons_succ, Finset.card_image_of_injective _ fun a b h => by simpa using hκ h,
          ← hv0'.2, (hS v0 hv0'.1 j).2]
    · refine Fin.cases ?_ fun j => ?_ <;> refine Fin.cases ?_ fun j' => ?_
      · intro h; exact (h rfl).elim
      · intro _ x hx y hy
        rw [Fin.cons_zero] at hx
        rw [Fin.cons_succ] at hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        exact hadj x hx j' s hs
      · intro _ x hx y hy
        rw [Fin.cons_zero] at hy
        rw [Fin.cons_succ] at hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        exact (hadj y hy j s hs).symm
      · intro h x hx y hy
        rw [Fin.cons_succ] at hx hy
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hy
        exact hκa _ _ fun e => h (congrArg Fin.succ e)
  have hc : ∀ v, ∃ j, v ∉ Big → #(d j v) < q := by
    intro v
    by_cases hv : v ∈ Big
    · exact ⟨⟨0, by omega⟩, fun h => (h hv).elim⟩
    · simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hv
      obtain ⟨j, hj⟩ := hv
      exact ⟨j, fun _ => hj⟩
  choose c hc using hc
  let N : Finset V := {v | v ∉ Big ∧ ∑ j, #(d j v) + D < (m - 1) * Θ + q}
  refine ⟨c, Big ∪ N, ?_, ?_⟩
  · have h1 : ∑ p, G.degree (κ p) = ∑ v, ∑ j, #(d j v) := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset V)) (t := (univ : Finset (Fin m × Fin Θ)))
        (fun v p => G.Adj v (κ p))
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      have h2 : ∀ p, G.degree (κ p) = #{v | G.Adj v (κ p)} := fun p => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.adj_comm]
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← this]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
    have h3 : ∀ v, D * (if v ∈ N then 1 else 0) + ∑ j, #(d j v) ≤
        m * Θ * (if v ∈ Big then 1 else 0) + ((m - 1) * Θ + q) := by
      intro v
      by_cases hB : v ∈ Big
      · have hN : v ∉ N := fun h => (Finset.mem_filter.1 h).2.1 hB
        have : ∑ j, #(d j v) ≤ m * Θ :=
          (Finset.sum_le_card_nsmul _ _ Θ fun j _ => hdT j v).trans (by simp)
        simp only [hB, hN, ite_true, ite_false]; omega
      · simp only [hB, ite_false, mul_zero, zero_add]
        by_cases hN : v ∈ N
        · have := (Finset.mem_filter.1 hN).2.2
          simp only [hN, ite_true]; omega
        · simp only [hN, ite_false, mul_zero, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c v))]
          have h4 : ∑ j ∈ univ.erase (c v), #(d j v) ≤ (m - 1) * Θ :=
            (Finset.sum_le_card_nsmul _ _ Θ fun j _ => hdT j v).trans (by
              simp [Finset.card_erase_of_mem])
          have := hc v hB
          omega
    have h4 := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h3 v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, ← h1] at h4
    simp only [Finset.filter_univ_mem, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.cast_id] at h4
    have h5 : D * #(Big ∪ N) ≤ D * #Big + D * #N := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
    have h6 : (D + m * Θ) * #Big ≤ (D + m * Θ) * (Fintype.card (Fin m → Finset (Fin Θ)) * q) :=
      Nat.mul_le_mul_left _ hBig
    rw [add_mul] at h6
    omega
  · intro v hv j hj
    rw [Finset.mem_union, not_or] at hv
    have h1 : (m - 1) * Θ + q ≤ ∑ j, #(d j v) + D := by
      by_contra h
      exact hv.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv.1, not_le.1 h⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c v)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)] at h1
    have h2 : ∑ j ∈ (univ.erase (c v)).erase j, #(d j v) ≤ (m - 2) * Θ := by
      refine (Finset.sum_le_card_nsmul _ _ Θ fun j _ => hdT j v).trans (le_of_eq ?_)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Nat.sub_sub]
    have h3 := hc v hv.1
    have h4 : (m - 1) * Θ = (m - 2) * Θ + Θ := by
      obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
      simp [add_mul]
    change Θ ≤ #(d j v) + D
    omega

/-- **Step 1, stability.** For every `η > 0` there is `ε > 0` such that every sufficiently large
`H`-free graph with minimum degree at least `((m-1)/m - ε) n` has a partition into `m` parts with
at most `η n²` ordered adjacent pairs inside the parts. Here `H` is any finite graph with a proper
`(m+1)`-colouring. -/
theorem stability {W : Type*} [Fintype W] (H : SimpleGraph W) {m : ℕ} (hm : 2 ≤ m)
    (hcol : H.Colorable (m + 1)) {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G →
        (∀ v, ((m - 1 : ℝ) / m - ε) * n ≤ G.degree v) →
        ∃ c : Fin n → Fin m, ∑ v, (#(nb G c (c v) v) : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨C⟩ := hcol
  obtain ⟨q, hq⟩ : ∃ q, q = Fintype.card W + 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hH : H ⊑ completeEquipartiteGraph (m + 1) q :=
    isContained_completeEquipartiteGraph_of_colorable C q fun i =>
      (Fintype.card_subtype_le _).trans (by omega)
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨n1, hn1⟩ := dense_pair hq0 (γ := η / (2 * m)) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_ge (12 * q / η)
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  rw [div_le_iff₀ hη] at hD
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = 2 * q * D + q := ⟨_, rfl⟩
  have hΘr : (0 : ℝ) < Θ := by exact_mod_cast (by omega : 0 < Θ)
  obtain ⟨M, hM⟩ : ∃ M, M = Fintype.card (Fin m → Finset (Fin Θ)) * q := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.1
    (eventually_completeEquipartiteGraph_isContained_of_minDegree
      (ε := 1 / (2 * (m : ℝ) ^ 2)) (by positivity) (m - 1) Θ)
  refine ⟨min (q / (m * Θ)) (1 / (2 * (m : ℝ) ^ 2)), by positivity,
    n1 + n2 + (D + m * Θ) * M + 1, fun n hn G _ hfree hdeg => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfree' : ¬ completeEquipartiteGraph (m + 1) q ⊑ G := fun h => hfree (hH.trans h)
  -- a large complete `m`-partite graph
  obtain ⟨φ⟩ : completeEquipartiteGraph m Θ ⊑ G := by
    have h1 : completeEquipartiteGraph (m - 1 + 1) Θ ⊑ G := by
      refine hn2 n (by omega) ?_
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hn0.le) (hdeg v)
      have h2 := min_le_right (q / (m * Θ) : ℝ) (1 / (2 * (m : ℝ) ^ 2))
      have hm1 : (1 : ℝ) ≤ m - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have h3 : 1 / (m : ℝ) ^ 2 ≤ 1 / (m - 1) - 1 / m := by
        have e : 1 / ((m : ℝ) - 1) - 1 / m = 1 / ((m - 1) * m) := by
          have : (m : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h4 : 1 / (m : ℝ) ^ 2 = 1 / (2 * (m : ℝ) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) := by
        field_simp; norm_num
      have h5 : ((m : ℝ) - 1) / m = 1 - 1 / m := by field_simp
      rw [h5]; linarith
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
  have hφa : ∀ p p' : Fin m × Fin Θ, p.1 ≠ p'.1 → G.Adj (φ p) (φ p') := fun p p' h =>
    φ.toHom.map_adj (completeEquipartiteGraph_adj.2 h)
  obtain ⟨c, E, hE, hc⟩ := exists_classes (D := D) hm φ φ.injective hφa hfree'
  -- there are few exceptional vertices
  have hEn : (#E : ℝ) ≤ η / 4 * n := by
    have h1 : (D * #E + ∑ p : Fin m × Fin Θ, G.degree (φ p) : ℝ) ≤
        (D + m * Θ) * M + n * ((m - 1) * Θ + q) := by
      rw [← hM, Fintype.card_fin] at hE
      have : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this]
      exact_mod_cast hE
    rw [Nat.cast_sum] at h1
    have h2 : (m * Θ : ℝ) * (((m - 1 : ℝ) / m - q / (m * Θ)) * n) ≤
        ∑ p : Fin m × Fin Θ, (G.degree (φ p) : ℝ) := by
      have := Finset.card_nsmul_le_sum (univ : Finset (Fin m × Fin Θ))
        (fun p => (G.degree (φ p) : ℝ)) (((m - 1 : ℝ) / m - q / (m * Θ)) * n) fun p _ =>
          le_trans (mul_le_mul_of_nonneg_right
            (sub_le_sub_left (min_le_left _ _) _) hn0.le) (hdeg (φ p))
      simpa using this
    have h3 : (m * Θ : ℝ) * (((m - 1 : ℝ) / m - q / (m * Θ)) * n) =
        n * ((m - 1) * Θ) - q * n := by field_simp
    have h4 : ((D + m * Θ) * M : ℝ) ≤ n := by exact_mod_cast (by omega : (D + m * Θ) * M ≤ n)
    have h5 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have h6 : (n : ℝ) ≤ q * n := by nlinarith
    have h7 : (D * #E : ℝ) ≤ 3 * q * n := by linarith
    have h8 : 12 * q * (n : ℝ) ≤ D * η * n := mul_le_mul_of_nonneg_right hD hn0.le
    have h9 : (D * #E : ℝ) ≤ D * (η / 4 * n) := by linarith
    exact le_of_mul_le_mul_left h9 hD0
  -- each class spans few edges
  let A : Fin m → Finset (Fin n) := fun j => {v | v ∉ E ∧ c v = j}
  have hA : ∀ j, ∑ v ∈ A j, (#{x ∈ A j | G.Adj v x} : ℝ) ≤ η / (2 * m) * (n : ℝ) ^ 2 := by
    intro j
    by_contra hcon
    obtain ⟨P, Q, hP, hQ, hPc, hQc, hPQ⟩ := hn1 n (by omega) G (A j) (not_le.1 hcon)
    have hPQA : ∀ v ∈ P ∪ Q, v ∉ E ∧ c v = j := fun v hv =>
      (Finset.mem_filter.1 (Finset.union_subset hP hQ hv)).2
    let S : Fin m → Finset (Fin Θ) := fun j' => {s | ∀ v ∈ P ∪ Q, G.Adj v (φ (j', s))}
    have hS : ∀ j', j' ≠ j → q ≤ #(S j') := by
      intro j' hj'
      have h1 : (univ : Finset (Fin Θ)) ⊆
          S j' ∪ (P ∪ Q).biUnion fun v => ({s | ¬ G.Adj v (φ (j', s))} : Finset (Fin Θ)) := by
        intro s _
        by_cases h : ∀ v ∈ P ∪ Q, G.Adj v (φ (j', s))
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        · push Not at h
          obtain ⟨v, hv, h⟩ := h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
      have h2 : #((P ∪ Q).biUnion fun v => ({s | ¬ G.Adj v (φ (j', s))} : Finset (Fin Θ))) ≤
          2 * q * D := by
        refine Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ D fun v hv => ?_).trans ?_)
        · have h3 := hc v (hPQA v hv).1 j' (by rw [(hPQA v hv).2]; exact hj')
          have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin Θ)))
            (fun s => G.Adj v (φ (j', s)))
          rw [Finset.card_univ, Fintype.card_fin] at h4
          omega
        · rw [smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans ?_)
          omega
      have h5 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Fintype.card_fin] at h5
      omega
    have hSa : ∀ j', ∀ v ∈ P ∪ Q, ∀ y ∈ (S j').image fun s => φ (j', s), G.Adj v y := by
      intro j' v hv y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hs).2 v hv
    refine hfree' (equipartite_of_sets
      (Fin.cons P fun j' => if j' = j then Q else (S j').image fun s => φ (j', s)) ?_ ?_)
    · refine Fin.cases ?_ fun j' => ?_
      · rw [Fin.cons_zero, hPc]
      · rw [Fin.cons_succ]
        split_ifs with h
        · rw [hQc]
        · rw [Finset.card_image_of_injective _ fun a b h => by simpa using φ.injective h]
          exact hS j' h
    · refine Fin.cases ?_ fun j1 => ?_ <;> refine Fin.cases ?_ fun j2 => ?_
      · intro h; exact (h rfl).elim
      · intro _ x hx y hy
        rw [Fin.cons_zero] at hx
        rw [Fin.cons_succ] at hy
        split_ifs at hy with h
        · exact hPQ x hx y hy
        · exact hSa _ _ (Finset.mem_union_left _ hx) _ hy
      · intro _ x hx y hy
        rw [Fin.cons_zero] at hy
        rw [Fin.cons_succ] at hx
        split_ifs at hx with h
        · exact (hPQ y hy x hx).symm
        · exact (hSa _ _ (Finset.mem_union_left _ hy) _ hx).symm
      · intro h x hx y hy
        have h' : j1 ≠ j2 := fun e => h (congrArg Fin.succ e)
        rw [Fin.cons_succ] at hx hy
        split_ifs at hx hy with h1 h2 h2
        · exact (h' (h1.trans h2.symm)).elim
        · exact hSa _ _ (Finset.mem_union_right _ hx) _ hy
        · exact (hSa _ _ (Finset.mem_union_right _ hy) _ hx).symm
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hy
          exact hφa _ _ h'
  -- the sum over all vertices
  refine ⟨c, ?_⟩
  have hle : ∀ S : Finset (Fin n), (#S : ℝ) ≤ n := fun S => by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : ∀ v, (#(nb G c (c v) v) : ℝ) ≤ (if v ∈ E then (n : ℝ) else 0) + #E +
      ∑ j, (if v ∈ A j then (#{x ∈ A j | G.Adj v x} : ℝ) else 0) := by
    intro v
    by_cases hv : v ∈ E
    · have h2 : 0 ≤ ∑ j, (if v ∈ A j then (#{x ∈ A j | G.Adj v x} : ℝ) else 0) :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      have h3 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
      simp only [hv, ite_true]
      linarith [hle (nb G c (c v) v)]
    · have h2 : (if v ∈ A (c v) then (#{x ∈ A (c v) | G.Adj v x} : ℝ) else 0) ≤
          ∑ j, (if v ∈ A j then (#{x ∈ A j | G.Adj v x} : ℝ) else 0) :=
        Finset.single_le_sum (f := fun j => if v ∈ A j then (#{x ∈ A j | G.Adj v x} : ℝ) else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ (c v))
      have h3 : v ∈ A (c v) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, rfl⟩
      rw [ite_eq_left h3] at h2
      have h4 : nb G c (c v) v ⊆ E ∪ {x ∈ A (c v) | G.Adj v x} := by
        intro x hx
        simp only [nb, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxE : x ∈ E
        · exact Or.inl hxE
        · exact Or.inr ⟨⟨hxE, hx.1⟩, hx.2⟩
      have h5 : (#(nb G c (c v) v) : ℝ) ≤ #E + #{x ∈ A (c v) | G.Adj v x} := by
        exact_mod_cast (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
      simp only [hv, ite_false]
      linarith
  refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := univ) (t := univ)]
  have h2 : ∑ v : Fin n, (if v ∈ E then (n : ℝ) else 0) = #E * n := by simp
  have h3 : ∑ _v : Fin n, (#E : ℝ) = n * #E := by simp
  have h4 : ∑ j, ∑ v : Fin n, (if v ∈ A j then (#{x ∈ A j | G.Adj v x} : ℝ) else 0) ≤
      m * (η / (2 * m) * (n : ℝ) ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (η / (2 * m) * (n : ℝ) ^ 2) fun j _ => ?_).trans (by simp)
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hA j
  have h5 : (m : ℝ) * (η / (2 * m) * (n : ℝ) ^ 2) = η / 2 * (n : ℝ) ^ 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_right hEn hn0.le
  rw [h2, h3]
  nlinarith

end BlowupThresholdAccumulationPoints
