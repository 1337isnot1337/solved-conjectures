import Conjectures.LinearChordFraction.Cycles
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Large minimum degree need not force a positive fraction of chords

Formalization of the written disproof in `results/linear-chord-fraction/PROOF.md`.

For every `d ≥ 1`, every `ε > 0` and every girth bound `g` there are arbitrarily large finite
simple bipartite graphs of minimum degree at least `d` and girth greater than `g` in which every
cycle of length `ℓ` has fewer than `ε ℓ` chords.

The proof follows PROOF.md: the matching lemma (`matching_lemma`, Section 1), the deterministic
estimate (`claim`, Section 2), the construction by induction on `r` (`ind_all`, Section 3) and the
final pruning and chord count (Section 4, below).
-/

namespace LinearChordFraction

open Finset
open scoped Classical

/-- **Main theorem** (negative answer to the constant-fraction question of Draganić and Girão).
For every `d ≥ 1`, `ε > 0`, girth bound `g` and order bound `N` there is a finite simple bipartite
graph with at least `N` vertices, minimum degree at least `d`, girth greater than `g`, in which
every cycle `c` has fewer than `ε * c.length` chords. -/
theorem linear_chord_fraction (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (g N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      N ≤ Fintype.card V ∧ G.IsBipartite ∧ (∀ v, d ≤ G.degree v) ∧
      (∀ (u : V) (c : G.Walk u u), c.IsCycle → g < c.length) ∧
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → ((chords G c).card : ℝ) < ε * c.length := by
  set τ : ℝ := min (ε / 2) (1 / ((g : ℝ) + 1)) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτε : τ ≤ ε / 2 := min_le_left _ _
  have hτg : τ * ((g : ℝ) + 1) ≤ 1 := by
    have := min_le_right (ε / 2) (1 / ((g : ℝ) + 1))
    calc τ * ((g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) * ((g : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by field_simp
  have hr : 2 * d - 1 + 1 = 2 * d := by omega
  obtain ⟨Δ, γ, hγ, M0, hM⟩ := ind_all (2 * d - 1) 2 τ τ (by norm_num) hτ hτ
  set C := Cc (2 * d - 1) with hC
  have hC0 : 0 ≤ C := Cc_nonneg _
  set M := max M0 (max (N * N) ⌈((g : ℝ) + 2 * C / ε) / γ⌉₊) with hMdef
  obtain ⟨A, B, G', -, hdAB, hBc, hRA, -, -, hGe, hdeg, -, hLS, hPP⟩ := hM M (le_max_left _ _) 0
  rw [hr] at hdeg
  have hγM : (g : ℝ) + 2 * C / ε ≤ γ * M := by
    have h1 : ⌈((g : ℝ) + 2 * C / ε) / γ⌉₊ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : ((g : ℝ) + 2 * C / ε) / γ ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_le_iff₀ hγ] at h2
    linarith
  -- the graph has many edges
  have hcr : cr G' B A = 2 * d * M := by
    have hdg : ∀ b ∈ B, dg G' A b = 2 * d := fun b hb => hdeg b hb
    rw [cr_eq_sum]
    calc ∑ v ∈ B, dg G' A v = ∑ _v ∈ B, 2 * d := Finset.sum_congr rfl hdg
      _ = 2 * d * M := by rw [Finset.sum_const, smul_eq_mul, hBc, mul_comm]
  have hepAB : 4 * d * M ≤ ep G' (A ∪ B) := by
    rw [ep_union G' hdAB, cr_symm, hcr]
    have : 4 * d * M = 2 * (2 * d * M) := by ring
    omega
  obtain ⟨U, hUsub, hUdeg, hUep⟩ := prune G' d _ (A ∪ B) rfl
  have hAB : (A ∪ B).card = A.card + M := by rw [Finset.card_union_of_disjoint hdAB, hBc]
  have hUM : M ≤ ep G' U := by
    rw [hAB] at hUep
    have h1 : 2 * d * (A.card + M) ≤ 3 * d * M := by nlinarith
    nlinarith
  have hUN : N ≤ U.card := by
    have h1 := ep_le_sq G' U
    have h2 : N * N ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    by_contra h
    push Not at h
    have := Nat.mul_lt_mul'' h h
    omega
  set Gf : SimpleGraph {x // x ∈ U} := G'.comap (fun x => x.1) with hGf
  have hGfadj : ∀ a b : {x // x ∈ U}, Gf.Adj a b ↔ G'.Adj a.1 b.1 := fun a b => Iff.rfl
  -- analysis of a single cycle
  have key : ∀ (u : {x // x ∈ U}) (c : Gf.Walk u u), c.IsCycle →
      g < c.length ∧ ((chords Gf c).card : ℝ) < ε * c.length := by
    intro u c hc
    cases c with
    | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
    | @cons _ v _ h p =>
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff p h).mp hc).1
      have hsupp : p.support = v :: p.support.tail := by cases p <;> simp
      set l := p.support.map Subtype.val with hl
      have hlnd : l.Nodup := hp.support_nodup.map Subtype.val_injective
      have hlch : l.IsChain G'.Adj := (List.isChain_map _).mpr p.isChain_adj_support
      have hl' : l = v.1 :: p.support.tail.map Subtype.val := by
        rw [hl, hsupp]; rfl
      obtain ⟨F, hF, hepF, -⟩ := path_forest G' (p.support.tail.map Subtype.val) v.1
        (hl' ▸ hlnd) (hl' ▸ hlch)
      rw [← hl'] at hF hepF
      set W := l.toFinset with hW
      have hlen : (p.support.tail.map Subtype.val).length = p.length := by
        rw [List.length_map, List.length_tail, SimpleGraph.Walk.length_support]; rfl
      rw [hlen] at hepF
      have hWc : W.card = p.length + 1 := by
        rw [hW, List.toFinset_card_of_nodup hlnd, hl, List.length_map,
          SimpleGraph.Walk.length_support]
      have hclen : (SimpleGraph.Walk.cons h p).length = p.length + 1 := rfl
      rw [hclen]
      set ℓ := p.length + 1 with hℓ
      -- edges inside the cycle
      set Wv := (SimpleGraph.Walk.cons h p).support.toFinset with hWv
      have hcount := chords_count Gf (SimpleGraph.Walk.cons h p) hc
      have hpairs := card_pairs Gf Wv
      have hmemW : ∀ x : {x // x ∈ U}, x ∈ Wv → x.1 ∈ W := by
        intro x hx
        simp only [hWv, List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        simp only [hW, List.mem_toFinset, hl, List.mem_map]
        rcases hx with rfl | hx
        · exact ⟨_, p.end_mem_support, rfl⟩
        · exact ⟨x, hx, rfl⟩
      have hPv : ((Wv ×ˢ Wv).filter (fun q => Gf.Adj q.1 q.2)).card ≤ ep G' W := by
        unfold ep
        apply Finset.card_le_card_of_injOn (fun q => (q.1.1, q.2.1))
        · intro q hq
          simp only [Finset.coe_filter, Finset.mem_product] at hq
          simp only [Finset.coe_filter, Finset.mem_product]
          exact ⟨⟨hmemW _ hq.1.1, hmemW _ hq.1.2⟩, hq.2⟩
        · intro q1 _ q2 _ he
          simp only [Prod.mk.injEq] at he
          exact Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)
      have hep : 2 * ((chords Gf (SimpleGraph.Walk.cons h p)).card + ℓ) ≤ ep G' W := by
        have : (Gf.edgeFinset.filter (fun e => ∀ v ∈ e,
            v ∈ (SimpleGraph.Walk.cons h p).support.toFinset)).card =
            (Gf.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ Wv)).card := rfl
        omega
      set ch := (chords Gf (SimpleGraph.Walk.cons h p)).card with hch
      have hepr : 2 * ((ch : ℝ) + ℓ) ≤ ep G' W := by exact_mod_cast hep
      have hℓr : (ℓ : ℝ) = W.card := by rw [hWc]
      have hWne : W.Nonempty := by
        rw [← Finset.card_pos, hWc]; omega
      have hch0 : (0 : ℝ) ≤ ch := Nat.cast_nonneg _
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      by_cases hsmall : (ℓ : ℝ) ≤ γ * M
      · have h1 := hLS W hWne (hℓr ▸ hsmall)
        rw [← hℓr] at h1
        have h2 : (ch : ℝ) ≤ τ * ℓ - 1 := by nlinarith
        refine ⟨?_, ?_⟩
        · have h3 : (1 : ℝ) ≤ τ * ℓ := by linarith
          have h4 : τ * ((g : ℝ) + 1) ≤ τ * ℓ := le_trans hτg h3
          have h5 : (g : ℝ) + 1 ≤ ℓ := le_of_mul_le_mul_left h4 hτ
          have : g + 1 ≤ ℓ := by exact_mod_cast h5
          omega
        · nlinarith
      · push Not at hsmall
        have h1 := hPP W F hF
        rw [← hℓr] at h1
        have hepFr : (2 * p.length : ℝ) ≤ ep F W := by exact_mod_cast hepF
        have hℓp : (ℓ : ℝ) = p.length + 1 := by rw [hℓ]; push_cast; ring
        have h2 : C * (2 * ℓ - ep F W) ≤ C * 2 := mul_le_mul_of_nonneg_left (by linarith) hC0
        have h3 : (ch : ℝ) ≤ τ * ℓ + C := by nlinarith
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        have h4 : 2 * C / ε < ℓ := by linarith
        have h5 : 2 * C < ε * ℓ := by rw [div_lt_iff₀ hε] at h4; linarith
        refine ⟨?_, ?_⟩
        · have : (g : ℝ) < ℓ := by
            have : 0 ≤ 2 * C / ε := by positivity
            linarith
          exact_mod_cast this
        · nlinarith
  refine ⟨{x // x ∈ U}, inferInstance, inferInstance, Gf, Classical.decRel _, ?_, ?_, ?_,
    fun u c hc => (key u c hc).1, fun u c hc => (key u c hc).2⟩
  · rw [Fintype.card_coe]; exact hUN
  · -- bipartite: colour by membership in `A`
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 ∈ A then (0 : Fin 2) else 1) ?_⟩
    intro v w hvw
    have hvw' : G'.Adj v.1 w.1 := hvw
    rcases hGe _ _ hvw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : w.1 ∉ A := fun h => Finset.disjoint_left.mp hdAB h h2
      simp [h1, this]
    · have : v.1 ∉ A := fun h => Finset.disjoint_left.mp hdAB h h1
      simp [h2, this]
  · -- minimum degree
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have e : (Gf.neighborFinset v).map (Function.Embedding.subtype _) =
        U.filter (G'.Adj v.1) := by
      ext x
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply,
        Finset.mem_filter]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hx, hadj⟩
        exact ⟨⟨x, hx⟩, hadj, rfl⟩
    have := hUdeg v.1 v.2
    unfold dg at this
    rw [← e, Finset.card_map] at this
    exact this

end LinearChordFraction

#print axioms LinearChordFraction.linear_chord_fraction
