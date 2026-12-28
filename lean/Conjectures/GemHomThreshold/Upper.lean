import Conjectures.GemHomThreshold.Basic
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Large gem-free graphs with minimum degree above `2n/5` are 4-colourable

The counting lemmas for Steps 1 to 4 of the upper bound in the written proof, and the 4-colouring at
its end. The steps themselves are carried out in `GemHomThreshold.Colour`. A partition of the
vertex set into two parts is given by a function `c : V → Bool`.
-/

namespace GemHomThreshold

open Finset

section Upper

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Edges inside a neighbourhood -/

/-- The edges of `G` inside the neighbourhood of `v`. -/
def nbrEdges (v : V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ x ∈ e, G.Adj v x

/-- By Lemma 1, a neighbourhood in a gem-free graph spans at most `n` edges. -/
theorem card_nbrEdges (hG : gem.Free G) (v : V) : (nbrEdges G v).card ≤ Fintype.card V := by
  classical
  let K := G.induce (G.neighborSet v)
  have h1 : K.edgeFinset.card ≤ Fintype.card (G.neighborSet v) :=
    lemma_one_edges ((gem_free_iff_neighborSet G).1 hG v)
  have h2 : nbrEdges G v ⊆ K.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.ind with | _ a b
    simp only [nbrEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
    refine mem_image.2 ⟨s(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact he.1
  exact ((card_le_card h2).trans card_image_le).trans (h1.trans (Fintype.card_subtype_le _))

/-- There are at most `n` edges between two disjoint sets of neighbours of `v`. -/
theorem cross_edges (hG : gem.Free G) (v : V) {S T : Finset V} (hST : Disjoint S T)
    (hS : ∀ u ∈ S, G.Adj v u) (hT : ∀ u ∈ T, G.Adj v u) :
    ∑ u ∈ S, (T.filter (G.Adj u)).card ≤ Fintype.card V := by
  refine le_trans ?_ (card_nbrEdges G hG v)
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · rintro ⟨u, t⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at h
    simp only [nbrEdges, mem_coe, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    exact ⟨h.2.2, hS _ h.1, hT _ h.2.1⟩
  · rintro ⟨u, t⟩ h ⟨u', t'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at h h'
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, -⟩
    · simp only at h1 h2
      rw [h1, h2]
    · simp only at h1
      exact absurd (h1 ▸ h'.2.1) (disjoint_left.1 hST h.1)

/-- A gem-free graph has at most `n²` triangles. -/
theorem card_triangles (hG : gem.Free G) :
    (G.cliqueFinset 3).card ≤ Fintype.card V ^ 2 := by
  have h : G.cliqueFinset 3 ⊆
      univ.biUnion fun v => (nbrEdges G v).image fun e => insert v e.toFinset := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht
    refine mem_biUnion.2 ⟨a, mem_univ _, mem_image.2 ⟨s(b, c), ?_, ?_⟩⟩
    · simp only [nbrEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hbc, hab, hac⟩
    · ext x; simp
  calc _ ≤ _ := card_le_card h
    _ ≤ univ.card * Fintype.card V :=
        card_biUnion_le_card_mul _ _ _ fun v _ => card_image_le.trans (card_nbrEdges G hG v)
    _ = _ := by rw [card_univ, sq]

/-! ## Partitions into two parts -/

variable (c : V → Bool)

/-- The neighbours of `v` in its own part. -/
def same (v : V) : Finset V := univ.filter fun u => G.Adj v u ∧ c u = c v

/-- The neighbours of `v` in the other part. -/
def other (v : V) : Finset V := univ.filter fun u => G.Adj v u ∧ c u ≠ c v

/-- Twice the number of edges inside the parts. -/
def mono : ℕ := ∑ v, (same G c v).card

omit [DecidableEq V] in
theorem same_add_other (v : V) : (same G c v).card + (other G c v).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_add_card_filter_not
    (s := G.neighborFinset v) (fun u => c u = c v)]
  congr 2 <;> ext u <;> simp [same, other]

theorem mono_update (v : V) :
    mono G (Function.update c v (!c v)) + 2 * (same G c v).card =
      mono G c + 2 * (other G c v).card := by
  have key : ∀ x, (same G (Function.update c v (!c v)) x).card +
      ((if G.Adj v x ∧ c x = c v then 1 else 0) + if x = v then (same G c v).card else 0) =
      (same G c x).card +
      ((if G.Adj v x ∧ c x ≠ c v then 1 else 0) + if x = v then (other G c v).card else 0) := by
    intro x
    by_cases hx : x = v
    · subst hx
      have : same G (Function.update c x (!c x)) x = other G c x := by
        ext u
        simp only [same, other, mem_filter, mem_univ, true_and, Function.update_self]
        refine and_congr_right fun hu => ?_
        rw [Function.update_of_ne hu.ne', ← Bool.eq_not]
      simp [this, add_comm]
    · have e1 : ∀ p : Prop, [Decidable p] →
          (if p then 1 else 0) = ∑ u, if u = v ∧ p then 1 else 0 := by
        intro p _
        by_cases hp : p <;> simp [hp]
      simp only [ite_eq_right hx, add_zero, same, card_filter]
      rw [e1 (G.Adj v x ∧ c x = c v), e1 (G.Adj v x ∧ c x ≠ c v), ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [Function.update_of_ne hx]
      by_cases hu : u = v
      · subst hu
        rw [Function.update_self]
        have hs := G.adj_comm x u
        by_cases h1 : G.Adj u x <;> cases h2 : c u <;> cases h3 : c x <;> simp [h1, hs]
      · simp [hu]
  have h1 : ∑ x, (if G.Adj v x ∧ c x = c v then 1 else 0) = (same G c v).card := by
    simp only [same, card_filter]
  have h2 : ∑ x, (if G.Adj v x ∧ c x ≠ c v then 1 else 0) = (other G c v).card := by
    simp only [other, card_filter]
  have h := sum_congr (rfl : (univ : Finset V) = univ) fun x _ => key x
  simp only [sum_add_distrib, h1, h2, sum_ite_eq', mem_univ, ite_true] at h
  unfold mono
  omega

/-- In a partition with the fewest edges inside the parts, every vertex has at least as many
neighbours in the other part as in its own. -/
theorem same_le_other (hc : ∀ c', mono G c ≤ mono G c') (v : V) :
    (same G c v).card ≤ (other G c v).card := by
  have := mono_update G c v
  have := hc (Function.update c v (!c v))
  omega

/-- The part `b`. -/
def part (b : Bool) : Finset V := univ.filter fun v => c v = b

omit [DecidableEq V] in
theorem card_part (b : Bool) : (part c b).card + (part c (!b)).card = Fintype.card V := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun v => c v = b)]
  congr 2
  ext v
  simp [part, Bool.eq_not]

omit [DecidableEq V] in
theorem other_subset (v : V) : other G c v ⊆ part c (!c v) := fun u hu => by
  simp only [other, part, mem_filter, mem_univ, true_and] at hu ⊢
  exact Bool.eq_not.2 hu.2

omit [DecidableEq V] in
/-- Some vertex of a non-empty part has at most the average number of neighbours in this part. -/
theorem exists_same_le (b : Bool) (hb : (part c b).Nonempty) :
    ∃ v ∈ part c b, (part c b).card * (same G c v).card ≤ mono G c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (part c b) (fun v => (same G c v).card) hb
  refine ⟨v, hv, ?_⟩
  rw [← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ hmin).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)

/-- The count in Step 3: if `S` and `T` are sets of neighbours of `v` in the parts `b` and `!b`,
the degree sum over `S` is bounded by the edges inside the parts, at most `n` edges between `S` and
`T`, and all pairs of `S` and the rest of the part `!b`. -/
theorem step_three_count (hG : gem.Free G) (v : V) {b : Bool} {S T : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u ∧ c u = b) (hT : ∀ u ∈ T, G.Adj v u ∧ c u = !b) {D : ℕ}
    (hD : ∀ u, D ≤ G.degree u) :
    S.card * D + S.card * T.card ≤ mono G c + Fintype.card V + S.card * (part c (!b)).card := by
  have hdis : Disjoint S T := disjoint_left.2 fun u h1 h2 => by
    have := (hS u h1).2.symm.trans (hT u h2).2
    simp at this
  have h1 := cross_edges G hG v hdis (fun u h => (hS u h).1) fun u h => (hT u h).1
  have h2 : ∑ u ∈ S, (same G c u).card ≤ mono G c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have h3 : ∀ u ∈ S, D + T.card ≤
      (same G c u).card + (T.filter (G.Adj u)).card + (part c (!b)).card := by
    intro u hu
    have hsub : other G c u ∪ T ⊆ part c (!b) := by
      refine union_subset ((hS u hu).2 ▸ other_subset G c u) fun t ht => ?_
      simpa [part] using (hT t ht).2
    have hint : other G c u ∩ T ⊆ T.filter (G.Adj u) := fun t ht => by
      rw [mem_inter] at ht
      exact mem_filter.2 ⟨ht.2, (mem_filter.1 ht.1).2.1⟩
    have := card_union_add_card_inter (other G c u) T
    have := card_le_card hsub
    have := card_le_card hint
    have := same_add_other G c u
    have := hD u
    omega
  have h4 := sum_le_sum h3
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h4
  omega

omit [DecidableEq V] in
/-- If every vertex has at most one neighbour in its own part, the graph is 4-colourable. -/
theorem colorable_four (h : ∀ v, (same G c v).card ≤ 1) : G.Colorable 4 := by
  let e := Fintype.equivFin V
  let d : V → Bool := fun v => decide (∃ u ∈ same G c v, e v < e u)
  have hd : ∀ u v, u ∈ same G c v → d v = decide (e v < e u) := by
    intro u v hu
    have : ∀ x ∈ same G c v, x = u := fun x hx => card_le_one.1 (h v) x hx u hu
    simp only [d, decide_eq_decide]
    exact ⟨fun ⟨x, hx, hlt⟩ => this x hx ▸ hlt, fun hlt => ⟨u, hu, hlt⟩⟩
  have col : G.Coloring (Bool × Bool) := SimpleGraph.Coloring.mk (fun v => (c v, d v)) (by
    intro v w hvw heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [hd w v (by simp [same, hvw, h1]), hd v w (by simp [same, hvw.symm, h1]),
      decide_eq_decide] at h2
    have : e v ≠ e w := fun h => hvw.ne (e.injective h)
    omega)
  simpa using col.colorable

end Upper

end GemHomThreshold
