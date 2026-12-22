import Conjectures.TutteGrowth.Seq.Interior
import Conjectures.TutteGrowth.Seq.Pins
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Few short cycles

A vertex that is not good is close to a short cycle.  In a regular graph with `o(n)` short cycles all
but `o(n)` vertices are therefore good.
-/

namespace TutteGrowth

open Finset Filter Topology

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {E F : Finset (Sym2 V)} {v x y : V} {d L n : ℕ}

/-- The edge sets of the cycles of length at most `L`. -/
def shortCycles (G : SimpleGraph V) (L : ℕ) : Set (Set (Sym2 V)) :=
  {C | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ L ∧ C = {e | e ∈ p.edges}}

omit [Fintype V] [DecidableEq V] in
theorem Near.exists_walk (h : Near F n x y) :
    ∃ p : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Walk x y, p.length ≤ n := by
  induction h with
  | refl n x => exact ⟨.nil, Nat.zero_le _⟩
  | @step n x y z _ he ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases hyz : y = z
    · subst hyz
      exact ⟨p, hp.trans (Nat.le_succ n)⟩
    · refine ⟨p.concat ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hyz⟩), ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      omega

open scoped Classical in
/-- An edge whose ends stay close after its removal lies on a short cycle. -/
theorem exists_shortCycle (G : SimpleGraph V) (he : s(x, y) ∈ G.edgeFinset)
    (h : Near (G.edgeFinset.erase s(x, y)) L x y) :
    ∃ C ∈ shortCycles G (L + 1), s(x, y) ∈ C ∧ C.ncard ≤ L + 1 := by
  obtain ⟨p, hp⟩ := h.exists_walk
  have hle : SimpleGraph.fromEdgeSet ((G.edgeFinset.erase s(x, y) : Finset (Sym2 V)) :
      Set (Sym2 V)) ≤ G := fun a b hab =>
    SimpleGraph.mem_edgeFinset.1 (Finset.mem_of_mem_erase ((SimpleGraph.fromEdgeSet_adj _).1 hab).1)
  have hadj : G.Adj y x := (SimpleGraph.mem_edgeFinset.1 he).symm
  let q := (p.bypass.mapLe hle).cons hadj
  have hq : q.length ≤ L + 1 := by
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe]
    exact Nat.succ_le_succ (p.length_bypass_le_length.trans hp)
  refine ⟨{e | e ∈ q.edges}, ⟨y, q, ?_, hq, rfl⟩, ?_, ?_⟩
  · refine (SimpleGraph.Walk.cons_isCycle_iff _ _).2 ⟨p.bypass_isPath.mapLe hle, fun h => ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h
    have h₁ := SimpleGraph.Walk.edges_subset_edgeSet _ h
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h₁
    have h₂ := h₁.1
    rw [Sym2.eq_swap (a := y) (b := x)] at h₂
    exact Finset.notMem_erase s(x, y) _ h₂
  · simp only [q, SimpleGraph.Walk.edges_cons, Set.mem_ofPred_eq, List.mem_cons]
    exact .inl Sym2.eq_swap
  · have : ({e | e ∈ q.edges} : Set (Sym2 V)) = (q.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [this, Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans (q.length_edges.trans_le hq)

open scoped Classical in
/-- The number of vertices that are not good. -/
theorem ncard_not_good_le (G : SimpleGraph V) (hdeg : ∀ x, deg G.edgeFinset x = d) (L : ℕ) :
    {v | ¬ Good G.edgeFinset L v}.ncard ≤
      (shortCycles G (L + 1)).ncard * ((L + 1) * (2 * (d + 1) ^ L)) := by
  let S : Finset (Set (Sym2 V)) :=
    (Set.toFinite (shortCycles G (L + 1))).toFinset.filter fun C => C.ncard ≤ L + 1
  have hS : S.card ≤ (shortCycles G (L + 1)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact Finset.card_filter_le _ _
  let N : Sym2 V → Finset V := fun e => (univ.filter (· ∈ e)).biUnion (ball G.edgeFinset L)
  have hN : ∀ e, (N e).card ≤ 2 * (d + 1) ^ L := fun e => by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_ball_le hdeg L x).trans
      (Nat.mul_le_mul_right _ ?_)
    induction e with
    | h a b =>
      have : (univ.filter (· ∈ s(a, b))) = {a, b} := by ext z; simp
      rw [this]
      exact Finset.card_le_two
  have hsub : {v | ¬ Good G.edgeFinset L v} ⊆
      ((S.biUnion fun C => (Set.toFinite C).toFinset.biUnion N : Finset V) : Set V) := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Good, not_forall, not_not] at hv
    obtain ⟨x, y, he, hvx, hxy⟩ := hv
    obtain ⟨C, hC, hxC, hcard⟩ := exists_shortCycle G he hxy
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2
      ⟨(Set.Finite.mem_toFinset _).2 hC, hcard⟩, Finset.mem_biUnion.2
        ⟨s(x, y), (Set.Finite.mem_toFinset _).2 hxC, Finset.mem_biUnion.2 ⟨x, ?_, ?_⟩⟩⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
    · exact mem_ball.2 hvx.symm
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ ((L + 1) * (2 * (d + 1) ^ L)) fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ hS)
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => hN e).trans (Nat.mul_le_mul_right _ ?_)
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite C)]
  exact (Finset.mem_filter.1 hC).2

open scoped Classical in
theorem deg_eq_degree (G : SimpleGraph V) (x : V) : deg G.edgeFinset x = G.degree x := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter, deg]

/-! ### Sequences of graphs -/

/-- A sequence of `d`-regular simple graphs whose orders tend to infinity, with `o(n)` cycles of length
at most `L` for every fixed `L`. -/
structure RegularSeq (d : ℕ) where
  V : ℕ → Type u
  fin : ∀ n, Fintype (V n)
  G : ∀ n, SimpleGraph (V n)
  regular : ∀ n v, ((G n).neighborSet v).ncard = d
  card : Tendsto (fun n => Fintype.card (V n)) atTop atTop
  cycles : ∀ L, Tendsto (fun n => ((shortCycles (G n) L).ncard : ℝ) / Fintype.card (V n)) atTop (𝓝 0)

attribute [instance] RegularSeq.fin

namespace RegularSeq

variable (S : RegularSeq.{u} d)

open scoped Classical in
theorem deg_eq (n : ℕ) (x : S.V n) : deg (S.G n).edgeFinset x = d := by
  rw [deg_eq_degree]
  refine Eq.trans ?_ (S.regular n x)
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborSet_eq_degree, Set.toFinset_card]

open scoped Classical in
/-- The sequence with one pin in each component. -/
noncomputable def toGSeq : GSeq.{u} d where
  V := S.V
  fin := S.fin
  dec := fun _ => Classical.decEq _
  E := fun n => (S.G n).edgeFinset
  P := fun n => (exists_pins (S.G n).edgeFinset).choose
  loopless := fun n x h => (S.G n).loopless.irrefl x (SimpleGraph.mem_edgeFinset.1 h)
  reg := fun n x => S.deg_eq n x
  pinned := fun n => (exists_pins (S.G n).edgeFinset).choose_spec.1
  one := fun n => (exists_pins (S.G n).edgeFinset).choose_spec.2
  card := tendsto_natCast_atTop_atTop.comp S.card
  good := fun L => by
    have h := (S.cycles (L + 1)).mul_const (((L + 1) * (2 * (d + 1) ^ L) : ℕ) : ℝ)
    rw [zero_mul] at h
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast ncard_not_good_le (S.G n) (S.deg_eq n) L

end RegularSeq

end TutteGrowth
