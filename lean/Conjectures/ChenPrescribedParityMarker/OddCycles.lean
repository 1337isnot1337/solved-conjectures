import Conjectures.ChenPrescribedParityMarker.Cycles
import Conjectures.ChenPrescribedParityMarker.Signed
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Odd cycles as even demands

For every edge `uv` of a graph `H` attach two private leaves at `u` and `v` and ask for an even path
between them.  The sets that meet all eligible paths correspond to the sets that meet all odd cycles
of `H`.
-/

namespace ChenPrescribedParityMarker

open SimpleGraph

variable {V : Type}

/-- `S` meets all odd cycles of `H`. -/
def MeetsOddCycles (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (u : V) (c : H.Walk u u), c.IsCycle → Odd c.length → ∃ v ∈ S, v ∈ c.support

/-- The two ends of every edge. -/
noncomputable def edgeEnds (H : SimpleGraph V) (s : H.edgeSet × Bool) : V :=
  if s.2 then s.1.1.out.2 else s.1.1.out.1

/-- The graph `H` with two private leaves for every edge, attached at the ends of the edge by paths
of length two. -/
noncomputable def OddGraph (H : SimpleGraph V) : SimpleGraph (GV V H.edgeSet) :=
  gadget H (fun _ => true) (edgeEnds H)

lemma edgeEnds_eq (H : SimpleGraph V) (e : H.edgeSet) :
    s(edgeEnds H (e, false), edgeEnds H (e, true)) = e.1 := Quot.out_eq e.1

lemma bitSum_true {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    bitSum (fun _ => true) p = true ↔ Odd p.length := by
  induction p with
  | nil => simp [bitSum]
  | cons h p ih =>
    rw [Walk.length_cons, Nat.odd_add_one, ← ih]
    simp [bitSum]

lemma path_of_edge {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (h : s(a, b) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at h
  | @cons _ c _ h' q =>
    obtain ⟨hq, ha⟩ := (Walk.cons_isPath_iff h' q).mp hp
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · have := Sym2.congr_right.mp h
      subst this
      rw [(Walk.isPath_iff_nil.mp hq).eq_nil]; rfl
    · exact absurd (q.fst_mem_support_of_mem_edges h) ha

/-- An eligible path gives an odd cycle on its vertices in `H`. -/
lemma cycle_of_eligible {H : SimpleGraph V} {e : H.edgeSet}
    {P : (OddGraph H).Walk (leafPairs V H.edgeSet (e, false)) (leafPairs V H.edgeSet (e, true))}
    (hP : Eligible (OddGraph H) (leafPairs V H.edgeSet) (fun _ => true) e P) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ Odd c.length ∧ ∀ v ∈ c.support, .old v ∈ P.support := by
  obtain ⟨p, p1, p2, p3⟩ := project_leaves (by simp) P hP.1
  have he : Even P.length := hP.2.mpr rfl
  have hp : Even p.length := by
    rw [← Nat.not_odd_iff_even, ← bitSum_true, ← p2, Nat.not_odd_iff_even]; exact he
  have hadj : H.Adj (edgeEnds H (e, true)) (edgeEnds H (e, false)) := by
    have h1 := e.2
    rw [← edgeEnds_eq H e] at h1
    exact (H.mem_edgeSet.mp h1).symm
  refine ⟨_, .cons hadj p, (Walk.cons_isCycle_iff p hadj).mpr ⟨p1, fun h => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [Sym2.eq_swap] at h
    rw [path_of_edge p p1 h] at hp
    exact absurd hp (by decide)
  · rw [Walk.length_cons]; exact hp.add_one
  · rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact p3 _ p.end_mem_support
    · exact p3 _ hv

/-- Every odd cycle comes from an eligible path that has no other old vertices. -/
lemma eligible_of_cycle {H : SimpleGraph V} {u : V} (c : H.Walk u u) (hc : c.IsCycle)
    (ho : Odd c.length) : ∃ (e : H.edgeSet)
      (P : (OddGraph H).Walk (leafPairs V H.edgeSet (e, false)) (leafPairs V H.edgeSet (e, true))),
      Eligible (OddGraph H) (leafPairs V H.edgeSet) (fun _ => true) e P ∧
      (∀ v, .old v ∈ P.support → v ∈ c.support) ∧ (∀ e, .sub e ∈ P.support → e ∈ c.edges) ∧
      (∀ s, .inner s ∈ P.support → edgeEnds H s ∈ c.support) ∧
      ∀ s, .leaf s ∈ P.support → edgeEnds H s ∈ c.support := by
  cases c with
  | nil => simp at hc
  | @cons _ w _ h q =>
    obtain ⟨c, hcdef⟩ : ∃ c, c = Walk.cons h q := ⟨_, rfl⟩
    rw [← hcdef] at hc ho ⊢
    let e : H.edgeSet := ⟨s(u, w), h⟩
    have he : s(edgeEnds H (e, false), edgeEnds H (e, true)) ∈ c.edges := by
      rw [edgeEnds_eq, hcdef]; simp [e]
    obtain ⟨p, p1, p2, p3, p4⟩ := open_cycle c hc he
    obtain ⟨P, q1, q2, q3, q4, q5, q6⟩ := lift_leaves (bit := fun _ => true) (T := edgeEnds H)
      (by simp) p p1
    have h1 : Even P.length ↔ true = true := by
      rw [← Nat.not_odd_iff_even, q2, bitSum_true]
      rw [← p2, Nat.odd_add_one] at ho
      simpa using ho
    refine ⟨e, P, ⟨q1, h1⟩, fun v hv => (p3 v).mp (q3 v hv), fun e' he' => ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · exact p4.mem_iff.mpr (List.mem_cons_of_mem _ (q4 e' he'))
    · rcases q5 s hs with rfl | rfl
      · exact (p3 _).mp p.start_mem_support
      · exact (p3 _).mp p.end_mem_support
    · rcases q6 s hs with rfl | rfl
      · exact (p3 _).mp p.start_mem_support
      · exact (p3 _).mp p.end_mem_support

/-- The minimum size of a set that meets all eligible paths is the minimum size of a set that meets
all odd cycles of `H`. -/
theorem covers_iff_meets_odd_cycles (H : SimpleGraph V) (k : ℕ) :
    (∃ S, S.card ≤ k ∧ Covers (OddGraph H) (leafPairs V H.edgeSet) (fun _ => true) S) ↔
      ∃ S, S.card ≤ k ∧ MeetsOddCycles H S := by
  classical
  constructor
  · rintro ⟨S, hS, hh⟩
    let π : GV V H.edgeSet → V := fun x => match x with
      | .old v => v
      | .sub e => e.out.1
      | .inner s => edgeEnds H s
      | .leaf s => edgeEnds H s
    refine ⟨S.image π, Finset.card_image_le.trans hS, fun u c hc ho => ?_⟩
    obtain ⟨e, P, hP, h1, h2, h3, h4⟩ := eligible_of_cycle c hc ho
    obtain ⟨x, hx, hxP⟩ := hh e P hP
    refine ⟨π x, Finset.mem_image_of_mem π hx, ?_⟩
    cases x with
    | old v => exact h1 v hxP
    | sub e =>
      have h5 := h2 e hxP
      have h6 : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
      rw [h6] at h5
      exact c.fst_mem_support_of_mem_edges h5
    | inner s => exact h3 s hxP
    | leaf s => exact h4 s hxP
  · rintro ⟨S, hS, hh⟩
    refine ⟨S.image .old, Finset.card_image_le.trans hS, fun e P hP => ?_⟩
    obtain ⟨u, c, hc, ho, hs⟩ := cycle_of_eligible hP
    obtain ⟨v, hv, hvc⟩ := hh u c hc ho
    exact ⟨.old v, Finset.mem_image_of_mem _ hv, hs v hvc⟩

/-- If all cycles of `H` have length at least `g`, then any `t` eligible paths with at most two
through each vertex satisfy `t * g ≤ 2 * |V|`, also if demands are repeated. -/
theorem packing_bound [Fintype V] (H : SimpleGraph V) {g t : ℕ}
    (hg : ∀ (u : V) (c : H.Walk u u), c.IsCycle → g ≤ c.length) (I : Fin t → H.edgeSet)
    (P : ∀ j, (OddGraph H).Walk (leafPairs V H.edgeSet (I j, false))
      (leafPairs V H.edgeSet (I j, true)))
    (hP : ∀ j, Eligible (OddGraph H) (leafPairs V H.edgeSet) (fun _ => true) (I j) (P j))
    (hc : ∀ v, Set.ncard {j | v ∈ (P j).support} ≤ 2) : t * g ≤ 2 * Fintype.card V := by
  classical
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin t)), g ≤ (Finset.univ.bipartiteAbove
      (fun (j : Fin t) (v : V) => GV.old v ∈ (P j).support) j).card := by
    intro j _
    obtain ⟨u, c, hcc, _, hs⟩ := cycle_of_eligible (hP j)
    refine (hg u c hcc).trans ?_
    have h2 : c.support.tail.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hcc.support_nodup]; simp
    rw [← h2]
    refine Finset.card_le_card fun v hv => ?_
    rw [Finset.mem_bipartiteAbove]
    exact ⟨Finset.mem_univ _, hs v (List.mem_of_mem_tail (List.mem_toFinset.mp hv))⟩
  have h2 : ∀ v ∈ (Finset.univ : Finset V), (Finset.univ.bipartiteBelow
      (fun (j : Fin t) (v : V) => GV.old v ∈ (P j).support) v).card ≤ 2 := by
    intro v _
    have := hc (.old v)
    rw [Set.ncard_eq_toFinset_card'] at this
    refine le_trans (Finset.card_le_card fun j hj => ?_) this
    rw [Finset.mem_bipartiteBelow] at hj
    simpa using hj.2
  have := Finset.card_mul_le_card_mul _ h1 h2
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- A graph without odd cycles can be coloured with two colours. -/
lemma colorable_of_no_odd_cycle {G : SimpleGraph V}
    (h : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ¬ Odd c.length) : G.Colorable 2 := by
  classical
  have key : ∀ {a b : V} (p : G.Walk a b), Even p.length ↔ Even p.bypass.length := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a c b h' p ih =>
      have hp := p.bypass_isPath
      rw [Walk.length_cons, Nat.even_add_one, ih, Walk.bypass]
      obtain ⟨q, hq⟩ : ∃ q, q = p.bypass := ⟨_, rfl⟩
      rw [← hq] at hp ⊢
      split_ifs with hs
      · have h1 : q.length = (q.takeUntil a hs).length + (q.dropUntil a hs).length := by
          conv_lhs => rw [← q.take_spec hs, Walk.length_append]
        have h2 : Odd (q.takeUntil a hs).length := by
          by_contra hcon
          have hr := hp.takeUntil hs
          by_cases he : s(c, a) ∈ (q.takeUntil a hs).edges
          · rw [path_of_edge _ hr he] at hcon; exact hcon (by decide)
          · refine h a (.cons h' (q.takeUntil a hs)) ((Walk.cons_isCycle_iff _ h').mpr
              ⟨hr, by rwa [Sym2.eq_swap]⟩) ?_
            rw [Walk.length_cons, Nat.odd_add_one]; exact hcon
        rw [h1, Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
        tauto
      · rw [Walk.length_cons, Nat.even_add_one]
  rw [two_colorable_iff_forall_loop_even]
  intro u w
  rw [key w, (Walk.isPath_iff_nil.mp w.bypass_isPath).eq_nil]
  simp

end ChenPrescribedParityMarker
