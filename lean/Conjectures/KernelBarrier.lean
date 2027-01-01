/-
The balanced kernel-orientation barrier for list edge-colouring, after
`results/list-edge-coloring/PROOF.md`: a kernel-perfect orientation of a line graph within
the half-degree budget exists only on bipartite graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Int.Interval

namespace KernelBarrier

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two distinct edges with a common end. -/
def Meet (e f : Sym2 V) : Prop := e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f

instance : DecidableRel (Meet (V := V)) := fun _ _ => by unfold Meet; infer_instance

omit [Fintype V] [DecidableEq V] in
theorem Meet.symm {e f : Sym2 V} (h : Meet e f) : Meet f e :=
  ⟨h.1.symm, let ⟨v, a, b⟩ := h.2; ⟨v, b, a⟩⟩

/-- An orientation of the line graph of `G`; both directions are allowed. -/
structure Orientation (Arc : Sym2 V → Sym2 V → Prop) : Prop where
  meet : ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, Arc e f → Meet e f
  total : ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, Meet e f → Arc e f ∨ Arc f e

/-- Every set of edges has a kernel: an independent subset which every other member of the
set sends an arc into. -/
def KernelPerfect (Arc : Sym2 V → Sym2 V → Prop) : Prop :=
  ∀ S ⊆ G.edgeFinset, ∃ K ⊆ S, (∀ e ∈ K, ∀ f ∈ K, ¬ Meet e f) ∧
    ∀ e ∈ S, e ∉ K → ∃ f ∈ K, Arc e f

variable (Arc : Sym2 V → Sym2 V → Prop) [DecidableRel Arc]

/-- The number of out-neighbours of an edge. -/
def out (e : Sym2 V) : ℕ := #(G.edgeFinset.filter (Arc e))

/-- The number of out-neighbours of `e` among the edges at `v`. -/
def rank (v : V) (e : Sym2 V) : ℕ := #((G.incidenceFinset v).filter (Arc e))

/-- The rank at `v`, centred at zero. -/
def centred (v : V) (e : Sym2 V) : ℤ := 2 * rank G Arc v e - (G.degree v - 1)

variable {G Arc}

omit [DecidableEq V] in
theorem mem_star {v : V} {e : Sym2 V} :
    e ∈ G.incidenceFinset v ↔ e ∈ G.edgeFinset ∧ v ∈ e := by
  rw [mem_incidenceFinset, mem_edgeFinset]; rfl

omit [DecidableEq V] in
theorem edge_mem_star {u v : V} (h : G.Adj u v) :
    s(u, v) ∈ G.incidenceFinset u ∧ s(u, v) ∈ G.incidenceFinset v := by
  have mem : s(u, v) ∈ G.edgeFinset := by rwa [mem_edgeFinset, mem_edgeSet]
  exact ⟨mem_star.2 ⟨mem, Sym2.mem_mk_left _ _⟩, mem_star.2 ⟨mem, Sym2.mem_mk_right _ _⟩⟩

/-- The edges meeting `uv` are those of the two stars other than `uv`. -/
theorem card_meet {u v : V} (h : G.Adj u v) :
    #(G.edgeFinset.filter (Meet s(u, v))) + 2 = G.degree u + G.degree v := by
  have e : G.edgeFinset.filter (Meet s(u, v)) =
      (G.incidenceFinset u).erase s(u, v) ∪ (G.incidenceFinset v).erase s(u, v) := by
    ext f
    simp only [mem_filter, mem_union, mem_erase, mem_star, Meet, Sym2.mem_iff]
    constructor
    · rintro ⟨hf, ne, w, rfl | rfl, hw⟩
      · exact Or.inl ⟨ne.symm, hf, hw⟩
      · exact Or.inr ⟨ne.symm, hf, hw⟩
    · rintro (⟨ne, hf, hw⟩ | ⟨ne, hf, hw⟩)
      · exact ⟨hf, ne.symm, u, Or.inl rfl, hw⟩
      · exact ⟨hf, ne.symm, v, Or.inr rfl, hw⟩
  have disj : Disjoint ((G.incidenceFinset u).erase s(u, v))
      ((G.incidenceFinset v).erase s(u, v)) := by
    rw [Finset.disjoint_left]
    intro f hu hv
    rw [mem_erase, mem_star] at hu hv
    exact hu.1 ((Sym2.mem_and_mem_iff h.ne).1 ⟨hu.2.2, hv.2.2⟩)
  rw [e, card_union_of_disjoint disj]
  have hu := card_erase_add_one (edge_mem_star h).1
  have hv := card_erase_add_one (edge_mem_star h).2
  rw [card_incidenceFinset_eq_degree] at hu hv
  omega

/-- Within the budget each adjacency has exactly one direction and each budget is attained. -/
theorem tight (O : Orientation G Arc)
    (budget : ∀ u v, G.Adj u v → 2 * out G Arc s(u, v) + 2 ≤ G.degree u + G.degree v) :
    (∀ u v, G.Adj u v → 2 * out G Arc s(u, v) + 2 = G.degree u + G.degree v) ∧
      ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, Arc e f → ¬ Arc f e := by
  set E := G.edgeFinset with hE
  set A := (E ×ˢ E).filter fun p => Arc p.1 p.2 with hA
  set B := (E ×ˢ E).filter fun p => Arc p.2 p.1 with hB
  set M := (E ×ˢ E).filter fun p => Meet p.1 p.2 with hM
  have sumA : #A = ∑ e ∈ E, out G Arc e := by
    rw [hA, card_filter, sum_product]
    exact sum_congr rfl fun e _ => (card_filter _ _).symm
  have sumM : #M = ∑ e ∈ E, #(E.filter (Meet e)) := by
    rw [hM, card_filter, sum_product]
    exact sum_congr rfl fun e _ => (card_filter _ _).symm
  have swap : #B = #A := by
    refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
    · rw [hB, mem_filter, mem_product] at hp
      rw [hA, mem_filter, mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · exact Prod.swap_injective h
    · rw [hA, mem_filter, mem_product] at hp
      exact ⟨p.swap, by rw [hB, mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩,
        p.swap_swap⟩
  have cover : M = A ∪ B := by
    ext p
    rw [hM, hA, hB, mem_union, mem_filter, mem_filter, mem_filter, mem_product]
    constructor
    · rintro ⟨h, m⟩
      exact (O.total _ h.1 _ h.2 m).imp (fun a => ⟨h, a⟩) fun a => ⟨h, a⟩
    · rintro (⟨h, a⟩ | ⟨h, a⟩)
      · exact ⟨h, O.meet _ h.1 _ h.2 a⟩
      · exact ⟨h, (O.meet _ h.2 _ h.1 a).symm⟩
  have le : ∀ e ∈ E, 2 * out G Arc e ≤ #(E.filter (Meet e)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have h : G.Adj u v := by rwa [hE, mem_edgeFinset, mem_edgeSet] at he
      have := card_meet h
      have := budget u v h
      rw [← hE] at *
      omega
  have total := sum_le_sum le
  rw [← mul_sum, ← sumA, ← sumM] at total
  have union := card_union_add_card_inter A B
  rw [← cover, swap] at union
  have empty : #(A ∩ B) = 0 := by omega
  refine ⟨fun u v h => ?_, fun e he f hf a b => ?_⟩
  · have mem : s(u, v) ∈ E := by rwa [hE, mem_edgeFinset, mem_edgeSet]
    have eq : ∑ e ∈ E, 2 * out G Arc e = ∑ e ∈ E, #(E.filter (Meet e)) := by
      rw [← mul_sum, ← sumA, ← sumM]
      omega
    have := (sum_eq_sum_iff_of_le le).1 eq _ mem
    have := card_meet h
    rw [← hE] at *
    omega
  · rw [card_eq_zero] at empty
    have : (e, f) ∈ A ∩ B := by
      rw [mem_inter, hA, hB, mem_filter, mem_filter, mem_product]
      exact ⟨⟨⟨he, hf⟩, a⟩, ⟨he, hf⟩, b⟩
    rw [empty] at this
    exact notMem_empty _ this

variable (O : Orientation G Arc) (kp : KernelPerfect G Arc)
  (single : ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, Arc e f → ¬ Arc f e)
include O kp single

omit O [DecidableRel Arc] in
/-- Kernel-perfection forbids directed triangles. -/
theorem no_triangle {e f g : Sym2 V} (he : e ∈ G.edgeFinset)
    (hf : f ∈ G.edgeFinset) (hg : g ∈ G.edgeFinset) (mef : Meet e f) (mfg : Meet f g)
    (mge : Meet g e) (a : Arc e f) (b : Arc f g) (c : Arc g e) : False := by
  obtain ⟨K, sub, indep, absorb⟩ := kp {e, f, g} (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  have mem : ∀ x ∈ K, x = e ∨ x = f ∨ x = g := fun x hx => by simpa using sub hx
  have one : e ∈ K ∨ f ∈ K ∨ g ∈ K := by
    by_cases h : e ∈ K
    · exact Or.inl h
    obtain ⟨x, hx, -⟩ := absorb e (by simp) h
    rcases mem x hx with rfl | rfl | rfl
    exacts [Or.inl hx, Or.inr (Or.inl hx), Or.inr (Or.inr hx)]
  rcases one with h | h | h
  · obtain ⟨x, hx, ax⟩ := absorb f (by simp) fun c' => indep _ h _ c' mef
    rcases mem x hx with rfl | rfl | rfl
    · exact single _ he _ hf a ax
    · exact indep _ h _ hx mef
    · exact indep _ hx _ h mge
  · obtain ⟨x, hx, ax⟩ := absorb g (by simp) fun c' => indep _ h _ c' mfg
    rcases mem x hx with rfl | rfl | rfl
    · exact indep _ hx _ h mef
    · exact single _ hf _ hg b ax
    · exact indep _ h _ hx mfg
  · obtain ⟨x, hx, ax⟩ := absorb e (by simp) fun c' => indep _ h _ c' mge
    rcases mem x hx with rfl | rfl | rfl
    · exact indep _ h _ hx mge
    · exact indep _ hx _ h mfg
    · exact single _ hg _ he c ax

/-- Each star is transitively oriented, so ranks decrease along its arcs. -/
theorem rank_lt {v : V} {e f : Sym2 V} (he : e ∈ G.incidenceFinset v)
    (hf : f ∈ G.incidenceFinset v) (a : Arc e f) : rank G Arc v f < rank G Arc v e := by
  have E : ∀ x ∈ G.incidenceFinset v, x ∈ G.edgeFinset := fun x hx => (mem_star.1 hx).1
  have meet : ∀ x ∈ G.incidenceFinset v, ∀ y ∈ G.incidenceFinset v, x ≠ y → Meet x y :=
    fun x hx y hy ne => ⟨ne, v, (mem_star.1 hx).2, (mem_star.1 hy).2⟩
  have irr : ∀ x ∈ G.incidenceFinset v, ¬ Arc x x :=
    fun x hx h => (O.meet _ (E x hx) _ (E x hx) h).1 rfl
  refine card_lt_card (ssubset_iff_of_subset (fun g hg => ?_) |>.2 ⟨f, ?_, ?_⟩)
  · rw [mem_filter] at hg ⊢
    refine ⟨hg.1, ?_⟩
    have ge : g ≠ e := by
      rintro rfl
      exact single _ (E _ he) _ (E _ hf) a hg.2
    have gf : g ≠ f := by
      rintro rfl
      exact irr _ hf hg.2
    have ef : e ≠ f := fun h => irr _ hf (h ▸ a)
    rcases O.total _ (E _ he) _ (E _ hg.1) (meet _ he _ hg.1 ge.symm) with h | h
    · exact h
    · exact (no_triangle kp single (E _ he) (E _ hf) (E _ hg.1) (meet _ he _ hf ef)
        (meet _ hf _ hg.1 gf.symm) (meet _ hg.1 _ he ge) a hg.2 h).elim
  · exact mem_filter.2 ⟨hf, a⟩
  · rw [mem_filter, not_and]
    exact fun _ => irr _ hf

theorem rank_injOn (v : V) : Set.InjOn (rank G Arc v) (G.incidenceFinset v) := by
  intro e he f hf h
  by_contra ne
  rcases O.total _ (mem_star.1 he).1 _ (mem_star.1 hf).1
    ⟨ne, v, (mem_star.1 he).2, (mem_star.1 hf).2⟩ with a | a
  · exact (rank_lt O kp single he hf a).ne h.symm
  · exact (rank_lt O kp single hf he a).ne h

/-- The ranks at a vertex are exactly `0, …, d − 1`. -/
theorem image_rank (v : V) : (G.incidenceFinset v).image (rank G Arc v) = range (G.degree v) := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hn
    rw [mem_range, ← card_incidenceFinset_eq_degree]
    refine card_lt_card (ssubset_iff_of_subset (filter_subset _ _) |>.2 ⟨e, he, ?_⟩)
    rw [mem_filter, not_and]
    exact fun _ h => (O.meet _ (mem_star.1 he).1 _ (mem_star.1 he).1 h).1 rfl
  · rw [card_range, card_image_of_injOn (rank_injOn O kp single v),
      card_incidenceFinset_eq_degree]

/-- A vertex has as many edges of non-positive as of non-negative centred rank. -/
theorem balanced (v : V) :
    #((G.incidenceFinset v).filter fun e => centred G Arc v e ≤ 0) =
      #((G.incidenceFinset v).filter fun e => 0 ≤ centred G Arc v e) := by
  have count : ∀ (p : ℕ → Prop) [DecidablePred p],
      #((G.incidenceFinset v).filter fun e => p (rank G Arc v e)) =
        #((range (G.degree v)).filter p) := by
    intro p _
    rw [← image_rank O kp single v, filter_image,
      card_image_of_injOn ((rank_injOn O kp single v).mono (filter_subset _ _))]
  unfold centred
  rw [count (fun r => 2 * (r : ℤ) - (G.degree v - 1) ≤ 0),
    count (fun r => 0 ≤ 2 * (r : ℤ) - (G.degree v - 1))]
  refine card_bij' (fun r _ => G.degree v - 1 - r) (fun r _ => G.degree v - 1 - r)
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_
  all_goals
    simp only [mem_filter, mem_range] at hr ⊢
    omega

omit O kp single

/-- A walk of `n` steps in the relation `D`. -/
def Steps (D : V → V → Prop) (n : ℕ) (x y : V) : Prop :=
  ∃ p : ℕ → V, p 0 = x ∧ p n = y ∧ ∀ i < n, D (p i) (p (i + 1))

omit [Fintype V] [DecidableEq V] in
theorem Steps.trans {D : V → V → Prop} {m n : ℕ} {x y z : V} (h : Steps D m x y)
    (k : Steps D n y z) : Steps D (m + n) x z := by
  obtain ⟨p, p0, pm, hp⟩ := h
  obtain ⟨q, q0, qn, hq⟩ := k
  refine ⟨fun i => if i < m then p i else q (i - m), ?_, ?_, fun i hi => ?_⟩
  · dsimp only
    split_ifs with h
    · exact p0
    · obtain rfl : m = 0 := by omega
      rw [Nat.sub_zero, q0, ← pm, p0]
  · dsimp only
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, qn]
  · dsimp only
    split_ifs with h1 h2 h2
    · exact hp i h1
    · have e : i + 1 = m := by omega
      rw [e, Nat.sub_self, q0, ← pm, ← e]
      exact hp i h1
    · omega
    · rw [show i + 1 - m = i - m + 1 by omega]
      exact hq _ (by omega)

omit [Fintype V] [DecidableEq V] in
theorem exists_steps {D : V → V → Prop} {x y : V} (h : Relation.ReflTransGen D x y) :
    ∃ n, Steps D n x y := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | @tail y z _ e ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, hn.trans ⟨fun i => if i = 0 then y else z, rfl, rfl, fun i hi => ?_⟩⟩
    obtain rfl : i = 0 := by omega
    exact e

omit [Fintype V] [DecidableEq V] in
/-- A shortest closed walk of odd length repeats no vertex. -/
theorem shortest_odd {D : V → V → Prop} (odd : ∃ n x, Odd n ∧ Steps D n x x) :
    ∃ n, Odd n ∧ ∃ q : ℕ → V, (∀ i, q (i + n) = q i) ∧ (∀ i, D (q i) (q (i + 1))) ∧
      ∀ i j, q i = q j → i % n = j % n := by
  classical
  let P : ℕ → Prop := fun n => Odd n ∧ ∃ x, Steps D n x x
  have ex : ∃ n, P n := let ⟨n, x, o, s⟩ := odd; ⟨n, o, x, s⟩
  set n := Nat.find ex with hn
  obtain ⟨no, x, p, p0, pn, hp⟩ := Nat.find_spec ex
  rw [← hn] at no pn hp
  have npos : 0 < n := no.pos
  have inj : ∀ i j, i < j → j < n → p i ≠ p j := by
    intro i j ij jn h
    have inner : Steps D (j - i) (p i) (p i) :=
      ⟨fun t => p (i + t), rfl, by simp only [Nat.add_sub_cancel' ij.le, h], fun t ht =>
        hp (i + t) (by omega)⟩
    have outer : Steps D (i + (n - j)) x x := by
      refine Steps.trans (y := p i) ⟨p, p0, rfl, fun t ht => hp t (by omega)⟩
        ⟨fun t => p (j + t), by simp only [Nat.add_zero, h], ?_, fun t ht => hp (j + t) (by omega)⟩
      simp only [Nat.add_sub_cancel' jn.le, pn]
    rcases Nat.even_or_odd (j - i) with e | o
    · have : Odd (i + (n - j)) := by
        rw [Nat.odd_iff] at no ⊢
        rw [Nat.even_iff] at e
        omega
      have := Nat.find_min' ex (show P (i + (n - j)) from ⟨this, x, outer⟩)
      omega
    · have := Nat.find_min' ex (show P (j - i) from ⟨o, _, inner⟩)
      omega
  refine ⟨n, no, fun i => p (i % n), fun i => by simp, fun i => ?_, fun i j h => ?_⟩
  · have lt := Nat.mod_lt i npos
    have step := hp _ lt
    have e : p ((i + 1) % n) = p (i % n + 1) := by
      rw [← Nat.mod_add_mod]
      rcases (show i % n + 1 ≤ n by omega).lt_or_eq with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [h, Nat.mod_self, p0, pn]
    change D (p (i % n)) (p ((i + 1) % n))
    rw [e]; exact step
  · rcases lt_trichotomy (i % n) (j % n) with c | c | c
    · exact absurd h (inj _ _ c (Nat.mod_lt _ npos))
    · exact c
    · exact absurd h.symm (inj _ _ c (Nat.mod_lt _ npos))

/-- **The balanced kernel-orientation barrier.** If the line graph of `G` has a
kernel-perfect orientation in which every edge `uv` has at most `(d(u) + d(v) - 2) / 2`
out-neighbours, then `G` is bipartite, and the two ends of every edge have degrees of the
same parity. -/
theorem bipartite_of_half_budget (O : Orientation G Arc) (kp : KernelPerfect G Arc)
    (budget : ∀ u v, G.Adj u v → 2 * out G Arc s(u, v) + 2 ≤ G.degree u + G.degree v) :
    G.Colorable 2 ∧ ∀ u v, G.Adj u v → (Even (G.degree u) ↔ Even (G.degree v)) := by
  obtain ⟨full, single⟩ := tight O budget
  -- the centred ranks of an edge at its two ends are opposite
  have opposite : ∀ u v, G.Adj u v →
      centred G Arc u s(u, v) + centred G Arc v s(u, v) = 0 := by
    intro u v h
    have split : out G Arc s(u, v) = rank G Arc u s(u, v) + rank G Arc v s(u, v) := by
      have mem : s(u, v) ∈ G.edgeFinset := by rwa [mem_edgeFinset, mem_edgeSet]
      have e : G.edgeFinset.filter (Arc s(u, v)) =
          (G.incidenceFinset u).filter (Arc s(u, v)) ∪
            (G.incidenceFinset v).filter (Arc s(u, v)) := by
        ext f
        simp only [mem_filter, mem_union, mem_star]
        constructor
        · rintro ⟨hf, a⟩
          obtain ⟨-, w, hw, hwf⟩ := O.meet _ mem _ hf a
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact Or.inl ⟨⟨hf, hwf⟩, a⟩
          · exact Or.inr ⟨⟨hf, hwf⟩, a⟩
        · rintro (⟨⟨hf, -⟩, a⟩ | ⟨⟨hf, -⟩, a⟩) <;> exact ⟨hf, a⟩
      unfold out rank
      rw [e, card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro f hu hv
      rw [mem_filter, mem_star] at hu hv
      have : f = s(u, v) := (Sym2.mem_and_mem_iff h.ne).1 ⟨hu.1.2, hv.1.2⟩
      exact (O.meet _ mem _ hu.1.1 hu.2).1 this.symm
    have := full u v h
    unfold centred
    omega
  have parity : ∀ u v, G.Adj u v → (Even (G.degree u) ↔ Even (G.degree v)) := by
    intro u v h
    have := opposite u v h
    unfold centred at this
    rw [Nat.even_iff, Nat.even_iff]
    omega
  refine ⟨?_, parity⟩
  -- the auxiliary digraph: from the end of non-positive rank to the other end
  let D : V → V → Prop := fun u v => G.Adj u v ∧ centred G Arc u s(u, v) ≤ 0
  have total : ∀ u v, G.Adj u v → D u v ∨ D v u := by
    intro u v h
    have := opposite u v h
    by_cases c : centred G Arc u s(u, v) ≤ 0
    · exact Or.inl ⟨h, c⟩
    · refine Or.inr ⟨h.symm, ?_⟩
      rw [Sym2.eq_swap]; omega
  classical
  -- in-degrees equal out-degrees
  have degrees : ∀ x, #(univ.filter (D x)) = #(univ.filter fun y => D y x) := by
    intro x
    have star : ∀ (p : Sym2 V → Prop) [DecidablePred p],
        #((G.neighborFinset x).filter fun y => p s(x, y)) =
          #((G.incidenceFinset x).filter p) := by
      intro p _
      have e : G.incidenceFinset x = (G.neighborFinset x).image fun y => s(x, y) := by
        ext f
        rw [mem_star, mem_image]
        constructor
        · rintro ⟨hf, hx⟩
          obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
          exact ⟨y, by rwa [mem_neighborFinset, ← mem_edgeSet, ← mem_edgeFinset], rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rw [mem_neighborFinset] at hy
          exact ⟨by rwa [mem_edgeFinset, mem_edgeSet], Sym2.mem_mk_left _ _⟩
      rw [e, filter_image, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h]
    have outs : univ.filter (D x) =
        (G.neighborFinset x).filter fun y => centred G Arc x s(x, y) ≤ 0 := by
      ext y; simp [D]
    have ins : (univ.filter fun y => D y x) =
        (G.neighborFinset x).filter fun y => 0 ≤ centred G Arc x s(x, y) := by
      ext y
      simp only [D, mem_filter, mem_univ, true_and, mem_neighborFinset]
      refine ⟨fun h => ⟨h.1.symm, ?_⟩, fun h => ⟨h.1.symm, ?_⟩⟩
      · have := opposite y x h.1
        rw [Sym2.eq_swap] at this h
        omega
      · have := opposite x y h.1
        rw [Sym2.eq_swap]
        omega
    rw [outs, ins, star fun f => centred G Arc x f ≤ 0, star fun f => 0 ≤ centred G Arc x f]
    exact balanced O kp single x
  -- so every arc can be returned
  have back : ∀ u v, D u v → Relation.ReflTransGen D v u := by
    intro u v a
    set S := univ.filter fun x => Relation.ReflTransGen D v x with hS
    set inside := (S ×ˢ univ).filter fun p : V × V => D p.1 p.2 with hI
    set into := (univ ×ˢ S).filter fun p : V × V => D p.1 p.2 with hT
    have memS : ∀ x, x ∈ S ↔ Relation.ReflTransGen D v x := fun x => by simp [hS]
    have c1 : #inside = ∑ x ∈ S, #(univ.filter (D x)) := by
      rw [hI, card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have c2 : #into = ∑ x ∈ S, #(univ.filter fun y => D y x) := by
      rw [hT, card_filter, sum_product_right]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have sub : inside ⊆ into := by
      rintro ⟨x, y⟩ h
      rw [hI, mem_filter, mem_product] at h
      rw [hT, mem_filter, mem_product]
      exact ⟨⟨mem_univ _, (memS y).2 (((memS x).1 h.1.1).tail h.2)⟩, h.2⟩
    have eq : inside = into := eq_of_subset_of_card_le sub
      (by rw [c1, c2]; exact (sum_congr rfl fun x _ => (degrees x).symm).le)
    have : (u, v) ∈ into := by
      rw [hT, mem_filter, mem_product]
      exact ⟨⟨mem_univ _, (memS v).2 .refl⟩, a⟩
    rw [← eq, hI, mem_filter, mem_product] at this
    exact (memS u).1 this.1.1
  -- there is no closed directed walk of odd length
  have noOdd : ¬ ∃ n x, Odd n ∧ Steps D n x x := by
    intro odd
    obtain ⟨n, no, q, per, step, inj⟩ := shortest_odd odd
    have n3 : 3 ≤ n := by
      rcases no with ⟨k, rfl⟩
      rcases k with _ | k
      · exact ((step 0).1.ne (per 0).symm).elim
      · omega
    set e : ℕ → Sym2 V := fun i => s(q i, q (i + 1)) with he
    have mem : ∀ i, e i ∈ G.edgeFinset := fun i => by
      rw [mem_edgeFinset, mem_edgeSet]; exact (step i).1
    have eper : ∀ i, e (i + n) = e i := fun i => by
      simp only [he, per, show i + n + 1 = i + 1 + n by omega]
    have small : ∀ i t, 0 < t → t < n → q i ≠ q (i + t) := by
      intro i t t0 tn h
      have m := inj _ _ h
      have : (i + t) % n = i % n := m.symm
      have d := Nat.sub_mod_eq_zero_of_mod_eq this
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt tn] at d
      omega
    have next : ∀ i, e i ≠ e (i + 1) := by
      intro i h
      rcases Sym2.eq_iff.1 h with h | h
      · exact small i 1 (by omega) (by omega) h.1
      · exact small i 2 (by omega) (by omega) h.1
    have meet : ∀ i, Meet (e i) (e (i + 1)) := fun i =>
      ⟨next i, q (i + 1), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    have arc : ∀ i, Arc (e i) (e (i + 1)) := by
      intro i
      have h1 : e i ∈ G.incidenceFinset (q (i + 1)) := (edge_mem_star (step i).1).2
      have h2 : e (i + 1) ∈ G.incidenceFinset (q (i + 1)) := (edge_mem_star (step (i + 1)).1).1
      rcases O.total _ (mem i) _ (mem (i + 1)) (meet i) with a | a
      · exact a
      have lt := rank_lt O kp single h2 h1 a
      have c1 := opposite _ _ (step i).1
      have c2 : centred G Arc (q (i + 1)) (e (i + 1)) ≤ 0 := (step (i + 1)).2
      have c3 : centred G Arc (q i) (e i) ≤ 0 := (step i).2
      change centred G Arc (q i) (e i) + centred G Arc (q (i + 1)) (e i) = 0 at c1
      unfold centred at c1 c2 c3
      omega
    -- the edges of the cycle have no kernel
    set S := (range n).image e with hS
    have inS : ∀ i, e i ∈ S := by
      intro i
      have : e i = e (i % n) := by
        have : ∀ k r, e (r + n * k) = e r := by
          intro k r
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, eper, ih]
        conv_lhs => rw [← Nat.mod_add_div i n, this]
      rw [this]
      exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ (by omega)))
    obtain ⟨K, sub, indep, absorb⟩ := kp S fun f hf => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hf; exact mem i
    have alternate : ∀ i, e (i + 1) ∈ K ↔ e i ∉ K := by
      intro i
      constructor
      · exact fun h c => indep _ c _ h (meet i)
      · intro h
        obtain ⟨f, fK, a⟩ := absorb _ (inS i) h
        obtain ⟨j, -, rfl⟩ := mem_image.1 (sub fK)
        obtain ⟨ne, w, wi, wj⟩ := O.meet _ (mem i) _ (mem j) a
        -- the only out-neighbour in the cycle is the next edge
        have same : ∀ a b, q a = q b → e a = e b := by
          intro a b h
          have m := inj _ _ h
          have m1 : (a + 1) % n = (b + 1) % n := Nat.ModEq.add_right 1 m
          have red : ∀ i, q i = q (i % n) := by
            intro i
            have : ∀ k r, q (r + n * k) = q r := by
              intro k r
              induction k with
              | zero => simp
              | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
            conv_lhs => rw [← Nat.mod_add_div i n, this]
          have h1 : q (a + 1) = q (b + 1) := by rw [red (a + 1), m1, ← red]
          simp only [he, h, h1]
        rcases Sym2.mem_iff.1 wi with rfl | rfl <;> rcases Sym2.mem_iff.1 wj with h' | h'
        · exact absurd (same _ _ h') ne
        · -- `e j` is the edge before `e i`
          have m : i % n = (j + 1) % n := inj _ _ h'
          have prev : e (j + 1) = e i := same _ _ (by
            have red : ∀ i, q i = q (i % n) := by
              intro i
              have : ∀ k r, q (r + n * k) = q r := by
                intro k r
                induction k with
                | zero => simp
                | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
              conv_lhs => rw [← Nat.mod_add_div i n, this]
            rw [red (j + 1), ← m, ← red])
          exact absurd a (single _ (mem j) _ (mem i) (prev ▸ arc j))
        · have : e j = e (i + 1) := same _ _ h'.symm
          rwa [← this]
        · exact absurd (same _ _ (by
            have m := inj _ _ h'
            have m' : i % n = j % n := Nat.ModEq.add_right_cancel' 1 m
            have red : ∀ i, q i = q (i % n) := by
              intro i
              have : ∀ k r, q (r + n * k) = q r := by
                intro k r
                induction k with
                | zero => simp
                | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
              conv_lhs => rw [← Nat.mod_add_div i n, this]
            rw [red i, m', ← red])) ne
    have flips : ∀ t, (e t ∈ K ↔ (e 0 ∈ K ↔ Even t)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [alternate, Nat.even_add_one]; tauto
    have := flips n
    rw [show e n = e 0 by simpa using eper 0] at this
    have notEven : ¬ Even n := Nat.not_even_iff_odd.2 no
    tauto
  -- colour by the parity of a walk from a root in each component
  let root : V → V := fun v => (G.connectedComponentMk v).out
  have reach : ∀ u v, G.Adj u v → Relation.ReflTransGen D u v := by
    intro u v h
    rcases total u v h with a | a
    · exact .single a
    · exact back _ _ a
  have connected : ∀ v, Relation.ReflTransGen D (root v) v := by
    intro v
    have h : G.Reachable (root v) v :=
      ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    rw [reachable_iff_reflTransGen] at h
    have lift : ∀ x y, Relation.ReflTransGen G.Adj x y → Relation.ReflTransGen D x y := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ e ih => exact ih.trans (reach _ _ e)
    exact lift _ _ h
  have walk : ∀ v, ∃ n, Steps D n (root v) v := fun v => exists_steps (connected v)
  choose len hlen using walk
  refine ⟨Coloring.mk (fun v => (⟨len v % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) ?_⟩
  intro u v h same
  have par : len u % 2 = len v % 2 := Fin.mk.inj_iff.1 same
  have roots : root u = root v := by
    change (G.connectedComponentMk u).out = (G.connectedComponentMk v).out
    rw [ConnectedComponent.sound h.reachable]
  -- an arc between the two would close a walk of odd length
  have close : ∀ a b, D a b → root a = root b → len a % 2 = len b % 2 → False := by
    intro a b d r p
    have rev : Relation.ReflTransGen D b (root b) := by
      have : ∀ x y, Relation.ReflTransGen D x y → Relation.ReflTransGen D y x := by
        intro x y h
        induction h with
        | refl => exact .refl
        | tail _ e ih => exact (back _ _ e).trans ih
      exact this _ _ (connected b)
    obtain ⟨m, hm⟩ := exists_steps rev
    have one : Steps D 1 a b := ⟨fun i => if i = 0 then a else b, rfl, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      exact d⟩
    have viaA : Steps D (len a + 1 + m) (root a) (root a) :=
      ((hlen a).trans one).trans (r ▸ hm)
    have viaB : Steps D (len b + m) (root b) (root b) := (hlen b).trans hm
    rcases Nat.even_or_odd (len b + m) with ev | od
    · refine noOdd ⟨_, _, ?_, viaA⟩
      rw [Nat.even_iff] at ev
      rw [Nat.odd_iff]
      omega
    · exact noOdd ⟨_, _, od, viaB⟩
  rcases total u v h with d | d
  · exact close u v d roots par
  · exact close v u d roots.symm par.symm

/-- The regular case: on a `k`-regular graph a kernel-perfect orientation of the line graph
with outdegree at most `k - 1` exists only if the graph is bipartite. -/
theorem bipartite_of_regular (O : Orientation G Arc) (kp : KernelPerfect G Arc) {k : ℕ}
    (regular : G.IsRegularOfDegree k)
    (budget : ∀ e ∈ G.edgeFinset, out G Arc e + 1 ≤ k) : G.Colorable 2 := by
  refine (bipartite_of_half_budget O kp fun u v h => ?_).1
  have := budget s(u, v) (by rwa [mem_edgeFinset, mem_edgeSet])
  rw [regular.degree_eq u, regular.degree_eq v]
  omega

end KernelBarrier
