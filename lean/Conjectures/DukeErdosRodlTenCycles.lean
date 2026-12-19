import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Duke, Erdős and Rödl's ten-cycle problem

Formalization of `results/duke-erdos-rodl-ten-cycles/`.

* Positive direction (positive.md, Sections 1-3): `positive_theorem`, with the corollaries
  `positive_threshold_ceil` and `positive_threshold_floor` for `m = ⌈n^(2-β)⌉` and
  `m = ⌊n^(2-β)⌋`, `0 < β ≤ 1/2`.  Complete, with explicit constants (`N₀ = 10^9`,
  `d ≥ 0.99 √n`, at least `d²/50` retained edges).  This completeness claim covers the lower
  bound only.
* Sharpness of the positive order (positive.md, Section 4): **partial**.  Only the structural
  step `tenCycle_edges_le_of_components` is proved; the disjoint-clique host graph and its edge
  count are not formalized.
* Negative direction (negative.md): the reduction `diam5_twoConn_of_tenCycle` and the
  deterministic counting core `negative_core` / `negative_core_tenCycle` (Sections 3-4).
  **Partial**: the line construction (Section 1), the probabilistic sampling (Section 2) and the
  assembly for all orders (Section 5) are not formalized; the sampling properties 1-4 enter
  `negative_core` as explicit hypotheses.
-/

namespace DukeErdosRodlTenCycles

open SimpleGraph

variable {V : Type*}

/-- `e` and `f` lie together on a simple cycle of `H` of length at most `k`. -/
def CycleThrough (H : SimpleGraph V) (e f : Sym2 V) (k : ℕ) : Prop :=
  ∃ (z : V) (p : H.Walk z z), p.IsCycle ∧ p.length ≤ k ∧ e ∈ p.edges ∧ f ∈ p.edges

lemma CycleThrough.symm {H : SimpleGraph V} {e f : Sym2 V} {k : ℕ}
    (h : CycleThrough H e f k) : CycleThrough H f e k := by
  obtain ⟨z, p, hc, hl, he, hf⟩ := h
  exact ⟨z, p, hc, hl, hf, he⟩

lemma CycleThrough.mono {H : SimpleGraph V} {e f : Sym2 V} {k k' : ℕ}
    (h : CycleThrough H e f k) (hk : k ≤ k') : CycleThrough H e f k' := by
  obtain ⟨z, p, hc, hl, he, hf⟩ := h
  exact ⟨z, p, hc, hl.trans hk, he, hf⟩

lemma exists_walk_of_chain (H : SimpleGraph V) :
    ∀ (l : List V) (a b : V), List.IsChain H.Adj (a :: (l ++ [b])) →
      ∃ p : H.Walk a b, p.support = a :: (l ++ [b])
  | [], a, b, h => by
      have hab : H.Adj a b := by simpa using h
      exact ⟨Walk.cons hab Walk.nil, by simp⟩
  | c :: l, a, b, h => by
      have hac : H.Adj a c := (List.isChain_cons_cons.mp (by simpa using h)).1
      have hrest : List.IsChain H.Adj (c :: (l ++ [b])) :=
        (List.isChain_cons_cons.mp (by simpa using h)).2
      obtain ⟨q, hq⟩ := exists_walk_of_chain H l c b hrest
      exact ⟨Walk.cons hac q, by simp [hq]⟩

lemma mem_edges_of_support {H : SimpleGraph V} :
    ∀ {a b : V} (p : H.Walk a b) (l1 l2 : List V) (c d : V),
      p.support = l1 ++ c :: d :: l2 → s(c, d) ∈ p.edges
  | _, _, Walk.nil, l1, l2, c, d, h => by
      cases l1 with
      | nil => simp at h
      | cons x t => cases t <;> simp at h
  | _, _, Walk.cons hadj q, l1, l2, c, d, h => by
      cases l1 with
      | nil =>
          simp only [Walk.support_cons, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, hq⟩ := h
          cases q with
          | nil =>
              simp only [Walk.support_nil, List.cons.injEq] at hq
              obtain ⟨rfl, -⟩ := hq
              simp
          | cons h' q' =>
              simp only [Walk.support_cons, List.cons.injEq] at hq
              obtain ⟨rfl, -⟩ := hq
              simp
      | cons x t =>
          simp only [Walk.support_cons, List.cons_append, List.cons.injEq] at h
          have := mem_edges_of_support q t l2 c d h.2
          simp [this]

lemma cycleThrough_of_list (H : SimpleGraph V) [DecidableEq V] (a : V) (l : List V)
    (hlen : 2 ≤ l.length) (hnd : (a :: l).Nodup)
    (hch : List.IsChain H.Adj (a :: (l ++ [a]))) (e f : Sym2 V) (k : ℕ)
    (hk : l.length + 1 ≤ k)
    (he : ∃ l1 l2 c d, a :: (l ++ [a]) = l1 ++ c :: d :: l2 ∧ e = s(c, d))
    (hf : ∃ l1 l2 c d, a :: (l ++ [a]) = l1 ++ c :: d :: l2 ∧ f = s(c, d)) :
    CycleThrough H e f k := by
  match l, hlen, hnd, hch, hk with
  | c :: d :: l', _, hnd, hch, hk =>
    have hch' : List.IsChain H.Adj (a :: c :: d :: (l' ++ [a])) := by simpa using hch
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch'
    obtain ⟨hac, hcd, hrest⟩ := hch'
    obtain ⟨r, hr⟩ := exists_walk_of_chain H l' d a hrest
    let p : H.Walk a a := Walk.cons hac (Walk.cons hcd r)
    have hp : p.support = a :: ((c :: d :: l') ++ [a]) := by simp [p, hr]
    have hlenp : p.length = (c :: d :: l').length + 1 := by
      have := p.length_support
      rw [hp] at this
      simp at this
      simp
      omega
    refine ⟨a, p, ?_, by omega, ?_, ?_⟩
    · show (Walk.cons hac (Walk.cons hcd r)).IsCycle
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, hr]
        simp [List.nodup_append] at hnd ⊢
        grind
      · intro hmem
        simp only [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · rw [Sym2.eq_iff] at h
          simp at hnd
          grind
        · have := r.snd_mem_support_of_mem_edges h
          rw [hr] at this
          simp at hnd this
          grind
    · obtain ⟨l1, l2, c, d, h, rfl⟩ := he
      exact mem_edges_of_support p l1 l2 c d (hp.trans h)
    · obtain ⟨l1, l2, c, d, h, rfl⟩ := hf
      exact mem_edges_of_support p l1 l2 c d (hp.trans h)


lemma getLast?_cons_append (a b : V) (l : List V) : (a :: (l ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_append]
  simp

/-- Hypotheses of the routing lemma (positive.md, Section 1).  `L` marks the side `A`
(containing `x`); its complement is the side `B` (containing `y`).  Only vertices that carry an
edge of `H` matter. -/
structure Routing (H : SimpleGraph V) (L : V → Prop) (x y : V) (w : V → V) : Prop where
  bip : ∀ a b, H.Adj a b → (L a ↔ ¬ L b)
  hx : L x
  hxy : H.Adj x y
  h1 : ∀ a b, H.Adj a b → L a → H.Adj a y
  h2 : ∀ u b, H.Adj u b → L u → u ≠ x → w u ≠ y ∧ H.Adj u (w u) ∧ H.Adj x (w u)
  h3 : ∀ a b, H.Adj a b → ¬ L b → b ≠ y → ∃ a', a' ≠ a ∧ H.Adj a' b

/-- Internal vertices of the path of length at most four between two vertices of `A`. -/
def mid [DecidableEq V] (x : V) (w : V → V) (u v : V) : List V :=
  if u = x then [w v] else if v = x then [w u] else if w u = w v then [w u] else [w u, x, w v]

section routing

variable {H : SimpleGraph V} {L : V → Prop} {x y : V} {w : V → V} [DecidableEq V]

omit [DecidableEq V] in
lemma Routing.hy (R : Routing H L x y w) : ¬ L y := (R.bip x y R.hxy).1 R.hx

omit [DecidableEq V] in
lemma Routing.wR (R : Routing H L x y w) {u b : V} (hub : H.Adj u b) (hu : L u) (hux : u ≠ x) :
    ¬ L (w u) := (R.bip u (w u) (R.h2 u b hub hu hux).2.1).1 hu

lemma Routing.mid_spec (R : Routing H L x y w) {u v bu bv : V} (huv : u ≠ v)
    (hu : L u) (hv : L v) (hub : H.Adj u bu) (hvb : H.Adj v bv) :
    List.IsChain H.Adj (u :: (mid x w u v ++ [v])) ∧ (u :: (mid x w u v ++ [v])).Nodup ∧
    (∀ z ∈ mid x w u v, (z = x ∧ u ≠ x ∧ v ≠ x) ∨ (z = w u ∧ u ≠ x) ∨ (z = w v ∧ v ≠ x)) ∧
    (mid x w u v).length ≤ 3 := by
  have hx := R.hx
  have hs : ∀ a b, H.Adj a b → H.Adj b a := fun _ _ h => h.symm
  unfold mid
  split_ifs with h1 h2 h3
  · subst h1
    have hvx : v ≠ u := fun h => huv h.symm
    have A := R.h2 v bv hvb hv hvx
    have B := R.wR hvb hv hvx
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil]
    refine ⟨⟨A.2.2, A.2.1.symm, List.IsChain.singleton _⟩, ?_, ?_, by simp⟩
    · grind
    · grind
  · subst h2
    have A := R.h2 u bu hub hu h1
    have B := R.wR hub hu h1
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil]
    refine ⟨⟨A.2.1, A.2.2.symm, List.IsChain.singleton _⟩, ?_, ?_, by simp⟩
    · grind
    · grind
  · have A := R.h2 u bu hub hu h1
    have B := R.h2 v bv hvb hv h2
    have C := R.wR hub hu h1
    have D := R.wR hvb hv h2
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil]
    refine ⟨⟨A.2.1, h3 ▸ B.2.1.symm, List.IsChain.singleton _⟩, ?_, ?_, by simp⟩
    · grind
    · grind
  · have A := R.h2 u bu hub hu h1
    have B := R.h2 v bv hvb hv h2
    have C := R.wR hub hu h1
    have D := R.wR hvb hv h2
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil]
    refine ⟨⟨A.2.1, A.2.2.symm, B.2.2, B.2.1.symm, List.IsChain.singleton _⟩, ?_, ?_, by simp⟩
    · grind
    · grind

omit [DecidableEq V] in
lemma Routing.twoPath (R : Routing H L x y w) {u b : V} (hub : H.Adj u b) (hu : L u)
    (hby : b ≠ y) : ∃ d e, d ≠ e ∧ H.Adj d b ∧ H.Adj e b ∧ (u = d ∨ u = e) ∧
      (H.Adj x b → d = x) := by
  have hb : ¬ L b := (R.bip u b hub).1 hu
  by_cases hxb : H.Adj x b
  · by_cases hux : u = x
    · subst hux
      obtain ⟨a', ha', hab⟩ := R.h3 u b hub hb hby
      exact ⟨u, a', fun h => ha' h.symm, hub, hab, Or.inl rfl, fun _ => rfl⟩
    · exact ⟨x, u, fun h => hux h.symm, hxb, hub, Or.inr rfl, fun _ => rfl⟩
  · obtain ⟨a', ha', hab⟩ := R.h3 u b hub hb hby
    exact ⟨u, a', fun h => ha' h.symm, hub, hab, Or.inl rfl, fun h => absurd h hxb⟩

/-- Case I1: two edges at `y`. -/
lemma Routing.caseI1 (R : Routing H L x y w) {a1 a2 : V} (h12 : a1 ≠ a2)
    (h1 : L a1) (h2 : L a2) (e1 : H.Adj a1 y) (e2 : H.Adj a2 y) :
    CycleThrough H s(a1, y) s(a2, y) 6 := by
  obtain ⟨hch, hnd, hmem, hlen⟩ := R.mid_spec h12 h1 h2 e1 e2
  have hy := R.hy
  have hx := R.hx
  refine cycleThrough_of_list H y (a1 :: (mid x w a1 a2 ++ [a2])) (by simp) ?_ ?_ _ _ 6
    (by simp; omega) ⟨[], mid x w a1 a2 ++ [a2] ++ [y], y, a1, by simp, Sym2.eq_swap⟩
    ⟨y :: a1 :: mid x w a1 a2, [], a2, y, by simp, rfl⟩
  · have hyn : y ∉ mid x w a1 a2 := by
      intro hm
      rcases hmem y hm with h | h | h
      · exact hy (h.1 ▸ hx)
      · exact (R.h2 a1 y e1 h1 h.2).1 h.1.symm
      · exact (R.h2 a2 y e2 h2 h.2).1 h.1.symm
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil]
    grind
  · have : List.IsChain H.Adj ((y :: (a1 :: (mid x w a1 a2 ++ [a2]))) ++ [y]) := by
      apply List.IsChain.append
      · exact List.isChain_cons_cons.mpr ⟨e1.symm, hch⟩
      · exact List.IsChain.singleton _
      · intro p hp q hq
        rw [show (y :: a1 :: (mid x w a1 a2 ++ [a2])) = (y :: a1 :: mid x w a1 a2) ++ [a2] by simp,
          List.getLast?_concat] at hp
        simp at hp hq
        subst hp; subst hq
        exact e2
    simpa using this

/-- Case I2: two edges at a vertex `b ≠ y` of `B`. -/
lemma Routing.caseI2 (R : Routing H L x y w) {a1 a2 b : V} (h12 : a1 ≠ a2)
    (h1 : L a1) (h2 : L a2) (hby : b ≠ y) (e1 : H.Adj a1 b) (e2 : H.Adj a2 b) :
    CycleThrough H s(a1, b) s(a2, b) 6 := by
  have hb : ¬ L b := (R.bip a1 b e1).1 h1
  have hy := R.hy
  have f1 := R.h1 a1 b e1 h1
  have f2 := R.h1 a2 b e2 h2
  refine cycleThrough_of_list H b [a1, y, a2] (by simp) ?_ ?_ _ _ 6 (by simp)
    ⟨[], [y, a2, b], b, a1, by simp, Sym2.eq_swap⟩ ⟨[b, a1, y], [], a2, b, by simp, rfl⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
    grind
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨e1.symm, f1, f2.symm, e2, List.IsChain.singleton _⟩

omit [DecidableEq V] in
lemma chain_join {R : V → V → Prop} {l1 l2 m : List V} {u v : V}
    (h1 : List.IsChain R (l1 ++ [u])) (hm : List.IsChain R (u :: (m ++ [v])))
    (h2 : List.IsChain R (v :: l2)) : List.IsChain R (l1 ++ u :: (m ++ v :: l2)) := by
  rw [List.isChain_split]
  refine ⟨h1, ?_⟩
  have : u :: (m ++ v :: l2) = (u :: m) ++ v :: l2 := by simp
  rw [this, List.isChain_split]
  exact ⟨by simpa using hm, h2⟩

/-- Case I3 with one edge at `y`. -/
lemma Routing.caseI3y (R : Routing H L x y w) {u b : V} (hu : L u) (hby : b ≠ y)
    (e1 : H.Adj u y) (e2 : H.Adj u b) :
    CycleThrough H s(u, y) s(u, b) 6 := by
  have hb : ¬ L b := (R.bip u b e2).1 hu
  have hy := R.hy
  obtain ⟨a', ha', hab⟩ := R.h3 u b e2 hb hby
  have hay := R.h1 a' b hab ((R.bip a' b hab).2 hb)
  have hLa : L a' := (R.bip a' b hab).2 hb
  refine cycleThrough_of_list H u [b, a', y] (by simp) ?_ ?_ _ _ 6 (by simp)
    ⟨[u, b, a'], [], y, u, by simp, Sym2.eq_swap⟩ ⟨[], [a', y, u], u, b, by simp, rfl⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
    grind
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨e2, hab.symm, hay, e1.symm, List.IsChain.singleton _⟩

/-- Case I3: two edges at a vertex `u` of `A`. -/
lemma Routing.caseI3 (R : Routing H L x y w) {u b1 b2 : V} (hu : L u) (h12 : b1 ≠ b2)
    (e1 : H.Adj u b1) (e2 : H.Adj u b2) :
    CycleThrough H s(u, b1) s(u, b2) 6 := by
  by_cases hb1 : b1 = y
  · subst hb1; exact R.caseI3y hu (fun h => h12 h.symm) e1 e2
  by_cases hb2 : b2 = y
  · subst hb2; exact (R.caseI3y hu h12 e2 e1).symm
  have c1 : ¬ L b1 := (R.bip u b1 e1).1 hu
  have c2 : ¬ L b2 := (R.bip u b2 e2).1 hu
  have hy := R.hy
  obtain ⟨a1, ha1, hab1⟩ := R.h3 u b1 e1 c1 hb1
  obtain ⟨a2, ha2, hab2⟩ := R.h3 u b2 e2 c2 hb2
  have L1 : L a1 := (R.bip a1 b1 hab1).2 c1
  have L2 : L a2 := (R.bip a2 b2 hab2).2 c2
  by_cases h : a1 = a2
  · subst h
    refine cycleThrough_of_list H u [b1, a1, b2] (by simp) ?_ ?_ _ _ 6 (by simp)
      ⟨[], [a1, b2, u], u, b1, by simp, rfl⟩ ⟨[u, b1, a1], [], b2, u, by simp, Sym2.eq_swap⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, hab1.symm, hab2, e2.symm, List.IsChain.singleton _⟩
  · have y1 := R.h1 a1 b1 hab1 L1
    have y2 := R.h1 a2 b2 hab2 L2
    refine cycleThrough_of_list H u [b1, a1, y, a2, b2] (by simp) ?_ ?_ _ _ 6 (by simp)
      ⟨[], [a1, y, a2, b2, u], u, b1, by simp, rfl⟩
      ⟨[u, b1, a1, y, a2], [], b2, u, by simp, Sym2.eq_swap⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, hab1.symm, y1, y2.symm, hab2, e2.symm, List.IsChain.singleton _⟩

/-- Case II with a cross edge `v a`. -/
lemma Routing.caseIIcross (R : Routing H L x y w) {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hu : L u) (hv : L v) (hay : a ≠ y) (hby : b ≠ y)
    (e1 : H.Adj u a) (e2 : H.Adj v b) (hva : H.Adj v a) :
    CycleThrough H s(u, a) s(v, b) 6 := by
  have ca : ¬ L a := (R.bip u a e1).1 hu
  have cb : ¬ L b := (R.bip v b e2).1 hv
  have hy := R.hy
  obtain ⟨q, hq, hqb⟩ := R.h3 v b e2 cb hby
  have Lq : L q := (R.bip q b hqb).2 cb
  by_cases hqu : q = u
  · subst hqu
    refine cycleThrough_of_list H q [a, v, b] (by simp) ?_ ?_ _ _ 6 (by simp)
      ⟨[], [v, b, q], q, a, by simp, rfl⟩ ⟨[q, a], [q], v, b, by simp, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, hva.symm, e2, hqb.symm, List.IsChain.singleton _⟩
  · have yq := R.h1 q b hqb Lq
    have yu := R.h1 u a e1 hu
    refine cycleThrough_of_list H u [a, v, b, q, y] (by simp) ?_ ?_ _ _ 6 (by simp)
      ⟨[], [v, b, q, y, u], u, a, by simp, rfl⟩ ⟨[u, a], [q, y, u], v, b, by simp, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, hva.symm, e2, hqb.symm, yq, yu.symm, List.IsChain.singleton _⟩

/-- Case II, no edge at `y`. -/
lemma Routing.caseIInoy (R : Routing H L x y w) {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hu : L u) (hv : L v) (hay : a ≠ y) (hby : b ≠ y)
    (e1 : H.Adj u a) (e2 : H.Adj v b) :
    CycleThrough H s(u, a) s(v, b) 10 := by
  by_cases hva : H.Adj v a
  · exact (R.caseIIcross huv hab hu hv hay hby e1 e2 hva).mono (by omega)
  by_cases hub : H.Adj u b
  · exact ((R.caseIIcross (fun h => huv h.symm) (fun h => hab h.symm) hv hu hby hay e2 e1
      hub).mono (by omega)).symm
  have ca : ¬ L a := (R.bip u a e1).1 hu
  have cb : ¬ L b := (R.bip v b e2).1 hv
  have hy := R.hy
  have hx := R.hx
  by_cases hcom : ∃ p, H.Adj p a ∧ H.Adj p b
  · obtain ⟨p, hpa, hpb⟩ := hcom
    have Lp : L p := (R.bip p a hpa).2 ca
    have yu := R.h1 u a e1 hu
    have yv := R.h1 v b e2 hv
    refine cycleThrough_of_list H u [a, p, b, v, y] (by simp) ?_ ?_ _ _ 10 (by simp)
      ⟨[], [p, b, v, y, u], u, a, by simp, rfl⟩
      ⟨[u, a, p], [y, u], b, v, by simp, Sym2.eq_swap⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, hpa.symm, hpb, e2.symm, yv, yu.symm, List.IsChain.singleton _⟩
  push Not at hcom
  obtain ⟨da, ea, hdea, hda, hea, hua, hxa⟩ := R.twoPath e1 hu hay
  obtain ⟨db, eb, hdeb, hdb, heb, hvb, hxb⟩ := R.twoPath e2 hv hby
  have Lda : L da := (R.bip da a hda).2 ca
  have Lea : L ea := (R.bip ea a hea).2 ca
  have Ldb : L db := (R.bip db b hdb).2 cb
  have Leb : L eb := (R.bip eb b heb).2 cb
  have hdd : da ≠ db := by
    intro h; subst h; exact hcom da hda hdb
  obtain ⟨hch, hnd, hmem, hlen⟩ := R.mid_spec hdd Lda Ldb hda hdb
  have wa : da ≠ x → w da ≠ y ∧ H.Adj da (w da) ∧ H.Adj x (w da) ∧ ¬ L (w da) := fun h =>
    ⟨(R.h2 da a hda Lda h).1, (R.h2 da a hda Lda h).2.1, (R.h2 da a hda Lda h).2.2,
      R.wR hda Lda h⟩
  have wb : db ≠ x → w db ≠ y ∧ H.Adj db (w db) ∧ H.Adj x (w db) ∧ ¬ L (w db) := fun h =>
    ⟨(R.h2 db b hdb Ldb h).1, (R.h2 db b hdb Ldb h).2.1, (R.h2 db b hdb Ldb h).2.2,
      R.wR hdb Ldb h⟩
  have yea := R.h1 ea a hea Lea
  have yeb := R.h1 eb b heb Leb
  have hs : ∀ p q, H.Adj p q → H.Adj q p := fun _ _ h => h.symm
  have hchain : List.IsChain H.Adj
      ([ea, a] ++ da :: (mid x w da db ++ db :: [b, eb, y, ea])) := by
    apply chain_join _ hch
    · simp only [List.isChain_cons_cons]
      exact ⟨hdb, heb.symm, yeb, yea.symm, List.IsChain.singleton _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨hea, hda.symm, List.IsChain.singleton _⟩
  have hlist : ea :: (a :: da :: (mid x w da db ++ [db, b, eb, y]) ++ [ea]) =
      [ea, a] ++ da :: (mid x w da db ++ db :: [b, eb, y, ea]) := by simp
  refine cycleThrough_of_list H ea (a :: da :: (mid x w da db ++ [db, b, eb, y])) (by simp)
    ?_ (hlist ▸ hchain) _ _ 10 (by simp; omega) ?_ ?_
  · have hmidnd : (mid x w da db).Nodup :=
      (List.nodup_cons.mp hnd).2.sublist (List.sublist_append_left _ _)
    have F : ∀ z ∈ mid x w da db, z ≠ ea ∧ z ≠ a ∧ z ≠ da ∧ z ≠ db ∧ z ≠ b ∧ z ≠ eb ∧ z ≠ y := by
      intro z hz
      rcases hmem z hz with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · grind
      · have := wa h1
        grind
      · have := wb h1
        grind
    rw [show ea :: a :: da :: (mid x w da db ++ [db, b, eb, y]) =
      [ea, a, da] ++ (mid x w da db ++ [db, b, eb, y]) from rfl, List.nodup_append,
      List.nodup_append]
    refine ⟨?_, ⟨hmidnd, ?_, ?_⟩, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · intro z hz t ht
      have := F z hz
      simp only [List.mem_cons, List.not_mem_nil] at ht
      grind
    · intro z hz t ht
      simp only [List.mem_cons, List.not_mem_nil, List.mem_append] at hz ht
      rcases ht with ht | ht
      · have := F t ht
        grind
      · grind
  · rcases hua with rfl | rfl
    · exact ⟨[ea], mid x w u db ++ [db, b, eb, y, ea], a, u, by simp, Sym2.eq_swap⟩
    · exact ⟨[], da :: (mid x w da db ++ [db, b, eb, y, u]), u, a, by simp, rfl⟩
  · rcases hvb with rfl | rfl
    · exact ⟨ea :: a :: da :: mid x w da v, [eb, y, ea], v, b, by simp, rfl⟩
    · exact ⟨ea :: a :: da :: mid x w da db ++ [db], [y, ea], b, v, by simp, Sym2.eq_swap⟩

/-- Case II with the first edge at `y`. -/
lemma Routing.caseIIy (R : Routing H L x y w) {u v b : V} (huv : u ≠ v)
    (hu : L u) (hv : L v) (hby : b ≠ y) (e1 : H.Adj u y) (e2 : H.Adj v b) :
    CycleThrough H s(u, y) s(v, b) 10 := by
  have cb : ¬ L b := (R.bip v b e2).1 hv
  have hy := R.hy
  have hx := R.hx
  have hs : ∀ p q, H.Adj p q → H.Adj q p := fun _ _ h => h.symm
  by_cases hub : H.Adj u b
  · have yv := R.h1 v b e2 hv
    refine cycleThrough_of_list H u [y, v, b] (by simp) ?_ ?_ _ _ 10 (by simp)
      ⟨[], [v, b, u], u, y, by simp, rfl⟩ ⟨[u, y], [u], v, b, by simp, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨e1, yv.symm, e2, hub.symm, List.IsChain.singleton _⟩
  obtain ⟨db, eb, hdeb, hdb, heb, hvb, hxb⟩ := R.twoPath e2 hv hby
  have Ldb : L db := (R.bip db b hdb).2 cb
  have Leb : L eb := (R.bip eb b heb).2 cb
  have hdu : db ≠ u := by rintro rfl; exact hub hdb
  have heu : eb ≠ u := by rintro rfl; exact hub heb
  obtain ⟨hch, hnd, hmem, hlen⟩ := R.mid_spec hdu Ldb hu hdb e1
  have wb : db ≠ x → w db ≠ y ∧ H.Adj db (w db) ∧ H.Adj x (w db) ∧ ¬ L (w db) := fun h =>
    ⟨(R.h2 db b hdb Ldb h).1, (R.h2 db b hdb Ldb h).2.1, (R.h2 db b hdb Ldb h).2.2,
      R.wR hdb Ldb h⟩
  have wu : u ≠ x → w u ≠ y ∧ H.Adj u (w u) ∧ H.Adj x (w u) ∧ ¬ L (w u) := fun h =>
    ⟨(R.h2 u y e1 hu h).1, (R.h2 u y e1 hu h).2.1, (R.h2 u y e1 hu h).2.2, R.wR e1 hu h⟩
  have yeb := R.h1 eb b heb Leb
  have hchain : List.IsChain H.Adj ([y, eb, b] ++ db :: (mid x w db u ++ u :: [y])) := by
    apply chain_join _ hch
    · simp only [List.isChain_cons_cons]
      exact ⟨e1, List.IsChain.singleton _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨yeb.symm, heb, hdb.symm, List.IsChain.singleton _⟩
  have hlist : y :: (eb :: b :: db :: (mid x w db u ++ [u]) ++ [y]) =
      [y, eb, b] ++ db :: (mid x w db u ++ u :: [y]) := by simp
  refine cycleThrough_of_list H y (eb :: b :: db :: (mid x w db u ++ [u])) (by simp)
    ?_ (hlist ▸ hchain) _ _ 10 (by simp; omega)
    ⟨y :: eb :: b :: db :: mid x w db u, [], u, y, by simp, rfl⟩ ?_
  · have F : ∀ z ∈ mid x w db u, z ≠ y ∧ z ≠ eb ∧ z ≠ b := by
      intro z hz
      rcases hmem z hz with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · grind
      · have := wb h1
        grind
      · have := wu h1
        grind
    rw [show y :: eb :: b :: db :: (mid x w db u ++ [u]) =
      [y, eb, b] ++ (db :: (mid x w db u ++ [u])) from rfl, List.nodup_append]
    refine ⟨?_, hnd, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil]
      grind
    · intro z hz t ht
      simp only [List.mem_cons, List.not_mem_nil, List.mem_append] at hz ht
      rcases ht with ht | ht | ht
      · grind
      · have := F t ht
        grind
      · grind
  · rcases hvb with rfl | rfl
    · exact ⟨[y, eb], mid x w v u ++ [u, y], b, v, by simp, Sym2.eq_swap⟩
    · exact ⟨[y], db :: (mid x w db u ++ [u, y]), v, b, by simp, rfl⟩

omit [DecidableEq V] in
lemma Routing.orient (R : Routing H L x y w) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ a b, L a ∧ ¬ L b ∧ H.Adj a b ∧ e = s(a, b) := by
  induction e using Sym2.ind with
  | _ p q =>
    have hpq : H.Adj p q := he
    by_cases hp : L p
    · exact ⟨p, q, hp, (R.bip p q hpq).1 hp, hpq, rfl⟩
    · have hq : L q := by
        by_contra hq
        exact hp ((R.bip p q hpq).2 hq)
      exact ⟨q, p, hq, hp, hpq.symm, Sym2.eq_swap⟩

/-- **Routing lemma** (positive.md, Section 1): any two distinct edges lie on a common simple
cycle of length at most ten, and two incident edges on one of length at most six. -/
theorem Routing.cycles (R : Routing H L x y w) {e f : Sym2 V} (he : e ∈ H.edgeSet)
    (hf : f ∈ H.edgeSet) (hne : e ≠ f) :
    CycleThrough H e f 10 ∧ ((∃ v, v ∈ e ∧ v ∈ f) → CycleThrough H e f 6) := by
  obtain ⟨a1, b1, L1, M1, E1, rfl⟩ := R.orient he
  obtain ⟨a2, b2, L2, M2, E2, rfl⟩ := R.orient hf
  by_cases h : a1 = a2
  · subst h
    have hb : b1 ≠ b2 := by rintro rfl; exact hne rfl
    have C := R.caseI3 L1 hb E1 E2
    exact ⟨C.mono (by omega), fun _ => C⟩
  by_cases hb : b1 = b2
  · subst hb
    have C : CycleThrough H s(a1, b1) s(a2, b1) 6 := by
      by_cases hy : b1 = y
      · subst hy; exact R.caseI1 h L1 L2 E1 E2
      · exact R.caseI2 h L1 L2 hy E1 E2
    exact ⟨C.mono (by omega), fun _ => C⟩
  have hni : ¬ ∃ v, v ∈ s(a1, b1) ∧ v ∈ s(a2, b2) := by
    rintro ⟨v, hv1, hv2⟩
    simp only [Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h' | h'
    · exact h h'
    · exact M2 (h' ▸ L1)
    · exact M1 (h' ▸ L2)
    · exact hb h'
  refine ⟨?_, fun hi => absurd hi hni⟩
  by_cases hy1 : b1 = y
  · subst hy1; exact R.caseIIy h L1 L2 (fun h' => hb h'.symm) E1 E2
  by_cases hy2 : b2 = y
  · subst hy2; exact (R.caseIIy (fun h' => h h'.symm) L2 L1 hy1 E2 E1).symm
  exact R.caseIInoy h hb L1 L2 hy1 hy2 E1 E2

end routing



open Finset

/-- Greedy matching of non-conflicting pairs (positive.md, Section 3): if no three distinct
elements are pairwise in conflict, one can pair off all but at most two elements of `U` into
disjoint non-conflicting pairs. -/
lemma exists_matching {α : Type*} [DecidableEq α] (conf : α → α → Prop) :
    ∀ (U : Finset α), (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → b ≠ c → a ≠ c →
      (conf a b ∨ conf b a) → (conf b c ∨ conf c b) → (conf a c ∨ conf c a) → False) →
    ∃ M : Finset (α × α), (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2 ∧ ¬ conf p.1 p.2 ∧
        ¬ conf p.2 p.1) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      U.card ≤ 2 * M.card + 2 := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro htri
    by_cases hex : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ¬ conf a b ∧ ¬ conf b a
    · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hex
      set U' := (U.erase a).erase b with hU'
      have hsub : U' ⊂ U := by
        refine (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
      obtain ⟨M', hM'1, hM'2, hM'3⟩ := ih U' hsub (fun p hp q hq r hr => htri p
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) q
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)) r
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
      have hnotin : ∀ p ∈ M', p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b := by
        intro p hp
        obtain ⟨h1, h2, -⟩ := hM'1 p hp
        simp only [hU', Finset.mem_erase] at h1 h2
        exact ⟨h1.2.1, h1.1, h2.2.1, h2.1⟩
      have habM : (a, b) ∉ M' := fun h => (hnotin _ h).1 rfl
      refine ⟨insert (a, b) M', ?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact ⟨ha, hb, hab, h1, h2⟩
        · obtain ⟨q1, q2, q3, q4, q5⟩ := hM'1 p hp
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase q1),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase q2), q3, q4, q5⟩
      · intro p hp q hq hpq
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · have := hnotin q hq
          exact ⟨fun h => this.1 h.symm, fun h => this.2.2.1 h.symm, fun h => this.2.1 h.symm,
            fun h => this.2.2.2 h.symm⟩
        · have := hnotin p hp
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
        · exact hM'2 p hp q hq hpq
      · rw [Finset.card_insert_of_notMem habM]
        have hc1 : (U.erase a).card = U.card - 1 := Finset.card_erase_of_mem ha
        have hc2 : U'.card = (U.erase a).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hab h.symm, hb⟩)
        have hpos : 2 ≤ U.card := by
          have : ({a, b} : Finset α) ⊆ U := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rwa [Finset.card_pair hab] at this
        omega
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp only [Finset.card_empty, mul_zero, zero_add]
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
      push Not at hex
      have key : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → conf p q ∨ conf q p := by
        intro p hp q hq hpq
        by_contra h
        push Not at h
        exact h.2 (hex p hp q hq hpq h.1)
      exact htri a ha b hb c hc hab hbc hac (key a ha b hb hab) (key b hb c hc hbc)
        (key a ha c hc hac)

/-- The number of Boolean colourings prescribed on a set `T`. -/
lemma card_prescribed {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (f : V → Bool) :
    (Finset.univ.filter (fun c : V → Bool => ∀ t ∈ T, c t = f t)).card =
      2 ^ (Fintype.card V - T.card) := by
  rw [← Fintype.card_subtype]
  let e : {c : V → Bool // ∀ t ∈ T, c t = f t} ≃ ({v // v ∉ T} → Bool) :=
    { toFun := fun c v => c.1 v.1
      invFun := fun g => ⟨fun v => if h : v ∈ T then f v else g ⟨v, h⟩, by
        intro t ht; simp [ht]⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        funext v
        by_cases h : v ∈ T
        · simp [h, hc v h]
        · simp [h]
      right_inv := by
        intro g
        funext v
        simp [v.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

section jensen

variable {V : Type*} [Fintype V]

/-- Degree of `z` for an adjacency relation `A`, as a real number. -/
noncomputable def rdeg (A : V → V → Prop) [DecidableRel A] (z : V) : ℝ :=
  ∑ b, if A z b then (1 : ℝ) else 0

lemma rdeg_nonneg (A : V → V → Prop) [DecidableRel A] (z : V) : 0 ≤ rdeg A z :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma one_le_rdeg (A : V → V → Prop) [DecidableRel A] {z b : V} (h : A z b) :
    1 ≤ rdeg A z := by
  unfold rdeg
  have : (if A z b then (1 : ℝ) else 0) ≤ ∑ b, if A z b then (1 : ℝ) else 0 :=
    Finset.single_le_sum (f := fun b => if A z b then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
  simpa [h] using this

lemma sum_filter_prod (A : V → V → Prop) [DecidableRel A] (g : V × V → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => A p.1 p.2), g p =
      ∑ y, ∑ u, if A y u then g (y, u) else 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Number of walks of length three, via convexity (positive.md, Section 2):
`∑_{y ~ u} D(y) D(u) ≥ (∑ D)^3 / n^2`. -/
lemma walks3_lower (A : V → V → Prop) [DecidableRel A] (hsymm : ∀ a b, A a b → A b a) :
    (∑ z, rdeg A z) ^ 3 / (Fintype.card V : ℝ) ^ 2 ≤
      ∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0 := by
  set E := ∑ z, rdeg A z with hE
  set n := (Fintype.card V : ℝ) with hn
  have hRHS : 0 ≤ ∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (rdeg_nonneg A _) (rdeg_nonneg A _)
      · exact le_refl 0
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => rdeg_nonneg A _
  rcases hE0.eq_or_lt with hE0 | hEpos
  · rw [← hE0]; simpa using hRHS
  have hnpos : 0 < n := by
    have : 0 < Fintype.card V := by
      by_contra h
      push Not at h
      have h0 : Fintype.card V = 0 := by omega
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      simp [hE] at hEpos
    rw [hn]; exact_mod_cast this
  set Dt := Finset.univ.filter (fun p : V × V => A p.1 p.2) with hDt
  have hDtcard : ∑ p ∈ Dt, (1 : ℝ) = E := by
    rw [hDt, sum_filter_prod]
    simp [hE, rdeg]
  have hpos1 : ∀ p ∈ Dt, 0 < rdeg A p.1 := by
    intro p hp
    simp only [hDt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact lt_of_lt_of_le one_pos (one_le_rdeg A hp)
  have hpos2 : ∀ p ∈ Dt, 0 < rdeg A p.2 := by
    intro p hp
    simp only [hDt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact lt_of_lt_of_le one_pos (one_le_rdeg A (hsymm _ _ hp))
  -- Step 1: the logarithmic sum
  have hlog1 : ∑ p ∈ Dt, Real.log (rdeg A p.1) = ∑ z, rdeg A z * Real.log (rdeg A z) := by
    rw [hDt, sum_filter_prod]
    dsimp only
    refine Finset.sum_congr rfl fun y _ => ?_
    generalize Real.log (rdeg A y) = Ly
    unfold rdeg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have hdegsymm : ∀ u, ∑ y, (if A y u then (1 : ℝ) else 0) = rdeg A u := by
    intro u
    unfold rdeg
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : A y u
    · simp [h, hsymm _ _ h]
    · have : ¬ A u y := fun h' => h (hsymm _ _ h')
      simp [h, this]
  have hlog2 : ∑ p ∈ Dt, Real.log (rdeg A p.2) = ∑ z, rdeg A z * Real.log (rdeg A z) := by
    rw [hDt, sum_filter_prod, Finset.sum_comm]
    dsimp only
    refine Finset.sum_congr rfl fun u _ => ?_
    generalize Real.log (rdeg A u) = Lu
    rw [← hdegsymm u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  -- Step 2: Jensen for `x log x`
  have hJ1 : E * Real.log (E / n) ≤ ∑ z, rdeg A z * Real.log (rdeg A z) := by
    have := (Real.convexOn_mul_log).map_sum_le (t := Finset.univ) (w := fun _ => 1 / n)
      (p := fun z => rdeg A z) (fun _ _ => by positivity)
      (by simp [Finset.card_univ]; exact div_self hnpos.ne')
      (fun z _ => Set.mem_Ici.mpr (rdeg_nonneg A z))
    simp only [smul_eq_mul] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hE] at this
    have h2 := mul_le_mul_of_nonneg_right this hnpos.le
    have h3 : 1 / n * E * Real.log (1 / n * E) * n = E * Real.log (E / n) := by
      rw [show 1 / n * E = E / n by ring]; field_simp
    have h4 : 1 / n * (∑ z, rdeg A z * Real.log (rdeg A z)) * n =
        ∑ z, rdeg A z * Real.log (rdeg A z) := by
      rw [mul_comm, ← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul]
    linarith
  -- Step 3: Jensen for `exp`
  have hJ2 := convexOn_exp.map_sum_le (t := Dt) (w := fun _ => 1 / E)
    (p := fun p => Real.log (rdeg A p.1) + Real.log (rdeg A p.2)) (fun _ _ => by positivity)
    (by have h := hDtcard; simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h ⊢; rw [h]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ2
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hlog1, hlog2] at hJ2
  have hexp : ∑ p ∈ Dt, Real.exp (Real.log (rdeg A p.1) + Real.log (rdeg A p.2)) =
      ∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0 := by
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [Real.exp_add, Real.exp_log (hpos1 p hp), Real.exp_log (hpos2 p hp)]), hDt,
      sum_filter_prod]
  rw [hexp] at hJ2
  set W := ∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0
  have hlow : 2 * Real.log (E / n) ≤
      1 / E * (∑ z, rdeg A z * Real.log (rdeg A z) + ∑ z, rdeg A z * Real.log (rdeg A z)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hEpos]
    linarith
  have hmono := Real.exp_le_exp.mpr hlow
  have hsq : Real.exp (2 * Real.log (E / n)) = (E / n) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (E / n) = Real.log (E / n) + Real.log (E / n) by ring,
      Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [hsq] at hmono
  have key : (E / n) ^ 2 ≤ 1 / E * W := hmono.trans hJ2
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hEpos] at key
  rw [div_le_iff₀ (by positivity)]
  have : (E / n) ^ 2 * E * n ^ 2 = E ^ 3 := by field_simp
  nlinarith

end jensen

section paths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An ordered simple path `x, y, u, b` of length three. -/
def IsPath3 (A : V → V → Prop) (x y u b : V) : Prop :=
  A x y ∧ A y u ∧ A u b ∧ x ≠ u ∧ x ≠ b ∧ y ≠ b

/-- `x` and `u` have a common neighbour other than `y`. -/
def Good (A : V → V → Prop) (x y u : V) : Prop :=
  ∃ z, z ≠ y ∧ A x z ∧ A u z

variable (A : V → V → Prop) [DecidableRel A]

instance (x y u b : V) : Decidable (IsPath3 A x y u b) := by
  unfold IsPath3; infer_instance

instance (x y u : V) : Decidable (Good A x y u) := by
  unfold Good; infer_instance

lemma sum_ne_sub (u x y : V) :
    rdeg A u - 2 ≤ ∑ b, if A u b ∧ x ≠ b ∧ y ≠ b then (1 : ℝ) else 0 := by
  have h : ∀ b, (if A u b then (1 : ℝ) else 0) ≤ (if A u b ∧ x ≠ b ∧ y ≠ b then 1 else 0) +
      (if b = x then 1 else 0) + (if b = y then 1 else 0) := by
    intro b
    have n1 : (0 : ℝ) ≤ (if A u b ∧ x ≠ b ∧ y ≠ b then 1 else 0) := by split_ifs <;> norm_num
    have n2 : (0 : ℝ) ≤ if b = x then 1 else 0 := by split_ifs <;> norm_num
    have n3 : (0 : ℝ) ≤ if b = y then 1 else 0 := by split_ifs <;> norm_num
    have l : (if A u b then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    by_cases h2 : b = x
    · have : (if b = x then (1 : ℝ) else 0) = 1 := ite_eq_left h2
      linarith
    by_cases h3 : b = y
    · have : (if b = y then (1 : ℝ) else 0) = 1 := ite_eq_left h3
      linarith
    by_cases h1 : A u b
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, Ne.symm h2, Ne.symm h3⟩]
      linarith
    · rw [ite_eq_right h1]
      linarith
  have := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h b)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  unfold rdeg
  linarith

lemma sum_ne_one (hsymm : ∀ a b, A a b → A b a) {y u : V} (hyu : A y u) :
    ∑ x, (if A x y ∧ x ≠ u then (1 : ℝ) else 0) = rdeg A y - 1 := by
  have h : ∀ x, (if A y x then (1 : ℝ) else 0) = (if A x y ∧ x ≠ u then 1 else 0) +
      (if x = u then 1 else 0) := by
    intro x
    by_cases h2 : x = u
    · subst h2; simp [hyu]
    · by_cases h1 : A y x
      · simp [h1, hsymm _ _ h1, h2]
      · have : ¬ A x y := fun h' => h1 (hsymm _ _ h')
        simp [h1, this, h2]
  unfold rdeg
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib]
  simp

/-- Lower bound for the number of ordered simple paths of length three
(positive.md, Section 2). -/
lemma paths_lower (hsymm : ∀ a b, A a b → A b a) (c : ℝ) (hc : 2 ≤ c)
    (hdeg : ∀ z b, A z b → c ≤ rdeg A z) :
    (1 - 1 / c) * (1 - 2 / c) * (∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0) ≤
      ∑ x, ∑ y, ∑ u, ∑ b, if IsPath3 A x y u b then (1 : ℝ) else 0 := by
  have hc0 : 0 < c := by linarith
  have reorder : (∑ x, ∑ y, ∑ u, ∑ b, if IsPath3 A x y u b then (1 : ℝ) else 0) =
      ∑ y, ∑ u, ∑ x, ∑ b, if IsPath3 A x y u b then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  rw [reorder, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hyu : A y u
  · rw [ite_eq_left hyu]
    have hDy := hdeg y u hyu
    have hDu := hdeg u y (hsymm _ _ hyu)
    have step : ∀ x, (if A x y ∧ x ≠ u then (1 : ℝ) else 0) * (rdeg A u - 2) ≤
        ∑ b, if IsPath3 A x y u b then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : A x y ∧ x ≠ u
      · rw [ite_eq_left hx, one_mul]
        refine (sum_ne_sub A u x y).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold IsPath3
        by_cases hb : A u b ∧ x ≠ b ∧ y ≠ b
        · rw [ite_eq_left hb, ite_eq_left ⟨hx.1, hyu, hb.1, hx.2, hb.2⟩]
        · rw [ite_eq_right hb, ite_eq_right]
          rintro ⟨-, -, h1, -, h2, h3⟩
          exact hb ⟨h1, h2, h3⟩
      · rw [ite_eq_right hx, zero_mul]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => step x)
    rw [← Finset.sum_mul, sum_ne_one A hsymm hyu] at hsum
    refine le_trans ?_ hsum
    have h1 : (1 - 1 / c) * rdeg A y ≤ rdeg A y - 1 := by
      have : 1 / c * rdeg A y ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hc0]; linarith
      linarith
    have h2 : (1 - 2 / c) * rdeg A u ≤ rdeg A u - 2 := by
      have : 2 / c * rdeg A u ≥ 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
      linarith
    have h3 : 0 ≤ (1 - 1 / c) * rdeg A y := by
      apply mul_nonneg _ (rdeg_nonneg A y)
      rw [sub_nonneg, div_le_one hc0]; linarith
    have h4 : 0 ≤ (1 - 2 / c) * rdeg A u := by
      apply mul_nonneg _ (rdeg_nonneg A u)
      rw [sub_nonneg, div_le_one hc0]; linarith
    calc (1 - 1 / c) * (1 - 2 / c) * (rdeg A y * rdeg A u)
        = ((1 - 1 / c) * rdeg A y) * ((1 - 2 / c) * rdeg A u) := by ring
      _ ≤ (rdeg A y - 1) * (rdeg A u - 2) := mul_le_mul h1 h2 h4 (by linarith)
  · rw [ite_eq_right hyu, mul_zero]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs <;> norm_num

omit [DecidableEq V] in
lemma sum_le_one_of_unique (P : V → Prop) [DecidablePred P]
    (h : ∀ a b, P a → P b → a = b) : ∑ y, (if P y then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h a b ha hb
  exact_mod_cast this

/-- Paths on which `y` is the unique common neighbour of `x` and `u` are few
(positive.md, Section 2). -/
lemma bad_upper (hsymm : ∀ a b, A a b → A b a) :
    (∑ x, ∑ y, ∑ u, ∑ b, if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) * ∑ u, rdeg A u := by
  have reorder : (∑ x, ∑ y, ∑ u, ∑ b,
      if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0) =
      ∑ x, ∑ u, ∑ b, ∑ y, if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  rw [reorder]
  have hx : ∀ x, (∑ u, ∑ b, ∑ y,
      if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0) ≤ ∑ u, rdeg A u := by
    intro x
    refine Finset.sum_le_sum fun u _ => ?_
    unfold rdeg
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hub : A u b
    · rw [ite_eq_left hub]
      apply sum_le_one_of_unique
      rintro y1 y2 ⟨⟨hxy1, hyu1, -⟩, hg1⟩ ⟨⟨hxy2, hyu2, -⟩, -⟩
      by_contra hne
      exact hg1 ⟨y2, fun h => hne h.symm, hxy2, hsymm _ _ hyu2⟩
    · rw [ite_eq_right hub]
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      rw [ite_eq_right]
      rintro ⟨⟨-, -, h, -⟩, -⟩
      exact hub h
  calc (∑ x, ∑ u, ∑ b, ∑ y, if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0)
      ≤ ∑ _x : V, ∑ u, rdeg A u := Finset.sum_le_sum fun x _ => hx x
    _ = (Fintype.card V : ℝ) * ∑ u, rdeg A u := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end paths

section core

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency of the subgraph induced on `S`, as a relation on all of `V`. -/
def coreAdj (S : Finset V) (a b : V) : Prop := G.Adj a b ∧ a ∈ S ∧ b ∈ S

instance (S : Finset V) : DecidableRel (coreAdj G S) := fun a b => by
  unfold coreAdj; infer_instance

/-- Twice the number of edges of `G` inside `S`. -/
noncomputable def e2 (S : Finset V) : ℝ :=
  ∑ a, ∑ b, if G.Adj a b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0

lemma e2_erase {S : Finset V} {z : V} (hz : z ∈ S) :
    e2 G S = e2 G (S.erase z) + 2 * ∑ b, if G.Adj z b ∧ b ∈ S then (1 : ℝ) else 0 := by
  have pt : ∀ a b, (if G.Adj a b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) =
      (if G.Adj a b ∧ a ∈ S.erase z ∧ b ∈ S.erase z then 1 else 0) +
      (if G.Adj a b ∧ a = z ∧ b ∈ S then 1 else 0) +
      (if G.Adj a b ∧ b = z ∧ a ∈ S then 1 else 0) := by
    intro a b
    by_cases ha : a = z <;> by_cases hb : b = z
    · subst ha; subst hb; simp
    · subst ha; simp [hz, hb]
    · subst hb; simp [hz, ha]
    · simp [ha, hb, Finset.mem_erase]
  unfold e2
  simp_rw [pt, Finset.sum_add_distrib]
  have h2 : (∑ a, ∑ b, if G.Adj a b ∧ a = z ∧ b ∈ S then (1 : ℝ) else 0) =
      ∑ b, if G.Adj z b ∧ b ∈ S then (1 : ℝ) else 0 := by
    rw [Fintype.sum_eq_single z]
    · simp
    · intro a ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
  have h3 : (∑ a, ∑ b, if G.Adj a b ∧ b = z ∧ a ∈ S then (1 : ℝ) else 0) =
      ∑ b, if G.Adj z b ∧ b ∈ S then (1 : ℝ) else 0 := by
    calc (∑ a, ∑ b, if G.Adj a b ∧ b = z ∧ a ∈ S then (1 : ℝ) else 0)
        = ∑ a, (if G.Adj a z ∧ a ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_eq_single z]
          · simp
          · intro b hb; simp [hb]
      _ = ∑ b, if G.Adj z b ∧ b ∈ S then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [G.adj_comm]
  rw [h2, h3]
  ring

/-- Deleting vertices of small degree (positive.md, Section 2), phrased through a maximiser of
`e(S) - c|S|`. -/
lemma exists_core (c : ℝ) (hc : 0 ≤ c) :
    ∃ S : Finset V, (∀ z ∈ S, c ≤ rdeg (coreAdj G S) z) ∧
      (∑ a, ∑ b, if G.Adj a b then (1 : ℝ) else 0) - 2 * c * Fintype.card V ≤
        ∑ z, rdeg (coreAdj G S) z := by
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun S => e2 G S - 2 * c * S.card) Finset.univ_nonempty
  have hsum : ∀ T : Finset V, ∑ z, rdeg (coreAdj G T) z = e2 G T := by
    intro T; rfl
  refine ⟨S, ?_, ?_⟩
  · intro z hz
    have h1 := hS (S.erase z) (Finset.mem_univ _)
    rw [e2_erase G hz, Finset.card_erase_of_mem hz] at h1
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hdz : rdeg (coreAdj G S) z = ∑ b, if G.Adj z b ∧ b ∈ S then (1 : ℝ) else 0 := by
      unfold rdeg coreAdj
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [hz]
    rw [hdz]
    push_cast [Nat.cast_sub hcard] at h1
    linarith
  · rw [hsum]
    have h1 := hS Finset.univ (Finset.mem_univ _)
    have huniv : e2 G Finset.univ = ∑ a, ∑ b, if G.Adj a b then (1 : ℝ) else 0 := by
      unfold e2; simp
    rw [huniv, Finset.card_univ] at h1
    have : (0 : ℝ) ≤ 2 * c * S.card := by positivity
    linarith

end core

section coloring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A recorded pair `(b, (u, v))` survives the bipartition `c` (`true` = left side). -/
def Surv (c : V → Bool) (x y : V) (w : V → V) (t : V × V × V) : Prop :=
  c x = true ∧ c y = false ∧ c t.2.1 = true ∧ c t.2.2 = true ∧ c t.1 = false ∧
    c (w t.2.1) = false ∧ c (w t.2.2) = false

instance (c : V → Bool) (x y : V) (w : V → V) (t : V × V × V) :
    Decidable (Surv c x y w t) := by unfold Surv; infer_instance

/-- The random bipartition of positive.md, Section 3, as an exact finite average. -/
lemma exists_coloring (P : Finset (V × V × V)) (x y : V) (w : V → V)
    (hn : 7 ≤ Fintype.card V)
    (hT : ∀ t ∈ P, y ≠ x ∧ y ≠ t.2.1 ∧ y ≠ t.2.2 ∧ t.1 ≠ x ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      w t.2.1 ≠ x ∧ w t.2.1 ≠ t.2.1 ∧ w t.2.1 ≠ t.2.2 ∧ w t.2.2 ≠ x ∧ w t.2.2 ≠ t.2.1 ∧
      w t.2.2 ≠ t.2.2)
    (hxy : x ≠ y) :
    ∃ c : V → Bool, c x = true ∧ c y = false ∧
      (P.card : ℝ) / 32 ≤ (P.filter (fun t => Surv c x y w t)).card := by
  set n := Fintype.card V
  set C0 := Finset.univ.filter (fun c : V → Bool => c x = true ∧ c y = false) with hC0
  have hC0card : C0.card = 2 ^ (n - 2) := by
    have := card_prescribed ({x, y} : Finset V) (fun z => decide (z = x))
    rw [Finset.card_pair hxy] at this
    rw [← this, hC0]
    congr 1
    ext c
    simp [Ne.symm hxy]
  have hsurv : ∀ t ∈ P, (2 : ℝ) ^ (n - 7) ≤
      ((Finset.univ.filter (fun c : V → Bool => Surv c x y w t)).card : ℝ) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hT t ht
    set T : Finset V := [x, y, t.2.1, t.2.2, t.1, w t.2.1, w t.2.2].toFinset
    have hTc : T.card ≤ 7 := (List.toFinset_card_le _).trans (by simp)
    have heq : Finset.univ.filter (fun c : V → Bool => Surv c x y w t) =
        Finset.univ.filter (fun c : V → Bool => ∀ z ∈ T, c z =
          decide (z = x ∨ z = t.2.1 ∨ z = t.2.2)) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      unfold Surv
      simp only [Finset.mem_univ, true_and, T,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rw [heq, card_prescribed]
    have : n - 7 ≤ n - T.card := by omega
    exact_mod_cast pow_le_pow_right₀ (by norm_num) this
  -- double counting
  have hdouble : (P.card : ℝ) * 2 ^ (n - 7) ≤
      ∑ c ∈ C0, ((P.filter (fun t => Surv c x y w t)).card : ℝ) := by
    simp_rw [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    rw [show (P.card : ℝ) * 2 ^ (n - 7) = ∑ _t ∈ P, (2 : ℝ) ^ (n - 7) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun t ht => (hsurv t ht).trans (le_of_eq ?_)
    rw [Finset.natCast_card_filter, hC0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c x = true ∧ c y = false
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨hx, hy, -⟩
      exact h ⟨hx, hy⟩
  have hne : C0.Nonempty := by
    rw [← Finset.card_pos, hC0card]; positivity
  have hle : ∑ _c ∈ C0, (P.card : ℝ) / 32 ≤
      ∑ c ∈ C0, ((P.filter (fun t => Surv c x y w t)).card : ℝ) := by
    refine le_trans (le_of_eq ?_) hdouble
    rw [Finset.sum_const, nsmul_eq_mul, hC0card]
    have : n - 2 = (n - 7) + 5 := by omega
    rw [this, pow_add]
    push_cast
    ring
  obtain ⟨c, hc, hcle⟩ := Finset.exists_le_of_sum_le hne hle
  simp only [hC0, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact ⟨c, hc.1, hc.2, hcle⟩

end coloring

section build

variable {V : Type*}

/-- Every two distinct edges of `H` lie on a common simple cycle of `H` of length at most ten. -/
def TenCycleProperty (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → CycleThrough H e f 10

/-- Every two distinct incident edges of `H` lie on a common simple cycle of `H` of length at
most six. -/
def IncidentSixProperty (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → CycleThrough H e f 6

/-- Participating left vertices. -/
def Part (Sv : Finset (V × V × V)) (u : V) : Prop := ∃ t ∈ Sv, t.2.1 = u ∨ t.2.2 = u

/-- The retained edges `xy`, `ub`, `vb`, `uy`, `u w(u)` and `x w(u)` of positive.md,
Section 3, oriented from the left side to the right side. -/
def Rel (x y : V) (w : V → V) (Sv : Finset (V × V × V)) (p q : V) : Prop :=
  (p = x ∧ q = y) ∨ (∃ t ∈ Sv, (p = t.2.1 ∨ p = t.2.2) ∧ q = t.1) ∨
    (Part Sv p ∧ (q = y ∨ q = w p)) ∨ (p = x ∧ ∃ u, Part Sv u ∧ q = w u)

variable [Fintype V] [DecidableEq V]

lemma build_H (A : V → V → Prop) (hsymm : ∀ a b, A a b → A b a)
    (x y : V) (hxy : A x y) (w : V → V)
    (hw : ∀ u, Good A x y u → w u ≠ y ∧ A x (w u) ∧ A u (w u))
    (M : V → Finset (V × V))
    (hM1 : ∀ b, ∀ p ∈ M b, IsPath3 A x y p.1 b ∧ Good A x y p.1 ∧ IsPath3 A x y p.2 b ∧
      Good A x y p.2 ∧ p.1 ≠ p.2 ∧ p.1 ≠ w p.2 ∧ p.2 ≠ w p.1)
    (hM2 : ∀ b, ∀ p ∈ M b, ∀ q ∈ M b, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (c : V → Bool) (hcx : c x = true) (hcy : c y = false)
    (Sv : Finset (V × V × V)) (hSv : ∀ t ∈ Sv, t.2 ∈ M t.1 ∧ Surv c x y w t) :
    ∃ H : SimpleGraph V, (∀ a b, H.Adj a b → A a b) ∧ H.Colorable 2 ∧ TenCycleProperty H ∧
      IncidentSixProperty H ∧ 2 * Sv.card ≤ H.edgeSet.ncard := by
  have hpart : ∀ u, Part Sv u → A y u ∧ x ≠ u ∧ Good A x y u ∧ c u = true ∧ c (w u) = false := by
    rintro u ⟨t, ht, hu⟩
    obtain ⟨hm, hs⟩ := hSv t ht
    obtain ⟨p1, g1, p2, g2, -⟩ := hM1 t.1 t.2 hm
    obtain ⟨-, -, s1, s2, -, s3, s4⟩ := hs
    rcases hu with rfl | rfl
    · exact ⟨p1.2.1, p1.2.2.2.1, g1, s1, s3⟩
    · exact ⟨p2.2.1, p2.2.2.2.1, g2, s2, s4⟩
  have hR1 : ∀ p q, Rel x y w Sv p q → c p = true ∧ c q = false := by
    rintro p q (⟨rfl, rfl⟩ | ⟨t, ht, hp, rfl⟩ | ⟨hp, rfl | rfl⟩ | ⟨rfl, u, hu, rfl⟩)
    · exact ⟨hcx, hcy⟩
    · obtain ⟨-, -, s1, s2, s5, -⟩ := (hSv t ht).2
      rcases hp with rfl | rfl
      · exact ⟨s1, s5⟩
      · exact ⟨s2, s5⟩
    · exact ⟨(hpart p hp).2.2.2.1, hcy⟩
    · exact ⟨(hpart p hp).2.2.2.1, (hpart p hp).2.2.2.2⟩
    · exact ⟨hcx, (hpart u hu).2.2.2.2⟩
  have hR2 : ∀ p q, Rel x y w Sv p q → A p q := by
    rintro p q (⟨rfl, rfl⟩ | ⟨t, ht, hp, rfl⟩ | ⟨hp, rfl | rfl⟩ | ⟨rfl, u, hu, rfl⟩)
    · exact hxy
    · obtain ⟨p1, -, p2, -⟩ := hM1 t.1 t.2 (hSv t ht).1
      rcases hp with rfl | rfl
      · exact p1.2.2.1
      · exact p2.2.2.1
    · exact hsymm _ _ (hpart p hp).1
    · exact (hw p (hpart p hp).2.2.1).2.2
    · exact (hw u (hpart u hu).2.2.1).2.1
  have hR4 : ∀ p q, Rel x y w Sv p q → p = x ∨ Part Sv p := by
    rintro p q (⟨rfl, rfl⟩ | ⟨t, ht, hp, rfl⟩ | ⟨hp, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl rfl
    · rcases hp with rfl | rfl
      · exact Or.inr ⟨t, ht, Or.inl rfl⟩
      · exact Or.inr ⟨t, ht, Or.inr rfl⟩
    · exact Or.inr hp
    · exact Or.inl rfl
  set H := SimpleGraph.fromRel (Rel x y w Sv) with hH
  have hadj : ∀ p q, H.Adj p q ↔ p ≠ q ∧ (Rel x y w Sv p q ∨ Rel x y w Sv q p) := by
    intro p q; rw [hH, SimpleGraph.fromRel_adj]
  have hne : ∀ p q, Rel x y w Sv p q → p ≠ q := by
    intro p q h heq
    have := hR1 p q h
    rw [heq] at this
    rw [this.1] at this
    exact Bool.noConfusion this.2
  have hmk : ∀ p q, Rel x y w Sv p q → H.Adj p q := fun p q h =>
    (hadj p q).mpr ⟨hne p q h, Or.inl h⟩
  -- the oriented edge from an adjacency with a left endpoint
  have horient : ∀ a b, H.Adj a b → c a = true → Rel x y w Sv a b := by
    intro a b h ha
    rcases ((hadj a b).mp h).2 with h' | h'
    · exact h'
    · have := (hR1 b a h').2
      rw [ha] at this
      exact absurd this (by decide)
  have hRout : Routing H (fun v => c v = true) x y w := by
    refine ⟨?_, hcx, hmk x y (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
    · intro a b h
      rcases ((hadj a b).mp h).2 with h' | h'
      · have := hR1 a b h'; simp [this.1, this.2]
      · have := hR1 b a h'; simp [this.1, this.2]
    · intro a b h ha
      rcases hR4 a b (horient a b h ha) with rfl | hp
      · exact hmk _ y (Or.inl ⟨rfl, rfl⟩)
      · exact hmk a y (Or.inr (Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)))
    · intro u b h hu hux
      have hp : Part Sv u := by
        rcases hR4 u b (horient u b h hu) with h' | h'
        · exact absurd h' hux
        · exact h'
      refine ⟨(hw u (hpart u hp).2.2.1).1, hmk u (w u) (Or.inr (Or.inr (Or.inl ⟨hp, Or.inr rfl⟩))),
        hmk x (w u) (Or.inr (Or.inr (Or.inr ⟨rfl, u, hp, rfl⟩)))⟩
    · intro a b h hb hby
      have ha : c a = true := by
        rcases ((hadj a b).mp h).2 with h' | h'
        · exact (hR1 a b h').1
        · exact absurd (hR1 b a h').1 hb
      rcases horient a b h ha with ⟨-, rfl⟩ | ⟨t, ht, hat, rfl⟩ | ⟨hp, rfl | rfl⟩ |
          ⟨rfl, u, hu, rfl⟩
      · exact absurd rfl hby
      · have h12 := (hM1 t.1 t.2 (hSv t ht).1).2.2.2.2.1
        rcases hat with rfl | rfl
        · exact ⟨t.2.2, fun h => h12 h.symm, hmk _ _ (Or.inr (Or.inl ⟨t, ht, Or.inr rfl, rfl⟩))⟩
        · exact ⟨t.2.1, h12, hmk _ _ (Or.inr (Or.inl ⟨t, ht, Or.inl rfl, rfl⟩))⟩
      · exact absurd rfl hby
      · exact ⟨x, (hpart a hp).2.1, hmk _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, a, hp, rfl⟩)))⟩
      · exact ⟨u, fun h => (hpart u hu).2.1 h.symm,
          hmk _ _ (Or.inr (Or.inr (Or.inl ⟨hu, Or.inr rfl⟩)))⟩
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    rcases ((hadj a b).mp h).2 with h' | h'
    · exact hR2 a b h'
    · exact hsymm _ _ (hR2 b a h')
  · have hval : ∀ {p q : V}, H.Adj p q → c p ≠ c q := by
      intro p q h
      rcases ((hadj p q).mp h).2 with h' | h'
      · have := hR1 p q h'; rw [this.1, this.2]; decide
      · have := hR1 q p h'; rw [this.1, this.2]; decide
    have := (SimpleGraph.Coloring.mk c hval).colorable
    simpa using this
  · intro e he f hf hef
    exact (hRout.cycles he hf hef).1
  · intro e he f hf hef hi
    exact (hRout.cycles he hf hef).2 hi
  · let φ : (V × V × V) × Bool → Sym2 V := fun ts =>
      if ts.2 then s(ts.1.2.2, ts.1.1) else s(ts.1.2.1, ts.1.1)
    have hcolφ : ∀ ts ∈ Sv ×ˢ (Finset.univ : Finset Bool), ∃ p, φ ts = s(p, ts.1.1) ∧
        c p = true ∧ c ts.1.1 = false ∧ Rel x y w Sv p ts.1.1 ∧
        (p = if ts.2 then ts.1.2.2 else ts.1.2.1) := by
      rintro ⟨t, s⟩ hts
      rw [Finset.mem_product] at hts
      obtain ⟨-, -, s1, s2, s5, -⟩ := (hSv t hts.1).2
      cases s
      · exact ⟨t.2.1, rfl, s1, s5, Or.inr (Or.inl ⟨t, hts.1, Or.inl rfl, rfl⟩), rfl⟩
      · exact ⟨t.2.2, rfl, s2, s5, Or.inr (Or.inl ⟨t, hts.1, Or.inr rfl, rfl⟩), rfl⟩
    have hinj : Set.InjOn φ ↑(Sv ×ˢ (Finset.univ : Finset Bool)) := by
      intro ts1 h1 ts2 h2 heq
      obtain ⟨p1, e1, c1, d1, -, q1⟩ := hcolφ ts1 h1
      obtain ⟨p2, e2, c2, d2, -, q2⟩ := hcolφ ts2 h2
      rw [e1, e2, Sym2.eq_iff] at heq
      have hpb : p1 = p2 ∧ ts1.1.1 = ts2.1.1 := by
        rcases heq with h | ⟨h, -⟩
        · exact h
        · rw [h] at c1; rw [c1] at d2; exact absurd d2 (by decide)
      obtain ⟨hp, hb⟩ := hpb
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      obtain ⟨⟨b1, u1, v1⟩, s1⟩ := ts1
      obtain ⟨⟨b2, u2, v2⟩, s2⟩ := ts2
      simp only at hb q1 q2 hp
      subst hb
      have m1 := (hSv _ h1.1).1
      have m2 := (hSv _ h2.1).1
      simp only at m1 m2
      have huv1 := (hM1 b1 _ m1).2.2.2.2.1
      have huv2 := (hM1 b1 _ m2).2.2.2.2.1
      simp only at huv1 huv2
      by_cases hpq : (u1, v1) = (u2, v2)
      · simp only [Prod.mk.injEq] at hpq
        obtain ⟨rfl, rfl⟩ := hpq
        cases s1 <;> cases s2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at q1 q2 <;>
          rw [q1, q2] at hp <;>
          first | exact absurd hp huv1 | exact absurd hp.symm huv1
      · have := hM2 b1 _ m1 _ m2 hpq
        simp only at this
        cases s1 <;> cases s2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at q1 q2 <;>
          rw [q1, q2] at hp <;>
          first | exact absurd hp this.1 | exact absurd hp this.2.1 |
            exact absurd hp this.2.2.1 | exact absurd hp this.2.2.2
    have hsub : (↑((Sv ×ˢ (Finset.univ : Finset Bool)).image φ) : Set (Sym2 V)) ⊆ H.edgeSet := by
      intro e he
      rw [Finset.coe_image] at he
      obtain ⟨ts, hts, rfl⟩ := he
      obtain ⟨p, e1, -, -, hr, -⟩ := hcolφ ts hts
      rw [e1, SimpleGraph.mem_edgeSet]
      exact hmk _ _ hr
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_univ, Fintype.card_bool] at hcard
    linarith

end build

section select

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma exists_choice (A : V → V → Prop) (x y : V) :
    ∃ (w : V → V) (ι : V → ℕ), Function.Injective ι ∧ ∀ u, Good A x y u →
      (w u ≠ y ∧ A x (w u) ∧ A u (w u)) ∧ ∀ z, z ≠ y → A x z → A u z → ι (w u) ≤ ι z := by
  classical
  let ι : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  have : ∀ u, ∃ z, Good A x y u → ((z ≠ y ∧ A x z ∧ A u z) ∧
      ∀ z', z' ≠ y → A x z' → A u z' → ι z ≤ ι z') := by
    intro u
    by_cases hg : Good A x y u
    · set C := Finset.univ.filter (fun z => z ≠ y ∧ A x z ∧ A u z)
      have hC : C.Nonempty := by
        obtain ⟨z, hz⟩ := hg
        exact ⟨z, by simp [C, hz]⟩
      obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image C ι hC
      refine ⟨z, fun _ => ⟨by simpa [C] using hz, fun z' h1 h2 h3 => hmin z' ?_⟩⟩
      simp [C, h1, h2, h3]
    · exact ⟨u, fun h => absurd h hg⟩
  choose w hw using this
  exact ⟨w, ι, hι, hw⟩

omit [Fintype V] [DecidableEq V] in
lemma no_cycle3 (A : V → V → Prop) (hsymm : ∀ a b, A a b → A b a) (x y : V) (w : V → V)
    (ι : V → ℕ) (hι : Function.Injective ι)
    (hw : ∀ u, Good A x y u → (w u ≠ y ∧ A x (w u) ∧ A u (w u)) ∧
      ∀ z, z ≠ y → A x z → A u z → ι (w u) ≤ ι z)
    {u1 u2 u3 : V} (g1 : Good A x y u1) (g2 : Good A x y u2) (g3 : Good A x y u3)
    (e1 : u2 = w u1) (e2 : u3 = w u2) (e3 : u1 = w u3) (h12 : u1 ≠ u2) : False := by
  obtain ⟨⟨a1, b1, c1⟩, m1⟩ := hw u1 g1
  obtain ⟨⟨a2, b2, c2⟩, m2⟩ := hw u2 g2
  obtain ⟨⟨a3, b3, c3⟩, m3⟩ := hw u3 g3
  rw [← e1] at a1 b1 c1 m1
  rw [← e2] at a2 b2 c2 m2
  rw [← e3] at a3 b3 c3 m3
  have i1 := m1 u3 a2 b2 (hsymm _ _ c3)
  have i2 := m2 u1 a3 b3 (hsymm _ _ c1)
  have i3 := m3 u2 a1 b1 (hsymm _ _ c2)
  exact h12 (hι (by omega))

omit [Fintype V] [DecidableEq V] in
lemma no_triangle (A : V → V → Prop) (hsymm : ∀ a b, A a b → A b a) (x y : V) (w : V → V)
    (ι : V → ℕ) (hι : Function.Injective ι)
    (hw : ∀ u, Good A x y u → (w u ≠ y ∧ A x (w u) ∧ A u (w u)) ∧
      ∀ z, z ≠ y → A x z → A u z → ι (w u) ≤ ι z)
    {a b c : V} (ga : Good A x y a) (gb : Good A x y b) (gc : Good A x y c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : a = w b ∨ b = w a) (h2 : b = w c ∨ c = w b) (h3 : a = w c ∨ c = w a) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hab (h3.trans h2.symm)
  · exact no_cycle3 A hsymm x y w ι hι hw gb ga gc h1 h3 h2 (Ne.symm hab)
  · exact hac (h1.trans h2.symm)
  · exact hac (h1.trans h2.symm)
  · exact hab (h3.trans h2.symm)
  · exact hbc (h1.trans h3.symm)
  · exact no_cycle3 A hsymm x y w ι hι hw ga gb gc h1 h2 h3 hab
  · exact hbc (h1.trans h3.symm)

/-- Sections 3 of positive.md: from a first edge `xy` with many good paths, a bipartite subgraph
satisfying the routing hypotheses, hence both cycle properties. -/
lemma select (A : V → V → Prop) [DecidableRel A] (hsymm : ∀ a b, A a b → A b a)
    (hirr : ∀ a, ¬ A a a) (x y : V) (hxy : A x y) (hn : 7 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, (∀ a b, H.Adj a b → A a b) ∧ H.Colorable 2 ∧ TenCycleProperty H ∧
      IncidentSixProperty H ∧
      ((∑ u, ∑ b, if IsPath3 A x y u b ∧ Good A x y u then (1 : ℝ) else 0) -
        2 * Fintype.card V) / 32 ≤ H.edgeSet.ncard := by
  have hne : ∀ a b, A a b → a ≠ b := fun a b h e => hirr a (e ▸ h)
  obtain ⟨w, ι, hι, hw⟩ := exists_choice A x y
  set U : V → Finset V := fun b =>
    Finset.univ.filter (fun u => IsPath3 A x y u b ∧ Good A x y u) with hU
  have hUmem : ∀ b u, u ∈ U b ↔ IsPath3 A x y u b ∧ Good A x y u := by
    intro b u; simp [hU]
  have hmatch : ∀ b, ∃ M : Finset (V × V),
      (∀ p ∈ M, p.1 ∈ U b ∧ p.2 ∈ U b ∧ p.1 ≠ p.2 ∧ ¬ (p.1 = w p.2) ∧ ¬ (p.2 = w p.1)) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (U b).card ≤ 2 * M.card + 2 := by
    intro b
    apply exists_matching (fun a b => a = w b) (U b)
    intro a ha b' hb c hc hab hbc hac h1 h2 h3
    exact no_triangle A hsymm x y w ι hι hw ((hUmem b a).mp ha).2 ((hUmem b b').mp hb).2
      ((hUmem b c).mp hc).2 hab hbc hac h1 h2 h3
  choose M hM1 hM2 hM3 using hmatch
  set P := Finset.univ.filter (fun t : V × V × V => t.2 ∈ M t.1) with hP
  have hPcard : (P.card : ℝ) = ∑ b, ((M b).card : ℝ) := by
    rw [hP, Finset.natCast_card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hg : (∑ u, ∑ b, if IsPath3 A x y u b ∧ Good A x y u then (1 : ℝ) else 0) =
      ∑ b, ((U b).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hU, Finset.natCast_card_filter]
  have hineq : (∑ u, ∑ b, if IsPath3 A x y u b ∧ Good A x y u then (1 : ℝ) else 0) -
      2 * Fintype.card V ≤ 2 * P.card := by
    rw [hg, hPcard, Finset.mul_sum]
    have : ∑ b, ((U b).card : ℝ) ≤ ∑ b, (2 * ((M b).card : ℝ) + 2) :=
      Finset.sum_le_sum fun b _ => by exact_mod_cast hM3 b
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hfacts : ∀ b, ∀ p ∈ M b, IsPath3 A x y p.1 b ∧ Good A x y p.1 ∧ IsPath3 A x y p.2 b ∧
      Good A x y p.2 ∧ p.1 ≠ p.2 ∧ p.1 ≠ w p.2 ∧ p.2 ≠ w p.1 := by
    intro b p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hM1 b p hp
    rw [hUmem] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3, h4, h5⟩
  have hT : ∀ t ∈ P, y ≠ x ∧ y ≠ t.2.1 ∧ y ≠ t.2.2 ∧ t.1 ≠ x ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      w t.2.1 ≠ x ∧ w t.2.1 ≠ t.2.1 ∧ w t.2.1 ≠ t.2.2 ∧ w t.2.2 ≠ x ∧ w t.2.2 ≠ t.2.1 ∧
      w t.2.2 ≠ t.2.2 := by
    intro t ht
    rw [hP, Finset.mem_filter] at ht
    obtain ⟨⟨-, yu, ub, -, xb, -⟩, gu, ⟨-, yv, vb, -, -, -⟩, gv, -, uwv, vwu⟩ :=
      hfacts t.1 t.2 ht.2
    obtain ⟨⟨-, xwu, uwu⟩, -⟩ := hw _ gu
    obtain ⟨⟨-, xwv, vwv⟩, -⟩ := hw _ gv
    exact ⟨(hne _ _ hxy).symm, hne _ _ yu, hne _ _ yv, xb.symm, (hne _ _ ub).symm,
      (hne _ _ vb).symm, (hne _ _ xwu).symm, (hne _ _ uwu).symm, fun h => vwu h.symm,
      (hne _ _ xwv).symm, fun h => uwv h.symm, (hne _ _ vwv).symm⟩
  obtain ⟨c, hcx, hcy, hc⟩ := exists_coloring P x y w hn hT (hne _ _ hxy)
  set Sv := P.filter (fun t => Surv c x y w t) with hSv
  have hSvmem : ∀ t ∈ Sv, t.2 ∈ M t.1 ∧ Surv c x y w t := by
    intro t ht
    rw [hSv, Finset.mem_filter, hP, Finset.mem_filter] at ht
    exact ⟨ht.1.2, ht.2⟩
  obtain ⟨H, hH1, hH2, hH3, hH4, hH5⟩ := build_H A hsymm x y hxy w (fun u g => (hw u g).1) M
    hfacts hM2 c hcx hcy Sv hSvmem
  refine ⟨H, hH1, hH2, hH3, hH4, ?_⟩
  have h5 : (2 * Sv.card : ℝ) ≤ H.edgeSet.ncard := by exact_mod_cast hH5
  linarith

end select

section main

universe u

lemma twice_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ a, ∑ b, if G.Adj a b then (1 : ℝ) else 0) = 2 * (G.edgeSet.ncard : ℝ) := by
  have h1 : ∀ a, (∑ b, if G.Adj a b then (1 : ℝ) else 0) = (G.degree a : ℝ) := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.natCast_card_filter]
  simp_rw [h1]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- **Theorem (positive.md).** There is `N₀` such that every finite simple graph `G` with
`n ≥ N₀` vertices, `m` edges and `d = m / n ≥ 0.99 √n` contains a bipartite subgraph `H`
with at least `d² / 50` edges in which every two distinct edges lie on a common simple cycle
of length at most ten, and every two incident edges on a common simple cycle of length at most
six (all cycles inside `H`). -/
theorem positive_theorem : ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    N₀ ≤ Fintype.card V →
    0.99 * Real.sqrt (Fintype.card V) ≤ (G.edgeSet.ncard : ℝ) / Fintype.card V →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 2 ∧
      ((G.edgeSet.ncard : ℝ) / Fintype.card V) ^ 2 / 50 ≤ H.edgeSet.ncard ∧
      TenCycleProperty H ∧ IncidentSixProperty H := by
  refine ⟨10 ^ 9, ?_⟩
  intro V _ G hN hd
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
  set d : ℝ := m / n with hdd
  have hn9 : (10 : ℝ) ^ 9 ≤ n := by rw [hn]; exact_mod_cast hN
  have hnpos : 0 < n := by linarith
  have hn7 : 7 ≤ Fintype.card V := le_trans (by norm_num) hN
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hd2 : 0.9801 * n ≤ d ^ 2 := by
    have hs := Real.sq_sqrt hnpos.le
    have : (0.99 * Real.sqrt n) ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    have h2 : (0.99 * Real.sqrt n) ^ 2 = 0.9801 * n := by rw [mul_pow, hs]; norm_num
    linarith
  have hdbig : 31000 ≤ d := by
    have h1 : (31000 : ℝ) ^ 2 ≤ d ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hd0 (by norm_num)).mp h1
  have hmnd : m = n * d := by rw [hdd]; field_simp
  -- Step 1: the core of minimum degree at least d/100
  set c : ℝ := d / 100 with hc
  have hc310 : 310 ≤ c := by rw [hc]; linarith
  obtain ⟨S, hSdeg, hSedges⟩ := exists_core G c (by linarith)
  rw [twice_edges] at hSedges
  set A := coreAdj G S with hA
  have hsymm : ∀ a b, A a b → A b a := by
    rintro a b ⟨h, ha, hb⟩; exact ⟨h.symm, hb, ha⟩
  have hirr : ∀ a, ¬ A a a := by
    rintro a ⟨h, -, -⟩; exact G.irrefl h
  have hdeg : ∀ z b, A z b → c ≤ rdeg A z := by
    rintro z b ⟨-, hz, -⟩; exact hSdeg z hz
  set E := ∑ z, rdeg A z with hE
  have hE1 : 1.98 * n * d ≤ E := by
    have : 2 * m - 2 * c * n ≤ E := hSedges
    rw [hmnd, hc] at this
    linarith
  have hEpos : 0 < E := by
    have : 0 < n * d := mul_pos hnpos (by linarith)
    linarith
  -- Step 2: counting paths
  have hW := walks3_lower A hsymm
  rw [← hE] at hW
  have hT := paths_lower A hsymm c (by linarith) hdeg
  have hB := bad_upper A hsymm
  rw [← hE] at hB
  set W := ∑ y, ∑ u, if A y u then rdeg A y * rdeg A u else 0
  set T := ∑ x, ∑ y, ∑ u, ∑ b, if IsPath3 A x y u b then (1 : ℝ) else 0
  set g : V → V → ℝ := fun x y =>
    ∑ u, ∑ b, if IsPath3 A x y u b ∧ Good A x y u then (1 : ℝ) else 0 with hgdef
  have hsplit : T = (∑ x, ∑ y, g x y) +
      ∑ x, ∑ y, ∑ u, ∑ b, if IsPath3 A x y u b ∧ ¬ Good A x y u then (1 : ℝ) else 0 := by
    simp only [T, hgdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : IsPath3 A x y u b <;> by_cases h2 : Good A x y u <;> simp [h1, h2]
  set K : ℝ := 3.8 * d ^ 2 - n with hK
  have hf : 0.99 ≤ (1 - 1 / c) * (1 - 2 / c) := by
    have hic : 1 / c ≤ 1 / 310 := one_div_le_one_div_of_le (by norm_num) hc310
    have hic0 : 0 < 1 / c := by positivity
    have : (1 - 1 / c) * (1 - 2 / c) = 1 - 3 * (1 / c) + 2 * (1 / c) ^ 2 := by ring
    rw [this]; nlinarith
  have hgood : E * K ≤ ∑ x, ∑ y, g x y := by
    have hq : (1.98 * d) ^ 2 * n ^ 2 ≤ E ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1.98 * n * d) hE1 2
      linarith [show (1.98 * n * d) ^ 2 = (1.98 * d) ^ 2 * n ^ 2 by ring]
    have hW' : E ^ 3 ≤ W * n ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hW
    have hW0 : 0 ≤ W := le_trans (by positivity) hW
    have hfW : (1 - 1 / c) * (1 - 2 / c) * W ≤ T := hT
    have key : E * (3.8 * d ^ 2) * n ^ 2 ≤ T * n ^ 2 := by
      have h1 : E * (3.8 * d ^ 2) * n ^ 2 ≤ 0.99 * E ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hq hEpos.le
        have hp : 0 ≤ E * d ^ 2 * n ^ 2 := by positivity
        have e1 : E * ((1.98 * d) ^ 2 * n ^ 2) = 3.9204 * (E * d ^ 2 * n ^ 2) := by ring
        have e2 : E * E ^ 2 = E ^ 3 := by ring
        have e3 : E * (3.8 * d ^ 2) * n ^ 2 = 3.8 * (E * d ^ 2 * n ^ 2) := by ring
        rw [e1, e2] at hm
        rw [e3]
        linarith
      have h2 : 0.99 * E ^ 3 ≤ 0.99 * (W * n ^ 2) := by linarith
      have h3 : 0.99 * (W * n ^ 2) ≤ (1 - 1 / c) * (1 - 2 / c) * W * n ^ 2 := by
        have := mul_le_mul_of_nonneg_right hf (mul_nonneg hW0 (sq_nonneg n))
        linarith
      have h4 : (1 - 1 / c) * (1 - 2 / c) * W * n ^ 2 ≤ T * n ^ 2 :=
        mul_le_mul_of_nonneg_right hfW (sq_nonneg n)
      linarith
    have key' : E * (3.8 * d ^ 2) ≤ T := le_of_mul_le_mul_right key (by positivity)
    rw [hsplit] at key'
    rw [hK]
    have : E * (3.8 * d ^ 2 - n) = E * (3.8 * d ^ 2) - n * E := by ring
    rw [this]
    linarith
  -- Step 3: a first edge with many good paths
  set Dt := Finset.univ.filter (fun p : V × V => A p.1 p.2) with hDt
  have hDtE : ∑ _p ∈ Dt, K = E * K := by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [hDt, Finset.natCast_card_filter, Fintype.sum_prod_type, hE]
    rfl
  have hDtg : ∑ p ∈ Dt, g p.1 p.2 = ∑ x, ∑ y, g x y := by
    rw [hDt, sum_filter_prod]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : A x y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]
      rintro ⟨⟨h', -⟩, -⟩
      exact h h'
  have hDtne : Dt.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ _p ∈ Dt, K = 0 := by rw [hemp]; simp
    rw [hDtE] at this
    have hKpos : 0 < K := by rw [hK]; linarith
    have := mul_pos hEpos hKpos
    linarith
  have hsum : ∑ _p ∈ Dt, K ≤ ∑ p ∈ Dt, g p.1 p.2 := by rw [hDtE, hDtg]; exact hgood
  obtain ⟨⟨x, y⟩, hxyD, hgxy⟩ := Finset.exists_le_of_sum_le hDtne hsum
  have hxy : A x y := by simpa [hDt] using hxyD
  -- Step 4: selection, bipartition and routing
  obtain ⟨H, hH1, hH2, hH3, hH4, hH5⟩ := select A hsymm hirr x y hxy hn7
  refine ⟨H, fun a b h => (hH1 a b h).1, hH2, ?_, hH3, hH4⟩
  have hgx : K ≤ g x y := hgxy
  rw [hgdef] at hgx
  have hfin : d ^ 2 / 50 ≤ (K - 2 * n) / 32 := by
    rw [hK]; linarith
  exact hfin.trans (le_trans (by linarith) hH5)

lemma rpow_facts {n β : ℝ} (hn : 1 ≤ n) (hβ : β ≤ 1 / 2) :
    n ^ (2 - β) / n = n ^ (1 - β) ∧ Real.sqrt n ≤ n ^ (1 - β) ∧
      (n ^ (1 - β)) ^ 2 = n ^ (2 - 2 * β) := by
  have hn0 : 0 < n := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_sub_one hn0.ne']; ring_nf
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf

/-- **Corollary (positive.md, Section 4), ceiling convention.** For every fixed
`0 < β ≤ 1/2` and all sufficiently large `n`, every graph with `n` vertices and
`m = ⌈n^(2-β)⌉` edges contains a bipartite subgraph with at least `n^(2-2β) / 50` edges and both
cycle properties. -/
theorem positive_threshold_ceil (β : ℝ) (_hβ0 : 0 < β) (hβ : β ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), N₀ ≤ Fintype.card V →
      G.edgeSet.ncard = ⌈(Fintype.card V : ℝ) ^ (2 - β)⌉₊ →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 2 ∧
        (Fintype.card V : ℝ) ^ (2 - 2 * β) / 50 ≤ H.edgeSet.ncard ∧
        TenCycleProperty H ∧ IncidentSixProperty H := by
  obtain ⟨N₀, hN₀⟩ := positive_theorem.{u}
  refine ⟨max N₀ 1, ?_⟩
  intro V _ G hN hm
  set n : ℝ := (Fintype.card V : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hN
    simp only [n]; exact_mod_cast this
  have hn0 : 0 < n := by linarith
  obtain ⟨f1, f2, f3⟩ := rpow_facts hn1 hβ
  have hmge : n ^ (2 - β) ≤ (G.edgeSet.ncard : ℝ) := by rw [hm]; exact Nat.le_ceil _
  have hd : n ^ (1 - β) ≤ (G.edgeSet.ncard : ℝ) / n := by
    rw [← f1]; exact div_le_div_of_nonneg_right hmge hn0.le
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hN₀ V G (le_trans (le_max_left _ _) hN) (by linarith)
  refine ⟨H, h1, h2, le_trans ?_ h3, h4, h5⟩
  rw [← f3]
  have h0 : 0 ≤ n ^ (1 - β) := Real.rpow_nonneg hn0.le _
  have := pow_le_pow_left₀ h0 hd 2
  linarith

/-- **Corollary (positive.md, Section 4), floor convention.** For every fixed `0 < β ≤ 1/2`
and all sufficiently large `n`, every graph with `n` vertices and `m = ⌊n^(2-β)⌋` edges contains
a bipartite subgraph with at least `n^(2-2β) / 100` edges and both cycle properties. -/
theorem positive_threshold_floor (β : ℝ) (_hβ0 : 0 < β) (hβ : β ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), N₀ ≤ Fintype.card V →
      G.edgeSet.ncard = ⌊(Fintype.card V : ℝ) ^ (2 - β)⌋₊ →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 2 ∧
        (Fintype.card V : ℝ) ^ (2 - 2 * β) / 100 ≤ H.edgeSet.ncard ∧
        TenCycleProperty H ∧ IncidentSixProperty H := by
  obtain ⟨N₀, hN₀⟩ := positive_theorem.{u}
  refine ⟨max N₀ 10000, ?_⟩
  intro V _ G hN hm
  set n : ℝ := (Fintype.card V : ℝ)
  have hn4 : (10000 : ℝ) ≤ n := by
    have : 10000 ≤ Fintype.card V := le_trans (le_max_right _ _) hN
    simp only [n]; exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨f1, f2, f3⟩ := rpow_facts hn1 hβ
  have hmge : n ^ (2 - β) - 1 ≤ (G.edgeSet.ncard : ℝ) := by
    rw [hm]; have := Nat.lt_floor_add_one (n ^ (2 - β)); linarith
  set t := n ^ (1 - β) with ht
  have hd : t - 1 ≤ (G.edgeSet.ncard : ℝ) / n := by
    rw [le_div_iff₀ hn0]
    have : t * n = n ^ (2 - β) := by rw [← f1]; field_simp
    nlinarith
  have hsq100 : 100 ≤ Real.sqrt n := by
    rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht100 : 100 ≤ t := le_trans hsq100 f2
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hN₀ V G (le_trans (le_max_left _ _) hN) (by linarith)
  refine ⟨H, h1, h2, le_trans ?_ h3, h4, h5⟩
  rw [← f3]
  have := pow_le_pow_left₀ (by linarith) hd 2
  nlinarith

end main


/-! ### Sharpness of the positive order -/

section sharp

/-- The sharpness step of positive.md, Section 4: inside a host graph `G`, the edges of a
ten-cycle subgraph all lie in one connected component of `G`. -/
lemma tenCycle_reachable {G H : SimpleGraph V} (hHG : H ≤ G) (hH : TenCycleProperty H)
    {e f : Sym2 V} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) {u v : V} (hu : u ∈ e)
    (hv : v ∈ f) : G.Reachable u v := by
  classical
  by_cases hef : e = f
  · subst hef
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at hu hv
      have hxy : G.Adj x y := hHG he
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Reachable.refl _
      · exact hxy.reachable
      · exact hxy.symm.reachable
      · exact Reachable.refl _
  obtain ⟨z, p, -, -, hep, hfp⟩ := hH e he f hf hef
  have h1 : u ∈ p.support := p.mem_support_of_mem_edges hep hu
  have h2 : v ∈ p.support := p.mem_support_of_mem_edges hfp hv
  have r1 := (p.takeUntil u h1).reverse.reachable
  have r2 := (p.takeUntil v h2).reachable
  exact (r1.trans r2).mono hHG

open Classical in
/-- **Sharpness of the positive order** (positive.md, Section 4): if every connected
component of `G` has at most `s` vertices, every ten-cycle subgraph of `G` has at most `s²`
edges. -/
theorem tenCycle_edges_le_of_components [Fintype V] {G H : SimpleGraph V}
    (hHG : H ≤ G) (hH : TenCycleProperty H) {s : ℕ}
    (hs : ∀ u, (Finset.univ.filter (fun v => G.Reachable u v)).card ≤ s) :
    H.edgeSet.ncard ≤ s ^ 2 := by
  classical
  by_cases h0 : H.edgeSet = ∅
  · rw [h0, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨e0, he0⟩ := Set.nonempty_iff_ne_empty.mpr h0
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∈ e0 := by
    induction e0 using Sym2.ind with
    | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  set S := Finset.univ.filter (fun v => G.Reachable u0 v) with hS
  have hsub : H.edgeSet ⊆ ↑S.sym2 := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_sym2_iff]
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tenCycle_reachable hHG hH he0 hf hu0 hv⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_sym2] at h1
  have h2 : S.card ≤ s := hs u0
  have h3 : (S.card + 1).choose 2 ≤ S.card ^ 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [h]
    · nlinarith
  exact h1.trans (h3.trans (Nat.pow_le_pow_left h2 2))

end sharp

/-! ### Negative direction -/

section reduction

/-- `v` carries an edge of `H`. -/
def NonIso (H : SimpleGraph V) (v : V) : Prop := ∃ u, H.Adj v u

/-- Any two non-isolated vertices are joined in `H` by a walk of length at most five. -/
def Diam5 (H : SimpleGraph V) : Prop :=
  ∀ u v, NonIso H u → NonIso H v → ∃ p : H.Walk u v, p.length ≤ 5

/-- No single vertex separates two non-isolated vertices of `H` (2-connectivity of `H` after
discarding isolated vertices; weaker than the usual notion, which also requires three vertices). -/
def TwoConn (H : SimpleGraph V) : Prop :=
  ∀ z u v, NonIso H u → NonIso H v → u ≠ z → v ≠ z → ∃ p : H.Walk u v, z ∉ p.support

variable [DecidableEq V]

lemma cycle_split {H : SimpleGraph V} {z : V} (c : H.Walk z z) (hc : c.IsCycle)
    (hlen : c.length ≤ 10) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) (huv : u ≠ v) :
    (∃ p : H.Walk u v, p.length ≤ 5) ∧ ∀ w, w ≠ u → w ≠ v → ∃ p : H.Walk u v, w ∉ p.support := by
  set c' := c.rotate u hu with hc'
  have hc'c : c'.IsCycle := hc.rotate hu
  have hc'l : c'.length ≤ 10 := by rw [hc', Walk.length_rotate]; exact hlen
  have hv' : v ∈ c'.support := by rw [hc', Walk.mem_support_rotate_iff]; exact hv
  set p1 := c'.takeUntil v hv'
  set p2 := c'.dropUntil v hv'
  have hspec : p1.append p2 = c' := Walk.take_spec c' hv'
  have hl : p1.length + p2.length = c'.length := by rw [← hspec, Walk.length_append]
  refine ⟨?_, ?_⟩
  · by_cases h : p1.length ≤ 5
    · exact ⟨p1, h⟩
    · exact ⟨p2.reverse, by rw [Walk.length_reverse]; omega⟩
  · intro w hwu hwv
    by_cases h1 : w ∈ p1.support
    · refine ⟨p2.reverse, ?_⟩
      rw [Walk.support_reverse, List.mem_reverse]
      intro h2
      have hnd := hc'c.support_nodup
      rw [← hspec, Walk.support_append] at hnd
      have e1 : p1.support = u :: p1.support.tail := by
        cases hp : p1 with
        | nil => simp
        | cons _ _ => simp
      have e2 : p2.support = v :: p2.support.tail := by
        cases hp : p2 with
        | nil => simp
        | cons _ _ => simp
      rw [e1, List.cons_append, List.tail_cons, List.nodup_append] at hnd
      have h1' : w ∈ p1.support.tail := by
        have : w ∈ u :: p1.support.tail := e1 ▸ h1
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hwu
        · exact h
      have h2' : w ∈ p2.support.tail := by
        have : w ∈ v :: p2.support.tail := e2 ▸ h2
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hwv
        · exact h
      exact hnd.2.2 w h1' w h2' rfl
    · exact ⟨p1, h1⟩

/-- **Reduction (negative.md, after the theorem).** A graph with at least two edges in which
every two distinct edges lie on a common cycle of length at most ten has diameter at most five
on its non-isolated vertices and no cut vertex there. -/
theorem diam5_twoConn_of_tenCycle {H : SimpleGraph V} (hH : TenCycleProperty H)
    (h2 : ∃ e ∈ H.edgeSet, ∃ f ∈ H.edgeSet, e ≠ f) : Diam5 H ∧ TwoConn H := by
  have key : ∀ u v, NonIso H u → NonIso H v → u ≠ v →
      ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ c.length ≤ 10 ∧ u ∈ c.support ∧
        v ∈ c.support := by
    intro u v ⟨u', hu'⟩ ⟨v', hv'⟩ huv
    by_cases hve : v = u'
    · subst hve
      obtain ⟨e, he, f, hf, hef⟩ := h2
      by_cases hee : e = s(u, v)
      · obtain ⟨z, c, hc, hl, h1, -⟩ := hH (s(u, v)) hu' f hf (hee ▸ hef)
        exact ⟨z, c, hc, hl, c.fst_mem_support_of_mem_edges h1,
          c.snd_mem_support_of_mem_edges h1⟩
      · obtain ⟨z, c, hc, hl, h1, -⟩ := hH (s(u, v)) hu' e he (Ne.symm hee)
        exact ⟨z, c, hc, hl, c.fst_mem_support_of_mem_edges h1,
          c.snd_mem_support_of_mem_edges h1⟩
    · have hne : s(u, u') ≠ s(v, v') := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact huv h
        · exact hve h.symm
      obtain ⟨z, c, hc, hl, h1, h2⟩ := hH _ hu' _ hv' hne
      exact ⟨z, c, hc, hl, c.fst_mem_support_of_mem_edges h1,
        c.fst_mem_support_of_mem_edges h2⟩
  refine ⟨?_, ?_⟩
  · intro u v hu hv
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil, by simp⟩
    · obtain ⟨z, c, hc, hl, h1, h2⟩ := key u v hu hv huv
      exact (cycle_split c hc hl h1 h2 huv).1
  · intro w u v hu hv hwu hwv
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil, by simp [Ne.symm hwu]⟩
    · obtain ⟨z, c, hc, hl, h1, h2⟩ := key u v hu hv huv
      exact (cycle_split c hc hl h1 h2 huv).2 w (Ne.symm hwu) (Ne.symm hwv)

end reduction

section core

variable {P Λ : Type*}

/-- Adjacency of the incidence graph of negative.md, Section 3: one vertex per line, `c` copies
of each point, and a line adjacent to every copy of each of its points. -/
def IncAdj (pts : Λ → Finset P) (c : ℕ) : Λ ⊕ (P × Fin c) → Λ ⊕ (P × Fin c) → Prop
  | .inl ℓ, .inr q => q.1 ∈ pts ℓ
  | .inr q, .inl ℓ => q.1 ∈ pts ℓ
  | _, _ => False

/-- The incidence graph. -/
def incGraph (pts : Λ → Finset P) (c : ℕ) : SimpleGraph (Λ ⊕ (P × Fin c)) where
  Adj := IncAdj pts c
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases u with u | u <;> rcases v with v | v <;> simp_all [IncAdj]
  loopless := by
    refine ⟨fun u h => ?_⟩
    rcases u with u | u <;> simp [IncAdj] at h

/-- Two lines meet. -/
def Meets (pts : Λ → Finset P) (ℓ ℓ' : Λ) : Prop := ∃ a, a ∈ pts ℓ ∧ a ∈ pts ℓ'

/-- The line system: lines of size `r`, linear (two lines share at most one point), and without
triangles (three distinct lines meeting pairwise in three distinct points). -/
structure LineHyp (pts : Λ → Finset P) (r : ℕ) : Prop where
  card : ∀ ℓ, (pts ℓ).card = r
  linear : ∀ ℓ ℓ' a b, a ≠ b → a ∈ pts ℓ → b ∈ pts ℓ → a ∈ pts ℓ' → b ∈ pts ℓ' → ℓ = ℓ'
  tri : ∀ ℓ1 ℓ2 ℓ3 a b c, ℓ1 ≠ ℓ2 → ℓ2 ≠ ℓ3 → ℓ1 ≠ ℓ3 → a ∈ pts ℓ1 → a ∈ pts ℓ2 →
    b ∈ pts ℓ2 → b ∈ pts ℓ3 → c ∈ pts ℓ1 → c ∈ pts ℓ3 → a = b ∨ b = c ∨ a = c

lemma inc_ll {pts : Λ → Finset P} {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (hH : H ≤ incGraph pts c) {ℓ ℓ' : Λ} (h : H.Adj (.inl ℓ) (.inl ℓ')) : False := by
  have := hH h; simp [incGraph, IncAdj] at this

lemma inc_rr {pts : Λ → Finset P} {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (hH : H ≤ incGraph pts c) {q q' : P × Fin c} (h : H.Adj (.inr q) (.inr q')) : False := by
  have := hH h; simp [incGraph, IncAdj] at this

lemma inc_lr {pts : Λ → Finset P} {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (hH : H ≤ incGraph pts c) {ℓ : Λ} {q : P × Fin c} (h : H.Adj (.inl ℓ) (.inr q)) :
    q.1 ∈ pts ℓ := by
  have := hH h; simpa [incGraph, IncAdj] using this

lemma inc_rl {pts : Λ → Finset P} {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (hH : H ≤ incGraph pts c) {ℓ : Λ} {q : P × Fin c} (h : H.Adj (.inr q) (.inl ℓ)) :
    q.1 ∈ pts ℓ := inc_lr hH h.symm

/-- In a subgraph of diameter at most five, two disjoint active lines have an active connector
(negative.md, Section 3). -/
lemma connector_of_diam5 {pts : Λ → Finset P} {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (hH : H ≤ incGraph pts c) (hD : Diam5 H) {ℓ ℓ' : Λ} (h1 : NonIso H (.inl ℓ))
    (h2 : NonIso H (.inl ℓ')) (hdisj : ¬ Meets pts ℓ ℓ') (hne : ℓ ≠ ℓ') :
    ∃ R, NonIso H (.inl R) ∧ Meets pts R ℓ ∧ Meets pts R ℓ' := by
  obtain ⟨p, hp⟩ := hD _ _ h1 h2
  cases p with
  | nil => exact absurd rfl hne
  | cons a1 p1 =>
    rename_i v1
    rcases v1 with v1 | q1
    · exact (inc_ll hH a1).elim
    cases p1 with
    | cons a2 p2 =>
      rename_i v2
      rcases v2 with R | q2
      swap
      · exact (inc_rr hH a2).elim
      cases p2 with
      | nil =>
        exact absurd ⟨q1.1, inc_lr hH a1, inc_rl hH a2⟩ hdisj
      | cons a3 p3 =>
        rename_i v3
        rcases v3 with v3 | q3
        · exact (inc_ll hH a3).elim
        cases p3 with
        | cons a4 p4 =>
          rename_i v4
          rcases v4 with R' | q4
          swap
          · exact (inc_rr hH a4).elim
          cases p4 with
          | nil =>
            exact ⟨R, ⟨_, a3⟩, ⟨q1.1, inc_rl hH a2, inc_lr hH a1⟩,
              ⟨q3.1, inc_lr hH a3, inc_rl hH a4⟩⟩
          | cons a5 p5 =>
            rename_i v5
            rcases v5 with v5 | q5
            · exact (inc_ll hH a5).elim
            cases p5 with
            | cons a6 p6 => simp only [Walk.length_cons] at hp; omega

/-- The points `z` such that `a, z` lie on one line and `z, b` on a different line
(sampling property 2 of negative.md, Section 2). -/
noncomputable def Zset [Fintype P] (pts : Λ → Finset P) (a b : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ ∃ T R, T ≠ R ∧ a ∈ pts T ∧ z ∈ pts T ∧
    z ∈ pts R ∧ b ∈ pts R)

lemma mem_Zset [Fintype P] {pts : Λ → Finset P} {a b z : P} :
    z ∈ Zset pts a b ↔ z ≠ a ∧ z ≠ b ∧ ∃ T R, T ≠ R ∧ a ∈ pts T ∧ z ∈ pts T ∧
      z ∈ pts R ∧ b ∈ pts R := by
  classical
  unfold Zset
  simp

/-- Under `TwoConn` and at least two edges, every vertex with a neighbour `z` has a second
neighbour. -/
lemma two_nbrs {H : SimpleGraph V} (hT : TwoConn H)
    (h2 : ∃ e ∈ H.edgeSet, ∃ f ∈ H.edgeSet, e ≠ f) {v z : V} (hvz : H.Adj v z) :
    ∃ w, w ≠ z ∧ H.Adj v w := by
  by_contra hno
  push Not at hno
  have honly : ∀ w, H.Adj v w → w = z := by
    intro w hw
    by_contra hwz
    exact hno w hwz hw
  obtain ⟨e, he, f, hf, hef⟩ := h2
  have hex : ∃ g ∈ H.edgeSet, g ≠ s(v, z) := by
    by_cases h : e = s(v, z)
    · exact ⟨f, hf, fun h' => hef (h.trans h'.symm)⟩
    · exact ⟨e, he, h⟩
  obtain ⟨g, hg, hgne⟩ := hex
  have hw : ∃ w, w ≠ v ∧ w ≠ z ∧ NonIso H w := by
    induction g using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at hg
      by_cases hxv : x = v
      · subst hxv
        exact absurd (by rw [honly y hg]) hgne
      by_cases hyv : y = v
      · subst hyv
        exact absurd (by rw [honly x hg.symm, Sym2.eq_swap]) hgne
      by_cases hxz : x = z
      · subst hxz
        exact ⟨y, hyv, (H.ne_of_adj hg).symm, ⟨x, hg.symm⟩⟩
      · exact ⟨x, hxv, hxz, ⟨y, hg⟩⟩
  obtain ⟨w, hwv, hwz, hwn⟩ := hw
  obtain ⟨p, hp⟩ := hT z v w ⟨z, hvz⟩ hwn (H.ne_of_adj hvz) hwz
  cases p with
  | nil => exact hwv rfl
  | cons hadj p' =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hp
    exact hp.2 (honly _ hadj ▸ Walk.start_mem_support p')

section heavy

variable [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
variable {pts : Λ → Finset P} {r : ℕ} (LH : LineHyp pts r)
variable {c : ℕ} {H : SimpleGraph (Λ ⊕ (P × Fin c))}

omit [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ] in
include LH in
lemma LineHyp.nonempty (hr : 1 ≤ r) (ℓ : Λ) : (pts ℓ).Nonempty := by
  rw [← Finset.card_pos, LH.card]; omega

/-- The active lines `𝓕` (left vertices carrying an edge of `H`). -/
noncomputable def actF (H : SimpleGraph (Λ ⊕ (P × Fin c))) : Finset Λ := by
  classical
  exact Finset.univ.filter (fun ℓ => NonIso H (.inl ℓ))

omit [Fintype P] [DecidableEq P] [DecidableEq Λ] in
lemma mem_actF {ℓ : Λ} : ℓ ∈ actF H ↔ NonIso H (.inl ℓ) := by
  classical
  unfold actF; simp

/-- `d_𝓕(a)`: the number of active lines through `a`. -/
noncomputable def dF (H : SimpleGraph (Λ ⊕ (P × Fin c))) (pts : Λ → Finset P) (a : P) : ℕ :=
  ((actF H).filter (fun ℓ => a ∈ pts ℓ)).card

omit [Fintype P] [DecidableEq P] [DecidableEq Λ] in
include LH in
lemma conn_actF (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {ℓ ℓ' : Λ}
    (h1 : ℓ ∈ actF H) (h2 : ℓ' ∈ actF H) (hdisj : ¬ Meets pts ℓ ℓ') :
    ∃ R ∈ actF H, Meets pts R ℓ ∧ Meets pts R ℓ' := by
  have hne : ℓ ≠ ℓ' := by
    rintro rfl
    obtain ⟨a, ha⟩ := LH.nonempty hr ℓ
    exact hdisj ⟨a, ha, ha⟩
  rw [mem_actF] at h1 h2
  obtain ⟨R, hR, h3, h4⟩ := connector_of_diam5 hH hD h1 h2 hdisj hne
  exact ⟨R, mem_actF.mpr hR, h3, h4⟩

include LH in
/-- **Claim 1** of negative.md, Section 3. -/
lemma claim1 (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {B θ : ℝ}
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    {a : P} (ha : θ ≤ dF H pts a) {L : Λ} (hL : L ∈ actF H) (haL : a ∉ pts L) :
    ∃ T ∈ actF H, a ∈ pts T ∧ Meets pts T L := by
  by_contra hno
  push Not at hno
  set Fa := (actF H).filter (fun ℓ => a ∈ pts ℓ) with hFa
  obtain ⟨p0, -⟩ := LH.nonempty hr L
  have hdata : ∀ T, ∃ b z, T ∈ Fa → (b ∈ pts L ∧ z ∈ Zset pts a b ∧ z ∈ pts T) := by
    intro T
    by_cases hT : T ∈ Fa
    swap
    · exact ⟨p0, p0, fun h => absurd h hT⟩
    rw [hFa, Finset.mem_filter] at hT
    have hTL : ¬ Meets pts T L := hno T hT.1 hT.2
    obtain ⟨R, hR, ⟨z, hzR, hzT⟩, ⟨b, hbR, hbL⟩⟩ := conn_actF LH hr hH hD hT.1 hL hTL
    have haR : a ∉ pts R := fun h => hno R hR h ⟨b, hbR, hbL⟩
    refine ⟨b, z, fun _ => ⟨hbL, mem_Zset.mpr ⟨?_, ?_, T, R, ?_, hT.2, hzT, hzR, hbR⟩, hzT⟩⟩
    · rintro rfl; exact haR hzR
    · rintro rfl; exact hTL ⟨z, hzT, hbL⟩
    · rintro rfl; exact hTL ⟨b, hbR, hbL⟩
  choose bf zf hdat using hdata
  have hbf : ∀ T ∈ Fa, bf T ∈ pts L := fun T hT => (hdat T hT).1
  have hzf : ∀ T ∈ Fa, zf T ∈ Zset pts a (bf T) := fun T hT => (hdat T hT).2.1
  have hzT : ∀ T ∈ Fa, zf T ∈ pts T := fun T hT => (hdat T hT).2.2
  have hinj : Set.InjOn (fun T => (⟨bf T, zf T⟩ : Σ _ : P, P)) Fa := by
    intro T hT T' hT' heq
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨-, hz⟩ := heq
    have hz' : zf T = zf T' := eq_of_heq hz
    have hTa : a ∈ pts T := (Finset.mem_filter.mp hT).2
    have hT'a : a ∈ pts T' := (Finset.mem_filter.mp hT').2
    have hza : zf T ≠ a := (mem_Zset.mp (hzf T hT)).1
    exact LH.linear T T' a (zf T) (Ne.symm hza) hTa (hzT T hT) hT'a (hz' ▸ hzT T' hT')
  have hsub : Fa.image (fun T => (⟨bf T, zf T⟩ : Σ _ : P, P)) ⊆
      (pts L).sigma (fun b => Zset pts a b) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨T, hT, rfl⟩ := hx
    exact Finset.mem_sigma.mpr ⟨hbf T hT, hzf T hT⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_sigma] at hcard
  have hlt : ((∑ b ∈ pts L, (Zset pts a b).card : ℕ) : ℝ) < r * B := by
    rw [Nat.cast_sum]
    have : ∑ b ∈ pts L, ((Zset pts a b).card : ℝ) < ∑ _b ∈ pts L, B :=
      Finset.sum_lt_sum_of_nonempty (LH.nonempty hr L) (fun b hb =>
        hP2 a b (by rintro rfl; exact haL hb))
    rwa [Finset.sum_const, LH.card, nsmul_eq_mul] at this
  have : (Fa.card : ℝ) < θ := by
    have h1 : (Fa.card : ℝ) ≤ ((∑ b ∈ pts L, (Zset pts a b).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    linarith
  exact absurd ha (not_le.mpr this)

include LH in
/-- **Claim 2** of negative.md, Section 3. -/
lemma claim2 (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {B θ : ℝ}
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    {a b : P} (ha : θ ≤ dF H pts a) (hb : θ ≤ dF H pts b) (hab : a ≠ b) :
    ∃ T ∈ actF H, a ∈ pts T ∧ b ∈ pts T := by
  by_contra hno
  push Not at hno
  set Fa := (actF H).filter (fun ℓ => a ∈ pts ℓ) with hFa
  have hdata : ∀ T, ∃ z, T ∈ Fa → (z ∈ Zset pts a b ∧ z ∈ pts T) := by
    intro T
    by_cases hT : T ∈ Fa
    swap
    · exact ⟨a, fun h => absurd h hT⟩
    rw [hFa, Finset.mem_filter] at hT
    have hbT : b ∉ pts T := hno T hT.1 hT.2
    obtain ⟨T', hT', hbT', ⟨z, hzT', hzT⟩⟩ := claim1 LH hr hH hD hP2 hrB hb hT.1 hbT
    refine ⟨z, fun _ => ⟨mem_Zset.mpr ⟨?_, ?_, T, T', ?_, hT.2, hzT, hzT', hbT'⟩, hzT⟩⟩
    · rintro rfl; exact hno T' hT' hzT' hbT'
    · rintro rfl; exact hbT hzT
    · rintro rfl; exact hbT hbT'
  choose zf hdat using hdata
  have hinj : Set.InjOn zf Fa := by
    intro T hT T' hT' heq
    have hTa : a ∈ pts T := (Finset.mem_filter.mp hT).2
    have hT'a : a ∈ pts T' := (Finset.mem_filter.mp hT').2
    have hza : zf T ≠ a := (mem_Zset.mp (hdat T hT).1).1
    exact LH.linear T T' a (zf T) (Ne.symm hza) hTa (hdat T hT).2 hT'a
      (heq ▸ (hdat T' hT').2)
  have hsub : Fa.image zf ⊆ Zset pts a b := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨T, hT, rfl⟩ := hx
    exact (hdat T hT).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hB := hP2 a b hab
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.cast_nonneg _) hB
  have hBθ : B ≤ θ := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have : (Fa.card : ℝ) < θ := by
    have h1 : (Fa.card : ℝ) ≤ (Zset pts a b).card := by exact_mod_cast hcard
    linarith
  exact absurd ha (not_le.mpr this)

include LH in
/-- Three heavy points are collinear on the line through two of them. -/
lemma heavy_collinear (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {B θ : ℝ}
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    {a b x : P} (ha : θ ≤ dF H pts a) (hb : θ ≤ dF H pts b) (hx : θ ≤ dF H pts x)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) {T : Λ} (haT : a ∈ pts T) (hbT : b ∈ pts T) :
    x ∈ pts T := by
  by_contra hxT
  obtain ⟨T1, -, ha1, hx1⟩ := claim2 LH hr hH hD hP2 hrB ha hx hax
  obtain ⟨T2, -, hb2, hx2⟩ := claim2 LH hr hH hD hP2 hrB hb hx hbx
  have h1 : T ≠ T1 := by rintro rfl; exact hxT hx1
  have h2 : T ≠ T2 := by rintro rfl; exact hxT hx2
  have h12 : T1 ≠ T2 := by
    rintro rfl
    exact h1 (LH.linear T T1 a b hab haT hbT ha1 hb2)
  rcases LH.tri T T1 T2 a x b h1 h12 h2 haT ha1 hx1 hx2 hbT hb2 with h | h | h
  · exact hax h
  · exact hbx h.symm
  · exact hab h

include LH in
/-- A non-heavy point lies on at most one active line containing a heavy point
(negative.md, Section 4). -/
lemma nonheavy_unique (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {B θ : ℝ}
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    {a : P} (ha : ¬ θ ≤ dF H pts a) {T1 T2 : Λ} (h1 : a ∈ pts T1) (h2 : a ∈ pts T2)
    {x1 x2 : P} (hx1 : θ ≤ dF H pts x1) (hx2 : θ ≤ dF H pts x2) (hx1T : x1 ∈ pts T1)
    (hx2T : x2 ∈ pts T2) : T1 = T2 := by
  have hax1 : a ≠ x1 := by rintro rfl; exact ha hx1
  have hax2 : a ≠ x2 := by rintro rfl; exact ha hx2
  by_cases hx : x1 = x2
  · subst hx
    exact LH.linear T1 T2 a x1 hax1 h1 hx1T h2 hx2T
  obtain ⟨L, -, hL1, hL2⟩ := claim2 LH hr hH hD hP2 hrB hx1 hx2 hx
  by_contra h12
  by_cases hL1' : L = T1
  · subst hL1'
    exact h12 (LH.linear L T2 a x2 hax2 h1 hL2 h2 hx2T)
  by_cases hL2' : L = T2
  · subst hL2'
    exact h12 (LH.linear T1 L a x1 hax1 h1 hx1T h2 hL1)
  rcases LH.tri T1 T2 L a x2 x1 h12 (Ne.symm hL2') (Ne.symm hL1') h1 h2 hx2T hL2 hx1T hL1
    with h | h | h
  · exact hax2 h
  · exact hx (h.symm)
  · exact hax1 h

omit [Fintype P] in
include LH in
/-- The separation step of Claim 3: if every active line meets `L0`, a walk in `H` avoiding
`L0` and starting at an active line through `a ∈ L0` only visits lines through `a`. -/
lemma sep_walk {L0 : Λ} (hall : ∀ ℓ ∈ actF H, Meets pts ℓ L0) {a : P} (haL0 : a ∈ pts L0)
    (hH : H ≤ incGraph pts c) :
    ∀ {u v} (p : H.Walk u v), Sum.inl L0 ∉ p.support →
      (∀ ℓ, u = .inl ℓ → a ∈ pts ℓ) →
      (∀ q, u = .inr q → ∃ ℓ, ℓ ∈ actF H ∧ ℓ ≠ L0 ∧ a ∈ pts ℓ ∧ q.1 ∈ pts ℓ) →
      (∀ ℓ, v = .inl ℓ → a ∈ pts ℓ) := by
  intro u v p
  induction p with
  | nil => intro _ h1 _; exact h1
  | @cons x y w hxy p ih =>
    intro hsup h1 h2
    rw [Walk.support_cons, List.mem_cons, not_or] at hsup
    apply ih hsup.2
    · intro ℓ' hy
      subst hy
      rcases x with ℓ | q
      · exact (inc_ll hH hxy).elim
      obtain ⟨ℓ, hℓ, hℓL0, haℓ, hqℓ⟩ := h2 q rfl
      have hq' : q.1 ∈ pts ℓ' := inc_rl hH hxy
      have hℓ'L0 : ℓ' ≠ L0 := by
        rintro rfl; exact hsup.2 (Walk.start_mem_support p)
      by_cases hle : ℓ = ℓ'
      · exact hle ▸ haℓ
      obtain ⟨x, hxℓ', hxL0⟩ := hall ℓ' (mem_actF.mpr ⟨_, hxy.symm⟩)
      rcases LH.tri ℓ ℓ' L0 q.1 x a hle hℓ'L0 hℓL0 hqℓ hq' hxℓ' hxL0 haℓ haL0 with h | h | h
      · subst h
        by_cases hqa : q.1 = a
        · exact hqa ▸ hq'
        exact absurd (LH.linear ℓ L0 q.1 a hqa hqℓ haℓ hxL0 haL0) hℓL0
      · exact h ▸ hxℓ'
      · exact h ▸ hq'
    · intro q hy
      subst hy
      rcases x with ℓ | q'
      swap
      · exact (inc_rr hH hxy).elim
      have hne : ℓ ≠ L0 := by rintro rfl; exact hsup.1 rfl
      exact ⟨ℓ, mem_actF.mpr ⟨_, hxy⟩, hne, h1 ℓ rfl, inc_lr hH hxy⟩

open Classical in
include LH in
/-- **Claim 3** of negative.md, Section 3: there are at most `C` heavy points. -/
lemma claim3 (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) (hT : TwoConn H)
    {B θ : ℝ} {C : ℕ} (hC : 1 ≤ C) (hθ : 1 < θ)
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    (hP3 : ∀ L L', ¬ Meets pts L L' →
      (Finset.univ.filter (fun R => Meets pts R L ∧ Meets pts R L')).card ≤ C) :
    (Finset.univ.filter (fun a => θ ≤ (dF H pts a : ℝ))).card ≤ C := by
  classical
  set Hv := Finset.univ.filter (fun a => θ ≤ (dF H pts a : ℝ)) with hHv
  by_contra hlt
  push Not at hlt
  have h2 : 1 < Hv.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  have ha' : θ ≤ (dF H pts a : ℝ) := (Finset.mem_filter.mp ha).2
  have hb' : θ ≤ (dF H pts b : ℝ) := (Finset.mem_filter.mp hb).2
  obtain ⟨L0, hL0, haL0, hbL0⟩ := claim2 LH hr hH hD hP2 hrB ha' hb' hab
  -- every heavy point lies on `L0`
  have honL0 : ∀ x ∈ Hv, x ∈ pts L0 := by
    intro x hx
    have hx' : θ ≤ (dF H pts x : ℝ) := (Finset.mem_filter.mp hx).2
    by_cases hxa : x = a
    · exact hxa ▸ haL0
    by_cases hxb : x = b
    · exact hxb ▸ hbL0
    exact heavy_collinear LH hr hH hD hP2 hrB ha' hb' hx' hab (Ne.symm hxa) (Ne.symm hxb)
      haL0 hbL0
  by_cases hall : ∀ ℓ ∈ actF H, Meets pts ℓ L0
  · -- separation contradicts 2-connectivity
    have hsecond : ∀ x, θ ≤ (dF H pts x : ℝ) → ∃ T ∈ actF H, T ≠ L0 ∧ x ∈ pts T := by
      intro x hx
      have h1 : 1 < dF H pts x := by
        have : (1 : ℝ) < dF H pts x := lt_of_lt_of_le hθ hx
        exact_mod_cast this
      obtain ⟨T1, hT1, T2, hT2, h12⟩ := Finset.one_lt_card.mp h1
      rw [Finset.mem_filter] at hT1 hT2
      by_cases h : T1 = L0
      · exact ⟨T2, hT2.1, fun h' => h12 (h.trans h'.symm), hT2.2⟩
      · exact ⟨T1, hT1.1, h, hT1.2⟩
    obtain ⟨Ta, hTa, hTaL0, haTa⟩ := hsecond a ha'
    obtain ⟨Tb, hTb, hTbL0, hbTb⟩ := hsecond b hb'
    obtain ⟨p, hp⟩ := hT (.inl L0) (.inl Ta) (.inl Tb) (mem_actF.mp hTa) (mem_actF.mp hTb)
      (fun h => hTaL0 (Sum.inl_injective h)) (fun h => hTbL0 (Sum.inl_injective h))
    have := sep_walk LH hall haL0 hH p hp (fun ℓ h => Sum.inl_injective h ▸ haTa)
      (fun q h => (Sum.inl_ne_inr h).elim) Tb rfl
    exact hTbL0 (LH.linear Tb L0 a b hab this hbTb haL0 hbL0)
  · push Not at hall
    obtain ⟨L, hL, hLL0⟩ := hall
    have hdata : ∀ x, ∃ T, x ∈ Hv → (T ∈ actF H ∧ x ∈ pts T ∧ Meets pts T L) := by
      intro x
      by_cases hx : x ∈ Hv
      · have hxL : x ∉ pts L := fun h => hLL0 ⟨x, h, honL0 x hx⟩
        obtain ⟨T, hT, hxT, hm⟩ := claim1 LH hr hH hD hP2 hrB (Finset.mem_filter.mp hx).2 hL hxL
        exact ⟨T, fun _ => ⟨hT, hxT, hm⟩⟩
      · exact ⟨L, fun h => absurd h hx⟩
    choose Tf hTf using hdata
    have hinj : Set.InjOn Tf Hv := by
      intro x hx y hy hxy
      by_contra hne
      have hT : Tf x = L0 := LH.linear _ _ x y hne (hTf x hx).2.1 (hxy ▸ (hTf y hy).2.1)
        (honL0 x hx) (honL0 y hy)
      obtain ⟨z, hz1, hz2⟩ := (hTf x hx).2.2
      exact hLL0 ⟨z, hz2, hT ▸ hz1⟩
    have hsub : Hv.image Tf ⊆
        Finset.univ.filter (fun R => Meets pts R L ∧ Meets pts R L0) := by
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨x, hx, rfl⟩ := hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hTf x hx).2.2,
        ⟨x, (hTf x hx).2.1, honL0 x hx⟩⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h3
    have h4 := hP3 L L0 hLL0
    omega

open Classical in
include LH in
/-- Few active lines contain no heavy point (negative.md, Section 3, via property 4). -/
lemma few_noheavy (hr : 1 ≤ r) (hH : H ≤ incGraph pts c) (hD : Diam5 H) {θ : ℝ} {K4 : ℕ}
    (hθ : 0 ≤ θ)
    (hP4 : ∀ Fam : Finset Λ, Fam.card = K4 →
      (∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') →
      ∃ L ∈ Fam, ∃ L' ∈ Fam, L ≠ L' ∧ ¬ ∃ R, Meets pts R L ∧ Meets pts R L') :
    (((actF H).filter (fun ℓ => ∀ a ∈ pts ℓ, ¬ θ ≤ (dF H pts a : ℝ))).card : ℝ) ≤
      K4 * r * θ := by
  set Fams := (actF H).powerset.filter
    (fun M => ∀ L ∈ M, ∀ L' ∈ M, L ≠ L' → ¬ Meets pts L L') with hFams
  have hne : Fams.Nonempty := ⟨∅, by simp [hFams]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image Fams Finset.card hne
  rw [hFams, Finset.mem_filter, Finset.mem_powerset] at hM
  have hMK : M.card < K4 := by
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨L, hL, L', hL', hLL', hno⟩ := hP4 t htc
      (fun L hL L' hL' h => hM.2 L (ht hL) L' (ht hL') h)
    obtain ⟨R, -, h1, h2⟩ := conn_actF LH hr hH hD (hM.1 (ht hL)) (hM.1 (ht hL'))
      (hM.2 L (ht hL) L' (ht hL') hLL')
    exact hno ⟨R, h1, h2⟩
  have hmeet : ∀ ℓ ∈ actF H, ∃ L ∈ M, Meets pts ℓ L := by
    intro ℓ hℓ
    by_contra hno
    push Not at hno
    have hℓM : ℓ ∉ M := by
      intro h
      obtain ⟨a, ha⟩ := LH.nonempty hr ℓ
      exact hno ℓ h ⟨a, ha, ha⟩
    have hins : insert ℓ M ∈ Fams := by
      rw [hFams, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hℓ hM.1, ?_⟩
      intro L hL L' hL' hLL'
      rw [Finset.mem_insert] at hL hL'
      rcases hL with rfl | hL <;> rcases hL' with rfl | hL'
      · exact absurd rfl hLL'
      · exact hno L' hL'
      · intro h
        obtain ⟨a, h1, h2⟩ := h
        exact hno L hL ⟨a, h2, h1⟩
      · exact hM.2 L hL L' hL' hLL'
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hℓM] at this
    omega
  set U := M.biUnion pts with hU
  have hUc : U.card ≤ M.card * r := by
    calc U.card ≤ ∑ L ∈ M, (pts L).card := Finset.card_biUnion_le
      _ = M.card * r := by simp [LH.card]
  set U' := U.filter (fun u => ¬ θ ≤ (dF H pts u : ℝ)) with hU'
  have hsub : (actF H).filter (fun ℓ => ∀ a ∈ pts ℓ, ¬ θ ≤ (dF H pts a : ℝ)) ⊆
      U'.biUnion (fun u => (actF H).filter (fun ℓ => u ∈ pts ℓ)) := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    obtain ⟨L, hL, a, haℓ, haL⟩ := hmeet ℓ hℓ.1
    rw [Finset.mem_biUnion]
    refine ⟨a, ?_, Finset.mem_filter.mpr ⟨hℓ.1, haℓ⟩⟩
    rw [hU', Finset.mem_filter, hU, Finset.mem_biUnion]
    exact ⟨⟨L, hL, haL⟩, hℓ.2 a haℓ⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((∑ u ∈ U', ((actF H).filter (fun ℓ => u ∈ pts ℓ)).card : ℕ) : ℝ) ≤
      U'.card * θ := by
    rw [Nat.cast_sum]
    calc ∑ u ∈ U', (((actF H).filter (fun ℓ => u ∈ pts ℓ)).card : ℝ)
        ≤ ∑ _u ∈ U', θ := by
          apply Finset.sum_le_sum
          intro u hu
          have := (Finset.mem_filter.mp hu).2
          unfold dF at this
          exact le_of_lt (not_le.mp this)
      _ = U'.card * θ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (U'.card : ℝ) ≤ K4 * r := by
    have : U'.card ≤ K4 * r :=
      (Finset.card_filter_le _ _).trans (hUc.trans (Nat.mul_le_mul_right _ hMK.le))
    exact_mod_cast this
  have h1' : (((actF H).filter (fun ℓ => ∀ a ∈ pts ℓ, ¬ θ ≤ (dF H pts a : ℝ))).card : ℝ) ≤
      ((∑ u ∈ U', ((actF H).filter (fun ℓ => u ∈ pts ℓ)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  calc _ ≤ _ := h1'
    _ ≤ U'.card * θ := h2
    _ ≤ K4 * r * θ := mul_le_mul_of_nonneg_right h3 hθ

open Classical in
omit [Fintype P] [DecidableEq P] [DecidableEq Λ] in
/-- Counting edges of `H` through left-to-right incidences. -/
lemma edges_le_incidences [Fintype P] (hH : H ≤ incGraph pts c) :
    H.edgeSet.ncard ≤ ((Finset.univ : Finset (Λ × (P × Fin c))).filter
      (fun x : Λ × (P × Fin c) => H.Adj (.inl x.1) (.inr x.2))).card := by
  set A := (Finset.univ : Finset (Λ × (P × Fin c))).filter
      (fun x : Λ × (P × Fin c) => H.Adj (.inl x.1) (.inr x.2))
  set f : Λ × (P × Fin c) → Sym2 (Λ ⊕ (P × Fin c)) := fun x => s(Sum.inl x.1, Sum.inr x.2)
    with hf
  have hsub : H.edgeSet ⊆ ↑(A.image f) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [Finset.coe_image, Set.mem_image]
      rcases x with ℓ | q <;> rcases y with ℓ' | q'
      · exact (inc_ll hH he).elim
      · exact ⟨(ℓ, q'), by simpa [A] using he, rfl⟩
      · exact ⟨(ℓ', q), by simpa [A] using he.symm, Sym2.eq_swap⟩
      · exact (inc_rr hH he).elim
  calc H.edgeSet.ncard ≤ (↑(A.image f) : Set (Sym2 (Λ ⊕ (P × Fin c)))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (A.image f).card := Set.ncard_coe_finset _
    _ ≤ A.card := Finset.card_image_le

open Classical in
include LH in
/-- **Deterministic core of the negative direction** (negative.md, Sections 3-4).  For a
linear triangle-free family of lines of size `r` satisfying the sampling properties 1-4 of
Section 2 (as hypotheses `hP1`-`hP4`, with heavy threshold `θ`), every subgraph `H` of the
incidence graph with diameter at most five and no cut vertex has
`e(H) ≤ c (C D₂ + 2 r (K₄ r θ))`.  The hypothesis `hP4` is satisfiable only when `2 ≤ K4`
(the intended value is `K4 = r^3`), so the statement is vacuous for `K4 ≤ 1`. -/
theorem negative_core (hr : 1 ≤ r) {B θ : ℝ} {C D2 K4 : ℕ} (hC : 1 ≤ C) (hθ : 1 < θ)
    (hP1 : ∀ a, (Finset.univ.filter (fun ℓ => a ∈ pts ℓ)).card ≤ D2)
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    (hP3 : ∀ L L', ¬ Meets pts L L' →
      (Finset.univ.filter (fun R => Meets pts R L ∧ Meets pts R L')).card ≤ C)
    (hP4 : ∀ Fam : Finset Λ, Fam.card = K4 →
      (∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') →
      ∃ L ∈ Fam, ∃ L' ∈ Fam, L ≠ L' ∧ ¬ ∃ R, Meets pts R L ∧ Meets pts R L')
    (h1 : 1 ≤ c * (C * D2))
    (hH : H ≤ incGraph pts c) (hD : Diam5 H) (hT : TwoConn H) :
    (H.edgeSet.ncard : ℝ) ≤ c * (C * D2 + 2 * r * (K4 * r * θ)) := by
  have hθ0 : 0 ≤ θ := by linarith
  have hextra : (0 : ℝ) ≤ c * (2 * r * (K4 * r * θ)) := by positivity
  by_cases h2 : ∃ e ∈ H.edgeSet, ∃ f ∈ H.edgeSet, e ≠ f
  swap
  · push Not at h2
    have : H.edgeSet.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr h2
    have h1' : (1 : ℝ) ≤ c * (C * D2) := by exact_mod_cast h1
    have : (H.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith
  set heavy : P → Prop := fun a => θ ≤ (dF H pts a : ℝ) with hheavy
  set used : P → Prop := fun q => ∃ i, NonIso H (.inr (q, i)) with hused
  set I := (actF H ×ˢ (Finset.univ : Finset P)).filter (fun x => x.2 ∈ pts x.1 ∧ used x.2)
    with hI
  set I1 := I.filter (fun x => heavy x.2) with hI1
  set I2 := I.filter (fun x => ¬ heavy x.2 ∧ ∀ a ∈ pts x.1, ¬ heavy a) with hI2
  set I3 := I.filter (fun x => ¬ heavy x.2 ∧ ¬ ∀ a ∈ pts x.1, ¬ heavy a) with hI3
  -- edges versus incidences
  have hE : H.edgeSet.ncard ≤ I.card * c := by
    refine (edges_le_incidences hH).trans ?_
    calc _ ≤ (I ×ˢ (Finset.univ : Finset (Fin c))).card := by
          apply Finset.card_le_card_of_injOn (fun x => ((x.1, x.2.1), x.2.2))
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ,
              and_true, Finset.mem_coe, hI, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨mem_actF.mpr ⟨_, hx⟩, Finset.mem_univ _⟩, inc_lr hH hx, x.2.2, _, hx.symm⟩
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext hxy.1.1 (Prod.ext hxy.1.2 hxy.2)
      _ = I.card * c := by simp
  have hsplit : I.card ≤ I1.card + I2.card + I3.card := by
    have : I ⊆ I1 ∪ I2 ∪ I3 := by
      intro x hx
      simp only [hI1, hI2, hI3, Finset.mem_union, Finset.mem_filter]
      tauto
    exact (Finset.card_le_card this).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- heavy incidences
  have hB1 : I1.card ≤ D2 * C := by
    refine (Finset.card_le_mul_card_image (f := (Prod.snd : Λ × P → P)) I1 D2 ?_).trans (Nat.mul_le_mul_left _ ?_)
    · intro q _
      refine le_trans ?_ (hP1 q)
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, hI1, hI, Finset.mem_filter] at hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact hx.2 ▸ hx.1.1.2.1
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext hxy (hx.2.trans hy.2.symm)
    · refine le_trans (Finset.card_le_card ?_) (claim3 LH hr hH hD hT hC hθ hP2 hrB hP3)
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  -- incidences with lines carrying no heavy point
  have hB2 : I2.card ≤ r *
      ((actF H).filter (fun ℓ => ∀ a ∈ pts ℓ, ¬ θ ≤ (dF H pts a : ℝ))).card := by
    refine (Finset.card_le_mul_card_image (f := (Prod.fst : Λ × P → Λ)) I2 r ?_).trans (Nat.mul_le_mul_left _ ?_)
    · intro ℓ _
      rw [← LH.card ℓ]
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, hI2, hI, Finset.mem_filter] at hx
        exact hx.2 ▸ hx.1.1.2.1
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext (hx.2.trans hy.2.symm) hxy
    · apply Finset.card_le_card
      intro ℓ hℓ
      rw [Finset.mem_image] at hℓ
      obtain ⟨x, hx, rfl⟩ := hℓ
      simp only [hI2, hI, Finset.mem_filter, Finset.mem_product] at hx
      exact Finset.mem_filter.mpr ⟨hx.1.1.1, hx.2.2⟩
  -- the remaining incidences inject into the previous ones
  have hB3 : I3.card ≤ I2.card := by
    refine le_trans ?_ (Finset.card_image_le (s := I2) (f := (Prod.snd : Λ × P → P)))
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro x hx
      rw [Finset.mem_coe, hI3, Finset.mem_filter, hI, Finset.mem_filter,
        Finset.mem_product] at hx
      obtain ⟨⟨⟨hℓ, -⟩, hq, i, w, hw⟩, hnh, hL⟩ := hx
      rcases w with ℓ1 | q'
      swap
      · exact (inc_rr hH hw).elim
      obtain ⟨w2, hw2ne, hw2⟩ := two_nbrs hT h2 hw
      rcases w2 with ℓ2 | q''
      swap
      · exact (inc_rr hH hw2).elim
      have hq1 := inc_rl hH hw
      have hq2 := inc_rl hH hw2
      rw [Finset.mem_coe, Finset.mem_image]
      by_cases hn1 : ∀ a ∈ pts ℓ1, ¬ heavy a
      · exact ⟨(ℓ1, x.2), by
          simp only [hI2, hI, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨mem_actF.mpr ⟨_, hw.symm⟩, Finset.mem_univ _⟩, hq1, i, _, hw⟩, hnh, hn1⟩,
          rfl⟩
      by_cases hn2 : ∀ a ∈ pts ℓ2, ¬ heavy a
      · exact ⟨(ℓ2, x.2), by
          simp only [hI2, hI, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨mem_actF.mpr ⟨_, hw2.symm⟩, Finset.mem_univ _⟩, hq2, i, _, hw2⟩, hnh, hn2⟩,
          rfl⟩
      push Not at hn1 hn2
      obtain ⟨a1, ha1, hh1⟩ := hn1
      obtain ⟨a2, ha2, hh2⟩ := hn2
      exact absurd (congrArg Sum.inl (nonheavy_unique LH hr hH hD hP2 hrB hnh hq1 hq2 hh1 hh2
        ha1 ha2)).symm hw2ne
    · intro x hx y hy hxy
      rw [Finset.mem_coe, hI3, Finset.mem_filter, hI, Finset.mem_filter] at hx hy
      push Not at hx hy
      obtain ⟨a1, ha1, hh1⟩ := hx.2.2
      obtain ⟨a2, ha2, hh2⟩ := hy.2.2
      have : x.1 = y.1 := nonheavy_unique LH hr hH hD hP2 hrB hx.2.1 hx.1.2.1
        (hxy ▸ hy.1.2.1) hh1 hh2 ha1 ha2
      exact Prod.ext this hxy
  have hNH := few_noheavy LH hr hH hD hθ0 hP4
  -- assemble
  have hE' : (H.edgeSet.ncard : ℝ) ≤ c * (I1.card + I2.card + I3.card) := by
    have : H.edgeSet.ncard ≤ c * (I1.card + I2.card + I3.card) := by
      rw [mul_comm]; exact hE.trans (Nat.mul_le_mul_right _ hsplit)
    exact_mod_cast this
  have hB1' : (I1.card : ℝ) ≤ C * D2 := by
    have : I1.card ≤ C * D2 := by rw [mul_comm]; exact hB1
    exact_mod_cast this
  have hB2' : (I2.card : ℝ) ≤ r * (K4 * r * θ) := by
    have : (I2.card : ℝ) ≤ r *
        (((actF H).filter (fun ℓ => ∀ a ∈ pts ℓ, ¬ θ ≤ (dF H pts a : ℝ))).card : ℝ) := by
      exact_mod_cast hB2
    exact this.trans (mul_le_mul_of_nonneg_left hNH (Nat.cast_nonneg _))
  have hB3' : (I3.card : ℝ) ≤ I2.card := by exact_mod_cast hB3
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  calc (H.edgeSet.ncard : ℝ) ≤ c * (I1.card + I2.card + I3.card) := hE'
    _ ≤ c * (C * D2 + 2 * r * (K4 * r * θ)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      linarith

open Classical in
include LH in
/-- **Conditional negative bound for ten-cycle subgraphs** (negative.md, Sections 3-4,
combined with the reduction of Section 3): under the sampling properties `hP1`-`hP4`, every
subgraph `H` of the incidence graph in which every two edges lie on a common cycle of length at
most ten satisfies `e(H) ≤ c (C D₂ + 2 r (K₄ r θ))`.  With the paper's parameters
`c = D/r`, `D₂ = 2D`, `C = 10k²`, `K₄ = r³`, `θ = D/r⁷` this is `(2CD + 2D/r²) D/r`. -/
theorem negative_core_tenCycle (hr : 1 ≤ r) {B θ : ℝ} {C D2 K4 : ℕ} (hC : 1 ≤ C)
    (hθ : 1 < θ)
    (hP1 : ∀ a, (Finset.univ.filter (fun ℓ => a ∈ pts ℓ)).card ≤ D2)
    (hP2 : ∀ a b, a ≠ b → ((Zset pts a b).card : ℝ) < B) (hrB : (r : ℝ) * B ≤ θ)
    (hP3 : ∀ L L', ¬ Meets pts L L' →
      (Finset.univ.filter (fun R => Meets pts R L ∧ Meets pts R L')).card ≤ C)
    (hP4 : ∀ Fam : Finset Λ, Fam.card = K4 →
      (∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') →
      ∃ L ∈ Fam, ∃ L' ∈ Fam, L ≠ L' ∧ ¬ ∃ R, Meets pts R L ∧ Meets pts R L')
    (h1 : 1 ≤ c * (C * D2))
    (hH : H ≤ incGraph pts c) (hTen : TenCycleProperty H) :
    (H.edgeSet.ncard : ℝ) ≤ c * (C * D2 + 2 * r * (K4 * r * θ)) := by
  by_cases h2 : ∃ e ∈ H.edgeSet, ∃ f ∈ H.edgeSet, e ≠ f
  · obtain ⟨hD, hT⟩ := diam5_twoConn_of_tenCycle hTen h2
    exact negative_core LH hr hC hθ hP1 hP2 hrB hP3 hP4 h1 hH hD hT
  · push Not at h2
    have hθ0 : 0 ≤ θ := by linarith
    have hextra : (0 : ℝ) ≤ c * (2 * r * (K4 * r * θ)) := by positivity
    have : H.edgeSet.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr h2
    have h1' : (1 : ℝ) ≤ c * (C * D2) := by exact_mod_cast h1
    have : (H.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith

end heavy

end core

end DukeErdosRodlTenCycles
