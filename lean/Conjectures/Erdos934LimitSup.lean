import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

namespace Erdos934LimitSup

open SimpleGraph Filter Topology

/-! ## Definitions -/

/-- Every vertex of `G` has at most `d` neighbours. -/
def MaxDegLE {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard ≤ d

/-- `F` is a set of edges of `G` at pairwise distance at most `t` in the line graph `L(G)`,
measured in the whole line graph; i.e. `F` is a clique of `L(G)^t`. -/
def IsLineClique {V : Type*} (G : SimpleGraph V) (t : ℕ) (F : Set G.edgeSet) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, G.lineGraph.edist e f ≤ t

/-- Edge counts of finite simple graphs of maximum degree at most `d` whose line graph has
diameter at most `t`. -/
def edgeCounts (t d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    MaxDegLE G d ∧ G.lineGraph.ediam ≤ t ∧ G.edgeSet.ncard = n}

/-- `m t d`: the maximum number of edges of a finite simple graph of maximum degree at most `d`
whose line graph has diameter at most `t` (so `h_t(d) = m t d + 1`). -/
noncomputable def m (t d : ℕ) : ℕ := sSup (edgeCounts t d)

/-- Sizes of marked edge sets forming a clique in `L(G)^t`, for finite `G` of maximum degree
at most `d`. -/
def markedCounts (t d : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (F : Set G.edgeSet),
    MaxDegLE G d ∧ IsLineClique G t F ∧ F.ncard = n}

/-- `M t d`: the maximum clique number of `L(G)^t` over finite simple graphs `G` of maximum
degree at most `d`. -/
noncomputable def M (t d : ℕ) : ℕ := sSup (markedCounts t d)

/-! ## Endpoint walks -/

section Walks

variable {V : Type*} {G : SimpleGraph V}

/-- There is a walk with exactly `k` steps from an endpoint of `e` to an endpoint of `f`. -/
def EW (G : SimpleGraph V) (k : ℕ) (e f : Sym2 V) : Prop :=
  ∃ x y, x ∈ e ∧ y ∈ f ∧ ∃ p : G.Walk x y, p.length = k

lemma sym2_exists_mem (z : Sym2 V) : ∃ x, x ∈ z := by
  induction z using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩

lemma EW.succ {k : ℕ} {e f : Sym2 V} (he : e ∈ G.edgeSet) (h : EW G k e f) :
    EW G (k + 1) e f := by
  obtain ⟨x, y, hx, hy, p, hp⟩ := h
  obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.mp hx
  have hadj : G.Adj x' x := (G.mem_edgeSet.mp he).symm
  exact ⟨x', y, Sym2.mem_mk_right x x', hy, Walk.cons hadj p, by simp [hp]⟩

lemma EW.mono {j k : ℕ} {e f : Sym2 V} (he : e ∈ G.edgeSet) (hjk : j ≤ k) (h : EW G j e f) :
    EW G k e f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction n with
  | zero => simpa using h
  | succ n ih => exact (ih (by omega)).succ he

lemma lineGraph_edist_le_one {e f : G.edgeSet} {v : V} (he : v ∈ (e : Sym2 V))
    (hf : v ∈ (f : Sym2 V)) : G.lineGraph.edist e f ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]
  by_cases h : e = f
  · exact Or.inr h
  · exact Or.inl (lineGraph_adj_iff_exists.2 ⟨h, v, he, hf⟩)

lemma lineGraph_edist_le_of_walk {x y : V} (p : G.Walk x y) :
    ∀ (e f : G.edgeSet), x ∈ (e : Sym2 V) → y ∈ (f : Sym2 V) →
      G.lineGraph.edist e f ≤ p.length + 1 := by
  induction p with
  | nil => intro e f he hf; simpa using lineGraph_edist_le_one he hf
  | @cons a b c h q ih =>
    intro e f he hf
    let e' : G.edgeSet := ⟨s(a, b), h⟩
    have h1 := lineGraph_edist_le_one (e := e) (f := e') he (Sym2.mem_mk_left a b)
    have h2 := ih e' f (Sym2.mem_mk_right a b) hf
    calc G.lineGraph.edist e f ≤ G.lineGraph.edist e e' + G.lineGraph.edist e' f :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + ((q.length : ℕ∞) + 1) := add_le_add h1 h2
      _ = ((Walk.cons h q).length : ℕ∞) + 1 := by
          simp only [Walk.length_cons]; push_cast; ring

/-- An endpoint walk with `k` steps gives line-graph distance at most `k+1`. -/
lemma lineGraph_edist_le_of_EW {k : ℕ} {e f : G.edgeSet} (h : EW G k e f) :
    G.lineGraph.edist e f ≤ (k + 1 : ℕ) := by
  obtain ⟨x, y, hx, hy, p, rfl⟩ := h
  simpa using lineGraph_edist_le_of_walk p e f hx hy

lemma EW_of_lineWalk {e f : G.edgeSet} (q : G.lineGraph.Walk e f) :
    ∃ j, j ≤ q.length - 1 ∧ EW G j e f := by
  induction q with
  | nil =>
    rename_i e
    obtain ⟨x, hx⟩ := sym2_exists_mem (e : Sym2 V)
    exact ⟨0, by simp, x, x, hx, hx, Walk.nil, rfl⟩
  | @cons e e1 f h q' ih =>
    obtain ⟨hne, w, hwe, hwe1⟩ := lineGraph_adj_iff_exists.1 h
    by_cases hq : q'.length = 0
    · have hef : e1 = f := Walk.eq_of_length_eq_zero hq
      subst hef
      exact ⟨0, by simp, w, w, hwe, hwe1, Walk.nil, rfl⟩
    obtain ⟨j, hj, x, y, hx, hy, p, hp⟩ := ih
    by_cases hwx : w = x
    · subst hwx
      exact ⟨j, by simp only [Walk.length_cons]; omega, w, y, hwe, hy, p, hp⟩
    · have he1 : (e1 : Sym2 V) = s(w, x) := (Sym2.mem_and_mem_iff hwx).1 ⟨hwe1, hx⟩
      have hadj : G.Adj w x := by
        have := e1.2
        rw [he1] at this
        exact this
      exact ⟨j + 1, by simp only [Walk.length_cons]; omega, w, y, hwe, hy, Walk.cons hadj p,
        by simp [hp]⟩

/-- Line-graph distance at most `k+1` gives an endpoint walk with exactly `k` steps. -/
lemma EW_of_lineGraph_edist_le {k : ℕ} {e f : G.edgeSet}
    (h : G.lineGraph.edist e f ≤ (k + 1 : ℕ)) : EW G k e f := by
  have hne : G.lineGraph.edist e f ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
  obtain ⟨j, hj, hEW⟩ := EW_of_lineWalk q
  have hlen : q.length ≤ k + 1 := by
    have : (q.length : ℕ∞) ≤ (k + 1 : ℕ) := hq ▸ h
    exact_mod_cast this
  exact hEW.mono e.2 (by omega)

end Walks

/-! ## Elementary finiteness bounds -/

section Bounds

lemma ball_ncard_le {α : Type*} [Finite α] (G : SimpleGraph α) {D : ℕ}
    (hD : ∀ x, (G.neighborSet x).ncard ≤ D) (c : α) :
    ∀ r : ℕ, {y | G.edist y c ≤ r}.ncard ≤ (D + 1) ^ r := by
  intro r
  induction r with
  | zero =>
    have : {y | G.edist y c ≤ ((0 : ℕ) : ℕ∞)} = {c} := by
      ext y; simp [edist_eq_zero_iff]
    rw [this]; simp
  | succ r ih =>
    classical
    have hfin : {y | G.edist y c ≤ r}.Finite := Set.toFinite _
    set S := hfin.toFinset with hS
    have hsub : {y | G.edist y c ≤ ((r + 1 : ℕ) : ℕ∞)} ⊆
        ⋃ z ∈ S, insert z (G.neighborSet z) := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have hne : G.edist y c ≠ ⊤ := ne_top_of_le_ne_top (by simp) hy
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
      simp only [Set.mem_iUnion, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
      cases p with
      | nil => exact ⟨_, by simp, Set.mem_insert _ _⟩
      | @cons _ w _ h q =>
        refine ⟨w, ?_, Set.mem_insert_of_mem _ ((G.mem_neighborSet _ _).2 h.symm)⟩
        have h1 : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by
          rw [← hp] at hy; simpa using hy
        have h2 : q.length ≤ r := by norm_cast at h1; omega
        exact (edist_le q).trans (by exact_mod_cast h2)
    calc _ ≤ (⋃ z ∈ S, insert z (G.neighborSet z)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ z ∈ S, (insert z (G.neighborSet z)).ncard := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ _z ∈ S, (D + 1) := by
          apply Finset.sum_le_sum
          intro z _
          exact (Set.ncard_insert_le _ _).trans (by have := hD z; omega)
      _ = S.card * (D + 1) := by simp
      _ ≤ (D + 1) ^ r * (D + 1) := by
          apply Nat.mul_le_mul_right
          have : S.card = {y | G.edist y c ≤ r}.ncard := by
            rw [hS, Set.ncard_eq_toFinset_card _ hfin]
          rw [this]; exact ih
      _ = (D + 1) ^ (r + 1) := by ring

lemma incidenceSet_ncard {V : Type*} (G : SimpleGraph V) (w : V) :
    (G.incidenceSet w).ncard = (G.neighborSet w).ncard := by
  classical
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (G.incidenceSetEquivNeighborSet w)

lemma edges_at_ncard_le {V : Type*} [Finite V] (G : SimpleGraph V) (w : V) :
    {f : G.edgeSet | w ∈ (f : Sym2 V)}.ncard ≤ (G.neighborSet w).ncard := by
  rw [← incidenceSet_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f.2, hf⟩

lemma lineGraph_degree_le {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : MaxDegLE G d) (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).ncard ≤ 2 * d := by
  obtain ⟨u, hu⟩ := sym2_exists_mem (e : Sym2 V)
  obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu
  have hsub : G.lineGraph.neighborSet e ⊆
      {f : G.edgeSet | u ∈ (f : Sym2 V)} ∪ {f : G.edgeSet | v ∈ (f : Sym2 V)} := by
    intro f hf
    obtain ⟨_, z, hze, hzf⟩ := lineGraph_adj_iff_exists.1 ((G.lineGraph.mem_neighborSet _ _).1 hf)
    rw [hv, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact Or.inl hzf
    · exact Or.inr hzf
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard :=
        add_le_add (edges_at_ncard_le G u) (edges_at_ncard_le G v)
    _ ≤ d + d := add_le_add (hG u) (hG v)
    _ = 2 * d := by ring

lemma lineClique_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V} {d t : ℕ}
    (hG : MaxDegLE G d) {F : Set G.edgeSet} (hF : IsLineClique G t F) :
    F.ncard ≤ (2 * d + 1) ^ t := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f0, hf0⟩
  · simp
  have hsub : F ⊆ {y | G.lineGraph.edist y f0 ≤ t} := fun f hf => hF f hf f0 hf0
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (ball_ncard_le _ (lineGraph_degree_le hG) f0 t)

lemma edgeCounts_subset (t d : ℕ) : edgeCounts t d ⊆ markedCounts t d := by
  rintro n ⟨V, hV, G, hdeg, hdiam, rfl⟩
  refine ⟨V, hV, G, Set.univ, hdeg, fun e _ f _ => edist_le_ediam.trans hdiam, ?_⟩
  rw [Set.ncard_univ, Nat.card_coe_set_eq]

lemma markedCounts_bdd (t d : ℕ) : ∀ n ∈ markedCounts t d, n ≤ (2 * d + 1) ^ t := by
  rintro n ⟨V, hV, G, F, hdeg, hF, rfl⟩
  exact lineClique_ncard_le hdeg hF

lemma zero_mem_edgeCounts (t d : ℕ) : 0 ∈ edgeCounts t d := by
  refine ⟨Empty, inferInstance, ⊥, fun v => v.elim, ?_, by simp⟩
  rw [ediam_eq_zero_of_subsingleton]; exact bot_le

lemma bddAbove_edgeCounts (t d : ℕ) : BddAbove (edgeCounts t d) :=
  ⟨_, fun n hn => markedCounts_bdd t d n (edgeCounts_subset t d hn)⟩

lemma bddAbove_markedCounts (t d : ℕ) : BddAbove (markedCounts t d) :=
  ⟨_, markedCounts_bdd t d⟩

lemma m_mem (t d : ℕ) : m t d ∈ edgeCounts t d :=
  Nat.sSup_mem ⟨0, zero_mem_edgeCounts t d⟩ (bddAbove_edgeCounts t d)

lemma M_mem (t d : ℕ) : M t d ∈ markedCounts t d :=
  Nat.sSup_mem ⟨0, edgeCounts_subset t d (zero_mem_edgeCounts t d)⟩ (bddAbove_markedCounts t d)

lemma le_m {t d n : ℕ} (h : n ∈ edgeCounts t d) : n ≤ m t d := le_csSup (bddAbove_edgeCounts t d) h

lemma le_M {t d n : ℕ} (h : n ∈ markedCounts t d) : n ≤ M t d :=
  le_csSup (bddAbove_markedCounts t d) h

lemma m_le_bound (t d : ℕ) : m t d ≤ (2 * d + 1) ^ t :=
  markedCounts_bdd t d _ (edgeCounts_subset t d (m_mem t d))

lemma M_le_bound (t d : ℕ) : M t d ≤ (2 * d + 1) ^ t := markedCounts_bdd t d _ (M_mem t d)

lemma MaxDegLE.mono {V : Type*} {G : SimpleGraph V} {d d' : ℕ} (h : MaxDegLE G d) (hd : d ≤ d') :
    MaxDegLE G d' := fun v => (h v).trans hd

lemma m_mono (t : ℕ) {d d' : ℕ} (hd : d ≤ d') : m t d ≤ m t d' := by
  obtain ⟨V, hV, G, hdeg, hdiam, hn⟩ := m_mem t d
  exact le_m ⟨V, hV, G, hdeg.mono hd, hdiam, hn⟩

lemma M_mono (t : ℕ) {d d' : ℕ} (hd : d ≤ d') : M t d ≤ M t d' := by
  obtain ⟨V, hV, G, F, hdeg, hF, hn⟩ := M_mem t d
  exact le_M ⟨V, hV, G, F, hdeg.mono hd, hF, hn⟩

end Bounds

/-! ## The tensor product construction -/

section Product

variable {V W : Type*}

/-- Tensor product of `H` with the reflexive closure `R` of `B`: `(u,x) ~ (v,y)` iff
`u ~ v` in `H` and (`x = y` or `x ~ y` in `B`). -/
def tensorR (H : SimpleGraph V) (B : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := H.Adj p.1 q.1 ∧ (p.2 = q.2 ∨ B.Adj p.2 q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma tensorR_maxDeg [Finite V] [Finite W] {H : SimpleGraph V} {B : SimpleGraph W} {b Δ : ℕ}
    (hH : MaxDegLE H b) (hB : MaxDegLE B Δ) : MaxDegLE (tensorR H B) (b * (Δ + 1)) := by
  intro p
  have hsub : (tensorR H B).neighborSet p ⊆
      H.neighborSet p.1 ×ˢ insert p.2 (B.neighborSet p.2) := by
    rintro ⟨u, x⟩ hq
    obtain ⟨h1, h2⟩ := hq
    refine ⟨h1, ?_⟩
    rcases h2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = _ := Set.ncard_prod
    _ ≤ b * (Δ + 1) :=
        Nat.mul_le_mul (hH _) ((Set.ncard_insert_le _ _).trans (by have := hB p.2; omega))

lemma step_toward {B : SimpleGraph W} {x y : W} {n : ℕ} (h : B.edist x y ≤ (n + 1 : ℕ)) :
    ∃ x', (x = x' ∨ B.Adj x x') ∧ B.edist x' y ≤ n := by
  have hne : B.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  cases p with
  | nil => exact ⟨_, Or.inl rfl, by simp⟩
  | @cons _ w _ hadj q =>
    refine ⟨w, Or.inr hadj, (edist_le q).trans ?_⟩
    have h1 : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
      rw [← hp] at h; simpa using h
    norm_cast at h1 ⊢; omega

lemma lift_walk {H : SimpleGraph V} {B : SimpleGraph W} {u v : V} (p : H.Walk u v) :
    ∀ x y : W, B.edist x y ≤ p.length →
      ∃ q : (tensorR H B).Walk (u, x) (v, y), q.length = p.length := by
  induction p with
  | nil =>
    intro x y h
    have : x = y := by simpa [edist_eq_zero_iff] using h
    subst this
    exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab q ih =>
    intro x y h
    obtain ⟨x', hx', hx'y⟩ := step_toward (n := q.length) (by simpa using h)
    obtain ⟨q', hq'⟩ := ih x' y hx'y
    exact ⟨Walk.cons (show (tensorR H B).Adj (a, x) (b, x') from ⟨hab, hx'⟩) q', by simp [hq']⟩

/-- The lifted marked set: all product edges projecting onto a marked edge. -/
def liftSet (H : SimpleGraph V) (B : SimpleGraph W) (F : Set H.edgeSet) :
    Set (tensorR H B).edgeSet :=
  {e | ∃ f ∈ F, (f : Sym2 V) = Sym2.map Prod.fst (e : Sym2 (V × W))}

lemma liftSet_clique {H : SimpleGraph V} {B : SimpleGraph W} {k : ℕ} {F : Set H.edgeSet}
    (hF : IsLineClique H (k + 1) F) (hB : B.ediam ≤ k) :
    IsLineClique (tensorR H B) (k + 1) (liftSet H B F) := by
  rintro e ⟨f, hf, hfe⟩ e' ⟨f', hf', hfe'⟩
  obtain ⟨x, y, hx, hy, p, hp⟩ := EW_of_lineGraph_edist_le (hF f hf f' hf')
  rw [hfe, Sym2.mem_map] at hx
  rw [hfe', Sym2.mem_map] at hy
  obtain ⟨⟨x1, x2⟩, hxe, rfl⟩ := hx
  obtain ⟨⟨y1, y2⟩, hye, rfl⟩ := hy
  have hd : B.edist x2 y2 ≤ p.length := hp ▸ (edist_le_ediam.trans hB)
  obtain ⟨q, hq⟩ := lift_walk p x2 y2 hd
  exact lineGraph_edist_le_of_EW ⟨(x1, x2), (y1, y2), hxe, hye, q, hq.trans hp⟩

lemma map_fst_mem {H : SimpleGraph V} {B : SimpleGraph W} (e : (tensorR H B).edgeSet) :
    Sym2.map Prod.fst (e : Sym2 (V × W)) ∈ H.edgeSet := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h p q => exact he.1

lemma liftSet_univ {H : SimpleGraph V} {B : SimpleGraph W} :
    liftSet H B Set.univ = Set.univ := by
  ext e
  simp only [Set.mem_univ, iff_true]
  exact ⟨⟨_, map_fst_mem e⟩, trivial, rfl⟩

/-- A fixed orientation of an unordered pair. -/
lemma out_mk (f : Sym2 V) : s((Quot.out f).1, (Quot.out f).2) = f := Quot.out_eq f

/-- The lift of an oriented marked edge along an ordered pair of `R`. -/
noncomputable def liftEdge (f : Sym2 V) (xy : W × W) : Sym2 (V × W) :=
  s(((Quot.out f).1, xy.1), ((Quot.out f).2, xy.2))

/-- The ordered pairs of the reflexive closure `R` of `B`. -/
def reflPairs (B : SimpleGraph W) : Set (W × W) := {xy | xy.1 = xy.2 ∨ B.Adj xy.1 xy.2}

lemma liftSet_ncard [Finite V] [Finite W] (H : SimpleGraph V) (B : SimpleGraph W)
    (F : Set H.edgeSet) : (liftSet H B F).ncard = F.ncard * (reflPairs B).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have himg : Subtype.val '' (liftSet H B F) =
      (fun z : Sym2 V × (W × W) => liftEdge z.1 z.2) '' ((Subtype.val '' F) ×ˢ reflPairs B) := by
    ext e
    constructor
    · rintro ⟨⟨e0, he0⟩, ⟨f, hf, hfe⟩, rfl⟩
      simp only at hfe ⊢
      induction e0 using Sym2.ind with
      | h p q =>
        obtain ⟨hH, hR⟩ := he0
        simp only [Sym2.map_mk] at hfe
        have ho := out_mk (f : Sym2 V)
        rw [hfe, Sym2.eq_iff] at ho
        rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨((f : Sym2 V), (p.2, q.2)), ⟨⟨f, hf, rfl⟩, hR⟩, ?_⟩
          simp only [liftEdge]
          rw [hfe, h1, h2]
        · refine ⟨((f : Sym2 V), (q.2, p.2)), ⟨⟨f, hf, rfl⟩, ?_⟩, ?_⟩
          · rcases hR with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          · simp only [liftEdge]
            rw [hfe, h1, h2]
            exact Sym2.eq_swap
    · rintro ⟨⟨f, xy⟩, ⟨⟨f0, hf0, rfl⟩, hxy⟩, rfl⟩
      have hadj : H.Adj (Quot.out (f0 : Sym2 V)).1 (Quot.out (f0 : Sym2 V)).2 := by
        have := f0.2
        rw [← out_mk (f0 : Sym2 V)] at this
        exact this
      refine ⟨⟨liftEdge (f0 : Sym2 V) xy, ⟨hadj, hxy⟩⟩, ⟨f0, hf0, ?_⟩, rfl⟩
      simp only [liftEdge, Sym2.map_mk]
      exact (out_mk _).symm
  rw [himg, Set.InjOn.ncard_image, Set.ncard_prod,
    Set.ncard_image_of_injective _ Subtype.val_injective]
  rintro ⟨f, x, y⟩ ⟨⟨f0, -, rfl⟩, -⟩ ⟨f', x', y'⟩ ⟨⟨f0', -, rfl⟩, -⟩ hEq
  simp only [liftEdge, Sym2.eq_iff, Prod.mk.injEq] at hEq
  rcases hEq with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · have : (f0 : Sym2 V) = f0' := by
      rw [← out_mk (f0 : Sym2 V), ← out_mk (f0' : Sym2 V), h1, h3]
    rw [this, h2, h4]
  · exfalso
    have hff : (f0 : Sym2 V) = f0' := by
      rw [← out_mk (f0 : Sym2 V), ← out_mk (f0' : Sym2 V), h1, h3]
      exact Sym2.eq_swap
    have hadj : H.Adj (Quot.out (f0 : Sym2 V)).1 (Quot.out (f0 : Sym2 V)).2 := by
      have := f0.2
      rw [← out_mk (f0 : Sym2 V)] at this
      exact this
    apply hadj.ne
    rw [h1, ← hff]

end Product

/-! ## Counting the pairs of the reflexive closure -/

section Pairs

variable {W : Type*} [Finite W]

/-- Breadth-first bound: in a graph of diameter at most `k ≥ 1` and maximum degree at most `Δ`,
every vertex `x` satisfies `|W| ≤ 1 + deg x * (Δ+1)^(k-1)`. -/
lemma card_le_bfs (B : SimpleGraph W) {Δ k : ℕ} (hk : 1 ≤ k) (hB : MaxDegLE B Δ)
    (hdiam : B.ediam ≤ k) (x : W) :
    Nat.card W ≤ 1 + (B.neighborSet x).ncard * (Δ + 1) ^ (k - 1) := by
  classical
  have hfin : (B.neighborSet x).Finite := Set.toFinite _
  set S := hfin.toFinset with hS
  have hsub : (Set.univ : Set W) ⊆
      insert x (⋃ z ∈ S, {y | B.edist y z ≤ (k - 1 : ℕ)}) := by
    intro y _
    by_cases hyx : y = x
    · exact Or.inl hyx
    right
    have hle : B.edist x y ≤ k := edist_le_ediam.trans hdiam
    have hne : B.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    cases p with
    | nil => exact absurd rfl hyx
    | @cons _ z _ hadj q =>
      simp only [Set.mem_iUnion, hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
      refine ⟨z, hadj, ?_⟩
      rw [edist_comm]
      refine (edist_le q).trans ?_
      have h1 : ((q.length + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [← hp] at hle; simpa using hle
      norm_cast at h1 ⊢; omega
  calc Nat.card W = (Set.univ : Set W).ncard := (Set.ncard_univ W).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (⋃ z ∈ S, {y | B.edist y z ≤ (k - 1 : ℕ)}).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ (∑ z ∈ S, {y | B.edist y z ≤ (k - 1 : ℕ)}.ncard) + 1 :=
        Nat.add_le_add_right (Finset.set_ncard_biUnion_le _ _) _
    _ ≤ (∑ _z ∈ S, (Δ + 1) ^ (k - 1)) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun z _ => ball_ncard_le B hB z (k - 1)) _
    _ = 1 + (B.neighborSet x).ncard * (Δ + 1) ^ (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hS, ← Set.ncard_eq_toFinset_card _ hfin]; ring

lemma reflPairs_ncard (B : SimpleGraph W) :
    (reflPairs B).ncard = ∑ᶠ x : W, ((B.neighborSet x).ncard + 1) := by
  classical
  have := Fintype.ofFinite W
  rw [finsum_eq_sum_of_fintype]
  have h1 : reflPairs B = ↑((Finset.univ : Finset (W × W)).filter
      (fun xy => xy.1 = xy.2 ∨ B.Adj xy.1 xy.2)) := by
    ext xy; simp [reflPairs]
  rw [h1, Set.ncard_coe_finset, Finset.card_filter, ← Finset.univ_product_univ,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.card_filter]
  have h2 : (↑((Finset.univ : Finset W).filter (fun y => (x, y).1 = (x, y).2 ∨ B.Adj (x, y).1 (x, y).2))
      : Set W) = insert x (B.neighborSet x) := by
    ext y; simp [eq_comm]
  rw [← Set.ncard_coe_finset, h2]
  exact Set.ncard_insert_of_notMem (by simp)

/-- `|R| (Δ+1)^(k-1) ≥ |W|^2` for a graph of diameter at most `k ≥ 1` and maximum degree at
most `Δ`. -/
lemma reflPairs_lower (B : SimpleGraph W) {Δ k : ℕ} (hk : 1 ≤ k) (hB : MaxDegLE B Δ)
    (hdiam : B.ediam ≤ k) :
    Nat.card W ^ 2 ≤ (reflPairs B).ncard * (Δ + 1) ^ (k - 1) := by
  classical
  have := Fintype.ofFinite W
  rw [reflPairs_ncard, finsum_eq_sum_of_fintype, Finset.sum_mul]
  have hA : 1 ≤ (Δ + 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  calc Nat.card W ^ 2 = ∑ _x : W, Nat.card W := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]; ring
    _ ≤ ∑ x : W, ((B.neighborSet x).ncard + 1) * (Δ + 1) ^ (k - 1) := by
        apply Finset.sum_le_sum
        intro x _
        have := card_le_bfs B hk hB hdiam x
        nlinarith
end Pairs

/-! ## The product inequalities -/

section ProductIneq

lemma product_ineq_m {k b Δ : ℕ} (hk : 1 ≤ k) {W : Type} [Finite W] (B : SimpleGraph W)
    (hB : MaxDegLE B Δ) (hdiam : B.ediam ≤ k) :
    m (k + 1) b * Nat.card W ^ 2 ≤ m (k + 1) (b * (Δ + 1)) * (Δ + 1) ^ (k - 1) := by
  obtain ⟨V, hV, H, hdeg, hHd, hn⟩ := m_mem (k + 1) b
  have hcl : IsLineClique H (k + 1) Set.univ := fun e _ f _ => edist_le_ediam.trans hHd
  have hP := liftSet_clique hcl hdiam
  rw [liftSet_univ] at hP
  have hmem : (Set.univ : Set H.edgeSet).ncard * (reflPairs B).ncard ∈
      edgeCounts (k + 1) (b * (Δ + 1)) := by
    refine ⟨V × W, inferInstance, tensorR H B, tensorR_maxDeg hdeg hB,
      ediam_le_iff.2 (fun e f => hP e trivial f trivial), ?_⟩
    rw [← liftSet_ncard, liftSet_univ, Set.ncard_univ, Nat.card_coe_set_eq]
  have h1 := le_m hmem
  rw [Set.ncard_univ, Nat.card_coe_set_eq, hn] at h1
  calc m (k + 1) b * Nat.card W ^ 2
        ≤ m (k + 1) b * ((reflPairs B).ncard * (Δ + 1) ^ (k - 1)) :=
          Nat.mul_le_mul_left _ (reflPairs_lower B hk hB hdiam)
    _ = (m (k + 1) b * (reflPairs B).ncard) * (Δ + 1) ^ (k - 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

lemma product_ineq_M {k b Δ : ℕ} (hk : 1 ≤ k) {W : Type} [Finite W] (B : SimpleGraph W)
    (hB : MaxDegLE B Δ) (hdiam : B.ediam ≤ k) :
    M (k + 1) b * Nat.card W ^ 2 ≤ M (k + 1) (b * (Δ + 1)) * (Δ + 1) ^ (k - 1) := by
  obtain ⟨V, hV, H, F, hdeg, hF, hn⟩ := M_mem (k + 1) b
  have hP := liftSet_clique hF hdiam
  have hmem : F.ncard * (reflPairs B).ncard ∈ markedCounts (k + 1) (b * (Δ + 1)) :=
    ⟨V × W, inferInstance, tensorR H B, liftSet H B F, tensorR_maxDeg hdeg hB, hP,
      liftSet_ncard H B F⟩
  have h1 := le_M hmem
  rw [hn] at h1
  calc M (k + 1) b * Nat.card W ^ 2
        ≤ M (k + 1) b * ((reflPairs B).ncard * (Δ + 1) ^ (k - 1)) :=
          Nat.mul_le_mul_left _ (reflPairs_lower B hk hB hdiam)
    _ = (M (k + 1) b * (reflPairs B).ncard) * (Δ + 1) ^ (k - 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

end ProductIneq

/-! ## The analytic limit argument -/

section Analysis

lemma key_real {j b d a : ℕ} (hb : 1 ≤ b) {fb fd ε : ℝ} (hfb : 0 ≤ fb) (hfd : 0 ≤ fd)
    (hε : ε < 1) (had : a * b ≤ d) (hda : d < a * b + b) (ha : 2 ≤ a)
    (h : fb * ((1 - ε) * ((a : ℝ) - 1) ^ (j + 1)) ^ 2 ≤ fd * (a : ℝ) ^ j) :
    fb / (b : ℝ) ^ (j + 2) * (1 - ε) ^ 2 * (1 - 2 * (b : ℝ) / d) ^ (2 * (j + 1)) ≤
      fd / (d : ℝ) ^ (j + 2) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have had' : (a : ℝ) * b ≤ d := by exact_mod_cast had
  have hda' : (d : ℝ) < a * b + b := by exact_mod_cast hda
  have hd0 : (0 : ℝ) < d := by nlinarith
  set X : ℝ := d / b with hX
  have hdX : (d : ℝ) = X * b := by rw [hX]; field_simp
  have haX : (a : ℝ) ≤ X := by rw [hX, le_div_iff₀ hb0]; exact had'
  have hXa : X - 2 ≤ (a : ℝ) - 1 := by
    have : X < a + 1 := by rw [hX, div_lt_iff₀ hb0]; linarith
    linarith
  have hX2 : 0 ≤ X - 2 := by linarith
  have hX0 : 0 < X := by linarith
  have h1 : 1 - 2 * (b : ℝ) / d = (X - 2) / X := by
    rw [hdX]; field_simp
  have key : fb * (1 - ε) ^ 2 * (X - 2) ^ (2 * (j + 1)) ≤ fd * X ^ j := by
    calc fb * (1 - ε) ^ 2 * (X - 2) ^ (2 * (j + 1))
          ≤ fb * (1 - ε) ^ 2 * ((a : ℝ) - 1) ^ (2 * (j + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ hX2 hXa _
      _ = fb * ((1 - ε) * ((a : ℝ) - 1) ^ (j + 1)) ^ 2 := by ring
      _ ≤ fd * (a : ℝ) ^ j := h
      _ ≤ fd * X ^ j := by
            apply mul_le_mul_of_nonneg_left _ hfd
            exact pow_le_pow_left₀ (by linarith) haX _
  rw [h1, div_pow]
  calc fb / (b : ℝ) ^ (j + 2) * (1 - ε) ^ 2 * ((X - 2) ^ (2 * (j + 1)) / X ^ (2 * (j + 1)))
        = (fb * (1 - ε) ^ 2 * (X - 2) ^ (2 * (j + 1))) / ((b : ℝ) ^ (j + 2) * X ^ (2 * (j + 1))) := by
          field_simp
    _ ≤ (fd * X ^ j) / ((b : ℝ) ^ (j + 2) * X ^ (2 * (j + 1))) :=
          div_le_div_of_nonneg_right key (by positivity)
    _ = fd / (d : ℝ) ^ (j + 2) := by
          rw [hdX]; field_simp; ring

lemma ratio_bddAbove {t : ℕ} (f : ℕ → ℕ) (hbound : ∀ d, f d ≤ (2 * d + 1) ^ t) :
    BddAbove ((fun b : ℕ => (f b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1) := by
  refine ⟨3 ^ t, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (b : ℝ) ^ t := by positivity
  simp only
  rw [div_le_iff₀ hpos]
  have h1 : (f b : ℝ) ≤ (2 * b + 1 : ℝ) ^ t := by exact_mod_cast hbound b
  calc (f b : ℝ) ≤ (2 * b + 1) ^ t := h1
    _ ≤ (3 * b) ^ t := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 3 ^ t * (b : ℝ) ^ t := mul_pow _ _ _

lemma tendsto_of_product {j : ℕ} (f : ℕ → ℕ) (hmono : Monotone f)
    (hbound : ∀ d, f d ≤ (2 * d + 1) ^ (j + 2))
    (hprod : ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀,
      (f b : ℝ) * ((1 - ε) * (Δ : ℝ) ^ (j + 1)) ^ 2 ≤
        (f (b * (Δ + 1)) : ℝ) * ((Δ : ℝ) + 1) ^ j) :
    Tendsto (fun d : ℕ => (f d : ℝ) / (d : ℝ) ^ (j + 2)) atTop
      (𝓝 (sSup ((fun b : ℕ => (f b : ℝ) / (b : ℝ) ^ (j + 2)) '' Set.Ici 1))) := by
  set r : ℕ → ℝ := fun d => (f d : ℝ) / (d : ℝ) ^ (j + 2) with hr
  have hbdd : BddAbove (r '' Set.Ici 1) := ratio_bddAbove f hbound
  have hne : (r '' Set.Ici 1).Nonempty := ⟨r 1, 1, le_refl 1, rfl⟩
  have hle : ∀ d, 1 ≤ d → r d ≤ sSup (r '' Set.Ici 1) :=
    fun d hd => le_csSup hbdd ⟨d, hd, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := exists_lt_of_lt_csSup hne ha'
    have hb1 : 1 ≤ b := hb
    set L := r b with hL
    have hcont : Tendsto (fun ε : ℝ => L * (1 - ε) ^ 2) (𝓝[>] 0) (𝓝 (L * (1 - 0) ^ 2)) :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a' < L * (1 - ε) ^ 2 ∧ ε ∈ Set.Ioo 0 1 :=
      (hcont.eventually (lt_mem_nhds (by simpa using hab))).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨ε, hε1, hε0, hε1'⟩ := hev.exists
    obtain ⟨Δ₀, hΔ₀⟩ := hprod b ε hε0 hε1'
    have hg : Tendsto (fun d : ℕ => L * (1 - ε) ^ 2 * (1 - 2 * (b : ℝ) / d) ^ (2 * (j + 1)))
        atTop (𝓝 (L * (1 - ε) ^ 2 * (1 - 0) ^ (2 * (j + 1)))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 * (b : ℝ)))).pow _)
    have hg' := hg.eventually (lt_mem_nhds (by simpa using hε1))
    filter_upwards [hg', eventually_ge_atTop (b * (Δ₀ + 2))] with d hgd hd
    refine hgd.trans_le ?_
    -- the core estimate
    set a := d / b with ha
    have hb0 : 0 < b := hb1
    have ha2 : Δ₀ + 2 ≤ a := (Nat.le_div_iff_mul_le hb0).2 (by linarith [mul_comm b (Δ₀ + 2)])
    have had : a * b ≤ d := Nat.div_mul_le_self d b
    have hda : d < a * b + b := Nat.lt_div_mul_add hb0
    have hΔ := hΔ₀ (a - 1) (by omega)
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsucc : a - 1 + 1 = a := by omega
    rw [hcast, hsucc, sub_add_cancel] at hΔ
    have hfd : (f (b * a) : ℝ) ≤ f d := by
      exact_mod_cast hmono (by rw [mul_comm]; exact had)
    have h := hΔ.trans (mul_le_mul_of_nonneg_right hfd (by positivity))
    exact key_real hb1 (by positivity) (by positivity) hε1' had hda (by omega) h
  · intro a' ha'
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact (hle d hd).trans_lt ha'

end Analysis

/-! ## Main theorems -/

section Main

/-- The order (lower-bound) half of the asymptotic degree–diameter theorem of Cames van
Batenburg and Korsky (arXiv:2608.03965v1, Theorem 1.1) for diameter `k`: for every `ε > 0` and
every sufficiently large `Δ` there is a finite simple graph of maximum degree at most `Δ` and
diameter at most `k` with at least `(1 - ε) Δ^k` vertices.  This published theorem is used as an
explicit hypothesis. -/
def DegreeDiameterLower (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∃ (W : Type) (_ : Finite W) (B : SimpleGraph W),
    MaxDegLE B Δ ∧ B.ediam ≤ k ∧ (1 - ε) * (Δ : ℝ) ^ k ≤ Nat.card W

/-- For diameter one the degree–diameter hypothesis holds trivially (complete graphs). -/
theorem degreeDiameterLower_one : DegreeDiameterLower 1 := by
  intro ε hε
  refine ⟨0, fun Δ _ => ⟨Fin (Δ + 1), inferInstance, ⊤, ?_, ?_, ?_⟩⟩
  · intro v
    rw [neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  · refine ediam_le_iff.2 fun u v => ?_
    rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
    by_cases h : u = v
    · exact Or.inr h
    · exact Or.inl h
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    push_cast
    nlinarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]

lemma sq_le_of_DD {ε : ℝ} (hε : ε < 1) {Δ k N : ℕ} (h : (1 - ε) * (Δ : ℝ) ^ k ≤ N) :
    ((1 - ε) * (Δ : ℝ) ^ k) ^ 2 ≤ (N : ℝ) ^ 2 :=
  pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h 2

/-- **Limit theorem, whole-graph version.**  For every `t ≥ 2`, `m_t(d)/d^t` converges as
`d → ∞` to `sup_{b ≥ 1} m_t(b)/b^t`, assuming the order half of the Cames van Batenburg–Korsky
degree–diameter theorem for diameter `t - 1`. -/
theorem m_div_pow_tendsto_sSup (t : ℕ) (ht : 2 ≤ t) (hDD : DegreeDiameterLower (t - 1)) :
    Tendsto (fun d : ℕ => (m t d : ℝ) / (d : ℝ) ^ t) atTop
      (𝓝 (sSup ((fun b : ℕ => (m t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 2 := ⟨t - 2, by omega⟩
  have hk : j + 2 - 1 = j + 1 := by omega
  rw [hk] at hDD
  refine tendsto_of_product (m (j + 2)) (fun _ _ h => m_mono _ h) (m_le_bound _) ?_
  intro b ε hε0 hε1
  obtain ⟨Δ₀, hΔ₀⟩ := hDD ε hε0
  refine ⟨Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨W, hW, B, hdeg, hdiam, hcard⟩ := hΔ₀ Δ hΔ
  have h := product_ineq_m (k := j + 1) (b := b) (by omega) B hdeg hdiam
  simp only [Nat.add_sub_cancel] at h
  have h' : (m (j + 2) b : ℝ) * (Nat.card W : ℝ) ^ 2 ≤
      (m (j + 2) (b * (Δ + 1)) : ℝ) * ((Δ : ℝ) + 1) ^ j := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (sq_le_of_DD hε1 hcard) (by positivity)).trans h'

/-- **Limit theorem, marked-edge version** (cliques in `L(G)^t`). -/
theorem M_div_pow_tendsto_sSup (t : ℕ) (ht : 2 ≤ t) (hDD : DegreeDiameterLower (t - 1)) :
    Tendsto (fun d : ℕ => (M t d : ℝ) / (d : ℝ) ^ t) atTop
      (𝓝 (sSup ((fun b : ℕ => (M t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 2 := ⟨t - 2, by omega⟩
  have hk : j + 2 - 1 = j + 1 := by omega
  rw [hk] at hDD
  refine tendsto_of_product (M (j + 2)) (fun _ _ h => M_mono _ h) (M_le_bound _) ?_
  intro b ε hε0 hε1
  obtain ⟨Δ₀, hΔ₀⟩ := hDD ε hε0
  refine ⟨Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨W, hW, B, hdeg, hdiam, hcard⟩ := hΔ₀ Δ hΔ
  have h := product_ineq_M (k := j + 1) (b := b) (by omega) B hdeg hdiam
  simp only [Nat.add_sub_cancel] at h
  have h' : (M (j + 2) b : ℝ) * (Nat.card W : ℝ) ^ 2 ≤
      (M (j + 2) (b * (Δ + 1)) : ℝ) * ((Δ : ℝ) + 1) ^ j := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (sq_le_of_DD hε1 hcard) (by positivity)).trans h'

lemma tendsto_add_one_div_pow {f : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) {c : ℝ}
    (h : Tendsto (fun d : ℕ => (f d : ℝ) / (d : ℝ) ^ t) atTop (𝓝 c)) :
    Tendsto (fun d : ℕ => ((f d + 1 : ℕ) : ℝ) / (d : ℝ) ^ t) atTop (𝓝 c) := by
  have h0 : Tendsto (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (α := ℝ) (by omega : t ≠ 0)).comp tendsto_natCast_atTop_atTop
    have h2 := this.inv_tendsto_atTop
    refine h2.congr fun d => ?_
    simp
  have := h.add h0
  rw [add_zero] at this
  refine this.congr fun d => ?_
  push_cast
  ring

/-- The same limit for `h_t(d) = m_t(d) + 1` in the notation of Cambie et al. -/
theorem h_div_pow_tendsto_sSup (t : ℕ) (ht : 2 ≤ t) (hDD : DegreeDiameterLower (t - 1)) :
    Tendsto (fun d : ℕ => ((m t d + 1 : ℕ) : ℝ) / (d : ℝ) ^ t) atTop
      (𝓝 (sSup ((fun b : ℕ => (m t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1))) :=
  tendsto_add_one_div_pow (by omega) (m_div_pow_tendsto_sSup t ht hDD)

/-- Unconditional case `t = 2`. -/
theorem m_two_div_pow_tendsto_sSup :
    Tendsto (fun d : ℕ => (m 2 d : ℝ) / (d : ℝ) ^ 2) atTop
      (𝓝 (sSup ((fun b : ℕ => (m 2 b : ℝ) / (b : ℝ) ^ 2) '' Set.Ici 1))) :=
  m_div_pow_tendsto_sSup 2 le_rfl degreeDiameterLower_one

/-- Unconditional case `t = 2`, marked-edge version. -/
theorem M_two_div_pow_tendsto_sSup :
    Tendsto (fun d : ℕ => (M 2 d : ℝ) / (d : ℝ) ^ 2) atTop
      (𝓝 (sSup ((fun b : ℕ => (M 2 b : ℝ) / (b : ℝ) ^ 2) '' Set.Ici 1))) :=
  M_div_pow_tendsto_sSup 2 le_rfl degreeDiameterLower_one

/-- Every finite example gives a lower bound for the limiting constant: if `G` has maximum degree
at most `b ≥ 1` and line graph diameter at most `t`, then `|E(G)| / b^t ≤ sup_b m_t(b)/b^t`. -/
theorem example_le_sSup {t b : ℕ} (hb : 1 ≤ b) {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : MaxDegLE G b) (hdiam : G.lineGraph.ediam ≤ t) :
    (G.edgeSet.ncard : ℝ) / (b : ℝ) ^ t ≤
      sSup ((fun b : ℕ => (m t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1) := by
  have h1 : G.edgeSet.ncard ≤ m t b := le_m ⟨V, inferInstance, G, hG, hdiam, rfl⟩
  refine le_trans ?_ (le_csSup (ratio_bddAbove (m t) (m_le_bound t)) ⟨b, hb, rfl⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)

/-- Marked-edge analogue of `example_le_sSup`. -/
theorem marked_example_le_sSup {t b : ℕ} (hb : 1 ≤ b) {V : Type} [Finite V]
    (G : SimpleGraph V) (hG : MaxDegLE G b) (F : Set G.edgeSet) (hF : IsLineClique G t F) :
    (F.ncard : ℝ) / (b : ℝ) ^ t ≤
      sSup ((fun b : ℕ => (M t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1) := by
  have h1 : F.ncard ≤ M t b := le_M ⟨V, inferInstance, G, F, hG, hF, rfl⟩
  refine le_trans ?_ (le_csSup (ratio_bddAbove (M t) (M_le_bound t)) ⟨b, hb, rfl⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)

/-- The single-edge seed: the limiting constant is at least one. -/
theorem one_le_sSup (t : ℕ) :
    1 ≤ sSup ((fun b : ℕ => (m t b : ℝ) / (b : ℝ) ^ t) '' Set.Ici 1) := by
  have hdeg : MaxDegLE (⊤ : SimpleGraph (Fin 2)) 1 := by
    intro v
    rw [neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hsub : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
    constructor
    rintro ⟨e, he⟩ ⟨f, hf⟩
    have key : ∀ z : Sym2 (Fin 2), z ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet → z = s(0, 1) := by
      intro z hz
      induction z using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := hz
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    exact Subtype.ext ((key e he).trans (key f hf).symm)
  have hdiam : (⊤ : SimpleGraph (Fin 2)).lineGraph.ediam ≤ t := by
    rw [ediam_eq_zero_of_subsingleton]; exact bot_le
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_one_iff_unique]
    exact ⟨hsub, ⟨⟨s(0, 1), by simp⟩⟩⟩
  have := example_le_sSup (t := t) le_rfl _ hdeg hdiam
  rw [hcard] at this
  simpa using this

end Main

end Erdos934LimitSup
