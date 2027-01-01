/-
Linear arboricity of odd uniform independent blow-ups with prescribed cycle anchors, after
`results/linear-arboricity-anchored-blowups/PROOF.md`.
-/
import Conjectures.GallaiBlowups
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

namespace LinearArboricityBlowups

open Finset SimpleGraph GallaiBlowups

variable {V W : Type}

/-- A linear forest: no cycle and every degree at most two. -/
def IsLinearForest (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v, (G.neighborSet v).ncard ≤ 2

/-- The edges of `G` can be partitioned into linear forests indexed by `ι`. -/
def ForestPartition (G : SimpleGraph V) (ι : Type) : Prop :=
  ∃ f : ι → SimpleGraph V, (∀ i, IsLinearForest (f i)) ∧ (∀ i, f i ≤ G) ∧
    ∀ a b, G.Adj a b → ∃! i, (f i).Adj a b

/-- `G` has linear arboricity at most `r`. -/
def HasForests (G : SimpleGraph V) (r : ℕ) : Prop := ForestPartition G (Fin r)

theorem ForestPartition.hasForests {G : SimpleGraph V} {ι : Type} [Fintype ι]
    (h : ForestPartition G ι) : HasForests G (Fintype.card ι) := by
  obtain ⟨f, hf, hle, hu⟩ := h
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun i => f (e i), fun i => hf _, fun i => hle _, fun a b hab => ?_⟩
  obtain ⟨i, hi, u⟩ := hu a b hab
  refine ⟨e.symm i, by simpa using hi, fun j hj => ?_⟩
  exact (Equiv.eq_symm_apply e).2 (u _ hj)

/-! ### Three ways to see that a graph has no cycle -/

/-- A homomorphism into a forest that separates neighbours comes from a forest. -/
theorem acyclic_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hH : H.IsAcyclic)
    (inj : ∀ a b c, G.Adj a b → G.Adj a c → f b = f c → b = c) : G.IsAcyclic := by
  intro v w hw
  have chain : ∀ {a b : V} (p : G.Walk a b), p.IsTrail →
      (p.map f).edges.IsChain (· ≠ ·) := by
    intro a b p
    induction p with
    | nil => intro _; simp
    | @cons a b c hab p ih =>
      intro hp
      rw [Walk.isTrail_cons] at hp
      cases p with
      | nil => simp
      | @cons b d c hbd q =>
        have t := ih hp.1
        simp only [Walk.map_cons, Walk.edges_cons] at t ⊢
        refine List.isChain_cons_cons.2 ⟨fun e => ?_, t⟩
        have ad : a = d := by
          rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact inj b a d hab.symm hbd (h1.trans h2 ▸ rfl)
          · exact inj b a d hab.symm hbd h1
        apply hp.2
        rw [Walk.edges_cons, ad, Sym2.eq_swap]
        exact List.mem_cons_self
  have path := (hH.isPath_iff_isChain (w.map f)).2 (chain w hw.isCircuit.isTrail)
  have hn := (Walk.isPath_iff_nil (p := w.map f)).1 path
  rw [Walk.nil_map_iff] at hn
  exact hw.not_nil hn

/-- A graph whose edges join consecutive values of an injective numbering has no cycle. -/
theorem acyclic_of_numbering {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ a b x y, G.Adj a x → G.Adj b y → f a = f b → a = b)
    (h : ∀ a b, G.Adj a b → f a + 1 = f b ∨ f b + 1 = f a) : G.IsAcyclic := by
  classical
  intro v w hw
  obtain ⟨x, hx, max⟩ := w.support.toFinset.exists_max_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  set c := w.rotate x hx with hc
  have cc : c.IsCycle := hw.rotate hx
  have mem : ∀ y ∈ c.support, f y ≤ f x := by
    intro y hy
    refine max y (List.mem_toFinset.2 ?_)
    rwa [hc, Walk.mem_support_rotate_iff] at hy
  have lower : ∀ y, G.Adj x y → y ∈ c.support → f y + 1 = f x := by
    intro y hy my
    have := mem y my
    rcases h x y hy with e | e
    · omega
    · exact e
  have s := lower _ (c.adj_snd cc.not_nil) (c.getVert_mem_support 1)
  have p := lower _ (c.adj_penultimate cc.not_nil).symm (c.getVert_mem_support _)
  exact cc.snd_ne_penultimate (hf _ _ _ _ (c.adj_snd cc.not_nil).symm
    (c.adj_penultimate cc.not_nil) (by omega))

/-- A cycle with one position missing is a path. -/
theorem acyclic_of_cyclic_numbering {G : SimpleGraph V} {N : ℕ} [NeZero N] (f : V → ZMod N)
    (hf : ∀ a b x y, G.Adj a x → G.Adj b y → f a = f b → a = b) (q : ZMod N)
    (h : ∀ a b, G.Adj a b → f b = f a + 1 ∨ f a = f b + 1)
    (gap : ∀ a b, G.Adj a b → f a = q → f b ≠ q + 1) : G.IsAcyclic := by
  refine acyclic_of_numbering (fun v => (f v - (q + 1)).val)
    (fun a b x y hx hy e => hf a b x y hx hy ?_) ?_
  · exact sub_left_injective (ZMod.val_injective N e)
  have step : ∀ a b, G.Adj a b → f b = f a + 1 →
      (f a - (q + 1)).val + 1 = (f b - (q + 1)).val := by
    intro a b hab e
    have e' : f b - (q + 1) = (f a - (q + 1)) + 1 := by rw [e]; ring
    have lt := ZMod.val_lt (f a - (q + 1))
    have ne : (f a - (q + 1)).val + 1 ≠ N := by
      intro c
      have z : f a - (q + 1) + 1 = 0 := by
        have := congrArg (Nat.cast : ℕ → ZMod N) c
        rwa [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one] at this
      have : f a = q := by linear_combination z
      exact gap a b hab this (by rw [e, this])
    have cast : f b - (q + 1) = (((f a - (q + 1)).val + 1 : ℕ) : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      exact e'
    rw [cast, ZMod.val_natCast_of_lt (by omega)]
  intro a b hab
  rcases h a b hab with e | e
  · exact .inl (step a b hab e)
  · exact .inr (step b a hab.symm e)

/-- Acyclicity can be checked on each class of an invariant of the edges. -/
theorem acyclic_of_classes {G : SimpleGraph V} {K : Type} (cls : V → K)
    (inv : ∀ a b, G.Adj a b → cls a = cls b)
    (H : K → SimpleGraph V) (hH : ∀ k, (H k).IsAcyclic)
    (le : ∀ a b, G.Adj a b → (H (cls a)).Adj a b) : G.IsAcyclic := by
  intro v w hw
  have same : ∀ {a b : V} (p : G.Walk a b), ∀ e ∈ p.edges, e ∈ (H (cls a)).edgeSet := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a c b hac p ih =>
      intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact le a c hac
      · rw [inv a c hac]
        exact ih e he
  exact hH (cls v) (w.transfer _ (same w)) (hw.transfer _)

/-- Adding an edge between two separate pieces keeps a forest. -/
theorem acyclic_sup_edge {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V}
    (h : ¬ G.Reachable a b) : (G ⊔ edge a b).IsAcyclic :=
  hG.sup_edge_of_not_reachable h

/-- A forest stays a forest after adding edges which pairwise touch different pieces. -/
theorem acyclic_add_edges {G : SimpleGraph V} {K : Type} (cls : V → K) (hG : G.IsAcyclic)
    (inv : ∀ a b, G.Adj a b → cls a = cls b) (s : Finset (V × V))
    (ne : ∀ e ∈ s, cls e.1 ≠ cls e.2)
    (dis : ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → cls e'.1 ≠ cls e.2 ∧ cls e'.2 ≠ cls e.2) :
    (G ⊔ fromEdgeSet {x | ∃ e ∈ s, x = s(e.1, e.2)}).IsAcyclic := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hG
  | @insert e s he ih =>
    have old := ih (fun f hf => ne f (mem_insert_of_mem hf))
      (fun f hf f' hf' => dis f (mem_insert_of_mem hf) f' (mem_insert_of_mem hf'))
    set H := G ⊔ fromEdgeSet {x | ∃ e ∈ s, x = s(e.1, e.2)} with hH
    have closed : ∀ a b, H.Adj a b → cls a = cls e.2 → cls b = cls e.2 := by
      intro a b hab ha
      rcases hab with hab | ⟨⟨f, hf, q⟩, _⟩
      · rw [← inv a b hab, ha]
      have nef : e ≠ f := fun c => he (c ▸ hf)
      have d := dis e (mem_insert_self _ _) f (mem_insert_of_mem hf) nef
      rcases Sym2.eq_iff.1 q with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (h1 ▸ ha) d.1
      · exact absurd (h1 ▸ ha) d.2
    have nr : ¬ H.Reachable e.2 e.1 := by
      intro r
      have : ∀ {a b : V} (p : H.Walk a b), cls a = cls e.2 → cls b = cls e.2 := by
        intro a b p
        induction p with
        | nil => exact id
        | cons hab _ ih => exact fun ha => ih (closed _ _ hab ha)
      obtain ⟨p⟩ := r
      exact ne e (mem_insert_self _ _) (this p rfl)
    have big := acyclic_sup_edge old (fun r => nr r.symm)
    convert big using 1
    rw [hH, sup_assoc]
    congr 1
    rw [edge, ← fromEdgeSet_union]
    congr 1
    ext x
    simp only [mem_insert, exists_eq_or_imp, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_singleton_iff]
    exact or_comm

/-! ### Cycles in graphs of degree at most two -/

/-- In a graph of degree at most two, a cycle contains every edge at each of its vertices. -/
theorem cycle_closed [Finite V] {G : SimpleGraph V} (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {v : V} {w : G.Walk v v} (hw : w.IsCycle) {a b : V} (ha : a ∈ w.support) (hab : G.Adj a b) :
    s(a, b) ∈ w.edges := by
  have two := hw.ncard_neighborSet_toSubgraph_eq_two ha
  have sub : w.toSubgraph.neighborSet a ⊆ G.neighborSet a := fun c hc => hc.adj_sub
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [two]; exact deg a) (Set.toFinite _)
  have : b ∈ w.toSubgraph.neighborSet a := eq ▸ hab
  exact w.adj_toSubgraph_iff_mem_edges.1 this

/-- The cycle through an edge, as a periodic sequence starting with that edge. -/
theorem exists_isCycle_seq {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    (r : (G.deleteEdges {s(a, b)}).Reachable a b) :
    ∃ (c : ℕ → V) (l : ℕ), IsCycle c l ∧ c 0 = a ∧ c 1 = b ∧
      ∀ i < l, G.Adj (c i) (c (i + 1)) := by
  classical
  obtain ⟨p0⟩ := r.symm
  set p := p0.toPath.1 with hp
  have path : p.IsPath := p0.toPath.2
  have avoid : ∀ i < p.length, s(p.getVert i, p.getVert (i + 1)) ≠ s(a, b) ∧
      G.Adj (p.getVert i) (p.getVert (i + 1)) := by
    intro i hi
    have := p.adj_getVert_succ hi
    rw [deleteEdges_adj] at this
    exact ⟨this.2, this.1⟩
  have len : 2 ≤ p.length := by
    by_contra h
    rcases Nat.lt_or_ge p.length 1 with h0 | h1
    · have := p.eq_of_length_eq_zero (by omega)
      exact hab.ne this.symm
    · have := (avoid 0 (by omega)).1
      rw [p.getVert_zero, show 0 + 1 = p.length by omega, p.getVert_length] at this
      exact this Sym2.eq_swap
  set l := p.length + 1 with hl
  set c : ℕ → V := fun i => if i % l = 0 then a else p.getVert (i % l - 1) with hc
  have c0 : c 0 = a := by simp [hc]
  have cpos : ∀ i, 0 < i → i < l → c i = p.getVert (i - 1) := by
    intro i hi hil
    simp only [hc, Nat.mod_eq_of_lt hil]
    rw [ite_eq_right (by omega)]
  have c1 : c 1 = b := by
    rw [cpos 1 (by omega) (by omega)]
    exact p.getVert_zero
  have inj : ∀ i j, i < l → j < l → c i = c j → i = j := by
    intro i j hi hj e
    have key : ∀ k, 0 < k → k < l → c k ≠ a := by
      intro k k0 kl ek
      rw [cpos k k0 kl] at ek
      have := (path.getVert_eq_end_iff (i := k - 1) (by omega)).1 ek
      omega
    rcases Nat.eq_zero_or_pos i with i0 | i0 <;> rcases Nat.eq_zero_or_pos j with j0 | j0
    · omega
    · rw [i0, c0] at e
      exact absurd e.symm (key j j0 hj)
    · rw [j0, c0] at e
      exact absurd e (key i i0 hi)
    · rw [cpos i i0 hi, cpos j j0 hj] at e
      have := path.getVert_injOn (show i - 1 ≤ p.length by omega)
        (show j - 1 ≤ p.length by omega) e
      omega
  refine ⟨c, l, ⟨by omega, fun i => ?_, inj⟩, c0, c1, fun i hi => ?_⟩
  · simp only [hc, Nat.mod_mod]
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [c0, c1]
    exact hab
  rcases lt_or_eq_of_le (show i + 1 ≤ l by omega) with h | h
  · rw [cpos i i0 hi, cpos (i + 1) (by omega) h]
    have := (avoid (i - 1) (by omega)).2
    rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
  · have e : c (i + 1) = a := by simp [hc, h]
    rw [e, cpos i i0 hi]
    have := (avoid (i - 1) (by omega)).2
    rwa [show i - 1 + 1 = p.length by omega, p.getVert_length] at this

/-- A cycle sequence in a graph of degree at most two is closed under adjacency. -/
theorem seq_closed [Finite V] {G : SimpleGraph V} (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {c : ℕ → V} {l : ℕ} (hc : IsCycle c l) (adj : ∀ i < l, G.Adj (c i) (c (i + 1)))
    {i : ℕ} (hi : i < l) {v : V} (h : G.Adj (c i) v) :
    v = c (i + 1) ∨ ∃ j < l, c (j + 1) = c i ∧ v = c j := by
  have h3 := hc.three
  obtain ⟨j, hj, ej⟩ : ∃ j < l, c (j + 1) = c i := by
    refine ⟨(i + l - 1) % l, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hc.period ((i + l - 1) % l + 1), Nat.mod_add_mod,
      show i + l - 1 + 1 = i + l by omega, Nat.add_mod_right, hc.period]
  have ne : c (i + 1) ≠ c j := by
    intro e
    have e1 : (i + 1) % l = j := by
      refine hc.inj _ _ (Nat.mod_lt _ (by omega)) hj ?_
      rw [hc.period, e]
    have e2 : (j + 1) % l = i := by
      refine hc.inj _ _ (Nat.mod_lt _ (by omega)) hi ?_
      rw [hc.period, ej]
    have m1 : ∀ k < l, (k + 1) % l = if k + 1 = l then 0 else k + 1 := by
      intro k hk
      split_ifs with q
      · rw [q, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [m1 i hi] at e1
    rw [m1 j hj] at e2
    split_ifs at e1 e2 <;> omega
  have sub : {c (i + 1), c j} ⊆ G.neighborSet (c i) := by
    rintro x (rfl | rfl)
    · exact adj i hi
    · exact ej ▸ (adj j hj).symm
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair ne]; exact deg _)
    (Set.toFinite _)
  have : v ∈ ({c (i + 1), c j} : Set V) := eq ▸ h
  rcases this with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨j, hj, ej, rfl⟩

/-! ### The anchored blow-up -/

/-- A template with its colour classes and one anchor edge on every cycle of each class. -/
structure Template (V : Type) (k : ℕ) where
  C : Fin k → SimpleGraph V
  A : Fin k → SimpleGraph V
  disjoint : ∀ F F' a b, (C F).Adj a b → (C F').Adj a b → F = F'
  degree : ∀ F v, ((C F).neighborSet v).ncard ≤ 2
  le : ∀ F, A F ≤ C F
  onCycle : ∀ F a b, (A F).Adj a b → ((C F).deleteEdges {s(a, b)}).Reachable a b
  one : ∀ F a b c d, (A F).Adj a b → (A F).Adj c d → (C F).Reachable a c → s(a, b) = s(c, d)
  breaks : ∀ F, (C F \ A F).IsAcyclic
  anchorDegree : ∀ v, ((⨆ F, A F).neighborSet v).ncard ≤ 2
  repairable : ∀ a b, (⨆ F, A F).Adj a b → ((⨆ F, A F).deleteEdges {s(a, b)}).Reachable a b →
    ∃ u v w₁ w₂ F, (⨆ F, A F).Reachable a u ∧ (⨆ F, A F).Adj u v ∧
      ((⨆ F, A F).deleteEdges {s(u, v)}).Reachable u v ∧
      (A F).Adj u w₁ ∧ (A F).Adj v w₂ ∧ w₁ ≠ v ∧ w₂ ≠ u

namespace Template

variable {k : ℕ} (T : Template V k) (h : ℕ)

/-- The anchor graph. -/
def anchors : SimpleGraph V := ⨆ F, T.A F

theorem anchors_adj {a b : V} : T.anchors.Adj a b ↔ ∃ F, (T.A F).Adj a b := by
  simp [anchors, iSup_adj]

theorem color_unique {F F' : Fin k} {a b : V} (e : (T.A F).Adj a b) (e' : (T.A F').Adj a b) :
    F = F' := T.disjoint F F' a b (T.le F e) (T.le F' e')

theorem nonempty_shifts {l : ℕ} (hl : 3 ≤ l) : Nonempty (Shifts (2 * h + 1) l) := by
  rcases Nat.even_or_odd l with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain rfl : l = 2 * r := by omega
    exact ⟨shiftsEven _ r (by omega)⟩
  · obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
    obtain rfl : l = 2 * b + 3 := by omega
    exact ⟨shiftsOdd h b⟩

/-- A component of a colour class is cyclic when it carries an anchor. -/
def Cyclic (F : Fin k) (K : (T.C F).ConnectedComponent) : Prop :=
  ∃ a b, (T.A F).Adj a b ∧ (T.C F).connectedComponentMk a = K

/-- The chosen orientation and shifts of a cyclic component. -/
structure CycleData (F : Fin k) (K : (T.C F).ConnectedComponent) where
  c : ℕ → V
  l : ℕ
  S : Shifts (2 * h + 1) l
  cyc : IsCycle c l
  anchor : (T.A F).Adj (c 0) (c 1)
  comp : (T.C F).connectedComponentMk (c 0) = K
  adj : ∀ i < l, (T.C F).Adj (c i) (c (i + 1))

theorem nonempty_cycleData [Finite V] {F : Fin k} {K : (T.C F).ConnectedComponent}
    (hK : T.Cyclic F K) : Nonempty (T.CycleData h F K) := by
  obtain ⟨a, b, ab, e⟩ := hK
  obtain ⟨c, l, cyc, c0, c1, adj⟩ :=
    exists_isCycle_seq (T.le F ab) (T.onCycle F a b ab)
  obtain ⟨S⟩ := nonempty_shifts h cyc.three
  exact ⟨⟨c, l, S, cyc, by rw [c0, c1]; exact ab, by rw [c0, e], adj⟩⟩

variable [Finite V]

noncomputable def data {F : Fin k} {K : (T.C F).ConnectedComponent} (hK : T.Cyclic F K) :
    T.CycleData h F K := Classical.choice (T.nonempty_cycleData h hK)

variable {T h}

omit [Finite V] in
theorem CycleData.comp_eq {F : Fin k} {K : (T.C F).ConnectedComponent}
    (D : T.CycleData h F K) (i : ℕ) (hi : i < D.l) :
    (T.C F).connectedComponentMk (D.c i) = K := by
  induction i with
  | zero => exact D.comp
  | succ i ih =>
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (D.adj i (by omega))).symm.trans
      (ih (by omega))

/-- Every vertex of a cyclic component lies on its cycle. -/
theorem CycleData.mem {F : Fin k} {K : (T.C F).ConnectedComponent}
    (D : T.CycleData h F K) {v : V} (hv : (T.C F).connectedComponentMk v = K) :
    ∃ i < D.l, D.c i = v := by
  have h3 := D.cyc.three
  have step : ∀ a b, (T.C F).Adj a b → (∃ i < D.l, D.c i = a) → ∃ i < D.l, D.c i = b := by
    rintro a b hab ⟨i, hi, rfl⟩
    rcases seq_closed (T.degree F) D.cyc D.adj hi hab with rfl | ⟨j, hj, _, rfl⟩
    · exact ⟨(i + 1) % D.l, Nat.mod_lt _ (by omega), D.cyc.period _⟩
    · exact ⟨j, hj, rfl⟩
  have walk : ∀ {a b : V} (p : (T.C F).Walk a b), (∃ i < D.l, D.c i = a) →
      ∃ i < D.l, D.c i = b := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (step _ _ hab ha)
  obtain ⟨p⟩ := ConnectedComponent.exact (D.comp.trans hv.symm)
  exact walk p ⟨0, by omega, rfl⟩

variable (T h)

open Classical in
/-- The difference of the lift with label `t` along the oriented template edge `u v`. -/
noncomputable def diff (F : Fin k) (t : ZMod (2 * h + 1)) (u v : V) : ZMod (2 * h + 1) :=
  if hK : T.Cyclic F ((T.C F).connectedComponentMk u) then
    if hf : ∃ i < (T.data h hK).l, (T.data h hK).c i = u ∧ (T.data h hK).c (i + 1) = v then
      (T.data h hK).S.s t hf.choose
    else if hb : ∃ i < (T.data h hK).l, (T.data h hK).c i = v ∧ (T.data h hK).c (i + 1) = u then
      -(T.data h hK).S.s t hb.choose
    else 0
  else if Finite.equivFin V u < Finite.equivFin V v then t else -t

variable {T h}

theorem diff_cycle {F : Fin k} {K : (T.C F).ConnectedComponent} (hK : T.Cyclic F K)
    (t : ZMod (2 * h + 1)) {i : ℕ} (hi : i < (T.data h hK).l) :
    T.diff h F t ((T.data h hK).c i) ((T.data h hK).c (i + 1)) = (T.data h hK).S.s t i ∧
      T.diff h F t ((T.data h hK).c (i + 1)) ((T.data h hK).c i) = -(T.data h hK).S.s t i := by
  classical
  set D := T.data h hK with hD
  have h3 := D.cyc.three
  have e1 : (T.C F).connectedComponentMk (D.c i) = K := D.comp_eq i hi
  have e2 : (T.C F).connectedComponentMk (D.c (i + 1)) = K :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj (D.adj i hi)).symm.trans e1
  have uniq : ∀ j < D.l, D.c j = D.c i → D.c (j + 1) = D.c (i + 1) → j = i :=
    fun j hj a _ => D.cyc.inj j i hj hi a
  have noback : ¬ ∃ j < D.l, D.c j = D.c (i + 1) ∧ D.c (j + 1) = D.c i := by
    rintro ⟨j, hj, a, b⟩
    have := D.cyc.edge_inj hi hj (by rw [a, b, Sym2.eq_swap])
    subst this
    exact D.cyc.ne_succ hi a
  have key : ∀ (u v : V), (T.C F).connectedComponentMk u = K →
      T.diff h F t u v = if hf : ∃ j < D.l, D.c j = u ∧ D.c (j + 1) = v then D.S.s t hf.choose
        else if hb : ∃ j < D.l, D.c j = v ∧ D.c (j + 1) = u then -D.S.s t hb.choose else 0 := by
    intro u v hu
    subst hu
    rw [diff, dite_eq_left hK]
  constructor
  · rw [key _ _ e1, dite_eq_left ⟨i, hi, rfl, rfl⟩]
    have hf : ∃ j < D.l, D.c j = D.c i ∧ D.c (j + 1) = D.c (i + 1) := ⟨i, hi, rfl, rfl⟩
    rw [uniq _ hf.choose_spec.1 hf.choose_spec.2.1 hf.choose_spec.2.2]
  · rw [key _ _ e2, dite_eq_right noback]
    have hb : ∃ j < D.l, D.c j = D.c i ∧ D.c (j + 1) = D.c (i + 1) := ⟨i, hi, rfl, rfl⟩
    rw [dite_eq_left hb, uniq _ hb.choose_spec.1 hb.choose_spec.2.1 hb.choose_spec.2.2]

theorem diff_swap_bij (F : Fin k) {u v : V} (huv : (T.C F).Adj u v) :
    (∀ t, T.diff h F t v u = -T.diff h F t u v) ∧
      Function.Bijective fun t => T.diff h F t u v := by
  by_cases hK : T.Cyclic F ((T.C F).connectedComponentMk u)
  · obtain ⟨K, hKu⟩ : ∃ K, (T.C F).connectedComponentMk u = K := ⟨_, rfl⟩
    rw [hKu] at hK
    set D := T.data h hK with hD
    have h3 := D.cyc.three
    obtain ⟨i, hi, hiu⟩ := D.mem hKu
    subst hiu
    rcases seq_closed (T.degree F) D.cyc D.adj hi huv with rfl | ⟨j, hj, e, rfl⟩
    · have d := fun t => diff_cycle hK t hi
      refine ⟨fun t => by rw [(d t).1, (d t).2], ?_⟩
      rw [funext fun t => (d t).1]
      exact D.S.bij i hi
    · have d := fun t => diff_cycle hK t hj
      rw [← hD] at d
      refine ⟨fun t => by rw [← e, (d t).1, (d t).2, neg_neg], ?_⟩
      rw [← e, funext fun t => (d t).2]
      exact (Equiv.neg _).bijective.comp (D.S.bij j hj)
  · have hv : ¬ T.Cyclic F ((T.C F).connectedComponentMk v) := by
      rwa [← ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    have ne : Finite.equivFin V u ≠ Finite.equivFin V v :=
      fun e => huv.ne ((Finite.equivFin V).injective e)
    have d : ∀ t, T.diff h F t u v
        = if Finite.equivFin V u < Finite.equivFin V v then t else -t := by
      intro t
      rw [diff, dite_eq_right hK]
    have d' : ∀ t, T.diff h F t v u
        = if Finite.equivFin V v < Finite.equivFin V u then t else -t := by
      intro t
      rw [diff, dite_eq_right hv]
    constructor
    · intro t
      rcases lt_or_gt_of_ne ne with c | c
      · rw [d, d', ite_eq_left c, ite_eq_right (not_lt.2 c.le)]
      · rw [d, d', ite_eq_left c, ite_eq_right (not_lt.2 c.le), neg_neg]
    · rw [funext d]
      split_ifs
      · exact Function.bijective_id
      · exact (Equiv.neg _).bijective

variable (h) in
/-- Doubling, invertible because the fibre size is odd. -/
def dbl : ZMod (2 * h + 1) ≃ ZMod (2 * h + 1) where
  toFun x := 2 * x
  invFun x := (h + 1) * x
  left_inv x := by
    linear_combination x * two_mul_add_one_eq_zero h
  right_inv x := by
    linear_combination x * two_mul_add_one_eq_zero h

variable (T h)

open Classical in
/-- Whether `u` is the first end of the anchor of its component. -/
def IsTail (F : Fin k) (u : V) : Prop :=
  ∃ hK : T.Cyclic F ((T.C F).connectedComponentMk u), (T.data h hK).c 0 = u

open Classical in
/-- The matching removed from an anchor interface. -/
noncomputable def match' (F : Fin k) (u : V) : ZMod (2 * h + 1) ≃ ZMod (2 * h + 1) :=
  if T.IsTail h F u then dbl h else (dbl h).symm

open Classical in
/-- The label of the lift which loses its anchor edge at a given level over `u`. -/
noncomputable def lost (F : Fin k) (u : V) : ZMod (2 * h + 1) ≃ ZMod (2 * h + 1) :=
  if T.IsTail h F u then Equiv.refl _ else (dbl h).symm

/-- The removed lifts of anchor edges of colour `F`. -/
def Rem (F : Fin k) (p q : V × ZMod (2 * h + 1)) : Prop :=
  (T.A F).Adj p.1 q.1 ∧ q.2 = T.match' h F p.1 p.2

variable {T h}

omit [Finite V] in
theorem cyclic_of_anchor {F : Fin k} {u v : V} (a : (T.A F).Adj u v) :
    T.Cyclic F ((T.C F).connectedComponentMk u) := ⟨u, v, a, rfl⟩

/-- An anchor edge is the first edge of the cycle of its component. -/
theorem anchor_ends {F : Fin k} {u v : V} (a : (T.A F).Adj u v)
    (hK : T.Cyclic F ((T.C F).connectedComponentMk u)) :
    (u = (T.data h hK).c 0 ∧ v = (T.data h hK).c 1) ∨
      (u = (T.data h hK).c 1 ∧ v = (T.data h hK).c 0) := by
  have := T.one F _ _ _ _ a (T.data h hK).anchor
    (ConnectedComponent.exact (T.data h hK).comp.symm)
  exact Sym2.eq_iff.1 this

theorem isTail_swap {F : Fin k} {u v : V} (a : (T.A F).Adj u v) :
    T.IsTail h F v ↔ ¬ T.IsTail h F u := by
  have hu := cyclic_of_anchor a
  have eq : (T.C F).connectedComponentMk v = (T.C F).connectedComponentMk u :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj (T.le F a)).symm
  set D := T.data h hu with hD
  have tail : ∀ w, (T.C F).connectedComponentMk w = (T.C F).connectedComponentMk u →
      (T.IsTail h F w ↔ D.c 0 = w) := by
    intro w hw
    have key : ∀ K (hK : T.Cyclic F K), K = (T.C F).connectedComponentMk u →
        (T.data h hK).c 0 = D.c 0 := by
      intro K hK e
      subst e
      rfl
    constructor
    · rintro ⟨hK, e⟩
      rwa [key _ hK hw] at e
    · intro e
      have hK : T.Cyclic F ((T.C F).connectedComponentMk w) := hw ▸ hu
      exact ⟨hK, by rw [key _ hK hw, e]⟩
  have ne : D.c 0 ≠ D.c 1 := D.cyc.ne_succ (by have := D.cyc.three; omega)
  rw [tail v eq, tail u rfl]
  have ends := anchor_ends (h := h) a hu
  rw [← hD] at ends
  clear tail
  generalize D.c 0 = p at ends ne ⊢
  generalize D.c 1 = q at ends ne
  rcases ends with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact ⟨fun c => absurd c ne, fun c => absurd rfl c⟩
  · rw [e1, e2]
    exact ⟨fun _ => ne, fun _ => rfl⟩

theorem match_swap {F : Fin k} {u v : V} (a : (T.A F).Adj u v) :
    T.match' h F v = (T.match' h F u).symm := by
  unfold match'
  have := isTail_swap (h := h) a
  by_cases c : T.IsTail h F u
  · rw [ite_eq_left c, ite_eq_right (fun d => this.1 d c)]
  · rw [ite_eq_right c, ite_eq_left (this.2 c), Equiv.symm_symm]

theorem rem_symm {F : Fin k} {p q : V × ZMod (2 * h + 1)} (r : T.Rem h F p q) :
    T.Rem h F q p := by
  refine ⟨r.1.symm, ?_⟩
  rw [match_swap r.1, r.2, Equiv.symm_apply_apply]

/-- The removed edge at level `x` over `u` belongs to the lift with label `lost u x`. -/
theorem diff_lost {F : Fin k} {u v : V} (a : (T.A F).Adj u v) (x : ZMod (2 * h + 1)) :
    x + T.diff h F (T.lost h F u x) u v = T.match' h F u x := by
  have hu := cyclic_of_anchor a
  set D := T.data h hu with hD
  have h3 := D.cyc.three
  have d := fun t => diff_cycle (h := h) hu t (i := 0) (by rw [← hD]; omega)
  rw [← hD] at d
  simp only [zero_add] at d
  rcases anchor_ends (h := h) a hu with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← hD] at e1 e2
  · have tl : T.IsTail h F u := ⟨hu, e1.symm⟩
    have m : T.match' h F u = dbl h := ite_eq_left tl
    have l : T.lost h F u = Equiv.refl _ := ite_eq_left tl
    have v1 : T.diff h F x u v = x := by
      conv_lhs => rw [e1, e2]
      rw [(d x).1, D.S.zero]
    rw [m, l, Equiv.refl_apply, v1]
    exact (two_mul x).symm
  · have ntl : ¬ T.IsTail h F u := by
      have tl : T.IsTail h F v := by
        have hv : T.Cyclic F ((T.C F).connectedComponentMk v) := cyclic_of_anchor a.symm
        have key : ∀ K (hK : T.Cyclic F K), K = (T.C F).connectedComponentMk u →
            (T.data h hK).c 0 = D.c 0 := by
          intro K hK e
          subst e
          rfl
        refine ⟨hv, ?_⟩
        rw [key _ hv (ConnectedComponent.connectedComponentMk_eq_of_adj (T.le F a)).symm,
          e2]
      exact (isTail_swap a).1 tl
    have m : T.match' h F u = (dbl h).symm := ite_eq_right ntl
    have l : T.lost h F u = (dbl h).symm := ite_eq_right ntl
    have v1 : T.diff h F ((dbl h).symm x) u v = -(dbl h).symm x := by
      conv_lhs => arg 5; rw [e1]
      conv_lhs => arg 6; rw [e2]
      rw [(d _).2, D.S.zero]
    rw [m, l, v1]
    change x + -((h + 1) * x) = (h + 1) * x
    linear_combination (-x) * two_mul_add_one_eq_zero h

/-! #### One repair on each cycle of the anchor graph -/

variable (T)

/-- A component of the anchor graph which contains a cycle. -/
def AnchorCyclic (κ : T.anchors.ConnectedComponent) : Prop :=
  ∃ a b, T.anchors.connectedComponentMk a = κ ∧ T.anchors.Adj a b ∧
    (T.anchors.deleteEdges {s(a, b)}).Reachable a b

/-- The repaired edge of an anchor cycle, with its two neighbouring anchors. -/
structure Repair (κ : T.anchors.ConnectedComponent) where
  u : V
  v : V
  w₁ : V
  w₂ : V
  F : Fin k
  G : Fin k
  comp : T.anchors.connectedComponentMk u = κ
  edge : (T.A G).Adj u v
  cyc : (T.anchors.deleteEdges {s(u, v)}).Reachable u v
  left : (T.A F).Adj u w₁
  right : (T.A F).Adj v w₂
  ne₁ : w₁ ≠ v
  ne₂ : w₂ ≠ u

omit [Finite V] in
theorem nonempty_repair (κ : {κ // T.AnchorCyclic κ}) : Nonempty (T.Repair κ.1) := by
  obtain ⟨a, b, e, ab, r⟩ := κ.2
  obtain ⟨u, v, w₁, w₂, F, au, uv, r', h1, h2, n1, n2⟩ := T.repairable a b ab r
  obtain ⟨G, g⟩ := T.anchors_adj.1 uv
  exact ⟨⟨u, v, w₁, w₂, F, G, by rw [← e]; exact (ConnectedComponent.sound au).symm, g, r',
    h1, h2, n1, n2⟩⟩

noncomputable def rep (κ : {κ // T.AnchorCyclic κ}) : T.Repair κ.1 :=
  Classical.choice (T.nonempty_repair κ)

variable {T}

omit [Finite V] in
theorem anchors_of {F : Fin k} {a b : V} (e : (T.A F).Adj a b) : T.anchors.Adj a b :=
  T.anchors_adj.2 ⟨F, e⟩

omit [Finite V] in
theorem Repair.comp_v {κ : T.anchors.ConnectedComponent} (R : T.Repair κ) :
    T.anchors.connectedComponentMk R.v = κ :=
  (ConnectedComponent.connectedComponentMk_eq_of_adj (anchors_of R.edge)).symm.trans R.comp

omit [Finite V] in
/-- A repaired edge is determined by either of its ends. -/
theorem rep_eq {κ κ' : {κ // T.AnchorCyclic κ}} {a : V}
    (x : a = (T.rep κ).u ∨ a = (T.rep κ).v) (y : a = (T.rep κ').u ∨ a = (T.rep κ').v) :
    κ = κ' := by
  have get : ∀ κ : {κ // T.AnchorCyclic κ}, a = (T.rep κ).u ∨ a = (T.rep κ).v →
      T.anchors.connectedComponentMk a = κ.1 := by
    rintro κ (e | e)
    · rw [e]; exact (T.rep κ).comp
    · rw [e]; exact (T.rep κ).comp_v
  exact Subtype.ext ((get κ x).symm.trans (get κ' y))

omit [Finite V] in
/-- The anchors next to the repaired edges lie in different components of their colour. -/
theorem side_comp {κ κ' : {κ // T.AnchorCyclic κ}} {F : Fin k} {a a' w w' : V}
    (x : a = (T.rep κ).u ∨ a = (T.rep κ).v) (y : a' = (T.rep κ').u ∨ a' = (T.rep κ').v)
    (e : (T.A F).Adj a w) (e' : (T.A F).Adj a' w')
    (c : (T.C F).connectedComponentMk a = (T.C F).connectedComponentMk a') :
    κ = κ' ∧ s(a, w) = s(a', w') := by
  have same := T.one F _ _ _ _ e e' (ConnectedComponent.exact c)
  refine ⟨?_, same⟩
  have get : ∀ κ : {κ // T.AnchorCyclic κ}, ∀ a, a = (T.rep κ).u ∨ a = (T.rep κ).v →
      T.anchors.connectedComponentMk a = κ.1 := by
    rintro κ a (e | e)
    · rw [e]; exact (T.rep κ).comp
    · rw [e]; exact (T.rep κ).comp_v
  refine Subtype.ext ((get κ a x).symm.trans (Eq.trans ?_ (get κ' a' y)))
  rcases Sym2.eq_iff.1 same with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
  · rw [h1]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (anchors_of e')).symm

omit [Finite V] in
theorem u_ne_v {κ : {κ // T.AnchorCyclic κ}} : (T.rep κ).u ≠ (T.rep κ).v :=
  (T.rep κ).edge.ne

omit [Finite V] in
theorem left_ne_right {κ κ' : {κ // T.AnchorCyclic κ}} (F : Fin k) (hF : (T.rep κ).F = F)
    (hF' : (T.rep κ').F = F) :
    (T.C F).connectedComponentMk (T.rep κ).u ≠ (T.C F).connectedComponentMk (T.rep κ').v := by
  intro c
  have l : (T.A F).Adj (T.rep κ).u (T.rep κ).w₁ := hF ▸ (T.rep κ).left
  have r : (T.A F).Adj (T.rep κ').v (T.rep κ').w₂ := hF' ▸ (T.rep κ').right
  obtain ⟨rfl, same⟩ := side_comp (.inl rfl) (.inr rfl) l r c
  rcases Sym2.eq_iff.1 same with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact u_ne_v h1
  · exact (T.rep κ).ne₁ h2

/-- Deleting the repaired edges leaves the anchor graph without cycles. -/
theorem acyclic_unrepaired :
    (T.anchors.deleteEdges {e | ∃ κ, e = s((T.rep κ).u, (T.rep κ).v)}).IsAcyclic := by
  intro z w hw
  set w' := w.mapLe (deleteEdges_le _) with hw'
  have cyc : w'.IsCycle := hw.mapLe _
  have mem : ∀ e ∈ w'.edges, e ∉ {e | ∃ κ, e = s((T.rep κ).u, (T.rep κ).v)} := by
    intro e he
    rw [hw', Walk.edges_mapLe_eq_edges] at he
    have := w.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2
  have hz : T.AnchorCyclic (T.anchors.connectedComponentMk z) := by
    have ad := w'.adj_snd cyc.not_nil
    refine ⟨z, w'.snd, rfl, ?_⟩
    exact adj_and_reachable_delete_edges_iff_exists_cycle.2
      ⟨z, w', cyc, w'.mk_start_snd_mem_edges cyc.not_nil⟩
  set κ : {κ // T.AnchorCyclic κ} := ⟨_, hz⟩ with hκ
  have deg : ∀ v, (T.anchors.neighborSet v).ncard ≤ 2 := T.anchorDegree
  have closed : ∀ a b, T.anchors.Adj a b → a ∈ w'.support → b ∈ w'.support :=
    fun a b ab ha => w'.snd_mem_support_of_mem_edges (cycle_closed deg cyc ha ab)
  have walk : ∀ {a b : V} (p : T.anchors.Walk a b), a ∈ w'.support → b ∈ w'.support := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (closed _ _ hab ha)
  obtain ⟨p⟩ := ConnectedComponent.exact (T.rep κ).comp.symm
  have um := walk p w'.start_mem_support
  have edge := cycle_closed deg cyc um (anchors_of (T.rep κ).edge)
  exact mem _ edge ⟨κ, rfl⟩

/-! #### The forests -/

variable (T h)

open Classical in
/-- The relabelling of the lifts on a component, chosen so that repairs meet. -/
noncomputable def relabel (F : Fin k) (K : (T.C F).ConnectedComponent) :
    ZMod (2 * h + 1) ≃ ZMod (2 * h + 1) :=
  if hl : ∃ κ, (T.rep κ).F = F ∧ (T.C F).connectedComponentMk (T.rep κ).u = K then
    (T.lost h F (T.rep hl.choose).u).symm
  else if hr : ∃ κ, (T.rep κ).F = F ∧ (T.C F).connectedComponentMk (T.rep κ).v = K then
    (T.lost h F (T.rep hr.choose).v).symm.trans
      (T.match' h (T.rep hr.choose).G (T.rep hr.choose).u).symm
  else Equiv.refl _

/-- The lifts of colour `F` in forest `j`, without the removed edges. -/
def base (F : Fin k) (j : ZMod (2 * h + 1)) : SimpleGraph (V × ZMod (2 * h + 1)) where
  Adj p q := (T.C F).Adj p.1 q.1 ∧
    q.2 = p.2 + T.diff h F ((T.relabel h F ((T.C F).connectedComponentMk p.1)).symm j) p.1 q.1 ∧
    ¬ T.Rem h F p q
  symm := ⟨fun p q ⟨a, e, r⟩ => by
    refine ⟨a.symm, ?_, fun r' => r (rem_symm r')⟩
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj a, (diff_swap_bij F a).1, e]
    ring⟩
  loopless := ⟨fun p ⟨a, _⟩ => a.ne rfl⟩

/-- The repaired edges in forest `j` of colour `F`. -/
def repairs (F : Fin k) (j : ZMod (2 * h + 1)) : Set (Sym2 (V × ZMod (2 * h + 1))) :=
  {e | ∃ κ, (T.rep κ).F = F ∧
    e = s(((T.rep κ).u, j), ((T.rep κ).v, T.match' h (T.rep κ).G (T.rep κ).u j))}

/-- Forest `j` of colour `F`. -/
def forest (F : Fin k) (j : ZMod (2 * h + 1)) : SimpleGraph (V × ZMod (2 * h + 1)) :=
  T.base h F j ⊔ fromEdgeSet (T.repairs h F j)

/-- The extra forest: the removed edges which are not used for a repair. -/
def spare : SimpleGraph (V × ZMod (2 * h + 1)) where
  Adj p q := (∃ F, T.Rem h F p q) ∧ ¬ ∃ κ, s(p.1, q.1) = s((T.rep κ).u, (T.rep κ).v)
  symm := ⟨fun p q ⟨⟨F, r⟩, n⟩ => ⟨⟨F, rem_symm r⟩, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun p ⟨⟨_, r⟩, _⟩ => r.1.ne rfl⟩

variable {T h}

theorem relabel_left (κ : {κ // T.AnchorCyclic κ}) {F : Fin k} (hF : (T.rep κ).F = F) :
    T.relabel h F ((T.C F).connectedComponentMk (T.rep κ).u)
      = (T.lost h F (T.rep κ).u).symm := by
  have hl : ∃ κ', (T.rep κ').F = F ∧ (T.C F).connectedComponentMk (T.rep κ').u
      = (T.C F).connectedComponentMk (T.rep κ).u := ⟨κ, hF, rfl⟩
  have e : hl.choose = κ := by
    have s := hl.choose_spec
    have l : (T.A F).Adj (T.rep hl.choose).u (T.rep hl.choose).w₁ := by
      have := (T.rep hl.choose).left
      rwa [s.1] at this
    have l' : (T.A F).Adj (T.rep κ).u (T.rep κ).w₁ := hF ▸ (T.rep κ).left
    exact (side_comp (.inl rfl) (.inl rfl) l l' s.2).1
  rw [relabel, dite_eq_left hl, e]

theorem relabel_right (κ : {κ // T.AnchorCyclic κ}) {F : Fin k} (hF : (T.rep κ).F = F) :
    T.relabel h F ((T.C F).connectedComponentMk (T.rep κ).v)
      = (T.lost h F (T.rep κ).v).symm.trans (T.match' h (T.rep κ).G (T.rep κ).u).symm := by
  have nl : ¬ ∃ κ', (T.rep κ').F = F ∧ (T.C F).connectedComponentMk (T.rep κ').u
      = (T.C F).connectedComponentMk (T.rep κ).v := by
    rintro ⟨κ', f, e⟩
    exact left_ne_right F f hF e
  have hr : ∃ κ', (T.rep κ').F = F ∧ (T.C F).connectedComponentMk (T.rep κ').v
      = (T.C F).connectedComponentMk (T.rep κ).v := ⟨κ, hF, rfl⟩
  have e : hr.choose = κ := by
    have s := hr.choose_spec
    have r : (T.A F).Adj (T.rep hr.choose).v (T.rep hr.choose).w₂ := by
      have := (T.rep hr.choose).right
      rwa [s.1] at this
    have r' : (T.A F).Adj (T.rep κ).v (T.rep κ).w₂ := hF ▸ (T.rep κ).right
    exact (side_comp (.inr rfl) (.inr rfl) r r' s.2).1
  rw [relabel, dite_eq_right nl, dite_eq_left hr, e]

theorem base_comp {F : Fin k} {j : ZMod (2 * h + 1)} {p q : V × ZMod (2 * h + 1)}
    (a : (T.base h F j).Adj p q) :
    (T.C F).connectedComponentMk p.1 = (T.C F).connectedComponentMk q.1 :=
  ConnectedComponent.connectedComponentMk_eq_of_adj a.1

/-- Lifts of a cyclic component form one cycle, and the removed edge opens it. -/
theorem acyclic_cyclic {F : Fin k} {K : (T.C F).ConnectedComponent} (hK : T.Cyclic F K)
    (j : ZMod (2 * h + 1)) (H : SimpleGraph (V × ZMod (2 * h + 1)))
    (hH : ∀ p q, H.Adj p q → (T.base h F j).Adj p q ∧ (T.C F).connectedComponentMk p.1 = K) :
    H.IsAcyclic := by
  set D := T.data h hK with hD
  have h3 := D.cyc.three
  have : NeZero ((2 * h + 1) * D.l) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set t := (T.relabel h F K).symm j with ht
  have total : ∀ p q, H.Adj p q → (T.C F).connectedComponentMk p.1 = K := fun p q a => (hH p q a).2
  choose idx idx_lt idx_eq using fun (v : V) (hv : (T.C F).connectedComponentMk v = K) =>
    D.mem hv
  have idx_c : ∀ i < D.l, ∀ hv, idx (D.c i) hv = i :=
    fun i hi hv => D.cyc.inj _ _ (idx_lt _ hv) hi (idx_eq _ hv)
  classical
  set off : V → ℕ := fun v =>
    if hv : (T.C F).connectedComponentMk v = K then idx v hv else 0 with hoff
  have off_c : ∀ i < D.l, off (D.c i) = i := by
    intro i hi
    have hv := D.comp_eq i hi
    simp only [hoff, dite_eq_left hv]
    exact idx_c i hi hv
  have off_of : ∀ v, (T.C F).connectedComponentMk v = K → off v < D.l ∧ D.c (off v) = v := by
    intro v hv
    simp only [hoff, dite_eq_left hv]
    exact ⟨idx_lt v hv, idx_eq v hv⟩
  set level : V × ZMod (2 * h + 1) → ZMod (2 * h + 1) :=
    fun p => p.2 - ∑ n ∈ range (off p.1), D.S.s t n with hlevel
  set pos : V × ZMod (2 * h + 1) → ℕ := fun p => (level p).val * D.l + off p.1 with hpos
  have pos_lt : ∀ p, (T.C F).connectedComponentMk p.1 = K → pos p < (2 * h + 1) * D.l := by
    intro p hp
    have a := ZMod.val_lt (level p)
    have b := (off_of p.1 hp).1
    have : ((level p).val + 1) * D.l ≤ (2 * h + 1) * D.l := Nat.mul_le_mul_right _ a
    rw [add_one_mul] at this
    simp only [hpos]
    omega
  set f : V × ZMod (2 * h + 1) → ZMod ((2 * h + 1) * D.l) := fun p => (pos p : ℕ) with hf
  have inj : ∀ p q, (T.C F).connectedComponentMk p.1 = K →
      (T.C F).connectedComponentMk q.1 = K → f p = f q → p = q := by
    intro p q hp hq e
    have e' := natCast_inj_of_lt (pos_lt p hp) (pos_lt q hq) e
    have a := (off_of p.1 hp)
    have b := (off_of q.1 hq)
    have oe : off p.1 = off q.1 := by
      have := congrArg (· % D.l) e'
      simpa only [hpos, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.1,
        Nat.mod_eq_of_lt b.1] using this
    have le : level p = level q := by
      refine ZMod.val_injective _ ?_
      simp only [hpos, oe, add_left_inj] at e'
      exact Nat.eq_of_mul_eq_mul_right (by omega) e'
    have v : p.1 = q.1 := by rw [← a.2, ← b.2, oe]
    refine Prod.ext v ?_
    simp only [hlevel, oe] at le
    exact sub_left_injective le
  -- every edge of the lift advances the position by one
  have fwd : ∀ i < D.l, ∀ x : ZMod (2 * h + 1),
      f (D.c (i + 1), x + D.S.s t i) = f (D.c i, x) + 1 := by
    intro i hi x
    simp only [hf, hpos, hlevel, off_c i hi]
    rcases lt_or_eq_of_le (show i + 1 ≤ D.l by omega) with c | c
    · rw [off_c (i + 1) c, sum_range_succ,
        show x + D.S.s t i - (∑ n ∈ range i, D.S.s t n + D.S.s t i)
          = x - ∑ n ∈ range i, D.S.s t n by ring]
      push_cast
      ring
    · have z : D.c (i + 1) = D.c 0 := by rw [c, ← D.cyc.period, Nat.mod_self]
      rw [z, off_c 0 (by omega), sum_range_zero, sub_zero, add_zero]
      have lap : x + D.S.s t i = (x - ∑ n ∈ range i, D.S.s t n) + 1 := by
        have one : ∑ n ∈ range (i + 1), D.S.s t n = 1 := by
          rw [c]
          exact D.S.lap t
        rw [sum_range_succ] at one
        linear_combination one
      set y := x - ∑ n ∈ range i, D.S.s t n with hy
      rw [lap, ← Nat.cast_succ, ZMod.natCast_eq_natCast_iff]
      have e : y.val * D.l + i + 1 = (y.val + 1) * D.l := by
        rw [add_one_mul]
        omega
      rw [Nat.succ_eq_add_one, e]
      refine Nat.ModEq.mul_right' _ ?_
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, Nat.cast_one]
  have edges : ∀ p q, H.Adj p q →
      (∃ i < D.l, p.1 = D.c i ∧ q.1 = D.c (i + 1) ∧ q.2 = p.2 + D.S.s t i) ∨
      (∃ i < D.l, q.1 = D.c i ∧ p.1 = D.c (i + 1) ∧ p.2 = q.2 + D.S.s t i) := by
    intro p q a
    obtain ⟨⟨ad, e, _⟩, hp⟩ := hH p q a
    rw [hp, ← ht] at e
    obtain ⟨i, hi, c⟩ := D.mem hp
    rw [← c] at ad
    rcases seq_closed (T.degree F) D.cyc D.adj hi ad with q1 | ⟨n, hn, e1, q1⟩
    · refine .inl ⟨i, hi, c.symm, q1, ?_⟩
      rw [e, ← c, q1, (diff_cycle hK t hi).1]
    · refine .inr ⟨n, hn, q1, by rw [e1, c], ?_⟩
      rw [e, ← c, ← e1, q1, (diff_cycle hK t hn).2, ← hD]
      ring
  have step : ∀ p q, H.Adj p q → f q = f p + 1 ∨ f p = f q + 1 := by
    intro p q a
    rcases edges p q a with ⟨i, hi, p1, q1, e⟩ | ⟨i, hi, q1, p1, e⟩
    · left
      rw [show q = (D.c (i + 1), p.2 + D.S.s t i) from Prod.ext q1 e, fwd i hi, ← p1]
    · right
      rw [show p = (D.c (i + 1), q.2 + D.S.s t i) from Prod.ext p1 e, fwd i hi, ← q1]
  refine acyclic_of_cyclic_numbering f
    (fun a b x y ax by' e => inj a b (total a x ax) (total b y by') e)
    (f (D.c 0, t)) step (fun p q a hp hq => ?_)
  have c0 : (T.C F).connectedComponentMk (D.c 0) = K := D.comp
  have pe := inj p (D.c 0, t) (total p q a) c0 hp
  have q1 : (T.C F).connectedComponentMk q.1 = K := total q p a.symm
  have c1 : (T.C F).connectedComponentMk (D.c 1) = K := D.comp_eq 1 (by omega)
  have qe : q = (D.c 1, t + D.S.s t 0) := by
    refine inj _ _ q1 c1 ?_
    have := fwd 0 (by omega) t
    rw [zero_add] at this
    rw [hq, this]
  rw [D.S.zero] at qe
  have tl : T.IsTail h F (D.c 0) := by
    have key : ∀ K' (hK' : T.Cyclic F K'), K' = K → (T.data h hK').c 0 = D.c 0 := by
      intro K' hK' e
      subst e
      rfl
    have hv : T.Cyclic F ((T.C F).connectedComponentMk (D.c 0)) := by rw [c0]; exact hK
    exact ⟨hv, key _ hv c0⟩
  refine (hH p q a).1.2.2 ?_
  rw [pe, qe]
  refine ⟨D.anchor, ?_⟩
  change t + t = T.match' h F (D.c 0) t
  rw [match', ite_eq_left tl]
  exact (two_mul t).symm

theorem acyclic_base (F : Fin k) (j : ZMod (2 * h + 1)) : (T.base h F j).IsAcyclic := by
  refine acyclic_of_classes (fun p => (T.C F).connectedComponentMk p.1)
    (fun p q a => base_comp a)
    (fun K =>
      { Adj := fun p q => (T.base h F j).Adj p q ∧ (T.C F).connectedComponentMk p.1 = K
        symm := ⟨fun p q ⟨a, e⟩ => ⟨a.symm, (base_comp a).symm.trans e⟩⟩
        loopless := ⟨fun p ⟨a, _⟩ => a.ne rfl⟩ })
    (fun K => ?_) (fun p q a => ⟨a, rfl⟩)
  by_cases hK : T.Cyclic F K
  · exact acyclic_cyclic hK j _ fun p q a => a
  · refine acyclic_of_hom (H := T.C F \ T.A F) ⟨Prod.fst, fun {p q} a => ?_⟩ (T.breaks F) ?_
    · refine ⟨a.1.1, fun an => hK ⟨p.1, q.1, an, a.2⟩⟩
    · intro p q r a b e
      change q.1 = r.1 at e
      refine Prod.ext e ?_
      rw [a.1.2.1, b.1.2.1, e]

theorem acyclic_forest (F : Fin k) (j : ZMod (2 * h + 1)) : (T.forest h F j).IsAcyclic := by
  classical
  have : Fintype {κ // T.AnchorCyclic κ} := Fintype.ofFinite _
  set end_ : {κ // T.AnchorCyclic κ} → (V × ZMod (2 * h + 1)) × (V × ZMod (2 * h + 1)) :=
    fun κ => (((T.rep κ).u, j), ((T.rep κ).v, T.match' h (T.rep κ).G (T.rep κ).u j)) with hend
  set s' := (univ.filter fun κ => (T.rep κ).F = F).image end_ with hs
  have e : T.repairs h F j = {x | ∃ e ∈ s', x = s(e.1, e.2)} := by
    ext x
    simp only [repairs, hs, mem_image, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨κ, f, rfl⟩
      exact ⟨end_ κ, ⟨κ, f, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨κ, f, rfl⟩, rfl⟩
      exact ⟨κ, f, rfl⟩
  have mem : ∀ e ∈ s', ∃ κ, (T.rep κ).F = F ∧ end_ κ = e := by
    intro e he
    simpa only [hs, mem_image, mem_filter, mem_univ, true_and] using he
  rw [forest, e]
  refine acyclic_add_edges (fun p => (T.C F).connectedComponentMk p.1) (acyclic_base F j)
    (fun p q a => base_comp a) s' (fun e he => ?_) (fun e he e' he' ne => ?_)
  · obtain ⟨κ, f, rfl⟩ := mem e he
    exact left_ne_right F f f
  · obtain ⟨κ, f, rfl⟩ := mem e he
    obtain ⟨κ', f', rfl⟩ := mem e' he'
    have nk : κ ≠ κ' := fun c => ne (by rw [c])
    refine ⟨left_ne_right F f' f, fun c => nk ?_⟩
    have r : (T.A F).Adj (T.rep κ).v (T.rep κ).w₂ := f ▸ (T.rep κ).right
    have r' : (T.A F).Adj (T.rep κ').v (T.rep κ').w₂ := f' ▸ (T.rep κ').right
    exact (side_comp (.inr rfl) (.inr rfl) r r' c.symm).1

theorem acyclic_spare : (T.spare h).IsAcyclic := by
  refine acyclic_of_hom (H := T.anchors.deleteEdges {e | ∃ κ, e = s((T.rep κ).u, (T.rep κ).v)})
    ⟨Prod.fst, fun {p q} a => ?_⟩ acyclic_unrepaired ?_
  · obtain ⟨⟨F, r⟩, n⟩ := a
    rw [deleteEdges_adj]
    exact ⟨anchors_of r.1, n⟩
  · rintro p q r ⟨⟨F, a⟩, _⟩ ⟨⟨F', b⟩, _⟩ e
    change q.1 = r.1 at e
    obtain rfl := color_unique T a.1 (e ▸ b.1)
    exact Prod.ext e (a.2.trans b.2.symm)

theorem degree_spare (p : V × ZMod (2 * h + 1)) : ((T.spare h).neighborSet p).ncard ≤ 2 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn Prod.fst (t := T.anchors.neighborSet p.1)
    (fun q hq => ?_) (fun q hq r hr e => ?_) (Set.toFinite _)) (T.anchorDegree p.1)
  · obtain ⟨⟨F, a⟩, _⟩ := hq
    exact anchors_of a.1
  · obtain ⟨⟨F, a⟩, _⟩ := hq
    obtain ⟨⟨F', b⟩, _⟩ := hr
    obtain rfl := color_unique T a.1 (e ▸ b.1)
    exact Prod.ext e (a.2.trans b.2.symm)

theorem degree_forest (F : Fin k) (j : ZMod (2 * h + 1)) (p : V × ZMod (2 * h + 1)) :
    ((T.forest h F j).neighborSet p).ncard ≤ 2 := by
  have injb : Set.InjOn Prod.fst ((T.base h F j).neighborSet p) := by
    intro q hq r hr e
    refine Prod.ext e ?_
    rw [hq.2.1, hr.2.1, e]
  have sub : (T.forest h F j).neighborSet p
      = (T.base h F j).neighborSet p ∪ (fromEdgeSet (T.repairs h F j)).neighborSet p := by
    ext q
    rfl
  rw [sub]
  by_cases hr : ∃ q, (fromEdgeSet (T.repairs h F j)).Adj p q
  swap
  · have : (fromEdgeSet (T.repairs h F j)).neighborSet p = ∅ := by
      ext q
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun a => hr ⟨q, a⟩
    rw [this, Set.union_empty]
    exact le_trans (Set.ncard_le_ncard_of_injOn Prod.fst (t := (T.C F).neighborSet p.1)
      (fun q hq => hq.1) injb (Set.toFinite _)) (T.degree F p.1)
  obtain ⟨q, ⟨κ, fF, eq⟩, ne⟩ := hr
  have ends : (p.1 = (T.rep κ).u ∧ p.2 = j) ∨
      (p.1 = (T.rep κ).v ∧ p.2 = T.match' h (T.rep κ).G (T.rep κ).u j) := by
    rcases Sym2.eq_iff.1 eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact .inl (Prod.mk.inj h1)
    · exact .inr (Prod.mk.inj h1)
  have end1 : p.1 = (T.rep κ).u ∨ p.1 = (T.rep κ).v := ends.imp And.left And.left
  -- the repair partner is unique
  have one : ((fromEdgeSet (T.repairs h F j)).neighborSet p).ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => ?_
    have get : ∀ a, (fromEdgeSet (T.repairs h F j)).Adj p a →
        s(p, a) = s(((T.rep κ).u, j), ((T.rep κ).v, T.match' h (T.rep κ).G (T.rep κ).u j)) := by
      rintro a ⟨⟨κ', _, e⟩, _⟩
      have : p.1 = (T.rep κ').u ∨ p.1 = (T.rep κ').v := by
        rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact .inl (Prod.mk.inj h1).1
        · exact .inr (Prod.mk.inj h1).1
      obtain rfl := rep_eq end1 this
      exact e
    exact Sym2.congr_right.1 ((get a ha).trans (get b hb).symm)
  -- the anchor at this vertex is missing from the forest
  obtain ⟨w, aw, lab⟩ : ∃ w, (T.A F).Adj p.1 w ∧
      (T.relabel h F ((T.C F).connectedComponentMk p.1)).symm j = T.lost h F p.1 p.2 := by
    rcases ends with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨(T.rep κ).w₁, a ▸ fF ▸ (T.rep κ).left, ?_⟩
      rw [a, relabel_left κ fF, Equiv.symm_symm, b]
    · refine ⟨(T.rep κ).w₂, a ▸ fF ▸ (T.rep κ).right, ?_⟩
      rw [a, relabel_right κ fF, b]
      rfl
  have two : ((T.base h F j).neighborSet p).ncard ≤ 1 := by
    have le := Set.ncard_le_ncard_of_injOn Prod.fst (s := (T.base h F j).neighborSet p)
      (t := (T.C F).neighborSet p.1 \ {w}) (fun q hq => ⟨hq.1, fun c => ?_⟩) injb
      (Set.toFinite _)
    · refine le.trans ?_
      rw [Set.ncard_sdiff_singleton_of_mem
        (show w ∈ (T.C F).neighborSet p.1 from T.le F aw)]
      have := T.degree F p.1
      omega
    · rw [Set.mem_singleton_iff] at c
      refine hq.2.2 ⟨c ▸ aw, ?_⟩
      rw [hq.2.1, lab, c]
      exact diff_lost aw p.2
  exact le_trans (Set.ncard_union_le _ _) (by omega)

theorem forestPartition (Q : SimpleGraph V) (hQ : ∀ a b, Q.Adj a b ↔ ∃ F, (T.C F).Adj a b) :
    ForestPartition (blowup Q (2 * h + 1)) (Option (Fin k × ZMod (2 * h + 1))) := by
  refine ⟨fun i => i.elim (T.spare h) fun x => T.forest h x.1 x.2, fun i => ?_, fun i => ?_,
    ?_⟩
  · cases i with
    | none => exact ⟨acyclic_spare, degree_spare⟩
    | some x => exact ⟨acyclic_forest x.1 x.2, degree_forest x.1 x.2⟩
  · have up : ∀ F a b, (T.C F).Adj a b → Q.Adj a b := fun F a b c => (hQ a b).2 ⟨F, c⟩
    cases i with
    | none =>
      rintro p q ⟨⟨F, r⟩, _⟩
      exact up F _ _ (T.le F r.1)
    | some x =>
      rintro p q (a | ⟨⟨κ, _, e⟩, _⟩)
      · exact up x.1 _ _ a.1
      have uv : Q.Adj (T.rep κ).u (T.rep κ).v :=
        up (T.rep κ).G _ _ (T.le _ (T.rep κ).edge)
      change Q.Adj p.1 q.1
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact uv
      · rw [h1, h2]
        exact uv.symm
  rintro ⟨a, x⟩ ⟨b, y⟩ hab
  obtain ⟨F, ab⟩ := (hQ a b).1 hab
  have col : ∀ F' p q, p = (a, x) → q = (b, y) → T.Rem h F' p q → F' = F := by
    rintro F' p q rfl rfl r
    exact T.disjoint _ _ _ _ (T.le F' r.1) ab
  -- a repaired lift always consists of removed edges
  have repRem : ∀ F' j, s(((a, x) : V × ZMod (2 * h + 1)), (b, y)) ∈ T.repairs h F' j →
      ∃ κ, (T.rep κ).F = F' ∧ s(a, b) = s((T.rep κ).u, (T.rep κ).v) ∧
        T.Rem h F (a, x) (b, y) ∧ (a = (T.rep κ).u ∧ j = x ∨ a = (T.rep κ).v ∧ j = y) := by
    rintro F' j ⟨κ, f, e⟩
    have edge := (T.rep κ).edge
    have Gc : (T.rep κ).G = F := by
      have c := T.le _ edge
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1] at c
        exact T.disjoint _ _ _ _ c ab
      · rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1] at c
        exact T.disjoint _ _ _ _ c ab.symm
    refine ⟨κ, f, ?_⟩
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a1, x1⟩ := Prod.mk.inj h1
      obtain ⟨b1, y1⟩ := Prod.mk.inj h2
      refine ⟨by rw [a1, b1], ?_, .inl ⟨a1, x1.symm⟩⟩
      rw [← Gc]
      exact ⟨by rw [a1, b1]; exact edge, by rw [y1, x1, a1]⟩
    · obtain ⟨a1, x1⟩ := Prod.mk.inj h1
      obtain ⟨b1, y1⟩ := Prod.mk.inj h2
      refine ⟨by rw [a1, b1, Sym2.eq_swap], ?_, .inr ⟨a1, y1.symm⟩⟩
      rw [← Gc]
      refine rem_symm ⟨by rw [a1, b1]; exact edge, ?_⟩
      change x = T.match' h (T.rep κ).G b y
      rw [x1, y1, b1]
  by_cases hr : T.Rem h F (a, x) (b, y)
  · by_cases hk : ∃ κ, s(a, b) = s((T.rep κ).u, (T.rep κ).v)
    · obtain ⟨κ, e⟩ := hk
      obtain ⟨j, hj⟩ : ∃ j, s(((a, x) : V × ZMod (2 * h + 1)), (b, y))
          = s(((T.rep κ).u, j), ((T.rep κ).v, T.match' h (T.rep κ).G (T.rep κ).u j)) := by
        have edge := (T.rep κ).edge
        have Gc : (T.rep κ).G = F := by
          have c := T.le _ edge
          rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2] at c
            exact T.disjoint _ _ _ _ c ab
          · rw [← h1, ← h2] at c
            exact T.disjoint _ _ _ _ c ab.symm
        rw [Gc]
        rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨x, ?_⟩
          rw [← h1, ← h2, show y = T.match' h F a x from hr.2]
        · refine ⟨y, ?_⟩
          rw [← h1, ← h2]
          have := (rem_symm hr).2
          change x = T.match' h F b y at this
          rw [this, Sym2.eq_swap]
      have inF : (T.forest h (T.rep κ).F j).Adj (a, x) (b, y) := by
        refine .inr ⟨⟨κ, rfl, hj⟩, fun c => ?_⟩
        exact ab.ne (Prod.mk.inj c).1
      refine ⟨some ((T.rep κ).F, j), inF, fun i hi => ?_⟩
      cases i with
      | none => exact absurd ⟨κ, e⟩ hi.2
      | some z =>
        rcases hi with base | ⟨mem, _⟩
        · have : z.1 = F := T.disjoint _ _ _ _ base.1 ab
          exact absurd (this ▸ hr) base.2.2
        obtain ⟨κ', f, e', _, ends⟩ := repRem _ _ mem
        have ae : ∀ κ'' : {κ // T.AnchorCyclic κ}, s(a, b) = s((T.rep κ'').u, (T.rep κ'').v) →
            a = (T.rep κ'').u ∨ a = (T.rep κ'').v := by
          intro κ'' q
          rcases Sym2.eq_iff.1 q with ⟨h1, _⟩ | ⟨h1, _⟩
          exacts [.inl h1, .inr h1]
        obtain rfl := rep_eq (ae κ' e') (ae κ e)
        obtain ⟨κ₀, _, e₀, _, ends₀⟩ := repRem _ _
          (show _ ∈ T.repairs h (T.rep κ').F j from ⟨κ', rfl, hj⟩)
        obtain rfl := rep_eq (ae κ₀ e₀) (ae κ' e')
        obtain ⟨κ₁, _, e₁, _, ends₁⟩ := repRem _ _ mem
        obtain rfl := rep_eq (ae κ₁ e₁) (ae κ₀ e')
        have jz : z.2 = j := by
          rcases ends₁ with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases ends₀ with ⟨p2, q2⟩ | ⟨p2, q2⟩
          · rw [q1, q2]
          · exact absurd (p1.symm.trans p2) u_ne_v
          · exact absurd (p2.symm.trans p1) u_ne_v
          · rw [q1, q2]
        exact congrArg some (Prod.ext f.symm jz)
    · refine ⟨none, ⟨⟨F, hr⟩, hk⟩, fun i hi => ?_⟩
      cases i with
      | none => rfl
      | some z =>
        rcases hi with base | ⟨mem, _⟩
        · have : z.1 = F := T.disjoint _ _ _ _ base.1 ab
          exact absurd (this ▸ hr) base.2.2
        obtain ⟨κ, _, e, _⟩ := repRem _ _ mem
        exact absurd ⟨κ, e⟩ hk
  · obtain ⟨t, ht⟩ := (diff_swap_bij (h := h) F ab).2.2 (y - x)
    simp only at ht
    set j := T.relabel h F ((T.C F).connectedComponentMk a) t with hj
    have inB : (T.base h F j).Adj (a, x) (b, y) := by
      refine ⟨ab, ?_, hr⟩
      change y = x + T.diff h F ((T.relabel h F ((T.C F).connectedComponentMk a)).symm j) a b
      rw [hj, Equiv.symm_apply_apply, ht]
      ring
    refine ⟨some (F, j), .inl inB, fun i hi => ?_⟩
    cases i with
    | none =>
      obtain ⟨⟨F', r⟩, _⟩ := hi
      exact absurd (col F' _ _ rfl rfl r ▸ r) hr
    | some z =>
      rcases hi with base | ⟨mem, _⟩
      swap
      · obtain ⟨_, _, _, r, _⟩ := repRem _ _ mem
        exact absurd r hr
      have zF : z.1 = F := T.disjoint _ _ _ _ base.1 ab
      have e := base.2.1
      change y = x + T.diff h z.1 ((T.relabel h z.1 ((T.C z.1).connectedComponentMk a)).symm z.2)
        a b at e
      obtain ⟨F', j'⟩ := z
      subst zF
      have : (T.relabel h F' ((T.C F').connectedComponentMk a)).symm j' = t := by
        refine (diff_swap_bij (h := h) F' ab).2.1 ?_
        change T.diff h F' _ a b = T.diff h F' t a b
        rw [ht, e]
        ring
      have : j' = j := by rw [hj, ← this, Equiv.apply_symm_apply]
      rw [this]

end Template

/-- **Linear arboricity of odd anchored blow-ups.** The edges of `Q` are partitioned into `k`
graphs of maximum degree two with one anchor on every cycle, the anchors form a graph of
maximum degree two, and every cycle of anchors has an edge whose two neighbouring anchors
have the same colour. Then the blow-up of `Q` with odd fibre size `m = 2h + 1` splits into
`k m + 1` linear forests. -/
theorem hasForests_blowup {k : ℕ} [Finite V] (T : Template V k) (Q : SimpleGraph V)
    (hQ : ∀ a b, Q.Adj a b ↔ ∃ F, (T.C F).Adj a b) (h : ℕ) :
    HasForests (blowup Q (2 * h + 1)) (k * (2 * h + 1) + 1) := by
  have := (Template.forestPartition (T := T) (h := h) Q hQ).hasForests
  rwa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card] at this

end LinearArboricityBlowups
