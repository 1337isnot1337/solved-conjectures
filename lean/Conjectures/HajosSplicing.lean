import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2

/-!
# Splicing cycle decompositions across an even cut

The splice criterion of `results/hajos-cycle-decomposition/PROOF.md`, for the weighted multigraph
form of Hajós' conjecture.
-/

namespace HajosSplicing

open Finset

/-! ## Multigraphs, cycles and paths -/

section graph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (ends : E → V × V)

/-- The degree of `v` in the edge set `S`. A loop counts twice. -/
def deg (S : Finset E) (v : V) : ℕ :=
  ∑ e ∈ S, ((if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0))

/-- The edge `e` is incident with `v`. -/
def Touches (e : E) (v : V) : Prop := (ends e).1 = v ∨ (ends e).2 = v

/-- `T` is a union of components of `S`. -/
def Closed (S T : Finset E) : Prop :=
  ∀ e ∈ T, ∀ e' ∈ S, ∀ v, Touches ends e v → Touches ends e' v → e' ∈ T

/-- The edge set `S` is connected. -/
def Conn (S : Finset E) : Prop := ∀ T ⊆ S, T.Nonempty → Closed ends S T → T = S

/-- A cycle: a nonempty connected edge set with all degrees zero or two. Two parallel edges form a
cycle of length two. -/
def IsCycle (S : Finset E) : Prop :=
  S.Nonempty ∧ (∀ v, deg ends S v = 0 ∨ deg ends S v = 2) ∧ Conn ends S

/-- A decomposition of the edge set `S` into cycles. -/
structure Decomposes (D : Finset (Finset E)) (S : Finset E) : Prop where
  cycle : ∀ C ∈ D, IsCycle ends C
  disj : ∀ C ∈ D, ∀ C' ∈ D, ∀ e ∈ C, e ∈ C' → C = C'
  cover : ∀ e, e ∈ S ↔ ∃ C ∈ D, e ∈ C

/-- The graph with one extra edge from `a` to `b`. -/
def virt (a b : V) : Option E → V × V
  | none => (a, b)
  | some e => ends e

/-- `P` is a path from `a` to `b`: adding an edge from `b` to `a` gives a cycle. -/
def IsPath (P : Finset E) (a b : V) : Prop := IsCycle (virt ends a b) (insertNone P)

variable {ends}

omit [DecidableEq E] in
lemma deg_ne_zero {S : Finset E} {v : V} : deg ends S v ≠ 0 ↔ ∃ e ∈ S, Touches ends e v := by
  rw [deg, Ne, sum_eq_zero_iff]
  push Not
  refine exists_congr fun e => and_congr_right fun _ => ?_
  unfold Touches
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

lemma deg_union {S T : Finset E} (h : Disjoint S T) (v : V) :
    deg ends (S ∪ T) v = deg ends S v + deg ends T v := sum_union h

lemma deg_biUnion {ι : Type*} [DecidableEq ι] {C : Finset ι} {P : ι → Finset E}
    (h : (C : Set ι).PairwiseDisjoint P) (v : V) :
    deg ends (C.biUnion P) v = ∑ i ∈ C, deg ends (P i) v := sum_biUnion h

omit [DecidableEq E] in
lemma deg_virt (a b : V) (P : Finset E) (v : V) :
    deg (virt ends a b) (insertNone P) v
      = (if a = v then 1 else 0) + (if b = v then 1 else 0) + deg ends P v := by
  rw [deg, sum_insertNone]
  rfl

omit [DecidableEq E] in
/-- A component has the full degree at each of its vertices. -/
lemma Closed.deg_eq {S T : Finset E} (h : Closed ends S T) (sub : T ⊆ S) {v : V}
    (ne : deg ends T v ≠ 0) : deg ends T v = deg ends S v := by
  obtain ⟨e, he, tv⟩ := deg_ne_zero.mp ne
  refine sum_subset sub fun e' he' nm => ?_
  by_contra c
  have : deg ends {e'} v ≠ 0 := by rwa [deg, sum_singleton]
  obtain ⟨x, hx, tx⟩ := deg_ne_zero.mp this
  rw [mem_singleton] at hx
  exact nm (h e he e' he' v tv (hx ▸ tx))

omit [DecidableEq V] in
lemma Closed.sdiff {S T : Finset E} (h : Closed ends S T) (_ : T ⊆ S) :
    Closed ends S (S \ T) := by
  intro e he e' he' v tv tv'
  rw [mem_sdiff] at he ⊢
  exact ⟨he', fun c => he.2 (h e' c e he.1 v tv' tv)⟩

omit [DecidableEq E] in
/-- Handshaking: the degrees in an edge set cannot be odd at exactly one vertex. -/
lemma even_deg_of_others {S : Finset E} {b : V} (h : ∀ v, v ≠ b → Even (deg ends S v)) :
    Even (deg ends S b) := by
  set U : Finset V := insert b (S.image (fun e => (ends e).1) ∪ S.image (fun e => (ends e).2))
    with hU
  have total : ∑ v ∈ U, deg ends S v = 2 * S.card := by
    unfold deg
    rw [sum_comm]
    have : ∀ e ∈ S, ∑ v ∈ U,
        ((if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0)) = 2 := by
      intro e he
      have m1 : (ends e).1 ∈ U :=
        mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ he))
      have m2 : (ends e).2 ∈ U :=
        mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ he))
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left m1, ite_eq_left m2]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have rest : Even (∑ v ∈ U.erase b, deg ends S v) :=
    even_iff_two_dvd.mpr (dvd_sum fun v hv => (h v (ne_of_mem_erase hv)).two_dvd)
  have split := sum_erase_add U (fun v => deg ends S v) (mem_insert_self _ _ : b ∈ U)
  rw [total] at split
  have : Even (∑ v ∈ U.erase b, deg ends S v + deg ends S b) := split ▸ even_two_mul _
  exact (Nat.even_add.mp this).mp rest

omit [DecidableEq E] in
lemma Closed.map_some {a b : V} {P W : Finset E} (h : Closed ends P W) (na : deg ends W a = 0)
    (nb : deg ends W b = 0) :
    Closed (virt ends a b) (insertNone P) (W.map Function.Embedding.some) := by
  intro e he e' he' v tv tv'
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  have xv : Touches ends x v := tv
  have dv : deg ends W v ≠ 0 := deg_ne_zero.mpr ⟨x, hx, xv⟩
  cases e' with
  | none =>
    rcases tv' with c | c
    · exact absurd na (by rwa [show a = v from c])
    · exact absurd nb (by rwa [show b = v from c])
  | some y =>
    rw [mem_insertNone] at he'
    exact mem_map_of_mem _ (h x hx y (he' y rfl) v xv tv')

/-- A path is connected without its virtual edge. -/
lemma IsPath.conn {P : Finset E} {a b : V} (h : IsPath ends P a b) (ab : a ≠ b) :
    Conn ends P := by
  intro T sub ne closed
  by_contra TP
  have dP : ∀ v, (if a = v then 1 else 0) + (if b = v then 1 else 0) + deg ends P v = 0 ∨
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + deg ends P v = 2 := by
    intro v
    rw [← deg_virt]
    exact h.2.1 v
  have da : deg ends P a = 1 := by
    have := dP a
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm ab)] at this
    omega
  have db : deg ends P b = 1 := by
    have := dP b
    rw [ite_eq_left rfl, ite_eq_right ab] at this
    omega
  obtain ⟨W, Wsub, Wne, Wcl, Wa⟩ : ∃ W ⊆ P, W.Nonempty ∧ Closed ends P W ∧ deg ends W a = 0 := by
    have split : deg ends (P \ T) a + deg ends T a = deg ends P a := sum_sdiff sub
    by_cases c : deg ends T a = 0
    · exact ⟨T, sub, ne, closed, c⟩
    refine ⟨P \ T, sdiff_subset, ?_, closed.sdiff sub, by omega⟩
    exact sdiff_nonempty.mpr fun c' => TP (subset_antisymm sub c')
  have Wb : deg ends W b = 0 := by
    have : Even (deg ends W b) := by
      refine even_deg_of_others fun v vb => ?_
      by_cases z : deg ends W v = 0
      · rw [z]
        exact Even.zero
      have va : a ≠ v := fun e => z (e ▸ Wa)
      have := dP v
      rw [ite_eq_right va, ite_eq_right (Ne.symm vb), ← Wcl.deg_eq Wsub z] at this
      rw [Nat.even_iff]
      omega
    by_contra c
    rw [Wcl.deg_eq Wsub c, db] at this
    exact Nat.not_even_one this
  have msub : W.map Function.Embedding.some ⊆ insertNone P := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    exact some_mem_insertNone.mpr (Wsub hx)
  have := h.2.2 _ msub (Wne.map) (Wcl.map_some Wa Wb)
  have no : (none : Option E) ∈ W.map Function.Embedding.some :=
    this ▸ none_mem_insertNone
  obtain ⟨x, -, hx⟩ := mem_map.mp no
  exact Option.some_ne_none x hx

omit [DecidableEq V] [DecidableEq E] in
/-- Pairwise incident edges form a connected set. -/
lemma conn_of_meet {S : Finset E}
    (h : ∀ e ∈ S, ∀ e' ∈ S, ∃ v, Touches ends e v ∧ Touches ends e' v) : Conn ends S := by
  intro T sub ⟨e, he⟩ closed
  refine subset_antisymm sub fun e' he' => ?_
  obtain ⟨v, a, b⟩ := h e (sub he) e' he'
  exact closed e he e' he' v a b

omit [DecidableEq E] in
/-- A single edge is a path between its ends. -/
lemma isPath_single {e : E} {a b : V} (ab : a ≠ b)
    (h : ends e = (a, b) ∨ ends e = (b, a)) : IsPath ends {e} a b := by
  refine ⟨⟨none, none_mem_insertNone⟩, fun v => ?_, conn_of_meet ?_⟩
  · rw [deg_virt, deg, sum_singleton]
    rcases h with h | h <;> rw [h] <;> by_cases p : a = v <;> by_cases q : b = v <;>
      simp_all
  · have t : Touches ends e a := by
      rcases h with h | h <;> simp [Touches, h]
    have key : ∀ x ∈ insertNone {e}, Touches (virt ends a b) x a := by
      intro x hx
      cases x with
      | none => exact Or.inl rfl
      | some y =>
        rw [mem_insertNone] at hx
        have := mem_singleton.mp (hx y rfl)
        subst this
        exact t
    exact fun x hx y hy => ⟨a, key x hx, key y hy⟩

/-- Two edges through a third vertex form a path. -/
lemma isPath_pair {e f : E} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (he : ends e = (a, c) ∨ ends e = (c, a)) (hf : ends f = (c, b) ∨ ends f = (b, c)) :
    IsPath ends {e, f} a b := by
  have ef : e ≠ f := by
    intro h
    subst h
    rcases he with p | p <;> rcases hf with q | q <;> rw [p, Prod.mk.injEq] at q <;>
      obtain ⟨q1, q2⟩ := q
    exacts [ac q1, ab q1, ab q2, ac q2]
  refine ⟨⟨none, none_mem_insertNone⟩, fun v => ?_, conn_of_meet ?_⟩
  · rw [deg_virt, deg, sum_pair ef]
    rcases he with p | p <;> rcases hf with q | q <;> rw [p, q] <;>
      by_cases i : a = v <;> by_cases j : b = v <;> by_cases k : c = v <;> simp_all
  · have ea : Touches ends e a := by rcases he with p | p <;> simp [Touches, p]
    have ec : Touches ends e c := by rcases he with p | p <;> simp [Touches, p]
    have fb : Touches ends f b := by rcases hf with p | p <;> simp [Touches, p]
    have fc : Touches ends f c := by rcases hf with p | p <;> simp [Touches, p]
    intro x hx y hy
    have cases : ∀ z ∈ insertNone ({e, f} : Finset E), z = none ∨ z = some e ∨ z = some f := by
      intro z hz
      cases z with
      | none => exact Or.inl rfl
      | some w =>
        rw [mem_insertNone] at hz
        have := hz w rfl
        rw [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have na : Touches (virt ends a b) none a := Or.inl rfl
    have nb : Touches (virt ends a b) none b := Or.inr rfl
    rcases cases x hx with rfl | rfl | rfl <;> rcases cases y hy with rfl | rfl | rfl
    exacts [⟨a, na, na⟩, ⟨a, na, ea⟩, ⟨b, nb, fb⟩, ⟨a, ea, na⟩, ⟨a, ea, ea⟩, ⟨c, ec, fc⟩,
      ⟨b, fb, nb⟩, ⟨c, fc, ec⟩, ⟨b, fb, fb⟩]

/-- **Substitution.** Replacing every edge of a cycle by a path, with the paths meeting only at
images of vertices of the cycle, gives a cycle. -/
theorem isCycle_substitute {U F : Type*} [DecidableEq U] [DecidableEq F] (endsH : F → U × U)
    {C : Finset F} (hC : IsCycle endsH C) (loopless : ∀ f ∈ C, (endsH f).1 ≠ (endsH f).2)
    (φ : U → V) (inj : Function.Injective φ) (P : F → Finset E)
    (path : ∀ f ∈ C, IsPath ends (P f) (φ (endsH f).1) (φ (endsH f).2))
    (nonempty : ∀ f ∈ C, (P f).Nonempty) (disj : (C : Set F).PairwiseDisjoint P)
    (avoid : ∀ f ∈ C, ∀ u, (endsH f).1 ≠ u → (endsH f).2 ≠ u → deg ends (P f) (φ u) = 0)
    (inner : ∀ f ∈ C, ∀ f' ∈ C, f ≠ f' → ∀ v, (∀ u, φ u ≠ v) →
      deg ends (P f) v = 0 ∨ deg ends (P f') v = 0) :
    IsCycle ends (C.biUnion P) := by
  have dP : ∀ f ∈ C, ∀ v, (if φ (endsH f).1 = v then 1 else 0)
      + (if φ (endsH f).2 = v then 1 else 0) + deg ends (P f) v = 0 ∨
      (if φ (endsH f).1 = v then 1 else 0)
      + (if φ (endsH f).2 = v then 1 else 0) + deg ends (P f) v = 2 := by
    intro f hf v
    rw [← deg_virt]
    exact (path f hf).2.1 v
  have atU : ∀ f ∈ C, ∀ u, deg ends (P f) (φ u)
      = (if (endsH f).1 = u then 1 else 0) + (if (endsH f).2 = u then 1 else 0) := by
    intro f hf u
    have key := dP f hf (φ u)
    simp only [inj.eq_iff] at key
    by_cases p : (endsH f).1 = u
    · have q : (endsH f).2 ≠ u := fun q => loopless f hf (p.trans q.symm)
      rw [ite_eq_left p, ite_eq_right q] at key ⊢
      omega
    by_cases q : (endsH f).2 = u
    · rw [ite_eq_right p, ite_eq_left q] at key ⊢
      omega
    rw [ite_eq_right p, ite_eq_right q, avoid f hf u p q]
  obtain ⟨f₀, h₀⟩ := hC.1
  refine ⟨(nonempty f₀ h₀).mono (subset_biUnion_of_mem P h₀), fun v => ?_, ?_⟩
  · rw [deg_biUnion disj]
    by_cases hv : ∃ u, φ u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [sum_congr rfl fun f hf => atU f hf u]
      exact hC.2.1 u
    push Not at hv
    by_cases z : ∀ f ∈ C, deg ends (P f) v = 0
    · exact Or.inl (sum_eq_zero z)
    push Not at z
    obtain ⟨f, hf, nz⟩ := z
    right
    rw [sum_eq_single_of_mem f hf fun g hg ne => (inner g hg f hf ne v hv).resolve_right nz]
    have := dP f hf v
    rw [ite_eq_right (hv _), ite_eq_right (hv _)] at this
    omega
  · intro T sub ⟨t, ht⟩ closed
    have whole : ∀ f ∈ C, (T ∩ P f).Nonempty → P f ⊆ T := by
      intro f hf ne
      have := (path f hf).conn (fun c => loopless f hf (inj c)) (T ∩ P f)
        inter_subset_right ne (fun e he e' he' v a b => by
          rw [mem_inter] at he ⊢
          exact ⟨closed e he.1 e' (mem_biUnion.mpr ⟨f, hf, he'⟩) v a b, he'⟩)
      exact inter_eq_right.mp this
    set T' := C.filter fun f => P f ⊆ T with hT'
    have all : T' = C := by
      refine hC.2.2 T' (filter_subset _ _) ?_ ?_
      · obtain ⟨f, hf, tf⟩ := mem_biUnion.mp (sub ht)
        exact ⟨f, mem_filter.mpr ⟨hf, whole f hf ⟨t, mem_inter.mpr ⟨ht, tf⟩⟩⟩⟩
      · intro f hf g hg u tf tg
        rw [mem_filter] at hf ⊢
        refine ⟨hg, whole g hg ?_⟩
        have nz : ∀ f ∈ C, Touches endsH f u → ∃ e ∈ P f, Touches ends e (φ u) := by
          intro f hf tu
          refine deg_ne_zero.mp ?_
          rw [atU f hf u]
          rcases tu with c | c <;> rw [ite_eq_left c] <;> omega
        obtain ⟨e, he, te⟩ := nz f hf.1 tf
        obtain ⟨e', he', te'⟩ := nz g hg tg
        exact ⟨e', mem_inter.mpr ⟨closed e (hf.2 he) e'
          (mem_biUnion.mpr ⟨g, hg, he'⟩) _ te te', he'⟩⟩
    refine subset_antisymm sub fun e he => ?_
    obtain ⟨f, hf, ef⟩ := mem_biUnion.mp he
    rw [← all, mem_filter] at hf
    exact hf.2 ef

omit [DecidableEq E] in
/-- A path from a vertex to itself is empty. -/
lemma IsPath.eq_empty {P : Finset E} {a : V} (h : IsPath ends P a a) : P = ∅ := by
  have closed : Closed (virt ends a a) (insertNone P) {none} := by
    intro e he e' he' v tv tv'
    rw [mem_singleton] at he ⊢
    subst he
    have av : a = v := tv.elim id id
    subst av
    cases e' with
    | none => rfl
    | some x =>
      exfalso
      rw [mem_insertNone] at he'
      have nz : deg ends P a ≠ 0 := deg_ne_zero.mpr ⟨x, he' x rfl, tv'⟩
      have := h.2.1 a
      rw [deg_virt, ite_eq_left rfl] at this
      omega
  have := h.2.2 {none} (by simp) ⟨none, mem_singleton_self _⟩ closed
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have : (some x : Option E) ∈ ({none} : Finset (Option E)) :=
    this ▸ some_mem_insertNone.mpr hx
  exact Option.some_ne_none x (mem_singleton.mp this)

/-- The order of a multigraph plus its number of surplus parallel edges, over the edge set `S`. -/
def weight [Fintype V] (ends : E → V × V) (S : Finset E) : ℕ :=
  Fintype.card V + (S.card - (S.image fun e => s((ends e).1, (ends e).2)).card)

end graph

/-! ## The two shores of a cut -/

variable {VX VY EX EY L : Type*}

/-- The `X` shore with a new vertex joined once to the `X` end of every cut edge. -/
def apex (endsX : EX → VX × VX) (x : L → VX) : EX ⊕ L → Option VX × Option VX :=
  Sum.elim (fun e => (some (endsX e).1, some (endsX e).2)) fun l => (none, some (x l))

/-- The multigraph with shores `X` and `Y` and cut edges labelled by `L`. -/
def glued (endsX : EX → VX × VX) (endsY : EY → VY × VY) (x : L → VX) (y : L → VY) :
    EX ⊕ (EY ⊕ L) → (VX ⊕ VY) × (VX ⊕ VY) :=
  Sum.elim (fun e => (.inl (endsX e).1, .inl (endsX e).2))
    (Sum.elim (fun e => (.inr (endsY e).1, .inr (endsY e).2)) fun l => (.inl (x l), .inr (y l)))

/-- The edges of the apex graph, as edges of the whole graph. -/
def emb : EX ⊕ L ↪ EX ⊕ (EY ⊕ L) :=
  ⟨Sum.map id Sum.inr, Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩⟩

/-- The edges of `Y`, as edges of the whole graph. -/
def yemb : EY ↪ EX ⊕ (EY ⊕ L) :=
  ⟨fun e => .inr (.inl e), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

section splice

variable [DecidableEq VX] [DecidableEq VY] [DecidableEq EX] [DecidableEq EY] [DecidableEq L]
variable {endsX : EX → VX × VX} {endsY : EY → VY × VY} {x : L → VX} {y : L → VY}

lemma deg_single {V E : Type*} [DecidableEq V] [DecidableEq E] {ends : E → V × V} {e : E} {v : V}
    (h1 : (ends e).1 ≠ v) (h2 : (ends e).2 ≠ v) : deg ends {e} v = 0 := by
  rw [deg, sum_singleton, ite_eq_right h1, ite_eq_right h2]

/-- A cycle of the apex graph all of whose cut edges end at one vertex of `Y` is a cycle of the
whole graph. This includes the cycles of `X`, which use no cut edge. -/
lemma isCycle_map (hX : ∀ e, (endsX e).1 ≠ (endsX e).2) {C : Finset (EX ⊕ L)}
    (hC : IsCycle (apex endsX x) C) (b : VY) (hb : ∀ l, Sum.inr l ∈ C → y l = b) :
    IsCycle (glued endsX endsY x y) (C.map emb) := by
  set φ : Option VX → VX ⊕ VY := fun o => o.elim (.inr b) .inl with hφ
  have φn : φ none = .inr b := rfl
  have φs : ∀ v, φ (some v) = .inl v := fun _ => rfl
  have inj : Function.Injective φ := by
    rintro (- | u) (- | v) h
    · rfl
    · exact absurd h (by rw [φn, φs]; exact Sum.inr_ne_inl)
    · exact absurd h (by rw [φn, φs]; exact Sum.inl_ne_inr)
    · rw [φs, φs] at h
      rw [Sum.inl.inj h]
  have ends_eq : ∀ f ∈ C, (glued endsX endsY x y (emb f)
        = (φ (apex endsX x f).1, φ (apex endsX x f).2)) ∨
      glued endsX endsY x y (emb f) = (φ (apex endsX x f).2, φ (apex endsX x f).1) := by
    rintro (e | l) hf
    · exact Or.inl rfl
    · right
      change ((.inl (x l), .inr (y l)) : (VX ⊕ VY) × (VX ⊕ VY)) = (.inl (x l), .inr b)
      rw [hb l hf]
  have loop : ∀ f ∈ C, (apex endsX x f).1 ≠ (apex endsX x f).2 := by
    rintro (e | l) -
    · exact fun h => hX e (Option.some.inj h)
    · exact (Option.some_ne_none _).symm
  have touch : ∀ f ∈ C, ∀ v, (∀ u, (apex endsX x f).1 = u → φ u ≠ v) →
      (∀ u, (apex endsX x f).2 = u → φ u ≠ v) →
      deg (glued endsX endsY x y) {emb f} v = 0 := by
    intro f hf v h1 h2
    rcases ends_eq f hf with h | h
    · exact deg_single (by rw [h]; exact h1 _ rfl) (by rw [h]; exact h2 _ rfl)
    · exact deg_single (by rw [h]; exact h2 _ rfl) (by rw [h]; exact h1 _ rfl)
  have key : C.biUnion (fun f => ({emb f} : Finset (EX ⊕ (EY ⊕ L)))) = C.map emb := by
    ext e
    simp [eq_comm]
  rw [← key]
  refine isCycle_substitute (apex endsX x) hC loop φ inj _ (fun f hf => ?_)
    (fun f _ => singleton_nonempty _) (fun f _ g _ fg => ?_) (fun f hf u h1 h2 => ?_)
    (fun f hf g _ _ v hv => Or.inl ?_)
  · exact isPath_single (fun h => loop f hf (inj h)) (ends_eq f hf)
  · exact disjoint_singleton.mpr fun h => fg (emb.injective h)
  · exact touch f hf _ (fun w hw h => h1 (by rw [hw, inj h]))
      (fun w hw h => h2 (by rw [hw, inj h]))
  · exact touch f hf v (fun w _ => hv w) (fun w _ => hv w)

/-- An apex cycle, opened at the new vertex, is a path across the cut from one `Y` end to the
other. -/
lemma isPath_bridge (hX : ∀ e, (endsX e).1 ≠ (endsX e).2) {C : Finset (EX ⊕ L)}
    (hC : IsCycle (apex endsX x) C) {l m : L} (right : C.toRight = {l, m})
    (ylm : y l ≠ y m) :
    IsPath (glued endsX endsY x y) (C.map emb) (.inr (y l)) (.inr (y m)) := by
  set G := virt (glued endsX endsY x y) (.inr (y l)) (.inr (y m)) with hG
  set φ : Option VX → VX ⊕ VY := fun o => o.elim (.inr (y l)) .inl with hφ
  have φn : φ none = .inr (y l) := rfl
  have φs : ∀ v, φ (some v) = .inl v := fun _ => rfl
  have inj : Function.Injective φ := by
    rintro (- | u) (- | v) h
    · rfl
    · exact absurd h (by rw [φn, φs]; exact Sum.inr_ne_inl)
    · exact absurd h (by rw [φn, φs]; exact Sum.inl_ne_inr)
    · rw [φs, φs] at h
      rw [Sum.inl.inj h]
  have mem : ∀ k, Sum.inr k ∈ C ↔ k = l ∨ k = m := by
    intro k
    rw [← mem_toRight, right, mem_insert, mem_singleton]
  set P : EX ⊕ L → Finset (Option (EX ⊕ (EY ⊕ L))) := fun f =>
    if f = .inr m then {none, some (emb (.inr m))} else {some (emb f)} with hP
  have Pm : P (.inr m) = {none, some (emb (.inr m))} := ite_eq_left rfl
  have Po : ∀ f, f ≠ .inr m → P f = {some (emb f)} := fun f h => ite_eq_right h
  have loop : ∀ f ∈ C, (apex endsX x f).1 ≠ (apex endsX x f).2 := by
    rintro (e | k) -
    · exact fun h => hX e (Option.some.inj h)
    · exact (Option.some_ne_none _).symm
  have xpart : ∀ e, Sum.inl e ≠ (Sum.inr m : EX ⊕ L) := fun e => Sum.inl_ne_inr
  have other : ∀ k, Sum.inr k ∈ C → (Sum.inr k : EX ⊕ L) ≠ .inr m → k = l := by
    intro k hk ne
    exact ((mem k).mp hk).resolve_right fun h => ne (by rw [h])
  have key : C.biUnion P = insertNone (C.map emb) := by
    ext e
    rw [mem_biUnion]
    cases e with
    | none =>
      refine iff_of_true ⟨.inr m, (mem m).mpr (Or.inr rfl), ?_⟩ none_mem_insertNone
      rw [Pm]
      exact mem_insert_self _ _
    | some z =>
      rw [some_mem_insertNone, mem_map]
      refine exists_congr fun f => and_congr_right fun _ => ?_
      by_cases h : f = .inr m
      · rw [h, Pm]
        simp [eq_comm]
      · rw [Po f h]
        simp [eq_comm]
  rw [IsPath, ← key]
  refine isCycle_substitute (apex endsX x) hC loop φ inj P (fun f hf => ?_)
    (fun f _ => ?_) (fun f _ g _ fg => ?_) (fun f hf u h1 h2 => ?_)
    (fun f hf g hg fg v hv => ?_)
  · by_cases h : f = .inr m
    · rw [h, Pm]
      refine isPath_pair (c := .inr (y m)) ?_ ?_ Sum.inl_ne_inr (Or.inl rfl) (Or.inr rfl)
      · exact Sum.inr_ne_inl
      · exact fun c => ylm (Sum.inr.inj c)
    rw [Po f h]
    refine isPath_single (fun c => loop f hf (inj c)) ?_
    rcases f with e | k
    · exact Or.inl rfl
    · right
      change ((.inl (x k), .inr (y k)) : (VX ⊕ VY) × (VX ⊕ VY)) = (.inl (x k), .inr (y l))
      rw [other k hf h]
  · simp only [hP]
    split_ifs
    exacts [insert_nonempty _ _, singleton_nonempty _]
  · have off : ∀ f g : EX ⊕ L, f ≠ g → g ≠ .inr m → Disjoint (P f) (P g) := by
      intro f g fg hg
      rw [Po g hg, disjoint_singleton_right]
      intro c
      by_cases h : f = .inr m
      · rw [h, Pm, mem_insert, mem_singleton] at c
        rcases c with c | c
        · exact Option.some_ne_none _ c
        · exact hg (emb.injective (Option.some.inj c))
      · rw [Po f h, mem_singleton] at c
        exact fg (emb.injective (Option.some.inj c)).symm
    by_cases h : g = .inr m
    · exact (off g f (Ne.symm fg) fun c => fg (c.trans h.symm)).symm
    · exact off f g fg h
  · have n1 : ∀ w, (apex endsX x f).1 = w → φ w ≠ φ u := fun w hw c => h1 (by rw [hw, inj c])
    have n2 : ∀ w, (apex endsX x f).2 = w → φ w ≠ φ u := fun w hw c => h2 (by rw [hw, inj c])
    by_cases h : f = .inr m
    · subst h
      have a : (Sum.inr (y l) : VX ⊕ VY) ≠ φ u := n1 none rfl
      have b : (Sum.inl (x m) : VX ⊕ VY) ≠ φ u := n2 (some (x m)) rfl
      have c : (Sum.inr (y m) : VX ⊕ VY) ≠ φ u := by
        cases u with
        | none => exact fun c => ylm (Sum.inr.inj c).symm
        | some w => exact Sum.inr_ne_inl
      rw [Pm, deg, sum_pair (Option.some_ne_none _).symm]
      change ((if (Sum.inr (y l) : VX ⊕ VY) = φ u then 1 else 0)
        + (if (Sum.inr (y m) : VX ⊕ VY) = φ u then 1 else 0))
        + ((if (Sum.inl (x m) : VX ⊕ VY) = φ u then 1 else 0)
        + (if (Sum.inr (y m) : VX ⊕ VY) = φ u then 1 else 0)) = 0
      rw [ite_eq_right a, ite_eq_right b, ite_eq_right c]
    rw [Po f h]
    rcases f with e | k
    · exact deg_single (n1 (some (endsX e).1) rfl) (n2 (some (endsX e).2) rfl)
    · have a : (Sum.inr (y l) : VX ⊕ VY) ≠ φ u := n1 none rfl
      have b : (Sum.inl (x k) : VX ⊕ VY) ≠ φ u := n2 (some (x k)) rfl
      rw [← other k hf h] at a
      exact deg_single b a
  · have zero : ∀ f ∈ C, f ≠ .inr m → deg G (P f) v = 0 := by
      intro f hf h
      rw [Po f h]
      rcases f with e | k
      · exact deg_single (hv (some (endsX e).1)) (hv (some (endsX e).2))
      · have a : (Sum.inr (y l) : VX ⊕ VY) ≠ v := hv none
        rw [← other k hf h] at a
        exact deg_single (hv (some (x k))) a
    by_cases h : f = .inr m
    · exact Or.inr (zero g hg fun c => fg (h.trans c.symm))
    · exact Or.inl (zero f hf h)

/-- An apex cycle through the new vertex leaves a path in `X` between the two `X` ends. -/
lemma isPath_toLeft {C : Finset (EX ⊕ L)} (hC : IsCycle (apex endsX x) C) {l m : L} (lm : l ≠ m)
    (right : C.toRight = {l, m}) : IsPath endsX C.toLeft (x l) (x m) := by
  have mem : ∀ k, Sum.inr k ∈ C ↔ k = l ∨ k = m := by
    intro k
    rw [← mem_toRight, right, mem_insert, mem_singleton]
  have degs : ∀ v, deg (apex endsX x) C (some v)
      = deg (virt endsX (x l) (x m)) (insertNone C.toLeft) v := by
    intro v
    rw [deg_virt, deg, ← toLeft_disjSum_toRight (u := C), sum_disjSum, toLeft_disjSum, right,
      sum_pair lm, add_comm]
    congr 1
    · simp only [apex, Sum.elim_inr, reduceCtorEq, ite_false, zero_add, Option.some.injEq]
    · simp only [deg, apex, Sum.elim_inl, Option.some.injEq]
  refine ⟨⟨none, none_mem_insertNone⟩, fun v => degs v ▸ hC.2.1 (some v), ?_⟩
  intro T sub ne closed
  by_contra TP
  obtain ⟨W, Wsub, Wne, Wcl, Wn⟩ : ∃ W ⊆ insertNone C.toLeft, W.Nonempty ∧
      Closed (virt endsX (x l) (x m)) (insertNone C.toLeft) W ∧ none ∉ W := by
    by_cases c : (none : Option EX) ∈ T
    · refine ⟨_, sdiff_subset, ?_, closed.sdiff sub, fun h => (mem_sdiff.mp h).2 c⟩
      exact sdiff_nonempty.mpr fun c' => TP (subset_antisymm sub c')
    · exact ⟨T, sub, ne, closed, c⟩
  set Q : Finset EX := C.toLeft.filter fun e => some e ∈ W with hQ
  have Qne : Q.Nonempty := by
    obtain ⟨w, hw⟩ := Wne
    cases w with
    | none => exact absurd hw Wn
    | some e => exact ⟨e, mem_filter.mpr ⟨some_mem_insertNone.mp (Wsub hw), hw⟩⟩
  have Qsub : Q.map Function.Embedding.inl ⊆ C := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_map.mp hf
    exact mem_toLeft.mp (mem_filter.mp he).1
  have Qcl : Closed (apex endsX x) C (Q.map Function.Embedding.inl) := by
    intro f hf g hg v tf tg
    obtain ⟨e, he, rfl⟩ := mem_map.mp hf
    have eW := (mem_filter.mp he).2
    have hv : ∃ w, v = some w ∧ Touches endsX e w := by
      rcases tf with c | c
      · exact ⟨_, c.symm, Or.inl rfl⟩
      · exact ⟨_, c.symm, Or.inr rfl⟩
    obtain ⟨w, rfl, ew⟩ := hv
    rcases g with g | k
    · have gw : Touches endsX g w := by
        rcases tg with c | c
        · exact Or.inl (Option.some.inj c)
        · exact Or.inr (Option.some.inj c)
      have := Wcl (some e) eW (some g) (some_mem_insertNone.mpr (mem_toLeft.mpr hg)) w ew gw
      exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_toLeft.mpr hg, this⟩)
    · have xk : x k = w := by
        rcases tg with c | c
        · exact absurd c (Option.some_ne_none w).symm
        · exact Option.some.inj c
      have vt : Touches (virt endsX (x l) (x m)) none w := by
        rcases (mem k).mp hg with h | h
        · exact Or.inl (by rw [← xk, h]; rfl)
        · exact Or.inr (by rw [← xk, h]; rfl)
      exact absurd (Wcl (some e) eW none none_mem_insertNone w ew vt) Wn
  have := hC.2.2 _ Qsub Qne.map Qcl
  have bad : Sum.inr l ∈ Q.map Function.Embedding.inl := by
    rw [this]
    exact (mem l).mpr (Or.inl rfl)
  obtain ⟨e, -, h⟩ := mem_map.mp bad
  exact Sum.inl_ne_inr h

end splice

section criterion

variable [DecidableEq VX] [DecidableEq VY] [DecidableEq EX] [DecidableEq EY] [DecidableEq L]
variable [Fintype VX] [Fintype VY] [Fintype EX] [Fintype EY] [Fintype L]
variable (endsX : EX → VX × VX) (endsY : EY → VY × VY) (x : L → VX) (y : L → VY)

omit [DecidableEq EX] [DecidableEq EY] [DecidableEq L] in
/-- The weight of the whole graph is that of the two shores plus the surplus cut edges. -/
lemma weight_glued : weight (glued endsX endsY x y) univ
    = weight endsX univ + weight endsY univ
      + (Fintype.card L - (univ.image fun l => (x l, y l)).card) := by
  set cX := univ.image fun e => s((endsX e).1, (endsX e).2) with hcX
  set cY := univ.image fun e => s((endsY e).1, (endsY e).2) with hcY
  set cL : Finset (Sym2 (VX ⊕ VY)) := univ.image fun l => s(.inl (x l), .inr (y l)) with hcL
  have split : (univ.image fun e => s((glued endsX endsY x y e).1, (glued endsX endsY x y e).2))
      = cX.image (Sym2.map Sum.inl) ∪ (cY.image (Sym2.map Sum.inr) ∪ cL) := by
    ext z
    simp only [mem_image, mem_union, mem_univ, true_and, hcX, hcY, hcL, exists_exists_eq_and,
      Sym2.map_mk, Sum.exists, glued, Sum.elim_inl, Sum.elim_inr]
  have dX : Disjoint (cX.image (Sym2.map Sum.inl))
      (cY.image (Sym2.map (Sum.inr : VY → VX ⊕ VY)) ∪ cL) := by
    rw [disjoint_left]
    intro z hz c
    simp only [hcX, hcY, hcL, mem_union, mem_image, mem_univ, true_and,
      exists_exists_eq_and, Sym2.map_mk] at hz c
    obtain ⟨e, rfl⟩ := hz
    rcases c with ⟨f, hf⟩ | ⟨l, hl⟩
    · simp at hf
    · simp at hl
  have dY : Disjoint (cY.image (Sym2.map (Sum.inr : VY → VX ⊕ VY))) cL := by
    rw [disjoint_left]
    intro z hz c
    simp only [hcY, hcL, mem_image, mem_univ, true_and, exists_exists_eq_and,
      Sym2.map_mk] at hz c
    obtain ⟨e, rfl⟩ := hz
    obtain ⟨l, hl⟩ := c
    simp at hl
  have cardL : cL.card = (univ.image fun l => (x l, y l)).card := by
    have : cL = (univ.image fun l => (x l, y l)).image
        fun p => (s(.inl p.1, .inr p.2) : Sym2 (VX ⊕ VY)) := by
      rw [image_image]
      rfl
    rw [this]
    refine card_image_of_injective _ fun p q h => ?_
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
      at h
    exact Prod.ext h.1 h.2
  unfold weight
  rw [split, card_union_of_disjoint dX, card_union_of_disjoint dY,
    card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    card_image_of_injective _ (Sym2.map.injective Sum.inr_injective), cardL,
    card_univ, card_univ, card_univ, ← hcX, ← hcY]
  simp only [Fintype.card_sum]
  have a : cX.card ≤ Fintype.card EX := card_image_le
  have b : cY.card ≤ Fintype.card EY := card_image_le
  have c : (univ.image fun l => (x l, y l)).card ≤ Fintype.card L := card_image_le
  omega

omit [DecidableEq EX] [DecidableEq L] in
/-- The apex graph has one more vertex than `X`, and one surplus edge for every repeated end. -/
lemma weight_apex : weight (apex endsX x) univ
    = weight endsX univ + 1 + (Fintype.card L - (univ.image x).card) := by
  set cX := univ.image fun e => s((endsX e).1, (endsX e).2) with hcX
  set cL : Finset (Sym2 (Option VX)) := univ.image fun l => s(none, some (x l)) with hcL
  have split : (univ.image fun e => s((apex endsX x e).1, (apex endsX x e).2))
      = cX.image (Sym2.map some) ∪ cL := by
    ext z
    simp only [mem_image, mem_union, mem_univ, true_and, hcX, hcL, exists_exists_eq_and,
      Sym2.map_mk, Sum.exists, apex, Sum.elim_inl, Sum.elim_inr]
  have d : Disjoint (cX.image (Sym2.map some)) cL := by
    rw [disjoint_left]
    intro z hz c
    simp only [hcX, hcL, mem_image, mem_univ, true_and, exists_exists_eq_and,
      Sym2.map_mk] at hz c
    obtain ⟨e, rfl⟩ := hz
    obtain ⟨l, hl⟩ := c
    simp at hl
  have cardL : cL.card = (univ.image x).card := by
    have : cL = (univ.image x).image fun v => s(none, some v) := by
      rw [image_image]
      rfl
    rw [this]
    refine card_image_of_injective _ fun p q h => ?_
    simpa using h
  unfold weight
  rw [split, card_union_of_disjoint d,
    card_image_of_injective _ (Sym2.map.injective (Option.some_injective _)), cardL,
    card_univ, card_univ, ← hcX]
  simp only [Fintype.card_sum, Fintype.card_option]
  have a : cX.card ≤ Fintype.card EX := card_image_le
  have b : (univ.image x).card ≤ Fintype.card L := card_image_le
  omega

/-- The edges of the reduced `Y` side: the edges of `Y` not used by a route, and one artificial
edge for every marked apex cycle. -/
def reducedEdges (D : Finset (Finset (EX ⊕ L))) (M : Finset (Finset (EX ⊕ L)))
    (R : Finset (EX ⊕ L) → Finset EY) : Finset (EY ⊕ M) :=
  (univ \ ((D.filter fun C => C.toRight.Nonempty) \ M).biUnion R).disjSum univ

/-- The ends in the reduced `Y` side. -/
def reducedEnds (M : Finset (Finset (EX ⊕ L))) (first second : Finset (EX ⊕ L) → L) :
    EY ⊕ M → VY × VY :=
  Sum.elim endsY fun C => (y (first C.1), y (second C.1))

/-- **Splice criterion.** `D` decomposes the apex graph, `first` and `second` name the two cut
edges of each of its cycles through the new vertex, `M` is the set of marked cycles, `R` routes
the unmarked pairs edge-disjointly in `Y`, and `D'` decomposes the reduced `Y` side. If both
decompositions meet the bound and the weights satisfy `a + w(Y*) ≤ 2d + g + w(Y)`, the whole graph
has a decomposition meeting the bound. -/
theorem splice [Nonempty VY]
    (hX : ∀ e, (endsX e).1 ≠ (endsX e).2) (hY : ∀ e, (endsY e).1 ≠ (endsY e).2)
    (D : Finset (Finset (EX ⊕ L))) (hD : Decomposes (apex endsX x) D univ)
    (boundD : D.card ≤ (weight (apex endsX x) univ - 1) / 2)
    (first second : Finset (EX ⊕ L) → L)
    (labels : ∀ C ∈ D, C.toRight.Nonempty → C.toRight = {first C, second C})
    (M : Finset (Finset (EX ⊕ L))) (hM : M ⊆ D.filter fun C => C.toRight.Nonempty)
    (marked : ∀ C ∈ M, y (first C) ≠ y (second C))
    (R : Finset (EX ⊕ L) → Finset EY)
    (route : ∀ C ∈ D, C.toRight.Nonempty → C ∉ M →
      IsPath endsY (R C) (y (first C)) (y (second C)))
    (routeDisj : ∀ C ∈ D, ∀ C' ∈ D, C.toRight.Nonempty → C'.toRight.Nonempty → C ∉ M → C' ∉ M →
      ∀ e ∈ R C, e ∈ R C' → C = C')
    (D' : Finset (Finset (EY ⊕ M)))
    (hD' : Decomposes (reducedEnds endsY y M first second) D' (reducedEdges D M R))
    (boundD' : D'.card
      ≤ (weight (reducedEnds endsY y M first second) (reducedEdges D M R) - 1) / 2)
    (within : ∀ Z ∈ D', ∀ C C' : M, Sum.inr C ∈ Z → Sum.inr C' ∈ Z → C ≠ C' →
      ∀ v, deg (apex endsX x) C.1 (some v) = 0 ∨ deg (apex endsX x) C'.1 (some v) = 0)
    (weights : Fintype.card L - (univ.image x).card
        + weight (reducedEnds endsY y M first second) (reducedEdges D M R)
      ≤ 2 * M.card + (Fintype.card L - (univ.image fun l => (x l, y l)).card)
        + weight endsY univ) :
    ∃ DG, Decomposes (glued endsX endsY x y) DG univ ∧
      DG.card ≤ (weight (glued endsX endsY x y) univ - 1) / 2 := by
  set A := D.filter fun C => C.toRight.Nonempty with hA
  have memA : ∀ C, C ∈ A ↔ C ∈ D ∧ C.toRight.Nonempty := fun C => mem_filter
  have two : ∀ C ∈ A, C.toRight.card = 2 := by
    intro C hC
    have hC' := (memA C).mp hC
    have dn : deg (apex endsX x) C none = C.toRight.card := by
      rw [deg, ← toLeft_disjSum_toRight (u := C), sum_disjSum, toRight_disjSum]
      have z : ∑ e ∈ C.toLeft, ((if (apex endsX x (.inl e)).1 = none then 1 else 0)
          + (if (apex endsX x (.inl e)).2 = none then 1 else 0)) = 0 :=
        sum_eq_zero fun e _ => by simp [apex]
      rw [z, zero_add, card_eq_sum_ones]
      exact sum_congr rfl fun l _ => by simp [apex]
    have := (hD.cycle C hC'.1).2.1 none
    rw [dn] at this
    have := hC'.2.card_pos
    omega
  have data : ∀ C ∈ A, first C ≠ second C ∧ C.toRight = {first C, second C} := by
    intro C hC
    have h := labels C ((memA C).mp hC).1 ((memA C).mp hC).2
    refine ⟨fun c => ?_, h⟩
    have := two C hC
    rw [h, c, pair_eq_singleton, card_singleton] at this
    omega
  -- the three kinds of new cycles
  set new : Finset (EX ⊕ L) → Finset (EX ⊕ (EY ⊕ L)) := fun C =>
    C.map emb ∪ (if C.toRight.Nonempty then (R C).map yemb else ∅) with hnew
  set P : EY ⊕ M → Finset (EX ⊕ (EY ⊕ L)) :=
    Sum.elim (fun e => {yemb e}) fun C => C.1.map emb with hP
  set expand : Finset (EY ⊕ M) → Finset (EX ⊕ (EY ⊕ L)) := fun Z => Z.biUnion P with hexp
  have bridge : ∀ C ∈ A, y (first C) ≠ y (second C) →
      IsPath (glued endsX endsY x y) (C.map emb) (.inr (y (first C))) (.inr (y (second C))) :=
    fun C hC ne => isPath_bridge hX (hD.cycle C ((memA C).mp hC).1) (data C hC).2 ne
  have newCycle : ∀ C ∈ D, C ∉ M → IsCycle (glued endsX endsY x y) (new C) := by
    intro C hC nm
    have cyc := hD.cycle C hC
    by_cases hr : C.toRight.Nonempty
    swap
    · have : new C = C.map emb := by simp only [hnew, ite_eq_right hr, union_empty]
      rw [this]
      refine isCycle_map hX cyc (Classical.arbitrary VY) fun l hl => ?_
      exact absurd ⟨l, mem_toRight.mpr hl⟩ hr
    have CA : C ∈ A := (memA C).mpr ⟨hC, hr⟩
    have path := route C hC hr nm
    have en : new C = C.map emb ∪ (R C).map yemb := by simp only [hnew, ite_eq_left hr]
    by_cases same : y (first C) = y (second C)
    · rw [← same] at path
      rw [en, path.eq_empty, map_empty, union_empty]
      refine isCycle_map hX cyc (y (first C)) fun l hl => ?_
      have : l ∈ C.toRight := mem_toRight.mpr hl
      rw [(data C CA).2, mem_insert, mem_singleton] at this
      rcases this with h | h
      · rw [h]
      · rw [h, same]
    set H := virt endsY (y (first C)) (y (second C)) with hH
    set Q : Option EY → Finset (EX ⊕ (EY ⊕ L)) := fun o =>
      o.elim (C.map emb) fun e => {yemb e} with hQ
    have Qn : Q none = C.map emb := rfl
    have Qs : ∀ e, Q (some e) = {yemb e} := fun _ => rfl
    have en' : new C = (insertNone (R C)).biUnion Q := by
      rw [en]
      ext z
      rw [mem_union, mem_biUnion]
      constructor
      · rintro (h | h)
        · exact ⟨none, none_mem_insertNone, h⟩
        · obtain ⟨e, he, rfl⟩ := mem_map.mp h
          exact ⟨some e, some_mem_insertNone.mpr he, mem_singleton_self _⟩
      · rintro ⟨o, ho, hz⟩
        cases o with
        | none => exact Or.inl hz
        | some e =>
          rw [Qs, mem_singleton] at hz
          exact Or.inr (hz ▸ mem_map_of_mem _ (some_mem_insertNone.mp ho))
    have yne : ∀ (e : EY) (l : EX ⊕ L), yemb e ≠ emb l := by
      rintro e (f | l) h
      · exact Sum.inr_ne_inl h
      · exact Sum.inl_ne_inr (Sum.inr.inj h)
    have yout : ∀ e : EY, (yemb e : EX ⊕ (EY ⊕ L)) ∉ C.map emb := by
      intro e h
      obtain ⟨f, -, hf⟩ := mem_map.mp h
      exact yne e f hf.symm
    have loopH : ∀ f ∈ insertNone (R C), (H f).1 ≠ (H f).2 := by
      intro f _
      cases f with
      | none => exact same
      | some e => exact hY e
    rw [en']
    refine isCycle_substitute H path loopH Sum.inr Sum.inr_injective Q (fun f hf => ?_)
      (fun f _ => ?_) (fun f _ g _ fg => ?_) (fun f _ u h1 h2 => ?_)
      (fun f _ g _ fg v hv => ?_)
    · cases f with
      | none => exact bridge C CA same
      | some e =>
        exact isPath_single (fun c => hY e (Sum.inr.inj c)) (Or.inl rfl)
    · cases f with
      | none =>
        have : Sum.inr (first C) ∈ C := by
          rw [← mem_toRight, (data C CA).2]
          exact mem_insert_self _ _
        exact ⟨_, mem_map_of_mem emb this⟩
      | some e => exact singleton_nonempty _
    · cases f with
      | none =>
        cases g with
        | none => exact absurd rfl fg
        | some e => exact disjoint_singleton_right.mpr (yout e)
      | some e =>
        cases g with
        | none => exact disjoint_singleton_left.mpr (yout e)
        | some e' =>
          exact disjoint_singleton.mpr fun h => fg (by rw [yemb.injective h])
    · cases f with
      | none =>
        -- an inner vertex of the bridge would lie in `Y`, which the bridge meets only at its ends
        rw [Qn]
        by_contra nz
        obtain ⟨z, hz, tz⟩ := deg_ne_zero.mp nz
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
        rcases k with e | k
        · rcases tz with c | c <;> exact Sum.inl_ne_inr c
        · have : k ∈ C.toRight := mem_toRight.mpr hk
          rw [(data C CA).2, mem_insert, mem_singleton] at this
          rcases tz with c | c
          · exact Sum.inl_ne_inr c
          · rcases this with rfl | rfl
            · exact h1 (Sum.inr.inj c)
            · exact h2 (Sum.inr.inj c)
      | some e =>
        exact deg_single (fun c => h1 (Sum.inr.inj c)) (fun c => h2 (Sum.inr.inj c))
    · cases f with
      | none =>
        cases g with
        | none => exact absurd rfl fg
        | some e => exact Or.inr (deg_single (hv _) (hv _))
      | some e => exact Or.inl (deg_single (hv _) (hv _))
  have expandCycle : ∀ Z ∈ D', IsCycle (glued endsX endsY x y) (expand Z) := by
    intro Z hZ
    have loopZ : ∀ f ∈ Z, (reducedEnds endsY y M first second f).1
        ≠ (reducedEnds endsY y M first second f).2 := by
      rintro (e | C) -
      · exact hY e
      · exact marked C.1 C.2
    have ymem : ∀ (e : EY) (C : M), (yemb e : EX ⊕ (EY ⊕ L)) ∉ C.1.map emb := by
      intro e C h
      obtain ⟨f, -, hf⟩ := mem_map.mp h
      rcases f with f | l
      · exact Sum.inl_ne_inr hf
      · exact Sum.inl_ne_inr (Sum.inr.inj hf).symm
    -- the degree of a bridge at a vertex of `Y` which is not one of its ends
    have bridgeY : ∀ C : M, ∀ u, y (first C.1) ≠ u → y (second C.1) ≠ u →
        deg (glued endsX endsY x y) (C.1.map emb) (.inr u) = 0 := by
      intro C u h1 h2
      by_contra nz
      obtain ⟨z, hz, tz⟩ := deg_ne_zero.mp nz
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
      rcases k with e | k
      · rcases tz with c | c <;> exact Sum.inl_ne_inr c
      · have : k ∈ C.1.toRight := mem_toRight.mpr hk
        rw [(data C.1 (hM C.2)).2, mem_insert, mem_singleton] at this
        rcases tz with c | c
        · exact Sum.inl_ne_inr c
        · rcases this with rfl | rfl
          · exact h1 (Sum.inr.inj c)
          · exact h2 (Sum.inr.inj c)
    refine isCycle_substitute _ (hD'.cycle Z hZ) loopZ Sum.inr Sum.inr_injective P
      (fun f _ => ?_) (fun f _ => ?_) (fun f hf g hg fg => ?_) (fun f _ u h1 h2 => ?_)
      (fun f hf g hg fg v hv => ?_)
    · rcases f with e | C
      · exact isPath_single (fun c => hY e (Sum.inr.inj c)) (Or.inl rfl)
      · exact bridge C.1 (hM C.2) (marked C.1 C.2)
    · rcases f with e | C
      · exact singleton_nonempty _
      · have : Sum.inr (first C.1) ∈ C.1 := by
          rw [← mem_toRight, (data C.1 (hM C.2)).2]
          exact mem_insert_self _ _
        exact ⟨_, mem_map_of_mem emb this⟩
    · rcases f with e | C <;> rcases g with e' | C'
      · exact disjoint_singleton.mpr fun h => fg (by rw [yemb.injective h])
      · exact disjoint_singleton_left.mpr (ymem e C')
      · exact disjoint_singleton_right.mpr (ymem e' C)
      · refine (disjoint_map emb).mpr (disjoint_left.mpr fun z hz hz' => fg ?_)
        have := hD.disj C.1 ((memA _).mp (hM C.2)).1 C'.1 ((memA _).mp (hM C'.2)).1 z hz hz'
        rw [Subtype.ext this]
    · rcases f with e | C
      · exact deg_single (fun c => h1 (Sum.inr.inj c)) (fun c => h2 (Sum.inr.inj c))
      · exact bridgeY C u h1 h2
    · rcases f with e | C
      · exact Or.inl (deg_single (hv _) (hv _))
      rcases g with e' | C'
      · exact Or.inr (deg_single (hv _) (hv _))
      cases v with
      | inr u => exact absurd rfl (hv u)
      | inl v =>
        have down : ∀ C : M, deg (apex endsX x) C.1 (some v) = 0 →
            deg (glued endsX endsY x y) (C.1.map emb) (.inl v) = 0 := by
          intro C h
          by_contra nz
          obtain ⟨z, hz, tz⟩ := deg_ne_zero.mp nz
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hz
          refine absurd h (deg_ne_zero.mpr ⟨k, hk, ?_⟩)
          rcases k with e | k
          · rcases tz with c | c
            · exact Or.inl (congrArg some (Sum.inl.inj c))
            · exact Or.inr (congrArg some (Sum.inl.inj c))
          · rcases tz with c | c
            · exact Or.inr (congrArg some (Sum.inl.inj c))
            · exact absurd c Sum.inr_ne_inl
        rcases within Z hZ C C' hf hg (fun c => fg (by rw [c])) v with h | h
        · exact Or.inl (down C h)
        · exact Or.inr (down C' h)
  -- assembling the decomposition
  set DG := (D \ M).image new ∪ D'.image expand with hDG
  set used := (A \ M).biUnion R with hused
  have edges : reducedEdges D M R = (univ \ used).disjSum univ := rfl
  -- membership of the new cycles
  have apexNew : ∀ C ∈ D, ∀ α, emb α ∈ new C ↔ α ∈ C := by
    intro C _ α
    have : emb α ∉ (if C.toRight.Nonempty then (R C).map (yemb (L := L)) else ∅) := by
      split_ifs
      · intro h
        obtain ⟨e, -, he⟩ := mem_map.mp h
        rcases α with f | l
        · exact Sum.inr_ne_inl he
        · exact Sum.inl_ne_inr (Sum.inr.inj he)
      · exact notMem_empty _
    simp only [hnew, mem_union, this, or_false, mem_map']
  have apexExp : ∀ Z α, emb α ∈ expand Z ↔ ∃ C : M, Sum.inr C ∈ Z ∧ α ∈ C.1 := by
    intro Z α
    simp only [hexp, mem_biUnion]
    constructor
    · rintro ⟨f, hf, h⟩
      rcases f with e | C
      · simp only [hP, Sum.elim_inl, mem_singleton] at h
        rcases α with a | l
        · exact absurd h Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
      · exact ⟨C, hf, (mem_map' emb).mp h⟩
    · rintro ⟨C, hC, h⟩
      exact ⟨.inr C, hC, (mem_map' emb).mpr h⟩
  have yNew : ∀ C ∈ D, ∀ e, yemb e ∈ new C ↔ C.toRight.Nonempty ∧ e ∈ R C := by
    intro C _ e
    have : yemb e ∉ C.map (emb (EY := EY)) := by
      intro h
      obtain ⟨f, -, hf⟩ := mem_map.mp h
      rcases f with f | l
      · exact Sum.inl_ne_inr hf
      · exact Sum.inl_ne_inr (Sum.inr.inj hf).symm
    simp only [hnew, mem_union, this, false_or]
    split_ifs with h
    · rw [mem_map']
      exact (and_iff_right h).symm
    · exact iff_of_false (notMem_empty _) fun c => h c.1
  have yExp : ∀ Z e, yemb e ∈ expand Z ↔ Sum.inl e ∈ Z := by
    intro Z e
    simp only [hexp, mem_biUnion]
    constructor
    · rintro ⟨f, hf, h⟩
      rcases f with e' | C
      · simp only [hP, Sum.elim_inl, mem_singleton] at h
        rw [yemb.injective h]
        exact hf
      · obtain ⟨k, -, hk⟩ := mem_map.mp h
        rcases k with k | l
        · exact absurd hk Sum.inl_ne_inr
        · exact absurd (Sum.inr.inj hk) Sum.inr_ne_inl
    · intro h
      exact ⟨.inl e, h, mem_singleton_self _⟩
  have split : ∀ z : EX ⊕ (EY ⊕ L), (∃ α, z = emb α) ∨ ∃ e, z = yemb e := by
    rintro (e | e | l)
    exacts [Or.inl ⟨.inl e, rfl⟩, Or.inr ⟨e, rfl⟩, Or.inl ⟨.inr l, rfl⟩]
  -- every edge lies in exactly one new cycle
  have unique : ∀ z, ∃ W ∈ DG, z ∈ W ∧ ∀ W' ∈ DG, z ∈ W' → W' = W := by
    intro z
    have memDG : ∀ W, W ∈ DG ↔ (∃ C ∈ D, C ∉ M ∧ new C = W) ∨ ∃ Z ∈ D', expand Z = W := by
      intro W
      simp only [hDG, mem_union, mem_image, mem_sdiff, and_assoc]
    rcases split z with ⟨α, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨C, hC, αC⟩ := (hD.cover α).mp (mem_univ _)
      have owner : ∀ C' ∈ D, α ∈ C' → C' = C := fun C' hC' h => hD.disj C' hC' C hC α h αC
      by_cases cm : C ∈ M
      · have inS : Sum.inr ⟨C, cm⟩ ∈ reducedEdges D M R := by
          rw [edges, inr_mem_disjSum]
          exact mem_univ _
        obtain ⟨Z, hZ, CZ⟩ := (hD'.cover _).mp inS
        refine ⟨expand Z, (memDG _).mpr (Or.inr ⟨Z, hZ, rfl⟩),
          (apexExp _ _).mpr ⟨⟨C, cm⟩, CZ, αC⟩, fun W hW zW => ?_⟩
        rcases (memDG W).mp hW with ⟨C', hC', nm, rfl⟩ | ⟨Z', hZ', rfl⟩
        · exact absurd cm (owner C' hC' ((apexNew C' hC' α).mp zW) ▸ nm)
        · obtain ⟨C', C'Z, αC'⟩ := (apexExp _ _).mp zW
          have : C' = ⟨C, cm⟩ := Subtype.ext (owner C'.1 ((memA _).mp (hM C'.2)).1 αC')
          rw [hD'.disj Z' hZ' Z hZ _ (this ▸ C'Z) CZ]
      · refine ⟨new C, (memDG _).mpr (Or.inl ⟨C, hC, cm, rfl⟩), (apexNew C hC α).mpr αC,
          fun W hW zW => ?_⟩
        rcases (memDG W).mp hW with ⟨C', hC', -, rfl⟩ | ⟨Z', -, rfl⟩
        · rw [owner C' hC' ((apexNew C' hC' α).mp zW)]
        · obtain ⟨C', -, αC'⟩ := (apexExp _ _).mp zW
          exact absurd (owner C'.1 ((memA _).mp (hM C'.2)).1 αC' ▸ C'.2) cm
    · by_cases eu : e ∈ used
      · obtain ⟨C, hC, eR⟩ := mem_biUnion.mp eu
        rw [mem_sdiff, memA] at hC
        obtain ⟨⟨CD, Cr⟩, cm⟩ := hC
        refine ⟨new C, (memDG _).mpr (Or.inl ⟨C, CD, cm, rfl⟩), (yNew C CD e).mpr ⟨Cr, eR⟩,
          fun W hW zW => ?_⟩
        rcases (memDG W).mp hW with ⟨C', hC', nm, rfl⟩ | ⟨Z', hZ', rfl⟩
        · obtain ⟨Cr', eR'⟩ := (yNew C' hC' e).mp zW
          rw [routeDisj C' hC' C CD Cr' Cr nm cm e eR' eR]
        · have : Sum.inl e ∈ reducedEdges D M R :=
            (hD'.cover _).mpr ⟨Z', hZ', (yExp _ _).mp zW⟩
          rw [edges, inl_mem_disjSum, mem_sdiff] at this
          exact absurd eu this.2
      · have inS : Sum.inl e ∈ reducedEdges D M R := by
          rw [edges, inl_mem_disjSum, mem_sdiff]
          exact ⟨mem_univ _, eu⟩
        obtain ⟨Z, hZ, eZ⟩ := (hD'.cover _).mp inS
        refine ⟨expand Z, (memDG _).mpr (Or.inr ⟨Z, hZ, rfl⟩), (yExp _ _).mpr eZ,
          fun W hW zW => ?_⟩
        rcases (memDG W).mp hW with ⟨C', hC', nm, rfl⟩ | ⟨Z', hZ', rfl⟩
        · obtain ⟨Cr', eR'⟩ := (yNew C' hC' e).mp zW
          exact absurd (mem_biUnion.mpr
            ⟨C', mem_sdiff.mpr ⟨(memA _).mpr ⟨hC', Cr'⟩, nm⟩, eR'⟩) eu
        · rw [hD'.disj Z' hZ' Z hZ _ ((yExp _ _).mp zW) eZ]
  refine ⟨DG, ⟨fun W hW => ?_, fun W hW W' hW' z zW zW' => ?_, fun z => ?_⟩, ?_⟩
  · rcases mem_union.mp hW with h | h
    · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
      rw [mem_sdiff] at hC
      exact newCycle C hC.1 hC.2
    · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h
      exact expandCycle Z hZ
  · obtain ⟨W₀, -, -, only⟩ := unique z
    rw [only W hW zW, only W' hW' zW']
  · obtain ⟨W, hW, zW, -⟩ := unique z
    exact iff_of_true (mem_univ _) ⟨W, hW, zW⟩
  · have cnt : DG.card ≤ (D.card - M.card) + D'.card := by
      refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) card_image_le)
      rw [card_sdiff_of_subset (hM.trans (filter_subset _ _))]
    have MD : M.card ≤ D.card := card_le_card (hM.trans (filter_subset _ _))
    have Vpos : 0 < Fintype.card VY := Fintype.card_pos
    have wpos : 1 ≤ weight (reducedEnds endsY y M first second) (reducedEdges D M R) := by
      unfold weight
      omega
    rw [weight_glued]
    rw [weight_apex] at boundD
    omega

/-- A surplus of parallel edges does not grow when edges are removed. -/
lemma surplus_mono {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) {S T : Finset α}
    (h : S ⊆ T) : S.card - (S.image f).card ≤ T.card - (T.image f).card := by
  have split : T.image f = S.image f ∪ (T \ S).image f := by
    rw [← image_union, union_sdiff_of_subset h]
  have a := card_union_le (S.image f) ((T \ S).image f)
  have b := card_image_le (s := T \ S) (f := f)
  have c := card_sdiff_add_card_eq_card h
  have d := card_image_le (s := S) (f := f)
  rw [split]
  omega

omit [Fintype VX] [Fintype EX] in
/-- With one marked pair and at most one repeated `X` end, the weight condition is automatic. -/
theorem weights_of_one_omission (D M : Finset (Finset (EX ⊕ L)))
    (first second : Finset (EX ⊕ L) → L) (R : Finset (EX ⊕ L) → Finset EY)
    (one : M.card = 1) (repeated : Fintype.card L - (univ.image x).card ≤ 1) :
    Fintype.card L - (univ.image x).card
        + weight (reducedEnds endsY y M first second) (reducedEdges D M R)
      ≤ 2 * M.card + (Fintype.card L - (univ.image fun l => (x l, y l)).card)
        + weight endsY univ := by
  set used := ((D.filter fun C => C.toRight.Nonempty) \ M).biUnion R
  set cls := fun e => s((reducedEnds endsY y M first second e).1,
    (reducedEnds endsY y M first second e).2) with hcls
  have w : weight (reducedEnds endsY y M first second) (reducedEdges D M R)
      ≤ weight endsY univ + 1 := by
    set S0 : Finset (EY ⊕ M) := (univ \ used).map Function.Embedding.inl with hS0
    have sub : S0 ⊆ reducedEdges D M R := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_map.mp hz
      exact inl_mem_disjSum.mpr he
    have Sc : (reducedEdges D M R).card = S0.card + 1 := by
      rw [hS0, card_map, reducedEdges, card_disjSum, card_univ, Fintype.card_coe, one]
    have img : (S0.image cls).card
        = ((univ \ used).image fun e => s((endsY e).1, (endsY e).2)).card := by
      rw [hS0, map_eq_image, image_image]
      rfl
    have le : (S0.image cls).card ≤ ((reducedEdges D M R).image cls).card :=
      card_le_card (image_subset_image sub)
    have mono := surplus_mono (fun e => s((endsY e).1, (endsY e).2))
      (show univ \ used ⊆ univ from sdiff_subset)
    have c0 : S0.card = (univ \ used).card := card_map _
    have i0 := card_image_le (s := univ \ used) (f := fun e => s((endsY e).1, (endsY e).2))
    unfold weight
    rw [← hcls]
    omega
  omega

end criterion

end HajosSplicing
