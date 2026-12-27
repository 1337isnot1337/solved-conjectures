import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic

/-!
# Induced embeddings in path irregular graphs for each even length

Formalization of `results/erdos-irregular-path-hosts`.

For every even `k ≥ 2`, every finite simple graph is an induced subgraph of a finite
connected graph in which the two ends of each path with `k` edges have different degrees
(`even_induced_host`).  This answers Problem 3 of Alavi, Boals, Chartrand, Oellermann and
Erdős, *K-Path Irregular Graphs* (1988).  For `k = 2t ≥ 4` one host also works for every
odd length at most `3t - 2` (`simultaneous_induced_host`).

Written Section 5 (exactness of `S_t` for the tree construction) is `guaranteed_lengths`,
the connected-input variant is `connected_host`, and Section 6 (bounded degree and order) is
`bounded_host` with `order_bound_le_pow`.

The case `k = 2` is due to Alavi, Chartrand, Chung, Erdős, Graham and Oellermann,
*Highly Irregular Graphs* (1987), Theorem 1; `two_row_host` formalizes their construction.
The tree construction for `t ≥ 2` is from the written result (OpenAI Codex and Cinna Davis).

Vertices of the tree host are pairs `(i, l)`: a base vertex `i` and the list `l` of child
indices on the way down from `i`, with the most recent index first.  Base vertices are
numbered from `0`, so the paper's root rank `i` is `i + 1` here.
-/

namespace ErdosIrregularPathHosts

open SimpleGraph

/-! ### The property -/

/-- The two ends of every path with exactly `k` edges have different degrees. -/
def EndsDiffer {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (u v : V) (p : H.Walk u v), p.IsPath → p.length = k →
    (H.neighborSet u).ncard ≠ (H.neighborSet v).ncard

/-- `k`-path irregularity: `k ≥ 1`, the graph is connected, and the ends of every path with
`k` edges have different degrees. Paths may have chords. -/
def IsPathIrregular {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ H.Connected ∧ EndsDiffer H k

/-- For length two the property says that the neighbours of each vertex have pairwise
different degrees. -/
theorem endsDiffer_two_iff {V : Type*} (H : SimpleGraph V) :
    EndsDiffer H 2 ↔ ∀ z x y, H.Adj z x → H.Adj z y → x ≠ y →
      (H.neighborSet x).ncard ≠ (H.neighborSet y).ncard := by
  constructor
  · intro h z x y hx hy hne
    refine h x y (.cons hx.symm (.cons hy .nil)) ?_ rfl
    simp [hx.ne', hy.ne, hne]
  · intro h u v p hp hlen
    match p, hlen with
    | .cons (v := z) h1 (.cons h2 .nil), _ =>
      refine h z u v h1.symm h2 ?_
      rintro rfl
      simp at hp

/-- A path leaving a set through its only boundary edge takes that edge first. -/
lemma first_step {V : Type*} {G : SimpleGraph V} {S : Set V} {s s' : V}
    (hS : ∀ x y, G.Adj x y → x ∈ S → y ∉ S → x = s ∧ y = s')
    {v : V} (p : G.Walk s v) (hp : p.IsPath) (hs : s ∈ S) (hv : v ∉ S) :
    ∃ (h : G.Adj s s') (q : G.Walk s' v), p = .cons h q := by
  cases p with
  | nil => exact absurd hs hv
  | @cons _ w _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    by_cases hw : w ∈ S
    · obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart S hw hv
      have := (hS _ _ d.adj h1 h2).1
      exact absurd (this ▸ q.dart_fst_mem_support_of_mem_darts hd) hp.2
    · obtain rfl := (hS _ _ h hs hw).2
      exact ⟨h, q, rfl⟩

/-- A path with both ends outside a set with one boundary edge never enters the set. -/
lemma path_avoids {V : Type*} {G : SimpleGraph V} {S : Set V} {s s' : V} (hs : s ∈ S)
    (_hs' : s' ∉ S) (hS : ∀ x y, G.Adj x y → x ∈ S → y ∉ S → x = s ∧ y = s')
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hu : u ∉ S) (hv : v ∉ S) :
    ∀ z ∈ p.support, z ∉ S := by
  classical
  intro z hz hzS
  have hsp : s ∈ p.support := by
    obtain ⟨d, hd, h1, h2⟩ := (p.takeUntil z hz).reverse.exists_boundary_dart S hzS hu
    have h3 := (p.takeUntil z hz).reverse.dart_fst_mem_support_of_mem_darts hd
    rw [(hS _ _ d.adj h1 h2).1, Walk.support_reverse, List.mem_reverse] at h3
    exact p.support_takeUntil_subset_support hz h3
  have h1 : (p.takeUntil s hsp).reverse.IsPath := (hp.takeUntil hsp).reverse
  obtain ⟨a1, q1, e1⟩ := first_step hS _ h1 hs hu
  obtain ⟨a2, q2, e2⟩ := first_step hS _ (hp.dropUntil hsp) hs hv
  have m1 : s' ∈ (p.takeUntil s hsp).support := by
    have : s' ∈ (p.takeUntil s hsp).reverse.support := by
      rw [e1, Walk.support_cons]
      exact List.mem_cons_of_mem _ q1.start_mem_support
    simpa using this
  have m2 : s' ∈ (p.dropUntil s hsp).support.tail := by
    rw [e2, Walk.support_cons]
    exact q2.start_mem_support
  have hn := hp.support_nodup
  rw [← p.take_spec hsp, Walk.support_append] at hn
  exact List.disjoint_of_nodup_append hn m1 m2

/-! ### Rooted trees attached to a base graph -/

/-- The rank of the vertex `(i, l)`, meaningful when `t ∣ l.length`. -/
def rk {N : ℕ} (i : Fin N) : List ℕ → ℕ
  | [] => i.val + 1
  | c :: _ => c + 1

/-- The conditions on the prescribed degrees used by the construction. -/
structure Rule (t N : ℕ) (deg : Fin N → List ℕ → ℕ) : Prop where
  root : ∀ i, deg i [] = N + i.val + 1
  special : ∀ i l, t ∣ l.length + 1 → deg i l = rk i (l.drop (t - 1))
  pos : ∀ i l, 1 ≤ deg i l

section Trees

variable {t N : ℕ} (B : SimpleGraph (Fin N)) (deg : Fin N → List ℕ → ℕ)

/-- The number of children of `(i, l)`. -/
noncomputable def nch (i : Fin N) (l : List ℕ) : ℕ :=
  if l = [] then deg i [] - (B.neighborSet i).ncard else deg i l - 1

/-- The addresses that are actually vertices. -/
def Valid (i : Fin N) : List ℕ → Prop
  | [] => True
  | c :: l => Valid i l ∧ c < nch B deg i l

/-- The vertices of the host. -/
abbrev Vertex : Type := {x : Fin N × List ℕ // Valid B deg x.1 x.2}

/-- The host: the base graph on the roots, plus the parent-child edges. -/
def host : SimpleGraph (Vertex B deg) where
  Adj x y := (x.1.2 = [] ∧ y.1.2 = [] ∧ B.Adj x.1.1 y.1.1) ∨
    (x.1.1 = y.1.1 ∧ ((∃ c, y.1.2 = c :: x.1.2) ∨ ∃ c, x.1.2 = c :: y.1.2))
  symm := ⟨by
    rintro x y (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨_, _, h⟩ | ⟨_, ⟨c, h⟩ | ⟨c, h⟩⟩)
    · exact h.ne rfl
    all_goals
      have := congrArg List.length h
      simp at this⟩

/-- The root of the tree at the base vertex `i`. -/
def root (i : Fin N) : Vertex B deg := ⟨(i, []), trivial⟩

/-- The base graph is an induced subgraph of the host. -/
def rootEmb : B ↪g host B deg where
  toFun := root B deg
  inj' i j h := congrArg (fun x => x.1.1) h
  map_rel_iff' := by
    intro i j
    change (host B deg).Adj (root B deg i) (root B deg j) ↔ _
    simp [host, root]

variable {B deg}

lemma valid_suffix {i : Fin N} {l s : List ℕ} (h : Valid B deg i l) (hs : s <:+ l) :
    Valid B deg i s := by
  induction l with
  | nil => rw [List.suffix_nil] at hs; subst hs; exact h
  | cons c l ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact h
    · exact ih h.1 hs

lemma adj_child {i : Fin N} {c : ℕ} {l : List ℕ} (h : Valid B deg i (c :: l)) :
    (host B deg).Adj ⟨(i, c :: l), h⟩ ⟨(i, l), h.1⟩ :=
  Or.inr ⟨rfl, Or.inr ⟨c, rfl⟩⟩

/-- Along a downward path the rank drops at least by one every `t` levels. -/
lemma rk_drop (ht : 2 ≤ t) (hR : Rule t N deg) (i : Fin N) :
    ∀ (k : ℕ) (x : List ℕ), Valid B deg i x → t ∣ x.length → k * t ≤ x.length →
      rk i x + k ≤ rk i (x.drop (k * t)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx hdvd hk
    rw [Nat.succ_mul] at hk
    have h1 : rk i x + 1 ≤ rk i (x.drop t) := by
      match x, hx, hdvd, hk with
      | [], _, _, hk => simp at hk; omega
      | c :: y, hx, hdvd, hk =>
        obtain ⟨_, hc⟩ := hx
        rw [List.length_cons] at hdvd hk
        have hy : y ≠ [] := by
          rintro rfl
          simp at hk; omega
        rw [nch, ite_eq_right hy, hR.special i y hdvd] at hc
        have : (c :: y).drop t = y.drop (t - 1) := by
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          simp
        rw [this]
        change c + 1 + 1 ≤ rk i (y.drop (t - 1))
        omega
    have h2 := ih (x.drop t) (valid_suffix hx (List.drop_suffix _ _))
      (by rw [List.length_drop]; exact Nat.dvd_sub hdvd dvd_rfl)
      (by rw [List.length_drop]; omega)
    rw [List.drop_drop] at h2
    rw [Nat.succ_mul, Nat.add_comm (k * t)]
    omega

/-- Every rank at a depth divisible by `t` is at most `N` minus the number of rank levels. -/
lemma rk_add_le (ht : 2 ≤ t) (hR : Rule t N deg) {i : Fin N} {x : List ℕ}
    (hx : Valid B deg i x) (hdvd : t ∣ x.length) : rk i x + x.length / t ≤ N := by
  have h := rk_drop ht hR i (x.length / t) x hx hdvd (Nat.div_mul_le_self _ _)
  rw [Nat.div_mul_cancel hdvd, List.drop_length] at h
  simp only [rk] at h ⊢
  omega

/-- No vertex reaches depth `N * t`. -/
lemma depth_lt (ht : 2 ≤ t) (hR : Rule t N deg) {i : Fin N} {l : List ℕ}
    (hl : Valid B deg i l) : l.length < N * t := by
  by_contra hc
  push Not at hc
  have hlen : (l.drop (l.length - N * t)).length = N * t := by
    rw [List.length_drop]; omega
  have h := rk_add_le ht hR (valid_suffix hl (List.drop_suffix (l.length - N * t) l))
    (by rw [hlen]; exact dvd_mul_left _ _)
  rw [hlen, Nat.mul_div_cancel _ (by omega : 0 < t)] at h
  have : 0 < rk i (l.drop (l.length - N * t)) := by
    cases l.drop (l.length - N * t) <;> simp [rk]
  omega

variable (B deg)

/-- The valid addresses of depth `j` in the tree at `i`. -/
noncomputable def level (i : Fin N) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j + 1 => (level i j).biUnion fun l => (Finset.range (nch B deg i l)).image (· :: l)

variable {B deg}

lemma mem_level {i : Fin N} {j : ℕ} {l : List ℕ} :
    l ∈ level B deg i j ↔ Valid B deg i l ∧ l.length = j := by
  induction j generalizing l with
  | zero =>
    simp only [level, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨trivial, rfl⟩
    · exact fun h => h.2
  | succ j ih =>
    simp only [level, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, c, hc, rfl⟩
      rw [ih] at hm
      exact ⟨⟨hm.1, hc⟩, by simp [hm.2]⟩
    · rintro ⟨hv, hlen⟩
      cases l with
      | nil => simp at hlen
      | cons c m => exact ⟨m, ih.2 ⟨hv.1, by simpa using hlen⟩, c, hv.2, rfl⟩

lemma finite_vertex (ht : 2 ≤ t) (hR : Rule t N deg) : Finite (Vertex B deg) := by
  have : {x : Fin N × List ℕ | Valid B deg x.1 x.2}.Finite := by
    refine Set.Finite.subset (Finset.univ.biUnion fun i => (Finset.range (N * t)).biUnion
      fun j => (level B deg i j).image (Prod.mk i)).finite_toSet ?_
    rintro ⟨i, l⟩ h
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Finset.coe_range, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨i, l.length, depth_lt ht hR h, l, mem_level.2 ⟨h, rfl⟩, rfl⟩
  exact this.to_subtype

/-- Every vertex has the prescribed degree. -/
lemma ncard_neighborSet (ht : 2 ≤ t) (hR : Rule t N deg) (x : Vertex B deg) :
    ((host B deg).neighborSet x).ncard = deg x.1.1 x.1.2 := by
  have := finite_vertex (B := B) ht hR
  obtain ⟨⟨i, l⟩, hx⟩ := x
  let child : Fin (nch B deg i l) → Vertex B deg := fun c => ⟨(i, c.val :: l), hx, c.isLt⟩
  have hchild : (Set.range child).ncard = nch B deg i l := by
    rw [← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_fin]
    intro a b h
    have := congrArg (fun z => z.1.2) h
    simpa [child, Fin.val_inj] using this
  have hmem : ∀ y : Vertex B deg, y ∈ Set.range child ↔ y.1.1 = i ∧ ∃ c, y.1.2 = c :: l := by
    rintro ⟨⟨j, m⟩, hy⟩
    constructor
    · rintro ⟨c, hc⟩
      rw [← hc]
      exact ⟨rfl, _, rfl⟩
    · rintro ⟨rfl, c, rfl⟩
      exact ⟨⟨c, hy.2⟩, rfl⟩
  have hinj : Function.Injective (root B deg) := (rootEmb B deg).injective
  cases l with
  | nil =>
    change _ = deg i []
    have e : (host B deg).neighborSet ⟨(i, []), hx⟩
        = root B deg '' B.neighborSet i ∪ Set.range child := by
      ext ⟨⟨j, m⟩, hy⟩
      rw [Set.mem_union, hmem]
      simp only [mem_neighborSet, host, Set.mem_image, root]
      constructor
      · rintro (⟨_, h2, h3⟩ | ⟨h1, ⟨c, h⟩ | ⟨c, h⟩⟩)
        · exact Or.inl ⟨j, h3, Subtype.ext (Prod.ext rfl h2.symm)⟩
        · exact Or.inr ⟨h1.symm, c, h⟩
        · exact absurd h (by simp)
      · rintro (⟨k, hk, e⟩ | ⟨h1, c, h⟩)
        · cases e
          exact Or.inl (by simp [hk])
        · exact Or.inr ⟨h1.symm, Or.inl ⟨c, h⟩⟩
    have hd : Disjoint (root B deg '' B.neighborSet i) (Set.range child) := by
      rw [Set.disjoint_left]
      rintro y ⟨k, _, rfl⟩ h
      obtain ⟨_, c, hc⟩ := (hmem _).1 h
      simp [root] at hc
    have hb : (B.neighborSet i).ncard ≤ N := by
      simpa using Set.ncard_le_card (B.neighborSet i)
    rw [e, Set.ncard_union_eq hd, hchild, Set.ncard_image_of_injective _ hinj,
      nch, ite_eq_left rfl, hR.root]
    omega
  | cons c l =>
    change _ = deg i (c :: l)
    have e : (host B deg).neighborSet ⟨(i, c :: l), hx⟩
        = insert ⟨(i, l), hx.1⟩ (Set.range child) := by
      ext ⟨⟨j, m⟩, hy⟩
      rw [Set.mem_insert_iff, hmem]
      simp only [mem_neighborSet, host, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h1, ⟨d, h⟩ | ⟨d, h⟩⟩)
        · exact absurd h (by simp)
        · exact Or.inr ⟨h1.symm, d, h⟩
        · exact Or.inl ⟨h1.symm, (List.cons.inj h).2.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, d, h⟩)
        · exact Or.inr ⟨h1.symm, Or.inr ⟨c, by rw [h2]⟩⟩
        · exact Or.inr ⟨h1.symm, Or.inl ⟨d, h⟩⟩
    have hp : (⟨(i, l), hx.1⟩ : Vertex B deg) ∉ Set.range child := by
      intro h
      obtain ⟨_, d, hd⟩ := (hmem _).1 h
      have := congrArg List.length hd
      simp at this
      omega
    rw [e, Set.ncard_insert_of_notMem hp, hchild, nch, ite_eq_right (by simp)]
    have := hR.pos i (c :: l)
    omega

lemma reachable_root (i : Fin N) : ∀ (l : List ℕ) (h : Valid B deg i l),
    (host B deg).Reachable ⟨(i, l), h⟩ (root B deg i)
  | [], _ => .refl _
  | _ :: l, h => (adj_child h).reachable.trans (reachable_root i l h.1)

lemma host_connected (hB : B.Connected) : (host B deg).Connected := by
  have := hB.nonempty
  rw [connected_iff]
  refine ⟨fun x y => ?_, this.map (root B deg)⟩
  exact (reachable_root x.1.1 x.1.2 x.2).trans
    (((hB.preconnected x.1.1 y.1.1).map (rootEmb B deg).toHom).trans
      (reachable_root y.1.1 y.1.2 y.2).symm)

/-! ### The shape of paths -/

/-- The descendants of `x` form a set whose only boundary edge joins `x` to its parent. -/
lemma subtree_boundary {i : Fin N} {c : ℕ} {l : List ℕ} (h : Valid B deg i (c :: l)) :
    ∀ x y : Vertex B deg, (host B deg).Adj x y → (x.1.1 = i ∧ c :: l <:+ x.1.2) →
      ¬ (y.1.1 = i ∧ c :: l <:+ y.1.2) → x = ⟨(i, c :: l), h⟩ ∧ y = ⟨(i, l), h.1⟩ := by
  rintro ⟨⟨j, a⟩, hx⟩ ⟨⟨k, b⟩, hy⟩ hadj ⟨hj, hs⟩ hns
  dsimp only at hj hs hns
  subst j
  rcases hadj with ⟨h1, _, _⟩ | ⟨h1, ⟨d, h2⟩ | ⟨d, h2⟩⟩
  · dsimp only at h1
    subst h1
    simp at hs
  · dsimp only at h1 h2
    subst h2 h1
    exact absurd ⟨rfl, hs.trans (List.suffix_cons _ _)⟩ hns
  · dsimp only at h1 h2
    subst h2 h1
    rcases List.suffix_cons_iff.1 hs with e | hs'
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, hs'⟩ hns

/-- A path from a non-root vertex to a vertex which is not its descendant starts upwards. -/
lemma path_up {i : Fin N} {c : ℕ} {l : List ℕ} (h : Valid B deg i (c :: l)) {v : Vertex B deg}
    (p : (host B deg).Walk ⟨(i, c :: l), h⟩ v) (hp : p.IsPath)
    (hv : ¬ (v.1.1 = i ∧ c :: l <:+ v.1.2)) :
    ∃ q : (host B deg).Walk ⟨(i, l), h.1⟩ v, q.IsPath ∧ p.length = q.length + 1 := by
  obtain ⟨_, q, rfl⟩ := first_step (S := {y : Vertex B deg | y.1.1 = i ∧ c :: l <:+ y.1.2})
    (subtree_boundary h) p hp ⟨rfl, List.suffix_refl _⟩ hv
  exact ⟨q, hp.of_cons, rfl⟩

/-- A path inside one tree is the tree path through the last common ancestor `r`. -/
lemma tree_path : ∀ (n : ℕ) (x y : Vertex B deg), x.1.2.length + y.1.2.length = n →
    x.1.1 = y.1.1 → ∀ p : (host B deg).Walk x y, p.IsPath →
    ∃ r, r <:+ x.1.2 ∧ r <:+ y.1.2 ∧ (∀ s, s <:+ x.1.2 → s <:+ y.1.2 → s <:+ r) ∧
      p.length + 2 * r.length = x.1.2.length + y.1.2.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ (x y : Vertex B deg), x.1.2.length + y.1.2.length = n → x.1.1 = y.1.1 →
        ¬ x.1.2 <:+ y.1.2 → ∀ p : (host B deg).Walk x y, p.IsPath →
        ∃ r, r <:+ x.1.2 ∧ r <:+ y.1.2 ∧ (∀ s, s <:+ x.1.2 → s <:+ y.1.2 → s <:+ r) ∧
          p.length + 2 * r.length = x.1.2.length + y.1.2.length := by
      rintro ⟨⟨i, a⟩, hx⟩ y hn hi hns p hp
      cases a with
      | nil => exact absurd (List.nil_suffix) hns
      | cons c a =>
        dsimp only at hn hi hns
        obtain ⟨q, hq, hlen⟩ := path_up hx p hp (fun h => hns h.2)
        rw [List.length_cons] at hn
        obtain ⟨r, h1, h2, h3, h4⟩ := ih (a.length + y.1.2.length) (by omega) ⟨(i, a), hx.1⟩ y
          rfl hi q hq
        refine ⟨r, h1.trans (List.suffix_cons _ _), h2, fun s hs hs' => ?_, ?_⟩
        · rcases List.suffix_cons_iff.1 hs with rfl | hs
          · exact absurd hs' hns
          · exact h3 s hs hs'
        · dsimp only at h4 ⊢
          rw [List.length_cons]
          omega
    intro x y hn hi p hp
    by_cases h : x.1.2 <:+ y.1.2
    · by_cases h' : y.1.2 <:+ x.1.2
      · have e : x.1.2 = y.1.2 := h.eq_of_length (le_antisymm h.length_le h'.length_le)
        have : x = y := Subtype.ext (Prod.ext hi e)
        subst this
        have hp0 : p.length = 0 := Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 hp)
        exact ⟨x.1.2, List.suffix_refl _, List.suffix_refl _, fun s hs _ => hs, by omega⟩
      · obtain ⟨r, h1, h2, h3, h4⟩ := key y x (by omega) hi.symm h' p.reverse hp.reverse
        rw [Walk.length_reverse] at h4
        exact ⟨r, h2, h1, fun s hs hs' => h3 s hs' hs, by omega⟩
    · exact key x y hn hi h p hp

/-- A path between two different trees climbs both of them and uses a base edge. -/
lemma cross_path : ∀ (n : ℕ) (x y : Vertex B deg), x.1.2.length + y.1.2.length = n →
    x.1.1 ≠ y.1.1 → ∀ p : (host B deg).Walk x y, p.IsPath → n + 1 ≤ p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ (x y : Vertex B deg), x.1.2.length + y.1.2.length = n → x.1.1 ≠ y.1.1 →
        x.1.2 ≠ [] → ∀ p : (host B deg).Walk x y, p.IsPath → n + 1 ≤ p.length := by
      rintro ⟨⟨i, a⟩, hx⟩ y hn hi ha p hp
      cases a with
      | nil => exact absurd rfl ha
      | cons c a =>
        dsimp only at hn hi
        obtain ⟨q, hq, hlen⟩ := path_up hx p hp (fun h => hi h.1.symm)
        rw [List.length_cons] at hn
        have := ih (a.length + y.1.2.length) (by omega) ⟨(i, a), hx.1⟩ y rfl hi q hq
        omega
    intro x y hn hi p hp
    by_cases h : x.1.2 = []
    · by_cases h' : y.1.2 = []
      · rw [h, h', List.length_nil] at hn
        have hne : x ≠ y := fun e => hi (e ▸ rfl)
        have : p.length ≠ 0 := fun e => hne (Walk.eq_of_length_eq_zero e)
        omega
      · have := key y x (by omega) hi.symm h' p.reverse hp.reverse
        rwa [Walk.length_reverse] at this
    · exact key x y hn hi h p hp

/-- Two distinct special vertices whose ancestors `t - 1` levels up have equal rank are not
joined by a path of length `2t`, and every path of length at most `3t - 2` between them is
even. -/
lemma special_pair (ht : 2 ≤ t) (hR : Rule t N deg) (x y : Vertex B deg) (hne : x ≠ y)
    (hx : t ∣ x.1.2.length + 1) (hy : t ∣ y.1.2.length + 1)
    (hrk : rk x.1.1 (x.1.2.drop (t - 1)) = rk y.1.1 (y.1.2.drop (t - 1)))
    (p : (host B deg).Walk x y) (hp : p.IsPath) :
    p.length ≠ 2 * t ∧ (p.length ≤ 3 * t - 2 → Even p.length) := by
  have hlx : t ≤ x.1.2.length + 1 := Nat.le_of_dvd (by omega) hx
  have hly : t ≤ y.1.2.length + 1 := Nat.le_of_dvd (by omega) hy
  have dx : t ∣ (x.1.2.drop (t - 1)).length := by
    rw [List.length_drop, show x.1.2.length - (t - 1) = x.1.2.length + 1 - t by omega]
    exact Nat.dvd_sub hx dvd_rfl
  have dy : t ∣ (y.1.2.drop (t - 1)).length := by
    rw [List.length_drop, show y.1.2.length - (t - 1) = y.1.2.length + 1 - t by omega]
    exact Nat.dvd_sub hy dvd_rfl
  by_cases hi : x.1.1 = y.1.1
  swap
  · have hlen := cross_path _ x y rfl hi p hp
    have : 2 * t - 1 ≤ x.1.2.length ∨ 2 * t - 1 ≤ y.1.2.length := by
      by_contra hc
      have hz : ∀ l : List ℕ, t ∣ (l.drop (t - 1)).length → l.length < 2 * t - 1 →
          l.drop (t - 1) = [] := by
        intro l h1 h2
        rw [← List.length_eq_zero_iff]
        exact Nat.eq_zero_of_dvd_of_lt h1 (by rw [List.length_drop]; omega)
      rw [hz _ dx (by omega), hz _ dy (by omega)] at hrk
      simp only [rk] at hrk
      exact hi (Fin.ext (by omega))
    exact ⟨by omega, fun h => by omega⟩
  -- The same tree; `u` is the shallower endpoint.
  have main : ∀ u v : Vertex B deg, u ≠ v → u.1.1 = v.1.1 → t ∣ u.1.2.length + 1 →
      t ∣ v.1.2.length + 1 → rk u.1.1 (u.1.2.drop (t - 1)) = rk v.1.1 (v.1.2.drop (t - 1)) →
      u.1.2.length ≤ v.1.2.length → ∀ q : (host B deg).Walk u v, q.IsPath →
      q.length ≠ 2 * t ∧ (q.length ≤ 3 * t - 2 → Even q.length) := by
    intro u v huv hi hu hv hrk hle q hq
    have hlu : t ≤ u.1.2.length + 1 := Nat.le_of_dvd (by omega) hu
    obtain ⟨r, h1, h2, h3, h4⟩ := tree_path _ u v rfl hi q hq
    have hr1 := h1.length_le
    rcases hle.eq_or_lt with he | hlt
    · have heven : Even q.length := ⟨u.1.2.length - r.length, by omega⟩
      refine ⟨fun h2t => ?_, fun _ => heven⟩
      have key : ∀ l : List ℕ, r <:+ l → l.length = u.1.2.length →
          ∃ c, l.drop (t - 1) = c :: r := by
        intro l hl hlen
        have hd : l.drop t = r := by
          obtain ⟨w, rfl⟩ := hl
          rw [List.length_append] at hlen
          exact List.drop_left' (by omega)
        have hlt : t - 1 < l.length := by omega
        refine ⟨l[t - 1], ?_⟩
        rw [List.drop_eq_getElem_cons hlt, show t - 1 + 1 = t by omega, hd]
      obtain ⟨c, hc⟩ := key _ h1 rfl
      obtain ⟨d, hd⟩ := key _ h2 he.symm
      rw [hc, hd] at hrk
      simp only [rk] at hrk
      obtain rfl : c = d := by omega
      have := h3 (c :: r) (hc ▸ List.drop_suffix _ _) (hd ▸ List.drop_suffix _ _)
      have := this.length_le
      simp at this
    · have hgap : u.1.2.length + t ≤ v.1.2.length := by
        have : t ∣ (v.1.2.length + 1) - (u.1.2.length + 1) := Nat.dvd_sub hv hu
        have := Nat.le_of_dvd (by omega) this
        omega
      have hlong : 3 * t - 2 < q.length := by
        by_contra hc
        have hr : u.1.2.length - (t - 1) ≤ r.length := by omega
        have s1 : u.1.2.drop (t - 1) <:+ r :=
          List.suffix_of_suffix_length_le (List.drop_suffix _ _) h1
            (by rw [List.length_drop]; omega)
        have s2 := s1.trans h2
        have dxu : t ∣ (u.1.2.drop (t - 1)).length := by
          rw [List.length_drop, show u.1.2.length - (t - 1) = u.1.2.length + 1 - t by omega]
          exact Nat.dvd_sub hu dvd_rfl
        have dxv : t ∣ (v.1.2.drop (t - 1)).length := by
          rw [List.length_drop, show v.1.2.length - (t - 1) = v.1.2.length + 1 - t by omega]
          exact Nat.dvd_sub hv dvd_rfl
        have s3 : u.1.2.drop (t - 1) <:+ v.1.2.drop (t - 1) :=
          List.suffix_of_suffix_length_le s2 (List.drop_suffix _ _)
            (by rw [List.length_drop, List.length_drop]; omega)
        have s4 := List.suffix_iff_eq_drop.1 s3
        have hdiff : t ∣ (v.1.2.drop (t - 1)).length - (u.1.2.drop (t - 1)).length :=
          Nat.dvd_sub dxv dxu
        have hpos : 0 < (v.1.2.drop (t - 1)).length - (u.1.2.drop (t - 1)).length := by
          rw [List.length_drop, List.length_drop]; omega
        have hk := rk_drop ht hR v.1.1
          (((v.1.2.drop (t - 1)).length - (u.1.2.drop (t - 1)).length) / t) _
          (valid_suffix v.2 (List.drop_suffix _ _)) dxv
          (by rw [Nat.div_mul_cancel hdiff]; omega)
        rw [Nat.div_mul_cancel hdiff, ← s4, ← hi] at hk
        have : 0 < ((v.1.2.drop (t - 1)).length - (u.1.2.drop (t - 1)).length) / t :=
          Nat.div_pos (Nat.le_of_dvd hpos hdiff) (by omega)
        rw [← hi] at hrk
        omega
      exact ⟨by omega, fun h => by omega⟩
  rcases le_total x.1.2.length y.1.2.length with h | h
  · exact main x y hne hi hx hy hrk h p hp
  · have := main y x hne.symm hi.symm hy hx hrk.symm h p.reverse hp.reverse
    rwa [Walk.length_reverse] at this

end Trees

/-! ### The host with distinct degrees off the special levels -/

/-- The degrees of the written Section 2, with the degrees at the other positive depths
given by `ord`. -/
def deg2 (t N : ℕ) (ord : Fin N → List ℕ → ℕ) (i : Fin N) (l : List ℕ) : ℕ :=
  if l = [] then N + i.val + 1 else if t ∣ l.length + 1 then rk i (l.drop (t - 1)) else ord i l

/-- The admissible choices of the remaining degrees: larger than `2N` and never repeated.
Taking the next unused integer each time is one such choice. -/
structure Fresh (t N : ℕ) (B : SimpleGraph (Fin N)) (ord : Fin N → List ℕ → ℕ) : Prop where
  big : ∀ i l, 2 * N < ord i l
  inj : ∀ i l j m, Valid B (deg2 t N ord) i l → Valid B (deg2 t N ord) j m →
    l ≠ [] → ¬ t ∣ l.length + 1 → m ≠ [] → ¬ t ∣ m.length + 1 →
    ord i l = ord j m → i = j ∧ l = m

/-- A concrete admissible choice. -/
def freshOrd (N : ℕ) (i : Fin N) (l : List ℕ) : ℕ := 2 * N + 1 + Encodable.encode (i.val, l)

lemma fresh_freshOrd (t N : ℕ) (B : SimpleGraph (Fin N)) : Fresh t N B (freshOrd N) where
  big i l := by unfold freshOrd; omega
  inj i l j m _ _ _ _ _ _ h := by
    have h' : Encodable.encode (i.val, l) = Encodable.encode (j.val, m) := by
      unfold freshOrd at h; omega
    have := Prod.mk.inj (Encodable.encode_injective h')
    exact ⟨Fin.ext this.1, this.2⟩

lemma not_dvd_one' {t : ℕ} (ht : 2 ≤ t) : ¬ t ∣ 1 := fun h => by
  have := Nat.le_of_dvd one_pos h
  omega

lemma rule_deg2 {t N : ℕ} (ht : 2 ≤ t) {ord : Fin N → List ℕ → ℕ}
    (hbig : ∀ i l, 2 * N < ord i l) : Rule t N (deg2 t N ord) where
  root i := by simp [deg2]
  special i l h := by
    have : l ≠ [] := by rintro rfl; exact not_dvd_one' ht h
    rw [deg2, ite_eq_right this, ite_eq_left h]
  pos i l := by
    unfold deg2
    split_ifs
    · omega
    · cases l.drop (t - 1) <;> simp [rk]
    · have := hbig i l; omega

/-- The lengths `2t` and the odd lengths at most `3t - 2`. -/
def InS (t L : ℕ) : Prop := L = 2 * t ∨ (Odd L ∧ L ≤ 3 * t - 2)

lemma not_of_special {t L : ℕ} (hL : InS t L)
    (h : L ≠ 2 * t ∧ (L ≤ 3 * t - 2 → Even L)) : False := by
  rcases hL with rfl | ⟨ho, hle⟩
  · exact h.1 rfl
  · exact Nat.not_even_iff_odd.2 ho (h.2 hle)

/-- Written Section 3: in the tree host over any base graph, equal degree ends are never at a
length in `S_t`. -/
theorem tree_endsDiffer {t N : ℕ} (ht : 2 ≤ t) {B : SimpleGraph (Fin N)}
    {ord : Fin N → List ℕ → ℕ} (hord : Fresh t N B ord) {L : ℕ} (hL : InS t L) (hL1 : 1 ≤ L) :
    EndsDiffer (host B (deg2 t N ord)) L := by
  intro u v p hp hlen heq
  have hR := rule_deg2 ht hord.big
  have hne : u ≠ v := by
    rintro rfl
    have := Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 hp)
    omega
  rw [ncard_neighborSet ht hR, ncard_neighborSet ht hR] at heq
  have cls : ∀ x : Vertex B (deg2 t N ord),
      (x.1.2 = [] ∧ deg2 t N ord x.1.1 x.1.2 = N + x.1.1.val + 1) ∨
      (t ∣ x.1.2.length + 1 ∧ deg2 t N ord x.1.1 x.1.2 = rk x.1.1 (x.1.2.drop (t - 1)) ∧
        deg2 t N ord x.1.1 x.1.2 ≤ N) ∨
      (x.1.2 ≠ [] ∧ ¬ t ∣ x.1.2.length + 1 ∧ deg2 t N ord x.1.1 x.1.2 = ord x.1.1 x.1.2) := by
    intro x
    by_cases h0 : x.1.2 = []
    · exact Or.inl ⟨h0, by rw [h0]; exact hR.root _⟩
    by_cases h : t ∣ x.1.2.length + 1
    · refine Or.inr (Or.inl ⟨h, hR.special _ _ h, ?_⟩)
      have hle : t ≤ x.1.2.length + 1 := Nat.le_of_dvd (by omega) h
      have := rk_add_le ht hR (valid_suffix x.2 (List.drop_suffix (t - 1) _))
        (by rw [List.length_drop, show x.1.2.length - (t - 1) = x.1.2.length + 1 - t by omega]
            exact Nat.dvd_sub h dvd_rfl)
      rw [hR.special _ _ h]
      exact (Nat.le_add_right _ _).trans this
    · exact Or.inr (Or.inr ⟨h0, h, by rw [deg2, ite_eq_right h0, ite_eq_right h]⟩)
  have hu := u.1.1.isLt
  have hv := v.1.1.isLt
  have bu := hord.big u.1.1 u.1.2
  have bv := hord.big v.1.1 v.1.2
  rcases cls u with ⟨u0, du⟩ | ⟨su, du, lu⟩ | ⟨u0, su, du⟩ <;>
    rcases cls v with ⟨v0, dv⟩ | ⟨sv, dv, lv⟩ | ⟨v0, sv, dv⟩ <;>
    try omega
  · exact hne (Subtype.ext (Prod.ext (Fin.ext (by omega)) (u0.trans v0.symm)))
  · rw [du, dv] at heq
    exact not_of_special hL (hlen ▸ special_pair ht hR u v hne su sv heq p hp)
  · rw [du, dv] at heq
    obtain ⟨e1, e2⟩ := hord.inj _ _ _ _ u.2 v.2 u0 su v0 sv heq
    exact hne (Subtype.ext (Prod.ext e1 e2))

/-- `|E(H)| - |V(H)| = |E(B)| - |V(B)|`: every added vertex contributes exactly one edge. -/
lemma card_edgeSet_host {N : ℕ} (B : SimpleGraph (Fin N)) (deg : Fin N → List ℕ → ℕ)
    [Finite (Vertex B deg)] :
    (host B deg).edgeSet.ncard + N = B.edgeSet.ncard + Nat.card (Vertex B deg) := by
  let par : Vertex B deg → Vertex B deg := fun x =>
    ⟨(x.1.1, x.1.2.tail), valid_suffix x.2 (List.tail_suffix _)⟩
  let T : Set (Vertex B deg) := {x | x.1.2 ≠ []}
  have hadj : ∀ x ∈ T, (host B deg).Adj x (par x) := by
    rintro ⟨⟨i, l⟩, h⟩ hx
    cases l with
    | nil => exact absurd rfl hx
    | cons c l => exact adj_child h
  have e : (host B deg).edgeSet = Sym2.map (root B deg) '' B.edgeSet ∪
      (fun x => s(x, par x)) '' T := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      constructor
      · rw [mem_edgeSet]
        rintro (⟨h1, h2, h3⟩ | ⟨h1, ⟨c, h⟩ | ⟨c, h⟩⟩)
        · have ex : x = root B deg x.1.1 := Subtype.ext (Prod.ext rfl h1)
          have ey : y = root B deg y.1.1 := Subtype.ext (Prod.ext rfl h2)
          refine Or.inl ⟨s(x.1.1, y.1.1), h3, ?_⟩
          rw [Sym2.map_mk, ← ex, ← ey]
        · refine Or.inr ⟨y, show y.1.2 ≠ [] by simp [h], ?_⟩
          have : par y = x := Subtype.ext (Prod.ext h1.symm (by simp [par, h]))
          change s(y, par y) = s(x, y)
          rw [this]
          exact Sym2.eq_swap
        · refine Or.inr ⟨x, show x.1.2 ≠ [] by simp [h], ?_⟩
          have : par x = y := Subtype.ext (Prod.ext h1 (by simp [par, h]))
          change s(x, par x) = s(x, y)
          rw [this]
      · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
        · rw [← h]
          induction w using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, mem_edgeSet]
            exact (rootEmb B deg).map_adj_iff.2 hw
        · rw [← h, mem_edgeSet]
          exact hadj w hw
  have hinj : Set.InjOn (fun x => s(x, par x)) T := by
    intro x hx y hy h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have a := congrArg (fun z => z.1.2.length) h1
      have b := congrArg (fun z => z.1.2.length) h2
      have : x.1.2.length ≠ 0 := by simpa [T] using hx
      simp [par] at a b
      omega
  have hd : Disjoint (Sym2.map (root B deg) '' B.edgeSet) ((fun x => s(x, par x)) '' T) := by
    rw [Set.disjoint_left]
    rintro z ⟨w, _, rfl⟩ ⟨x, hx, h⟩
    induction w using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk] at h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hx (by rw [h1]; rfl)
  have hroot : Function.Injective (root B deg) := (rootEmb B deg).injective
  have hT : T.ncard + N = Nat.card (Vertex B deg) := by
    have hc : Tᶜ = Set.range (root B deg) := by
      ext x
      constructor
      · intro h
        have h0 : x.1.2 = [] := not_not.1 h
        exact ⟨x.1.1, Subtype.ext (Prod.ext rfl h0.symm)⟩
      · rintro ⟨i, rfl⟩ h
        exact h rfl
    have hr : (Set.range (root B deg)).ncard = N := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hroot, Set.ncard_univ, Nat.card_fin]
    rw [← Set.ncard_add_ncard_compl T, hc, hr]
  rw [e, Set.ncard_union_eq hd, Set.ncard_image_of_injective _
    (Sym2.map.injective hroot), hinj.ncard_image]
  omega

/-- The added edges do not create shortcuts or cycles: paths between base vertices stay in the
base, distances between base vertices are unchanged, and every parent-child edge is a
bridge. -/
theorem host_structure {N : ℕ} {B : SimpleGraph (Fin N)} (hB : B.Connected)
    (deg : Fin N → List ℕ → ℕ) :
    (∀ (i j : Fin N) (p : (host B deg).Walk (root B deg i) (root B deg j)), p.IsPath →
      ∀ z ∈ p.support, z.1.2 = []) ∧
    (∀ i j : Fin N, (host B deg).dist (root B deg i) (root B deg j) = B.dist i j) ∧
    (∀ (i : Fin N) (c : ℕ) (l : List ℕ) (h : Valid B deg i (c :: l)),
      (host B deg).IsBridge s(⟨(i, c :: l), h⟩, ⟨(i, l), h.1⟩)) := by
  have stay : ∀ (i j : Fin N) (p : (host B deg).Walk (root B deg i) (root B deg j)), p.IsPath →
      ∀ z ∈ p.support, z.1.2 = [] := by
    intro i j p hp z hz
    by_contra h0
    obtain ⟨⟨k, l⟩, hk⟩ := z
    cases l with
    | nil => exact h0 rfl
    | cons c l =>
      refine path_avoids (S := {y : Vertex B deg | y.1.1 = k ∧ c :: l <:+ y.1.2})
        (s := ⟨(k, c :: l), hk⟩) (s' := ⟨(k, l), hk.1⟩) ⟨rfl, List.suffix_refl _⟩ ?_
        (subtree_boundary hk) p hp ?_ ?_ _ hz ⟨rfl, List.suffix_refl _⟩
      · rintro ⟨_, h⟩
        have := h.length_le
        simp at this
      all_goals
        rintro ⟨_, h⟩
        simp [root] at h
  have pull : ∀ (x y : Vertex B deg) (p : (host B deg).Walk x y),
      (∀ z ∈ p.support, z.1.2 = []) → ∃ q : B.Walk x.1.1 y.1.1, q.length = p.length := by
    intro x y p
    induction p with
    | nil => exact fun _ => ⟨.nil, rfl⟩
    | @cons a b c hab p ih =>
      intro h
      have ha := h a (by simp)
      have hb := h b (by simp)
      obtain ⟨q, hq⟩ := ih (fun z hz => h z (by simp [hz]))
      rcases hab with ⟨_, _, h3⟩ | ⟨_, ⟨d, h2⟩ | ⟨d, h2⟩⟩
      · exact ⟨.cons h3 q, congrArg (· + 1) hq⟩
      · rw [hb] at h2; simp at h2
      · rw [ha] at h2; simp at h2
  refine ⟨stay, fun i j => ?_, fun i c l h => ?_⟩
  · have hr : (host B deg).Reachable (root B deg i) (root B deg j) :=
      (hB.preconnected i j).map (rootEmb B deg).toHom
    apply le_antisymm
    · obtain ⟨q, hq⟩ := (hB.preconnected i j).exists_walk_length_eq_dist
      have := dist_le (q.map (rootEmb B deg).toHom)
      rwa [Walk.length_map, hq] at this
    · obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
      obtain ⟨q, hq⟩ := pull _ _ p (stay i j p hp)
      rw [← hlen, ← hq]
      exact dist_le q
  · rw [isBridge_iff]
    intro hr
    obtain ⟨p⟩ := hr
    obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart
      {y : Vertex B deg | y.1.1 = i ∧ c :: l <:+ y.1.2} ⟨rfl, List.suffix_refl _⟩
      (by
        rintro ⟨_, h⟩
        have := h.length_le
        simp at this)
    have hadj := d.adj
    rw [deleteEdges_adj] at hadj
    obtain ⟨e1, e2⟩ := subtree_boundary h _ _ hadj.1 h1 h2
    exact hadj.2 (by rw [e1, e2]; rfl)

/-! ### Transport to `Fin m` and arbitrary inputs -/

/-- A finite connected host, moved to the vertex set `Fin (card V)`. -/
lemma exists_fin {V : Type*} [Finite V] {n : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph V}
    (e : G ↪g H) (hc : H.Connected) :
    ∃ (H' : SimpleGraph (Fin (Nat.card V))) (f : H ≃g H'), Nonempty (G ↪g H') ∧ H'.Connected ∧
      (∀ k, EndsDiffer H k → EndsDiffer H' k) ∧
      (∀ x, (H'.neighborSet x).ncard = (H.neighborSet (f.symm x)).ncard) := by
  classical
  let g : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let H' := H.comap g.symm
  let f : H ≃g H' := ⟨g, by intro a b; simp [H']⟩
  have deg : ∀ x, (H'.neighborSet x).ncard = (H.neighborSet (f.symm x)).ncard := by
    intro x
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (f.symm.mapNeighborSet x)
  refine ⟨H', f, ⟨f.toEmbedding.comp e⟩, f.connected_iff.1 hc, fun k h u v p hp hlen => ?_, deg⟩
  rw [deg, deg]
  refine h _ _ (p.map f.symm.toHom) (hp.map f.symm.injective) ?_
  rwa [Walk.length_map]

/-- The base graph: `G` with one extra vertex joined to everything. -/
def cone {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b => ∀ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩

def coneEmb {n : ℕ} (G : SimpleGraph (Fin n)) : G ↪g cone G where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective n
  map_rel_iff' := by
    intro a b
    change (cone G).Adj a.castSucc b.castSucc ↔ G.Adj a b
    simp only [cone, fromRel_adj, ne_eq, Fin.castSucc_inj, Fin.val_castSucc, Fin.is_lt,
      Fin.eta, forall_true_left]
    constructor
    · rintro ⟨_, h | h⟩
      exacts [h, h.symm]
    · exact fun h => ⟨h.ne, Or.inl h⟩

lemma cone_connected {n : ℕ} (G : SimpleGraph (Fin n)) : (cone G).Connected := by
  have h : ∀ a, (cone G).Reachable a (Fin.last n) := by
    intro a
    by_cases ha : a = Fin.last n
    · rw [ha]
    · refine Adj.reachable ?_
      simp only [cone, fromRel_adj]
      exact ⟨ha, Or.inl fun _ hb => absurd hb (by simp)⟩
  rw [connected_iff]
  exact ⟨fun a b => (h a).trans (h b).symm, ⟨0⟩⟩

lemma cone_top (n : ℕ) : cone (⊤ : SimpleGraph (Fin n)) = ⊤ := by
  ext a b
  simp only [cone, fromRel_adj, top_adj, ne_eq, Fin.mk.injEq]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, Or.inl fun _ _ => fun e => h (Fin.ext e)⟩

/-- **The written simultaneous theorem.** For `t ≥ 2`, every finite graph is an induced
subgraph of one finite graph which is `L`-path irregular for every `L ≥ 1` in `S_t`. -/
theorem host_for_St (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), Nonempty (G ↪g H) ∧ H.Connected ∧
      ∀ L, 1 ≤ L → InS t L → EndsDiffer H L := by
  have hf := fresh_freshOrd t (n + 1) (cone G)
  have := finite_vertex (B := cone G) ht (rule_deg2 ht hf.big)
  obtain ⟨H, _, he, hc, hk, _⟩ := exists_fin ((rootEmb (cone G) _).comp (coneEmb G))
    (host_connected (deg := deg2 t (n + 1) (freshOrd (n + 1))) (cone_connected G))
  exact ⟨_, H, he, hc, fun L hL1 hL => hk L (tree_endsDiffer ht hf hL hL1)⟩

/-- Mission goal `simultaneous_induced_host`. -/
theorem simultaneous_induced_host (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H (2 * t) ∧
      ∀ k : ℕ, Odd k → k ≤ 3 * t - 2 → IsPathIrregular H k := by
  obtain ⟨m, H, he, hc, h⟩ := host_for_St t ht n G
  refine ⟨m, H, he, ⟨by omega, hc, h _ (by omega) (Or.inl rfl)⟩, fun k hk hle => ?_⟩
  have := hk.pos
  exact ⟨this, hc, h _ this (Or.inr ⟨hk, hle⟩)⟩

/-- Connected inputs can be used as the base graph: the embedding then preserves distances,
paths between input vertices stay in the input, every added edge is a bridge, and the excess of
edges over vertices is unchanged. -/
theorem connected_host (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G ↪g H), H.Connected ∧
      (∀ L, 1 ≤ L → InS t L → EndsDiffer H L) ∧
      (∀ i j, H.dist (f i) (f j) = G.dist i j) ∧
      (∀ (i j : Fin n) (p : H.Walk (f i) (f j)), p.IsPath → ∀ z ∈ p.support, z ∈ Set.range f) ∧
      (∀ a b, H.Adj a b → (a ∉ Set.range f ∨ b ∉ Set.range f) → H.IsBridge s(a, b)) ∧
      H.edgeSet.ncard + n = G.edgeSet.ncard + m := by
  have hf := fresh_freshOrd t n G
  have := finite_vertex (B := G) ht (rule_deg2 ht hf.big)
  set deg := deg2 t n (freshOrd n) with hdeg
  let V := Vertex G deg
  let g : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let H := (host G deg).comap g.symm
  let φ : host G deg ≃g H := ⟨g, by intro a b; simp [H]⟩
  let f : G ↪g H := φ.toEmbedding.comp (rootEmb G deg)
  have hmap : ∀ {a b : Fin (Nat.card V)} (p : H.Walk a b),
      (p.map φ.symm.toHom).support = p.support.map φ.symm := by
    intro a b p
    rw [Walk.support_map]
    rfl
  have hr : ∀ i, φ.symm (f i) = root G deg i := fun i => φ.symm_apply_apply _
  obtain ⟨s1, s2, s3⟩ := host_structure hG deg
  have hdist : ∀ x y, H.dist (φ x) (φ y) = (host G deg).dist x y := by
    intro x y
    have hc := host_connected (deg := deg) hG
    apply le_antisymm
    · obtain ⟨q, hq⟩ := (hc.preconnected x y).exists_walk_length_eq_dist
      have := dist_le (q.map φ.toHom)
      rwa [Walk.length_map, hq] at this
    · have hr' : H.Reachable (φ x) (φ y) := (hc.preconnected x y).map φ.toHom
      obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
      have := dist_le ((q.map φ.symm.toHom).copy (φ.symm_apply_apply x) (φ.symm_apply_apply y))
      rwa [Walk.length_copy, Walk.length_map, hq] at this
  refine ⟨_, H, f, φ.connected_iff.1 (host_connected hG), ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL1 hL u v p hp hlen
    have dg : ∀ x, (H.neighborSet x).ncard = ((host G deg).neighborSet (φ.symm x)).ncard := by
      intro x
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (φ.symm.mapNeighborSet x)
    rw [dg, dg]
    refine tree_endsDiffer ht hf hL hL1 _ _ (p.map φ.symm.toHom) (hp.map φ.symm.injective) ?_
    rwa [Walk.length_map]
  · intro i j
    exact (hdist _ _).trans (s2 i j)
  · intro i j p hp z hz
    have hq : ((p.map φ.symm.toHom).copy (hr i) (hr j)).IsPath := by
      rw [Walk.isPath_copy]
      exact hp.map φ.symm.injective
    have := s1 i j _ hq (φ.symm z) (by
      rw [Walk.support_copy, hmap]
      exact List.mem_map_of_mem hz)
    refine ⟨(φ.symm z).1.1, ?_⟩
    have e : root G deg (φ.symm z).1.1 = φ.symm z := Subtype.ext (Prod.ext rfl this.symm)
    change φ (root G deg _) = z
    rw [e, φ.apply_symm_apply]
  · intro a b hab hout
    have hab' : (host G deg).Adj (φ.symm a) (φ.symm b) := φ.symm.map_adj_iff.2 hab
    have hbr : (host G deg).IsBridge s(φ.symm a, φ.symm b) := by
      have hroot : ∀ z : Fin (Nat.card V), (φ.symm z).1.2 = [] → z ∈ Set.range f := by
        intro z hz
        refine ⟨(φ.symm z).1.1, ?_⟩
        have e : root G deg (φ.symm z).1.1 = φ.symm z := Subtype.ext (Prod.ext rfl hz.symm)
        change φ (root G deg _) = z
        rw [e, φ.apply_symm_apply]
      have hchild : ∀ x y : V, (∃ c, x.1.2 = c :: y.1.2) → x.1.1 = y.1.1 →
          (host G deg).IsBridge s(x, y) := by
        rintro ⟨⟨i, l⟩, hx⟩ ⟨⟨j, m⟩, hy⟩ ⟨c, h⟩ e
        dsimp only at h e
        subst h e
        exact s3 i c m hx
      rcases hab' with ⟨h1, h2, _⟩ | ⟨h1, ⟨c, h⟩ | ⟨c, h⟩⟩
      · exact (hout.elim (fun h => h (hroot a h1)) fun h => h (hroot b h2)).elim
      · rw [Sym2.eq_swap]
        exact hchild _ _ ⟨c, h⟩ h1.symm
      · exact hchild _ _ ⟨c, h⟩ h1
    rw [isBridge_iff] at hbr ⊢
    intro h
    apply hbr
    let ψ : H.deleteEdges {s(a, b)} →g (host G deg).deleteEdges {s(φ.symm a, φ.symm b)} :=
      { toFun := φ.symm
        map_rel' := by
          intro x y hxy
          rw [deleteEdges_adj] at hxy ⊢
          refine ⟨φ.symm.map_adj_iff.2 hxy.1, fun e => hxy.2 ?_⟩
          rw [Set.mem_singleton_iff] at e ⊢
          apply Sym2.map.injective φ.symm.injective
          rwa [Sym2.map_mk, Sym2.map_mk] }
    exact h.map ψ
  · have hE : H.edgeSet.ncard = (host G deg).edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr φ.mapEdgeSet.symm
    rw [hE]
    exact card_edgeSet_host G deg

/-! ### Which lengths does the tree construction guarantee? -/

/-- A path of each length `k ≥ 1` in a complete graph, given `k + 1` distinct vertices. -/
lemma top_path {V : Type*} (k : ℕ) (f : ℕ → V) (hf : Set.InjOn f (Set.Iic k)) :
    ∃ p : (⊤ : SimpleGraph V).Walk (f 0) (f k), p.IsPath ∧ p.length = k ∧
      ∀ z ∈ p.support, ∃ a ≤ k, z = f a := by
  induction k generalizing f with
  | zero => exact ⟨.nil, by simp, rfl, fun z hz => ⟨0, le_rfl, by simpa using hz⟩⟩
  | succ k ih =>
    have hf' : Set.InjOn (fun a => f (a + 1)) (Set.Iic k) := by
      intro a ha b hb h
      have := hf (x₁ := a + 1) (by simp at ha ⊢; omega) (x₂ := b + 1) (by simp at hb ⊢; omega) h
      omega
    obtain ⟨p, hp, hl, hs⟩ := ih (fun a => f (a + 1)) hf'
    have h01 : f 0 ≠ f (0 + 1) := fun h => by
      have := hf (x₁ := 0) (by simp) (x₂ := 1) (by simp) h
      omega
    refine ⟨.cons (show (⊤ : SimpleGraph V).Adj (f 0) (f (0 + 1)) from h01) p, ?_, by simp [hl], ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hp, fun h => ?_⟩
      obtain ⟨a, ha, e⟩ := hs _ h
      have := hf (x₁ := 0) (by simp) (x₂ := a + 1) (by simp; omega) e
      omega
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨a, ha, e⟩ := hs z hz
        exact ⟨a + 1, by omega, e⟩

/-- Extend a path which starts at a root down into that root's tree. -/
lemma extend_down {N : ℕ} {B : SimpleGraph (Fin N)} {deg : Fin N → List ℕ → ℕ} (i : Fin N)
    {w : Vertex B deg} (p : (host B deg).Walk (root B deg i) w) (hp : p.IsPath)
    (hw : ∀ z ∈ p.support, z.1.1 = i → z.1.2 = []) :
    ∀ (a : List ℕ) (h : Valid B deg i a), ∃ q : (host B deg).Walk ⟨(i, a), h⟩ w, q.IsPath ∧
      q.length = a.length + p.length ∧
      ∀ z ∈ q.support, z ∈ p.support ∨ (z.1.1 = i ∧ z.1.2 <:+ a) := by
  intro a
  induction a with
  | nil => exact fun _ => ⟨p, hp, (Nat.zero_add _).symm, fun z hz => Or.inl hz⟩
  | cons c a ih =>
    intro h
    obtain ⟨q, hq, hl, hs⟩ := ih h.1
    refine ⟨.cons (adj_child h) q, ?_, by simp [hl]; omega, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hq, fun hc => ?_⟩
      rcases hs _ hc with h' | ⟨_, h'⟩
      · simpa using hw _ h' rfl
      · have := h'.length_le
        simp at this
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨rfl, List.suffix_refl _⟩
      · exact (hs z hz).imp_right fun h => ⟨h.1, h.2.trans (List.suffix_cons _ _)⟩

/-- Addresses with entries `0` or `1` exist down to any depth at which the vertices passed
through have at least two children. -/
lemma valid_append {N : ℕ} {B : SimpleGraph (Fin N)} {deg : Fin N → List ℕ → ℕ} {i : Fin N}
    {b : List ℕ} (hb : Valid B deg i b) :
    ∀ a : List ℕ, (∀ c ∈ a, c < 2) →
      (∀ m : List ℕ, m.length < a.length → 2 ≤ nch B deg i (m ++ b)) → Valid B deg i (a ++ b) := by
  intro a
  induction a with
  | nil => exact fun _ _ => hb
  | cons c a ih =>
    intro hc hn
    refine ⟨ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
      (fun m _ => hn m (by simp; omega)), ?_⟩
    have h1 := hc c (List.mem_cons_self ..)
    have h2 := hn a (by simp)
    change c < nch B deg i (a ++ b)
    omega

/-- Two different branches: the longest common suffix is the part below the split. -/
lemma split_length {α β s r : List ℕ} {c d : ℕ} (hcd : c ≠ d)
    (h1 : r <:+ α ++ c :: s) (h2 : r <:+ β ++ d :: s)
    (hmax : ∀ u, u <:+ α ++ c :: s → u <:+ β ++ d :: s → u <:+ r) : r.length = s.length := by
  have hs : s <:+ r := hmax s ((List.suffix_cons _ _).trans (List.suffix_append _ _))
    ((List.suffix_cons _ _).trans (List.suffix_append _ _))
  refine le_antisymm ?_ hs.length_le
  by_contra hlt
  have a1 : c :: s <:+ r :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) h1 (by simp; omega)
  have a2 : d :: s <:+ r :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) h2 (by simp; omega)
  have := (List.suffix_of_suffix_length_le a1 a2 (by simp)).eq_of_length (by simp)
  exact hcd (List.cons.inj this).1

/-- Written Section 5: for every length `L ≥ 1` outside `S_t`, the construction over a large
enough clique has two different leaves joined by a path of length `L`. -/
theorem clique_leaves (t : ℕ) (ht : 2 ≤ t) (L : ℕ) (hL1 : 1 ≤ L) (hL : ¬ InS t L) (N : ℕ)
    (hN : L + 2 ≤ N) (ord : Fin N → List ℕ → ℕ) (hbig : ∀ i l, 2 * N < ord i l) :
    ∃ (x y : Vertex (⊤ : SimpleGraph (Fin N)) (deg2 t N ord))
      (p : (host ⊤ (deg2 t N ord)).Walk x y), p.IsPath ∧ p.length = L ∧ x ≠ y ∧
      ((host ⊤ (deg2 t N ord)).neighborSet x).ncard = 1 ∧
      ((host ⊤ (deg2 t N ord)).neighborSet y).ncard = 1 := by
  have hR := rule_deg2 ht hbig
  set deg := deg2 t N ord with hdeg
  have hN2 : 2 ≤ N := by omega
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hroot : ∀ i : Fin N, 2 ≤ nch (⊤ : SimpleGraph (Fin N)) deg i [] := by
    intro i
    have hb : ((⊤ : SimpleGraph (Fin N)).neighborSet i).ncard = N - 1 := by
      have : (⊤ : SimpleGraph (Fin N)).neighborSet i = {i}ᶜ := by
        ext j; simp [eq_comm]
      rw [this, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    rw [nch, ite_eq_left rfl, hR.root, hb]
    omega
  have hord : ∀ (i : Fin N) (l : List ℕ), l ≠ [] → ¬ t ∣ l.length + 1 →
      2 ≤ nch (⊤ : SimpleGraph (Fin N)) deg i l := by
    intro i l h0 h
    have := hbig i l
    rw [nch, ite_eq_right h0, hdeg, deg2, ite_eq_right h0, ite_eq_right h]
    omega
  -- depths below `t - 1`
  have hlow : ∀ (i : Fin N) (a : List ℕ), a.length ≤ t - 1 → (∀ c ∈ a, c < 2) →
      Valid (⊤ : SimpleGraph (Fin N)) deg i a := by
    intro i a ha hc
    have := valid_append (B := ⊤) (deg := deg) (i := i) (b := []) trivial a hc (fun m hm => by
      rw [List.append_nil]
      by_cases h0 : m = []
      · subst h0; exact hroot i
      · refine hord i m h0 fun h => ?_
        have := Nat.le_of_dvd (by omega) h
        omega)
    simpa using this
  have leaf : ∀ x : Vertex (⊤ : SimpleGraph (Fin N)) deg, t ∣ x.1.2.length + 1 →
      rk x.1.1 (x.1.2.drop (t - 1)) = 1 → ((host ⊤ deg).neighborSet x).ncard = 1 := by
    intro x h1 h2
    rw [ncard_neighborSet ht hR, hR.special _ _ h1, h2]
  have hZ : ∀ c ∈ List.replicate (t - 1) 0, c < 2 := fun c hc => by
    rw [List.eq_of_mem_replicate hc]; omega
  have leaf0 : ∀ (a : List ℕ) (h : Valid (⊤ : SimpleGraph (Fin N)) deg i0 a), a.length = t - 1 →
      ((host ⊤ deg).neighborSet ⟨(i0, a), h⟩).ncard = 1 := by
    intro a h ha
    refine leaf _ ?_ ?_
    · change t ∣ a.length + 1
      rw [ha, show t - 1 + 1 = t by omega]
    · change rk i0 (a.drop (t - 1)) = 1
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  -- the second tree, below depth `t`
  have deep : ∀ s : List ℕ, s.length = t - 1 → (∀ c ∈ s, c < 2) →
      ∀ m : List ℕ, m.length = t - 1 → (∀ c ∈ m, c < 2) →
      ∃ h : Valid (⊤ : SimpleGraph (Fin N)) deg i1 (m ++ 0 :: s),
        ((host ⊤ deg).neighborSet ⟨(i1, m ++ 0 :: s), h⟩).ncard = 1 := by
    intro s hs hs2 m hm hm2
    have h0 : Valid (⊤ : SimpleGraph (Fin N)) deg i1 (0 :: s) := by
      refine ⟨hlow i1 s hs.le hs2, ?_⟩
      have h1 : t ∣ s.length + 1 := by rw [hs, show t - 1 + 1 = t by omega]
      have hne : s ≠ [] := by
        intro h; rw [h, List.length_nil] at hs; omega
      rw [nch, ite_eq_right hne, hR.special _ _ h1, List.drop_eq_nil_of_le (by omega)]
      simp [rk, i1]
    have h : Valid (⊤ : SimpleGraph (Fin N)) deg i1 (m ++ 0 :: s) := by
      refine valid_append h0 m hm2 (fun u hu => hord i1 _ (by simp) fun hd => ?_)
      simp only [List.length_append, List.length_cons, hs] at hd
      have : t ∣ u.length + 1 := by
        rw [show u.length + (t - 1 + 1) + 1 = u.length + 1 + t by omega] at hd
        exact (Nat.dvd_add_left dvd_rfl).1 hd
      have := Nat.le_of_dvd (by omega) this
      omega
    refine ⟨h, leaf _ ?_ ?_⟩
    · change t ∣ (m ++ 0 :: s).length + 1
      rw [List.length_append, List.length_cons, hs, hm,
        show t - 1 + (t - 1 + 1) + 1 = t + t by omega]
      exact Nat.dvd_add dvd_rfl dvd_rfl
    · change rk i1 ((m ++ 0 :: s).drop (t - 1)) = 1
      rw [List.drop_left' hm]
      rfl
  have hcon : (host (⊤ : SimpleGraph (Fin N)) deg).Connected :=
    host_connected ((connected_iff _).2 ⟨preconnected_top, ⟨i0⟩⟩)
  have cases : (∃ s, 1 ≤ s ∧ s < t ∧ L = 2 * s) ∨ (∃ a, a + 2 ≤ t ∧ L = 2 * (2 * t - 1 - a)) ∨
      3 * t - 1 ≤ L := by
    unfold InS at hL
    push Not at hL
    rcases Nat.even_or_odd L with ⟨k, hk⟩ | ho
    · rcases lt_trichotomy k t with h | h | h
      · exact Or.inl ⟨k, by omega, h, by omega⟩
      · omega
      · by_cases h2 : k ≤ 2 * t - 1
        · exact Or.inr (Or.inl ⟨2 * t - 1 - k, by omega, by omega⟩)
        · omega
    · have := hL.2 ho
      omega
  rcases cases with ⟨s, hs1, hs2, hLs⟩ | ⟨a, ha, hLa⟩ | hbig3
  · have br : ∀ e, e < 2 →
        (List.replicate (s - 1) 0 ++ e :: List.replicate (t - 1 - s) 0).length = t - 1 ∧
        ∀ c ∈ List.replicate (s - 1) 0 ++ e :: List.replicate (t - 1 - s) 0, c < 2 := by
      intro e he
      refine ⟨by simp; omega, fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hc
      omega
    have v0 := hlow i0 _ (br 0 (by omega)).1.le (br 0 (by omega)).2
    have v1 := hlow i0 _ (br 1 (by omega)).1.le (br 1 (by omega)).2
    obtain ⟨p, hp⟩ := (hcon.preconnected ⟨(i0, _), v0⟩ ⟨(i0, _), v1⟩).exists_isPath
    obtain ⟨r, h1, h2, h3, h4⟩ := tree_path _ ⟨(i0, _), v0⟩ ⟨(i0, _), v1⟩ rfl rfl p hp
    have hr := split_length (by omega : (0 : ℕ) ≠ 1) h1 h2 h3
    dsimp only at h4
    rw [(br 0 (by omega)).1, (br 1 (by omega)).1, hr, List.length_replicate] at h4
    refine ⟨_, _, p, hp, by omega, ?_, leaf0 _ v0 (br 0 (by omega)).1,
      leaf0 _ v1 (br 1 (by omega)).1⟩
    intro h
    have := congrArg (fun z => z.1.2) h
    simp at this
  · have br : ∀ e, e < 2 →
        (List.replicate (t - 2 - a) 0 ++ e :: List.replicate a 0).length = t - 1 ∧
        ∀ c ∈ List.replicate (t - 2 - a) 0 ++ e :: List.replicate a 0, c < 2 := by
      intro e he
      refine ⟨by simp; omega, fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hc
      omega
    obtain ⟨v0, l0⟩ := deep _ (br 0 (by omega)).1 (br 0 (by omega)).2 _ List.length_replicate hZ
    obtain ⟨v1, l1⟩ := deep _ (br 1 (by omega)).1 (br 1 (by omega)).2 _ List.length_replicate hZ
    obtain ⟨p, hp⟩ := (hcon.preconnected ⟨(i1, _), v0⟩ ⟨(i1, _), v1⟩).exists_isPath
    obtain ⟨r, h1, h2, h3, h4⟩ := tree_path _ ⟨(i1, _), v0⟩ ⟨(i1, _), v1⟩ rfl rfl p hp
    have e : ∀ e : ℕ, List.replicate (t - 1) 0 ++
          0 :: (List.replicate (t - 2 - a) 0 ++ e :: List.replicate a 0)
        = (List.replicate (t - 1) 0 ++ 0 :: List.replicate (t - 2 - a) 0) ++
          e :: List.replicate a 0 := by
      intro e; simp
    dsimp only at h1 h2 h3
    rw [e 0] at h1 h3
    rw [e 1] at h2 h3
    have hr := split_length (by omega : (0 : ℕ) ≠ 1) h1 h2 h3
    dsimp only at h4
    rw [hr, List.length_append, List.length_append, List.length_cons, List.length_cons,
      (br 0 (by omega)).1, (br 1 (by omega)).1, List.length_replicate,
      List.length_replicate] at h4
    refine ⟨_, _, p, hp, by omega, ?_, l0, l1⟩
    intro h
    have := congrArg (fun z => z.1.2) h
    simp at this
  · -- one leaf in each of the first two trees, joined through a long base path
    let k := L - (3 * t - 2)
    have hk : k + 1 ≤ N := by omega
    have hk1 : 1 ≤ k := by omega
    let f : ℕ → Fin N := fun m =>
      if m = 0 then i0 else if m = k then i1 else
        if h : m + 1 < N then ⟨m + 1, h⟩ else i0
    have hf : Set.InjOn f (Set.Iic k) := by
      intro a ha b hb h
      simp only [Set.mem_Iic] at ha hb
      have key : ∀ m ≤ k, (f m).val = if m = 0 then 0 else if m = k then 1 else m + 1 := by
        intro m hm
        simp only [f]
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · rfl
        · omega
      have := congrArg Fin.val h
      rw [key a ha, key b hb] at this
      split_ifs at this <;> omega
    obtain ⟨q, hq, hql, _⟩ := top_path k f hf
    have f0 : f 0 = i0 := by simp [f]
    have fk : f k = i1 := by
      have : k ≠ 0 := by omega
      simp [f, this]
    let q' : (⊤ : SimpleGraph (Fin N)).Walk i1 i0 := (q.copy f0 fk).reverse
    have hq' : q'.IsPath := by simpa [q'] using hq
    let m : (host (⊤ : SimpleGraph (Fin N)) deg).Walk (root ⊤ deg i1) (root ⊤ deg i0) :=
      q'.map (rootEmb ⊤ deg).toHom
    have hm : m.IsPath := hq'.map (rootEmb ⊤ deg).injective
    have hmr : ∀ z ∈ m.support, z.1.2 = [] := by
      intro z hz
      change z ∈ (Walk.map (rootEmb ⊤ deg).toHom q').support at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨j, _, e⟩ := hz
      rw [← e]
      rfl
    have hml : m.length = k := (Walk.length_map _ _).trans (by simp [q', hql])
    have br : ∀ c ∈ List.replicate (t - 1) 0, c < 2 := hZ
    obtain ⟨vy, ly⟩ := deep _ List.length_replicate br _ List.length_replicate br
    have vx := hlow i0 (List.replicate (t - 1) 0) (by simp) br
    obtain ⟨p1, hp1, hl1, hs1⟩ := extend_down i1 m hm (fun z hz _ => hmr z hz) _ vy
    have hrev : ∀ z ∈ p1.reverse.support, z.1.1 = i0 → z.1.2 = [] := by
      intro z hz hz0
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases hs1 z hz with h | ⟨h, _⟩
      · exact hmr z h
      · rw [hz0] at h
        exact absurd (congrArg Fin.val h) (by simp [i0, i1])
    obtain ⟨p2, hp2, hl2, _⟩ := extend_down i0 p1.reverse hp1.reverse hrev _ vx
    refine ⟨_, _, p2, hp2, ?_, ?_, leaf0 _ vx List.length_replicate, ly⟩
    · rw [hl2, Walk.length_reverse, hl1, hml]
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    · intro h
      have := congrArg (fun z => z.1.1.val) h
      simp [i0, i1] at this

/-- Written Section 5: the lengths guaranteed by the construction over all inputs and all
admissible choices of fresh degrees are exactly those in `S_t`. -/
theorem guaranteed_lengths (t : ℕ) (ht : 2 ≤ t) (L : ℕ) (hL1 : 1 ≤ L) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ord : Fin (n + 1) → List ℕ → ℕ),
      Fresh t (n + 1) (cone G) ord → EndsDiffer (host (cone G) (deg2 t (n + 1) ord)) L) ↔
    InS t L := by
  constructor
  · intro h
    by_contra hL
    have h1 := h (L + 1) ⊤ (freshOrd _) (fresh_freshOrd _ _ _)
    rw [cone_top] at h1
    obtain ⟨x, y, p, hp, hl, _, dx, dy⟩ := clique_leaves t ht L hL1 hL (L + 1 + 1) le_rfl
      (freshOrd _) (fun i l => by unfold freshOrd; omega)
    exact h1 x y p hp hl (dx.trans dy.symm)
  · exact fun hL n G ord hf => tree_endsDiffer ht hf hL hL1

/-! ### A bound on the order (written Section 6) -/

/-- The list of length `s` which agrees with `w` at its top and is padded with zeros. -/
def pad (w : List ℕ) (s : ℕ) : List ℕ :=
  List.replicate (s - w.length) 0 ++ w.drop (w.length - s)

lemma length_pad (w : List ℕ) (s : ℕ) : (pad w s).length = s := by
  simp [pad]; omega

/-- The degrees of written Section 6. At depth `0 < s < t` off the special level the degree is
`(s + 1) N + i + 1`. At an ordinary depth `r ≥ t` below `w` (depth `r - t`), the child `c` of
`w` receives the `c`-th smallest integer above `tN` which is not the degree at one of the
depths `max 0 (r - 2t), …, r - 1` on a path through `w`. -/
noncomputable def deg6 (t N : ℕ) (i : Fin N) (l : List ℕ) : ℕ :=
  if _h0 : l = [] then N + i.val + 1
  else if t ∣ l.length + 1 then rk i (l.drop (t - 1))
  else if l.length < t then (l.length + 1) * N + i.val + 1
  else Nat.nth (fun m => t * N < m ∧ m ∉ (Finset.range (min l.length (2 * t))).image
      fun k => deg6 t N i (pad (l.drop t) (l.length - 1 - k)))
    ((l.drop (t - 1)).headD 0)
termination_by l.length
decreasing_by
  rw [length_pad]
  have := List.length_pos_of_ne_nil _h0
  omega

/-- The degrees excluded at the vertex `(i, l)`. -/
noncomputable def excl (t N : ℕ) (i : Fin N) (l : List ℕ) : Finset ℕ :=
  (Finset.range (min l.length (2 * t))).image
    fun k => deg6 t N i (pad (l.drop t) (l.length - 1 - k))

lemma deg6_high {t N : ℕ} {i : Fin N} {l : List ℕ} (h0 : l ≠ []) (h1 : ¬ t ∣ l.length + 1)
    (h2 : t ≤ l.length) :
    deg6 t N i l = Nat.nth (fun m => t * N < m ∧ m ∉ excl t N i l)
      ((l.drop (t - 1)).headD 0) := by
  rw [deg6, dite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega)]
  rfl

lemma deg6_low {t N : ℕ} {i : Fin N} {l : List ℕ} (h1 : ¬ t ∣ l.length + 1)
    (h2 : l.length < t) : deg6 t N i l = (l.length + 1) * N + i.val + 1 := by
  rw [deg6]
  split_ifs with h0
  · subst h0; simp
  · rfl

lemma infinite_free (b : ℕ) (E : Finset ℕ) : {m | b < m ∧ m ∉ E}.Infinite :=
  (Set.Ioi_infinite b).sdiff E.finite_toSet

lemma nth_free_le (b : ℕ) (E : Finset ℕ) (c : ℕ) :
    Nat.nth (fun m => b < m ∧ m ∉ E) c ≤ b + E.card + c + 1 := by
  classical
  have : c < Nat.count (fun m => b < m ∧ m ∉ E) (b + E.card + c + 2) := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : Finset.Ico (b + 1) (b + E.card + c + 2) \ E ⊆
        (Finset.range (b + E.card + c + 2)).filter fun m => b < m ∧ m ∉ E := by
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hm.1.2, by omega, hm.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.le_card_sdiff E (Finset.Ico (b + 1) (b + E.card + c + 2))
    rw [Nat.card_Ico] at h2
    omega
  have := Nat.nth_lt_of_lt_count this
  omega

lemma rule_deg6 {t N : ℕ} (ht : 2 ≤ t) : Rule t N (deg6 t N) where
  root i := by rw [deg6, dite_eq_left rfl]
  special i l h := by
    have : l ≠ [] := by rintro rfl; exact not_dvd_one' ht h
    rw [deg6, dite_eq_right this, ite_eq_left h]
  pos i l := by
    by_cases h1 : t ∣ l.length + 1
    · have : l ≠ [] := by rintro rfl; exact not_dvd_one' ht h1
      rw [deg6, dite_eq_right this, ite_eq_left h1]
      cases l.drop (t - 1) <;> simp [rk]
    by_cases h2 : l.length < t
    · rw [deg6_low h1 h2]; omega
    have h0 : l ≠ [] := by rintro rfl; simp at h2; omega
    rw [deg6_high h0 h1 (by omega)]
    have := (Nat.nth_mem_of_infinite (infinite_free (t * N) (excl t N i l))
      ((l.drop (t - 1)).headD 0)).1
    omega

/-- A degree depends only on the depth and on the ancestor `t - 1` levels up. -/
lemma deg6_congr {t N : ℕ} (ht : 2 ≤ t) {i : Fin N} {x y : List ℕ} (hl : x.length = y.length)
    (h : x.drop (t - 1) = y.drop (t - 1)) : deg6 t N i x = deg6 t N i y := by
  have htail : x.drop t = y.drop t := by
    have := congrArg (List.drop 1) h
    rwa [List.drop_drop, List.drop_drop, show t - 1 + 1 = t by omega] at this
  by_cases h0 : x = []
  · subst h0
    rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at hl
    rw [hl]
  have h0' : y ≠ [] := by
    rintro rfl
    exact h0 (List.length_eq_zero_iff.1 hl)
  by_cases h1 : t ∣ x.length + 1
  · rw [(rule_deg6 ht).special i x h1, (rule_deg6 ht).special i y (hl ▸ h1), h]
  by_cases h2 : x.length < t
  · rw [deg6_low h1 h2, deg6_low (hl ▸ h1) (hl ▸ h2), hl]
  have he : excl t N i x = excl t N i y := by unfold excl; rw [htail, hl]
  rw [deg6_high h0 h1 (by omega), deg6_high h0' (hl ▸ h1) (by omega), he, h]

/-- Special vertices have degree at most `N`. -/
lemma special_le {t N : ℕ} (ht : 2 ≤ t) {B : SimpleGraph (Fin N)} {deg : Fin N → List ℕ → ℕ}
    (hR : Rule t N deg) (x : Vertex B deg) (h : t ∣ x.1.2.length + 1) :
    deg x.1.1 x.1.2 ≤ N := by
  have hle : t ≤ x.1.2.length + 1 := Nat.le_of_dvd (by omega) h
  have := rk_add_le ht hR (valid_suffix x.2 (List.drop_suffix (t - 1) _))
    (by rw [List.length_drop, show x.1.2.length - (t - 1) = x.1.2.length + 1 - t by omega]
        exact Nat.dvd_sub h dvd_rfl)
  rw [hR.special _ _ h]
  exact (Nat.le_add_right _ _).trans this

/-- Degrees off the special levels and above depth `t` are at most `tN`. -/
lemma low_le {t N : ℕ} {i : Fin N} {l : List ℕ} (h1 : ¬ t ∣ l.length + 1)
    (h2 : l.length < t) : deg6 t N i l ≤ t * N := by
  have h3 : l.length + 1 ≠ t := fun h => h1 (by rw [h])
  have h4 : (l.length + 2) * N ≤ t * N := Nat.mul_le_mul_right N (by omega)
  have h5 : (l.length + 2) * N = (l.length + 1) * N + N := by ring
  have := i.isLt
  rw [deg6_low h1 h2]
  omega

lemma deg6_le_level {t N : ℕ} (ht : 2 ≤ t) {B : SimpleGraph (Fin N)} {i : Fin N} :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → Valid B (deg6 t N) i l →
      deg6 t N i l ≤ t * N + l.length / t * (t * N + 2 * t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    by_cases h1 : t ∣ l.length + 1
    · have h := special_le ht (rule_deg6 ht) ⟨(i, l), hl⟩ h1
      have : N ≤ t * N := Nat.le_mul_of_pos_left N (by omega)
      exact h.trans (this.trans (Nat.le_add_right _ _))
    by_cases h2 : l.length < t
    · exact (low_le h1 h2).trans (Nat.le_add_right _ _)
    have h0 : l ≠ [] := by rintro rfl; simp at h2; omega
    have hlt : t - 1 < l.length := by omega
    have hd : l.drop (t - 1) = l[t - 1] :: l.drop t := by
      rw [List.drop_eq_getElem_cons hlt, show t - 1 + 1 = t by omega]
    have hv := valid_suffix hl (List.drop_suffix (t - 1) l)
    rw [hd] at hv
    have hc : l[t - 1] < deg6 t N i (l.drop t) := by
      have h := hv.2
      unfold nch at h
      split_ifs at h with h'
      · rw [h']; omega
      · omega
    have hw := ih (l.drop t).length (by rw [List.length_drop]; omega) _ rfl hv.1
    have hcard : (excl t N i l).card ≤ 2 * t := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      exact min_le_right _ _
    have hdiv : l.length / t = (l.drop t).length / t + 1 := by
      rw [List.length_drop]
      exact Nat.div_eq_sub_div (by omega) (by omega)
    have hv' := nth_free_le (t * N) (excl t N i l) l[t - 1]
    rw [deg6_high h0 h1 (by omega), hd, List.headD_cons, hdiv, Nat.add_mul, one_mul]
    omega

/-- The degree bound `D = tN + (N - 1)(tN + 2t)`. -/
def bound6 (t N : ℕ) : ℕ := t * N + (N - 1) * (t * N + 2 * t)

lemma deg6_le {t N : ℕ} (ht : 2 ≤ t) {B : SimpleGraph (Fin N)} (x : Vertex B (deg6 t N)) :
    deg6 t N x.1.1 x.1.2 ≤ bound6 t N := by
  refine (deg6_le_level ht _ _ rfl x.2).trans ?_
  have h := depth_lt ht (rule_deg6 ht) x.2
  have : x.1.2.length / t < N := (Nat.div_lt_iff_lt_mul (by omega)).2 h
  unfold bound6
  gcongr
  omega

lemma card_vertex_le {t N : ℕ} (ht : 2 ≤ t) (B : SimpleGraph (Fin N)) :
    Nat.card (Vertex B (deg6 t N)) ≤ N * ∑ j ∈ Finset.range (N * t), bound6 t N ^ j := by
  have hlevel : ∀ (i : Fin N) (j : ℕ), (level B (deg6 t N) i j).card ≤ bound6 t N ^ j := by
    intro i j
    induction j with
    | zero => simp [level]
    | succ j ih =>
      rw [level, pow_succ]
      refine (Finset.card_biUnion_le_card_mul _ _ (bound6 t N) fun l hl => ?_).trans
        (Nat.mul_le_mul_right _ ih)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      have h := deg6_le ht (B := B) ⟨(i, l), (mem_level.1 hl).1⟩
      unfold nch
      split_ifs with h'
      · subst h'; exact (Nat.sub_le _ _).trans h
      · exact (Nat.sub_le _ _).trans h
  let S : Finset (Fin N × List ℕ) := Finset.univ.biUnion fun i =>
    (Finset.range (N * t)).biUnion fun j => (level B (deg6 t N) i j).image (Prod.mk i)
  have hS : ∀ x : Vertex B (deg6 t N), x.1 ∈ S := by
    rintro ⟨⟨i, l⟩, h⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_image]
    exact ⟨i, l.length, depth_lt ht (rule_deg6 ht) h, l, mem_level.2 ⟨h, rfl⟩, rfl⟩
  have h1 : Nat.card (Vertex B (deg6 t N)) ≤ S.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun x => (⟨x.1, hS x⟩ : S))
      fun a b h => Subtype.ext (congrArg (fun z : S => z.1) h)
  have h2 : S.card ≤ ∑ _i : Fin N, ∑ j ∈ Finset.range (N * t), bound6 t N ^ j := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    exact Finset.card_image_le.trans (hlevel i j)
  simpa using h1.trans h2

/-- The host of Section 6 has no equal degree ends at length `2t` or at odd lengths below. -/
theorem deg6_endsDiffer {t N : ℕ} (ht : 2 ≤ t) (B : SimpleGraph (Fin N)) {L : ℕ}
    (hL : L = 2 * t ∨ (Odd L ∧ L ≤ 2 * t - 1)) : EndsDiffer (host B (deg6 t N)) L := by
  intro u v p hp hlen heq
  have hR : Rule t N (deg6 t N) := rule_deg6 ht
  have hL1 : 1 ≤ L := by
    rcases hL with h | ⟨h, _⟩
    · omega
    · exact h.pos
  have hLt : L ≤ 2 * t := by omega
  have hodd : L ≠ 2 * t → ¬ Even L := fun h =>
    Nat.not_even_iff_odd.2 (hL.resolve_left h).1
  have hne : u ≠ v := by
    rintro rfl
    have := Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 hp)
    omega
  rw [ncard_neighborSet ht hR, ncard_neighborSet ht hR] at heq
  have cls : ∀ x : Vertex B (deg6 t N),
      (t ∣ x.1.2.length + 1 ∧ deg6 t N x.1.1 x.1.2 ≤ N) ∨
      (¬ t ∣ x.1.2.length + 1 ∧ x.1.2.length < t ∧
        deg6 t N x.1.1 x.1.2 = (x.1.2.length + 1) * N + x.1.1.val + 1 ∧
        deg6 t N x.1.1 x.1.2 ≤ t * N) ∨
      (¬ t ∣ x.1.2.length + 1 ∧ t ≤ x.1.2.length ∧ t * N < deg6 t N x.1.1 x.1.2) := by
    intro x
    by_cases h1 : t ∣ x.1.2.length + 1
    · exact Or.inl ⟨h1, special_le ht hR x h1⟩
    by_cases h2 : x.1.2.length < t
    · exact Or.inr (Or.inl ⟨h1, h2, deg6_low h1 h2, low_le h1 h2⟩)
    refine Or.inr (Or.inr ⟨h1, by omega, ?_⟩)
    have h0 : x.1.2 ≠ [] := by intro h; rw [h, List.length_nil] at h2; omega
    rw [deg6_high h0 h1 (by omega)]
    exact (Nat.nth_mem_of_infinite (infinite_free _ _) _).1
  have hNt : N ≤ t * N := Nat.le_mul_of_pos_left N (by omega)
  have hu := u.1.1.isLt
  have hv := v.1.1.isLt
  rcases cls u with ⟨su, lu⟩ | ⟨su, au, du, lu⟩ | ⟨su, au, lu⟩ <;>
    rcases cls v with ⟨sv, lv⟩ | ⟨sv, av, dv, lv⟩ | ⟨sv, av, lv⟩ <;>
    try omega
  · -- both special
    rw [hR.special _ _ su, hR.special _ _ sv] at heq
    have h := special_pair ht hR u v hne su sv heq p hp
    rw [hlen] at h
    exact hodd h.1 (h.2 (by omega))
  · have : N ≤ (v.1.2.length + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
    omega
  · have : N ≤ (u.1.2.length + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
    omega
  · -- both at depth below `t`: same tree and same depth
    rw [du, dv] at heq
    have mono : ∀ a b i j : ℕ, i < N → j < N → a < b →
        (a + 1) * N + i + 1 < (b + 1) * N + j + 1 := by
      intro a b i j hi _ hab
      have h1 : (a + 2) * N ≤ (b + 1) * N := Nat.mul_le_mul_right N (by omega)
      have h2 : (a + 2) * N = (a + 1) * N + N := by ring
      omega
    have hdepth : u.1.2.length = v.1.2.length := by
      rcases lt_trichotomy u.1.2.length v.1.2.length with h | h | h
      · exact absurd heq (mono _ _ _ _ hu hv h).ne
      · exact h
      · exact absurd heq (mono _ _ _ _ hv hu h).ne'
    rw [hdepth] at heq
    have hi : u.1.1 = v.1.1 := Fin.ext (by omega)
    obtain ⟨r, _, _, _, h4⟩ := tree_path _ u v rfl hi p hp
    have h3 : u.1.2.length + 1 ≠ t := fun h => su (by rw [h])
    exact hodd (by omega) ⟨u.1.2.length - r.length, by omega⟩
  · -- both ordinary, at depth at least `t`
    by_cases hi : u.1.1 = v.1.1
    swap
    · have := cross_path _ u v rfl hi p hp
      exact hodd (by omega) (by
        have : L = 2 * t := by omega
        exact this ▸ even_two_mul t)
    have main : ∀ x y : Vertex B (deg6 t N), x ≠ y → x.1.1 = y.1.1 → t ≤ x.1.2.length →
        t ≤ y.1.2.length → ¬ t ∣ x.1.2.length + 1 → ¬ t ∣ y.1.2.length + 1 →
        deg6 t N x.1.1 x.1.2 = deg6 t N y.1.1 y.1.2 → x.1.2.length ≤ y.1.2.length →
        ∀ q : (host B (deg6 t N)).Walk x y, q.IsPath → q.length = L → False := by
      rintro ⟨⟨i, a⟩, hx⟩ ⟨⟨j, b⟩, hy⟩ hxy hij ha hb sa sb hd hle q hq hql
      dsimp only at hij ha hb sa sb hd hle
      subst j
      obtain ⟨r, h1, h2, h3, h4⟩ := tree_path _ ⟨(i, a), hx⟩ ⟨(i, b), hy⟩ rfl rfl q hq
      dsimp only at h1 h2 h3 h4
      have hr1 := h1.length_le
      have ha0 : a ≠ [] := by intro h; rw [h, List.length_nil] at ha; omega
      have hb0 : b ≠ [] := by intro h; rw [h, List.length_nil] at hb; omega
      rcases hle.eq_or_lt with he | hlt
      · have heven : Even L := ⟨a.length - r.length, by omega⟩
        have h2t : L = 2 * t := by
          by_contra h
          exact hodd h heven
        have key : ∀ l : List ℕ, r <:+ l → l.length = a.length →
            ∃ c, l.drop (t - 1) = c :: r ∧ l.drop t = r := by
          intro l hl hll
          have hdr : l.drop t = r := by
            obtain ⟨w, rfl⟩ := hl
            rw [List.length_append] at hll
            exact List.drop_left' (by omega)
          have hlt : t - 1 < l.length := by omega
          refine ⟨l[t - 1], ?_, hdr⟩
          rw [List.drop_eq_getElem_cons hlt, show t - 1 + 1 = t by omega, hdr]
        obtain ⟨c, hc, hc'⟩ := key a h1 rfl
        obtain ⟨d, hd', hd''⟩ := key b h2 he.symm
        have hE : excl t N i a = excl t N i b := by unfold excl; rw [hc', hd'', he]
        rw [deg6_high ha0 sa ha, deg6_high hb0 sb hb, hE, hc, hd', List.headD_cons,
          List.headD_cons] at hd
        obtain rfl : c = d := Nat.nth_injective (infinite_free _ _) hd
        have := (h3 (c :: r) (hc ▸ List.drop_suffix _ _) (hd' ▸ List.drop_suffix _ _)).length_le
        simp at this
      · -- the ancestor of the deeper end at the shallower depth
        set b' := b.drop (b.length - a.length) with hb'
        have lb' : b'.length = a.length := by rw [hb', List.length_drop]; omega
        have s1 : a.drop (t - 1) <:+ r :=
          List.suffix_of_suffix_length_le (List.drop_suffix _ _) h1
            (by rw [List.length_drop]; omega)
        have s2 : a.drop (t - 1) <:+ b' :=
          List.suffix_of_suffix_length_le (s1.trans h2) (List.drop_suffix _ _)
            (by rw [List.length_drop, lb']; omega)
        have s3 : a.drop (t - 1) = b'.drop (t - 1) := by
          refine (List.suffix_iff_eq_drop.1 s2).trans (congrArg (fun k => b'.drop k) ?_)
          rw [lb', List.length_drop]
          omega
        have e1 : deg6 t N i a = deg6 t N i b' := deg6_congr ht lb'.symm s3
        have e2 : deg6 t N i (pad (b.drop t) a.length) = deg6 t N i b' := by
          refine deg6_congr ht (by rw [length_pad, lb']) ?_
          have lw : (b.drop t).length = b.length - t := List.length_drop ..
          unfold pad
          rcases le_or_gt a.length (b.drop t).length with h | h
          · rw [Nat.sub_eq_zero_of_le h, List.replicate_zero, List.nil_append, hb', List.drop_drop,
              List.drop_drop, List.drop_drop]
            congr 1
            omega
          · rw [Nat.sub_eq_zero_of_le h.le, List.drop_zero, List.drop_append,
              List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega), List.nil_append,
              List.length_replicate, hb', List.drop_drop, List.drop_drop]
            congr 1
            omega
        have hmem : deg6 t N i b ∈ excl t N i b := by
          refine Finset.mem_image.2 ⟨b.length - 1 - a.length, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · rw [show b.length - 1 - (b.length - 1 - a.length) = a.length by omega, e2, ← e1, hd]
        have hout : deg6 t N i b ∉ excl t N i b := by
          have h := (Nat.nth_mem_of_infinite (infinite_free (t * N) (excl t N i b))
            ((b.drop (t - 1)).headD 0)).2
          rwa [← deg6_high hb0 sb hb] at h
        exact hout hmem
    rcases le_total u.1.2.length v.1.2.length with h | h
    · exact main u v hne hi au av su sv heq h p hp hlen
    · exact main v u hne.symm hi.symm av au sv su heq.symm h p.reverse hp.reverse
        (by rw [Walk.length_reverse, hlen])

/-- **Written Section 6.** With `N = n + 1` and `D = tN + (N - 1)(tN + 2t)` there is a host for
length `2t` and all shorter odd lengths with maximum degree at most `D` and at most
`N · ∑_{j < Nt} D^j` vertices. -/
theorem bounded_host (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), Nonempty (G ↪g H) ∧ IsPathIrregular H (2 * t) ∧
      (∀ L, Odd L → L ≤ 2 * t - 1 → IsPathIrregular H L) ∧
      (∀ x, (H.neighborSet x).ncard ≤ bound6 t (n + 1)) ∧
      m ≤ (n + 1) * ∑ j ∈ Finset.range ((n + 1) * t), bound6 t (n + 1) ^ j := by
  have := finite_vertex (B := cone G) ht (rule_deg6 (N := n + 1) ht)
  obtain ⟨H, f, he, hc, hk, hdeg⟩ := exists_fin ((rootEmb (cone G) _).comp (coneEmb G))
    (host_connected (deg := deg6 t (n + 1)) (cone_connected G))
  refine ⟨_, H, he, ⟨by omega, hc, hk _ (deg6_endsDiffer ht _ (Or.inl rfl))⟩,
    fun L hL hle => ⟨hL.pos, hc, hk L (deg6_endsDiffer ht _ (Or.inr ⟨hL, hle⟩))⟩,
    fun x => ?_, card_vertex_le ht _⟩
  rw [hdeg, ncard_neighborSet ht (rule_deg6 ht)]
  exact deg6_le ht _

/-- For fixed `t` the order bound of Section 6 is `N ^ O_t(N)`: it is at most
`N ^ ((t + 4) t N)` for `N ≥ 2`. -/
theorem order_bound_le_pow (t N : ℕ) (ht : 2 ≤ t) (hN : 2 ≤ N) :
    N * ∑ j ∈ Finset.range (N * t), bound6 t N ^ j ≤ N ^ ((t + 4) * (N * t)) := by
  set D := bound6 t N with hD
  set k := N * t with hk
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hD1 : t * (M + 1) * (M + 1) ≤ D := by
    rw [hD, bound6, Nat.add_sub_cancel]
    nlinarith
  have hD2 : D ≤ 4 * t * (M + 1) ^ 2 := by
    rw [hD, bound6, Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_left (M * t) hN]
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  have htD : (M + 1) * k ≤ D := by
    refine le_trans (le_of_eq ?_) hD1
    rw [hk]; ring
  have hsum : ∑ j ∈ Finset.range k, D ^ j ≤ k * D ^ (k - 1) := by
    have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
    have := Finset.sum_le_card_nsmul (Finset.range k) (fun j => D ^ j) (D ^ (k - 1))
      (fun j hj => Nat.pow_le_pow_right hD0 (by rw [Finset.mem_range] at hj; omega))
    simpa using this
  have h4 : 4 * t ≤ (M + 1) ^ (t + 2) := by
    have h1 : t ≤ 2 ^ t := (Nat.lt_two_pow_self).le
    calc 4 * t ≤ 2 ^ 2 * 2 ^ t := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (t + 2) := by rw [← pow_add, Nat.add_comm]
      _ ≤ (M + 1) ^ (t + 2) := Nat.pow_le_pow_left hN _
  have hDN : D ≤ (M + 1) ^ (t + 4) := by
    refine hD2.trans ?_
    rw [show t + 4 = t + 2 + 2 by omega, pow_add _ (t + 2)]
    exact Nat.mul_le_mul_right _ h4
  calc (M + 1) * ∑ j ∈ Finset.range k, D ^ j
      ≤ (M + 1) * (k * D ^ (k - 1)) := Nat.mul_le_mul_left _ hsum
    _ = ((M + 1) * k) * D ^ (k - 1) := by ring
    _ ≤ D * D ^ (k - 1) := Nat.mul_le_mul_right _ htD
    _ = D ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    _ ≤ ((M + 1) ^ (t + 4)) ^ k := Nat.pow_le_pow_left hDN _
    _ = (M + 1) ^ ((t + 4) * k) := (pow_mul _ _ _).symm

/-- The guarantee of length `2t + 1` in Section 3 can fail for the degrees of Section 6: over
the cone of `K₂`, two vertices of equal degree are joined by a path of length `2t + 1`. -/
theorem bounded_host_fails (t : ℕ) (ht : 3 ≤ t) :
    InS t (2 * t + 1) ∧
      ¬ EndsDiffer (host (cone (⊤ : SimpleGraph (Fin 2))) (deg6 t 3)) (2 * t + 1) := by
  refine ⟨Or.inr ⟨odd_two_mul_add_one t, by omega⟩, fun hE => ?_⟩
  rw [cone_top] at hE
  have hR : Rule t 3 (deg6 t 3) := rule_deg6 (by omega)
  have hndvd : ∀ l : List ℕ, l.length = t → ¬ t ∣ l.length + 1 := by
    intro l hl h
    rw [hl] at h
    exact not_dvd_one' (by omega) ((Nat.dvd_add_right dvd_rfl).1 h)
  have valid : ∀ i : Fin 3, 1 ≤ i.val → ∀ k ≤ t,
      Valid (⊤ : SimpleGraph (Fin 3)) (deg6 t 3) i (List.replicate k 0) := by
    intro i hi k
    induction k with
    | zero => exact fun _ => trivial
    | succ k ih =>
      intro hk
      refine ⟨ih (by omega), ?_⟩
      unfold nch
      split_ifs with h0
      · have hb : ((⊤ : SimpleGraph (Fin 3)).neighborSet i).ncard ≤ 3 := by
          exact (Set.ncard_le_card _).trans_eq (Nat.card_fin 3)
        have hb' : ((⊤ : SimpleGraph (Fin 3)).neighborSet i).ncard = 2 := by
          have : (⊤ : SimpleGraph (Fin 3)).neighborSet i = {i}ᶜ := by ext j; simp [eq_comm]
          rw [this, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
        rw [hR.root, hb']
        omega
      · have hk0 : k ≠ 0 := by
          rintro rfl
          exact h0 rfl
        by_cases h1 : t ∣ k + 1
        · have : k + 1 = t := by
            have := Nat.le_of_dvd (by omega) h1
            omega
          rw [hR.special _ _ (by rwa [List.length_replicate]),
            List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega)]
          simp only [rk]
          omega
        · rw [deg6_low (by rwa [List.length_replicate]) (by rw [List.length_replicate]; omega),
            List.length_replicate]
          omega
  have deg : ∀ i : Fin 3, deg6 t 3 i (List.replicate t 0) = t * 3 + 1 := by
    intro i
    have h0 : List.replicate t 0 ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hc : ((List.replicate t 0).drop (t - 1)).headD 0 = 0 := by
      rw [List.drop_replicate, show t - (t - 1) = 1 by omega]
      rfl
    rw [deg6_high h0 (hndvd _ List.length_replicate) List.length_replicate.ge, hc, Nat.nth_zero]
    have hfree : t * 3 + 1 ∉ excl t 3 i (List.replicate t 0) := by
      intro h
      obtain ⟨k, hk, e⟩ := Finset.mem_image.1 h
      rw [Finset.mem_range, List.length_replicate] at hk
      rw [List.length_replicate, List.drop_replicate, Nat.sub_self] at e
      have lp : (pad (List.replicate 0 0) (t - 1 - k)).length = t - 1 - k := length_pad _ _
      by_cases h1 : t ∣ t - 1 - k + 1
      · have hk0 : t - 1 - k + 1 = t := by
          have := Nat.le_of_dvd (by omega) h1
          omega
        rw [hR.special _ _ (by rwa [lp]), List.drop_eq_nil_of_le (by rw [lp]; omega)] at e
        simp only [rk] at e
        omega
      · have := low_le (N := 3) (i := i) (l := pad (List.replicate 0 0) (t - 1 - k))
          (by rwa [lp]) (by rw [lp]; omega)
        omega
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, hfree⟩
    · exact le_csInf ⟨t * 3 + 1, by omega, hfree⟩ fun m hm => hm.1
  have v1 := valid 1 le_rfl t le_rfl
  have v2 := valid 2 (by decide) t le_rfl
  obtain ⟨q, hq, hql, hsup⟩ : ∃ q : (host (⊤ : SimpleGraph (Fin 3)) (deg6 t 3)).Walk
      (root ⊤ _ 1) (root ⊤ _ 2), q.IsPath ∧ q.length = 1 ∧ ∀ z ∈ q.support, z.1.2 = [] := by
    have h : (host (⊤ : SimpleGraph (Fin 3)) (deg6 t 3)).Adj (root ⊤ _ 1) (root ⊤ _ 2) :=
      (rootEmb ⊤ (deg6 t 3)).map_adj_iff.2 (show (1 : Fin 3) ≠ 2 by decide)
    refine ⟨.cons h .nil, ?_, rfl, fun z hz => ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.support_nil, List.mem_singleton]
      exact ⟨Walk.IsPath.nil, h.ne⟩
    · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rfl
  obtain ⟨p1, hp1, hl1, hs1⟩ := extend_down 1 q hq (fun z hz _ => hsup z hz) _ v1
  have hrev : ∀ z ∈ p1.reverse.support, z.1.1 = 2 → z.1.2 = [] := by
    intro z hz hz2
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rcases hs1 z hz with h | ⟨h, _⟩
    · exact hsup z h
    · rw [hz2] at h
      exact absurd h (by decide)
  obtain ⟨p2, hp2, hl2, _⟩ := extend_down 2 p1.reverse hp1.reverse hrev _ v2
  refine hE _ _ p2 hp2 ?_ ?_
  · rw [hl2, Walk.length_reverse, hl1, hql, List.length_replicate]
    omega
  · rw [ncard_neighborSet (by omega) hR, ncard_neighborSet (by omega) hR]
    exact (deg 2).trans (deg 1).symm

/-! ### The case of two edges (Alavi, Chartrand, Chung, Erdős, Graham and Oellermann) -/

/-- The two-row graph: columns `Fin n × Bool` and added vertices `Fin (n - 2) × Bool`.
Column indices start at `0`; the last column has no internal edge, and the added vertex
`(k, s)` sees the columns `0, …, k` of row `s`. -/
def twoRow {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph ((Fin n × Bool) ⊕ (Fin (n - 2) × Bool)) where
  Adj x y := match x, y with
    | .inl (i, r), .inl (j, s) =>
      (i = j ∧ r ≠ s ∧ i.val + 1 < n) ∨ (i ≠ j ∧ (r = s ↔ G.Adj i j))
    | .inl (i, r), .inr (k, s) => r = s ∧ i.val ≤ k.val
    | .inr (k, s), .inl (i, r) => r = s ∧ i.val ≤ k.val
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (⟨i, r⟩ | ⟨k, s⟩) (⟨j, r'⟩ | ⟨k', s'⟩) h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm, h1 ▸ h3⟩
      · exact Or.inr ⟨h1.symm, by rw [eq_comm, G.adj_comm]; exact h2⟩
    all_goals exact h⟩
  loopless := ⟨by
    rintro (⟨i, r⟩ | ⟨k, s⟩) h
    · rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ <;> exact h rfl
    · exact h⟩

lemma twoRow_degree_column {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (i : Fin n)
    (r : Bool) : ((twoRow G).neighborSet (.inl (i, r))).ncard = 2 * n - 2 - i.val := by
  classical
  -- one neighbour in each other column
  let col : Fin n → (Fin n × Bool) ⊕ (Fin (n - 2) × Bool) := fun j =>
    .inl (j, if G.Adj i j then r else !r)
  have hcol : ∀ j s, j ≠ i → ((r = s ↔ G.Adj i j) ↔ s = if G.Adj i j then r else !r) := by
    intro j s _
    by_cases h : G.Adj i j <;> cases r <;> cases s <;> simp [h]
  let P : Finset ((Fin n × Bool) ⊕ (Fin (n - 2) × Bool)) :=
    if i.val + 1 < n then {.inl (i, !r)} else ∅
  let A : Finset (Fin (n - 2)) := Finset.univ.filter fun k => i.val ≤ k.val
  have e : (twoRow G).neighborSet (.inl (i, r)) =
      ↑((Finset.univ.erase i).image col ∪ P ∪ A.image fun k => .inr (k, r)) := by
    ext (⟨j, s⟩ | ⟨k, s⟩)
    · have : Sum.inl (j, s) ∈ P ↔ i.val + 1 < n ∧ j = i ∧ s = !r := by
        simp only [P]
        split_ifs with h <;> simp [h]
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, this, reduceCtorEq, and_false,
        exists_false, or_false, col, Sum.inl.injEq, Prod.mk.injEq, mem_neighborSet, twoRow]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · refine Or.inr ⟨h3, h1.symm, ?_⟩
          cases r <;> cases s <;> simp at h2 ⊢
        · exact Or.inl ⟨j, h1.symm, rfl, ((hcol j s h1.symm).1 h2).symm⟩
      · rintro (⟨j', h1, rfl, h2⟩ | ⟨h1, rfl, rfl⟩)
        · exact Or.inr ⟨h1.symm, (hcol j' s h1).2 h2.symm⟩
        · exact Or.inl ⟨rfl, by cases r <;> simp, h1⟩
    · have : Sum.inr (k, s) ∉ P := by
        simp only [P]
        split_ifs <;> simp
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, this,
        or_false, col, reduceCtorEq, and_false, exists_false, false_or, A, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq, mem_neighborSet, twoRow]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨k, h, rfl, rfl⟩
      · rintro ⟨k', h, rfl, rfl⟩
        exact ⟨rfl, h⟩
  have h1 : ((Finset.univ.erase i).image col).card = n - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    intro a b h
    exact (Prod.mk.inj (Sum.inl.inj h)).1
  have h2 : P.card = if i.val + 1 < n then 1 else 0 := by
    simp only [P]
    split_ifs <;> simp
  have h3 : A.card = n - 2 - i.val := by
    have : A.image Fin.val = Finset.Ico i.val (n - 2) := by
      ext m
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨hk, k.isLt⟩
      · exact fun h => ⟨⟨m, h.2⟩, h.1, rfl⟩
    rw [← Finset.card_image_of_injective A Fin.val_injective, this, Nat.card_Ico]
  have d1 : Disjoint ((Finset.univ.erase i).image col) P := by
    rw [Finset.disjoint_left]
    intro x hx hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    simp only [P] at hP
    split_ifs at hP
    · rw [Finset.mem_singleton] at hP
      exact (Finset.mem_erase.1 hj).1 (Prod.mk.inj (Sum.inl.inj hP)).1
    · simp at hP
  have d2 : Disjoint ((Finset.univ.erase i).image col ∪ P) (A.image fun k => .inr (k, r)) := by
    rw [Finset.disjoint_left]
    intro x hx hA
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hA
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨j, _, h⟩ := Finset.mem_image.1 h
      cases h
    · simp only [P] at h
      split_ifs at h <;> simp at h
  rw [e, Set.ncard_coe_finset, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injective A (fun a b h => (Prod.mk.inj (Sum.inr.inj h)).1), h1, h2, h3]
  have := i.isLt
  split_ifs <;> omega

lemma twoRow_degree_added {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin (n - 2)) (s : Bool) :
    ((twoRow G).neighborSet (.inr (k, s))).ncard = k.val + 1 := by
  have hk : k.val + 1 ≤ n := by have := k.isLt; omega
  have e : (twoRow G).neighborSet (.inr (k, s)) =
      Set.range fun j : Fin (k.val + 1) => .inl (Fin.castLE hk j, s) := by
    ext (⟨i, r⟩ | ⟨k', s'⟩)
    · simp only [mem_neighborSet, twoRow, Set.mem_range, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
      · rintro ⟨j, rfl, rfl⟩
        exact ⟨rfl, by have := j.isLt; simp; omega⟩
    · simp [twoRow]
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_fin]
  intro a b h
  exact Fin.castLE_injective hk (Prod.mk.inj (Sum.inl.inj h)).1

/-- **Theorem 1 of Highly Irregular Graphs.** For `n ≥ 2` the two-row graph is a connected
`2`-path irregular graph on `4n - 4` vertices containing `G` as an induced subgraph. -/
theorem two_row_host (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Nonempty (G ↪g twoRow G) ∧ IsPathIrregular (twoRow G) 2 ∧
      Nat.card ((Fin n × Bool) ⊕ (Fin (n - 2) × Bool)) = 4 * n - 4 := by
  refine ⟨⟨⟨⟨fun i => .inl (i, false), fun a b h => (Prod.mk.inj (Sum.inl.inj h)).1⟩, ?_⟩⟩,
    ⟨by omega, ?_, ?_⟩, ?_⟩
  · intro a b
    change (twoRow G).Adj (.inl (a, false)) (.inl (b, false)) ↔ G.Adj a b
    simp only [twoRow, ne_eq, not_true_eq_false, false_and, and_false, false_or, true_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  · let z : Fin n := ⟨0, by omega⟩
    have h01 : (twoRow G).Adj (.inl (z, false)) (.inl (z, true)) :=
      Or.inl ⟨rfl, by simp, by simp [z]; omega⟩
    have h0 : ∀ x, (twoRow G).Reachable x (.inl (z, false)) := by
      rintro (⟨j, s⟩ | ⟨k, s⟩)
      · by_cases hj : j = z
        · subst hj
          cases s
          · exact .refl _
          · exact h01.symm.reachable
        · have : (twoRow G).Adj (.inl (j, s)) (.inl (z, false)) ∨
              (twoRow G).Adj (.inl (j, s)) (.inl (z, true)) := by
            by_cases h : G.Adj j z <;> cases s <;> simp [twoRow, hj, h]
          rcases this with h | h
          · exact h.reachable
          · exact h.reachable.trans h01.symm.reachable
      · have : (twoRow G).Adj (.inr (k, s)) (.inl (z, s)) := ⟨rfl, Nat.zero_le _⟩
        refine this.reachable.trans ?_
        cases s
        · exact .refl _
        · exact h01.symm.reachable
    rw [connected_iff]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm, ⟨.inl (z, false)⟩⟩
  · rw [endsDiffer_two_iff]
    intro w x y hx hy hne heq
    rcases x with ⟨i, r⟩ | ⟨k, s⟩ <;> rcases y with ⟨j, r'⟩ | ⟨k', s'⟩
    · rw [twoRow_degree_column hn, twoRow_degree_column hn] at heq
      obtain rfl : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      have hr : r' = !r := by
        cases r <;> cases r' <;> simp at hne ⊢
      subst hr
      rcases w with ⟨j, u⟩ | ⟨k, u⟩
      · change (twoRow G).Adj (.inl (j, u)) (.inl (i, r)) at hx
        change (twoRow G).Adj (.inl (j, u)) (.inl (i, !r)) at hy
        simp only [twoRow] at hx hy
        rcases hx with ⟨rfl, h2, _⟩ | ⟨h1, h2⟩
        · rcases hy with ⟨_, h3, _⟩ | ⟨h3, _⟩
          · cases u <;> cases r <;> simp at h2 h3
          · exact h3 rfl
        · rcases hy with ⟨h3, _, _⟩ | ⟨_, h3⟩
          · exact h1 h3
          · by_cases h : G.Adj j i <;> cases u <;> cases r <;> simp [h] at h2 h3
      · replace hx : r = u ∧ i.val ≤ k.val := hx
        replace hy : (!r) = u ∧ i.val ≤ k.val := hy
        rw [hx.1] at hy
        cases u <;> simp at hy
    · rw [twoRow_degree_column hn, twoRow_degree_added] at heq
      have := i.isLt; have := k'.isLt; omega
    · rw [twoRow_degree_added, twoRow_degree_column hn] at heq
      have := j.isLt; have := k.isLt; omega
    · rw [twoRow_degree_added, twoRow_degree_added] at heq
      obtain rfl : k = k' := Fin.ext (by omega)
      rcases w with ⟨j, u⟩ | ⟨j, u⟩
      · replace hx : u = s ∧ j.val ≤ k.val := hx
        replace hy : u = s' ∧ j.val ≤ k.val := hy
        exact hne (by rw [← hx.1, ← hy.1])
      · exact hx
  · simp [Nat.card_eq_fintype_card]
    omega

/-- The case `k = 2`, for every order of the input. -/
theorem two_path_induced_host (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), Nonempty (G ↪g H) ∧ IsPathIrregular H 2 ∧
      (2 ≤ n → m = 4 * n - 4) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨⟨e⟩, ⟨_, hc, he⟩, hcard⟩ := two_row_host n hn G
    obtain ⟨H, _, he', hc', hk, _⟩ := exists_fin e hc
    exact ⟨_, H, he', ⟨by omega, hc', hk _ he⟩, fun _ => hcard⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    let e : G ↪g (⊥ : SimpleGraph (Fin 1)) :=
      { toFun := fun _ => 0
        inj' := fun a b _ => Subsingleton.elim a b
        map_rel_iff' := by
          intro a b
          obtain rfl := Subsingleton.elim a b
          simp }
    refine ⟨1, ⊥, ⟨e⟩, ⟨by omega, (connected_iff _).2 ⟨Preconnected.of_subsingleton, ⟨0⟩⟩, ?_⟩,
      fun h => absurd h hn⟩
    intro u v p hp hlen
    cases p with
    | nil => simp at hlen
    | cons h _ => exact h.elim

/-- Mission goal `even_induced_host`: every even length `k ≥ 2` works. -/
theorem even_induced_host (k : ℕ) (hk : 2 ≤ k) (he : Even k) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H k := by
  obtain ⟨t, rfl⟩ := he
  by_cases ht : 2 ≤ t
  · obtain ⟨m, H, h1, h2, _⟩ := simultaneous_induced_host t ht n G
    exact ⟨m, H, h1, by rwa [two_mul] at h2⟩
  · obtain rfl : t = 1 := by omega
    obtain ⟨m, H, h1, h2, _⟩ := two_path_induced_host n G
    exact ⟨m, H, h1, h2⟩

/-- A clique on `k + 1` vertices has a `k`-path with equal end degrees. -/
theorem clique_not_endsDiffer (k : ℕ) : ¬ EndsDiffer (⊤ : SimpleGraph (Fin (k+1))) k := by
  intro h
  obtain ⟨p, hp, hl, _⟩ := top_path k (fun a => (Fin.ofNat (k+1) a)) (by
    intro a ha b hb e
    simp at ha hb
    have := congrArg Fin.val e
    simpa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] using this)
  refine h _ _ p hp hl ?_
  have : ∀ x : Fin (k+1), ((⊤ : SimpleGraph (Fin (k+1))).neighborSet x).ncard = k := by
    intro x
    have e : (⊤ : SimpleGraph (Fin (k+1))).neighborSet x = {x}ᶜ := by ext j; simp [eq_comm]
    rw [e, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]; omega
  rw [this, this]

/-- A finite graph with at most `k` vertices has no `k`-path, so the condition is vacuous. -/
theorem endsDiffer_of_card_le {V : Type*} [Finite V] (H : SimpleGraph V) (k : ℕ)
    (hk : Nat.card V ≤ k) : EndsDiffer H k := by
  intro u v p hp hl
  have := Fintype.ofFinite V
  have := hp.length_lt
  rw [Nat.card_eq_fintype_card] at hk
  omega

/-- The even hosts can be chosen to contain a path of length `k`. -/
theorem even_induced_host_nonvacuous (k : ℕ) (hk : 2 ≤ k) (he : Even k) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), Nonempty (G ↪g H) ∧ IsPathIrregular H k ∧
      ∃ (u v : Fin m) (p : H.Walk u v), p.IsPath ∧ p.length = k := by
  let K : SimpleGraph (Fin (n + (k+1))) := (G ⊕g (⊤ : SimpleGraph (Fin (k+1)))).map finSumFinEquiv.toEmbedding
  let e : (G ⊕g (⊤ : SimpleGraph (Fin (k+1)))) ≃g K := Iso.map finSumFinEquiv _
  obtain ⟨m, H, ⟨f⟩, h⟩ := even_induced_host k hk he _ K
  let g := f.comp e.toEmbedding
  refine ⟨m, H, ⟨g.comp Embedding.sumInl⟩, h, ?_⟩
  obtain ⟨p, hp, hl, _⟩ := top_path k (fun a => (Fin.ofNat (k+1) a)) (by
    intro a ha b hb e
    simp at ha hb
    have := congrArg Fin.val e
    simpa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] using this)
  let q := g.comp Embedding.sumInr
  exact ⟨_, _, p.map q.toHom, hp.map q.injective, by rw [Walk.length_map, hl]⟩

end ErdosIrregularPathHosts
