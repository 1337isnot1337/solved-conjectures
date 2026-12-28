import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Ordinal.Family

/-!
# Beringer's Conjecture B is false

Conjecture B of Beringer (Conjecture 2.8.8 of his 2025 dissertation) says that a digraph is safe
if every subdivision of it is strongly kernel-perfect.  We prove that Zeng's countable acyclic
digraph is dangerous (Zeng, arXiv:2612.14981, Theorem 4.2) although every subdigraph of every
subdivision of it has a kernel.  This refutes the conjecture (`not_conjectureB`).

* `Safe`, `Subdigraph`, `Subdigraph.IsKernel`, `StronglyKernelPerfect`, `subdivide` and
  `IsSubdivision` are the notions in the statement.
* `Subdigraph.exists_isKernel` is Lemma 1 of the written proof, for an arbitrary digraph.
* `exists_isFixedPoint_of_finiteInformation` is the proof of Lemma 2 for gates that learn a finite
  amount from each child fibre, and `exists_isFixedPoint_of_isSignedConjunctive` is Lemma 2.
* `not_safe_zeng` is Zeng's theorem.
* `Safe.stronglyKernelPerfect_of_isSubdivision` is the converse of Conjecture B.
* `IsSubdivision.safe_iff`: a subdivision of a digraph is safe if and only if the digraph is.
-/

namespace BeringerConjectureB

open Set

universe u v w

/-! ## Definitions -/

section Definitions

variable {V : Type u} {W : Type v}

/-- A Boolean network on `G`: each vertex `v` has a Boolean function of the values at its
out-neighbours. -/
abbrev Network (G : Digraph V) : Type u :=
  ∀ v : V, ({w : V // G.Adj v w} → Bool) → Bool

/-- `x` is a fixed point of the network `f`. -/
def IsFixedPoint {G : Digraph V} (f : Network G) (x : V → Bool) : Prop :=
  ∀ v, x v = f v fun w => x w

/-- A digraph is safe if every Boolean network on it has a fixed point.  It is dangerous if it is
not safe. -/
def Safe (G : Digraph V) : Prop :=
  ∀ f : Network G, ∃ x, IsFixedPoint f x

/-- A subdigraph of `G`: any vertices and any arcs of `G` may be removed. -/
structure Subdigraph (G : Digraph V) where
  /-- The remaining vertices. -/
  verts : Set V
  /-- The remaining arcs. -/
  Adj : V → V → Prop
  adj_sub : ∀ {a b}, Adj a b → G.Adj a b
  left_mem : ∀ {a b}, Adj a b → a ∈ verts
  right_mem : ∀ {a b}, Adj a b → b ∈ verts

/-- A kernel of a (sub)digraph `D`: a set of vertices with no arc inside it such that every vertex
of `D` outside it has an arc into it. -/
structure Subdigraph.IsKernel {G : Digraph V} (D : Subdigraph G) (K : Set V) : Prop where
  subset : K ⊆ D.verts
  independent : ∀ a ∈ K, ∀ b ∈ K, ¬ D.Adj a b
  absorbing : ∀ a ∈ D.verts, a ∉ K → ∃ b ∈ K, D.Adj a b

/-- A digraph is strongly kernel-perfect if each of its subdigraphs has a kernel. -/
def StronglyKernelPerfect (G : Digraph V) : Prop :=
  ∀ D : Subdigraph G, ∃ K, D.IsKernel K

/-- The arcs of `G`. -/
abbrev Arc (G : Digraph V) : Type u := {e : V × V // G.Adj e.1 e.2}

/-- The vertices of a subdivision in which the arc `e` receives `n e` internal vertices: the
vertices of `G` and, for each arc separately, its new internal vertices. -/
abbrev SubdivisionVertex (G : Digraph V) (n : Arc G → ℕ) : Type u :=
  V ⊕ (Σ e : Arc G, Fin (n e))

/-- The path `p_0, p_1, …, p_ℓ` that replaces the arc `e`, where `ℓ = n e + 1`.  It starts at the
source of `e`, runs through the `n e` internal vertices in order, and ends at the target of `e`
(this is also the value for indices above `ℓ`, which are not used). -/
def pathVertex (G : Digraph V) (n : Arc G → ℕ) (e : Arc G) : ℕ → SubdivisionVertex G n
  | 0 => Sum.inl e.1.1
  | k + 1 => if h : k < n e then Sum.inr ⟨e, ⟨k, h⟩⟩ else Sum.inl e.1.2

theorem pathVertex_succ (G : Digraph V) (n : Arc G → ℕ) (e : Arc G) (k : ℕ) :
    pathVertex G n e (k + 1) =
      if h : k < n e then Sum.inr ⟨e, ⟨k, h⟩⟩ else Sum.inl e.1.2 := rfl

/-- The subdivision of `G` that replaces each arc `e` by a directed path of length `n e + 1`.  Its
arcs are the arcs `p_k → p_{k+1}`, `k ≤ n e`, of these paths. -/
def subdivide (G : Digraph V) (n : Arc G → ℕ) : Digraph (SubdivisionVertex G n) where
  Adj a b := ∃ e : Arc G, ∃ k ≤ n e, a = pathVertex G n e k ∧ b = pathVertex G n e (k + 1)

/-- `H` is a subdivision of `G`: up to an isomorphism, it replaces each arc of `G` by a directed
path of finite length at least 1, with new and mutually disjoint sets of internal vertices. -/
def IsSubdivision (G : Digraph V) (H : Digraph W) : Prop :=
  ∃ (n : Arc G → ℕ) (φ : W ≃ SubdivisionVertex G n),
    ∀ a b, H.Adj a b ↔ (subdivide G n).Adj (φ a) (φ b)

theorem isSubdivision_subdivide (G : Digraph V) (n : Arc G → ℕ) :
    IsSubdivision G (subdivide G n) :=
  ⟨n, Equiv.refl _, fun _ _ => Iff.rfl⟩

end Definitions

/-- Beringer's Conjecture B, for digraphs with vertices in the universe `u`: if every subdivision
of `G` is strongly kernel-perfect, then `G` is safe. -/
def ConjectureB : Prop :=
  ∀ (V : Type u) (G : Digraph V),
    (∀ (W : Type u) (H : Digraph W), IsSubdivision G H → StronglyKernelPerfect H) → Safe G

/-! ## Step 1: kernels as signed conjunctive networks -/

section Reduction

variable {V : Type u} {W : Type v}

/-- A network is signed conjunctive if each of its functions is constantly 0 or says that the
values are 1 on a set `A` and 0 on a set `B` of out-neighbours, with `A` and `B` disjoint. -/
def IsSignedConjunctive {G : Digraph V} (f : Network G) : Prop :=
  ∀ v, (∀ y, f v y = false) ∨
    ∃ A B : Set {w : V // G.Adj v w}, Disjoint A B ∧
      ∀ y, f v y = true ↔ (∀ w ∈ A, y w = true) ∧ ∀ w ∈ B, y w = false

variable {G : Digraph V} {n : Arc G → ℕ}

/-- Kernels as solutions of equation (1) of the written proof. -/
theorem Subdigraph.isKernel_of_equation {G : Digraph V} (D : Subdigraph G) (X : V → Bool)
    (hX : ∀ a ∈ D.verts, X a = true ↔ ∀ b, D.Adj a b → X b = false) :
    D.IsKernel {a | a ∈ D.verts ∧ X a = true} where
  subset _ ha := ha.1
  independent a ha b hb hab := by
    have := (hX a ha.1).1 ha.2 b hab
    simp [hb.2] at this
  absorbing a ha haK := by
    by_contra hcon
    refine haK ⟨ha, (hX a ha).2 fun b hab => ?_⟩
    by_contra hb
    exact hcon ⟨b, ⟨D.right_mem hab, by simpa using hb⟩, hab⟩

open Classical in
/-- The value that the kernel equations force at the vertex `p_k` with `k + d = n e + 1` of the
path of `e`, computed backwards from the value `t` at the target. -/
noncomputable def backValue (D : Subdigraph (subdivide G n)) (e : Arc G) (t : Bool) : ℕ → Bool
  | 0 => t
  | d + 1 =>
    if D.Adj (pathVertex G n e (n e - d)) (pathVertex G n e (n e - d + 1)) then
      !(backValue D e t d) else true

open Classical in
/-- The network on `G` to which the kernel equations of `D` reduce. -/
noncomputable def reducedNetwork (D : Subdigraph (subdivide G n)) : Network G := fun v y =>
  decide (Sum.inl v ∈ D.verts ∧ ∀ w : {w : V // G.Adj v w},
    D.Adj (pathVertex G n ⟨(v, w), w.2⟩ 0) (pathVertex G n ⟨(v, w), w.2⟩ 1) →
      backValue D ⟨(v, w), w.2⟩ (y w) (n ⟨(v, w), w.2⟩) = false)

theorem isSignedConjunctive_reducedNetwork (D : Subdigraph (subdivide G n)) :
    IsSignedConjunctive (reducedNetwork D) := by
  classical
  intro v
  -- `g w` is the value at the first vertex of the path to `w`, as a function of the value at `w`
  let g : {w : V // G.Adj v w} → Bool → Bool := fun w t =>
    backValue D ⟨(v, w), w.2⟩ t (n ⟨(v, w), w.2⟩)
  let P : {w : V // G.Adj v w} → Prop := fun w =>
    D.Adj (pathVertex G n ⟨(v, w), w.2⟩ 0) (pathVertex G n ⟨(v, w), w.2⟩ 1)
  have key : ∀ y, reducedNetwork D v y = true ↔
      Sum.inl v ∈ D.verts ∧ ∀ w, P w → g w (y w) = false := fun y => by
    simp only [reducedNetwork, decide_eq_true_eq, P, g]
  by_cases h0 : Sum.inl v ∈ D.verts ∧ ∀ w, P w → ¬ (g w true = true ∧ g w false = true)
  · refine Or.inr ⟨{w | P w ∧ g w false = true}, {w | P w ∧ g w true = true}, ?_, fun y => ?_⟩
    · exact Set.disjoint_left.2 fun w h1 h2 => h0.2 w h1.1 ⟨h2.2, h1.2⟩
    · rw [key]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · cases hy : y w
          · have := h w hw.1
            rw [hy, hw.2] at this
            cases this
          · rfl
        · cases hy : y w
          · rfl
          · have := h w hw.1
            rw [hy, hw.2] at this
            cases this
      · rintro ⟨hA, hB⟩
        refine ⟨h0.1, fun w hw => ?_⟩
        by_contra hg
        rw [Bool.not_eq_false] at hg
        cases hy : y w
        · rw [hy] at hg
          have := hA w ⟨hw, hg⟩
          rw [hy] at this
          cases this
        · rw [hy] at hg
          have := hB w ⟨hw, hg⟩
          rw [hy] at this
          cases this
  · refine Or.inl fun y => ?_
    rw [← Bool.not_eq_true, key]
    rintro ⟨hv, h⟩
    refine h0 ⟨hv, fun w hw hg => ?_⟩
    have := h w hw
    cases hy : y w
    · rw [hy, hg.2] at this
      cases this
    · rw [hy, hg.1] at this
      cases this

/-- The assignment on the subdivision that extends the assignment `x` on `G`. -/
noncomputable def extend (D : Subdigraph (subdivide G n)) (x : V → Bool) :
    SubdivisionVertex G n → Bool
  | Sum.inl v => x v
  | Sum.inr ⟨e, k⟩ => backValue D e (x e.1.2) (n e - k)

theorem extend_pathVertex_succ (D : Subdigraph (subdivide G n)) (x : V → Bool) (e : Arc G)
    {k : ℕ} (hk : k ≤ n e) :
    extend D x (pathVertex G n e (k + 1)) = backValue D e (x e.1.2) (n e - k) := by
  rw [pathVertex_succ]
  split_ifs with h
  · rfl
  · have : n e - k = 0 := by omega
    rw [this]
    rfl

/-- An internal vertex has only one out-arc in the subdivision. -/
theorem subdivide_adj_inr {e : Arc G} {k : Fin (n e)} {b : SubdivisionVertex G n}
    (h : (subdivide G n).Adj (Sum.inr ⟨e, k⟩) b) : b = pathVertex G n e (k + 1 + 1) := by
  obtain ⟨e', j, -, h1, rfl⟩ := h
  cases j with
  | zero => simp [pathVertex] at h1
  | succ j =>
    rw [pathVertex_succ] at h1
    split_ifs at h1 with hj
    rw [Sum.inr.injEq] at h1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
    rw [eq_of_heq h2]

/-- The out-arcs at a vertex of `G` are the first arcs of the paths that start there. -/
theorem subdivide_adj_inl {v : V} {b : SubdivisionVertex G n}
    (h : (subdivide G n).Adj (Sum.inl v) b) :
    ∃ w : {w : V // G.Adj v w}, b = pathVertex G n ⟨(v, w), w.2⟩ 1 := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, j, hjn, h1, rfl⟩ := h
  cases j with
  | zero =>
    obtain rfl : v = a := by simpa [pathVertex] using h1
    exact ⟨⟨c, hac⟩, rfl⟩
  | succ j =>
    rw [pathVertex_succ, dite_eq_left (by omega)] at h1
    cases h1

/-- **Lemma 1**, for an arbitrary digraph `G`.  If every signed conjunctive network on `G` has a
fixed point, then every subdigraph of every subdivision of `G` has a kernel. -/
theorem Subdigraph.exists_isKernel
    (hG : ∀ f : Network G, IsSignedConjunctive f → ∃ x, IsFixedPoint f x)
    (D : Subdigraph (subdivide G n)) : ∃ K, D.IsKernel K := by
  obtain ⟨x, hx⟩ := hG _ (isSignedConjunctive_reducedNetwork D)
  refine ⟨_, D.isKernel_of_equation (extend D x) ?_⟩
  rintro (v | ⟨e, k⟩) ha
  · change x v = true ↔ _
    rw [hx v]
    simp only [reducedNetwork, decide_eq_true_eq, ha, true_and]
    constructor
    · intro h b hb
      obtain ⟨w, rfl⟩ := subdivide_adj_inl (D.adj_sub hb)
      have := extend_pathVertex_succ D x ⟨(v, w), w.2⟩ (Nat.zero_le _)
      exact this.trans (h w hb)
    · intro h w hw
      have := extend_pathVertex_succ D x ⟨(v, w), w.2⟩ (Nat.zero_le _)
      exact this.symm.trans (h _ hw)
  · have hk := k.2
    have h1 : n e - (k : ℕ) = (n e - (k + 1)) + 1 := by omega
    have h2 : n e - (n e - (k + 1)) = (k : ℕ) + 1 := by omega
    have h3 : pathVertex G n e (k + 1) = Sum.inr ⟨e, k⟩ := by simp [pathVertex]
    change backValue D e (x e.1.2) (n e - k) = true ↔ _
    rw [h1, backValue, h2, h3, ← extend_pathVertex_succ D x e (Nat.succ_le_of_lt hk)]
    split_ifs with hD
    · constructor
      · intro h b hb
        rw [subdivide_adj_inr (D.adj_sub hb)]
        simpa using h
      · intro h
        simpa using h _ hD
    · refine ⟨fun _ b hb => ?_, fun _ => rfl⟩
      rw [subdivide_adj_inr (D.adj_sub hb)] at hb
      exact absurd hb hD

/-- Lemma 1 for all subdivisions, including isomorphic copies in any universe. -/
theorem stronglyKernelPerfect_of_isSubdivision
    (hG : ∀ f : Network G, IsSignedConjunctive f → ∃ x, IsFixedPoint f x)
    {H : Digraph W} (hH : IsSubdivision G H) : StronglyKernelPerfect H := by
  obtain ⟨n, φ, hφ⟩ := hH
  intro D
  let D' : Subdigraph (subdivide G n) :=
    { verts := {a | φ.symm a ∈ D.verts}
      Adj := fun a b => D.Adj (φ.symm a) (φ.symm b)
      adj_sub := fun h => by simpa using (hφ _ _).1 (D.adj_sub h)
      left_mem := fun h => D.left_mem h
      right_mem := fun h => D.right_mem h }
  obtain ⟨K, hK⟩ := D'.exists_isKernel hG
  refine ⟨{a | φ a ∈ K}, ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha haK => ?_⟩⟩
  · simpa [D'] using hK.subset ha
  · exact hK.independent _ ha _ hb (by simpa [D'] using hab)
  · obtain ⟨b, hb, hab⟩ := hK.absorbing (φ a) (by simpa [D'] using ha) haK
    exact ⟨φ.symm b, by simpa using hb, by simpa [D'] using hab⟩

/-- The converse of Conjecture B: every subdivision of a safe digraph is strongly
kernel-perfect. -/
theorem Safe.stronglyKernelPerfect_of_isSubdivision (hG : Safe G) {H : Digraph W}
    (hH : IsSubdivision G H) : StronglyKernelPerfect H :=
  BeringerConjectureB.stronglyKernelPerfect_of_isSubdivision (fun f _ => hG f) hH

end Reduction

/-! ## Step 2: these networks have fixed points -/

section Tree

variable {P : Type}

/-- The points of the fibre over `s` that survive all stages before `α`.  For successors and
limits this is the recursion of the written proof, in one formula. -/
noncomputable def stage (Φ : List ℕ → (ℕ → P) → P) (α : Ordinal.{0}) (s : List ℕ) : Set P :=
  ⋂ β : Set.Iio α, Φ s '' {z | ∀ i, z i ∈ stage Φ β.1 (s ++ [i])}
termination_by α
decreasing_by exact β.2

theorem mem_stage {Φ : List ℕ → (ℕ → P) → P} {α : Ordinal.{0}} {s : List ℕ} {p : P} :
    p ∈ stage Φ α s ↔ ∀ β < α, ∃ z, (∀ i, z i ∈ stage Φ β (s ++ [i])) ∧ Φ s z = p := by
  rw [stage]
  simp only [mem_iInter, Subtype.forall, mem_Iio]
  rfl

theorem stage_antitone (Φ : List ℕ → (ℕ → P) → P) (s : List ℕ) :
    Antitone fun α => stage Φ α s := fun _ _ h _ hp =>
  mem_stage.2 fun β hβ => mem_stage.1 hp β (hβ.trans_le h)

/-- If every stage is nonempty over the root, then there is an assignment `x` to the tree with
`x s = Φ s (x (s0), x (s1), …)` for all `s`. -/
theorem exists_solution_of_stage_nonempty (Φ : List ℕ → (ℕ → P) → P)
    (h : ∀ α, (stage Φ α []).Nonempty) :
    ∃ x : List ℕ → P, ∀ s, x s = Φ s fun i => x (s ++ [i]) := by
  classical
  -- the stages become stationary
  obtain ⟨θ, hθ⟩ : ∃ θ, ∀ s, stage Φ θ s ⊆ stage Φ (Order.succ θ) s := by
    have hinj := not_injective_of_ordinal fun α : Ordinal.{0} => stage Φ α
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨α, β, hαβ, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨α, fun s => ?_⟩
      rw [congrFun hαβ s]
      exact stage_antitone Φ s (Order.succ_le_of_lt hlt)
    · refine ⟨β, fun s => ?_⟩
      rw [← congrFun hαβ s]
      exact stage_antitone Φ s (Order.succ_le_of_lt hlt)
  have hstep : ∀ s p, ∃ z : ℕ → P, p ∈ stage Φ θ s →
      (∀ i, z i ∈ stage Φ θ (s ++ [i])) ∧ Φ s z = p := fun s p => by
    by_cases hp : p ∈ stage Φ θ s
    · obtain ⟨z, hz⟩ := mem_stage.1 (hθ s hp) θ (Order.lt_succ θ)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => p, fun h => absurd h hp⟩
  choose next hnext using hstep
  obtain ⟨p₀, hp₀⟩ := h θ
  -- `build l` is the value at the sequence whose last entry is the head of `l`
  let build : List ℕ → P := fun l =>
    List.rec p₀ (fun i l p => next l.reverse p i) l
  have hbuild : ∀ l, build l ∈ stage Φ θ l.reverse := by
    intro l
    induction l with
    | nil => exact hp₀
    | cons i l ih =>
      rw [List.reverse_cons]
      exact (hnext _ _ ih).1 i
  refine ⟨fun s => build s.reverse, fun s => ?_⟩
  have hs : build s.reverse ∈ stage Φ θ s := by simpa using hbuild s.reverse
  have hchild : (fun i => build (s ++ [i]).reverse) = next s (build s.reverse) := by
    funext i
    rw [List.reverse_append]
    change next s.reverse.reverse (build s.reverse) i = _
    rw [List.reverse_reverse]
  simp only [hchild]
  exact (hnext s _ hs).2.symm

/-- The heart of Lemma 2.  Over each `s`, the coordinate `k` of `Φ s z` depends only on answers
`c s k i (z i)` with finitely many possible values, for `i ≥ k / 2`.  Then no stage is empty. -/
theorem stage_nonempty {A : List ℕ → ℕ → ℕ → Type} [∀ s k i, Finite (A s k i)]
    (c : ∀ s k i, (ℕ → Bool) → A s k i)
    (g : ∀ s k, (∀ i : {i : ℕ // k / 2 ≤ i}, A s k i) → Bool) (α : Ordinal.{0}) :
    ∀ s, (stage (fun s z k => g s k fun i => c s k i (z i)) α s).Nonempty := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro s
  rcases isEmpty_or_nonempty (Set.Iio α) with hα | hα
  · exact ⟨fun _ => false, mem_stage.2 fun β hβ => (hα.false ⟨β, hβ⟩).elim⟩
  -- an ultrafilter on the ordinals below `α` that contains all final segments
  let U : Ultrafilter (Set.Iio α) := Ultrafilter.of Filter.atTop
  choose z hz using fun (i : ℕ) (β : Set.Iio α) => ih β.1 β.2 (s ++ [i])
  have hε : ∀ k i, ∃ a, ∀ᶠ β in (U : Filter (Set.Iio α)), c s k i (z i β) = a := by
    intro k i
    obtain ⟨a, ha⟩ := (U.map fun β => c s k i (z i β)).eq_pure_of_finite
    refine ⟨a, ?_⟩
    have : ({a} : Set (A s k i)) ∈ U.map fun β => c s k i (z i β) := by
      rw [ha]
      exact Set.mem_singleton a
    exact this
  choose ε hε using hε
  refine ⟨fun k => g s k fun i => ε k i, mem_stage.2 fun γ hγ => ?_⟩
  have hβ : ∀ i, ∃ β : Set.Iio α, γ ≤ β.1 ∧ ∀ k < 2 * i + 2, c s k i (z i β) = ε k i := by
    intro i
    have h1 : ∀ᶠ β in (U : Filter (Set.Iio α)), (⟨γ, hγ⟩ : Set.Iio α) ≤ β :=
      Ultrafilter.of_le _ (Filter.eventually_ge_atTop _)
    have h2 : ∀ᶠ β in (U : Filter (Set.Iio α)),
        ∀ k ∈ Set.Iio (2 * i + 2), c s k i (z i β) = ε k i :=
      (Filter.eventually_all_finite (Set.finite_lt_nat _)).2 fun k _ => hε k i
    obtain ⟨β, hβ1, hβ2⟩ := (h1.and h2).exists
    exact ⟨β, hβ1, hβ2⟩
  choose β hβγ hβ using hβ
  refine ⟨fun i => z i (β i), fun i => stage_antitone _ _ (hβγ i) (hz i (β i)), ?_⟩
  funext k
  congr 1
  funext i
  exact hβ i k (by have := i.2; omega)

end Tree

/-! ## Zeng's digraph -/

/-- Zeng's digraph.  The vertex `(s, k)` is `v_{s,k}`, for a finite sequence `s` and a natural
number `k`.  Its out-neighbours are all `v_{si,j}` with `i ≥ ⌊k/2⌋`. -/
def zeng : Digraph (List ℕ × ℕ) where
  Adj a b := ∃ i, a.2 / 2 ≤ i ∧ b.1 = a.1 ++ [i]

theorem zeng_adj {s : List ℕ} {k i : ℕ} (hi : k / 2 ≤ i) (j : ℕ) :
    zeng.Adj (s, k) (s ++ [i], j) := ⟨i, hi, rfl⟩

/-- Only the `2 i + 2` vertices `v_{s,0}, …, v_{s,2i+1}` over `s` have arcs into the fibre over
`si`. -/
theorem zeng_adj_iff {s : List ℕ} {k i j : ℕ} :
    zeng.Adj (s, k) (s ++ [i], j) ↔ k < 2 * i + 2 := by
  constructor
  · rintro ⟨i', hi', h⟩
    obtain rfl : i = i' := by simpa using h
    change k / 2 ≤ i at hi'
    omega
  · intro h
    exact zeng_adj (by omega) j

/-- Zeng's digraph has no directed cycle. -/
theorem zeng_acyclic (v : List ℕ × ℕ) : ¬ Relation.TransGen zeng.Adj v v := by
  have key : ∀ a b, Relation.TransGen zeng.Adj a b → a.1.length < b.1.length := by
    intro a b h
    induction h with
    | single h =>
      obtain ⟨i, -, h⟩ := h
      simp [h]
    | tail _ h ih =>
      obtain ⟨i, -, h⟩ := h
      rw [h, List.length_append]
      exact Nat.lt_add_right _ ih
  exact fun h => lt_irrefl _ (key v v h)

/-- Each gate of the network learns only a finite amount from each child fibre: the gate at
`v_{s,k}` is a function of answers `c i (x_{si})`, `i ≥ ⌊k/2⌋`, each with finitely many possible
values. -/
def FiniteInformation (f : Network zeng) : Prop :=
  ∀ s k, ∃ (A : ℕ → Type) (_ : ∀ i, Finite (A i)) (c : ∀ i, (ℕ → Bool) → A i)
    (g : (∀ i : {i : ℕ // k / 2 ≤ i}, A i) → Bool),
    ∀ x : List ℕ × ℕ → Bool, f (s, k) (fun w => x w) = g fun i => c i fun j => x (s ++ [i.1], j)

/-- Lemma 2 for all gates that learn a finite amount from each child fibre. -/
theorem exists_isFixedPoint_of_finiteInformation (f : Network zeng) (hf : FiniteInformation f) :
    ∃ x, IsFixedPoint f x := by
  choose A hA c g hg using hf
  obtain ⟨x, hx⟩ := exists_solution_of_stage_nonempty _ fun α => stage_nonempty c g α []
  refine ⟨fun a => x a.1 a.2, fun ⟨s, k⟩ => ?_⟩
  rw [hg s k fun a => x a.1 a.2]
  exact congrFun (hx s) k

/-- **Lemma 2.**  Every signed conjunctive network on Zeng's digraph has a fixed point. -/
theorem exists_isFixedPoint_of_isSignedConjunctive (f : Network zeng)
    (hf : IsSignedConjunctive f) : ∃ x, IsFixedPoint f x := by
  classical
  refine exists_isFixedPoint_of_finiteInformation f fun s k => ?_
  rcases hf (s, k) with h | ⟨A, B, -, h⟩
  · exact ⟨fun _ => Unit, fun _ => inferInstance, fun _ _ => (), fun _ => false, fun x => h _⟩
  · refine ⟨fun _ => Bool, fun _ => inferInstance, fun i u => decide (∀ (hi : k / 2 ≤ i) (j : ℕ),
      ((⟨(s ++ [i], j), zeng_adj hi j⟩ : {w // zeng.Adj (s, k) w}) ∈ A → u j = true) ∧
      ((⟨(s ++ [i], j), zeng_adj hi j⟩ : {w // zeng.Adj (s, k) w}) ∈ B → u j = false)),
      fun a => decide (∀ i, a i = true), fun x => ?_⟩
    rw [Bool.eq_iff_iff, h]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hA, hB⟩ i hi j
      exact ⟨fun hw => hA _ hw, fun hw => hB _ hw⟩
    · intro H
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨t, j⟩, i, hi, ht⟩ hw
        obtain rfl : t = s ++ [i] := ht
        exact (H ⟨i, hi⟩ hi j).1 hw
      · rintro ⟨⟨t, j⟩, i, hi, ht⟩ hw
        obtain rfl : t = s ++ [i] := ht
        exact (H ⟨i, hi⟩ hi j).2 hw

/-- Every subdivision of Zeng's digraph is strongly kernel-perfect. -/
theorem stronglyKernelPerfect_of_isSubdivision_zeng {W : Type u} {H : Digraph W}
    (hH : IsSubdivision zeng H) : StronglyKernelPerfect H :=
  stronglyKernelPerfect_of_isSubdivision exists_isFixedPoint_of_isSignedConjunctive hH

/-! ## Zeng's network without a fixed point -/

section Dangerous

/-- Two sequences are equivalent if they agree at all large indices. -/
def tailSetoid : Setoid (ℕ → ℕ) where
  r a b := ∃ N, ∀ j ≥ N, a j = b j
  iseqv :=
    { refl := fun _ => ⟨0, fun _ _ => rfl⟩
      symm := fun ⟨N, h⟩ => ⟨N, fun j hj => (h j hj).symm⟩
      trans := fun ⟨N, h⟩ ⟨M, h'⟩ => ⟨max N M, fun j hj =>
        (h j (le_of_max_le_left hj)).trans (h' j (le_of_max_le_right hj))⟩ }

/-- The chosen representative of the class of `a`. -/
noncomputable def rep (a : ℕ → ℕ) : ℕ → ℕ :=
  (Quotient.mk tailSetoid a).out

theorem rep_spec (a : ℕ → ℕ) : ∃ N, ∀ j ≥ N, rep a j = a j :=
  Quotient.exact (s := tailSetoid) (Quotient.out_eq (Quotient.mk tailSetoid a))

theorem rep_congr {a b : ℕ → ℕ} (h : ∃ N, ∀ j ≥ N, a j = b j) : rep a = rep b :=
  congrArg Quotient.out (Quotient.sound (s := tailSetoid) h)

/-- An injection of the sequences of natural numbers into the binary sequences. -/
def code (a : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (a i.unpair.1 = i.unpair.2)

theorem code_injective : Function.Injective code := by
  intro a b h
  funext n
  have := congrFun h (Nat.pair n (a n))
  simpa [code, eq_comm] using this

/-- Zeng's function: the even coordinates record where `a` agrees with its representative, the odd
coordinates encode the representative. -/
noncomputable def zengF (a : ℕ → ℕ) (k : ℕ) : Bool :=
  if k % 2 = 0 then decide (a (k / 2) = rep a (k / 2)) else code (rep a) (k / 2)

theorem zengF_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i, k / 2 ≤ i → a i = b i) :
    zengF a k = zengF b k := by
  rw [zengF, zengF, rep_congr ⟨k / 2, h⟩, h _ le_rfl]

theorem exists_eq_rep (a : ℕ → ℕ) : ∃ m, a m = rep a m := by
  obtain ⟨N, h⟩ := rep_spec a
  exact ⟨N, (h N le_rfl).symm⟩

open Classical in
/-- `a m + 1` for the least `m` at which `a` agrees with its representative. -/
noncomputable def mark (a : ℕ → ℕ) : ℕ :=
  a (Nat.find (exists_eq_rep a)) + 1

theorem mark_eq_of_zengF_eq {a b : ℕ → ℕ} (h : zengF a = zengF b) : mark a = mark b := by
  classical
  have hrep : rep a = rep b := code_injective <| funext fun i => by
    have := congrFun h (2 * i + 1)
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simpa [zengF, h1, h2] using this
  have hiff : ∀ i, a i = rep a i ↔ b i = rep b i := fun i => by
    have := congrFun h (2 * i)
    have h1 : 2 * i % 2 = 0 := by omega
    have h2 : 2 * i / 2 = i := by omega
    simpa [zengF, h1, h2] using this
  have hfind : Nat.find (exists_eq_rep a) = Nat.find (exists_eq_rep b) := by
    simp only [hiff]
  unfold mark
  rw [Nat.find_spec (exists_eq_rep a), Nat.find_spec (exists_eq_rep b), hfind, hrep]

open Classical in
/-- The number read off from a point of a fibre, with `readMark (zengF a) = mark a`. -/
noncomputable def readMark (y : ℕ → Bool) : ℕ :=
  if h : ∃ a, zengF a = y then mark h.choose else 0

theorem readMark_zengF (a : ℕ → ℕ) : readMark (zengF a) = mark a := by
  have h : ∃ b, zengF b = zengF a := ⟨a, rfl⟩
  rw [readMark, dite_eq_left h]
  exact mark_eq_of_zengF_eq h.choose_spec

open Classical in
/-- Zeng's network: `x_s = F (h (x_{s0}), h (x_{s1}), …)`.  The gate at `v_{s,k}` replaces the
values that it does not see by 0; `F (…)_k` does not depend on them. -/
noncomputable def zengNetwork : Network zeng := fun v y =>
  zengF (fun i => readMark fun j =>
    if h : zeng.Adj v (v.1 ++ [i], j) then y ⟨_, h⟩ else false) v.2

theorem not_isFixedPoint_zengNetwork (x : List ℕ × ℕ → Bool) :
    ¬ IsFixedPoint zengNetwork x := by
  intro hx
  let a : List ℕ → ℕ → ℕ := fun s i => readMark fun j => x (s ++ [i], j)
  have hF : ∀ s, (fun k => x (s, k)) = zengF (a s) := fun s => by
    funext k
    rw [hx (s, k)]
    refine zengF_congr fun i hi => ?_
    change readMark _ = readMark _
    congr 1
    funext j
    exact dite_eq_left (zeng_adj hi j)
  have hdesc : ∀ s, ∃ i, readMark (fun k => x (s ++ [i], k)) < readMark fun k => x (s, k) :=
    fun s => by
      classical
      refine ⟨Nat.find (exists_eq_rep (a s)), ?_⟩
      rw [hF s, readMark_zengF]
      exact Nat.lt_succ_self _
  have key : ∀ N s, readMark (fun k => x (s, k)) = N → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s hs
      obtain ⟨i, hi⟩ := hdesc s
      exact ih _ (hs ▸ hi) _ rfl
  exact key _ [] rfl

/-- **Zeng's theorem.**  Zeng's digraph is dangerous. -/
theorem not_safe_zeng : ¬ Safe zeng := fun h => by
  obtain ⟨x, hx⟩ := h zengNetwork
  exact not_isFixedPoint_zengNetwork x hx

/-- Some gate of Zeng's network learns more than a finite amount from a child fibre. -/
theorem not_finiteInformation_zengNetwork : ¬ FiniteInformation zengNetwork := fun h => by
  obtain ⟨x, hx⟩ := exists_isFixedPoint_of_finiteInformation _ h
  exact not_isFixedPoint_zengNetwork x hx

end Dangerous

/-! ## Conjecture B is false -/

/-- **The counterexample.**  There is a digraph on a countable vertex set, without directed cycles,
that is dangerous although all its subdivisions are strongly kernel-perfect. -/
theorem exists_counterexample :
    ∃ (V : Type) (_ : Countable V) (G : Digraph V),
      (∀ v, ¬ Relation.TransGen G.Adj v v) ∧ ¬ Safe G ∧
      ∀ (W : Type u) (H : Digraph W), IsSubdivision G H → StronglyKernelPerfect H :=
  ⟨List ℕ × ℕ, inferInstance, zeng, zeng_acyclic, not_safe_zeng,
    fun _ _ hH => stronglyKernelPerfect_of_isSubdivision_zeng hH⟩

section Transport

variable {V : Type u} {V' : Type v} {G : Digraph V} {G' : Digraph V'}

/-- Networks move along an isomorphism of digraphs. -/
def Network.map (φ : V ≃ V') (hφ : ∀ a b, G.Adj a b ↔ G'.Adj (φ a) (φ b)) (f : Network G) :
    Network G' := fun v y =>
  f (φ.symm v) fun w => y ⟨φ w.1, by simpa using (hφ _ _).1 w.2⟩

theorem IsFixedPoint.of_map {φ : V ≃ V'} {hφ : ∀ a b, G.Adj a b ↔ G'.Adj (φ a) (φ b)}
    {f : Network G} {x : V' → Bool} (h : IsFixedPoint (f.map φ hφ) x) :
    IsFixedPoint f fun v => x (φ v) := fun v => by
  have key : ∀ u, u = v → (f u fun w => x (φ w)) = f v fun w => x (φ w) := by
    rintro _ rfl
    rfl
  exact (h (φ v)).trans (key _ (φ.symm_apply_apply v))

theorem IsSignedConjunctive.map (φ : V ≃ V') (hφ : ∀ a b, G.Adj a b ↔ G'.Adj (φ a) (φ b))
    {f : Network G} (h : IsSignedConjunctive f) : IsSignedConjunctive (f.map φ hφ) := by
  intro v
  let ψ : {w // G.Adj (φ.symm v) w} → {w // G'.Adj v w} := fun w =>
    ⟨φ w.1, by simpa using (hφ _ _).1 w.2⟩
  have hψ : Function.Injective ψ := fun a b hab =>
    Subtype.ext (φ.injective (congrArg Subtype.val hab))
  rcases h (φ.symm v) with h | ⟨A, B, hAB, h⟩
  · exact Or.inl fun y => h _
  · refine Or.inr ⟨ψ '' A, ψ '' B, (Set.disjoint_image_iff hψ).2 hAB, fun y => ?_⟩
    rw [Set.forall_mem_image, Set.forall_mem_image]
    exact h fun w => y (ψ w)

end Transport

/-- **Beringer's Conjecture B is false**, in every universe. -/
theorem not_conjectureB : ¬ ConjectureB.{u} := by
  intro hB
  let G : Digraph (ULift.{u} (List ℕ × ℕ)) := ⟨fun a b => zeng.Adj a.down b.down⟩
  have hsafe : Safe G := hB _ G fun W H hH =>
    stronglyKernelPerfect_of_isSubdivision (fun f hf => by
      obtain ⟨x, hx⟩ := exists_isFixedPoint_of_isSignedConjunctive _
        (hf.map (G' := zeng) Equiv.ulift fun _ _ => Iff.rfl)
      exact ⟨_, hx.of_map⟩) hH
  refine not_safe_zeng fun f => ?_
  obtain ⟨x, hx⟩ := hsafe (f.map (G' := G) Equiv.ulift.symm fun _ _ => Iff.rfl)
  exact ⟨_, hx.of_map⟩

/-! ## Safety, subdigraphs and subdivisions -/

section Safety

variable {V : Type u} {W : Type v} {G : Digraph V} {n : Arc G → ℕ}

/-- A subdigraph as a digraph on its own vertex set. -/
def Subdigraph.toDigraph (D : Subdigraph G) : Digraph D.verts where
  Adj a b := D.Adj a b

/-- Safety passes to subdigraphs. -/
theorem Safe.toDigraph (hG : Safe G) (D : Subdigraph G) : Safe D.toDigraph := fun f => by
  classical
  obtain ⟨x, hx⟩ := hG fun v y =>
    if h : v ∈ D.verts then f ⟨v, h⟩ fun w => y ⟨w.1.1, D.adj_sub w.2⟩ else false
  exact ⟨fun a => x a, fun a => (hx a).trans (dite_eq_left a.2)⟩

/-- Safety passes along isomorphisms. -/
theorem Safe.of_equiv {G' : Digraph W} (hG : Safe G) (φ : W ≃ V)
    (hφ : ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b)) : Safe G' := fun f => by
  obtain ⟨x, hx⟩ := hG (f.map φ hφ)
  exact ⟨_, hx.of_map⟩

/-- The value at the vertex `p_k`, `k + d = n e + 1`, of the path of `e` that the network `f`
forces when the target has the value `t`. -/
def pathValue (f : Network (subdivide G n)) (e : Arc G) (t : Bool) : ℕ → Bool
  | 0 => t
  | d + 1 => f (pathVertex G n e (n e - d)) fun _ => pathValue f e t d

/-- The assignment on the subdivision that extends `x` along the paths. -/
def extendValue (f : Network (subdivide G n)) (x : V → Bool) : SubdivisionVertex G n → Bool
  | Sum.inl v => x v
  | Sum.inr ⟨e, k⟩ => pathValue f e (x e.1.2) (n e - k)

theorem extendValue_pathVertex_succ (f : Network (subdivide G n)) (x : V → Bool) (e : Arc G)
    {k : ℕ} (hk : k ≤ n e) :
    extendValue f x (pathVertex G n e (k + 1)) = pathValue f e (x e.1.2) (n e - k) := by
  rw [pathVertex_succ]
  split_ifs with h
  · rfl
  · have : n e - k = 0 := by omega
    rw [this]
    rfl

/-- Every subdivision of a safe digraph is safe. -/
theorem Safe.subdivide (hG : Safe G) (n : Arc G → ℕ) :
    Safe (BeringerConjectureB.subdivide G n) := fun f => by
  classical
  obtain ⟨x, hx⟩ := hG fun v y =>
    f (Sum.inl v) fun b => extendValue f (fun w => if h : G.Adj v w then y ⟨w, h⟩ else false) b
  refine ⟨extendValue f x, ?_⟩
  rintro (v | ⟨e, k⟩)
  · refine (hx v).trans (congrArg _ (funext fun b => ?_))
    obtain ⟨w, hw⟩ := subdivide_adj_inl b.2
    rw [hw, extendValue_pathVertex_succ f _ _ (Nat.zero_le _),
      extendValue_pathVertex_succ f _ _ (Nat.zero_le _)]
    exact congrArg (fun t => pathValue f _ t _) (dite_eq_left w.2)
  · have hk := k.2
    have h1 : n e - (k : ℕ) = (n e - (k + 1)) + 1 := by omega
    have h2 : n e - (n e - (k + 1)) = (k : ℕ) + 1 := by omega
    have h3 : pathVertex G n e (k + 1) = Sum.inr ⟨e, k⟩ := by simp [pathVertex]
    have h4 : ∀ b : {b // (BeringerConjectureB.subdivide G n).Adj (Sum.inr ⟨e, k⟩) b},
        extendValue f x b = pathValue f e (x e.1.2) (n e - (k + 1)) := fun b => by
      rw [subdivide_adj_inr b.2, extendValue_pathVertex_succ f x e (Nat.succ_le_of_lt hk)]
    have h5 : ∀ a, a = Sum.inr ⟨e, k⟩ → ∀ t : Bool,
        (f a fun _ => t) = f (Sum.inr ⟨e, k⟩) fun _ => t := by
      rintro _ rfl _
      rfl
    change pathValue f e (x e.1.2) (n e - k) = _
    simp only [h4]
    rw [h1, pathValue]
    exact h5 _ (by rw [h2, h3]) _

/-- If a subdivision of `G` is safe, then so is `G`. -/
theorem Safe.of_subdivide (h : Safe (BeringerConjectureB.subdivide G n)) : Safe G := fun f => by
  have hadj : ∀ (e : Arc G) (k : Fin (n e)), (BeringerConjectureB.subdivide G n).Adj
      (Sum.inr ⟨e, k⟩) (pathVertex G n e (k + 1 + 1)) := fun e k =>
    ⟨e, k + 1, k.2, by simp [pathVertex], rfl⟩
  obtain ⟨x, hx⟩ := h fun
    | Sum.inl v => fun y => f v fun w => y ⟨pathVertex G n ⟨(v, w), w.2⟩ 1,
        ⟨(v, w), w.2⟩, 0, Nat.zero_le _, rfl, rfl⟩
    | Sum.inr ⟨e, k⟩ => fun y => y ⟨_, hadj e k⟩
  have hpath : ∀ (e : Arc G) d k, k + d = n e →
      x (pathVertex G n e (k + 1)) = x (Sum.inl e.1.2) := by
    intro e d
    induction d with
    | zero =>
      intro k hk
      rw [pathVertex_succ, dite_eq_right (by omega)]
    | succ d ih =>
      intro k hk
      have hlt : k < n e := by omega
      rw [pathVertex_succ, dite_eq_left hlt]
      exact (hx (Sum.inr ⟨e, ⟨k, hlt⟩⟩)).trans (ih (k + 1) (by omega))
  exact ⟨fun v => x (Sum.inl v), fun v => (hx (Sum.inl v)).trans
    (congrArg _ (funext fun w : {w // G.Adj v w} =>
      hpath ⟨(v, w), w.2⟩ _ 0 (Nat.zero_add _)))⟩

/-- Beringer's Proposition 2.7.3, due to Rabern, Rabern and Macauley: a digraph is safe if and
only if a given subdivision of it is safe. -/
theorem IsSubdivision.safe_iff {H : Digraph W} (hH : IsSubdivision G H) : Safe H ↔ Safe G := by
  obtain ⟨n, φ, hφ⟩ := hH
  refine ⟨fun h => Safe.of_subdivide (n := n) (h.of_equiv φ.symm fun a b => ?_),
    fun h => (h.subdivide n).of_equiv φ hφ⟩
  simpa using (hφ (φ.symm a) (φ.symm b)).symm

/-- Beringer's Proposition 2.8.9: if some subdivision of `G` has no kernel, then `G` is
dangerous. -/
theorem not_safe_of_isSubdivision {H : Digraph W} (hH : IsSubdivision G H)
    (h : ∀ K : Set W, ¬ ((∀ a ∈ K, ∀ b ∈ K, ¬ H.Adj a b) ∧ ∀ a ∉ K, ∃ b ∈ K, H.Adj a b)) :
    ¬ Safe G := fun hG => by
  obtain ⟨K, hK⟩ := hG.stronglyKernelPerfect_of_isSubdivision hH
    { verts := Set.univ
      Adj := H.Adj
      adj_sub := id
      left_mem := fun _ => trivial
      right_mem := fun _ => trivial }
  exact h K ⟨hK.independent, fun a ha => hK.absorbing a trivial ha⟩

end Safety

end BeringerConjectureB
