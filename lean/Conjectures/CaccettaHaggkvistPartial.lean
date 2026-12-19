import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

/-!
# A deficient-vertex triangle theorem for the Caccetta–Häggkvist triangle case

Formalization of the headline theorem of `results/caccetta-haggkvist/PROOF.md`:

Let `D` be an oriented graph on `3r` vertices (`r ≥ 1`) in which every vertex has outdegree
`r` and indegree at least `r - 1`.  Let `F` be the set of vertices of indegree exactly `r - 1`.
If the induced digraph `D[F]` is acyclic, then `D` contains a directed triangle.

The written proof uses Seymour's second-neighbourhood theorem (proved in a 2026 preprint, not
formalized here).  Following the repository policy, that published result is an explicit
hypothesis `SecondNeighbourhoodTheorem` of the headline theorem.  We formalize the passage from
the ordinary theorem to the simultaneous weighted form used by the proof (strict
Hahn–Banach separation in `V → ℝ`, integer rounding and a vertex blow-up), and the whole
combinatorial argument, including the "more general" support statements and the extension
beyond out-regular graphs (`caccetta_haggkvist_minOutdeg_extension`).

The layered supplements (cycle cores, abelian/nonabelian cyclic layers, the local in-neighbourhood
criterion and the cyclic descent) are not formalized here.
-/

open Finset

namespace CaccettaHaggkvistPartial

universe u

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An oriented graph: a digraph with no loops and no digons. -/
def IsOriented (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ a b, G.Adj a b → ¬ G.Adj b a

variable (G : Digraph V) [DecidableRel G.Adj]

/-- Out-neighbourhood `N⁺(v)`. -/
def outNbrs (v : V) : Finset V := {w | G.Adj v w}

/-- In-neighbourhood `N⁻(v)`. -/
def inNbrs (v : V) : Finset V := {w | G.Adj w v}

/-- Outdegree. -/
def outdeg (v : V) : ℕ := (outNbrs G v).card

/-- Indegree. -/
def indeg (v : V) : ℕ := (inNbrs G v).card

/-- Exact second out-neighbourhood: vertices at directed distance exactly `2` from `v`. -/
def secondOutNbrs (v : V) : Finset V :=
  {w | w ≠ v ∧ ¬ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj z w}

/-- Exact second in-neighbourhood: vertices at directed distance exactly `2` to `v`. -/
def secondInNbrs (v : V) : Finset V :=
  {w | w ≠ v ∧ ¬ G.Adj w v ∧ ∃ z, G.Adj w z ∧ G.Adj z v}

/-- `G` contains a directed triangle `a → b → c → a`. -/
def HasDirectedTriangle : Prop := ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

/-- The induced subdigraph `G[F]` is acyclic: it has no closed directed walk of positive
length. -/
def InducedAcyclic (F : Set V) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun a b => a ∈ F ∧ b ∈ F ∧ G.Adj a b) v v

/-- A probability witness for the reverse (in-neighbourhood) weighted second-neighbourhood
inequality: `p(N⁻(x)) ≤ p(N⁻⁻(x))` simultaneously for every vertex `x`. -/
def IsReverseSNWitness (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
    ∀ x, ∑ y ∈ inNbrs G x, p y ≤ ∑ y ∈ secondInNbrs G x, p y

/-- `G` admits a reverse weighted second-neighbourhood witness. -/
def ReverseWeightedSecondNeighbourhood : Prop := ∃ p : V → ℝ, IsReverseSNWitness G p

end Defs

/-- **Seymour's second-neighbourhood theorem** (statement only; used as an explicit hypothesis):
every nonempty finite oriented graph has a vertex whose exact second out-neighbourhood is at
least as large as its out-neighbourhood. -/
def SecondNeighbourhoodTheorem : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : Digraph W) [DecidableRel H.Adj],
    IsOriented H → Nonempty W → ∃ v, (outNbrs H v).card ≤ (secondOutNbrs H v).card

/-! ## The combinatorial argument -/

section Combinatorial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma sum_inNbrs_eq (p : V → ℝ) :
    ∑ x, ∑ y ∈ inNbrs G x, p y = ∑ y, (outdeg G y : ℝ) * p y := by
  simp only [inNbrs, outdeg, outNbrs, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
lemma sum_outNbrs_eq (p : V → ℝ) :
    ∑ x, ∑ y ∈ outNbrs G x, p y = ∑ y, (indeg G y : ℝ) * p y := by
  simp only [inNbrs, indeg, outNbrs, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

variable {G}

/-- The local inequality `2 p(N⁻(x)) + p(N⁺(x)) + p(x) ≤ 1` in a triangle-free oriented graph. -/
lemma local_ineq (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (x : V) :
    2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x ≤ 1 := by
  obtain ⟨hp0, hp1, hsn⟩ := hp
  have hx := hsn x
  have key : ∀ y, (if y = x then p y else 0) + (if G.Adj y x then p y else 0) +
      (if G.Adj x y then p y else 0) + (if y ∈ secondInNbrs G x then p y else 0) ≤ p y := by
    intro y
    have h1 : ¬ (y = x ∧ G.Adj y x) := fun h => hG.1 x (h.1 ▸ h.2)
    have h2 : ¬ (y = x ∧ G.Adj x y) := fun h => hG.1 x (h.1 ▸ h.2)
    have h3 : ¬ (G.Adj y x ∧ G.Adj x y) := fun h => hG.2 _ _ h.1 h.2
    have h4 : y ∈ secondInNbrs G x → y ≠ x ∧ ¬ G.Adj y x ∧ ¬ G.Adj x y := by
      intro h
      simp only [secondInNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨hne, hna, z, hyz, hzx⟩ := h
      exact ⟨hne, hna, fun hxy => hT ⟨x, y, z, hxy, hyz, hzx⟩⟩
    have := hp0 y
    split_ifs <;> first | linarith | (exfalso; tauto)
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) => key y)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  have hsec : ∑ y, (if y ∈ secondInNbrs G x then p y else 0) = ∑ y ∈ secondInNbrs G x, p y := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsec] at hsum
  simp only [inNbrs, outNbrs, Finset.sum_filter] at hx ⊢
  linarith

lemma p_le_half (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) {u w : V} (huw : G.Adj u w) : p u ≤ 1 / 2 := by
  have h := local_ineq hG hT hp w
  have h1 : p u ≤ ∑ y ∈ inNbrs G w, p y :=
    Finset.single_le_sum (fun y _ => hp.1 y) (by simp [inNbrs, huw])
  have h2 : 0 ≤ ∑ y ∈ outNbrs G w, p y := Finset.sum_nonneg fun y _ => hp.1 y
  have h3 := hp.1 w
  linarith

/-- Summation of the local inequalities: on a triangle-free oriented graph with `3r` vertices,
outdegree `r` and indegree at least `r - 1`, all local inequalities are equalities and every
vertex of positive weight is deficient. -/
lemma equalities (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v) :
    (∀ x, 2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x = 1) ∧
    (∀ y, 0 < p y → indeg G y = r - 1) := by
  set L : V → ℝ := fun x => 2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x with hL
  have hle : ∀ x, 0 ≤ 1 - L x := fun x => by have := local_ineq hG hT hp x; simp only [hL]; linarith
  have hinR : ∀ y, (r : ℝ) - 1 ≤ indeg G y := by
    intro y; have := hin y
    have : r ≤ indeg G y + 1 := by omega
    have : (r : ℝ) ≤ indeg G y + 1 := by exact_mod_cast this
    linarith
  have hsumL : ∑ x, L x = 2 * r + ∑ y, (indeg G y : ℝ) * p y + 1 := by
    simp only [hL, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inNbrs_eq, sum_outNbrs_eq,
      hout, ← Finset.mul_sum, hp.2.1]
    ring
  have hdef : ∀ y, 0 ≤ ((indeg G y : ℝ) - (r - 1)) * p y :=
    fun y => mul_nonneg (by linarith [hinR y]) (hp.1 y)
  have hsumdef : ∑ y, ((indeg G y : ℝ) - (r - 1)) * p y = ∑ y, (indeg G y : ℝ) * p y - (r - 1) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2.1, mul_one]
  have htot : ∑ x, (1 - L x) + ∑ y, ((indeg G y : ℝ) - (r - 1)) * p y = 0 := by
    rw [Finset.sum_sub_distrib, hsumL, hsumdef]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast; ring
  have hA := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) => hle x
  have hB := Finset.sum_nonneg fun y (_ : y ∈ (univ : Finset V)) => hdef y
  have hA0 : ∑ x, (1 - L x) = 0 := by linarith
  have hB0 : ∑ y, ((indeg G y : ℝ) - (r - 1)) * p y = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hle x)] at hA0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hdef y)] at hB0
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have := hA0 x (Finset.mem_univ _); simp only [hL] at this; linarith
  · have h := hB0 y (Finset.mem_univ _)
    rcases mul_eq_zero.mp h with h | h
    · have : (indeg G y : ℝ) + 1 = r := by linarith
      have : indeg G y + 1 = r := by exact_mod_cast this
      omega
    · linarith

/-- General domination contradiction: if `u` has an out-neighbour, every vertex of positive
weight has outdegree at least `d`, `|V| ≤ indeg u + 1 + 2d`, and every vertex of positive weight
lies in the closed out-neighbourhood of `u`, we reach a contradiction. -/
lemma dominate_contra (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (u : V) (d : ℕ) (hw : ∃ w, G.Adj u w)
    (hsize : Fintype.card V ≤ indeg G u + 1 + 2 * d)
    (hdeg : ∀ y, 0 < p y → d ≤ outdeg G y)
    (hdom : ∀ y, 0 < p y → y = u ∨ G.Adj u y) : False := by
  have hp0 := hp.1
  -- `p` vanishes on `N⁻(u)`
  have hin0 : ∀ y, G.Adj y u → p y = 0 := by
    intro y hyu
    by_contra hne
    rcases hdom y (lt_of_le_of_ne (hp0 y) (Ne.symm hne)) with h | h
    · exact hG.1 u (h ▸ hyu)
    · exact hG.2 _ _ h hyu
  have hpinu : ∑ y ∈ inNbrs G u, p y = 0 :=
    Finset.sum_eq_zero fun y hy => hin0 y (by simpa [inNbrs] using hy)
  set U : Finset V := univ \ insert u (inNbrs G u) with hU
  have hunot : u ∉ inNbrs G u := by simp [inNbrs, hG.1 u]
  have hcardU : (U.card : ℝ) ≤ 2 * d := by
    have h1 : U.card = Fintype.card V - (indeg G u + 1) := by
      rw [hU, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hunot,
        Finset.card_univ]
      rfl
    have : U.card ≤ 2 * d := by omega
    exact_mod_cast this
  -- every support vertex sends all its arcs into `U`
  have hsupp : ∀ y, 0 < p y → ∀ z, G.Adj y z → z ∈ U := by
    intro y hy z hyz
    simp only [hU, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, inNbrs,
      Finset.mem_filter]
    rintro (rfl | hzu)
    · rcases hdom y hy with rfl | h
      · exact hG.1 _ hyz
      · exact hG.2 _ _ h hyz
    · rcases hdom y hy with rfl | h
      · exact hG.2 _ _ hyz hzu
      · exact hT ⟨z, u, y, hzu, h, hyz⟩
  have hin_U : (d : ℝ) ≤ ∑ x ∈ U, ∑ y ∈ inNbrs G x, p y := by
    simp only [inNbrs, Finset.sum_filter]
    rw [Finset.sum_comm]
    have : ∀ y, (d : ℝ) * p y ≤ ∑ x ∈ U, (if G.Adj y x then p y else 0) := by
      intro y
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rcases (hp0 y).lt_or_eq with hy | hy
      · have : U.filter (fun x => G.Adj y x) = outNbrs G y := by
          ext z; simp only [Finset.mem_filter, outNbrs, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hsupp y hy z h, h⟩⟩
        rw [this]
        have : (d : ℝ) ≤ outdeg G y := by exact_mod_cast hdeg y hy
        exact mul_le_mul_of_nonneg_right this (hp0 y)
      · rw [← hy]; simp
    calc (d : ℝ) = ∑ y, (d : ℝ) * p y := by rw [← Finset.mul_sum, hp.2.1, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun y _ => this y
  have hpU : ∑ x ∈ U, p x = 1 - p u := by
    have := Finset.sum_sdiff (f := p) (Finset.subset_univ (insert u (inNbrs G u)))
    rw [Finset.sum_insert hunot, hpinu, hp.2.1] at this
    rw [hU]; linarith
  have hloc : ∑ x ∈ U, (2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x) ≤ U.card := by
    have := Finset.sum_le_sum fun x (_ : x ∈ U) => local_ineq hG hT hp x
    simpa using this
  have hout_nn : 0 ≤ ∑ x ∈ U, ∑ y ∈ outNbrs G x, p y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hp0 y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpU] at hloc
  obtain ⟨w, hw⟩ := hw
  have hhalf := p_le_half hG hT hp hw
  linarith

/-- If `u` satisfies its local inequality with equality and no in-neighbour of `u` has positive
weight, then `u` dominates the support. -/
lemma dominates_of_no_support_inNbr (hG : IsOriented G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (u : V)
    (heq : 2 * ∑ y ∈ inNbrs G u, p y + ∑ y ∈ outNbrs G u, p y + p u = 1)
    (hin0 : ∀ y, G.Adj y u → p y = 0) : ∀ y, 0 < p y → y = u ∨ G.Adj u y := by
  have hp0 := hp.1
  have hpinu : ∑ y ∈ inNbrs G u, p y = 0 :=
    Finset.sum_eq_zero fun y hy => hin0 y (by simpa [inNbrs] using hy)
  rw [hpinu] at heq
  intro y hy
  by_contra hyn
  push Not at hyn
  have hyo : y ∉ insert u (outNbrs G u) := by
    simp [outNbrs, hyn.1, hyn.2]
  have huo : u ∉ outNbrs G u := by simp [outNbrs, hG.1 u]
  have hle : ∑ z ∈ insert y (insert u (outNbrs G u)), p z ≤ 1 := by
    rw [← hp.2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hp0 z
  rw [Finset.sum_insert hyo, Finset.sum_insert huo] at hle
  linarith

/-- No vertex dominates the positive support of the witness (domination: every support vertex
lies in the closed out-neighbourhood). -/
theorem not_dominates_support (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v) (u : V) :
    ¬ ∀ y, 0 < p y → y = u ∨ G.Adj u y := by
  intro hdom
  obtain ⟨w, hw⟩ : (outNbrs G u).Nonempty := by
    rw [← Finset.card_pos]; have := hout u; unfold outdeg at this; omega
  refine dominate_contra hG hT hp u r ⟨w, by simpa [outNbrs] using hw⟩ ?_
    (fun y _ => (hout y).ge) hdom
  have := hin u
  omega

/-- The positive support of the witness has no source.  In fact every vertex (not only those of
positive weight) has an in-neighbour of positive weight. -/
theorem support_no_source (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v) (u : V) :
    ∃ y, 0 < p y ∧ G.Adj y u := by
  by_contra hcon
  push Not at hcon
  have hin0 : ∀ y, G.Adj y u → p y = 0 := fun y h =>
    le_antisymm (not_lt.mp fun hy => hcon y hy h) (hp.1 y)
  exact not_dominates_support hG hT hp r hr hcard hout hin u
    (dominates_of_no_support_inNbr hG hp u ((equalities hG hT hp r hr hcard hout hin).1 u) hin0)

/-- The support of every witness consists of deficient vertices. -/
theorem support_deficient (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v) (y : V) (hy : 0 < p y) :
    indeg G y = r - 1 :=
  (equalities hG hT hp r hr hcard hout hin).2 y hy

/-- **Main theorem, witness form.**  If an oriented graph on `3r` vertices with all outdegrees
`r` and all indegrees at least `r - 1` admits a reverse weighted second-neighbourhood witness
and the deficient vertices induce an acyclic digraph, then it has a directed triangle. -/
theorem triangle_of_reverseWeighted (hG : IsOriented G) (hW : ReverseWeightedSecondNeighbourhood G)
    (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v)
    (hacyc : InducedAcyclic G {v | indeg G v = r - 1}) : HasDirectedTriangle G := by
  by_contra hT
  obtain ⟨p, hp⟩ := hW
  set F : Set V := {v | indeg G v = r - 1}
  set R : V → V → Prop := fun a b => a ∈ F ∧ b ∈ F ∧ G.Adj a b
  have : IsTrans V (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen R) := ⟨hacyc⟩
  have hwf : WellFounded (Relation.TransGen R) := Finite.wellFounded_of_trans_of_irrefl _
  have hne : ({v | 0 < p v} : Set V).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : ∀ v, p v = 0 := fun v => le_antisymm (by
      by_contra hv; push Not at hv
      have : v ∈ ({v | 0 < p v} : Set V) := hv
      rw [h] at this; exact this) (hp.1 v)
    have h1 := hp.2.1
    simp [this] at h1
  obtain ⟨u, hu, hmin⟩ := hwf.has_min _ hne
  obtain ⟨y, hy, hyu⟩ := support_no_source hG hT hp r hr hcard hout hin u
  apply hmin y hy
  exact Relation.TransGen.single
    ⟨support_deficient hG hT hp r hr hcard hout hin y hy,
      support_deficient hG hT hp r hr hcard hout hin u hu, hyu⟩

/-! ### Extension beyond out-regular graphs -/

/-- Summation of the local inequalities under `2·outdeg v + indeg v ≥ |V| - 1`. -/
lemma equalities_gen (hG : IsOriented G) (hT : ¬ HasDirectedTriangle G) {p : V → ℝ}
    (hp : IsReverseSNWitness G p)
    (hdeg : ∀ v, Fintype.card V - 1 ≤ 2 * outdeg G v + indeg G v) :
    (∀ x, 2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x = 1) ∧
    (∀ y, 0 < p y → 2 * outdeg G y + indeg G y = Fintype.card V - 1) := by
  have hn : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [Fintype.card_eq_zero_iff] at h
      have := hp.2.1
      simp [Finset.univ_eq_empty] at this
    · exact h
  set n := Fintype.card V with hndef
  set L : V → ℝ := fun x => 2 * ∑ y ∈ inNbrs G x, p y + ∑ y ∈ outNbrs G x, p y + p x with hL
  set c : V → ℝ := fun y => 2 * (outdeg G y : ℝ) + indeg G y with hc
  have hle : ∀ x, 0 ≤ 1 - L x := fun x => by have := local_ineq hG hT hp x; simp only [hL]; linarith
  have hcR : ∀ y, (n : ℝ) - 1 ≤ c y := by
    intro y; have := hdeg y
    have : n ≤ 2 * outdeg G y + indeg G y + 1 := by omega
    have : (n : ℝ) ≤ 2 * outdeg G y + indeg G y + 1 := by exact_mod_cast this
    simp only [hc]; linarith
  have hsumL : ∑ x, L x = ∑ y, c y * p y + 1 := by
    simp only [hL, hc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inNbrs_eq, sum_outNbrs_eq,
      hp.2.1, add_mul, Finset.sum_add_distrib, mul_assoc]
  have hdef : ∀ y, 0 ≤ (c y - (n - 1)) * p y :=
    fun y => mul_nonneg (by linarith [hcR y]) (hp.1 y)
  have hsumdef : ∑ y, (c y - (n - 1)) * p y = ∑ y, c y * p y - (n - 1) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2.1, mul_one]
  have htot : ∑ x, (1 - L x) + ∑ y, (c y - (n - 1)) * p y = 0 := by
    rw [Finset.sum_sub_distrib, hsumL, hsumdef]
    simp only [Finset.sum_const, Finset.card_univ, ← hndef, nsmul_eq_mul, mul_one]
    ring
  have hA := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset V)) => hle x
  have hB := Finset.sum_nonneg fun y (_ : y ∈ (univ : Finset V)) => hdef y
  have hA0 : ∑ x, (1 - L x) = 0 := by linarith
  have hB0 : ∑ y, (c y - (n - 1)) * p y = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hle x)] at hA0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hdef y)] at hB0
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have := hA0 x (Finset.mem_univ _); simp only [hL] at this; linarith
  · have h := hB0 y (Finset.mem_univ _)
    rcases mul_eq_zero.mp h with h | h
    · have : (2 * outdeg G y + indeg G y : ℕ) + (1 : ℝ) = n := by
        simp only [hc] at h; push_cast; linarith
      have : 2 * outdeg G y + indeg G y + 1 = n := by exact_mod_cast this
      omega
    · linarith

/-- **Extension, witness form.**  Let `G` be an oriented graph with positive minimum outdegree and
`2·outdeg v + indeg v ≥ |V| - 1` at every vertex.  Let `F` be the set of vertices attaining
equality.  If `G[F]` is acyclic, every arc inside `F` goes from a vertex to one of at least the
same outdegree, and `G` admits a reverse weighted second-neighbourhood witness, then `G` has a
directed triangle. -/
theorem triangle_of_reverseWeighted_minOutdeg (hG : IsOriented G)
    (hW : ReverseWeightedSecondNeighbourhood G)
    (hpos : ∀ v, 0 < outdeg G v)
    (hdeg : ∀ v, Fintype.card V - 1 ≤ 2 * outdeg G v + indeg G v)
    (hacyc : InducedAcyclic G {v | 2 * outdeg G v + indeg G v = Fintype.card V - 1})
    (hmono : ∀ a b, 2 * outdeg G a + indeg G a = Fintype.card V - 1 →
      2 * outdeg G b + indeg G b = Fintype.card V - 1 → G.Adj a b → outdeg G a ≤ outdeg G b) :
    HasDirectedTriangle G := by
  by_contra hT
  obtain ⟨p, hp⟩ := hW
  have heq := equalities_gen hG hT hp hdeg
  set F : Set V := {v | 2 * outdeg G v + indeg G v = Fintype.card V - 1}
  set R : V → V → Prop := fun a b => a ∈ F ∧ b ∈ F ∧ G.Adj a b
  have : IsTrans V (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen R) := ⟨hacyc⟩
  have hwf : WellFounded (Relation.TransGen R) := Finite.wellFounded_of_trans_of_irrefl _
  have hSne : (univ.filter (fun v => 0 < p v)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∀ v, p v = 0 := fun v => le_antisymm (not_lt.mp (h (Finset.mem_univ v))) (hp.1 v)
    have h1 := hp.2.1
    simp [this] at h1
  obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image _ (outdeg G) hSne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy0 hmin
  set d := outdeg G y0
  obtain ⟨u, ⟨hu, hud⟩, humin⟩ := hwf.has_min {v | 0 < p v ∧ outdeg G v = d} ⟨y0, hy0, rfl⟩
  have hin0 : ∀ y, G.Adj y u → p y = 0 := by
    intro y hyu
    by_contra hne
    have hy : 0 < p y := lt_of_le_of_ne (hp.1 y) (Ne.symm hne)
    have hyF : y ∈ F := heq.2 y hy
    have huF : u ∈ F := heq.2 u hu
    have h1 := hmono y u hyF huF hyu
    have h2 := hmin y hy
    exact humin y ⟨hy, by omega⟩ (Relation.TransGen.single ⟨hyF, huF, hyu⟩)
  have hdom := dominates_of_no_support_inNbr hG hp u (heq.1 u) hin0
  obtain ⟨w, hw⟩ : (outNbrs G u).Nonempty := by
    rw [← Finset.card_pos]; exact hpos u
  refine dominate_contra hG hT hp u d ⟨w, by simpa [outNbrs] using hw⟩ ?_
    (fun y hy => hmin y hy) hdom
  have := heq.2 u hu
  omega

end Combinatorial


/-! ## From the ordinary to the weighted second-neighbourhood theorem -/

section Reduction

variable {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- The probability simplex in `V → ℝ`. -/
def probSimplex (V : Type u) [Fintype V] : Set (V → ℝ) := {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

omit [DecidableEq V] in
lemma convex_probSimplex : Convex ℝ (probSimplex V) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2]
    linarith

omit [DecidableEq V] in
lemma isCompact_probSimplex : IsCompact (probSimplex V) := by
  apply (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · have : probSimplex V = (⋂ x, {p : V → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
      ext; simp [probSimplex]
    rw [this]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  · intro p hp x _
    exact ⟨hp.1 x, hp.2 ▸ Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)⟩

/-- Coefficients of the weighted inequalities: `(A p)_x = p(N⁻⁻(x)) - p(N⁻(x))`. -/
def snMatrix : Matrix V V ℝ := fun x y =>
  (if y ∈ secondInNbrs G x then 1 else 0) - (if G.Adj y x then 1 else 0)

lemma snMatrix_mulVec (p : V → ℝ) (x : V) :
    (snMatrix G).mulVec p x = ∑ y ∈ secondInNbrs G x, p y - ∑ y ∈ inNbrs G x, p y := by
  simp only [Matrix.mulVec, dotProduct, snMatrix, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, inNbrs, Finset.sum_filter]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma snMatrix_le_one (x y : V) : snMatrix G x y ≤ 1 := by
  unfold snMatrix; split_ifs <;> norm_num

lemma mem_secondIn_iff (x y : V) : y ∈ secondInNbrs G x ↔ x ∈ secondOutNbrs G y := by
  simp [secondInNbrs, secondOutNbrs, ne_comm]

/-- The blow-up of `G` replacing each vertex `v` by `a v` independent copies. -/
def blowup (a : V → ℕ) : Digraph (Σ v : V, Fin (a v)) where
  Adj x y := G.Adj x.1 y.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma blowup_adj (a : V → ℕ) (x y : Σ v : V, Fin (a v)) :
    (blowup G a).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

instance (a : V → ℕ) : DecidableRel (blowup G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma blowup_oriented (hG : IsOriented G) (a : V → ℕ) : IsOriented (blowup G a) :=
  ⟨fun v => hG.1 v.1, fun _ _ h => hG.2 _ _ h⟩

omit [DecidableEq V] in
lemma blowup_outNbrs (a : V → ℕ) (w : Σ v : V, Fin (a v)) :
    outNbrs (blowup G a) w = (outNbrs G w.1).sigma (fun _ => univ) := by
  ext ⟨x, i⟩; simp [outNbrs]

lemma blowup_secondOutNbrs (hG : IsOriented G) (a : V → ℕ) (ha : ∀ v, 0 < a v)
    (w : Σ v : V, Fin (a v)) :
    secondOutNbrs (blowup G a) w = (secondOutNbrs G w.1).sigma (fun _ => univ) := by
  ext ⟨x, i⟩
  simp only [secondOutNbrs, blowup_adj, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sigma, and_true]
  constructor
  · rintro ⟨hne, hna, ⟨z, k⟩, h1, h2⟩
    refine ⟨?_, hna, z, h1, h2⟩
    rintro rfl
    exact hG.2 _ _ h1 h2
  · rintro ⟨hne, hna, z, h1, h2⟩
    exact ⟨fun h => hne (congrArg Sigma.fst h), hna, ⟨z, ⟨0, ha z⟩⟩, h1, h2⟩

/-- The ordinary second-neighbourhood theorem implies the simultaneous weighted reverse form:
for every nonempty finite oriented graph there is a probability vector `p` with
`p(N⁻(x)) ≤ p(N⁻⁻(x))` for all `x`. -/
theorem reverseWeighted_of_SNC (hS : SecondNeighbourhoodTheorem.{u}) (hG : IsOriented G)
    [Nonempty V] : ReverseWeightedSecondNeighbourhood G := by
  by_contra hno
  set A := snMatrix G with hA
  set s : Set (V → ℝ) := (Matrix.mulVecLin A) '' probSimplex V with hs
  set t : Set (V → ℝ) := Set.Ici 0 with ht
  have hs1 : Convex ℝ s := convex_probSimplex.linear_image _
  have hs2 : IsCompact s :=
    isCompact_probSimplex.image (Matrix.mulVecLin A).continuous_of_finiteDimensional
  have ht1 : Convex ℝ t := convex_Ici 0
  have ht2 : IsClosed t := isClosed_Ici
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpt
    apply hno
    refine ⟨p, hp.1, hp.2, fun x => ?_⟩
    have h := hpt x
    simp only [Pi.zero_apply, Matrix.mulVecLin_apply, hA, snMatrix_mulVec] at h
    linarith
  obtain ⟨f, u₀, v₀, hfs, huv, hft⟩ := geometric_hahn_banach_compact_closed hs1 hs2 ht1 ht2 hdisj
  set q : V → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hqdef
  have hf : ∀ z, f z = ∑ i, z i * q i := fun z => by
    have := (f : (V → ℝ) →L[ℝ] ℝ).toLinearMap.pi_apply_eq_sum_univ z
    simpa [smul_eq_mul] using this
  have hv : v₀ < 0 := by simpa using hft 0 (show (0 : V → ℝ) ∈ t from Set.mem_Ici.mpr le_rfl)
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_contra hi
    push Not at hi
    have hc : 0 ≤ v₀ / q i := le_of_lt (div_pos_of_neg_of_neg hv hi)
    have hmem : (v₀ / q i) • (fun j => if i = j then (1 : ℝ) else 0) ∈ t := by
      intro j
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [hc]
    have h := hft _ hmem
    rw [map_smul, smul_eq_mul] at h
    have : v₀ / q i * q i = v₀ := div_mul_cancel₀ _ (ne_of_lt hi)
    change v₀ < v₀ / q i * q i at h
    linarith
  -- strict negativity of `qᵀ A` in every coordinate
  have hneg : ∀ y, ∑ x, A x y * q x < u₀ := by
    intro y
    have hmem : (fun j => if y = j then (1 : ℝ) else 0) ∈ probSimplex V :=
      ⟨fun j => by by_cases h : y = j <;> simp [h], by simp⟩
    have h := hfs _ ⟨_, hmem, rfl⟩
    rw [hf] at h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_ite] using h
  -- integer rounding
  set δ : ℝ := -u₀ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  have hN' : (Fintype.card V : ℝ) < N * δ := by
    rwa [div_lt_iff₀ hδpos] at hN
  set a : V → ℕ := fun x => ⌊(N : ℝ) * q x⌋₊ + 1 with hadef
  have ha : ∀ v, 0 < a v := fun v => Nat.succ_pos _
  have hd : ∀ x, 0 ≤ (a x : ℝ) - N * q x ∧ (a x : ℝ) - N * q x ≤ 1 := by
    intro x
    have h0 : 0 ≤ (N : ℝ) * q x := mul_nonneg (Nat.cast_nonneg _) (hq x)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * q x)
    simp only [hadef, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  have hnegA : ∀ y, ∑ x, A x y * (a x : ℝ) < 0 := by
    intro y
    have e : ∑ x, A x y * (a x : ℝ) =
        N * ∑ x, A x y * q x + ∑ x, A x y * ((a x : ℝ) - N * q x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have h1 : ∑ x, A x y * ((a x : ℝ) - N * q x) ≤ Fintype.card V := by
      have : ∀ x ∈ (univ : Finset V), A x y * ((a x : ℝ) - N * q x) ≤ 1 := fun x _ =>
        (mul_le_of_le_one_left (hd x).1 (snMatrix_le_one G x y)).trans (hd x).2
      have := Finset.sum_le_sum this
      simpa using this
    have h2 : (N : ℝ) * ∑ x, A x y * q x ≤ N * u₀ :=
      mul_le_mul_of_nonneg_left (le_of_lt (hneg y)) (Nat.cast_nonneg _)
    rw [e]
    have : (N : ℝ) * u₀ = -(N * δ) := by rw [hδ]; ring
    linarith
  -- apply the ordinary theorem to the blow-up
  have hne : Nonempty (Σ v : V, Fin (a v)) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨⟨v, ⟨0, ha v⟩⟩⟩
  obtain ⟨w, hw⟩ := hS (Σ v : V, Fin (a v)) (blowup G a) (blowup_oriented hG a) hne
  rw [blowup_outNbrs, blowup_secondOutNbrs hG a ha, Finset.card_sigma, Finset.card_sigma] at hw
  simp only [Finset.card_univ, Fintype.card_fin] at hw
  have hwR : (∑ x ∈ outNbrs G w.1, (a x : ℝ)) ≤ ∑ x ∈ secondOutNbrs G w.1, (a x : ℝ) := by
    exact_mod_cast hw
  have hcomp : ∑ x, A x w.1 * (a x : ℝ) =
      ∑ x ∈ secondOutNbrs G w.1, (a x : ℝ) - ∑ x ∈ outNbrs G w.1, (a x : ℝ) := by
    simp only [hA, snMatrix, mem_secondIn_iff, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, outNbrs, Finset.sum_filter]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have := hnegA w.1
  linarith

end Reduction

/-! ## Headline theorem -/

/-- **Caccetta–Häggkvist, deficient-vertex equality case** (conditional on Seymour's
second-neighbourhood theorem, an explicit hypothesis).  Let `G` be an oriented graph on `3r`
vertices, `r ≥ 1`, in which every vertex has outdegree `r` and indegree at least `r - 1`.  If the
vertices of indegree exactly `r - 1` induce an acyclic digraph, then `G` has a directed
triangle. -/
theorem caccetta_haggkvist_deficient_acyclic (hSNC : SecondNeighbourhoodTheorem.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsOriented G) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v)
    (hacyc : InducedAcyclic G {v | indeg G v = r - 1}) : HasDirectedTriangle G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact triangle_of_reverseWeighted hG (reverseWeighted_of_SNC hSNC hG) r hr hcard hout hin hacyc

/-- **Extension beyond out-regular graphs** (conditional on Seymour's second-neighbourhood
theorem).  Let `G` be an oriented graph with positive minimum outdegree and
`2·outdeg v + indeg v ≥ |V| - 1` at every vertex; let `F` be the vertices attaining equality.  If
`G[F]` is acyclic and on each arc inside `F` the outdegree of the tail is at most that of the head,
then `G` has a directed triangle. -/
theorem caccetta_haggkvist_minOutdeg_extension (hSNC : SecondNeighbourhoodTheorem.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsOriented G) (hpos : ∀ v, 0 < outdeg G v)
    (hdeg : ∀ v, Fintype.card V - 1 ≤ 2 * outdeg G v + indeg G v)
    (hacyc : InducedAcyclic G {v | 2 * outdeg G v + indeg G v = Fintype.card V - 1})
    (hmono : ∀ a b, 2 * outdeg G a + indeg G a = Fintype.card V - 1 →
      2 * outdeg G b + indeg G b = Fintype.card V - 1 → G.Adj a b → outdeg G a ≤ outdeg G b)
    [Nonempty V] : HasDirectedTriangle G :=
  triangle_of_reverseWeighted_minOutdeg hG (reverseWeighted_of_SNC hSNC hG) hpos hdeg hacyc hmono

#print axioms CaccettaHaggkvistPartial.triangle_of_reverseWeighted
#print axioms CaccettaHaggkvistPartial.reverseWeighted_of_SNC
#print axioms CaccettaHaggkvistPartial.caccetta_haggkvist_deficient_acyclic
#print axioms CaccettaHaggkvistPartial.caccetta_haggkvist_minOutdeg_extension

end CaccettaHaggkvistPartial
