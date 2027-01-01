/-
The counting argument of
`results/erdos-gyarfas-mixed-cycle-double-covers/PROOF.md`: a fractional cycle double
cover of a cubic graph with cycle lengths five, six or at least nine, whose short cycles
are pairwise disjoint, has total weight at most `27 n / 65`.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubicCoverWeight

open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- The edges of `c` at the vertex `v`. -/
def star (c : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := c.filter fun e => v ∈ e

/-- The vertices met by `c`. -/
def verts (c : Finset (Sym2 V)) : Finset V := univ.filter fun v => (star c v).Nonempty

omit [Fintype V] [DecidableEq V] in
theorem incidence_iff (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {e : Sym2 V}
    [Fintype (G.incidenceSet v)] : e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  rw [SimpleGraph.incidenceFinset, Set.mem_toFinset]
  rfl

/-- A fractional cycle double cover of a cubic graph. A cycle is given by its edge set,
which has two or no edges at every vertex; connectedness is not needed. -/
structure Cover (G : SimpleGraph V) [DecidableRel G.Adj] (c : ι → Finset (Sym2 V))
    (w : ι → ℝ) : Prop where
  cubic : ∀ v, G.degree v = 3
  edges : ∀ i, c i ⊆ G.edgeFinset
  two : ∀ i v, v ∈ verts (c i) → #(star (c i) v) = 2
  nonneg : ∀ i, 0 ≤ w i
  double : ∀ e ∈ G.edgeFinset, ∑ i ∈ univ.filter (fun i => e ∈ c i), w i = 2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : ι → Finset (Sym2 V)} {w : ι → ℝ}

/-- The total weight of the members through `v`. -/
def through (c : ι → Finset (Sym2 V)) (w : ι → ℝ) (v : V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => v ∈ verts (c i)), w i

theorem mem_verts {s : Finset (Sym2 V)} {v : V} : v ∈ verts s ↔ (star s v).Nonempty := by
  simp [verts]

theorem star_sub (h : Cover G c w) (i : ι) (v : V) : star (c i) v ⊆ G.incidenceFinset v := by
  intro e he
  rw [star, mem_filter] at he
  rw [incidence_iff]
  exact ⟨G.mem_edgeFinset.1 (h.edges i he.1), he.2⟩

theorem card_star (h : Cover G c w) (i : ι) (v : V) :
    #(star (c i) v) = if v ∈ verts (c i) then 2 else 0 := by
  split_ifs with hv
  · exact h.two i v hv
  · rw [card_eq_zero, ← not_nonempty_iff_eq_empty, ← mem_verts]
    exact hv

/-- Every vertex carries total weight three. -/
theorem through_eq (h : Cover G c w) (v : V) : through c w v = 3 := by
  have count : ∑ e ∈ G.incidenceFinset v, ∑ i ∈ univ.filter (fun i => e ∈ c i), w i =
      2 * through c w v := by
    simp only [sum_filter]
    rw [sum_comm, through, sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (G.incidenceFinset v).filter (fun e => e ∈ c i) = star (c i) v := by
      ext e
      rw [mem_filter]
      refine ⟨fun ⟨a, b⟩ => mem_filter.2 ⟨b, ((incidence_iff G).1 a).2⟩,
        fun a => ⟨star_sub h i v a, (mem_filter.1 a).1⟩⟩
    rw [← sum_filter, this, sum_const, nsmul_eq_mul, card_star h]
    split_ifs <;> simp
  rw [sum_congr rfl fun e he => h.double e
      (G.mem_edgeFinset.2 ((incidence_iff G).1 he).1), sum_const,
    G.card_incidenceFinset_eq_degree, h.cubic] at count
  norm_num at count
  linarith

/-- The members which pass `v` without the edge `e` carry total weight one. -/
theorem turn_eq (h : Cover G c w) {v : V} {e : Sym2 V} (he : e ∈ G.incidenceFinset v) :
    ∑ i ∈ univ.filter (fun i => v ∈ verts (c i) ∧ e ∉ c i), w i = 1 := by
  have ev := (incidence_iff G).1 he
  have split := sum_filter_add_sum_filter_not (univ.filter fun i => v ∈ verts (c i))
    (fun i => e ∈ c i) w
  rw [filter_filter, filter_filter, ← through, through_eq h] at split
  have : (univ.filter fun i => v ∈ verts (c i) ∧ e ∈ c i) =
      univ.filter fun i => e ∈ c i :=
    filter_congr fun i _ => ⟨fun a => a.2, fun a =>
      ⟨mem_verts.2 ⟨e, mem_filter.2 ⟨a, ev.2⟩⟩, a⟩⟩
  rw [this, h.double e (G.mem_edgeFinset.2 ev.1)] at split
  linarith

/-- A cycle has as many vertices as edges. -/
theorem card_verts (h : Cover G c w) (i : ι) : #(verts (c i)) = #(c i) := by
  have ends : ∀ e ∈ c i, #(univ.filter fun v => v ∈ e) = 2 := by
    intro e he
    have mem := G.mem_edgeFinset.1 (h.edges i he)
    induction e with
    | _ x y =>
      have : (univ.filter fun v => v ∈ s(x, y)) = {x, y} := by ext; simp
      rw [this, card_pair mem.ne]
  have count : ∑ v, #(star (c i) v) = ∑ e ∈ c i, #(univ.filter fun v => v ∈ e) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := c i)
      (fun v e => v ∈ e)
  rw [sum_congr rfl ends, sum_congr rfl fun v _ => card_star h i v, sum_ite_mem, univ_inter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at count
  omega

/-- Weight times length, summed over vertices. -/
theorem sum_length (h : Cover G c w) (s : Finset ι) :
    ∑ i ∈ s, w i * #(c i) = ∑ v, ∑ i ∈ s.filter (fun i => v ∈ verts (c i)), w i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_verts h, mul_comm]

/-- **The weight bound.** If every member of positive weight has length five, six or at
least nine, and short members of positive weight which share a vertex are equal, then the
total weight is at most `27 n / 65`. -/
theorem weight_bound (h : Cover G c w)
    (lengths : ∀ i, 0 < w i → #(c i) = 5 ∨ #(c i) = 6 ∨ 9 ≤ #(c i))
    (disjoint : ∀ i j, 0 < w i → 0 < w j → #(c i) ≤ 6 → #(c j) ≤ 6 →
      ¬Disjoint (verts (c i)) (verts (c j)) → c i = c j) :
    65 * ∑ i, w i ≤ 27 * Fintype.card V := by
  classical
  -- discard the members of weight zero
  set P := univ.filter fun i => 0 < w i with hP
  have pos : ∀ s : Finset ι, ∑ i ∈ s.filter (fun i => 0 < w i), w i = ∑ i ∈ s, w i := by
    intro s
    refine sum_filter_of_ne fun i _ ne => lt_of_le_of_ne (h.nonneg i) ne.symm
  set A := P.filter fun i => #(c i) ≤ 6 with hA
  set L := P.filter fun i => ¬#(c i) ≤ 6 with hL
  set N := P.filter fun i => #(c i) = 9 with hN
  have memA : ∀ i ∈ A, 0 < w i ∧ #(c i) ≤ 6 := fun i hi => by
    simpa only [hA, hP, mem_filter, mem_univ, true_and] using hi
  set M := univ.filter fun v => ∃ i ∈ A, v ∈ verts (c i) with hM
  let W : V → ℝ := fun v => ∑ i ∈ A.filter (fun i => v ∈ verts (c i)), w i
  -- the short member through a marked vertex, and the third edge there
  have third : ∀ v ∈ M, ∃ i ∈ A, v ∈ verts (c i) ∧ ∃ e ∈ G.incidenceFinset v, e ∉ c i ∧
      ∀ j ∈ A, v ∈ verts (c j) → c j = c i := by
    intro v hv
    obtain ⟨i, hi, vi⟩ := (mem_filter.1 hv).2
    have lt : #(star (c i) v) < #(G.incidenceFinset v) := by
      rw [h.two i v vi, G.card_incidenceFinset_eq_degree, h.cubic]
      norm_num
    obtain ⟨e, he, ne⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨i, hi, vi, e, he, fun ec => ne (mem_filter.2 ⟨ec,
      ((incidence_iff G).1 he).2⟩), fun j hj vj => ?_⟩
    exact disjoint j i (memA j hj).1 (memA i hi).1 (memA j hj).2 (memA i hi).2
      (not_disjoint_iff.2 ⟨v, vj, vi⟩)
  have W_le : ∀ v, W v ≤ if v ∈ M then 1 else 0 := by
    intro v
    split_ifs with hv
    · obtain ⟨i, -, -, e, he, ei, same⟩ := third v hv
      refine le_of_le_of_eq (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        fun j _ _ => h.nonneg j) (turn_eq h he)
      rw [mem_filter] at hj ⊢
      exact ⟨mem_univ _, hj.2, fun ec => ei (same j hj.1 hj.2 ▸ ec)⟩
    · refine le_of_eq (sum_eq_zero fun j hj => absurd ?_ hv)
      rw [mem_filter] at hj
      exact mem_filter.2 ⟨mem_univ _, j, hj.1, hj.2⟩
  set S := ∑ i ∈ A, w i * #(c i) with hS
  have S_W : S = ∑ v, W v := sum_length h A
  have S_M : S ≤ #M := by
    rw [S_W]
    refine (sum_le_sum fun v _ => W_le v).trans_eq ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  -- every member of length nine has a defect
  set marked := A.biUnion fun i => c i with hmarked
  let Defect : V → ι → Prop := fun v j =>
    v ∈ verts (c j) ∧ (v ∈ M → #(star (c j ∩ marked) v) ≠ 1)
  have marked_star : ∀ v ∈ M, ∀ i ∈ A, v ∈ verts (c i) → star marked v = star (c i) v := by
    intro v hv i hi vi
    obtain ⟨k, -, -, -, -, -, same⟩ := third v hv
    refine Subset.antisymm (fun e he => ?_) fun e he => ?_
    · rw [star, mem_filter] at he ⊢
      obtain ⟨j, hj, ej⟩ := mem_biUnion.1 he.1
      have vj : v ∈ verts (c j) := mem_verts.2 ⟨e, mem_filter.2 ⟨ej, he.2⟩⟩
      rw [same i hi vi, ← same j hj vj]
      exact ⟨ej, he.2⟩
    · rw [star, mem_filter] at he ⊢
      exact ⟨mem_biUnion.2 ⟨i, hi, he.1⟩, he.2⟩
  have defect : ∀ j ∈ N, ∃ v, Defect v j := by
    intro j hj
    by_contra none
    push Not at none
    have one : ∀ v, #(star (c j ∩ marked) v) = if v ∈ verts (c j) then 1 else 0 := by
      intro v
      split_ifs with hv
      · by_contra ne
        exact none v ⟨hv, fun _ => ne⟩
      · rw [card_eq_zero]
        refine eq_empty_of_forall_notMem fun e he => hv (mem_verts.2 ⟨e, ?_⟩)
        rw [star, mem_filter] at he ⊢
        exact ⟨(mem_inter.1 he.1).1, he.2⟩
    have ends : ∀ e ∈ c j ∩ marked, #(univ.filter fun v => v ∈ e) = 2 := by
      intro e he
      have mem := G.mem_edgeFinset.1 (h.edges j (mem_inter.1 he).1)
      induction e with
      | _ x y =>
        have : (univ.filter fun v => v ∈ s(x, y)) = {x, y} := by ext; simp
        rw [this, card_pair mem.ne]
    have count : ∑ v, #(star (c j ∩ marked) v) =
        ∑ e ∈ c j ∩ marked, #(univ.filter fun v => v ∈ e) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := c j ∩ marked)
        (fun v e => v ∈ e)
    rw [sum_congr rfl ends, sum_congr rfl fun v _ => one v, sum_ite_mem, univ_inter,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_verts h] at count
    have nine : #(c j) = 9 := (mem_filter.1 hj).2
    omega
  -- the weight of the defects at a vertex
  have defect_le : ∀ v, ∑ j ∈ N.filter (Defect v), w j ≤
      if v ∈ M then 1 - W v else 3 := by
    intro v
    split_ifs with hv
    · obtain ⟨i, hi, vi, e, he, ei, same⟩ := third v hv
      have total := turn_eq h he
      have sub : A.filter (fun k => v ∈ verts (c k)) ∪ N.filter (Defect v) ⊆
          univ.filter fun k => v ∈ verts (c k) ∧ e ∉ c k := by
        intro k hk
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_union.1 hk with hk | hk
        · rw [mem_filter] at hk
          exact ⟨hk.2, fun ec => ei (same k hk.1 hk.2 ▸ ec)⟩
        · obtain ⟨-, vk, bad⟩ := mem_filter.1 hk
          refine ⟨vk, fun ek => bad hv ?_⟩
          -- a member which uses the third edge uses exactly one marked edge
          have eq : star (c k ∩ marked) v = star (c k) v ∩ star (c i) v := by
            rw [← marked_star v hv i hi vi]
            ext f
            simp only [star, mem_filter, mem_inter]
            tauto
          have union : star (c k) v ∪ star (c i) v = G.incidenceFinset v := by
            refine eq_of_subset_of_card_le (union_subset (star_sub h k v) (star_sub h i v)) ?_
            have strict : star (c i) v ⊂ star (c k) v ∪ star (c i) v := by
              refine (ssubset_iff_of_subset subset_union_right).2 ⟨e, mem_union_left _
                (mem_filter.2 ⟨ek, ((incidence_iff G).1 he).2⟩), fun m => ?_⟩
              exact ei (mem_filter.1 m).1
            have := card_lt_card strict
            rw [h.two i v vi] at this
            rw [G.card_incidenceFinset_eq_degree, h.cubic]
            omega
          have := card_union_add_card_inter (star (c k) v) (star (c i) v)
          rw [union, G.card_incidenceFinset_eq_degree, h.cubic, h.two k v vk,
            h.two i v vi] at this
          rw [eq]
          omega
      have apart : Disjoint (A.filter fun k => v ∈ verts (c k)) (N.filter (Defect v)) := by
        refine disjoint_left.2 fun k ha hn => ?_
        have h1 := (memA k (mem_filter.1 ha).1).2
        have h2 : #(c k) = 9 := (mem_filter.1 (mem_filter.1 hn).1).2
        omega
      have := (sum_le_sum_of_subset_of_nonneg sub fun k _ _ => h.nonneg k).trans_eq total
      rw [sum_union apart] at this
      change W v + _ ≤ 1 at this
      linarith
    · refine le_of_le_of_eq (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
        fun k _ _ => h.nonneg k) (through_eq h v)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.1⟩
  set f9 := ∑ i ∈ N, w i with hf9
  set f := ∑ i ∈ L, w i with hf
  have nine_le : f9 ≤ ∑ v, ∑ j ∈ N.filter (Defect v), w j := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨v, hv⟩ := defect j hj
    refine le_of_eq_of_le (ite_eq_left hv).symm (single_le_sum (f := fun x =>
      if Defect x j then w j else 0) (fun x _ => ?_) (mem_univ v))
    split_ifs
    exacts [h.nonneg j, le_rfl]
  have bound9 : f9 ≤ 3 * Fintype.card V - 3 * S := by
    have step : ∑ v, (if v ∈ M then 1 - W v else 3) =
        3 * Fintype.card V - 2 * #M - S := by
      have each : ∀ v, (if v ∈ M then 1 - W v else 3) =
          3 - (if v ∈ M then 2 else 0) - W v := by
        intro v
        split_ifs with hv
        · ring
        · have : W v = 0 := le_antisymm (by simpa [hv] using W_le v)
            (sum_nonneg fun j _ => h.nonneg j)
          rw [this]
          ring
      rw [sum_congr rfl fun v _ => each v, sum_sub_distrib, sum_sub_distrib, sum_ite_mem,
        univ_inter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← S_W]
      ring
    have := nine_le.trans ((sum_le_sum fun v _ => defect_le v).trans_eq step)
    linarith
  -- the total weighted length
  have total : ∑ i ∈ P, w i * #(c i) = 3 * Fintype.card V := by
    have : ∑ i ∈ P, w i * #(c i) = ∑ i, w i * #(c i) :=
      sum_filter_of_ne fun i _ ne => lt_of_le_of_ne (h.nonneg i)
        fun e => ne (by rw [← e, zero_mul])
    rw [this, sum_length h]
    change ∑ v, through c w v = _
    simp only [through_eq h, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have parts : S + ∑ i ∈ L, w i * #(c i) = 3 * Fintype.card V := by
    rw [← total]
    exact sum_filter_add_sum_filter_not P _ _
  have long9 : 9 * f ≤ ∑ i ∈ L, w i * #(c i) := by
    rw [hf, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [hL, mem_filter] at hi
    have w0 := (mem_filter.1 hi.1).2
    have : (9 : ℝ) ≤ #(c i) := by
      have : 9 ≤ #(c i) := by have := lengths i w0; omega
      exact_mod_cast this
    nlinarith
  have long10 : 10 * f - f9 ≤ ∑ i ∈ L, w i * #(c i) := by
    have N_L : N = L.filter fun i => #(c i) = 9 := by
      ext i
      simp only [hN, hL, mem_filter]
      exact ⟨fun a => ⟨⟨a.1, by omega⟩, a.2⟩, fun a => ⟨a.1.1, a.2⟩⟩
    rw [hf, hf9, N_L, sum_filter (fun i => #(c i) = 9) w, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [hL, mem_filter] at hi
    have w0 := (mem_filter.1 hi.1).2
    have len := lengths i w0
    split_ifs with nine
    · rw [nine]
      push_cast
      linarith
    · have : (10 : ℝ) ≤ #(c i) := by
        have : 10 ≤ #(c i) := by omega
        exact_mod_cast this
      nlinarith
  have short5 : 5 * ∑ i ∈ A, w i ≤ S := by
    rw [hS, mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨w0, six⟩ := memA i hi
    have : (5 : ℝ) ≤ #(c i) := by
      have : 5 ≤ #(c i) := by have := lengths i w0; omega
      exact_mod_cast this
    nlinarith
  have weights : ∑ i, w i = ∑ i ∈ A, w i + f := by
    rw [← pos univ, ← hP, hf]
    exact (sum_filter_add_sum_filter_not P _ _).symm
  rw [weights]
  rcases le_total (13 * S) (12 * Fintype.card V) with small | large
  · linarith
  · linarith

/-- The form with the Euler characteristic `χ = F - n / 2` of a cellular embedding. -/
theorem euler_bound (h : Cover G c w)
    (lengths : ∀ i, 0 < w i → #(c i) = 5 ∨ #(c i) = 6 ∨ 9 ≤ #(c i))
    (disjoint : ∀ i j, 0 < w i → 0 < w j → #(c i) ≤ 6 → #(c j) ≤ 6 →
      ¬Disjoint (verts (c i)) (verts (c j)) → c i = c j)
    {χ : ℝ} (euler : χ = ∑ i, w i - Fintype.card V / 2) :
    11 * (Fintype.card V : ℝ) ≤ -130 * χ := by
  have := weight_bound h lengths disjoint
  rw [euler]
  linarith

end CubicCoverWeight
