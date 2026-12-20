/-
Erdős–Faudree–Ordman clique-partition ratio: the lower construction.

Source: `results/erdos-faudree-ordman-clique-ratio/PROOF.md`.

For a finite simple graph `G`, `cc G` is the least number of cliques whose
edge sets cover the edges of `G`, and `cp G` is the least number of cliques
whose edge sets partition the edges of `G`.  `R n` is the maximum of
`cp G / (n ^ 2 * cc G)` over graphs on `Fin n` with at least one edge.

This file formalizes the lower half of the theorem in `PROOF.md`:

* the four-periphery construction (a clique on `3t` vertices joined to four
  mutually anticomplete cliques on `t` vertices, plus `r` isolated vertices)
  has `cc = 4` and `2 * cp ≥ 7 t ^ 2 + 11 t`;
* `R (7t) ≥ 1/56 + 11/(392 t)` for every `t ≥ 1`;
* `cp G / cc G > n ^ 2 / 56` holds for infinitely many orders `n`;
* the lower limit: for every `ε > 0`, eventually `R n ≥ 1/56 - ε`.

It also formalizes the two elementary reduction steps of the upper bound
(`cp G / (n^2 cc G) ≤ 1 / (2 cc G)` and `cc G = 1 → cp G = 1`).  The upper
bound `limsup R n ≤ 1/56` itself (profile program, rounding, finite
certificates for covers of size 2–8, and the estimate for covers of size
at least 9) is NOT formalized here.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ErdosFaudreeOrdmanCliqueRatio

set_option linter.unusedSectionVars false

open Finset

/-! ## Clique covers and clique partitions of the edge set -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F` is a family of cliques of `G` whose edge sets cover every edge of `G`. -/
def IsEdgeCliqueCover (G : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  (∀ K ∈ F, G.IsClique (K : Set V)) ∧ ∀ u v, G.Adj u v → ∃ K ∈ F, u ∈ K ∧ v ∈ K

/-- `F` is a family of cliques of `G` whose edge sets partition the edge set of
`G`: every edge lies in exactly one member of `F`. -/
def IsEdgeCliquePartition (G : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  (∀ K ∈ F, G.IsClique (K : Set V)) ∧ ∀ u v, G.Adj u v → ∃! K, K ∈ F ∧ u ∈ K ∧ v ∈ K

/-- Edge clique cover number `cc(G)`. -/
noncomputable def cc (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F, IsEdgeCliqueCover G F ∧ F.card = k}

/-- Edge clique partition number `cp(G)`. -/
noncomputable def cp (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F, IsEdgeCliquePartition G F ∧ F.card = k}

/-- The edge pairs `{u, v}` attached to the edges of `G`. -/
noncomputable def edgePairs (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact G.edgeFinset.image
    (Sym2.lift ⟨fun a b => ({a, b} : Finset V), fun a b => Finset.pair_comm a b⟩)

theorem edgePairs_partition (G : SimpleGraph V) :
    IsEdgeCliquePartition G (edgePairs G) := by
  classical
  unfold edgePairs
  refine ⟨?_, ?_⟩
  · intro K hK
    simp only [Finset.mem_image] at hK
    obtain ⟨e, he, rfl⟩ := hK
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.lift_mk, Finset.coe_insert, Finset.coe_singleton]
      exact (SimpleGraph.isClique_pair).2 (fun _ => he)
  · intro u v huv
    refine ⟨{u, v}, ⟨?_, by simp, by simp⟩, ?_⟩
    · simp only [Finset.mem_image]
      exact ⟨s(u, v), by simpa using huv, by simp⟩
    · rintro K ⟨hK, hu, hv⟩
      simp only [Finset.mem_image] at hK
      obtain ⟨e, he, rfl⟩ := hK
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
        have hne := huv.ne
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hne

theorem IsEdgeCliquePartition.isEdgeCliqueCover {G : SimpleGraph V} {F : Finset (Finset V)}
    (h : IsEdgeCliquePartition G F) : IsEdgeCliqueCover G F :=
  ⟨h.1, fun u v huv => by
    obtain ⟨K, ⟨hK, hu, hv⟩, -⟩ := h.2 u v huv
    exact ⟨K, hK, hu, hv⟩⟩

theorem cp_spec (G : SimpleGraph V) :
    ∃ F, IsEdgeCliquePartition G F ∧ F.card = cp G :=
  have h : ({k | ∃ F, IsEdgeCliquePartition G F ∧ F.card = k} : Set ℕ).Nonempty :=
    ⟨_, edgePairs G, edgePairs_partition G, rfl⟩
  Nat.sInf_mem h

theorem cc_spec (G : SimpleGraph V) :
    ∃ F, IsEdgeCliqueCover G F ∧ F.card = cc G :=
  have h : ({k | ∃ F, IsEdgeCliqueCover G F ∧ F.card = k} : Set ℕ).Nonempty :=
    ⟨_, edgePairs G, (edgePairs_partition G).isEdgeCliqueCover, rfl⟩
  Nat.sInf_mem h

theorem cp_le {G : SimpleGraph V} {F : Finset (Finset V)} (h : IsEdgeCliquePartition G F) :
    cp G ≤ F.card :=
  Nat.sInf_le ⟨F, h, rfl⟩

theorem cc_le {G : SimpleGraph V} {F : Finset (Finset V)} (h : IsEdgeCliqueCover G F) :
    cc G ≤ F.card :=
  Nat.sInf_le ⟨F, h, rfl⟩

theorem cc_pos {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) : 0 < cc G := by
  obtain ⟨F, hF, hcard⟩ := cc_spec G
  obtain ⟨e, he⟩ := hG
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨K, hK, -⟩ := hF.2 u v he
    rw [← hcard]
    exact Finset.card_pos.2 ⟨K, hK⟩

theorem cp_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    cp G ≤ G.edgeFinset.card := by
  classical
  refine (cp_le (edgePairs_partition G)).trans ?_
  unfold edgePairs
  convert Finset.card_image_le

end Defs

/-! ## Two elementary steps of the upper-bound reduction -/

/-- Partitioning into single edges: `cp G / (n^2 cc G) ≤ 1 / (2 cc G)`.  This is the
step of `PROOF.md` showing the normalized ratio vanishes when `cc → ∞`. -/
theorem cp_div_le_inv_two_cc {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.edgeSet.Nonempty) :
    (cp G : ℝ) / ((n : ℝ) ^ 2 * cc G) ≤ 1 / (2 * cc G) := by
  classical
  have hq : (0 : ℝ) < cc G := by exact_mod_cast cc_pos hG
  have hn : (1 : ℝ) ≤ n := by
    obtain ⟨e, -⟩ := hG
    induction e using Sym2.ind with
    | h u v => exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact u.elim0)
  have h1 : (cp G : ℝ) ≤ (n.choose 2 : ℕ) := by
    have := (cp_le_card_edgeFinset G).trans (G.card_edgeFinset_le_card_choose_two)
    rw [Fintype.card_fin] at this
    simpa using (show ((cp G : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) by exact_mod_cast this)
  rw [Nat.cast_choose_two] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- If one clique covers all edges, that clique alone is an edge partition. -/
theorem cp_eq_one_of_cc_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : cc G = 1) : cp G = 1 := by
  obtain ⟨F, hF, hcard⟩ := cc_spec G
  rw [h, Finset.card_eq_one] at hcard
  obtain ⟨K, rfl⟩ := hcard
  have hP : IsEdgeCliquePartition G {K} := by
    refine ⟨hF.1, fun u v huv => ?_⟩
    obtain ⟨K', hK', hu, hv⟩ := hF.2 u v huv
    rw [Finset.mem_singleton] at hK'
    subst hK'
    exact ⟨K', ⟨Finset.mem_singleton_self _, hu, hv⟩, fun L hL => Finset.mem_singleton.1 hL.1⟩
  have hle : cp G ≤ 1 := by simpa using cp_le hP
  have hpos : 0 < cp G := by
    obtain ⟨P, hP', hcardP⟩ := cp_spec G
    rcases Nat.eq_zero_or_pos (cp G) with h0 | h0
    · exfalso
      have h1 := (cc_le hP'.isEdgeCliqueCover)
      rw [hcardP, h0, ‹cc G = 1›] at h1
      exact absurd h1 (by norm_num)
    · exact h0
  omega

/-! ## The labeled four-periphery graph -/

/-- Adjacency of labels: `none` is isolated, `some 0` is the center, `some i`
(`i ≠ 0`) is periphery `i`.  The center is complete to everything labeled,
each part is a clique, distinct peripheries are anticomplete. -/
def lAdj : Option (Fin 5) → Option (Fin 5) → Bool
  | some a, some b => decide (a = 0) || decide (b = 0) || decide (a = b)
  | _, _ => false

theorem lAdj_symm : ∀ x y, lAdj x y = lAdj y x := by decide

/-- The graph on `V` defined by a labeling. -/
def LG {V : Type*} (c : V → Option (Fin 5)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ lAdj (c u) (c v) = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [lAdj_symm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Edge weights of `PROOF.md`: cross edges `1`, center edges `-1`,
peripheral edges `-2`. -/
def lw : Option (Fin 5) → Option (Fin 5) → ℤ
  | some a, some b => if a = b then (if a = 0 then -1 else -2) else
      if a = 0 ∨ b = 0 then 1 else 0
  | _, _ => 0

theorem lw_ne_zero_adj : ∀ x y, lw x y ≠ 0 → lAdj x y = true := by decide

section Labeled

variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → Option (Fin 5))

/-- Number of vertices of `K` with label `x`. -/
def m (K : Finset V) (x : Option (Fin 5)) : ℕ := (K.filter (fun v => c v = x)).card

/-- Ordered off-diagonal weight sum of a vertex set. -/
def S (K : Finset V) : ℤ :=
  ∑ u ∈ K, ∑ v ∈ K, if u = v then 0 else lw (c u) (c v)

theorem sum_fiber (K : Finset V) (g : Option (Fin 5) → ℤ) :
    ∑ u ∈ K, g (c u) = ∑ x, (m c K x : ℤ) * g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := K) (t := Finset.univ) (g := c)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2])]
  simp [m]

theorem S_eq (K : Finset V) :
    S c K = -(m c K (some 0) : ℤ) * ((m c K (some 0) : ℤ) - 1)
      - 2 * (∑ i : Fin 4, (m c K (some i.succ) : ℤ) * ((m c K (some i.succ) : ℤ) - 1))
      + 2 * (m c K (some 0) : ℤ) * (∑ i : Fin 4, (m c K (some i.succ) : ℤ)) := by
  have h1 : S c K = ∑ u ∈ K, ∑ v ∈ K, lw (c u) (c v) - ∑ u ∈ K, lw (c u) (c u) := by
    unfold S
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
      ← Finset.sum_erase_add K _ hu]
    have : K.filter (fun x => ¬u = x) = K.erase u := by
      ext x; simp [eq_comm, and_comm]
    rw [this]; ring
  have h2 : ∑ u ∈ K, ∑ v ∈ K, lw (c u) (c v)
      = ∑ x, (m c K x : ℤ) * ∑ y, (m c K y : ℤ) * lw x y := by
    rw [Finset.sum_congr rfl (fun u _ => sum_fiber c K (fun y => lw (c u) y))]
    exact sum_fiber c K (fun x => ∑ y, (m c K y : ℤ) * lw x y)
  rw [h1, h2, sum_fiber c K (fun x => lw x x)]
  simp [Fintype.sum_option, Fin.sum_univ_five, Fin.sum_univ_four, lw]
  ring

/-- Every clique has ordered weight at most `2` (unordered weight at most `1`). -/
theorem S_clique_le (K : Finset V) (hK : (LG c).IsClique (K : Set V)) : S c K ≤ 2 := by
  have hz : ∀ i j : Fin 4, i ≠ j → m c K (some i.succ) * m c K (some j.succ) = 0 := by
    intro i j hij
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne))
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne))
    rw [Finset.mem_filter] at hu hv
    have huv : u ≠ v := by
      intro h; subst h; rw [hu.2] at hv
      exact hij (Fin.succ_injective _ (Option.some_injective _ hv.2))
    have hadj := hK hu.1 hv.1 huv
    have h2 := hadj.2
    rw [hu.2, hv.2] at h2
    revert h2
    have : ∀ i j : Fin 4, i ≠ j → lAdj (some i.succ) (some j.succ) = false := by decide
    rw [this i j hij]; simp
  have hzZ : ∀ i j : Fin 4, i ≠ j →
      (m c K (some i.succ) : ℤ) * (m c K (some j.succ) : ℤ) = 0 :=
    fun i j h => by exact_mod_cast hz i j h
  rw [S_eq]
  simp only [Fin.sum_univ_four]
  set a : ℤ := (m c K (some 0) : ℤ)
  set b1 : ℤ := (m c K (some (0 : Fin 4).succ) : ℤ)
  set b2 : ℤ := (m c K (some (1 : Fin 4).succ) : ℤ)
  set b3 : ℤ := (m c K (some (2 : Fin 4).succ) : ℤ)
  set b4 : ℤ := (m c K (some (3 : Fin 4).succ) : ℤ)
  have z12 : b1 * b2 = 0 := hzZ 0 1 (by decide)
  have z13 : b1 * b3 = 0 := hzZ 0 2 (by decide)
  have z14 : b1 * b4 = 0 := hzZ 0 3 (by decide)
  have z23 : b2 * b3 = 0 := hzZ 1 2 (by decide)
  have z24 : b2 * b4 = 0 := hzZ 1 3 (by decide)
  have z34 : b3 * b4 = 0 := hzZ 2 3 (by decide)
  set b := b1 + b2 + b3 + b4 with hb
  have hsq : b1 * (b1 - 1) + b2 * (b2 - 1) + b3 * (b3 - 1) + b4 * (b4 - 1) = b * (b - 1) := by
    rw [hb]; linear_combination (-2 : ℤ) * (z12 + z13 + z14 + z23 + z24 + z34)
  have key : -a * (a - 1) - 2 * (b * (b - 1)) + 2 * a * b ≤ 2 := by
    have e1 : 0 ≤ (a - b) * (a - b - 1) := by
      rcases le_or_gt (a - b) 0 with h | h
      · nlinarith
      · nlinarith
    have e2 : 0 ≤ (b - 1) * (b - 2) := by
      rcases le_or_gt b 1 with h | h
      · nlinarith
      · nlinarith
    nlinarith
  linear_combination key - 2 * hsq

/-- Double counting: over an edge clique partition, the clique weights sum to the
total weight. -/
theorem sum_S_partition (F : Finset (Finset V)) (hF : IsEdgeCliquePartition (LG c) F) :
    ∑ K ∈ F, S c K = S c Finset.univ := by
  classical
  set g : V → V → ℤ := fun u v => if u = v then 0 else lw (c u) (c v) with hg
  have hloc : ∀ K : Finset V, S c K = ∑ u, ∑ v, if u ∈ K ∧ v ∈ K then g u v else 0 := by
    intro K
    unfold S
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun u => u ∉ K))
      (fun u hu => Finset.sum_eq_zero (fun v _ => by simp [(Finset.mem_filter.1 hu).2])),
      add_zero]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun v => v ∉ K))
      (fun v hv => by simp [(Finset.mem_filter.1 hv).2]), add_zero]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp [hu, hv, hg]
  rw [Finset.sum_congr rfl (fun K _ => hloc K), hloc Finset.univ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [Finset.mem_univ, and_self, ite_true]
  by_cases h0 : g u v = 0
  · rw [h0]; simp
  · have huv : u ≠ v := by intro h; apply h0; simp [hg, h]
    have hl : lw (c u) (c v) ≠ 0 := by simpa [hg, huv] using h0
    have hadj : (LG c).Adj u v := ⟨huv, lw_ne_zero_adj _ _ hl⟩
    obtain ⟨K0, ⟨hK0, hu0, hv0⟩, huniq⟩ := hF.2 u v hadj
    rw [Finset.sum_eq_single K0]
    · simp [hu0, hv0]
    · intro K hK hne
      rw [ite_eq_right_iff]
      intro hmem
      exact absurd (huniq K ⟨hK, hmem.1, hmem.2⟩) hne
    · intro h; exact absurd hK0 h

/-- The weight lower bound: `2 * |F| ≥ S(V)` for every edge clique partition. -/
theorem S_univ_le_two_mul_cp : S c Finset.univ ≤ 2 * (cp (LG c) : ℤ) := by
  obtain ⟨F, hF, hcard⟩ := cp_spec (LG c)
  rw [← sum_S_partition c F hF, ← hcard]
  calc ∑ K ∈ F, S c K ≤ ∑ _K ∈ F, (2 : ℤ) :=
        Finset.sum_le_sum (fun K hK => S_clique_le c K (hF.1 K hK))
    _ = 2 * (F.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The four cliques `center ∪ periphery i` cover all edges: `cc ≤ 4`. -/
theorem cc_LG_le_four : cc (LG c) ≤ 4 := by
  classical
  let K : Fin 4 → Finset V := fun i =>
    Finset.univ.filter (fun v => c v = some 0 ∨ c v = some i.succ)
  have hcov : IsEdgeCliqueCover (LG c) (Finset.univ.image K) := by
    refine ⟨?_, ?_⟩
    · intro L hL
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hL
      obtain ⟨i, rfl⟩ := hL
      intro u hu v hv huv
      simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      have : ∀ i : Fin 4, ∀ x y : Option (Fin 5), (x = some 0 ∨ x = some i.succ) →
          (y = some 0 ∨ y = some i.succ) → lAdj x y = true := by decide
      exact ⟨huv, this i _ _ hu hv⟩
    · intro u v huv
      have : ∀ x y : Option (Fin 5), lAdj x y = true →
          ∃ i : Fin 4, (x = some 0 ∨ x = some i.succ) ∧ (y = some 0 ∨ y = some i.succ) := by
        decide
      obtain ⟨i, hi⟩ := this _ _ huv.2
      exact ⟨K i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [K, hi.1],
        by simp [K, hi.2]⟩
  refine (cc_le hcov).trans ?_
  exact Finset.card_image_le.trans (by simp)

/-- A clique meets at most one periphery, so four cliques are needed. -/
theorem four_le_cc_LG (z : V) (hz : c z = some 0) (p : Fin 4 → V)
    (hp : ∀ i, c (p i) = some i.succ) : 4 ≤ cc (LG c) := by
  classical
  obtain ⟨F, hF, hcard⟩ := cc_spec (LG c)
  have hadj : ∀ i, (LG c).Adj z (p i) := by
    intro i
    refine ⟨fun h => ?_, ?_⟩
    · have := hp i; rw [← h, hz] at this
      exact Fin.succ_ne_zero i (Option.some_injective _ this).symm
    · rw [hz, hp i]
      have : ∀ i : Fin 4, lAdj (some 0) (some i.succ) = true := by decide
      exact this i
  choose K hK hzK hpK using fun i => hF.2 z (p i) (hadj i)
  have hinj : Function.Injective K := by
    intro i j hij
    by_contra hne
    have hpp : p i ≠ p j := by
      intro h
      have := hp i; rw [h, hp j] at this
      exact hne (Fin.succ_injective _ (Option.some_injective _ this)).symm
    have hcl := hF.1 (K i) (hK i) (hpK i) (by rw [hij]; exact hpK j) hpp
    have h2 := hcl.2
    rw [hp i, hp j] at h2
    have : ∀ i j : Fin 4, i ≠ j → lAdj (some i.succ) (some j.succ) = false := by decide
    rw [this i j hne] at h2
    exact absurd h2 (by simp)
  rw [← hcard]
  calc 4 = (Finset.univ.image K).card := by
        rw [Finset.card_image_of_injective _ hinj]; simp
    _ ≤ F.card := Finset.card_le_card (fun L hL => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hL
        obtain ⟨i, rfl⟩ := hL; exact hK i)

end Labeled

/-! ## The construction on `Fin (7t + r)` -/

/-- Part sizes: `r` isolated vertices, `3t` central vertices, `t` in each periphery. -/
def N (t r : ℕ) : Option (Fin 5) → ℕ
  | none => r
  | some a => if a = 0 then 3 * t else t

/-- Model vertex type. -/
abbrev W (t r : ℕ) := Σ x : Option (Fin 5), Fin (N t r x)

theorem card_W (t r : ℕ) : Fintype.card (W t r) = 7 * t + r := by
  rw [Fintype.card_sigma, Fintype.sum_option, Fin.sum_univ_five]
  have hf : ∀ (k : ℕ) (inst : Fintype (Fin k)), @Fintype.card (Fin k) inst = k :=
    fun k inst => by convert Fintype.card_fin k
  rw [hf, hf, hf, hf, hf, hf]
  simp [N]
  ring

/-- The labeling of `Fin (7t + r)` transported from the model type. -/
noncomputable def lab (t r : ℕ) : Fin (7 * t + r) → Option (Fin 5) :=
  fun u => ((Fintype.equivFinOfCardEq (card_W t r)).symm u).1

/-- The four-periphery graph on `Fin (7t + r)`: a clique on `3t` central vertices,
complete to four mutually anticomplete cliques of size `t`, plus `r` isolated
vertices. -/
noncomputable def G (t r : ℕ) : SimpleGraph (Fin (7 * t + r)) := LG (lab t r)

theorem m_lab (t r : ℕ) (x : Option (Fin 5)) :
    m (lab t r) Finset.univ x = N t r x := by
  classical
  set e := (Fintype.equivFinOfCardEq (card_W t r)).symm
  unfold m lab
  have h1 : (Finset.univ.filter fun u : Fin (7 * t + r) => (e u).1 = x)
      = (Finset.univ.filter fun v : W t r => v.1 = x).map e.symm.toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨e u, h, by simp⟩
    · rintro ⟨v, hv, rfl⟩; simpa using hv
  have h2 : (Finset.univ.filter fun v : W t r => v.1 = x)
      = (Finset.univ : Finset (Fin (N t r x))).map ⟨Sigma.mk x, sigma_mk_injective⟩ := by
    ext ⟨y, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, h⟩; exact (congrArg Sigma.fst h).symm
  rw [h1, Finset.card_map, h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem S_G (t r : ℕ) : S (lab t r) Finset.univ = 7 * (t : ℤ) ^ 2 + 11 * t := by
  rw [S_eq]
  simp only [m_lab, Fin.sum_univ_four]
  simp [N]
  ring

/-- **Construction, partition bound.** `2 cp ≥ 7t² + 11t`. -/
theorem cp_G_ge (t r : ℕ) : 7 * t ^ 2 + 11 * t ≤ 2 * cp (G t r) := by
  have := S_univ_le_two_mul_cp (lab t r)
  rw [S_G] at this
  unfold G
  exact_mod_cast this

/-- **Construction, cover number.** `cc = 4` for `t ≥ 1`. -/
theorem cc_G_eq_four (t r : ℕ) (ht : 1 ≤ t) : cc (G t r) = 4 := by
  refine le_antisymm (cc_LG_le_four _) ?_
  set e := (Fintype.equivFinOfCardEq (card_W t r))
  have hN : ∀ i : Fin 4, 0 < N t r (some i.succ) := by
    intro i; simp [N]; omega
  refine four_le_cc_LG (lab t r) (e ⟨some 0, ⟨0, by simp [N]; omega⟩⟩) (by simp [lab, e])
    (fun i => e ⟨some i.succ, ⟨0, hN i⟩⟩) (fun i => by simp [lab, e])

theorem G_edgeSet_nonempty (t r : ℕ) (ht : 1 ≤ t) : (G t r).edgeSet.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h4 := cc_G_eq_four t r ht
  have h0 : cc (G t r) = 0 := by
    have hcov : IsEdgeCliqueCover (G t r) ∅ := by
      refine ⟨by simp, fun u v huv => ?_⟩
      have : s(u, v) ∈ (G t r).edgeSet := huv
      rw [h] at this; exact absurd this (Set.notMem_empty _)
    simpa using cc_le hcov
  omega

/-! ## The ratio `R n` and the lower-bound theorems -/

/-- `R n = max { cp(G) / (n² cc(G)) : G a simple graph on `n` vertices with an edge }`.
(The set is finite, so the supremum is a maximum.) -/
noncomputable def R (n : ℕ) : ℝ :=
  sSup ((fun H : SimpleGraph (Fin n) => (cp H : ℝ) / ((n : ℝ) ^ 2 * cc H)) ''
    {H | H.edgeSet.Nonempty})

theorem le_R {n : ℕ} (H : SimpleGraph (Fin n)) (hH : H.edgeSet.Nonempty) :
    (cp H : ℝ) / ((n : ℝ) ^ 2 * cc H) ≤ R n :=
  le_csSup ((Set.toFinite _).bddAbove) ⟨H, hH, rfl⟩

theorem ratio_G_ge (t r : ℕ) (ht : 1 ≤ t) :
    (7 * (t : ℝ) ^ 2 + 11 * t) / 8 ≤ (cp (G t r) : ℝ) / cc (G t r) := by
  rw [cc_G_eq_four t r ht]
  have := cp_G_ge t r
  have h : (7 * (t : ℝ) ^ 2 + 11 * t) ≤ 2 * (cp (G t r) : ℝ) := by exact_mod_cast this
  push_cast
  linarith

/-- The construction in `R`: `R (7t + r) ≥ (7t² + 11t) / (8 (7t + r)²)`. -/
theorem R_ge_construction (t r : ℕ) (ht : 1 ≤ t) :
    (7 * (t : ℝ) ^ 2 + 11 * t) / (8 * (7 * (t : ℝ) + r) ^ 2) ≤ R (7 * t + r) := by
  have key := le_R (G t r) (G_edgeSet_nonempty t r ht)
  rw [cc_G_eq_four t r ht] at key
  have h : (7 * (t : ℝ) ^ 2 + 11 * t) ≤ 2 * (cp (G t r) : ℝ) := by exact_mod_cast cp_G_ge t r
  generalize (cp (G t r) : ℝ) = y at key h
  refine le_trans ?_ key
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hnR : ((7 * t + r : ℕ) : ℝ) = 7 * (t : ℝ) + r := by push_cast; ring
  rw [hnR, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [sq_nonneg (7 * (t : ℝ) + r)]

/-- **Main lower bound** `R_{7t} ≥ 1/56 + 11/(392 t)` for every `t ≥ 1`. -/
theorem R_seven_mul_ge (t : ℕ) (ht : 1 ≤ t) :
    1 / 56 + 11 / (392 * (t : ℝ)) ≤ R (7 * t) := by
  have key := R_ge_construction t 0 ht
  simp only [Nat.cast_zero, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  field_simp
  ring

/-- **Strict endpoint.** `cp(G)/cc(G) > n²/56` holds for infinitely many orders `n`
(already at every `n = 7t`, `t ≥ 1`). -/
theorem strict_infinitely_many :
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      (n : ℝ) ^ 2 / 56 < (cp H : ℝ) / cc H}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  refine ⟨7 * (a + 1) + 0, ⟨G (a + 1) 0, G_edgeSet_nonempty _ _ (by omega), ?_⟩, by omega⟩
  refine lt_of_lt_of_le ?_ (ratio_G_ge (a + 1) 0 (by omega))
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  push_cast
  have e : (7 * ((a : ℝ) + 1) + 0) ^ 2 / 56 = 7 * ((a : ℝ) + 1) ^ 2 / 8 := by ring
  rw [e]
  linarith

/-- **Lower limit at all orders** (padding with isolated vertices):
for every `ε > 0`, `R n ≥ 1/56 - ε` for all sufficiently large `n`. -/
theorem R_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, 1 / 56 - ε ≤ R n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (12 / (56 * ε))
  rw [Filter.eventually_atTop]
  refine ⟨M + 7, fun n hn => ?_⟩
  set t := n / 7
  set r := n % 7
  have hn' : n = 7 * t + r := (Nat.div_add_mod n 7).symm
  have ht : 1 ≤ t := by omega
  have hr : r < 7 := Nat.mod_lt _ (by norm_num)
  have key := le_R (G t r) (G_edgeSet_nonempty t r ht)
  rw [cc_G_eq_four t r ht] at key
  have hcp : (7 * (t : ℝ) ^ 2 + 11 * t) ≤ 2 * (cp (G t r) : ℝ) := by exact_mod_cast cp_G_ge t r
  have hR : R n = R (7 * t + r) := by rw [← hn']
  rw [hR]
  refine le_trans ?_ key
  have hnR : ((7 * t + r : ℕ) : ℝ) = 7 * (t : ℝ) + r := by push_cast; ring
  rw [hnR]
  have hrR : (r : ℝ) ≤ 6 := by exact_mod_cast (by omega : r ≤ 6)
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have htp : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hnM : (M : ℝ) + 7 ≤ 7 * (t : ℝ) + r := by
    have : M + 7 ≤ 7 * t + r := by omega
    exact_mod_cast this
  set x : ℝ := 7 * (t : ℝ) + r with hx
  have hxpos : 0 < x := by positivity
  have hεx : 12 ≤ 56 * ε * x := by
    have h1 : 12 / (56 * ε) < x := by linarith [show (0 : ℝ) ≤ M from by positivity]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  -- target: 1/56 - ε ≤ cp / (x^2 * 4)
  rw [le_div_iff₀ (by positivity)]
  have h7t : x - 6 ≤ 7 * t := by linarith
  have hsq : (x - 6) ^ 2 ≤ 49 * (t : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Combined statement of the formalized part of the theorem in `PROOF.md`:
the sharp lower bound with its strict endpoint and the lower limit `1/56`. -/
theorem lower_half :
    (∀ t : ℕ, 1 ≤ t → 1 / 56 + 11 / (392 * (t : ℝ)) ≤ R (7 * t)) ∧
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      (n : ℝ) ^ 2 / 56 < (cp H : ℝ) / cc H}.Infinite ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, 1 / 56 - ε ≤ R n) :=
  ⟨R_seven_mul_ge, strict_infinitely_many, R_eventually_ge⟩

end ErdosFaudreeOrdmanCliqueRatio

