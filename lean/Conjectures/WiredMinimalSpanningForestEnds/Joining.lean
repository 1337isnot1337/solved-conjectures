import Conjectures.WiredMinimalSpanningForestEnds.Cylinders
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite components after a small increase of `p`

Lemma 1 of the written proof: if the sums (1) are finite, then almost surely `D_q[q']`
has no infinite component.

The written proof sums over the sets `S` of edges with labels in `(q, q']` that join the components
of `G[q]`. Here the sum runs over the sets of all edges inside `W` with label at most `q'`. This
gives the same factor `(q' / q) ^ (d |W| / 2)`.
-/

open MeasureTheory Set Filter Topology

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V}

/-- Condition (1) at the vertex `x`: the sum over `m` of `(q' / q) ^ (d m / 2) P(|K_q(x)| = m)` is
finite. The term for `m = 0` is zero. -/
def SumFinite (G : SimpleGraph V) (d : ℕ) (q q' : ℝ) (x : V) : Prop :=
  ∑' m : ℕ, ENNReal.ofReal ((q' / q) ^ ((d : ℝ) * m / 2)) *
    law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m} ≠ ⊤

/-- A connected locally finite graph has countably many vertices. -/
lemma countable_of_connected (hc : G.Connected) (hG : LocallyFinite G) : Countable V := by
  have h : ∀ (n : ℕ) (x : V), {y | ∃ p : G.Walk x y, p.length = n}.Finite := by
    intro n
    induction n with
    | zero =>
      refine fun x ↦ (finite_singleton x).subset ?_
      rintro y ⟨p, hp⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
    | succ n ih =>
      refine fun x ↦ ((hG x).biUnion fun u _ ↦ ih u).subset ?_
      rintro y ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | @cons _ u _ hu p =>
        exact mem_biUnion (show u ∈ G.neighborSet x from hu) ⟨p, by simpa using hp⟩
  obtain ⟨x⟩ := hc.nonempty
  rw [← countable_univ_iff]
  refine (countable_iUnion fun n ↦ (h n x).countable).mono fun y _ ↦ ?_
  obtain ⟨p⟩ := hc.preconnected x y
  exact mem_iUnion.2 ⟨p.length, p, rfl⟩

/-- The finite sets of `m` vertices that contain `x`. -/
abbrev SetsAt (x : V) (m : ℕ) := {W : Finset V // x ∈ W ∧ W.card = m}

/-- The probability of `|K_q(x)| = m` is the sum of the probabilities of `K_q(x) = W`. -/
lemma tsum_law_cluster_eq [Countable V] (hG : LocallyFinite G) (q : ℝ) (x : V) (m : ℕ) :
    ∑' W : SetsAt x m, law G {U | cluster U q x = (W : Finset V)} =
      law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m} := by
  rw [← measure_iUnion _ fun W : SetsAt x m ↦ measurableSet_cluster_eq hG q x (W : Finset V)]
  · congr 1
    ext U
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨W, hx, hm⟩, h⟩
      have h : cluster U q x = W := h
      change (cluster U q x).Finite ∧ (cluster U q x).ncard = m
      rw [h, ncard_coe_finset]
      exact ⟨W.finite_toSet, hm⟩
    · rintro ⟨hf, hm⟩
      refine ⟨⟨hf.toFinset, hf.mem_toFinset.2 (mem_cluster_self U q x), ?_⟩, hf.coe_toFinset.symm⟩
      rw [← hm, ncard_eq_toFinset_card _ hf]
  · intro W W' hne
    refine Set.disjoint_left.2 fun U h h' ↦ hne (Subtype.ext (Finset.coe_injective ?_))
    exact (mem_ofPred.1 h).symm.trans h'

/-- The event that the edges at `W` with exactly one endpoint in `W` have labels larger than `q`
and that the edges inside `W` with label at most `q'` connect `W`. -/
private def joinedEvent (hG : LocallyFinite G) (x : V) (W : Finset V) (q q' : ℝ) :
    Set (Labels G) :=
  ⋃ O ∈ connecting hG x W, box O (touching hG W) q' q

/-- An infinite component of `D_q[q']` that contains `x` contains arbitrarily large finite unions of
components of `G[q]` that contain `x` and are joined by edges with label at most `q'`. -/
private lemma exists_mem_joinedEvent (hG : LocallyFinite G) {U : Labels G} {q q' : ℝ} (hq : q ≤ q')
    {x : V} (hx : {y | (joinedGraph U q q').Reachable x y}.Infinite) (n : ℕ) :
    ∃ W : Finset V, x ∈ W ∧ n < W.card ∧ U ∈ joinedEvent hG x W q q' := by
  classical
  let H : Set V → SimpleGraph V := fun W ↦
    sub G {e | (U e : ℝ) ≤ q' ∧ ∀ v ∈ (e : Sym2 V), v ∈ W}
  have hHmono : ∀ {W W' : Set V}, W ⊆ W' → H W ≤ H W' := fun h ↦
    sub_mono fun e he ↦ ⟨he.1, fun v hv ↦ h (he.2 v hv)⟩
  have hHadj : ∀ {W : Set V} {a b : V}, (openGraph U q').Adj a b → a ∈ W → b ∈ W → (H W).Adj a b :=
    fun h ha hb ↦ ⟨h.1, h.2, fun z hz ↦ by
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [ha, hb]⟩
  have hjoin : ∀ {a b}, (cluster U q a).Finite → b ∈ cluster U q a →
      (joinedGraph U q q').Reachable a b := fun {a b} ha hb ↦ by
    refine reachable_of_mem_cluster (fun c e hc he h ↦ ?_) hb
    exact ⟨openGraph_mono U hq h, by rwa [cluster_eq_of_mem hc], by rwa [cluster_eq_of_mem he]⟩
  have hHcl : ∀ {W : Set V} {a b}, cluster U q a ⊆ W → b ∈ cluster U q a → (H W).Reachable a b :=
    fun hW hb ↦ reachable_of_mem_cluster
      (fun c e hc he h ↦ hHadj (openGraph_mono U hq h) (hW hc) (hW he)) hb
  have key : ∀ n : ℕ, ∃ W : Finset V, x ∈ W ∧ n < W.card ∧ (∀ a ∈ W, cluster U q a ⊆ W) ∧
      (∀ y ∈ W, (H W).Reachable x y) ∧ ∀ y ∈ W, (joinedGraph U q q').Reachable x y := by
    intro n
    induction n with
    | zero =>
      have hxf : (cluster U q x).Finite := by
        obtain ⟨y, hy, hne⟩ := hx.exists_notMem_finite (finite_singleton x)
        obtain ⟨p⟩ : (joinedGraph U q q').Reachable x y := hy
        cases p with
        | nil => exact (hne rfl).elim
        | cons h _ => exact h.2.1
      have hx' : x ∈ hxf.toFinset := hxf.mem_toFinset.2 (mem_cluster_self U q x)
      refine ⟨hxf.toFinset, hx', Finset.card_pos.2 ⟨x, hx'⟩, fun a ha ↦ ?_, fun y hy ↦ ?_,
        fun y hy ↦ ?_⟩
      · rw [hxf.coe_toFinset, cluster_eq_of_mem (hxf.mem_toFinset.1 ha)]
      · exact hHcl (by rw [hxf.coe_toFinset]) (hxf.mem_toFinset.1 hy)
      · exact hjoin hxf (hxf.mem_toFinset.1 hy)
    | succ n ih =>
      obtain ⟨W, hxW, hn, h1, h2, h3⟩ := ih
      obtain ⟨z, hz, hzW⟩ := hx.exists_notMem_finset W
      obtain ⟨p⟩ : (joinedGraph U q q').Reachable x z := hz
      obtain ⟨⟨⟨u, y⟩, hadj⟩, -, hu, hy⟩ := p.exists_boundary_dart (W : Set V) hxW hzW
      dsimp only at hu hy
      have hyf : (cluster U q y).Finite := hadj.2.2
      have hsub : (W : Set V) ⊆ (W ∪ hyf.toFinset : Finset V) := by
        rw [Finset.coe_union]; exact subset_union_left
      have hsub' : cluster U q y ⊆ (W ∪ hyf.toFinset : Finset V) := by
        rw [Finset.coe_union, hyf.coe_toFinset]; exact subset_union_right
      have hyc := mem_cluster_self U q y
      refine ⟨W ∪ hyf.toFinset, Finset.mem_union_left _ hxW, ?_, fun a ha ↦ ?_, fun a ha ↦ ?_,
        fun a ha ↦ ?_⟩
      · refine lt_of_le_of_lt hn (Finset.card_lt_card ⟨hsub, fun h ↦ hy ?_⟩)
        exact h (hsub' hyc)
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact (h1 a ha).trans hsub
        · rw [cluster_eq_of_mem (hyf.mem_toFinset.1 ha)]
          exact hsub'
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact (h2 a ha).mono (hHmono hsub)
        · exact (((h2 u hu).mono (hHmono hsub)).trans
            (hHadj hadj.1 (hsub hu) (hsub' hyc)).reachable).trans
              (hHcl hsub' (hyf.mem_toFinset.1 ha))
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact h3 a ha
        · exact ((h3 u hu).trans hadj.reachable).trans (hjoin hyf (hyf.mem_toFinset.1 ha))
  obtain ⟨W, hxW, hn, h1, h2, -⟩ := key n
  refine ⟨W, hxW, hn, ?_⟩
  rw [joinedEvent]
  simp only [mem_iUnion]
  refine ⟨{e ∈ inside hG W | (U e : ℝ) ≤ q'}, mem_connecting.2 ⟨Finset.filter_subset _ _,
    fun y hy ↦ (h2 y hy).mono (sub_mono fun e he ↦ ?_)⟩, fun e he ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_inside.2 he.2, he.1⟩)
  · exact (Finset.mem_filter.1 h).2
  · by_contra hle
    have hle := not_lt.1 hle
    refine h (Finset.mem_filter.2 ⟨mem_inside.2 fun z hz ↦ ?_, hle.trans hq⟩)
    obtain ⟨v, hv, hve⟩ := mem_touching.1 he
    obtain ⟨e, hadj⟩ := e
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hve)
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hv
    · exact h1 v hv (SimpleGraph.Adj.reachable ⟨hadj, hle⟩)

private lemma law_joinedEvent_le {d : ℕ} (hd : DegreeLE G d) {q q' : ℝ} (hq : 0 < q) (hqq : q ≤ q')
    (hq' : q' ≤ 1) {x : V} {W : Finset V} (hx : x ∈ W) :
    law G (joinedEvent hd.locallyFinite x W q q') ≤
      ENNReal.ofReal ((q' / q) ^ ((d : ℝ) * W.card / 2)) * law G {U | cluster U q x = W} := by
  refine law_le_mul_law_cluster_eq (hG := hd.locallyFinite) ⟨hq.le.trans hqq, hq'⟩
    ⟨hq.le, hqq.trans hq'⟩ ⟨hq.le, hqq.trans hq'⟩
    (Real.rpow_nonneg (div_nonneg (hq.le.trans hqq) hq.le) _) hx
    Subset.rfl fun k hk ↦ ?_
  have h1 : (1 : ℝ) ≤ q' / q := (one_le_div hq).2 hqq
  have h2 : (k : ℝ) ≤ (d : ℝ) * W.card / 2 := by
    have h3 := card_inside_add_card_touching_le (hG := hd.locallyFinite) (W := W) hd
    have h4 := Finset.card_le_card (inside_subset (hG := hd.locallyFinite) (W := W))
    have h5 : k + k ≤ d * W.card := by omega
    have h6 : (k : ℝ) + k ≤ d * W.card := by exact_mod_cast h5
    linarith
  have h3 : (q' / q) ^ k ≤ (q' / q) ^ ((d : ℝ) * W.card / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 h2
  have h4 : 0 ≤ q ^ k * (1 - q) ^ ((touching hd.locallyFinite W).card - k) :=
    mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (by linarith) _)
  calc q' ^ k * (1 - q) ^ ((touching hd.locallyFinite W).card - k)
      = (q' / q) ^ k * (q ^ k * (1 - q) ^ ((touching hd.locallyFinite W).card - k)) := by
        rw [div_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 h4

/-- **Lemma 1.** If the sums (1) are finite for `0 < q < q' ≤ 1`, then almost surely `D_q[q']`
has no infinite component. -/
theorem joinedGraph_finite {d : ℕ} (hc : G.Connected) (hd : DegreeLE G d) {q q' : ℝ} (hq : 0 < q)
    (hqq : q < q') (hq' : q' ≤ 1) (hs : ∀ x, SumFinite G d q q' x) :
    ∀ᵐ U ∂law G, ∀ x, {y | (joinedGraph U q q').Reachable x y}.Finite := by
  have : Countable V := countable_of_connected hc hd.locallyFinite
  rw [ae_all_iff]
  intro x
  rw [ae_iff]
  let f : ℕ → ENNReal := fun m ↦ ENNReal.ofReal ((q' / q) ^ ((d : ℝ) * m / 2)) *
    law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m}
  have hbound : ∀ n : ℕ, law G {U | ¬ {y | (joinedGraph U q q').Reachable x y}.Finite} ≤
      ∑' k, f (k + n) := fun n ↦ by
    calc law G {U | ¬ {y | (joinedGraph U q q').Reachable x y}.Finite}
        ≤ law G (⋃ k, ⋃ W : SetsAt x (k + n), joinedEvent hd.locallyFinite x W q q') := by
          refine measure_mono fun U hU ↦ ?_
          obtain ⟨W, hxW, hn, h⟩ := exists_mem_joinedEvent hd.locallyFinite hqq.le hU n
          exact mem_iUnion.2 ⟨W.card - n, mem_iUnion.2 ⟨⟨W, hxW, by omega⟩, h⟩⟩
      _ ≤ ∑' k, ∑' W : SetsAt x (k + n), law G (joinedEvent hd.locallyFinite x W q q') :=
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k ↦ measure_iUnion_le _)
      _ ≤ ∑' k, f (k + n) := by
          refine ENNReal.tsum_le_tsum fun k ↦ ?_
          simp only [f]
          rw [← tsum_law_cluster_eq hd.locallyFinite, ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun ⟨W, hxW, hW⟩ ↦ ?_
          have := law_joinedEvent_le hd hq hqq.le hq' hxW
          rwa [hW] at this
  have hlim := ENNReal.tendsto_sum_nat_add f (hs x)
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

end WiredMinimalSpanningForestEnds
