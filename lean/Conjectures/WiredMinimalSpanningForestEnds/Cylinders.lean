import Conjectures.WiredMinimalSpanningForestEnds.Forest
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The law of a finite component

For a finite set `W` of vertices that contains `x`, the event `K_q(x) = W` depends only on the
finitely many edges that have an endpoint in `W`. It is a finite disjoint union of events that say
which of these edges have a label at most `q`, and this gives a formula for its probability. The
file also bounds the number of edges inside `W` and at `W`.
-/

open MeasureTheory Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V}

/-! ## Edges at a finite set of vertices -/

lemma finite_touching (hG : LocallyFinite G) (W : Finset V) :
    {e : G.edgeSet | ∃ v ∈ W, v ∈ (e : Sym2 V)}.Finite := by
  refine (W.finite_toSet.biUnion fun v _ ↦ finite_incident hG v).subset ?_
  rintro e ⟨v, hv, he⟩
  exact mem_biUnion hv he

/-- The edges with at least one endpoint in `W`. -/
noncomputable def touching (hG : LocallyFinite G) (W : Finset V) : Finset G.edgeSet :=
  (finite_touching hG W).toFinset

open Classical in
/-- The edges with both endpoints in `W`. -/
noncomputable def inside (hG : LocallyFinite G) (W : Finset V) : Finset G.edgeSet :=
  {e ∈ touching hG W | ∀ v ∈ (e : Sym2 V), v ∈ W}

variable {hG : LocallyFinite G} {W : Finset V}

lemma mem_touching {e : G.edgeSet} : e ∈ touching hG W ↔ ∃ v ∈ W, v ∈ (e : Sym2 V) := by
  simp [touching]

lemma mem_inside {e : G.edgeSet} : e ∈ inside hG W ↔ ∀ v ∈ (e : Sym2 V), v ∈ W := by
  classical
  rw [inside, Finset.mem_filter, mem_touching, and_iff_right_iff_imp]
  obtain ⟨e, he⟩ := e
  induction e with
  | _ x y => exact fun h ↦ ⟨x, h x (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩

lemma inside_subset : inside hG W ⊆ touching hG W := by
  classical exact Finset.filter_subset _ _

lemma ncard_incident_le {d : ℕ} (hd : DegreeLE G d) (v : V) :
    {e : G.edgeSet | v ∈ (e : Sym2 V)}.ncard ≤ d := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  refine (ncard_le_ncard (t := (fun y ↦ s(v, y)) '' G.neighborSet v) ?_ ((hd v).1.image _)).trans
    ((ncard_image_le (hd v).1).trans (hd v).2)
  rintro _ ⟨⟨e, he⟩, hv, rfl⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hv)
  exact ⟨y, he, rfl⟩

/-- Twice the number of edges inside `W` plus the number of edges with exactly one endpoint in `W`
is at most `d |W|`. -/
lemma card_inside_add_card_touching_le {d : ℕ} (hd : DegreeLE G d) :
    (inside hG W).card + (touching hG W).card ≤ d * W.card := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W)
    (t := touching hG W) (fun (v : V) (e : G.edgeSet) ↦ v ∈ (e : Sym2 V))
  have h1 : ∑ v ∈ W, ((touching hG W).bipartiteAbove
      (fun (v : V) (e : G.edgeSet) ↦ v ∈ (e : Sym2 V)) v).card ≤
      d * W.card := by
    rw [mul_comm]
    refine Finset.sum_le_card_nsmul _ _ d fun v hv ↦ ?_
    refine le_trans ?_ (ncard_incident_le hd v)
    rw [← ncard_coe_finset]
    refine ncard_le_ncard ?_ ((finite_touching hG {v}).subset fun e he ↦ ⟨v, by simp, he⟩)
    intro e he
    exact (Finset.mem_filter.1 he).2
  refine le_trans ?_ (h.symm.trans_le h1)
  have h2 : (inside hG W).card + (touching hG W).card =
      ∑ e ∈ touching hG W, ((if e ∈ inside hG W then 1 else 0) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 inside_subset]
    simp
  rw [h2]
  refine Finset.sum_le_sum fun e he ↦ ?_
  obtain ⟨v, hv, hve⟩ := mem_touching.1 he
  split_ifs with hi
  · obtain ⟨e, hadj⟩ := e
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hve)
    have hne : v ≠ y := G.ne_of_adj hadj
    refine le_trans (Finset.card_pair hne).ge (Finset.card_le_card fun z hz ↦ ?_)
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rcases hz with rfl | rfl
      exacts [hv, mem_inside.1 hi _ (Sym2.mem_mk_right _ _)]
    · rcases hz with rfl | rfl
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  · exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hve⟩⟩

/-- The edges at `W` that are not inside `W` are the edges in `∂W`. -/
lemma card_touching_sub_inside :
    (touching hG W).card - (inside hG W).card = (edgeBoundary G W).ncard := by
  classical
  rw [← Finset.card_sdiff_of_subset inside_subset, ← ncard_coe_finset,
    ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  constructor
  · rintro ⟨⟨e, he⟩, h, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_touching, mem_inside] at h
    obtain ⟨⟨v, hv, hve⟩, h⟩ := h
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hve)
    refine ⟨v, hv, y, fun hy ↦ h fun z hz ↦ ?_, he, rfl⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [hv, hy]
  · rintro ⟨x, hx, y, hy, hadj, rfl⟩
    refine ⟨⟨s(x, y), hadj⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_touching, mem_inside]
    exact ⟨⟨x, hx, Sym2.mem_mk_left _ _⟩, fun h ↦ hy (h y (Sym2.mem_mk_right _ _))⟩

/-! ## Cylinder events -/

/-- The labels in `O` are at most `p` and the other labels in `T` are larger than `q`. -/
def box (O T : Finset G.edgeSet) (p q : ℝ) : Set (Labels G) :=
  {U | ∀ e ∈ T, (e ∈ O → (U e : ℝ) ≤ p) ∧ (e ∉ O → q < U e)}

open Classical in
private lemma box_eq_pi (O T : Finset G.edgeSet) (p q : ℝ) : box O T p q =
    Set.pi T fun e ↦ if e ∈ O then {u : unitInterval | (u : ℝ) ≤ p} else {u | q < (u : ℝ)} := by
  ext U
  refine forall₂_congr fun e _ ↦ ?_
  by_cases h : e ∈ O <;> simp [h]

private lemma measurable_side (O : Finset G.edgeSet) (p q : ℝ) (e : G.edgeSet)
    [Decidable (e ∈ O)] :
    MeasurableSet (if e ∈ O then {u : unitInterval | (u : ℝ) ≤ p} else {u | q < (u : ℝ)}) := by
  split_ifs
  · exact measurableSet_le measurable_subtype_coe measurable_const
  · exact measurableSet_lt measurable_const measurable_subtype_coe

lemma measurableSet_box (O T : Finset G.edgeSet) (p q : ℝ) : MeasurableSet (box O T p q) := by
  classical
  rw [box_eq_pi]
  exact MeasurableSet.pi T.countable_toSet fun e _ ↦ measurable_side O p q e

lemma law_box {O T : Finset G.edgeSet} (hO : O ⊆ T) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    law G (box O T p q) = ENNReal.ofReal (p ^ O.card * (1 - q) ^ (T.card - O.card)) := by
  classical
  have h1 : volume {u : unitInterval | (u : ℝ) ≤ p} = ENNReal.ofReal p :=
    unitInterval.volume_Iic ⟨p, hp⟩
  have h2 : volume {u : unitInterval | q < (u : ℝ)} = ENNReal.ofReal (1 - q) :=
    unitInterval.volume_Ioi ⟨q, hq⟩
  rw [box_eq_pi, law, Measure.infinitePi_pi _ fun e _ ↦ measurable_side O p q e]
  have h3 : ∀ e : G.edgeSet, volume (if e ∈ O then {u : unitInterval | (u : ℝ) ≤ p} else
      {u | q < (u : ℝ)}) = if e ∈ O then ENNReal.ofReal p else ENNReal.ofReal (1 - q) := fun e ↦ by
    split_ifs
    exacts [h1, h2]
  simp_rw [h3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hO, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hO,
    ENNReal.ofReal_mul (pow_nonneg hp.1 _), ENNReal.ofReal_pow hp.1,
    ENNReal.ofReal_pow (sub_nonneg.2 hq.2)]

/-! ## The component of `x` -/

open Classical in
/-- The sets of edges inside `W` that connect `W`. -/
noncomputable def connecting (hG : LocallyFinite G) (x : V) (W : Finset V) :
    Finset (Finset G.edgeSet) :=
  {O ∈ (inside hG W).powerset | ∀ y ∈ W, (sub G (O : Set G.edgeSet)).Reachable x y}

lemma mem_connecting {x : V} {O : Finset G.edgeSet} : O ∈ connecting hG x W ↔
    O ⊆ inside hG W ∧ ∀ y ∈ W, (sub G (O : Set G.edgeSet)).Reachable x y := by
  classical
  rw [connecting, Finset.mem_filter, Finset.mem_powerset]

lemma cluster_eq_iff {U : Labels G} {q : ℝ} {x : V} (hx : x ∈ W) :
    cluster U q x = W ↔ ∃ O ∈ connecting hG x W, U ∈ box O (touching hG W) q q := by
  classical
  constructor
  · intro h
    refine ⟨{e ∈ inside hG W | (U e : ℝ) ≤ q}, mem_connecting.2 ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro y hy
      refine reachable_of_mem_cluster (fun a b ha hb hab ↦ ?_) (h ▸ hy : y ∈ cluster U q x)
      refine ⟨hab.1, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_inside.2 fun z hz ↦ ?_, hab.2⟩)⟩
      rw [h] at ha hb
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [ha, hb]
    · intro e he
      constructor
      · exact fun h ↦ (Finset.mem_filter.1 h).2
      · intro hO
        by_contra hle
        refine hO (Finset.mem_filter.2 ⟨mem_inside.2 fun z hz ↦ ?_, not_lt.1 hle⟩)
        obtain ⟨v, hv, hve⟩ := mem_touching.1 he
        obtain ⟨e, hadj⟩ := e
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hve)
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hv
        · have hv' : v ∈ cluster U q x := h ▸ hv
          have : z ∈ cluster U q x :=
            hv'.trans (SimpleGraph.Adj.reachable ⟨hadj, not_lt.1 hle⟩)
          rwa [h] at this
  · rintro ⟨O, hO, hU⟩
    rw [mem_connecting] at hO
    refine Subset.antisymm ?_ fun y hy ↦ (hO.2 y hy).mono (sub_mono fun e he ↦ ?_)
    · intro y hy
      by_contra hyW
      obtain ⟨p⟩ : (openGraph U q).Reachable x y := hy
      obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (W : Set V) hx hyW
      have ht : (⟨s(d.fst, d.snd), d.adj.1⟩ : G.edgeSet) ∈ touching hG W :=
        mem_touching.2 ⟨d.fst, h1, Sym2.mem_mk_left _ _⟩
      refine ((hU _ ht).2 fun h ↦ h2 ?_).not_ge d.adj.2
      exact mem_inside.1 (hO.1 h) _ (Sym2.mem_mk_right _ _)
    · exact (hU e (inside_subset (hO.1 he))).1 he

private lemma disjoint_box {O O' T : Finset G.edgeSet} (hO : O ⊆ T) (hO' : O' ⊆ T) (h : O ≠ O')
    (q : ℝ) : Disjoint (box O T q q) (box O' T q q) := by
  rw [Set.disjoint_left]
  intro U h1 h2
  refine h (Finset.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩)
  · by_contra hne
    exact ((h2 e (hO he)).2 hne).not_ge ((h1 e (hO he)).1 he)
  · by_contra hne
    exact ((h1 e (hO' he)).2 hne).not_ge ((h2 e (hO' he)).1 he)

lemma cluster_eq_biUnion {q : ℝ} {x : V} (hx : x ∈ W) :
    {U : Labels G | cluster U q x = W} = ⋃ O ∈ connecting hG x W, box O (touching hG W) q q := by
  ext U
  simp only [mem_iUnion, exists_prop]
  exact cluster_eq_iff hx

lemma measurableSet_cluster_eq (hG : LocallyFinite G) (q : ℝ) (x : V) (W : Finset V) :
    MeasurableSet {U : Labels G | cluster U q x = W} := by
  by_cases hx : x ∈ W
  · rw [cluster_eq_biUnion (hG := hG) hx]
    exact Finset.measurableSet_biUnion _ fun O _ ↦ measurableSet_box O _ q q
  · convert MeasurableSet.empty
    ext U
    exact iff_of_false (fun h ↦ hx (show x ∈ (W : Set V) from h ▸ mem_cluster_self U q x)) id

/-- The probability of `K_q(x) = W`. -/
lemma law_cluster_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {x : V} (hx : x ∈ W) :
    law G {U | cluster U q x = W} = ∑ O ∈ connecting hG x W,
      ENNReal.ofReal (q ^ O.card * (1 - q) ^ ((touching hG W).card - O.card)) := by
  have hsub : ∀ O ∈ connecting hG x W, O ⊆ touching hG W := fun O hO ↦
    (mem_connecting.1 hO).1.trans inside_subset
  rw [cluster_eq_biUnion (hG := hG) hx, measure_biUnion_finset
    (fun O hO O' hO' h ↦ disjoint_box (hsub O hO) (hsub O' hO') h q)
    fun O _ ↦ measurableSet_box O _ q q]
  exact Finset.sum_congr rfl fun O hO ↦ law_box (hsub O hO) hq hq

/-- Change of measure. Let `E` be an event on which, for some `O` that connects `W`, the labels in
`O` are at most `p` and the labels of the other edges at `W` are larger than `p'`. If each summand
`p ^ k (1 - p') ^ (t - k)` is at most `a` times the summand `q ^ k (1 - q) ^ (t - k)`, then the
probability of `E` is at most `a` times the probability of `K_q(x) = W`. -/
lemma law_le_mul_law_cluster_eq {E : Set (Labels G)} {p p' q a : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) {x : V} (hx : x ∈ W)
    (hE : E ⊆ ⋃ O ∈ connecting hG x W, box O (touching hG W) p p')
    (h : ∀ k ≤ (inside hG W).card, p ^ k * (1 - p') ^ ((touching hG W).card - k) ≤
      a * (q ^ k * (1 - q) ^ ((touching hG W).card - k))) :
    law G E ≤ ENNReal.ofReal a * law G {U | cluster U q x = W} := by
  rw [law_cluster_eq (hG := hG) hq hx, Finset.mul_sum]
  refine (measure_mono hE).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun O hO ↦ ?_))
  have hO := (mem_connecting.1 hO).1
  rw [law_box (hO.trans inside_subset) hp hp', ← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (h _ (Finset.card_le_card hO))

end WiredMinimalSpanningForestEnds
