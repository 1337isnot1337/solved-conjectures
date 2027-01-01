import Conjectures.UniquenessThresholdSpanningTrees.Words
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sums over paths without repetitions

`path_bound` is a union bound over the paths of a random graph. The events of the vertices have
probabilities that are bounded by products of weights, and `φ` is a potential that controls the sum
over the next step. `tsum_len_le` is a bound for a sum over the group `C`.
-/

open MeasureTheory Set
open scoped ENNReal
open MinimalSpanningForests (ltr idx len idx_one idx_cons len_cons fp_cases fp_induction)

namespace UniquenessThresholdSpanningTrees

section PathSum

variable {W Ω : Type*} [DecidableEq W]

/-- A path with `n` steps from `x` to the set `T`, whose vertices are new and have the property
`E`. -/
def Ext (E : W → Set Ω) (Nb : W → Finset W) (T : Set W) : ℕ → Finset W → W → Set Ω
  | 0, _, x => {_ω | x ∈ T}
  | n + 1, F, x => ⋃ y ∈ Nb x, ⋃ (_ : y ∉ F), E y ∩ Ext E Nb T n (insert y F) y

lemma mem_Ext_of_path {E : W → Set Ω} {Nb : W → Finset W} {T : Set W} {ω : Ω} {H : SimpleGraph W}
    (hH : ∀ x y, H.Adj x y → y ∈ Nb x ∧ ω ∈ E y) {x z : W} (hz : z ∈ T) (q : H.Walk x z)
    (hq : q.IsPath) : ∀ F : Finset W, (∀ v ∈ q.support.tail, v ∉ F) → ω ∈ Ext E Nb T q.length F x := by
  induction q with
  | nil => exact fun _ _ ↦ hz
  | @cons x y z h q ih =>
    intro F hF
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hF
    obtain ⟨h1, h2⟩ := hH x y h
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    refine mem_iUnion₂.2 ⟨y, h1, mem_iUnion.2 ⟨hF y q.start_mem_support, h2,
      ih hz hq.1 _ fun v hv ↦ ?_⟩⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hF v (List.mem_of_mem_tail hv)⟩
    rintro rfl
    have := hq.1.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at this
    exact this.1 hv

variable [MeasurableSpace Ω] (μ : Measure Ω) {E : W → Set Ω} {wt φ : W → ℝ≥0∞} {Nb : W → Finset W}
  {θ : ℝ≥0∞} {T : Set W}

lemma law_Ext (hE : ∀ F : Finset W, μ (⋂ w ∈ F, E w) ≤ ∏ w ∈ F, wt w)
    (hφ : ∀ x, ∑ y ∈ Nb x, wt y * φ y ≤ θ * φ x) (hT : ∀ x ∈ T, 1 ≤ φ x) (n : ℕ) :
    ∀ (F : Finset W) (x : W), μ ((⋂ w ∈ F, E w) ∩ Ext E Nb T n F x) ≤
      (∏ w ∈ F, wt w) * (θ ^ n * φ x) := by
  induction n with
  | zero =>
    intro F x
    by_cases hx : x ∈ T
    · refine (measure_mono inter_subset_left).trans ((hE F).trans ?_)
      rw [pow_zero, one_mul]
      exact le_mul_of_one_le_right' (hT x hx)
    · have : Ext E Nb T 0 F x = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hx h
      rw [this, inter_empty, measure_empty]; exact zero_le
  | succ n ih =>
    intro F x
    have hsub : (⋂ w ∈ F, E w) ∩ Ext E Nb T (n + 1) F x ⊆ ⋃ y ∈ Nb x,
        {ω | y ∉ F ∧ ω ∈ (⋂ w ∈ insert y F, E w) ∩ Ext E Nb T n (insert y F) y} := by
      rintro ω ⟨h1, h2⟩
      obtain ⟨y, hy, h3⟩ := mem_iUnion₂.1 h2
      obtain ⟨h3, h4, h5⟩ := mem_iUnion.1 h3
      refine mem_iUnion₂.2 ⟨y, hy, h3, ?_, h5⟩
      rw [Finset.set_biInter_insert]; exact ⟨h4, h1⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hterm : ∀ y ∈ Nb x,
        μ {ω | y ∉ F ∧ ω ∈ (⋂ w ∈ insert y F, E w) ∩ Ext E Nb T n (insert y F) y} ≤
          ((∏ w ∈ F, wt w) * θ ^ n) * (wt y * φ y) := by
      intro y _
      by_cases hy : y ∈ F
      · simp [hy]
      · simp only [hy, not_false_eq_true, true_and]
        refine (ih (insert y F) y).trans (le_of_eq ?_)
        rw [Finset.prod_insert hy]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_right (hφ x) _).trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-- **The union bound over paths.** -/
theorem path_bound (hE : ∀ F : Finset W, μ (⋂ w ∈ F, E w) ≤ ∏ w ∈ F, wt w)
    (hφ : ∀ x, ∑ y ∈ Nb x, wt y * φ y ≤ θ * φ x) (hT : ∀ x ∈ T, 1 ≤ φ x) (H : Ω → SimpleGraph W)
    (hH : ∀ ω x y, (H ω).Adj x y → y ∈ Nb x ∧ ω ∈ E y) (x : W) :
    μ {ω | ω ∈ E x ∧ ∃ z ∈ T, (H ω).Reachable x z} ≤ wt x * φ x * (1 - θ)⁻¹ := by
  have hsub : {ω | ω ∈ E x ∧ ∃ z ∈ T, (H ω).Reachable x z} ⊆
      ⋃ n, (⋂ w ∈ ({x} : Finset W), E w) ∩ Ext E Nb T n {x} x := by
    rintro ω ⟨h1, z, hz, hr⟩
    obtain ⟨q, hq⟩ := hr.exists_isPath
    refine mem_iUnion.2 ⟨q.length, by simpa using h1,
      mem_Ext_of_path (hH ω) hz q hq _ fun v hv hvx ↦ ?_⟩
    rw [Finset.mem_singleton.1 hvx] at hv
    have := hq.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at this
    exact this.1 hv
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun n ↦ law_Ext μ hE hφ hT n {x} x).trans (le_of_eq ?_)))
  rw [Finset.prod_singleton, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  ring

end PathSum

/-! ## Words -/

section Words

open scoped Classical

/-- If two words begin with letters of different type, there is no cancellation. -/
lemma len_inv_mul {t : Bool} {w g : C} (hw : idx w ≠ some t) (hg : idx g = some t) :
    len (w⁻¹ * g) = len w + len g := by
  induction w using fp_induction generalizing t g with
  | h1 => rw [inv_one, one_mul, len_one, zero_add]
  | h2 i m w hm hi ih =>
    rw [idx_cons hm hi] at hw
    have h1 : idx g ≠ some i := by rw [hg]; exact fun h ↦ hw h.symm
    rw [mul_inv_rev, mul_assoc, ← map_inv, ih hi (idx_cons (inv_ne_one.2 hm) h1),
      len_cons (inv_ne_one.2 hm) h1, len_cons hm hi]
    omega

/-- If `c` and `c'` are in different parts at a node, then the path from `c` to `c'` passes through
this node. -/
lemma len_le_of_pt_ne {t : Bool} {c c' : C} (h : pt t c ≠ pt t c') : len c ≤ len (c⁻¹ * c') := by
  have key : ∀ c : C, ∃ w, idx w ≠ some t ∧ c = ltr t (pt t c) * w := fun c ↦ by
    refine ⟨ltr t (pt t c)⁻¹ * c, fun h ↦ pt_ne_one_iff.2 h ?_, ?_⟩
    · rw [pt_ltr_mul, inv_mul_cancel]
    · rw [map_inv, mul_inv_cancel_left]
  obtain ⟨w, hw, h1⟩ := key c
  obtain ⟨w', hw', h1'⟩ := key c'
  have hne : (pt t c)⁻¹ * pt t c' ≠ 1 := fun e ↦ h (inv_mul_eq_one.1 e)
  have e : c⁻¹ * c' = w⁻¹ * (ltr t ((pt t c)⁻¹ * pt t c') * w') := by
    nth_rewrite 1 [h1, h1']
    rw [map_mul, map_inv, mul_inv_rev]; simp only [mul_assoc]
  rw [e, len_inv_mul hw (idx_cons hne hw'), len_cons hne hw']
  have := len_ltr_mul_le t (pt t c) w
  rw [← h1] at this
  omega

/-- The sum of `8 ^ (- len c)` over `C` is at most two. -/
lemma tsum_len_le : ∑' c : C, (8⁻¹ : ℝ≥0∞) ^ len c ≤ 2 := by
  have key : ∀ n, ∀ F : Finset C, (∀ c ∈ F, len c ≤ n) → ∑ c ∈ F, (8⁻¹ : ℝ≥0∞) ^ len c ≤ 2 := by
    intro n
    induction n with
    | zero =>
      intro F hF
      have : F ⊆ {1} := fun c hc ↦ Finset.mem_singleton.2 (len_eq_zero.1 (Nat.le_zero.1 (hF c hc)))
      refine (Finset.sum_le_sum_of_subset this).trans ?_
      rw [Finset.sum_singleton, len_one, pow_zero]
      exact ENNReal.one_lt_two.le
    | succ n ih =>
      intro F hF
      have hd : ∀ c : C, c ≠ 1 → ∃ q : Bool × Z3, ∃ w : C, q.2 ≠ 1 ∧ idx w ≠ some q.1 ∧
          c = ltr q.1 q.2 * w := fun c hc ↦ by
        rcases fp_cases c with h | ⟨i, m, w, h1, h2, h3⟩
        · exact (hc h).elim
        · exact ⟨(i, m), w, h1, h2, h3⟩
      choose! q w h1 h2 h3 using hd
      let Q : Finset (Bool × Z3) := Finset.univ.filter fun q ↦ q.2 ≠ 1
      have hQ : Q.card = 4 := by
        change (Finset.univ.filter fun q : Bool × Z3 ↦ q.2 ≠ 1).card = 4
        convert (by decide : (Finset.univ.filter fun q : Bool × Z3 ↦ q.2 ≠ 1).card = 4)
      have hfib : ∀ r ∈ Q, ∑ c ∈ (F.erase 1).filter (fun c ↦ q c = r), (8⁻¹ : ℝ≥0∞) ^ len c ≤
          8⁻¹ * 2 := by
        intro r _
        have hc : ∀ c ∈ (F.erase 1).filter (fun c ↦ q c = r), c ≠ 1 ∧ c ∈ F ∧ q c = r := by
          intro c hc
          rw [Finset.mem_filter, Finset.mem_erase] at hc
          exact ⟨hc.1.1, hc.1.2, hc.2⟩
        have hinj : Set.InjOn w ((F.erase 1).filter fun c ↦ q c = r : Finset C) := by
          intro c hc' d hd' e
          obtain ⟨a1, -, a2⟩ := hc c hc'
          obtain ⟨b1, -, b2⟩ := hc d hd'
          rw [h3 c a1, h3 d b1, e, a2, b2]
        calc _ = ∑ c ∈ (F.erase 1).filter (fun c ↦ q c = r), 8⁻¹ * (8⁻¹ : ℝ≥0∞) ^ len (w c) := by
              refine Finset.sum_congr rfl fun c hc' ↦ ?_
              have hne := (hc c hc').1
              nth_rewrite 1 [h3 c hne]
              rw [len_cons (h1 c hne) (h2 c hne), pow_succ']
          _ = 8⁻¹ * ∑ v ∈ ((F.erase 1).filter fun c ↦ q c = r).image w, (8⁻¹ : ℝ≥0∞) ^ len v := by
              rw [Finset.sum_image hinj, Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_right (ih _ fun v hv ↦ ?_) _
              obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hv
              obtain ⟨hne, hcF, -⟩ := hc c hc'
              have := hF c hcF
              rw [h3 c hne, len_cons (h1 c hne) (h2 c hne)] at this
              omega
      have hmaps : ∀ c ∈ F.erase 1, q c ∈ Q := fun c hc ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 c (Finset.mem_erase.1 hc).1⟩
      have h4 : ∑ c ∈ F.erase 1, (8⁻¹ : ℝ≥0∞) ^ len c ≤ 1 := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine (Finset.sum_le_card_nsmul _ _ _ hfib).trans (le_of_eq ?_)
        rw [hQ, nsmul_eq_mul, mul_left_comm, show ((4 : ℕ) : ℝ≥0∞) * 2 = 8 by norm_num]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      calc _ ≤ ∑ c ∈ insert 1 (F.erase 1), (8⁻¹ : ℝ≥0∞) ^ len c :=
            Finset.sum_le_sum_of_subset fun c hc ↦ by
              by_cases h : c = 1
              · exact h ▸ Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hc⟩)
        _ = 1 + ∑ c ∈ F.erase 1, (8⁻¹ : ℝ≥0∞) ^ len c := by
            rw [Finset.sum_insert (Finset.notMem_erase _ _), len_one, pow_zero]
        _ ≤ 1 + 1 := by gcongr
        _ = 2 := one_add_one_eq_two
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F ↦ key (F.sup len) F fun c hc ↦ Finset.le_sup (f := len) hc

end Words

end UniquenessThresholdSpanningTrees
