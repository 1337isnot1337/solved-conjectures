import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.Interval.Set.Infinite

/-!
# Cuts in the line

Two sequences of open subsets of `ℝ` such that the boundary of an earlier set of a sequence is
disjoint from the closure of every later set of the same sequence.
-/

open Set Topology

namespace WeakSelectionsMetrizable

theorem finite_frontier_biUnion_closedBall {R : Set ℝ} (hR : R.Finite) (δ : ℝ) :
    (frontier (⋃ p ∈ R, Metric.closedBall p δ)).Finite := by
  have hcl : IsClosed (⋃ p ∈ R, Metric.closedBall p δ) :=
    hR.isClosed_biUnion fun p _ => Metric.isClosed_closedBall
  refine ((hR.image fun p => p - δ).union (hR.image fun p => p + δ)).subset ?_
  intro x hx
  rw [hcl.frontier_eq] at hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx.1
  have hle : |x - p| ≤ δ := by simpa [Real.dist_eq] using hxp
  have hnlt : ¬ |x - p| < δ := by
    intro hlt
    refine hx.2 (mem_interior.2 ⟨Metric.ball p δ, ?_, Metric.isOpen_ball, ?_⟩)
    · exact Metric.ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun p =>
        Metric.closedBall p δ) hp)
    · simpa [Real.dist_eq] using hlt
  have heq : |x - p| = δ := le_antisymm hle (not_lt.1 hnlt)
  rcases abs_choice (x - p) with h | h
  · exact Or.inr ⟨p, hp, by simp only; linarith⟩
  · exact Or.inl ⟨p, hp, by simp only; linarith⟩

theorem cut_step {R S : Set ℝ} (hR : R.Finite) (hS : S.Finite) (hRS : Disjoint R S) {a b : ℝ}
    (hab : a < b) : ∃ K L : Set ℝ, IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧ R ⊆ interior K ∧
      S ⊆ interior L ∧ (K ∩ Ioo a b).Nonempty ∧ (L ∩ Ioo a b).Nonempty ∧
      (frontier K).Finite ∧ (frontier L).Finite := by
  obtain ⟨r, hr, hrn⟩ := (Ioo_infinite hab).exists_notMem_finite (hR.union hS)
  obtain ⟨s, hs, hsn⟩ := (Ioo_infinite hab).exists_notMem_finite ((hR.union hS).insert r)
  have hd : Disjoint (insert r R) (insert s S) := by
    simp only [disjoint_left, mem_insert_iff, mem_union, not_or] at *
    rintro x (rfl | hx)
    · exact ⟨fun h => hsn.1 h.symm, hrn.2⟩
    · exact ⟨fun h => hsn.2.1 (h ▸ hx), hRS hx⟩
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_cthickenings (hR.insert r).isCompact (hS.insert s).isClosed
  have hsub : ∀ T : Set ℝ, (⋃ p ∈ T, Metric.closedBall p δ) ⊆ Metric.cthickening δ T :=
    fun T => iUnion₂_subset fun p hp => Metric.closedBall_subset_cthickening hp δ
  have hint : ∀ T : Set ℝ, T ⊆ interior (⋃ p ∈ T, Metric.closedBall p δ) := by
    intro T x hx
    refine mem_interior.2 ⟨Metric.ball x δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    exact Metric.ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun p =>
        Metric.closedBall p δ) hx)
  refine ⟨⋃ p ∈ insert r R, Metric.closedBall p δ, ⋃ p ∈ insert s S, Metric.closedBall p δ,
    (hR.insert r).isClosed_biUnion fun p _ => Metric.isClosed_closedBall,
    (hS.insert s).isClosed_biUnion fun p _ => Metric.isClosed_closedBall,
    hdis.mono (hsub _) (hsub _), (subset_insert _ _).trans (hint _),
    (subset_insert _ _).trans (hint _), ⟨r, interior_subset (hint _ (mem_insert _ _)), hr⟩,
    ⟨s, interior_subset (hint _ (mem_insert _ _)), hs⟩,
    finite_frontier_biUnion_closedBall (hR.insert r) δ,
    finite_frontier_biUnion_closedBall (hS.insert s) δ⟩

theorem exists_dense_intervals : ∃ J : ℕ → ℝ × ℝ, (∀ i, (J i).1 < (J i).2) ∧
    ∀ a b : ℝ, a < b → ∃ i, a < (J i).1 ∧ (J i).2 < b := by
  classical
  let e := (Denumerable.eqv (ℚ × ℚ)).symm
  refine ⟨fun i => if (e i).1 < (e i).2 then ((e i).1, (e i).2) else (0, 1), fun i => ?_,
    fun a b hab => ?_⟩
  · dsimp only
    split_ifs with h
    · exact Rat.cast_lt.2 h
    · exact zero_lt_one
  · obtain ⟨p, hp, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hpb
    refine ⟨e.symm (p, q), ?_⟩
    have : p < q := Rat.cast_lt.1 hq
    simp only [Equiv.apply_symm_apply, this, ite_true]
    exact ⟨hp, hqb⟩

/-- The two sequences of cuts. -/
theorem exists_cuts : ∃ U : Bool → ℕ → Set ℝ, (∀ k i, IsOpen (U k i)) ∧
    (∀ k i, (U k i)ᶜ.Nonempty) ∧ (∀ k i, (frontier (U k i)).Finite) ∧
    (∀ k j i, j < i → Disjoint (closure (U k i)) (frontier (U k j))) ∧
    ∀ a b : ℝ, a < b → ∃ i, (∀ k, ∃ r ∈ Ioo a b, r ∉ U k i) ∧ ∀ x, ∃ k, x ∈ U k i := by
  obtain ⟨J, hJ, hJd⟩ := exists_dense_intervals
  let St := {p : Set ℝ × Set ℝ // p.1.Finite ∧ p.2.Finite ∧ Disjoint p.1 p.2}
  choose K L hK hL hKL hRK hSL hKJ hLJ hKf hLf using
    fun (p : St) (i : ℕ) => cut_step p.2.1 p.2.2.1 p.2.2.2 (hJ i)
  let next : ℕ → St → St := fun i p => ⟨(p.1.1 ∪ frontier (K p i), p.1.2 ∪ frontier (L p i)),
    p.2.1.union (hKf p i), p.2.2.1.union (hLf p i),
    (hKL p i).mono (union_subset ((hRK p i).trans interior_subset) (hK p i).frontier_subset)
      (union_subset ((hSL p i).trans interior_subset) (hL p i).frontier_subset)⟩
  let T : ℕ → St := fun i => Nat.rec ⟨(∅, ∅), finite_empty, finite_empty, disjoint_empty _⟩ next i
  have hT : ∀ i, T (i + 1) = next i (T i) := fun i => rfl
  have h1 : ∀ j i, j < i → frontier (K (T j) j) ⊆ (T i).1.1 ∧
      frontier (L (T j) j) ⊆ (T i).1.2 := by
    intro j i hji
    induction i, Nat.succ_le_of_lt hji using Nat.le_induction with
    | base =>
      rw [Nat.succ_eq_add_one, hT]
      exact ⟨subset_union_right, subset_union_right⟩
    | succ i hi ih =>
      have := ih hi
      rw [hT]
      exact ⟨this.1.trans subset_union_left, this.2.trans subset_union_left⟩
  refine ⟨fun k i => cond k (K (T i) i)ᶜ (L (T i) i)ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) i
    exacts [(hL _ _).isOpen_compl, (hK _ _).isOpen_compl]
  · rintro (_ | _) i
    · simpa using (hLJ (T i) i).mono inter_subset_left
    · simpa using (hKJ (T i) i).mono inter_subset_left
  · rintro (_ | _) i
    · simpa using hLf (T i) i
    · simpa using hKf (T i) i
  · rintro (_ | _) j i hji
    · simp only [Bool.cond_false, closure_compl, frontier_compl]
      exact disjoint_compl_left.mono_right ((h1 j i hji).2.trans (hSL _ _))
    · simp only [Bool.cond_true, closure_compl, frontier_compl]
      exact disjoint_compl_left.mono_right ((h1 j i hji).1.trans (hRK _ _))
  · intro a b hab
    obtain ⟨i, ha, hb⟩ := hJd a b hab
    refine ⟨i, ?_, fun x => ?_⟩
    · rintro (_ | _)
      · obtain ⟨r, h, hr⟩ := hLJ (T i) i
        exact ⟨r, ⟨ha.trans hr.1, hr.2.trans hb⟩, fun hn => hn h⟩
      · obtain ⟨r, h, hr⟩ := hKJ (T i) i
        exact ⟨r, ⟨ha.trans hr.1, hr.2.trans hb⟩, fun hn => hn h⟩
    · by_cases hx : x ∈ K (T i) i
      · exact ⟨false, fun h => (hKL _ _).le_bot ⟨hx, h⟩⟩
      · exact ⟨true, hx⟩

end WeakSelectionsMetrizable
