import Conjectures.WeakSelectionsMetrizable.Dimension
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.SetTheory.Cardinal.Order

/-!
# The upper bound for the dimension

For a metrizable space `X` with `dim X ≤ n` and a discrete space `D`, every subspace of
`X × D^ℕ` has dimension at most `n`. This is the part of the subspace theorem and the product
theorem for metrizable spaces that the construction needs. The proof goes through Dowker's theorem
(arbitrary open covers instead of finite ones) and Vopěnka's criterion by sequences of covers.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v w

section Dowker
variable {X : Type u} [TopologicalSpace X]

/-- Every open cover has an open refinement of order at most `n + 1`. -/
def FineCover (n : ℕ) {ι : Type v} (U : ι → Set X) : Prop :=
  ∃ (κ : Type v) (W : κ → Set X), (∀ k, IsOpen (W k)) ∧ ⋃ k, W k = univ ∧
    (∀ k, ∃ i, W k ⊆ U i) ∧ ∀ x, {k | x ∈ W k}.encard ≤ n + 1

/-- One stage of the proof of Dowker's theorem for a countable cover. -/
theorem dowker_step [NormalSpace X] {n : ℕ} (h : DimLE X n) {V : ℕ → Set X}
    (hV : ∀ j, IsOpen (V j)) (M : ℕ) (U : ℕ → Set X) (hU : ∀ j < M, IsOpen (U j))
    (hc : ∀ x, (∃ j < M, x ∈ U j) ∨ ∃ j ≥ M, x ∈ V j)
    (hord : ∀ x, {j | j < M ∧ x ∈ U j}.encard ≤ n + 1) :
    ∃ U' : ℕ → Set X, (∀ j < M + 1, IsOpen (U' j)) ∧
      (∀ x, (∃ j < M + 1, x ∈ U' j) ∨ ∃ j ≥ M + 1, x ∈ V j) ∧
      (∀ x, {j | j < M + 1 ∧ x ∈ U' j}.encard ≤ n + 1) ∧ (∀ j < M, U' j ⊆ U j) ∧
      U' M ⊆ V M ∧ ∀ j < M, U j \ closure (V M) ⊆ U' j := by
  classical
  let C : Fin (M + 2) → Set X := fun i =>
    if (i : ℕ) < M then U i else if (i : ℕ) = M then V M else ⋃ j ≥ M + 1, V j
  have hC : ∀ i, IsOpen (C i) := by
    intro i
    simp only [C]
    split_ifs with h1 h2
    exacts [hU _ h1, hV M, isOpen_biUnion fun j _ => hV j]
  have hCc : ⋃ i, C i = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    rcases hc x with ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩
    · exact ⟨⟨j, by omega⟩, by simpa [C, hj] using hx⟩
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact ⟨⟨M, by omega⟩, by simpa [C] using hx⟩
      · refine ⟨⟨M + 1, by omega⟩, ?_⟩
        have : x ∈ ⋃ j ≥ M + 1, V j := mem_iUnion₂.2 ⟨j, hj, hx⟩
        simpa [C] using this
  obtain ⟨W, w1, w2, w3, w4⟩ := h.shrink C hC hCc
  have hWM : W ⟨M, by omega⟩ ⊆ V M := by simpa [C] using w2 ⟨M, by omega⟩
  have hWlt : ∀ j (hj : j < M), W ⟨j, by omega⟩ ⊆ U j := by
    intro j hj
    simpa [C, hj] using w2 ⟨j, by omega⟩
  let U' : ℕ → Set X := fun j =>
    if hj : j < M then W ⟨j, by omega⟩ ∪ (U j \ closure (V M)) else W ⟨M, by omega⟩
  have hU'lt : ∀ j (hj : j < M), U' j = W ⟨j, by omega⟩ ∪ (U j \ closure (V M)) := by
    intro j hj
    simp only [U', dite_eq_left hj]
  have hU'M : U' M = W ⟨M, by omega⟩ := by simp [U']
  refine ⟨U', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [hU'lt j hj]
      exact (w1 _).union ((hU j hj).sdiff isClosed_closure)
    · rw [hU'M]; exact w1 _
  · intro x
    obtain ⟨⟨i, hi⟩, hx⟩ := mem_iUnion.1 (w3 ▸ mem_univ x)
    rcases lt_trichotomy i M with hiM | rfl | hiM
    · exact Or.inl ⟨i, by omega, by rw [hU'lt i hiM]; exact Or.inl hx⟩
    · exact Or.inl ⟨i, by omega, by rw [hU'M]; exact hx⟩
    · obtain rfl : i = M + 1 := by omega
      have : x ∈ ⋃ j ≥ M + 1, V j := by simpa [C] using w2 _ hx
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 this
      exact Or.inr ⟨j, hj, hx⟩
  · intro x
    by_cases hx : x ∈ closure (V M)
    · refine le_trans (encard_le_encard ?_)
        ((encard_image_le (fun i : Fin (M + 2) => (i : ℕ)) {i | x ∈ W i}).trans (w4 x))
      rintro j ⟨hj, hxj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hU'lt j hj] at hxj
        exact ⟨⟨j, by omega⟩, hxj.resolve_right fun h => h.2 hx, rfl⟩
      · rw [hU'M] at hxj
        exact ⟨⟨j, by omega⟩, hxj, rfl⟩
    · refine le_trans (encard_le_encard ?_) (hord x)
      rintro j ⟨hj, hxj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hU'lt j hj] at hxj
        exact ⟨hj, hxj.elim (fun h => hWlt j hj h) fun h => h.1⟩
      · rw [hU'M] at hxj
        exact absurd (subset_closure (hWM hxj)) hx
  · intro j hj
    rw [hU'lt j hj]
    exact union_subset (hWlt j hj) sdiff_subset
  · rw [hU'M]; exact hWM
  · intro j hj
    rw [hU'lt j hj]
    exact subset_union_right

/-- Dowker's theorem for countable locally finite covers of a normal space. -/
theorem dowker_countable [NormalSpace X] {n : ℕ} (h : DimLE X n) (O : ℕ → Set X)
    (hO : ∀ j, IsOpen (O j)) (hc : ⋃ j, O j = univ) (hlf : LocallyFinite O) :
    ∃ W : ℕ → Set X, (∀ j, IsOpen (W j)) ∧ (∀ j, W j ⊆ O j) ∧ ⋃ j, W j = univ ∧
      ∀ x, {j | x ∈ W j}.encard ≤ n + 1 := by
  obtain ⟨V, hVc, hV, hVO⟩ := exists_iUnion_eq_closure_subset hO (fun x => hlf.point_finite x) hc
  let I : ℕ → (ℕ → Set X) → Prop := fun M U => (∀ j < M, IsOpen (U j)) ∧
    (∀ x, (∃ j < M, x ∈ U j) ∨ ∃ j ≥ M, x ∈ V j) ∧
    ∀ x, {j | j < M ∧ x ∈ U j}.encard ≤ n + 1
  have step : ∀ M (U : {U // I M U}), ∃ U' : {U // I (M + 1) U}, (∀ j < M, U'.1 j ⊆ U.1 j) ∧
      U'.1 M ⊆ V M ∧ ∀ j < M, U.1 j \ closure (V M) ⊆ U'.1 j := by
    rintro M ⟨U, h1, h2, h3⟩
    obtain ⟨U', a, b, c, d⟩ := dowker_step h hV M U h1 h2 h3
    exact ⟨⟨U', a, b, c⟩, d⟩
  choose S hS1 hS2 hS3 using step
  have h0 : I 0 (fun _ => ∅) := by
    refine ⟨by simp, fun x => Or.inr ?_, by simp⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hVc ▸ mem_univ x)
    exact ⟨j, Nat.zero_le _, hj⟩
  let T : ∀ M, {U // I M U} := fun M => Nat.rec ⟨_, h0⟩ (fun M U => S M U) M
  have hT : ∀ M, T (M + 1) = S M (T M) := fun M => rfl
  have t1 : ∀ M, ∀ j < M, (T (M + 1)).1 j ⊆ (T M).1 j := fun M => by rw [hT]; exact hS1 M _
  have t2 : ∀ M, (T (M + 1)).1 M ⊆ V M := fun M => by rw [hT]; exact hS2 M _
  have t3 : ∀ M, ∀ j < M, (T M).1 j \ closure (V M) ⊆ (T (M + 1)).1 j := fun M => by
    rw [hT]; exact hS3 M _
  have anti : ∀ j M M', j < M → M ≤ M' → (T M').1 j ⊆ (T M).1 j := by
    intro j M M' hj hM
    induction M', hM using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k hk ih => exact (t1 k j (by omega)).trans ih
  let W : ℕ → Set X := fun j => ⋂ M ≥ j + 1, (T M).1 j
  have hWO : ∀ j, W j ⊆ O j := fun j x hx =>
    hVO j (subset_closure (t2 j (mem_iInter₂.1 hx (j + 1) le_rfl)))
  -- near a point the construction is constant from some stage on
  have loc : ∀ x, ∃ Q, IsOpen Q ∧ x ∈ Q ∧ ∃ M0, (∀ j, (O j ∩ Q).Nonempty → j < M0) ∧
      ∀ j M, j < M → M0 ≤ M → (T M).1 j ∩ Q ⊆ W j := by
    intro x
    obtain ⟨t, ht, hfin⟩ := hlf x
    obtain ⟨Q, hQt, hQ, hxQ⟩ := mem_nhds_iff.1 ht
    obtain ⟨m, hm⟩ := hfin.bddAbove
    have hM0 : ∀ j, (O j ∩ Q).Nonempty → j < m + 1 := fun j hj =>
      Nat.lt_succ_of_le (hm (hj.mono (inter_subset_inter_right _ hQt)))
    refine ⟨Q, hQ, hxQ, m + 1, hM0, ?_⟩
    rintro j M hjM hM y ⟨hy, hyQ⟩
    have up : ∀ M' ≥ M, y ∈ (T M').1 j := by
      intro M' hM'
      induction M', hM' using Nat.le_induction with
      | base => exact hy
      | succ k hk ih =>
        refine t3 k j (by omega) ⟨ih, fun hcl => ?_⟩
        have := hM0 k ⟨y, hVO k hcl, hyQ⟩
        omega
    refine mem_iInter₂.2 fun M' hM' => ?_
    rcases le_total M M' with h | h
    · exact up M' h
    · exact anti j M' M hM' h hy
  refine ⟨W, ?_, hWO, ?_, ?_⟩
  · intro j
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨Q, hQ, hxQ, M0, -, hloc⟩ := loc x
    have hM : j < max (j + 1) M0 := by omega
    refine Filter.mem_of_superset ((((T (max (j + 1) M0)).2.1 j hM).inter hQ).mem_nhds
      ⟨mem_iInter₂.1 hx _ (le_max_left _ _), hxQ⟩) (hloc j _ hM (le_max_right _ _))
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨Q, hQ, hxQ, M0, hM0, hloc⟩ := loc x
    rcases (T M0).2.2.1 x with ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩
    · exact mem_iUnion.2 ⟨j, hloc j M0 hj le_rfl ⟨hx, hxQ⟩⟩
    · have := hM0 j ⟨x, hVO j (subset_closure hx), hxQ⟩
      omega
  · intro x
    obtain ⟨Q, hQ, hxQ, M0, hM0, -⟩ := loc x
    refine le_trans (encard_le_encard ?_) ((T M0).2.2.2 x)
    intro j hj
    have hjM : j < M0 := hM0 j ⟨x, hWO j hj, hxQ⟩
    exact ⟨hjM, mem_iInter₂.1 hj M0 hjM⟩

/-- Dowker's theorem for metrizable spaces: if `dim X ≤ n`, then every open cover has an open
refinement of order at most `n + 1`. -/
theorem DimLE.fineCover [TopologicalSpace.MetrizableSpace X] {n : ℕ} (h : DimLE X n)
    {ι : Type v} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    FineCover n U := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => Nat.one_div_pos_of_nat
  let P : ℕ → ι → Set X := fun m i =>
    ⋃ x ∈ {x | Metric.ball x (r m) ⊆ U i ∧ ∀ j, WellOrderingRel j i → x ∉ U j},
      Metric.ball x (r m / 3)
  have hPo : ∀ m i, IsOpen (P m i) := fun m i => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hPU : ∀ m i, P m i ⊆ U i := by
    intro m i
    refine iUnion₂_subset fun x hx => (Metric.ball_subset_ball ?_).trans hx.1
    linarith [hr m]
  have hPd' : ∀ m i j x, WellOrderingRel j i → x ∈ P m i → x ∈ P m j → False := by
    intro m i j z hji hi hj
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hi
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hj
    refine hx.2 j hji (hy.1 ?_)
    rw [Metric.mem_ball] at hzx hzy ⊢
    rw [dist_comm] at hzx
    linarith [dist_triangle x z y, hr m]
  have hPd : ∀ m i j x, x ∈ P m i → x ∈ P m j → i = j := by
    intro m i j x hi hj
    rcases trichotomous_of WellOrderingRel i j with hij | hij | hij
    · exact (hPd' m j i x hij hj hi).elim
    · exact hij
    · exact (hPd' m i j x hij hi hj).elim
  have hPc : ⋃ m, ⋃ i, P m i = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hne : {i | x ∈ U i}.Nonempty := mem_iUnion.1 (hc ▸ mem_univ x)
    have wf : WellFounded (WellOrderingRel : ι → ι → Prop) :=
      WellOrderingRel.isWellOrder.wf
    have hi : x ∈ U (wf.min _ hne) := wf.min_mem _ hne
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU _) x hi
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion₂.2 ⟨m, wf.min _ hne, mem_iUnion₂.2 ⟨x, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (Metric.ball_subset_ball hm.le).trans hb
    · exact fun j hj hx => wf.not_lt_min _ hx hj
    · exact Metric.mem_ball_self (div_pos (hr m) (by norm_num))
  obtain ⟨V, hV, hVc, hVlf, hVP⟩ := precise_refinement (fun m => ⋃ i, P m i)
    (fun m => isOpen_iUnion (hPo m)) hPc
  obtain ⟨W, w1, w2, w3, w4⟩ := dowker_countable h V hV hVc hVlf
  refine ⟨ULift.{v} ℕ × ι, fun p => W p.1.down ∩ P p.1.down p.2, fun p => (w1 _).inter (hPo _ _),
    ?_, fun p => ⟨p.2, inter_subset_right.trans (hPU _ _)⟩, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 (w3 ▸ mem_univ x)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hVP m (w2 m hm))
    exact mem_iUnion.2 ⟨(⟨m⟩, i), hm, hi⟩
  · intro x
    have hinj : InjOn (fun p : ULift.{v} ℕ × ι => p.1.down)
        {p | x ∈ W p.1.down ∩ P p.1.down p.2} := by
      rintro ⟨⟨a⟩, i⟩ ha ⟨⟨b⟩, j⟩ hb hab
      obtain rfl : a = b := hab
      rw [hPd a i j x ha.2 hb.2]
    rw [← hinj.encard_image]
    refine le_trans (encard_le_encard ?_) (w4 x)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1

end Dowker

/-- A sequence of open covers of order at most `n + 1`, each refining the previous one, whose
members become uniformly small near every point. -/
structure DimSeq (X : Type u) [TopologicalSpace X] (n : ℕ) where
  /-- index sets of the covers -/
  ι : ℕ → Type v
  /-- the covers -/
  W : ∀ k, ι k → Set X
  /-- the refinement maps -/
  f : ∀ k, ι (k + 1) → ι k
  isOpen : ∀ k i, IsOpen (W k i)
  cover : ∀ k x, ∃ i, x ∈ W k i
  order : ∀ k x, {i | x ∈ W k i}.encard ≤ n + 1
  refine' : ∀ k i, W (k + 1) i ⊆ W k (f k i)
  small : ∀ x O, IsOpen O → x ∈ O → ∃ O', IsOpen O' ∧ x ∈ O' ∧ ∃ K, ∀ k ≥ K, ∀ i,
    (W k i ∩ O').Nonempty → W k i ⊆ O

section Vopenka
variable {X : Type u} [TopologicalSpace X]

/-- Vopěnka's criterion: a sequence of covers as in `DimSeq` gives `dim X ≤ n`. -/
theorem DimSeq.dimLE {n : ℕ} (S : DimSeq.{u, v} X n) : DimLE X n := by
  classical
  refine dimLE_of_shrink fun J _ U hU hc => ?_
  let small : ∀ k, S.ι k → Prop := fun k i => ∃ j, S.W k i ⊆ U j
  let O : ℕ → Set X := fun k => interior {x | ∀ i, x ∈ S.W k i → small k i}
  have hOo : ∀ k, IsOpen (O k) := fun k => isOpen_interior
  have hOs : ∀ k x, x ∈ O k → ∀ i, x ∈ S.W k i → small k i := fun k x hx => interior_subset hx
  have hsm : ∀ k i, small k (S.f k i) → small (k + 1) i := by
    rintro k i ⟨j, hj⟩
    exact ⟨j, (S.refine' k i).trans hj⟩
  have hOmono : ∀ k, O k ⊆ O (k + 1) := by
    intro k
    refine interior_mono fun x hx i hi => hsm k i (hx _ (S.refine' k i hi))
  have hOmono' : Monotone O := monotone_nat_of_le_succ hOmono
  have hOc : ∀ x, ∃ k, x ∈ O k := by
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
    obtain ⟨O', h1, h2, K, hK⟩ := S.small x (U j) (hU j) hj
    refine ⟨K, mem_interior.2 ⟨O', ?_, h1, h2⟩⟩
    exact fun y hy i hi => ⟨j, hK K le_rfl i ⟨y, hi, hy⟩⟩
  -- the root of a member
  let ρ : ∀ k, S.ι k → Σ k, S.ι k := fun k => Nat.rec (motive := fun k => S.ι k → Σ k, S.ι k)
    (fun i => ⟨0, i⟩)
    (fun k r i => if (S.W (k + 1) i ∩ O k).Nonempty then r (S.f k i) else ⟨k + 1, i⟩) k
  have ρsucc : ∀ k i, ρ (k + 1) i =
      if (S.W (k + 1) i ∩ O k).Nonempty then ρ k (S.f k i) else ⟨k + 1, i⟩ := fun k i => rfl
  have ρ1 : ∀ k i, S.W k i ⊆ S.W (ρ k i).1 (ρ k i).2 := by
    intro k
    induction k with
    | zero => exact fun i => Subset.rfl
    | succ k ih =>
      intro i
      by_cases hne : (S.W (k + 1) i ∩ O k).Nonempty
      · rw [ρsucc, ite_eq_left hne]
        exact (S.refine' k i).trans (ih _)
      · rw [ρsucc, ite_eq_right hne]
  have ρ2 : ∀ k i, small k i → small (ρ k i).1 (ρ k i).2 := by
    intro k
    induction k with
    | zero => exact fun i h => h
    | succ k ih =>
      intro i hi
      by_cases hne : (S.W (k + 1) i ∩ O k).Nonempty
      · rw [ρsucc, ite_eq_left hne]
        obtain ⟨z, hz, hzO⟩ := hne
        exact ih _ (hOs k z hzO _ (S.refine' k i hz))
      · rw [ρsucc, ite_eq_right hne]
        exact hi
  have ρ3 : ∀ j k, j ≤ k → ∀ i y, y ∈ S.W k i → y ∈ O j →
      ∃ i', y ∈ S.W j i' ∧ ρ j i' = ρ k i := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun i y hy _ => ⟨i, hy, rfl⟩
    | succ k hk ih =>
      intro i y hy hyO
      obtain ⟨i', h1, h2⟩ := ih (S.f k i) y (S.refine' k i hy) hyO
      refine ⟨i', h1, ?_⟩
      rw [h2, ρsucc, ite_eq_left ⟨y, hy, hOmono' hk hyO⟩]
  let lvl : X → ℕ := fun x => Nat.find (hOc x)
  have hl : ∀ x, x ∈ O (lvl x) := fun x => Nat.find_spec (hOc x)
  have hl' : ∀ x k, x ∈ O k → lvl x ≤ k := fun x k hx => Nat.find_min' (hOc x) hx
  have hgood : ∀ r : {r : Σ k, S.ι k // small r.1 r.2}, ∃ j, S.W r.1.1 r.1.2 ⊆ U j := fun r => r.2
  choose g hg using hgood
  let V : {r : Σ k, S.ι k // small r.1 r.2} → Set X := fun r =>
    {x | ∃ i, x ∈ S.W (lvl x) i ∧ ρ (lvl x) i = r.1}
  have hVo : ∀ r, IsOpen (V r) := by
    intro r
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨i, hi, hr⟩
    refine Filter.mem_of_superset
      (((S.isOpen _ i).inter (hOo (lvl x))).mem_nhds ⟨hi, hl x⟩) ?_
    rintro y ⟨hy, hyO⟩
    obtain ⟨i', h1, h2⟩ := ρ3 (lvl y) (lvl x) (hl' y _ hyO) i y hy (hl y)
    exact ⟨i', h1, h2.trans hr⟩
  have hVW : ∀ r, V r ⊆ S.W r.1.1 r.1.2 := by
    rintro r x ⟨i, hi, hr⟩
    rw [← hr]
    exact ρ1 _ i hi
  refine ⟨fun j => ⋃ r, ⋃ _ : g r = j, V r, fun j => isOpen_iUnion fun r =>
    isOpen_iUnion fun _ => hVo r, fun j => iUnion_subset fun r => iUnion_subset fun e =>
    e ▸ (hVW r).trans (hg r), eq_univ_of_forall fun x => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := S.cover (lvl x) x
    have hs := ρ2 _ i (hOs _ x (hl x) i hi)
    simp only [mem_iUnion]
    exact ⟨g ⟨_, hs⟩, ⟨_, hs⟩, rfl, i, hi, rfl⟩
  · by_cases hne : Nonempty J
    · let G : S.ι (lvl x) → J := fun i =>
        if hs : small (ρ (lvl x) i).1 (ρ (lvl x) i).2 then g ⟨_, hs⟩ else Classical.arbitrary J
      refine le_trans (encard_le_encard ?_)
        ((encard_image_le G _).trans (S.order (lvl x) x))
      intro j hj
      obtain ⟨r, e, i, hi, hr⟩ := by simpa only [mem_iUnion, mem_ofPred_eq, V] using hj
      refine ⟨i, hi, ?_⟩
      have hs : small (ρ (lvl x) i).1 (ρ (lvl x) i).2 := by rw [hr]; exact r.2
      simp only [G, dite_eq_left hs]
      rw [← e]
      congr 1
      exact Subtype.ext hr
    · have : IsEmpty J := not_nonempty_iff.1 hne
      simp [Set.eq_empty_of_isEmpty]

/-- A metrizable space with `dim X ≤ n` has a sequence of covers as in `DimSeq`. -/
theorem DimLE.dimSeq [TopologicalSpace.MetrizableSpace X] {n : ℕ} (h : DimLE X n) :
    Nonempty (DimSeq.{u, u} X n) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => Nat.one_div_pos_of_nat
  let Good : ℕ → (Σ ι : Type u, ι → Set X) → Prop := fun k p =>
    (∀ i, IsOpen (p.2 i)) ∧ (∀ x, ∃ i, x ∈ p.2 i) ∧ (∀ x, {i | x ∈ p.2 i}.encard ≤ n + 1) ∧
      ∀ i, ∃ y, p.2 i ⊆ Metric.ball y (r k)
  have step : ∀ k (p : {p // Good k p}), ∃ q : {q // Good (k + 1) q}, ∃ f : q.1.1 → p.1.1,
      ∀ i, q.1.2 i ⊆ p.1.2 (f i) := by
    rintro k ⟨⟨ι, W⟩, h1, h2, h3, h4⟩
    obtain ⟨κ, V, v1, v2, v3, v4⟩ := h.fineCover
      (fun q : ι × X => W q.1 ∩ Metric.ball q.2 (r (k + 1)))
      (fun q => (h1 _).inter Metric.isOpen_ball) (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := h2 x
        exact mem_iUnion.2 ⟨(i, x), hi, Metric.mem_ball_self (hr _)⟩)
    choose f hf using v3
    exact ⟨⟨⟨κ, V⟩, v1, fun x => mem_iUnion.1 (v2 ▸ mem_univ x), v4,
      fun i => ⟨(f i).2, (hf i).trans inter_subset_right⟩⟩, fun i => (f i).1,
      fun i => (hf i).trans inter_subset_left⟩
  obtain ⟨p0⟩ : Nonempty {p // Good 0 p} := by
    obtain ⟨κ, V, v1, v2, v3, v4⟩ := h.fineCover (fun x : X => Metric.ball x (r 0))
      (fun q => Metric.isOpen_ball)
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr _)⟩)
    exact ⟨⟨⟨κ, V⟩, v1, fun x => mem_iUnion.1 (v2 ▸ mem_univ x), v4, v3⟩⟩
  choose S f hf using step
  let T : ∀ k, {p // Good k p} := fun k => Nat.rec p0 (fun k p => S k p) k
  refine ⟨⟨fun k => (T k).1.1, fun k => (T k).1.2, fun k => f k (T k), fun k => (T k).2.1,
    fun k => (T k).2.2.1, fun k => (T k).2.2.2.1, fun k => hf k (T k), ?_⟩⟩
  intro x O hO hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  refine ⟨Metric.ball x (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), K, ?_⟩
  rintro k hk i ⟨z, hz, hzx⟩ w hw
  obtain ⟨y, hy⟩ := (T k).2.2.2.2 i
  have h1 := Metric.mem_ball.1 (hy hz)
  have h2 := Metric.mem_ball.1 (hy hw)
  have h3 : r k ≤ 1 / ((K : ℝ) + 1) := Nat.one_div_le_one_div hk
  refine hb (Metric.mem_ball.2 ?_)
  rw [Metric.mem_ball] at hzx
  rw [dist_comm] at h1
  linarith [dist_triangle w y x, dist_triangle y z x]

/-- Subspaces inherit sequences of covers. -/
def DimSeq.comap {Y : Type w} [TopologicalSpace Y] {n : ℕ} (S : DimSeq.{u, v} X n) {g : Y → X}
    (hg : IsInducing g) : DimSeq.{w, v} Y n where
  ι := S.ι
  W k i := g ⁻¹' S.W k i
  f := S.f
  isOpen k i := (S.isOpen k i).preimage hg.continuous
  cover k x := S.cover k (g x)
  order k x := S.order k (g x)
  refine' k i := preimage_mono (S.refine' k i)
  small x O hO hx := by
    obtain ⟨Q, hQ, rfl⟩ := hg.isOpen_iff.1 hO
    obtain ⟨O', h1, h2, K, hK⟩ := S.small (g x) Q hQ hx
    exact ⟨g ⁻¹' O', h1.preimage hg.continuous, h2, K, fun k hk i ⟨z, hz⟩ =>
      preimage_mono (hK k hk i ⟨g z, hz⟩)⟩

end Vopenka

section Cylinder
variable {D : Type v} [TopologicalSpace D] [DiscreteTopology D]

theorem isOpen_cylinder (y : ℕ → D) (m : ℕ) : IsOpen {z : ℕ → D | ∀ i < m, z i = y i} := by
  have : {z : ℕ → D | ∀ i < m, z i = y i} = ⋂ i ∈ Finset.range m, (fun z => z i) ⁻¹' {y i} := by
    ext z; simp
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

omit [DiscreteTopology D] in
theorem exists_cylinder {O : Set (ℕ → D)} (hO : IsOpen O) {y : ℕ → D} (hy : y ∈ O) :
    ∃ m, {z : ℕ → D | ∀ i < m, z i = y i} ⊆ O := by
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hO y hy
  refine ⟨I.sup id + 1, fun z hz => hI fun i hi => ?_⟩
  rw [hz i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact (hu i hi).2

/-- Products with `D^ℕ` inherit sequences of covers. -/
def DimSeq.prod {X : Type u} [TopologicalSpace X] {n : ℕ} (S : DimSeq.{u, u} X n) :
    DimSeq.{max u v, max u v} (X × (ℕ → D)) n where
  ι k := S.ι k × (Fin k → D)
  W k i := {p | p.1 ∈ S.W k i.1 ∧ ∀ j : Fin k, p.2 j = i.2 j}
  f k i := (S.f k i.1, fun j => i.2 j.castSucc)
  isOpen k i := by
    refine ((S.isOpen k i.1).preimage continuous_fst).inter ?_
    have : {p : X × (ℕ → D) | ∀ j : Fin k, p.2 j = i.2 j} =
        ⋂ j : Fin k, (fun p => p.2 j) ⁻¹' {i.2 j} := by ext; simp
    rw [show (fun p : X × (ℕ → D) => ∀ j : Fin k, p.2 j = i.2 j) =
      (· ∈ {p : X × (ℕ → D) | ∀ j : Fin k, p.2 j = i.2 j}) from rfl, this]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_discrete _).preimage ((continuous_apply _).comp continuous_snd)
  cover k x := by
    obtain ⟨i, hi⟩ := S.cover k x.1
    exact ⟨(i, fun j => x.2 j), hi, fun _ => rfl⟩
  order k x := by
    have hinj : InjOn Prod.fst {i : S.ι k × (Fin k → D) | x.1 ∈ S.W k i.1 ∧
        ∀ j : Fin k, x.2 j = i.2 j} := by
      rintro ⟨a, s⟩ ha ⟨b, t⟩ hb hab
      obtain rfl : a = b := hab
      congr 1
      funext j
      exact (ha.2 j).symm.trans (hb.2 j)
    change {i : S.ι k × (Fin k → D) | x.1 ∈ S.W k i.1 ∧ ∀ j : Fin k, x.2 j = i.2 j}.encard ≤ _
    rw [← hinj.encard_image]
    refine le_trans (encard_le_encard ?_) (S.order k x.1)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  refine' k i := fun p hp => ⟨S.refine' k i.1 hp.1, fun j => hp.2 j.castSucc⟩
  small := by
    rintro ⟨x, y⟩ O hO hx
    obtain ⟨O1, O2, h1, h2, hx1, hy2, h12⟩ := isOpen_prod_iff.1 hO x y hx
    obtain ⟨Q, q1, q2, K, hK⟩ := S.small x O1 h1 hx1
    obtain ⟨m, hm⟩ := exists_cylinder h2 hy2
    refine ⟨Q ×ˢ {z | ∀ i < m, z i = y i}, q1.prod (isOpen_cylinder y m), ⟨q2, fun _ _ => rfl⟩,
      max K m, ?_⟩
    rintro k hk ⟨i, s⟩ ⟨⟨a, b⟩, ⟨ha, hb⟩, haQ, hbm⟩ ⟨c, d⟩ ⟨hc, hd⟩
    refine h12 ⟨hK k (by omega) i ⟨a, ha, haQ⟩ hc, hm fun j hj => ?_⟩
    have e1 := hb ⟨j, by omega⟩
    have e2 := hd ⟨j, by omega⟩
    exact (e2.trans e1.symm).trans (hbm j hj)

end Cylinder

/-- The upper bound in Theorem 1: a space that embeds in `X × D^ℕ` has at most the dimension
of the metrizable space `X`. -/
theorem DimLE.of_isInducing {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {D : Type v} [TopologicalSpace D] [DiscreteTopology D]
    {E : Type w} [TopologicalSpace E]
    {g : E → X × (ℕ → D)} (hg : IsInducing g) {n : ℕ} (h : DimLE X n) : DimLE E n := by
  obtain ⟨S⟩ := h.dimSeq
  exact ((S.prod (D := D)).comap hg).dimLE

/-- Remark 2: a space with a sequence of clopen partitions (given by continuous maps to discrete
spaces) whose members together form a base has covering dimension `0`. -/
theorem covDim_eq_zero_of_partitions {X : Type u} [TopologicalSpace X] {D : ℕ → Type v}
    [∀ k, TopologicalSpace (D k)] [∀ k, DiscreteTopology (D k)] (p : ∀ k, X → D k)
    (hp : ∀ k, Continuous (p k))
    (hbase : ∀ x O, IsOpen O → x ∈ O → ∃ k, p k ⁻¹' {p k x} ⊆ O) : covDim X = 0 := by
  rw [covDim_eq_zero_iff]
  let S : DimSeq.{u, v} X 0 :=
    { ι := fun k => ∀ j : Fin k, D j
      W := fun k s => {x | ∀ j : Fin k, p j x = s j}
      f := fun k s j => s j.castSucc
      isOpen := fun k s => by
        have : {x | ∀ j : Fin k, p j x = s j} = ⋂ j : Fin k, p j ⁻¹' {s j} := by ext; simp
        rw [this]
        exact isOpen_iInter_of_finite fun j => (isOpen_discrete _).preimage (hp _)
      cover := fun k x => ⟨fun j => p j x, fun _ => rfl⟩
      order := fun k x => by
        rw [Nat.cast_zero, zero_add, encard_le_one_iff]
        intro a b ha hb
        funext j
        exact (ha j).symm.trans (hb j)
      refine' := fun k s x hx j => hx j.castSucc
      small := fun x O hO hx => by
        obtain ⟨m, hm⟩ := hbase x O hO hx
        refine ⟨p m ⁻¹' {p m x}, (isOpen_discrete _).preimage (hp m), rfl, m + 1, ?_⟩
        rintro k hk s ⟨z, hz, hzx⟩ w hw
        exact hm (((hw ⟨m, by omega⟩).trans (hz ⟨m, by omega⟩).symm).trans hzx) }
  exact S.dimLE

end WeakSelectionsMetrizable
