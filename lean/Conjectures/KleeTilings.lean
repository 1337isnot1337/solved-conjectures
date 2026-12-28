import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Analytic obstruction in results/disjoint-convex-tilings/PROOF.md §§1–2
(Claude and Cinna Davis). In a real Hilbert space one can bypass the weak
compactness argument by decreasing squared distance to a test vector. The
construction of the boundary sequence and the smooth point lemma remain
geometric inputs.
-/

open Set Metric
open scoped InnerProductSpace

namespace KleeTilings

/-- The compactness step in Lemma 7, with the compact parameter space
carrying the weak topology. Only finite interpolation is needed. -/
theorem simultaneous_values {Q : Type*} [TopologicalSpace Q]
    {A : Set Q} (hA : IsCompact A) (f : ℕ → Q → ℝ) (hf : ∀ j, Continuous (f j))
    (b : ℕ → ℝ) (hfin : ∀ J : Finset ℕ, ∃ x ∈ A, ∀ j ∈ J, f j x = b j) :
    ∃ x ∈ A, ∀ j, f j x = b j := by
  let E (j : ℕ) := {x | f j x = b j}
  have hclosed : ∀ j, IsClosed (E j) := fun j => isClosed_eq (hf j) continuous_const
  have hmeet (J : Finset ℕ) : (A ∩ ⋂ j ∈ J, E j).Nonempty := by
    obtain ⟨x, hx, h⟩ := hfin J
    exact ⟨x, hx, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => h j hj⟩
  obtain ⟨x, hx, h⟩ := hA.inter_iInter_nonempty E hclosed hmeet
  exact ⟨x, hx, fun j => mem_iInter.mp h j⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- No uniform positive margin against the tail of a sequence of unit
normals is possible if every rational test direction has a nonpositive
evaluation arbitrarily late. Moving an approximate minimizer by a rational
multiple of one normal decreases squared distance by at least the squared margin. -/
theorem no_margin [Module ℚ H] [IsScalarTower ℚ ℝ H] (ν : ℕ → H) (hunit : ∀ j, ‖ν j‖ = 1)
    (D : Submodule ℚ H) (hD : ∀ j, ν j ∈ D)
    (hsteer : ∀ w ∈ D, ∀ N : ℕ, ∃ j ≥ N, ⟪w, ν j⟫_ℝ ≤ 0)
    (u : H) (q : ℚ) (hq : 0 < (q : ℝ))
    (N : ℕ) (hpos : ∀ j ≥ N, (q : ℝ) ≤ ⟪u, ν j⟫_ℝ) : False := by
  let S := (fun w : H => ‖u - w‖ ^ 2) '' (D : Set H)
  have hne : S.Nonempty := ⟨_, 0, D.zero_mem, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact sq_nonneg _
  have hlt : sInf S < sInf S + (q : ℝ) ^ 2 := lt_add_of_pos_right _ (pow_pos hq 2)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨j, hj, hneg⟩ := hsteer w hw N
  have hL : (q : ℝ) ≤ ⟪u - w, ν j⟫_ℝ := by
    rw [inner_sub_left]
    linarith [hpos j hj]
  have hmem : w + (q : ℝ) • ν j ∈ D := by
    rw [Rat.cast_smul_eq_qsmul]
    exact D.add_mem hw (D.smul_mem q (hD j))
  have hmin : sInf S ≤ ‖u - (w + (q : ℝ) • ν j)‖ ^ 2 :=
    csInf_le hbd ⟨_, hmem, rfl⟩
  rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hq.le, hunit, mul_one] at hmin
  change ‖u - w‖ ^ 2 < sInf S + (q : ℝ) ^ 2 at hwlt
  linarith [mul_le_mul_of_nonneg_left hL hq.le]

/-- Hilbert-space specialization of (2), with j+1 replacing j. -/
def Cap (C : Set H) (k v : H) (r : ℝ) (j : ℕ) : Prop :=
  ∃ t ∈ Ioc (0 : ℝ) 1, ∀ h : H, ‖h‖ ≤ (j : ℝ) + 1 →
    ⟪h, v⟫_ℝ ≤ -(1 / ((j : ℝ) + 1) / 4) →
    ∀ z ∈ ball k r, z + t • h ∈ interior C

/-- A tile containing the limit point forces all sufficiently late
normals to be strictly positive on one fixed vector. -/
theorem limit_margin {C : Set H} (hc : Convex ℝ C)
    {x u : H} (hx : x ∈ C) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hball : closedBall (x + u) a ⊆ C)
    {j : ℕ} (hu : ‖u‖ ≤ (j : ℝ)) (hj : 1 / ((j : ℝ) + 1) ≤ a)
    {B : Set H} {k v : H} {r : ℝ} (hv : ‖v‖ = 1) (hk : x ∈ ball k r)
    (hcap : Cap B k v r j) (hdis : Disjoint C (interior B)) :
    a / 2 ≤ ⟪u, v⟫_ℝ := by
  by_contra! hbad
  let h := u - a • v
  have hs : ‖a • v‖ = a := by rw [norm_smul, Real.norm_of_nonneg ha.le, hv, mul_one]
  have hb : ‖h‖ ≤ (j : ℝ) + 1 :=
    (norm_sub_le u (a • v)).trans (add_le_add hu (hs.le.trans ha1))
  have hi : ⟪h, v⟫_ℝ ≤ -(1 / ((j : ℝ) + 1) / 4) := by
    unfold h
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    linarith
  have hh : x + h ∈ C := by
    apply hball
    rw [mem_closedBall, dist_eq_norm, show x + h - (x + u) = -(a • v) by unfold h; abel,
      norm_neg, hs]
  obtain ⟨t, ht, hmove⟩ := hcap
  exact Set.disjoint_left.mp hdis (hc.add_smul_mem hx hh ⟨ht.1.le, ht.2⟩)
    (hmove h hb hi x hk)

/-- In any closed cover a regular boundary point belongs to two members.
Removing the finitely many other members from its open neighbourhood cannot
leave an open neighbourhood contained in the first member. -/
theorem regular_forces_contact {X I : Type*} [TopologicalSpace X]
    (C : I → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hcover : ∀ y, ∃ i, y ∈ C i)
    {x : X} {i : I} (hx : x ∈ frontier (C i)) {U : Set X} (hU : IsOpen U)
    (hux : x ∈ U) (hfin : {j | (U ∩ C j).Nonempty}.Finite) :
    ∃ j, j ≠ i ∧ x ∈ C i ∩ C j := by
  have hxi : x ∈ C i := (hclosed i).closure_eq ▸ (frontier_subset_closure hx)
  let J := {j | (U ∩ C j).Nonempty ∧ j ≠ i}
  have hf : J.Finite := hfin.subset fun _ h => h.1
  let A := ⋃ j ∈ J, C j
  have hA : IsClosed A := hf.isClosed_biUnion fun j _ => hclosed j
  by_contra h
  have hnot : x ∉ A := by
    intro he
    obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp he
    exact h ⟨j, hj.2, hxi, hmem⟩
  have hsub : U ∩ Aᶜ ⊆ C i := by
    intro y hy
    obtain ⟨j, hj⟩ := hcover y
    by_cases he : j = i
    · exact he ▸ hj
    · exact (hy.2 (mem_iUnion₂.mpr ⟨j, ⟨⟨y, hy.1, hj⟩, he⟩, hj⟩)).elim
  exact hx.2 (mem_interior.mpr ⟨U ∩ Aᶜ, hsub, hU.inter hA.isOpen_compl, hux, hnot⟩)

/-- A disjoint closed cover can have no regular boundary points. -/
theorem not_disjoint_of_regular {X I : Type*} [TopologicalSpace X]
    (C : I → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hcover : ∀ y, ∃ i, y ∈ C i)
    {x : X} {i : I} (hx : x ∈ frontier (C i)) {U : Set X} (hU : IsOpen U)
    (hux : x ∈ U) (hfin : {j | (U ∩ C j).Nonempty}.Finite) :
    ¬ Pairwise (fun a b => Disjoint (C a) (C b)) := by
  obtain ⟨j, hj, hi, hxj⟩ := regular_forces_contact C hclosed hcover hx hU hux hfin
  exact fun hd => Set.disjoint_left.mp (hd hj) hxj hi

open Filter Topology

/-- The Hilbert-space contradiction in §2, from the boundary sequence onward.
It suffices to schedule every rational linear combination of the chosen normals.
The balls of radius s control the tail and are strictly smaller than the radii
in the smooth cap estimates. The cover need only have disjoint interiors in
the strengthened sense that no tile meets the interior of a different tile. -/
theorem no_steered_sequence [CompleteSpace H] [Module ℚ H] [IsScalarTower ℚ ℝ H]
    {I : Type*} (C : I → Set H) (hconv : ∀ i, Convex ℝ (C i))
    (hbody : ∀ i, (interior (C i)).Nonempty) (hcover : ∀ x, ∃ i, x ∈ C i)
    (hdis : ∀ i l, i ≠ l → Disjoint (C i) (interior (C l)))
    (a : ℕ → I) (ha : Function.Injective a)
    (k ν w : ℕ → H) (r s : ℕ → ℝ)
    (hunit : ∀ j, ‖ν j‖ = 1) (hcap : ∀ j, Cap (C (a j)) (k j) (ν j) (r j) j)
    (hclose : ∀ j m, j ≤ m → dist (k j) (k m) ≤ s j)
    (hsmall : ∀ j, s j < r j) (hs : Tendsto s atTop (𝓝 0))
    (hsched : ∀ d ∈ Submodule.span ℚ (range ν), ∀ N : ℕ, ∃ j ≥ N, w j = d)
    (hstep : ∀ j, ⟪w j, ν j⟫_ℝ ≤ 0 ∨ ⟪w j, ν (j + 1)⟫_ℝ < 0) : False := by
  have hseq : CauchySeq k := cauchySeq_of_le_tendsto_0' s hclose hs
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hseq
  have hlim (j : ℕ) : x ∈ ball (k j) (r j) := by
    rw [mem_ball, dist_comm]
    refine lt_of_le_of_lt ?_ (hsmall j)
    exact le_of_tendsto (tendsto_const_nhds.dist hx)
      ((eventually_ge_atTop j).mono fun m hm => hclose j m hm)
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨p, hp⟩ := hbody i
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let u := p - x
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hb : closedBall (x + u) δ ⊆ C i := by
    rw [show x + u = p by unfold u; abel]
    exact (closedBall_subset_closedBall (min_le_left ε 1)).trans hsub
  have hlate : ∃ n, ∀ j ≥ n, i ≠ a j := by
    by_cases h : ∃ l, i = a l
    · obtain ⟨l, rfl⟩ := h
      exact ⟨l+1, fun _ hj e => (Nat.ne_of_lt hj) (ha e)⟩
    · exact ⟨0, fun j _ e => h ⟨j, e⟩⟩
  obtain ⟨n, hn⟩ := hlate
  obtain ⟨m, hm⟩ := exists_nat_gt ‖u‖
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (half_pos hδ)
  refine no_margin ν hunit (Submodule.span ℚ (range ν))
    (fun j => Submodule.subset_span (mem_range_self j)) ?_ u q hq (max n (max m l)) ?_
  · intro d hd N
    obtain ⟨j, hj, rfl⟩ := hsched d hd N
    rcases hstep j with h | h
    · exact ⟨j, hj, h⟩
    · exact ⟨j + 1, hj.trans (Nat.le_succ _), h.le⟩
  · intro j hj
    obtain ⟨hjn, hjm, hjl⟩ := (show n ≤ j ∧ m ≤ j ∧ l ≤ j by
      simpa only [max_le_iff] using hj)
    have hu : ‖u‖ ≤ (j : ℝ) := hm.le.trans (Nat.cast_le.mpr hjm)
    have hfrac : 1 / ((j : ℝ) + 1) ≤ δ :=
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (l : ℝ) + 1)
        (add_le_add_left (Nat.cast_le.mpr hjl) 1)).trans hl.le
    exact hq'.le.trans (limit_margin (hconv i) hi hδ (min_le_right ε 1)
      hb hu hfrac (hunit j) (hlim j) (hcap j) (hdis i _ (hn j hjn)))

/-- There is a single scheduling rule, independent of the sequence of unit
normals. Its j-th choice uses only vectors numbered through j. Every direction
in their rational span is scheduled arbitrarily late. -/
theorem causal_schedule {H : Type*} [AddCommGroup H] [Module ℚ H] :
    ∃ W : (ℕ → H) → ℕ → H,
      (∀ (ν μ : ℕ → H) (j : ℕ), (∀ i ≤ j, ν i = μ i) → W ν j = W μ j) ∧
      (∀ ν, ∀ d ∈ Submodule.span ℚ (range ν), ∀ N : ℕ, ∃ j ≥ N, W ν j = d) := by
  obtain ⟨A, hA⟩ := exists_surjective_nat (ℕ →₀ ℚ)
  let W := fun (ν : ℕ → H) (j : ℕ) =>
    (A (Nat.unpair j).1).sum fun i q => q • (if i ≤ j then ν i else 0)
  refine ⟨W, ?_, ?_⟩
  · intro ν μ j hh
    unfold W Finsupp.sum
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ≤ j
    · simp [hi, hh i hi]
    · simp [hi]
  · intro ν d hd N
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hd
    obtain ⟨l, rfl⟩ := hA c
    let m := max N ((A l).support.sup id)
    refine ⟨Nat.pair l m, (le_max_left _ _).trans (Nat.right_le_pair l m), ?_⟩
    unfold W
    rw [Nat.unpair_pair]
    change (A l).sum _ = _
    unfold Finsupp.sum
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i ≤ (A l).support.sup id := Finset.le_sup (f := id) hi
    have him : i ≤ m := hle.trans (le_max_right _ _)
    simp [him.trans (Nat.right_le_pair l m)]

/-- Corollary 3 from the existence part of Theorem 1. Density is unnecessary.
It is enough that every nonempty union of frontiers admits a regular point. -/
theorem no_disjoint_cover_of_regularity {X I : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nontrivial I]
    (C : I → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hne : ∀ i, (C i).Nonempty) (hcover : ∀ y, ∃ i, y ∈ C i)
    (hreg : (⋃ i, frontier (C i)).Nonempty →
      ∃ x ∈ ⋃ i, frontier (C i), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        {j | (U ∩ C j).Nonempty}.Finite) :
    ¬ Pairwise (fun a b => Disjoint (C a) (C b)) := by
  intro hd
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have hboundary : (frontier (C i)).Nonempty := by
    by_contra hb
    have hopen : IsOpen (C i) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      apply mem_interior_iff_mem_nhds.mp
      by_contra hn
      exact hb ⟨x, subset_closure hx, hn⟩
    rcases isClopen_iff.mp (show IsClopen (C i) from ⟨hclosed i, hopen⟩) with h | h
    · exact (hne i).ne_empty h
    · obtain ⟨x, hx⟩ := hne j
      exact Set.disjoint_left.mp (hd hij) (show x ∈ C i by rw [h]; exact mem_univ _) hx
  obtain ⟨x, hx, U, hU, hux, hfin⟩ := hreg (hboundary.mono (subset_iUnion _ i))
  obtain ⟨l, hl⟩ := mem_iUnion.mp hx
  exact not_disjoint_of_regular C hclosed hcover hl hU hux hfin hd

end KleeTilings
