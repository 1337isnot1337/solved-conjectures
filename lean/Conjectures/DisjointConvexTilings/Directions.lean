module

public import Conjectures.DisjointConvexTilings.Basic
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Weakly compact sets of directions and Lemma 7

`Directions H` says that `H 0 ⊆ H 1 ⊆ …` are weakly compact sets whose union is a dense linear
subspace. Every weakly compactly generated space has such a sequence. It plays the part of the
sets `n K` in the written proof, but its members need not be convex, so no theorem of
Krein and Šmulian and no factorization through a reflexive space is needed.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An increasing sequence of weakly compact sets whose union is a dense linear subspace. -/
structure Directions (H : ℕ → Set X) : Prop where
  compact : ∀ n, IsWeaklyCompact (H n)
  mono : Monotone H
  zero_mem : ∀ n, (0 : X) ∈ H n
  add : ∀ m n, ∃ p, ∀ x ∈ H m, ∀ y ∈ H n, x + y ∈ H p
  smul : ∀ (c : ℝ) (n : ℕ), ∀ x ∈ H n, ∃ p, c • x ∈ H p
  dense : Dense (⋃ n, H n)

/-- Iterated sumsets of the balanced hull of `K ∪ {0}`. -/
def dirs (K : Set X) : ℕ → Set X
  | 0 => Icc (-1 : ℝ) 1 • insert 0 K
  | n + 1 => dirs K n + dirs K n

lemma dirs_compact {K : Set X} (hK : IsWeaklyCompact K) (n : ℕ) : IsWeaklyCompact (dirs K n) := by
  induction n with
  | zero =>
    have h0 : IsCompact (toWeakSpace ℝ X '' insert 0 K) := by
      rw [image_insert_eq]; exact hK.insert _
    have := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).smul_set h0
    rw [IsWeaklyCompact, dirs, ← image2_smul, image_image2]
    rw [← image2_smul, image2_image_right] at this
    simpa using this
  | succ n ih =>
    rw [IsWeaklyCompact, dirs, image_add]
    exact ih.add ih

lemma zero_mem_dirs (K : Set X) (n : ℕ) : (0 : X) ∈ dirs K n := by
  induction n with
  | zero => exact ⟨0, by simp, 0, by simp, by simp⟩
  | succ n ih => exact ⟨0, ih, 0, ih, by simp⟩

lemma dirs_mono (K : Set X) : Monotone (dirs K) :=
  monotone_nat_of_le_succ fun n x hx => ⟨x, hx, 0, zero_mem_dirs K n, by simp⟩

lemma dirs_balanced (K : Set X) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    ∀ x ∈ dirs K n, c • x ∈ dirs K n := by
  induction n with
  | zero =>
    rintro _ ⟨a, ha, y, hy, rfl⟩
    refine ⟨c * a, ?_, y, hy, by simp [mul_smul]⟩
    rw [mem_Icc, ← abs_le] at ha
    rw [mem_Icc, ← abs_le, abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg a]
  | succ n ih =>
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ih x hx, _, ih y hy, by simp⟩

lemma directions_dirs {K : Set X} (hK : IsWeaklyCompact K)
    (hd : closure (Submodule.span ℝ K : Set X) = univ) : Directions (dirs K) := by
  have hadd : ∀ m n, ∀ x ∈ dirs K m, ∀ y ∈ dirs K n, x + y ∈ dirs K (max m n + 1) :=
    fun m n x hx y hy => ⟨x, dirs_mono K (le_max_left _ _) hx, y,
      dirs_mono K (le_max_right _ _) hy, rfl⟩
  have hsmul : ∀ (c : ℝ) (n : ℕ), ∀ x ∈ dirs K n, ∃ p, c • x ∈ dirs K p := by
    intro c n x hx
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt |c| (one_lt_two (α := ℝ))
    have h1 : ∀ m : ℕ, ∀ y ∈ dirs K n, (2 : ℝ) ^ m • y ∈ dirs K (n + m) := by
      intro m y hy
      induction m with
      | zero => simpa using hy
      | succ m ih => exact ⟨_, ih, _, ih, by rw [pow_succ', mul_smul, two_smul]⟩
    refine ⟨n + m, ?_⟩
    have h2 := h1 m _ (dirs_balanced K n (c := c / 2 ^ m) (by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ m by positivity)]
      exact (div_le_one (by positivity)).2 hm.le) x hx)
    rwa [smul_smul, mul_div_cancel₀ _ (by positivity)] at h2
  refine ⟨dirs_compact hK, dirs_mono K, zero_mem_dirs K, fun m n => ⟨_, hadd m n⟩, hsmul, ?_⟩
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro x
  refine closure_mono ?_ (hd.symm ▸ mem_univ x : x ∈ closure (Submodule.span ℝ K : Set X))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact mem_iUnion.2 ⟨0, 1, by simp, y, Or.inr hy, by simp⟩
  | zero => exact mem_iUnion.2 ⟨0, zero_mem_dirs K 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨_, hadd m n x hm y hn⟩
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 (hsmul c m x hm)

/-- For any sequence of functionals, some sequence in `H` has values that approximate the values
at every point of `H`. -/
lemma exists_approx_seq {H : Set X} (h0 : (0 : X) ∈ H) (ν : ℕ → X →L[ℝ] ℝ) :
    ∃ d : ℕ → X, (∀ m, d m ∈ H) ∧ ∀ u ∈ H, ∀ l : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ m, ∀ i < l, |ν i (d m) - ν i u| < δ := by
  let Φ : X → ℕ → ℝ := fun x i => ν i x
  let A : Set (ℕ → ℝ) := Φ '' H
  have : Nonempty A := ⟨⟨_, 0, h0, rfl⟩⟩
  have hpre : ∀ a : A, ∃ x ∈ H, Φ x = a := fun a => a.2
  choose g hgH hg using hpre
  refine ⟨fun m => g (TopologicalSpace.denseSeq A m), fun m => hgH _, fun u hu l δ hδ => ?_⟩
  have hopen : IsOpen {a : A | ∀ i < l, |(a : ℕ → ℝ) i - Φ u i| < δ} := by
    have : {a : A | ∀ i < l, |(a : ℕ → ℝ) i - Φ u i| < δ} =
        ⋂ i ∈ Finset.range l, {a : A | |(a : ℕ → ℝ) i - Φ u i| < δ} := by
      ext a; simp
    rw [this]
    refine isOpen_biInter_finset fun i _ => isOpen_lt ?_ continuous_const
    exact (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).abs
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq A).exists_mem_open hopen
    ⟨⟨Φ u, u, hu, rfl⟩, fun i _ => by simpa using hδ⟩
  refine ⟨m, fun i hi => ?_⟩
  have := hm i hi
  rwa [← hg] at this

/-- The variant of Lemma 7 used in the proof of Theorem 1: no convexity of `H` is needed. -/
lemma exists_same_values {H : Set X} (hH : IsWeaklyCompact H) {S : Set X} (hS : Convex ℝ S)
    (hSc : IsClosed S) (ν : ℕ → X →L[ℝ] ℝ) {u : X}
    (happ : ∀ l : ℕ, ∃ d ∈ H ∩ S, ∀ i < l, |ν i d - ν i u| < 1 / ((l : ℝ) + 1)) :
    ∃ y ∈ H ∩ S, ∀ i, ν i y = ν i u := by
  choose d hd hdu using happ
  have hc := hH.inter_convex hS hSc
  obtain ⟨_, ⟨y, hy, rfl⟩, hlim⟩ := isCompact_iff_ultrafilter_le_nhds'.1 hc
    ((hyperfilter ℕ).map fun l => toWeakSpace ℝ X (d l))
    (Filter.mem_map.2 (Filter.univ_mem' fun l => ⟨_, hd l, rfl⟩))
  refine ⟨y, hy, fun i => ?_⟩
  have h1 : Tendsto (fun l => ν i (d l)) (hyperfilter ℕ) (𝓝 (ν i y)) := by
    have := ((continuous_weak_apply (ν i)).tendsto (toWeakSpace ℝ X y)).comp
      (show Tendsto (fun l => toWeakSpace ℝ X (d l)) (hyperfilter ℕ) _ from hlim)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun l => ν i (d l)) atTop (𝓝 (ν i u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop i] with l hl
    exact (hdu l i hl).le
  exact tendsto_nhds_unique h1 (h2.mono_left Nat.hyperfilter_le_atTop)

/-- **Lemma 7.** Let `K` be a weakly compact convex set (the written lemma also assumes that it is
symmetric), let `F` be a countable `ℚ`-linear space of functionals, and suppose that every
`φ ∈ F` attains its maximum over `K` at a point of `D ∩ K`. Then every `u ∈ n K` has the same
values under `F` as some `y ∈ n K` in the closed linear span of `D`. -/
theorem exists_representative {K : Set X} (hK : IsWeaklyCompact K) (hKconv : Convex ℝ K)
    (F : Submodule ℚ (X →L[ℝ] ℝ)) (hF : (F : Set (X →L[ℝ] ℝ)).Countable) (D : Set X)
    (hD : ∀ φ ∈ F, ∃ d ∈ D ∩ K, ∀ x ∈ K, φ x ≤ φ d) (n : ℕ) {u : X} (hu : u ∈ (n : ℝ) • K) :
    ∃ y ∈ (n : ℝ) • K, y ∈ closure (Submodule.span ℝ D : Set X) ∧ ∀ φ ∈ F, φ y = φ u := by
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨ν, hν⟩ := hF.exists_eq_range ⟨0, F.zero_mem⟩
  have hνF : ∀ i, ν i ∈ F := fun i => by
    have : ν i ∈ (F : Set (X →L[ℝ] ℝ)) := hν ▸ mem_range_self i
    exact this
  let Q : Set X := convexHull ℝ (D ∩ K)
  have hQK : Q ⊆ K := convexHull_min inter_subset_right hKconv
  have hQS : Q ⊆ (Submodule.span ℝ D).topologicalClosure :=
    convexHull_min (fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span hx.1))
      (Submodule.convex _)
  obtain ⟨y, hy, hyv⟩ := exists_same_values hK (Submodule.convex _)
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ D)) ν (u := v) (fun l => by
      by_contra! hcon
      let Φ : X →L[ℝ] (Fin l → ℝ) := ContinuousLinearMap.pi fun i => ν i
      have hdisj : Φ v ∉ closure (Φ '' Q) := by
        intro hmem
        obtain ⟨_, ⟨d, hd, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hmem (1 / ((l : ℝ) + 1))
          (by positivity)
        obtain ⟨i, hi, hbad⟩ := hcon d ⟨hQK hd, hQS hd⟩
        have := (dist_le_pi_dist (Φ v) (Φ d) ⟨i, hi⟩).trans_lt hdist
        rw [dist_comm, Real.dist_eq] at this
        exact absurd this (not_lt.2 hbad)
      obtain ⟨g, r, hg1, hg2⟩ := geometric_hahn_banach_closed_point
        (((convex_convexHull ℝ (D ∩ K)).linear_image Φ.toLinearMap).closure) isClosed_closure hdisj
      -- approximate the separating functional by a rational one
      obtain ⟨M, hM, hKM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ i : Fin l, |ν i x| ≤ M := by
        obtain ⟨M, hM, h⟩ := hK.exists_bound
        have hsum : 0 ≤ ∑ i : Fin l, ‖ν i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        refine ⟨(∑ i : Fin l, ‖ν i‖) * M + 1, by nlinarith, fun x hx i => ?_⟩
        calc |ν i x| ≤ ‖ν i‖ * ‖x‖ := (ν i).le_opNorm x
          _ ≤ (∑ i : Fin l, ‖ν i‖) * M :=
            mul_le_mul (Finset.single_le_sum (f := fun i : Fin l => ‖ν i‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (h x hx) (norm_nonneg _) hsum
          _ ≤ _ := by linarith
      have hgap : 0 < g (Φ v) - r := by linarith
      have hq : ∀ i : Fin l, ∃ q : ℚ, |(q : ℝ) - g (Pi.single i 1)| <
          (g (Φ v) - r) / (2 * M * (l + 1)) := fun i => by
        obtain ⟨q, hq⟩ := exists_rat_near (g (Pi.single i 1))
          (show 0 < (g (Φ v) - r) / (2 * M * ((l : ℝ) + 1)) by positivity)
        exact ⟨q, by rwa [abs_sub_comm]⟩
      choose q hq using hq
      let φ : X →L[ℝ] ℝ := ∑ i : Fin l, q i • ν i
      have hφF : φ ∈ F := F.sum_mem fun i _ => F.smul_mem _ (hνF i)
      have hgx : ∀ x, g (Φ x) = ∑ i : Fin l, g (Pi.single i 1) * ν i x := by
        intro x
        conv_lhs => rw [← Finset.univ_sum_single (Φ x)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (Pi.single i (Φ x i) : Fin l → ℝ) = (ν i x) • Pi.single i (1 : ℝ) by
          rw [← Pi.single_smul]; simp [Φ], map_smul, smul_eq_mul, mul_comm]
      have hclose : ∀ x ∈ K, |φ x - g (Φ x)| < (g (Φ v) - r) / 2 := by
        intro x hx
        have h1 : φ x = ∑ i : Fin l, (q i : ℝ) * ν i x := by
          simp [φ, Rat.smul_def]
        rw [h1, hgx, ← Finset.sum_sub_distrib]
        calc |∑ i : Fin l, ((q i : ℝ) * ν i x - g (Pi.single i 1) * ν i x)|
            ≤ ∑ i : Fin l, |(q i : ℝ) * ν i x - g (Pi.single i 1) * ν i x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin l, (g (Φ v) - r) / (2 * M * (l + 1)) * M := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sub_mul, abs_mul]
              exact mul_le_mul (hq i).le (hKM x hx i) (abs_nonneg _) (by positivity)
          _ = (g (Φ v) - r) / 2 * (l / (l + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp
          _ < (g (Φ v) - r) / 2 := by
              refine mul_lt_of_lt_one_right (by positivity) ?_
              rw [div_lt_one (by positivity)]; linarith
      obtain ⟨d, hd, hmax⟩ := hD φ hφF
      have h1 := abs_lt.1 (hclose v hv)
      have h2 := abs_lt.1 (hclose d hd.2)
      have h3 := hg1 _ (subset_closure ⟨d, subset_convexHull ℝ _ hd, rfl⟩)
      have h4 := hmax v hv
      change g (Φ d) < r at h3
      linarith)
  refine ⟨(n : ℝ) • y, ⟨y, hy.1, rfl⟩, Submodule.smul_mem _ _ hy.2, fun φ hφ => ?_⟩
  obtain ⟨i, rfl⟩ : φ ∈ range ν := hν ▸ hφ
  simp [hyv i]

end DisjointConvexTilings
