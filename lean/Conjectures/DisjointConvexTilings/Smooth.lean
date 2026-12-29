module

public import Conjectures.DisjointConvexTilings.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Lemma 6: smooth boundary points

A sublinear Lipschitz function on a Banach space is differentiable, uniformly in the directions of
a weakly compact set, at the points of a dense set. The proof is a Baire category argument on a
separable subset, and uses neither the factorization theorem of Davis, Figiel, Johnson and
Pełczyński nor the theorem that reflexive spaces are Asplund spaces.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonnegative sublinear functions bounded by a multiple of the norm. -/
structure Sublin (f : X → ℝ) (L : ℝ) : Prop where
  add : ∀ x y, f (x + y) ≤ f x + f y
  smul : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c * f x
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ L * ‖x‖
  L_pos : 0 < L

namespace Sublin

variable {f : X → ℝ} {L : ℝ} (hf : Sublin f L)
include hf

lemma sub_le (x y : X) : f x - f y ≤ L * ‖x - y‖ := by
  have := hf.add (x - y) y
  rw [sub_add_cancel] at this
  linarith [hf.le (x - y)]

lemma continuous : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hf.L_pos.le⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  exact ⟨hf.sub_le x y, by rw [norm_sub_rev]; exact hf.sub_le y x⟩

lemma exists_support (z : X) :
    ∃ φ : X →L[ℝ] ℝ, φ z = f z ∧ ∀ x, φ x ≤ f x := by
  have f0 : f 0 = 0 := le_antisymm (by simpa using hf.le 0) (hf.nonneg 0)
  have H : ∀ c : ℝ, c • z = 0 → (RingHom.id ℝ) c • f z = 0 := by
    intro c hc
    rcases smul_eq_zero.1 hc with h | h
    · simp [h]
    · simp [h, f0]
  obtain ⟨g, hg, hgf⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' z (f z) H) f hf.smul hf.add (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearPMap.mkSpanSingleton'_apply]
      rcases lt_or_ge 0 c with hc | hc
      · simp [hf.smul c hc]
      · exact (mul_nonpos_of_nonpos_of_nonneg hc (hf.nonneg z)).trans (hf.nonneg _))
  refine ⟨g.mkContinuous L fun x => ?_, ?_, hgf⟩
  · rw [Real.norm_eq_abs, abs_le]
    have h1 := (hgf (-x)).trans (hf.le (-x))
    rw [map_neg, norm_neg] at h1
    exact ⟨by linarith, (hgf x).trans (hf.le x)⟩
  · have := hg ⟨z, Submodule.mem_span_singleton_self z⟩
    exact this.trans (LinearPMap.mkSpanSingleton'_apply_self z (f z) H _)

/-- The key density statement. -/
lemma dense_smooth [CompleteSpace X] {H : Set X} (hH : IsWeaklyCompact H) {ε : ℝ} (hε : 0 < ε) :
    Dense {z | ∃ t : ℝ, 0 < t ∧ ∀ h ∈ H, f (z + t • h) + f (z - t • h) - 2 * f z ≤ ε * t} := by
  classical
  by_contra hcon
  obtain ⟨z₀, ρ, hρ, hbad⟩ : ∃ z₀ : X, ∃ ρ > 0, ∀ z ∈ ball z₀ ρ, ∀ t : ℝ, 0 < t →
      ∃ h ∈ H, ε * t < f (z + t • h) + f (z - t • h) - 2 * f z := by
    rw [Metric.dense_iff] at hcon
    push Not at hcon
    obtain ⟨z₀, ρ, hρ, h⟩ := hcon
    refine ⟨z₀, ρ, hρ, fun z hz t ht => ?_⟩
    by_contra! h'
    exact (h.subset ⟨hz, t, ht, h'⟩ : z ∈ (∅ : Set X))
  obtain ⟨M, hM, hHM⟩ := hH.exists_bound
  obtain ⟨hdef, hdefH, -⟩ := hbad z₀ (mem_ball_self hρ) 1 one_pos
  -- directions that witness the failure
  have hsel : ∀ (z : X) (n : ℕ), ∃ h ∈ H, z ∈ ball z₀ ρ →
      ε * (1 / ((n : ℝ) + 1)) <
        f (z + (1 / ((n : ℝ) + 1)) • h) + f (z - (1 / ((n : ℝ) + 1)) • h) - 2 * f z := by
    intro z n
    by_cases hz : z ∈ ball z₀ ρ
    · obtain ⟨h, h1, h2⟩ := hbad z hz (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨h, h1, fun _ => h2⟩
    · exact ⟨hdef, hdefH, fun h => absurd h hz⟩
  choose hh hhH hhbad using hsel
  -- a countable set closed under the steps `z ↦ z ± h / (n + 1)`
  let ev : List (ℕ × Bool) → X := fun l => l.foldr (fun p z =>
    if p.2 then z + (1 / ((p.1 : ℝ) + 1)) • hh z p.1 else z - (1 / ((p.1 : ℝ) + 1)) • hh z p.1) z₀
  let D : Set X := range ev
  let G : Set X := D ∪ range fun p : List (ℕ × Bool) × ℕ => hh (ev p.1) p.2
  let S : Submodule ℝ X := (Submodule.span ℝ G).topologicalClosure
  have hGS : G ⊆ S := fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have hGc : G.Countable := (countable_range _).union (countable_range _)
  have hSsep : TopologicalSpace.IsSeparable (S : Set X) := (hGc.isSeparable.span (R := ℝ)).closure
  obtain ⟨c, hcc, hcS⟩ := hSsep
  choose nf hnf1 hnf2 using fun y : X => exists_dual_vector'' ℝ y
  -- the weakly compact set of directions is metrizable
  let M' : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' (H ∩ S)
  have hM'c : IsCompact M' := hH.inter_convex S.convex (Submodule.isClosed_topologicalClosure _)
  have : CompactSpace M' := isCompact_iff_compactSpace.1 hM'c
  have : Countable c := hcc.to_subtype
  have hΦc : Continuous fun (m : M') (y : c) => nf y ((toWeakSpace ℝ X).symm m.1) :=
    continuous_pi fun y => (continuous_weak_apply (nf y)).comp continuous_subtype_val
  have hΦi : Function.Injective fun (m : M') (y : c) => nf y ((toWeakSpace ℝ X).symm m.1) := by
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ hxy
    have hxy' : ∀ w ∈ c, nf w x = nf w y := fun w hw => by simpa using congrFun hxy ⟨w, hw⟩
    have : x - y = 0 := by
      by_contra hne
      have hpos : 0 < ‖x - y‖ / 2 := by positivity
      obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (hcS (S.sub_mem hx.2 hy.2)) _ hpos
      have h1 : ‖w‖ = nf w (w - (x - y)) := by
        rw [map_sub, map_sub, hxy' w hw, sub_self, sub_zero]; exact (hnf2 w).symm
      have h2 : nf w (w - (x - y)) ≤ ‖w - (x - y)‖ :=
        (le_abs_self _).trans (((nf w).le_of_opNorm_le (hnf1 w) _).trans (by simp))
      rw [dist_eq_norm, norm_sub_rev] at hd
      have h3 := norm_sub_norm_le (x - y) w
      rw [norm_sub_rev (x - y) w] at h3
      linarith
    simp [sub_eq_zero.1 this]
  have : SecondCountableTopology M' :=
    (hΦc.isClosedEmbedding hΦi).isEmbedding.secondCountableTopology
  let res : (X →L[ℝ] ℝ) → C(M', ℝ) := fun φ =>
    ⟨fun m => φ ((toWeakSpace ℝ X).symm m.1),
      (continuous_weak_apply φ).comp continuous_subtype_val⟩
  choose sg hsg1 hsg2 using hf.exists_support
  let ψ := TopologicalSpace.denseSeq C(M', ℝ)
  let Y : Set X := closure D
  have : CompleteSpace Y := isClosed_closure.completeSpace_coe
  let A : ℕ → Set Y := fun i => {y | dist (res (sg y)) (ψ i) < ε / 8}
  have hcover : ⋃ i, closure (A i) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq C(M', ℝ)).exists_dist_lt
      (res (sg y)) (show 0 < ε / 8 by positivity)
    exact mem_iUnion.2 ⟨i, subset_closure hi⟩
  have hdense := dense_iUnion_interior_of_closed (fun i => isClosed_closure (s := A i)) hcover
  have hDY : Dense {y : Y | (y : X) ∈ D} := by
    rw [Subtype.dense_iff]
    intro x hx
    refine closure_mono ?_ hx
    rintro x hx
    exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
  have hopen : IsOpen {y : Y | (y : X) ∈ ball z₀ ρ} := isOpen_ball.preimage continuous_subtype_val
  obtain ⟨y₀, hy₀, hy₀'⟩ := hdense.inter_open_nonempty _ hopen
    ⟨⟨z₀, subset_closure ⟨[], rfl⟩⟩, mem_ball_self hρ⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy₀'
  obtain ⟨d, ⟨hd1, hd2⟩, hdD⟩ := hDY.inter_open_nonempty _ (hopen.inter isOpen_interior) ⟨y₀, hy₀, hi⟩
  obtain ⟨l, hl⟩ := hdD
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_interior d hd2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < r / M by positivity)
  set t : ℝ := 1 / ((n : ℝ) + 1) with ht
  have htpos : 0 < t := by positivity
  set h := hh d n with hhdef
  have hhS : h ∈ S := hGS (Or.inr ⟨(l, n), by simp only [hl]; rfl⟩)
  have hp : (d : X) + t • h ∈ D := ⟨(n, true) :: l, by
    change (if (true = true) then ev l + _ • hh (ev l) n else _) = _
    rw [ite_eq_left rfl, hl]⟩
  have hm : (d : X) - t • h ∈ D := ⟨(n, false) :: l, by
    change (if (false = true) then _ else ev l - _ • hh (ev l) n) = _
    rw [ite_eq_right (by simp), hl]⟩
  have hsmall : ‖t • h‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    calc t * ‖h‖ ≤ t * M := by gcongr; exact hHM _ (hhH _ _)
      _ < r := (lt_div_iff₀ hM).1 hn
  let m₀ : M' := ⟨toWeakSpace ℝ X h, h, ⟨hhH _ _, hhS⟩, rfl⟩
  have key : ∀ s : ℝ, |s| = 1 → (d : X) + (s * t) • h ∈ D → ‖(s * t) • h‖ < r →
      f (d + (s * t) • h) - f d ≤ s * t * ψ i m₀ + t * (ε / 8) + t * (ε / 8) := by
    intro s hs haD hanorm
    have haY : (⟨_, subset_closure haD⟩ : Y) ∈ closure (A i) := by
      refine interior_subset (hrb ?_)
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      simpa using hanorm
    have hδ : 0 < t * (ε / 8) / (2 * L) := by have := hf.L_pos; positivity
    obtain ⟨a', ha'A, ha'⟩ := Metric.mem_closure_iff.1 haY _ hδ
    rw [Subtype.dist_eq, dist_eq_norm] at ha'
    dsimp only at ha'
    set a : X := d + (s * t) • h with ha
    have hLd : L * ‖a - a'‖ ≤ t * (ε / 8) / 2 := by
      have := hf.L_pos
      calc L * ‖a - a'‖ ≤ L * (t * (ε / 8) / (2 * L)) := by gcongr
        _ = _ := by field_simp
    have e1 : f a - f a' ≤ t * (ε / 8) / 2 := (hf.sub_le _ _).trans hLd
    have e2 : f a' - f d ≤ sg a' (a' - d) := by
      rw [map_sub, hsg1]; linarith [hsg2 a' d]
    have e3 : sg a' (a' - a) ≤ t * (ε / 8) / 2 := by
      refine ((hsg2 _ _).trans (hf.le _)).trans ?_
      rwa [norm_sub_rev]
    have e4 : |sg a' h - ψ i m₀| < ε / 8 := by
      have := (ContinuousMap.dist_apply_le_dist (f := res (sg a')) (g := ψ i) m₀).trans_lt ha'A
      simpa [Real.dist_eq, res, m₀] using this
    have e5 : sg a' (a' - d) = sg a' (a' - a) + s * t * sg a' h := by
      rw [show (a' : X) - d = (a' - a) + (s * t) • h by rw [ha]; abel, map_add, map_smul,
        smul_eq_mul]
    have e6 : s * t * sg a' h ≤ s * t * ψ i m₀ + t * (ε / 8) := by
      have : s * t * (sg a' h - ψ i m₀) ≤ t * (ε / 8) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos htpos]
        gcongr
      linarith
    linarith
  have k1 := key 1 (by simp) (by simpa using hp) (by simpa using hsmall)
  have k2 := key (-1) (by simp) (by simpa [sub_eq_add_neg] using hm) (by simpa using hsmall)
  have k3 := hhbad d n hd1
  rw [show (d : X) + (1 * t) • h = d + t • h by simp] at k1
  rw [show (d : X) + (-1 * t) • h = d - t • h by simp [sub_eq_add_neg]] at k2
  rw [← ht, ← hhdef] at k3
  have : 0 < ε * t := by positivity
  linarith

/-- The points at which `f` is differentiable uniformly in the directions of countably many weakly
compact sets are dense. -/
lemma dense_smooth_seq [CompleteSpace X] {H : ℕ → Set X} (hH : ∀ n, IsWeaklyCompact (H n)) :
    Dense {z | ∀ n, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ h ∈ H n,
      f (z + t • h) + f (z - t • h) - 2 * f z ≤ ε * t} := by
  let G : ℕ × ℕ → Set X := fun p => {z | ∃ t : ℝ, 0 < t ∧ ∃ ε' < 1 / ((p.2 : ℝ) + 1), ∀ h ∈ H p.1,
      f (z + t • h) + f (z - t • h) - 2 * f z ≤ ε' * t}
  have hG : Dense (⋂ p, G p) := by
    refine dense_iInter_of_isOpen (fun p => ?_) fun p => ?_
    · rw [Metric.isOpen_iff]
      rintro z ⟨t, ht, ε', hε', h⟩
      have hL := hf.L_pos
      have hgap : 0 < 1 / ((p.2 : ℝ) + 1) - ε' := by linarith
      refine ⟨(1 / ((p.2 : ℝ) + 1) - ε') * t / (8 * L), by positivity, fun w hw => ?_⟩
      rw [mem_ball, dist_eq_norm] at hw
      refine ⟨t, ht, (1 / ((p.2 : ℝ) + 1) + ε') / 2, by linarith, fun u hu => ?_⟩
      have h1 := hf.sub_le (w + t • u) (z + t • u)
      have h2 := hf.sub_le (w - t • u) (z - t • u)
      have h3 := hf.sub_le z w
      rw [norm_sub_rev] at h3
      rw [add_sub_add_right_eq_sub] at h1
      rw [sub_sub_sub_cancel_right] at h2
      have h4 : L * ‖w - z‖ ≤ (1 / ((p.2 : ℝ) + 1) - ε') * t / 8 := by
        calc L * ‖w - z‖ ≤ L * ((1 / ((p.2 : ℝ) + 1) - ε') * t / (8 * L)) := by gcongr
          _ = _ := by field_simp
      nlinarith [h u hu]
    · refine (hf.dense_smooth (hH p.1) (ε := 1 / ((p.2 : ℝ) + 1) / 2) (by positivity)).mono ?_
      rintro z ⟨t, ht, h⟩
      exact ⟨t, ht, _, half_lt_self (by positivity), h⟩
  refine hG.mono fun z hz n ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht, ε', hε', h⟩ := mem_iInter.1 hz (n, m)
  exact ⟨t, ht, fun u hu => (h u hu).trans (by gcongr; exact (hε'.trans hm).le)⟩

end Sublin

/-- The conclusion `(∗)` of Lemma 6 for the sets of directions `H 0, H 1, …`: the unit functional
`ν` attains its maximum over `C` at the boundary point `k`, and near `k` the body `C` contains a
ball around `k + t • h` for all small `t`, with a radius uniform in the directions `h ∈ H n` that
satisfy `ν h ≤ -η`. -/
structure SmoothPair (H : ℕ → Set X) (C : Set X) (k : X) (ν : X →L[ℝ] ℝ) : Prop where
  mem_frontier : k ∈ frontier C
  norm_eq : ‖ν‖ = 1
  isMax : ∀ x ∈ C, ν x ≤ ν k
  smooth : ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ → ∃ r : ℝ, 0 < r ∧
    ∀ h ∈ H n, ν h ≤ -η → closedBall (k + t • h) r ⊆ C

lemma exists_smoothPair_zero [CompleteSpace X] {H : ℕ → Set X} (hH : ∀ n, IsWeaklyCompact (H n))
    {C : Set X} (hC : IsConvexBody C) (h0 : C ∈ 𝓝 0) {O : Set X} (hO : IsOpen O)
    (hOC : (frontier C ∩ O).Nonempty) : ∃ k ∈ O, ∃ ν, SmoothPair H C k ν := by
  obtain ⟨ρ, hρ, hρC⟩ := Metric.mem_nhds_iff.1 h0
  have habs : Absorbent ℝ C := absorbent_nhds_zero h0
  set f := gauge C with hfdef
  have hf : Sublin f (1 / ρ) :=
    { add := gauge_add_le hC.convex habs
      smul := fun c hc x => by
        rw [hfdef, gauge_smul_of_nonneg hc.le, smul_eq_mul]
      nonneg := gauge_nonneg
      le := fun x => by
        have := mul_gauge_le_norm hρC (x := x)
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hρ, mul_comm]; exact this
      L_pos := by positivity }
  have hmemC : ∀ x, f x ≤ 1 ↔ x ∈ C := fun x => by
    rw [hfdef, gauge_le_one_iff_mem_closure hC.convex h0, hC.isClosed.closure_eq]
  have hfr : ∀ x, f x = 1 ↔ x ∈ frontier C := fun x => gauge_eq_one_iff_mem_frontier hC.convex h0
  obtain ⟨z, hzC, hzO⟩ := hOC
  have hz1 : f z = 1 := (hfr z).2 hzC
  have hcts : ContinuousAt (fun x => (f x)⁻¹ • x) z :=
    (hf.continuous.continuousAt.inv₀ (by rw [hz1]; exact one_ne_zero)).smul continuousAt_id
  have hN : {x | 0 < f x ∧ (f x)⁻¹ • x ∈ O} ∈ 𝓝 z :=
    Filter.inter_mem (hf.continuous.continuousAt.eventually_const_lt (by rw [hz1]; exact one_pos))
      (hcts (hO.mem_nhds (by simpa [hz1] using hzO)))
  obtain ⟨z', hsm, hz'⟩ := (hf.dense_smooth_seq hH).inter_nhds_nonempty hN
  obtain ⟨hcpos, hkO⟩ := hz'
  set c := f z' with hc
  obtain ⟨φ, hφz, hφf⟩ := hf.exists_support z'
  have hφ0 : φ ≠ 0 := by rintro rfl; simp at hφz; exact hcpos.ne hφz
  have hφn : 0 < ‖φ‖ := norm_pos_iff.2 hφ0
  have hφk : φ (c⁻¹ • z') = 1 := by
    rw [map_smul, hφz, smul_eq_mul]; exact inv_mul_cancel₀ hcpos.ne'
  refine ⟨c⁻¹ • z', hkO, ‖φ‖⁻¹ • φ, ?_, ?_, ?_, ?_⟩
  · rw [← hfr, hf.smul _ (by positivity)]; exact inv_mul_cancel₀ hcpos.ne'
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hφn.ne']
  · intro x hx
    simp only [smul_apply, smul_eq_mul, hφk]
    gcongr
    exact (hφf x).trans ((hmemC x).2 hx)
  · intro n η hη
    obtain ⟨t₀, ht₀, hh⟩ := hsm n (η * ‖φ‖ / 2) (by positivity)
    refine ⟨min 1 (t₀ / c), by positivity, min_le_left _ _, fun t ht htτ => ?_⟩
    have htc : c * t ≤ t₀ := by
      have := htτ.trans (min_le_right _ _)
      rw [le_div_iff₀ hcpos] at this; linarith
    refine ⟨t * η * ‖φ‖ / 2 * ρ, by positivity, fun h hhn hν y hy => ?_⟩
    simp only [smul_apply, smul_eq_mul] at hν
    have hν' : φ h ≤ -(η * ‖φ‖) := by
      rw [inv_mul_le_iff₀ hφn] at hν; linarith
    have e1 : f (z' + t₀ • h) ≤ c + t₀ * φ h + η * ‖φ‖ / 2 * t₀ := by
      have := hh h hhn
      have h2 := hφf (z' - t₀ • h)
      rw [map_sub, map_smul, hφz, smul_eq_mul] at h2
      linarith
    -- convexity along the ray
    set q := c * t / t₀ with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ 1 := (div_le_one ht₀).2 htc
    have e2 : f (z' + (c * t) • h) ≤ c + c * t * φ h + η * ‖φ‖ / 2 * (c * t) := by
      have hsum : z' + (c * t) • h = (1 - q) • z' + q • (z' + t₀ • h) := by
        rw [smul_add, smul_smul, show q * t₀ = c * t by rw [hq]; field_simp, sub_smul, one_smul]
        abel
      have h3 : f ((1 - q) • z') ≤ (1 - q) * c := by
        rcases hq1.lt_or_eq with h | h
        · rw [hf.smul _ (by linarith)]
        · rw [h]; simpa using hf.le 0
      have h4 := hf.add ((1 - q) • z') (q • (z' + t₀ • h))
      rw [← hsum, hf.smul q hq0] at h4
      have h5 := mul_le_mul_of_nonneg_left e1 hq0.le
      have h6 : q * t₀ = c * t := by rw [hq]; field_simp
      calc _ ≤ (1 - q) * c + q * (c + t₀ * φ h + η * ‖φ‖ / 2 * t₀) := by linarith
        _ = c + (q * t₀) * φ h + η * ‖φ‖ / 2 * (q * t₀) := by ring
        _ = _ := by rw [h6]
    have e3 : f (c⁻¹ • z' + t • h) ≤ 1 + t * φ h + η * ‖φ‖ / 2 * t := by
      have : c⁻¹ • z' + t • h = c⁻¹ • (z' + (c * t) • h) := by
        rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
      rw [this, hf.smul _ (by positivity)]
      calc _ ≤ c⁻¹ * (c + c * t * φ h + η * ‖φ‖ / 2 * (c * t)) := by gcongr
        _ = _ := by field_simp
    rw [← hmemC]
    have e4 := hf.sub_le y (c⁻¹ • z' + t • h)
    rw [mem_closedBall, dist_eq_norm] at hy
    have e5 : 1 / ρ * ‖y - (c⁻¹ • z' + t • h)‖ ≤ t * η * ‖φ‖ / 2 := by
      calc _ ≤ 1 / ρ * (t * η * ‖φ‖ / 2 * ρ) := by gcongr
        _ = _ := by field_simp
    have e6 : t * φ h ≤ t * -(η * ‖φ‖) := by gcongr
    linarith

/-- Lemma 6 for an arbitrary sequence of weakly compact sets of directions. -/
theorem exists_smoothPair [CompleteSpace X] {H : ℕ → Set X} (hH : ∀ n, IsWeaklyCompact (H n))
    {C : Set X} (hC : IsConvexBody C) {O : Set X} (hO : IsOpen O)
    (hOC : (frontier C ∩ O).Nonempty) : ∃ k ∈ O, ∃ ν, SmoothPair H C k ν := by
  obtain ⟨a, ha⟩ := hC.nonempty_interior
  let e := Homeomorph.addRight a
  have hint : interior (e ⁻¹' C) = e ⁻¹' interior C := (e.preimage_interior C).symm
  have hfr : frontier (e ⁻¹' C) = e ⁻¹' frontier C := (e.preimage_frontier C).symm
  have hC' : IsConvexBody (e ⁻¹' C) :=
    ⟨hC.convex.translate_preimage_left a, hC.isClosed.preimage e.continuous, by
      rw [hint]; exact ⟨0, by simpa [e] using ha⟩⟩
  obtain ⟨z, hz, hzO⟩ := hOC
  obtain ⟨k, hkO, ν, hk⟩ := exists_smoothPair_zero hH hC'
    (mem_interior_iff_mem_nhds.1 (by rw [hint]; simpa [e] using ha)) (hO.preimage e.continuous)
    ⟨z - a, by rw [hfr]; simpa [e] using hz, by simpa [e] using hzO⟩
  refine ⟨k + a, hkO, ν, ?_, hk.norm_eq, fun x hx => ?_, fun n η hη => ?_⟩
  · have := hk.mem_frontier; rw [hfr] at this; exact this
  · have := hk.isMax (x - a) (by simpa [e] using hx)
    rw [map_sub] at this; rw [map_add]; linarith
  · obtain ⟨τ, hτ, hτ1, h⟩ := hk.smooth n η hη
    refine ⟨τ, hτ, hτ1, fun t ht htt => ?_⟩
    obtain ⟨r, hr, h'⟩ := h t ht htt
    refine ⟨r, hr, fun u hu huη y hy => ?_⟩
    have : y - a ∈ e ⁻¹' C := h' u hu huη (by
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      convert hy using 2; abel)
    simpa [e] using this

lemma IsWeaklyCompact.const_smul {K : Set X} (hK : IsWeaklyCompact K) (c : ℝ) :
    IsWeaklyCompact (c • K) := by
  have : toWeakSpace ℝ X '' (c • K) = c • (toWeakSpace ℝ X '' K) := image_smul_set _ _ _
  rw [IsWeaklyCompact, this]
  exact hK.smul c

/-- **Lemma 6.** Let `K` be a weakly compact set, let `C` be a convex body and let `O` be an open
set that meets the boundary of `C`. There are a boundary point `k ∈ O` and a unit functional `ν`
that attains its maximum over `C` at `k` such that, for all `n` and `η > 0` and all small `t > 0`,
some ball radius `r > 0` satisfies `k + t h + r B ⊆ C` for all `h ∈ n K` with `ν h ≤ -η`. -/
theorem exists_smooth_point [CompleteSpace X] {K : Set X} (hK : IsWeaklyCompact K)
    {C : Set X} (hC : IsConvexBody C) {O : Set X} (hO : IsOpen O)
    (hOC : (frontier C ∩ O).Nonempty) :
    ∃ k ∈ frontier C ∩ O, ∃ ν : X →L[ℝ] ℝ, ‖ν‖ = 1 ∧ (∀ x ∈ C, ν x ≤ ν k) ∧
      ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
        ∃ r : ℝ, 0 < r ∧ ∀ h ∈ (n : ℝ) • K, ν h ≤ -η → closedBall (k + t • h) r ⊆ C := by
  obtain ⟨k, hkO, ν, h⟩ := exists_smoothPair (fun n : ℕ => hK.const_smul (n : ℝ)) hC hO hOC
  exact ⟨k, ⟨h.mem_frontier, hkO⟩, ν, h.norm_eq, h.isMax, h.smooth⟩

end DisjointConvexTilings
