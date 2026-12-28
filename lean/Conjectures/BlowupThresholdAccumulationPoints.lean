import Conjectures.BlowupThresholdAccumulationPoints.Lower
import Conjectures.BlowupThresholdAccumulationPoints.Partition
import Conjectures.BlowupThresholdAccumulationPoints.Template
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ClusterPt

/-!
# The numbers `(m-1)/m` are accumulation points of the blowup thresholds

This formalizes `results/blowup-threshold-accumulation-points/PROOF.md`, which answers
Conjecture 4.7 of Huang and Liu. The blowup threshold is
`BlowupThresholdInterval.blowupThreshold`. The main results are

* `blowupThreshold_H_bounds`: for `m, k ≥ 2` the blowup threshold of `H m k` is at least
  `(m-1)/m - 1/(m(2k-1))` and less than `(m-1)/m` (Theorem 1);
* `huang_liu_conjecture_4_7`: for every `m ≥ 2` the number `(m-1)/m` is the limit of a sequence of
  pairwise distinct blowup thresholds of finite graphs with chromatic number at least `3`
  (Corollary 2).

Both are also proved for the variant `blowupThreshold'` of the definition, in which the template
need not be `H`-free. The written proof quotes the Erdős–Simonovits stability theorem. The case
that is needed is proved here from the minimum-degree Erdős–Stone theorem in Mathlib, so nothing is
assumed.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

open BlowupThresholdInterval (IsTemplate MaximalFree blowupThreshold blowupThreshold'
  exists_common_template)

/-- The upper bound: for some ratio below `(m-1)/m` there is one finite `H m k`-free template. -/
theorem exists_isTemplate {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) : ∃ ε : ℝ, 0 < ε ∧
    ∃ (l : ℕ) (F : SimpleGraph (Fin l)), (H m k).Free F ∧
      IsTemplate (H m k) ((m - 1 : ℝ) / m - ε) F := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hK0 : (0 : ℝ) < K m k := by exact_mod_cast (by unfold K; omega : 0 < K m k)
  have hc0 := c0_pos (m := m) (K := K m k) hm
  -- the constants `β`, `ξ` and `η`
  obtain ⟨β, hβ, hβ1, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ 48 * m ^ 2 * (K m k) * β ≤ 1 ∧
      (6 * K m k + 1) * β ≤ c0 m (K m k) / (2 * m) := by
    refine ⟨min (1 / (48 * m ^ 2 * K m k)) (c0 m (K m k) / (2 * m) / (6 * K m k + 1)),
      by positivity, ?_, ?_⟩
    · have := min_le_left (1 / (48 * m ^ 2 * K m k) : ℝ)
        (c0 m (K m k) / (2 * m) / (6 * K m k + 1))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · have := min_le_right (1 / (48 * m ^ 2 * K m k) : ℝ)
        (c0 m (K m k) / (2 * m) / (6 * K m k + 1))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  have hβ3 : β ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 48 * m ^ 2 * K m k := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2))
        (by unfold K; omega) : 0 < 48 * m ^ 2 * K m k)
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Fintype.card (New m k) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ, hξ1, hξ2⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ β ∧ ξ * (M + 1) = β / 2 := by
    refine ⟨β / 2 / (M + 1), by positivity, ?_, by field_simp⟩
    refine (div_le_self (by positivity) ?_).trans (by linarith)
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 5 * η ≤ ξ ^ 2 := ⟨ξ ^ 2 / 5, by positivity, by linarith⟩
  obtain ⟨ε, hε, n1, hn1⟩ := stability (H m k) hm (H_colorable hm) hη
  obtain ⟨n2, hn2⟩ := exists_nat_ge (2 * (M + 2 * K m k) / β)
  rw [div_le_iff₀ hβ] at hn2
  -- one template for all graphs of bounded size
  obtain ⟨l, F, hF, hFt⟩ := exists_common_template (H_connected (k := k) hm (by omega))
    (n1 + n2 + (2 * K m k + m * 2 ^ (2 * K m k)))
  refine ⟨min ε η, by positivity, l, F, hF, ?_⟩
  intro n G _ hG hdeg
  by_cases hsmall : n ≤ n1 + n2
  · exact hFt G n G (by omega) hG.1 ⟨id, fun _ _ => Iff.rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdeg' : ∀ δ, min ε η ≤ δ → ∀ v, ((m - 1 : ℝ) / m - δ) * n ≤ G.degree v := fun δ hδ v =>
    (mul_le_mul_of_nonneg_right (by linarith) hn0.le).trans
      (hdeg.trans (Nat.cast_le.2 (G.minDegree_le_degree v)))
  obtain ⟨c0, hc0⟩ := hn1 n (by omega) G hG.1 (hdeg' ε (min_le_left _ _))
  obtain ⟨c, hc, hcut⟩ := exists_cut G c0
  have hS := setup_of_partition (G := G) (c := c) hm hξ hξ1 hη hη1 hβ3
    (by rw [Fintype.card_fin]) hn0 (hdeg' η (min_le_right _ _))
    (le_trans (by exact_mod_cast hc) hc0) hcut
  have hlarge : (Fintype.card (New m k) : ℝ) * (ξ * n + 1) + (ξ * n + 2 * K m k) ≤ β * n := by
    rw [← hM]
    have h1 : (n2 : ℝ) ≤ n := by exact_mod_cast (by omega : n2 ≤ n)
    have h2 : (n2 : ℝ) * β ≤ n * β := mul_le_mul_of_nonneg_right h1 hβ.le
    have h3 : (M : ℝ) * (ξ * n + 1) + (ξ * n + 2 * K m k) =
        ξ * (M + 1) * n + (M + 2 * K m k) := by ring
    rw [h3, hξ2]; linarith
  obtain ⟨l', hl', F', hF', hb⟩ := bounded_template hG
    fun ⟨o, ho, hod⟩ => hG.1 (hS.contains_of_objects hm hk hβ1 hβ2 hlarge o ho hod)
  exact hFt G l' F' (by omega) hF' hb

/-- Below `(m-1)/m - 1/(m(2k-1))` no finite graph, `H m k`-free or not, is a template. -/
theorem le_of_isTemplate {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) {α : ℝ} {l : ℕ}
    {F : SimpleGraph (Fin l)} (h : IsTemplate (H m k) α F) :
    (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) ≤ α := by
  by_contra hcon
  exact not_isTemplate hm hk (not_le.1 hcon) F h

lemma dstar_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    0 ≤ (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) := by
  have := dstar_eq hm hk
  rw [dstar] at this
  rw [this]; positivity

/-- **Theorem 1.** For all integers `m, k ≥ 2` the blowup threshold of `H_{m,k}` is at least
`(m-1)/m - 1/(m(2k-1))` and less than `(m-1)/m`. -/
theorem blowupThreshold_H_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) ≤ blowupThreshold (H m k) ∧
      blowupThreshold (H m k) < (m - 1 : ℝ) / m := by
  obtain ⟨ε, hε, l, F, hF, hT⟩ := exists_isTemplate hm hk
  have hmem : (m - 1 : ℝ) / m - ε ∈ {α : ℝ | 0 ≤ α ∧ ∃ (l : ℕ) (F : SimpleGraph (Fin l)),
      (H m k).Free F ∧ IsTemplate (H m k) α F} :=
    ⟨(dstar_nonneg hm hk).trans (le_of_isTemplate hm hk hT), l, F, hF, hT⟩
  refine ⟨le_csInf ⟨_, hmem⟩ ?_, (csInf_le ⟨0, fun _ h => h.1⟩ hmem).trans_lt (by linarith)⟩
  rintro x ⟨-, l, F, -, h⟩
  exact le_of_isTemplate hm hk h

/-- Theorem 1 for the variant of the blowup threshold in which the template may be any finite
graph. -/
theorem blowupThreshold_H_bounds' {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) ≤ blowupThreshold' (H m k) ∧
      blowupThreshold' (H m k) < (m - 1 : ℝ) / m := by
  obtain ⟨ε, hε, l, F, -, hT⟩ := exists_isTemplate hm hk
  have hmem : (m - 1 : ℝ) / m - ε ∈ {α : ℝ | 0 ≤ α ∧ ∃ (l : ℕ) (F : SimpleGraph (Fin l)),
      IsTemplate (H m k) α F} :=
    ⟨(dstar_nonneg hm hk).trans (le_of_isTemplate hm hk hT), l, F, hT⟩
  refine ⟨le_csInf ⟨_, hmem⟩ ?_, (csInf_le ⟨0, fun _ h => h.1⟩ hmem).trans_lt (by linarith)⟩
  rintro x ⟨-, l, F, h⟩
  exact le_of_isTemplate hm hk h

/-- The set `Δ_B` of the blowup thresholds of all finite graphs with chromatic number at
least `3`. -/
def thresholds : Set ℝ :=
  {x | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber ∧ blowupThreshold H = x}

/-- The set of the thresholds `blowupThreshold'` of the same graphs. -/
def thresholds' : Set ℝ :=
  {x | ∃ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ H.chromaticNumber ∧ blowupThreshold' H = x}

/-- The blowup threshold does not depend on the names of the vertices. -/
lemma isTemplate_congr {W W' X : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H')
    (α : ℝ) (F : SimpleGraph X) : IsTemplate H α F ↔ IsTemplate H' α F := by
  have : ∀ (V : Type) (G : SimpleGraph V), MaximalFree H G ↔ MaximalFree H' G := fun V G => by
    simp only [MaximalFree, free_congr_left e]
  simp only [IsTemplate, this]

lemma blowupThreshold_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : blowupThreshold H = blowupThreshold H' := by
  simp only [blowupThreshold, isTemplate_congr e, free_congr_left e]

lemma blowupThreshold'_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : blowupThreshold' H = blowupThreshold' H' := by
  simp only [blowupThreshold', isTemplate_congr e]

/-- The blowup thresholds of `H m k` belong to the two sets. -/
lemma mem_thresholds {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    blowupThreshold (H m k) ∈ thresholds ∧ blowupThreshold' (H m k) ∈ thresholds' := by
  let e := (H m k).overFinIso rfl
  have hχ : 3 ≤ ((H m k).overFin rfl).chromaticNumber := by
    refine le_trans ?_ (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    rw [H_chromaticNumber hm hk]
    exact_mod_cast (by omega : 3 ≤ m + 1)
  exact ⟨⟨_, _, hχ, (blowupThreshold_congr e).symm⟩, ⟨_, _, hχ, (blowupThreshold'_congr e).symm⟩⟩

/-- A sequence with the bounds of Theorem 1 has an injective subsequence with limit `(m-1)/m`. -/
lemma exists_injective_seq {m : ℕ} (hm : 2 ≤ m) {S : Set ℝ} (x : ℕ → ℝ) (hS : ∀ k, 2 ≤ k → x k ∈ S)
    (hx : ∀ k, 2 ≤ k → (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) ≤ x k ∧ x k < (m - 1 : ℝ) / m) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ (∀ i, y i ∈ S) ∧
      Filter.Tendsto y Filter.atTop (nhds ((m - 1 : ℝ) / m)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let z : ℕ → ℝ := fun i => (m - 1 : ℝ) / m - x (i + 2)
  have hz0 : ∀ i, 0 < z i := fun i => sub_pos.2 (hx (i + 2) (by omega)).2
  have hz1 : ∀ i, z i ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have h1 := (hx (i + 2) (by omega)).1
    push_cast at h1
    have h2 : 1 / ((m : ℝ) * (2 * (i + 2) - 1)) ≤ 1 / ((i : ℝ) + 1) := by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    simp only [z]; linarith
  have hz : Filter.Tendsto z Filter.atTop (nhds 0) :=
    squeeze_zero (fun i => (hz0 i).le) hz1 tendsto_one_div_add_atTop_nhds_zero_nat
  have hzi : Filter.Tendsto (fun i => (z i)⁻¹) Filter.atTop Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hz, Filter.Eventually.of_forall hz0⟩)
  obtain ⟨φ, hφ, hφ'⟩ := Filter.strictMono_subseq_of_tendsto_atTop hzi
  refine ⟨fun i => x (φ i + 2), fun i j hij => ?_, fun i => hS _ (by omega), ?_⟩
  · refine hφ'.injective ?_
    change (z (φ i))⁻¹ = (z (φ j))⁻¹
    simp only [z]
    exact congrArg (fun t => ((m - 1 : ℝ) / m - t)⁻¹) hij
  · have h := (tendsto_const_nhds (x := (m - 1 : ℝ) / m)).sub (hz.comp hφ.tendsto_atTop)
    rw [sub_zero] at h
    refine h.congr fun i => ?_
    simp [z]

/-- **Corollary 2, Conjecture 4.7 of Huang and Liu.** For every integer `m ≥ 2` the number
`(m-1)/m` is an accumulation point of the set of the blowup thresholds of finite graphs with
chromatic number at least `3`: it is the limit of a sequence of pairwise distinct elements. -/
theorem huang_liu_conjecture_4_7 {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ (∀ i, y i ∈ thresholds) ∧
      Filter.Tendsto y Filter.atTop (nhds ((m - 1 : ℝ) / m)) :=
  exists_injective_seq hm (fun k => blowupThreshold (H m k))
    (fun _ hk => (mem_thresholds hm hk).1) fun _ hk => blowupThreshold_H_bounds hm hk

/-- Corollary 2 for the variant of the blowup threshold in which the template may be any finite
graph. -/
theorem huang_liu_conjecture_4_7' {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ (∀ i, y i ∈ thresholds') ∧
      Filter.Tendsto y Filter.atTop (nhds ((m - 1 : ℝ) / m)) :=
  exists_injective_seq hm (fun k => blowupThreshold' (H m k))
    (fun _ hk => (mem_thresholds hm hk).2) fun _ hk => blowupThreshold_H_bounds' hm hk

/-- Corollary 2 in the topological form of Mathlib. -/
theorem accPt_thresholds {m : ℕ} (hm : 2 ≤ m) :
    AccPt ((m - 1 : ℝ) / m) (Filter.principal thresholds) := by
  obtain ⟨y, hy, hyS, hyt⟩ := huang_liu_conjecture_4_7 hm
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hyt.eventually hU)
  by_cases h : y N = (m - 1 : ℝ) / m
  · refine ⟨y (N + 1), ⟨hN _ (by omega), hyS _⟩, fun h' => ?_⟩
    have := hy (h.trans h'.symm)
    omega
  · exact ⟨y N, ⟨hN _ le_rfl, hyS _⟩, h⟩

open SimpleGraph BlowupThresholdInterval

/-- The blowup thresholds of the graphs `H m k` converge to `(m-1)/m` for `k → ∞`. -/
theorem tendsto_blowupThreshold_H {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (fun k => blowupThreshold (H m k)) Filter.atTop
      (nhds ((m - 1 : ℝ) / m)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h0 : Filter.Tendsto (fun k : ℕ => (m - 1 : ℝ) / m - 1 / (k : ℝ)) Filter.atTop
      (nhds ((m - 1 : ℝ) / m)) := by
    simpa using (tendsto_const_nhds (x := (m - 1 : ℝ) / m)).sub
      tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    refine le_trans (sub_le_sub_left ?_ _) (blowupThreshold_H_bounds hm hk).1
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact (blowupThreshold_H_bounds hm hk).2.le

/-- Corollary 2 within one chromatic class: `(m-1)/m` is the limit of pairwise distinct blowup
thresholds of finite graphs with chromatic number exactly `m+1`. -/
theorem exists_injective_seq_chromaticNumber_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧
      (∀ i, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.chromaticNumber = (m + 1 : ℕ) ∧ blowupThreshold G = y i) ∧
      Filter.Tendsto y Filter.atTop (nhds ((m - 1 : ℝ) / m)) := by
  refine exists_injective_seq hm
    (S := {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.chromaticNumber = (m + 1 : ℕ) ∧ blowupThreshold G = x})
    (fun k => blowupThreshold (H m k)) (fun k hk => ?_)
    fun _ hk => blowupThreshold_H_bounds hm hk
  let e := (H m k).overFinIso rfl
  refine ⟨_, (H m k).overFin rfl, ?_, (blowupThreshold_congr e).symm⟩
  rw [← H_chromaticNumber hm hk]
  exact le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)

/-- The set in the definition of the blowup threshold is closed upwards. So every ratio above the
threshold of a graph has a template, as soon as some ratio has one. -/
theorem isTemplate_mono {W X : Type*} {H : SimpleGraph W} {F : SimpleGraph X} {α β : ℝ}
    (h : IsTemplate H α F) (hαβ : α ≤ β) : IsTemplate H β F := by
  intro n G _ hG hdeg
  exact h n G hG ((mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n)).trans hdeg)

end BlowupThresholdAccumulationPoints
