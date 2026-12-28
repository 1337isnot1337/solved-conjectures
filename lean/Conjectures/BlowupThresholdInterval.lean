import Conjectures.BlowupThresholdInterval.Lower
import Conjectures.BlowupThresholdInterval.Template
import Conjectures.BlowupThresholdInterval.Triangles
import Mathlib.Topology.Instances.Rat

/-!
# Every rational number in `[2/5, 1/2)` is a blowup threshold

This formalizes `results/blowup-threshold-interval/PROOF.md`, which answers Conjecture 4.8 of
Huang and Liu. For `k ≥ 2` and `N ≥ k - 1` put `d* = (N+k)/(3N+k+2)`. The main results are

* `blowupThreshold_H_bounds`: `d* ≤ δ_B(H k N) ≤ max (2/5) d*` (Theorem 1);
* `rational_blowupThreshold`: every rational number in `[2/5, 1/2)` is the blowup threshold of a
  finite connected graph of chromatic number three (Corollary 2);
* `huang_liu_conjecture_4_8`: there is an interval of positive length inside `(0, 1]` in which
  every rational number is a blowup threshold;
* `Icc_subset_closure_thresholds`: the blowup thresholds are dense in `[2/5, 1/2]`.

The first two are also proved for the variant `blowupThreshold'` of the definition, in which the
template need not be `H`-free. The triangle removal lemma and the Andrásfai–Erdős–Sós theorem are
taken from Mathlib; nothing is assumed.
-/

namespace BlowupThresholdInterval

open SimpleGraph Finset

/-- The upper bound: for `max (2/5) d* < d < 1/2` there is a finite template. Here `κ = k - 1`. -/
theorem exists_isTemplate {κ N : ℕ} {d : ℝ} (hd : 2 / 5 < d) (hd' : d < 1 / 2)
    (hdstar : (N + κ + 1 : ℝ) / (3 * N + κ + 3) < d) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), (H (κ + 1) N).Free F ∧ IsTemplate (H (κ + 1) N) d F := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = κ + 1 + N := ⟨_, rfl⟩
  have hKr : (K : ℝ) = κ + 1 + N := by rw [hK]; push_cast; ring
  have hKpos : (0 : ℝ) < K := by rw [hKr]; positivity
  have hgap : 0 < d * (3 * K - 2 * κ) - K := by
    rw [div_lt_iff₀ (by positivity)] at hdstar
    rw [hKr]; linarith
  -- the small constant `β`
  obtain ⟨β, hβ, hβ1, hbig⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 1000 ∧
      100 * K * β < d * (3 * K - 2 * κ) - K := by
    refine ⟨min (1 / 1000) ((d * (3 * K - 2 * κ) - K) / (200 * K)),
      lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 / 1000 : ℝ) ((d * (3 * K - 2 * κ) - K) / (200 * K))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨n1, hn1⟩ := near_bipartite (H (κ + 1) N) (H_colorable _ _) d (2 * β ^ 5) hd (by positivity)
  obtain ⟨n2, hn2⟩ := exists_nat_ge ((20 * K + 20) / eta β κ K)
  obtain ⟨m, F, hF, hFt⟩ := exists_common_template (H_connected (N := N) (Nat.le_add_left 1 κ))
    (n1 + n2 + (2 * K + 2 * 2 ^ (2 * K)))
  refine ⟨m, F, hF, ?_⟩
  intro n G _ hG hdeg
  by_cases hsmall : n ≤ n1 + n2
  · exact hFt G n G (by omega) hG.1 ⟨id, fun _ _ => Iff.rfl⟩
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hdeg' : ∀ v, d * n ≤ G.degree v := fun v =>
    hdeg.trans (Nat.cast_le.2 (G.minDegree_le_degree v))
  obtain ⟨c0, hc0⟩ := hn1 G (by rw [Fintype.card_fin]; omega) hG.1
    (by rw [Fintype.card_fin]; exact hdeg')
  obtain ⟨c, hc, hcut⟩ := exists_cut G c0
  let T : Finset (Fin n) := {v | β * n ≤ (#(nb G c (c v) v) : ℝ)}
  have hsum : ∑ v, (#(nb G c (c v) v) : ℝ) ≤ 2 * β ^ 5 * (n : ℝ) ^ 2 := by
    rw [Fintype.card_fin] at hc0
    refine le_trans ?_ hc0
    exact_mod_cast hc
  have hT : (#T : ℝ) ≤ 2 * β ^ 4 * n := by
    have h1 : (#T : ℝ) * (β * n) ≤ ∑ v ∈ T, (#(nb G c (c v) v) : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => (Finset.mem_filter.1 hv).2
    have h2 : ∑ v ∈ T, (#(nb G c (c v) v) : ℝ) ≤ ∑ v, (#(nb G c (c v) v) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : (#T : ℝ) * (β * n) ≤ 2 * β ^ 4 * n * (β * n) := by
      refine (h1.trans (h2.trans hsum)).trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hCut : Cut G c T d β n :=
    { card := by rw [Fintype.card_fin]
      pos := hnpos
      d_gt := hd
      d_lt := hd'
      β_pos := hβ
      β_le := hβ1
      deg := hdeg'
      cut := hcut
      mem_T := fun v => by simp [T]
      card_T := hT }
  have hlarge : (20 * K + 20 : ℝ) ≤ eta β κ K * n := by
    have h1 : (n2 : ℝ) ≤ n := by exact_mod_cast (by omega : n2 ≤ n)
    have h2 := hn2.trans h1
    rw [div_le_iff₀ (eta_pos hβ κ K)] at h2
    linarith
  obtain ⟨m', hm', F', hF', hb⟩ := bounded_template (c := c) (T := T) hK hG
    fun ⟨o, ho, hod⟩ => hG.1 (hCut.contains_of_objects hK hbig hlarge o ho hod)
  exact hFt G m' F' (by omega) hF' hb

/-- The number `d* = (N+k)/(3N+k+2)`. -/
noncomputable def dstar (k N : ℕ) : ℝ := (N + k : ℝ) / (3 * N + k + 2)

lemma dstar_succ (κ N : ℕ) : dstar (κ + 1) N = (N + κ + 1 : ℝ) / (3 * N + κ + 3) := by
  rw [dstar]; push_cast; ring_nf

lemma dstar_lt_half {k N : ℕ} (hN : k ≤ N + 1) : dstar k N < 1 / 2 := by
  have h : (k : ℝ) ≤ N + 1 := by exact_mod_cast hN
  rw [dstar, div_lt_iff₀ (by positivity)]
  linarith

/-- Below `d*` no finite graph, `H`-free or not, is a template. -/
theorem le_of_isTemplate {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N + 1) {α : ℝ} {m : ℕ}
    {F : SimpleGraph (Fin m)} (h : IsTemplate (H k N) α F) : dstar k N ≤ α := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  by_contra hcon
  push Not at hcon
  rw [dstar_succ] at hcon
  exact not_isTemplate (by omega) (by omega) hcon F h

/-- Between `max (2/5) d*` and `1/2` there is a finite `H`-free template. -/
theorem exists_isTemplate' {k N : ℕ} (hk : 2 ≤ k) {d : ℝ}
    (hd : max (2 / 5) (dstar k N) < d) (hd' : d < 1 / 2) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), (H k N).Free F ∧ IsTemplate (H k N) d F := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  rw [max_lt_iff, dstar_succ] at hd
  exact exists_isTemplate hd.1 hd' hd.2

/-- A set of nonnegative reals with these two properties has its infimum between the bounds. -/
lemma sInf_bounds {S : Set ℝ} {a b : ℝ} (hb : b < 1 / 2) (h0 : ∀ x ∈ S, a ≤ x)
    (h1 : ∀ x, b < x → x < 1 / 2 → x ∈ S) : a ≤ sInf S ∧ sInf S ≤ b := by
  obtain ⟨x, hx, hx'⟩ := exists_between hb
  refine ⟨le_csInf ⟨x, h1 x hx hx'⟩ h0, le_of_forall_gt_imp_ge_of_dense fun y hy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hy hb)
  exact (csInf_le ⟨a, h0⟩ (h1 z hz (hz'.trans_le (min_le_right _ _)))).trans
    (hz'.le.trans (min_le_left _ _))

/-- **Theorem 1.** For `k ≥ 2` and `N ≥ k - 1` the blowup threshold of `H_{k,N}` lies between
`d* = (N+k)/(3N+k+2)` and `max (2/5) d*`. -/
theorem blowupThreshold_H_bounds {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N + 1) :
    (N + k : ℝ) / (3 * N + k + 2) ≤ blowupThreshold (H k N) ∧
      blowupThreshold (H k N) ≤ max (2 / 5) ((N + k : ℝ) / (3 * N + k + 2)) := by
  refine sInf_bounds (max_lt (by norm_num) (dstar_lt_half hN)) ?_ ?_
  · rintro x ⟨-, m, F, -, hF⟩
    exact le_of_isTemplate hk hN hF
  · intro x hx hx'
    exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 5).trans ((le_max_left _ _).trans hx.le),
      exists_isTemplate' hk hx hx'⟩

/-- Theorem 1 for the variant of the blowup threshold in which the template may be any graph. -/
theorem blowupThreshold_H_bounds' {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N + 1) :
    (N + k : ℝ) / (3 * N + k + 2) ≤ blowupThreshold' (H k N) ∧
      blowupThreshold' (H k N) ≤ max (2 / 5) ((N + k : ℝ) / (3 * N + k + 2)) := by
  refine sInf_bounds (max_lt (by norm_num) (dstar_lt_half hN)) ?_ ?_
  · rintro x ⟨-, m, F, hF⟩
    exact le_of_isTemplate hk hN hF
  · intro x hx hx'
    obtain ⟨m, F, -, hF⟩ := exists_isTemplate' hk hx hx'
    exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 5).trans ((le_max_left _ _).trans hx.le), m, F, hF⟩

/-- The exact value of the threshold when `d* ≥ 2/5`. -/
theorem blowupThreshold_H_eq {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N + 1)
    (h : (2 / 5 : ℝ) ≤ (N + k : ℝ) / (3 * N + k + 2)) :
    blowupThreshold (H k N) = (N + k : ℝ) / (3 * N + k + 2) := by
  have := blowupThreshold_H_bounds hk hN
  rw [max_eq_right h] at this
  exact le_antisymm this.2 this.1

/-- The parameters of Corollary 2: every rational number in `[2/5, 1/2)` is some `d*`. -/
lemma exists_parameters {q : ℚ} (h1 : 2 / 5 ≤ q) (h2 : q < 1 / 2) :
    ∃ k N : ℕ, 2 ≤ k ∧ k ≤ N + 1 ∧ (N + k : ℝ) / (3 * N + k + 2) = q := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num = a :=
    ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_nonneg.2 (by linarith))).symm⟩
  have hb : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have hq : q = a / q.den := by
    conv_lhs => rw [← Rat.num_div_den q, ha]
    simp
  rw [hq] at h1 h2
  rw [div_le_div_iff₀ (by norm_num) hb] at h1
  rw [div_lt_div_iff₀ hb (by norm_num)] at h2
  have h1' : 2 * q.den ≤ 5 * a := by
    have : (2 * q.den : ℚ) ≤ 5 * a := by linarith
    exact_mod_cast this
  have h2' : 2 * a < q.den := by
    have : (2 * a : ℚ) < q.den := by linarith
    exact_mod_cast this
  have hb' := q.pos
  have hbR : (0 : ℝ) < q.den := by exact_mod_cast hb'
  refine ⟨3 * a + 1 - q.den, q.den - a - 1, by omega, by omega, ?_⟩
  have e1 : ((3 * a + 1 - q.den : ℕ) : ℝ) = 3 * a + 1 - q.den := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((q.den - a - 1 : ℕ) : ℝ) = q.den - a - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : (q : ℝ) = a / q.den := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at this
    exact this
  rw [e1, e2, e3, div_eq_div_iff (by nlinarith) hbR.ne']
  ring

/-- **Corollary 2.** Every rational number in `[2/5, 1/2)` is the blowup threshold of a finite
connected graph with chromatic number three, for both versions of the definition. -/
theorem rational_blowupThreshold {q : ℚ} (h1 : 2 / 5 ≤ q) (h2 : q < 1 / 2) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.Connected ∧ H.chromaticNumber = 3 ∧
      blowupThreshold H = q ∧ blowupThreshold' H = q := by
  obtain ⟨k, N, hk, hN, hq⟩ := exists_parameters h1 h2
  have h1' : (2 / 5 : ℝ) ≤ q := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this
  have a1 := blowupThreshold_H_bounds hk hN
  have a2 := blowupThreshold_H_bounds' hk hN
  rw [hq, max_eq_right h1'] at a1 a2
  exact ⟨HV k N, inferInstance, H k N, H_connected (by omega), H_chromaticNumber (by omega),
    le_antisymm a1.2 a1.1, le_antisymm a2.2 a2.1⟩

/-- **Conjecture 4.8 of Huang and Liu.** There is an interval of positive length inside `(0, 1]`
in which every rational number is the blowup threshold of some finite graph. -/
theorem huang_liu_conjecture_4_8 :
    ∃ a b : ℝ, a < b ∧ Set.Ico a b ⊆ Set.Ioc 0 1 ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico a b →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), blowupThreshold H = q := by
  refine ⟨2 / 5, 1 / 2, by norm_num, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  rintro q ⟨h1, h2⟩
  obtain ⟨W, i, H, -, -, h, -⟩ := rational_blowupThreshold (q := q)
    (by exact_mod_cast (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h1))
    (by exact_mod_cast (Rat.cast_lt (K := ℝ)).1 (by push_cast; exact h2))
  exact ⟨W, i, H, h⟩

/-- The blowup thresholds of finite graphs with chromatic number three are dense in
`[2/5, 1/2]`. -/
theorem Icc_subset_closure_thresholds :
    Set.Icc (2 / 5 : ℝ) (1 / 2) ⊆ closure {x : ℝ | ∃ (W : Type) (_ : Fintype W)
      (H : SimpleGraph W), H.chromaticNumber = 3 ∧ blowupThreshold H = x} := by
  rw [← closure_Ioo (by norm_num : (2 / 5 : ℝ) ≠ 1 / 2)]
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hx.2 (lt_add_of_pos_right x hε))
  have hq3 := hq2.trans_le (min_le_left _ _)
  have hq4 := hq2.trans_le (min_le_right _ _)
  obtain ⟨W, i, H, -, hχ, h, -⟩ := rational_blowupThreshold (q := q)
    (by exact_mod_cast (Rat.cast_le (K := ℝ)).1 (by push_cast; exact (hx.1.trans hq1).le))
    (by exact_mod_cast (Rat.cast_lt (K := ℝ)).1 (by push_cast; exact hq3))
  refine ⟨q, ⟨W, i, H, hχ, h⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

open SimpleGraph

/-- For a graph `H` with at least one vertex, the ratio `1` always belongs to the set in the
definition of `blowupThreshold`, so that the infimum is taken over a nonempty set. -/
theorem one_mem_thresholdSet {W : Type*} [Nonempty W] (H : SimpleGraph W) :
    (1 : ℝ) ∈ {α : ℝ | 0 ≤ α ∧ ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      H.Free F ∧ IsTemplate H α F} := by
  refine ⟨zero_le_one, 0, ⊥, fun ⟨φ⟩ => (φ (Classical.arbitrary W)).elim0, ?_⟩
  intro n G _ _ hdeg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨id, fun u => u.elim0⟩
  · have h1 : n ≤ G.minDegree := by
      rw [one_mul] at hdeg
      exact_mod_cast hdeg
    have h2 := (G.minDegree_le_degree ⟨0, hn⟩).trans_lt (G.degree_lt_card_verts ⟨0, hn⟩)
    rw [Fintype.card_fin] at h2
    omega

/-- The blowup threshold of a graph with at least one vertex lies in `[0, 1]`. -/
theorem blowupThreshold_mem_Icc {W : Type*} [Nonempty W] (H : SimpleGraph W) :
    blowupThreshold H ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sInf_nonneg fun _ h => h.1, csInf_le ⟨0, fun _ h => h.1⟩ (one_mem_thresholdSet H)⟩

/-- The numbers `(N+k)/(3N+k+2)` with `k ≥ 2` and `N ≥ k - 1` that are at least `2/5` are exactly
the rational numbers in `[2/5, 1/2)`. -/
theorem parameters_iff (q : ℚ) :
    (∃ k N : ℕ, 2 ≤ k ∧ k ≤ N + 1 ∧ (2 / 5 : ℝ) ≤ q ∧ (N + k : ℝ) / (3 * N + k + 2) = q) ↔
      2 / 5 ≤ q ∧ q < 1 / 2 := by
  constructor
  · rintro ⟨k, N, -, hN, h1, h⟩
    have h2 := dstar_lt_half hN
    rw [dstar, h] at h2
    exact ⟨by exact_mod_cast (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h1),
      by exact_mod_cast (Rat.cast_lt (K := ℝ)).1 (by push_cast; exact h2)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, N, hk, hN, h⟩ := exists_parameters h1 h2
    refine ⟨k, N, hk, hN, ?_, h⟩
    have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this

end BlowupThresholdInterval
