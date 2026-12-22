import Conjectures.TutteGrowth.Seq.Limit
import Conjectures.TutteGrowth.Seq.Net
import Conjectures.TutteGrowth.Seq.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The limit for weights below one

For a sequence of `d`-regular graphs in which all but `o(n)` vertices have a tree-like neighbourhood
of any fixed radius, `log Z / n` converges to `phi t` at the weight `z = zf t < 1`.
-/

namespace TutteGrowth

open Filter Topology MeasureTheory

universe u

variable {w c z t T : ℝ} {d k : ℕ}

/-- A sequence of `d`-regular graphs with one pin per component.  All but `o(n)` vertices are good for
every fixed radius. -/
structure GSeq (d : ℕ) where
  V : ℕ → Type u
  fin : ∀ n, Fintype (V n)
  dec : ∀ n, DecidableEq (V n)
  E : ∀ n, Finset (Sym2 (V n))
  P : ∀ n, Finset (V n)
  loopless : ∀ n x, s(x, x) ∉ E n
  reg : ∀ n x, deg (E n) x = d
  pinned : ∀ n, Pinned (E n) (P n)
  one : ∀ n, ∀ p ∈ P n, ∀ q ∈ P n, join ⊥ (E n) p q → p = q
  card : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop
  good : ∀ L, Tendsto (fun n => ({v | ¬ Good (E n) L v}.ncard : ℝ) / Fintype.card (V n)) atTop (𝓝 0)

attribute [instance] GSeq.fin GSeq.dec

namespace GSeq

variable (G : GSeq.{u} d)

/-- The number of vertices. -/
noncomputable def N (n : ℕ) : ℝ := Fintype.card (G.V n)

open scoped Classical in
/-- The vertices that are not good. -/
noncomputable def bad (L n : ℕ) : Finset (G.V n) := Finset.univ.filter fun v => ¬ Good (G.E n) L v

theorem mem_bad {L n : ℕ} {v : G.V n} : v ∈ G.bad L n ↔ ¬ Good (G.E n) L v := by simp [bad]

theorem bad_tendsto (L : ℕ) : Tendsto (fun n => ((G.bad L n).card : ℝ) / G.N n) atTop (𝓝 0) := by
  refine (G.good L).congr fun n => ?_
  rw [N, ← Set.ncard_coe_finset]
  congr 3
  ext v
  simp [bad]

theorem N_nonneg (n : ℕ) : 0 ≤ G.N n := Nat.cast_nonneg _

theorem eventually_N_pos : ∀ᶠ n in atTop, 0 < G.N n := G.card.eventually_gt_atTop 0

theorem ball_card (hd : 3 ≤ d) (R : ℕ) {n : ℕ} {v : G.V n}
    (hv : v ∉ G.bad ((R + 1) * (d + 2) + d) n) : 2 ^ (R + 1) ≤ (ball (G.E n) (R + 1) v).card :=
  Good.card_ball (not_not.1 (mt G.mem_bad.2 hv)) (G.reg n) hd le_rfl

/-- The graphs have `o(n)` components. -/
theorem pins_tendsto (hd : 3 ≤ d) :
    Tendsto (fun n => ((G.P n).card : ℝ) / G.N n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop'.2 ?_ |> fun h => h
  intro ε hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (1 / 2 : ℝ) ^ R < ε / 2 :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
  have h₁ := (G.bad_tendsto ((R + 1) * (d + 2) + d)).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h₁.and G.eventually_N_pos)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h₂, h₃⟩ := hn₀ n hn.le
  have h₄ := card_pins_le (G.one n) (B := G.bad ((R + 1) * (d + 2) + d) n) (R := R + 1)
    fun v hv => G.ball_card hd R hv
  have h₅ : (2 : ℝ) ^ (R + 1) * (G.P n).card ≤ G.N n +
      2 ^ (R + 1) * (G.bad ((R + 1) * (d + 2) + d) n).card := by
    rw [N]; exact_mod_cast h₄
  have h₆ : ((G.P n).card : ℝ) / G.N n ≤ (1 / 2) ^ (R + 1) +
      (G.bad ((R + 1) * (d + 2) + d) n).card / G.N n := by
    rw [add_div' _ _ _ h₃.ne', div_le_div_iff_of_pos_right h₃, one_div, inv_pow,
      ← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 ^ (R + 1) by positivity), mul_add,
      mul_inv_cancel_left₀ (by positivity)]
    exact h₅
  have h₇ : (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 2) ^ R :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ R)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by have := G.N_nonneg n; positivity)]
  linarith

/-- The vertices without the structure needed for the local limit. -/
noncomputable def ex (L n : ℕ) : Finset (G.V n) :=
  G.bad L n ∪ (G.P n).biUnion (ball (G.E n) L)

theorem nice_of_notMem {L n : ℕ} {v : G.V n} (hv : v ∉ G.ex L n) :
    Nice c d (G.E n) (G.P n) ∅ v d L 0 := by
  rw [ex, Finset.mem_union, not_or] at hv
  refine Good.nice (not_not.1 (mt G.mem_bad.2 hv.1)) (G.reg n) (fun p hp h => hv.2 ?_)
    (.inr (G.pinned n))
  exact Finset.mem_biUnion.2 ⟨p, hp, mem_ball.2 h.symm⟩

theorem ex_tendsto (hd : 3 ≤ d) (L : ℕ) :
    Tendsto (fun n => ((G.ex L n).card : ℝ) / G.N n) atTop (𝓝 0) := by
  have h := (G.bad_tendsto L).add ((G.pins_tendsto hd).mul_const ((d + 1 : ℝ) ^ L))
  rw [zero_mul, add_zero] at h
  refine squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (G.N_nonneg n)) (fun n => ?_) h
  rw [div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (G.N_nonneg n)
  have h₁ : (G.ex L n).card ≤ (G.bad L n).card + (G.P n).card * (d + 1) ^ L :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => card_ball_le (G.reg n) L v) _)
  exact_mod_cast h₁

/-- An average is close to a value that is approximated at most vertices. -/
theorem abs_avg_sub_le {V : Type u} [Fintype V] [DecidableEq V] (h : V → ℝ) {a K ε : ℝ}
    (B : Finset V) (hN : 0 < (Fintype.card V : ℝ)) (hε : 0 ≤ ε) (h₁ : ∀ v, v ∉ B → |h v - a| ≤ ε)
    (h₂ : ∀ v, |h v| ≤ K) :
    |(∑ v, h v) / Fintype.card V - a| ≤ ε + (K + |a|) * (B.card / Fintype.card V) := by
  have h₃ : (∑ v, h v) / Fintype.card V - a = (∑ v, (h v - a)) / Fintype.card V := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [h₃, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have h₄ : ∀ v, |h v - a| ≤ ε + if v ∈ B then K + |a| else 0 := fun v => by
    split_ifs with hv
    · have := abs_sub (h v) a
      have := h₂ v
      linarith
    · rw [add_zero]; exact h₁ v hv
  calc _ ≤ ∑ v, |h v - a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, (ε + if v ∈ B then K + |a| else 0) := Finset.sum_le_sum fun v _ => h₄ v
    _ = Fintype.card V * ε + B.card * (K + |a|) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by field_simp

theorem par_of (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hz : 0 < z) (hz1 : z < 1) :
    Par w c z ((c + w) / c) (max 1 |(c + w) / c|) :=
  ⟨hw, hc, hc0, hz, hz1, mul_div_cancel₀ _ hc0, le_max_left _ _, le_max_right _ _⟩

theorem zf_pos (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 < t) (h1 : t ≤ 1) : 0 < zf w c k t :=
  div_pos h0 (pow_pos (ff_pos hw hc h0.le h1) _)

/-- **Convergence of the logarithmic derivative.** -/
theorem tendsto_avg (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hc1 : c ≤ 1) (hd : 3 ≤ d)
    (h0 : 0 < t) (h1 : t < 1) (hz : zf w c (d - 1) t < 1) :
    Tendsto (fun n => (∑ v, gg c (zf w c (d - 1) t)
      (rho w c (G.E n) (pw (zf w c (d - 1) t) (G.P n)) v)) / G.N n) atTop
      (𝓝 (gg c (zf w c (d - 1) t) (zf w c (d - 1) t * ff w c t ^ d))) := by
  have hzp : 0 < zf w c (d - 1) t := zf_pos hw hc h0 h1.le
  have hk : 1 ≤ d - 1 := by omega
  have hlim := local_limit.{u} (d := d) (par_of hw hc hc0 hzp hz) hc1 (by omega) h0.le h1 rfl d
  have hρ : 1 + c * (zf w c (d - 1) t * ff w c t ^ d) = fJ w c t / fA w c t := by
    have hA := fA_pos hw hc h0.le h1.le
    have : zf w c (d - 1) t * ff w c t ^ d = t * ff w c t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, zf_mul hw hc h0.le h1.le]
    rw [this, ff, fJ]; field_simp
  have hρ0 : 0 < 1 + c * (zf w c (d - 1) t * ff w c t ^ d) :=
    hρ ▸ div_pos (fJ_pos hw hc hc1 hk h0.le h1 hz) (fA_pos hw hc h0.le h1.le)
  set z := zf w c (d - 1) t with hzdef
  set ρ := z * ff w c t ^ d with hρdef
  have hcont : ContinuousAt (gg c z) ρ := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hzp hρ0).ne'
  set K := max c (1 / (1 - z)) with hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  obtain ⟨L₀, hL₀⟩ := hlim 0 (δ / 2) (half_pos hδ)
  have hK0 : 0 ≤ K + |gg c z ρ| := add_nonneg
    (le_max_of_le_right (one_div_nonneg.2 (by linarith))) (abs_nonneg _)
  have h₁ := ((G.ex_tendsto hd L₀).const_mul (K + |gg c z ρ|)).eventually
    (gt_mem_nhds (by rw [mul_zero]; exact half_pos hε))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h₁.and G.eventually_N_pos)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h₂, h₃⟩ := hn₀ n hn
  rw [Real.dist_eq]
  have h₄ := abs_avg_sub_le (fun v => gg c z (rho w c (G.E n) (pw z (G.P n)) v)) (a := gg c z ρ)
    (K := K) (ε := ε / 2) (G.ex L₀ n) h₃ (half_pos hε).le (fun v hv => ?_)
    fun v => abs_gg_le hw hc hc0 hzp hz (G.pinned n) v
  · refine h₄.trans_lt ?_
    rw [N] at h₂
    linarith
  · obtain ⟨h₅, h₆⟩ := hL₀ L₀ le_rfl _ _ _ _ _ (G.nice_of_notMem hv)
    rw [← pw_eq_wt] at h₅ h₆
    have h₇ : dist (rho w c (G.E n) (pw z (G.P n)) v) ρ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have := hδε h₇
    rw [Real.dist_eq] at this
    exact this.le

theorem two_mul_card {n : ℕ} : 2 * (G.E n).card = d * Fintype.card (G.V n) := by
  have h₁ : ∑ x, deg (G.E n) x = ∑ e ∈ G.E n, (Finset.univ.filter fun x => x ∈ e).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (x : G.V n) (e : Sym2 (G.V n)) =>
      x ∈ e
  have h₂ : ∀ e ∈ G.E n, (Finset.univ.filter fun x => x ∈ e).card = 2 := fun e he => by
    induction e with
    | h x y =>
      have hxy : x ≠ y := fun h => G.loopless n x (by rw [← h] at he; exact he)
      have : (Finset.univ.filter fun z => z ∈ s(x, y)) = {x, y} := by ext z; simp
      rw [this, Finset.card_pair hxy]
  rw [Finset.sum_congr rfl fun x _ => G.reg n x, Finset.sum_const, Finset.card_univ,
    Finset.sum_congr rfl h₂, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h₁
  linarith

theorem card_E (n : ℕ) : ((G.E n).card : ℝ) = d / 2 * G.N n := by
  have : (2 : ℝ) * (G.E n).card = d * Fintype.card (G.V n) := by exact_mod_cast G.two_mul_card
  rw [N]
  linarith

theorem Z_zero {V : Type u} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (P : Finset V) :
    Z w c ⊥ E (pw 0 P) = (1 + w) ^ E.card := by
  have h : ∀ r : Setoid V, full c (pw 0 P) r = 1 := fun r => by
    refine Finset.prod_eq_one fun X hX => ?_
    obtain ⟨x, rfl⟩ := mem_classes.1 hX
    rw [fac, mono, Finset.prod_eq_zero (self_mem_cls (v := x)) (by simp [pw]), mul_zero, add_zero]
  rw [Z, cs_congr (h := fun _ => 1) fun F _ => h _, cs_const, mul_one]

/-- The derivative of `zf`. -/
noncomputable def zfd (w c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  fQ w c k t * fA w c t ^ (k - 1) / fB w c t ^ (k + 1)

theorem continuousOn_zfd (hc : -1 - w < c) : ContinuousOn (zfd w c k) (Set.Icc 0 1) := by
  refine ContinuousOn.div ?_ ?_ fun t ht => pow_ne_zero _ (fB_pos hc ht.1 ht.2).ne'
  · unfold fQ fA fB; fun_prop
  · unfold fB; fun_prop

theorem intervalIntegrable_deriv {g : ℝ → ℝ} {C : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Ioc 0 T, |deriv g t| ≤ C) : IntervalIntegrable (deriv g) volume 0 T := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hT]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) (measurable_deriv g).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h)

/-- **The limit below the endpoint.** -/
theorem tendsto_log_Z (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hc1 : c ≤ 1) (hd : 3 ≤ d)
    (h0 : 0 ≤ T) (h1 : T < 1) (hz : zf w c (d - 1) T < 1) :
    Tendsto (fun n => Real.log (Z w c ⊥ (G.E n) (pw (zf w c (d - 1) T) (G.P n))) / G.N n) atTop
      (𝓝 (phi w c (d - 1) T)) := by
  have hk : 1 ≤ d - 1 := by omega
  have hd1 : d - 1 + 1 = d := by omega
  let g : ℕ → ℝ → ℝ := fun n t =>
    Real.log (Z w c ⊥ (G.E n) (pw (zf w c (d - 1) t) (G.P n))) / G.N n
  have hzle : ∀ t ∈ Set.Icc 0 T, zf w c (d - 1) t ≤ zf w c (d - 1) T := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (zf_lt_of_lt hw hc hc1 hk ht.1 h h1 hz).le
  have hz0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ zf w c (d - 1) t := fun t ht =>
    div_nonneg ht.1 (pow_nonneg (ff_pos hw hc ht.1 (ht.2.trans h1.le)).le _)
  -- the derivative
  have hder : ∀ n, ∀ t ∈ Set.Ioc 0 T, HasDerivAt (g n) ((∑ v, gg c (zf w c (d - 1) t)
      (rho w c (G.E n) (pw (zf w c (d - 1) t) (G.P n)) v)) / G.N n * zfd w c (d - 1) t) t := by
    intro n t ht
    have ht1 : t ≤ 1 := ht.2.trans h1.le
    have h₁ := hasDerivAt_log_Z hw hc hc0 (zf_pos (k := d - 1) hw hc ht.1 ht1)
      ((hzle t ⟨ht.1.le, ht.2⟩).trans hz.le) (G.pinned n)
    have h₂ := (h₁.comp t (hasDerivAt_zf hw hc hk ht.1.le ht1)).div_const (G.N n)
    refine h₂.congr_deriv ?_
    rw [zfd]; ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_zfd (k := d - 1) hc).mono (Set.Icc_subset_Icc_right h1.le) :
      ContinuousOn (zfd w c (d - 1)) (Set.Icc 0 T))
  set K := max c (1 / (1 - zf w c (d - 1) T)) with hK
  have hK0 : 0 ≤ K := le_max_of_le_right (one_div_nonneg.2 (by linarith))
  have hbound : ∀ n, ∀ t ∈ Set.Ioc 0 T, |deriv (g n) t| ≤ K * C := by
    intro n t ht
    have ht' : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hzt := hzle t ht'
    rw [(hder n t ht).deriv, abs_mul]
    refine mul_le_mul ?_ (hC t ht') (abs_nonneg _) hK0
    rcases (G.N_nonneg n).eq_or_lt with hN | hN
    · rw [← hN, div_zero, abs_zero]; exact hK0
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc _ ≤ ∑ v, |gg c (zf w c (d - 1) t) (rho w c (G.E n) (pw (zf w c (d - 1) t) (G.P n)) v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : G.V n, K := Finset.sum_le_sum fun v _ =>
          (abs_gg_le hw hc hc0 (zf_pos hw hc ht.1 (ht.2.trans h1.le)) (hzt.trans_lt hz)
            (G.pinned n) v).trans (max_le_max le_rfl
              (one_div_le_one_div_of_le (by linarith) (by linarith)))
      _ = K * G.N n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, N]
  have hzt1 : ∀ t ∈ Set.Ioc 0 T, zf w c (d - 1) t < 1 := fun t ht =>
    (hzle t ⟨ht.1.le, ht.2⟩).trans_lt hz
  have hphi : ∀ t ∈ Set.Ioc 0 T, HasDerivAt (phi w c (d - 1)) (deriv (phi w c (d - 1)) t) t :=
    fun t ht => (hasDerivAt_phi hw hc hc1 hk ht.1 (ht.2.trans_lt h1) (hzt1 t ht)
      ).differentiableAt.hasDerivAt
  have hlim : ∀ t ∈ Set.Ioc 0 T, Tendsto (fun n => deriv (g n) t) atTop
      (𝓝 (deriv (phi w c (d - 1)) t)) := by
    intro t ht
    have h₁ := (G.tendsto_avg hw hc hc0 hc1 hd ht.1 (ht.2.trans_lt h1) (hzt1 t ht)).mul_const
      (zfd w c (d - 1) t)
    have h₂ : deriv (phi w c (d - 1)) t = gg c (zf w c (d - 1) t)
        (zf w c (d - 1) t * ff w c t ^ (d - 1 + 1)) * zfd w c (d - 1) t :=
      (hasDerivAt_phi hw hc hc1 hk ht.1 (ht.2.trans_lt h1) (hzt1 t ht)).deriv
    rw [hd1] at h₂
    rw [h₂]
    exact h₁.congr fun n => ((hder n t ht).deriv).symm
  have hphib : ∀ t ∈ Set.Ioc 0 T, |deriv (phi w c (d - 1)) t| ≤ K * C := fun t ht =>
    le_of_tendsto (hlim t ht).abs (.of_forall fun n => hbound n t ht)
  -- dominated convergence
  have hint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := T) (F := fun n => deriv (g n)) (f := deriv (phi w c (d - 1))) (l := atTop)
    (fun _ => K * C) (.of_forall fun n => (measurable_deriv _).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun t ht => hbound n t (Set.uIoc_of_le h0 ▸ ht))
    intervalIntegrable_const (.of_forall fun t ht => hlim t (Set.uIoc_of_le h0 ▸ ht))
  have hcz : ContinuousOn (zf w c (d - 1)) (Set.Icc 0 T) :=
    (continuousOn_zf hw hc hk).mono (Set.Icc_subset_Icc_right h1.le)
  have hgc : ∀ n, ContinuousOn (g n) (Set.Icc 0 T) := fun n => by
    refine ContinuousOn.div_const (ContinuousOn.log (continuous_Z.comp_continuousOn hcz)
      fun t ht => ?_) _
    exact ((box_pw (hz0 t ht) ((hzle t ht).trans hz.le) (G.pinned n)).Z_pos hw hc hc0).ne'
  have hpc : ContinuousOn (phi w c (d - 1)) (Set.Icc 0 T) := by
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.log ?_ fun t ht => ?_))
      (continuousOn_const.mul (ContinuousOn.log ?_ fun t ht => ?_))
    · unfold fA; fun_prop
    · exact (fA_pos hw hc ht.1 (ht.2.trans h1.le)).ne'
    · unfold fJ fA fB; fun_prop
    · exact (fJ_pos hw hc hc1 hk ht.1 (ht.2.trans_lt h1) ((hzle t ht).trans_lt hz)).ne'
  have e₁ : ∀ n, ∫ t in (0 : ℝ)..T, deriv (g n) t = g n T - g n 0 := fun n =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (hgc n)
      (fun t ht => (hder n t ⟨ht.1, ht.2.le⟩).differentiableAt.hasDerivAt)
      (intervalIntegrable_deriv h0 (hbound n))
  have e₂ : ∫ t in (0 : ℝ)..T, deriv (phi w c (d - 1)) t =
      phi w c (d - 1) T - phi w c (d - 1) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hpc
      (fun t ht => hphi t ⟨ht.1, ht.2.le⟩) (intervalIntegrable_deriv h0 hphib)
  simp only [e₁, e₂] at hint
  have hg0 : Tendsto (fun n => g n 0) atTop (𝓝 (phi w c (d - 1) 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [G.eventually_N_pos] with n hn
    have h₁ : g n 0 = d / 2 * Real.log (1 + w) := by
      simp only [g]
      rw [zf_zero, Z_zero, Real.log_pow, G.card_E]
      field_simp
    have h₂ : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h₁, phi, fJ, fA, fB, h₂]
    simp only [mul_zero, add_zero, zero_mul]
    ring
  have := hint.add hg0
  simp only [sub_add_cancel] at this
  exact this

end GSeq

end TutteGrowth
