import Conjectures.Erdos77RamseyLimit.Diagonal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The corner at zero

The limit set of the normalized class sizes, the variational formula for `ln M_p`, the one-sided
derivatives at zero, and a sufficient condition for the existence of the Ramsey limit.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-! ### The logarithmic scale -/

/-- If `b_p` is bounded below then `x` and `y` are both of order `log n`. -/
theorem scale {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) : ∃ κ K : ℝ, 0 < κ ∧ κ ≤ K ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (p : ℝ), θ ≤ (1 + p) / 2 → θ ≤ (1 - p) / 2 →
      c ≤ bp G p → (κ ≤ xG G / lg n ∧ xG G / lg n ≤ K) ∧ (κ ≤ yG G / lg n ∧ yG G / lg n ≤ K) := by
  obtain ⟨κ0, hκ0, hκ1, h0⟩ := numbers_ge hθ (show 0 < 1 / 3 * c by positivity)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = κ0 / 3 := ⟨_, rfl⟩
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hκ1' : κ ≤ 1 := by rw [hκ]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max 1 (1 / (c * κ)) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact le_max_left _ _
  refine ⟨κ, Q ^ (1 / θ), hκp, hκ1'.trans (Real.one_le_rpow hQ1 (by positivity)), ?_⟩
  filter_upwards [extraction hθ hc (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 2] with n h hn G p h1 h2 hb
  have := fin_nonempty (show 1 ≤ n by omega)
  have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
  have hx : 0 < xG G := by linarith [one_le_x G]
  have hy : 0 < yG G := by linarith [one_le_y G]
  obtain ⟨H, hH, h4, h5, -⟩ := h G p h1 h2 hb
  have : Nonempty (H : Set (Fin n)) := hH.to_subtype
  have h6 := wp_extract hn G (p := p) (by norm_num) (by linarith) (by linarith) hH h4 h5
  norm_num at h6
  obtain ⟨h7, h8⟩ := h0 (G.induce (H : Set (Fin n))) p h1 h2 (by linarith)
  rw [show Fintype.card (H : Set (Fin n)) = H.card by simp] at h7 h8
  have h9 : ((G.induce (H : Set (Fin n))).cliqueNum : ℝ) ≤ yG G := by
    unfold yG; exact_mod_cast clique_induce_le G H
  have h10 : κ0 * ((1 - 1 / 2) * lg n) ≤ κ0 * lg H.card := by gcongr
  have hX : κ ≤ xG G / lg n := by rw [le_div_iff₀ hl, hκ]; nlinarith
  have hY : κ ≤ yG G / lg n := by rw [le_div_iff₀ hl, hκ]; nlinarith
  -- the product bound turns the lower bounds into upper bounds
  have hprod : (xG G / lg n) ^ ((1 + p) / 2) * (yG G / lg n) ^ ((1 - p) / 2) ≤ 1 / c := by
    have e : (xG G / lg n) ^ ((1 + p) / 2) * (yG G / lg n) ^ ((1 - p) / 2) = 1 / bp G p := by
      rw [bp, Fintype.card_fin, Real.div_rpow hx.le hl.le, Real.div_rpow hy.le hl.le,
        div_mul_div_comm, ← Real.rpow_add hl, show (1 + p) / 2 + (1 - p) / 2 = 1 by ring,
        Real.rpow_one, one_div_div]
    rw [e]; gcongr
  have key : ∀ X Y a b : ℝ, κ ≤ X → κ ≤ Y → θ ≤ a → θ ≤ b → a + b = 1 → X ^ a * Y ^ b ≤ 1 / c →
      X ≤ Q ^ (1 / θ) := by
    intro X Y a b hX hY ha hb hab hP
    have hX0 : 0 < X := by linarith
    have ha0 : 0 < a := by linarith
    have h11 : κ ≤ Y ^ b := by
      calc κ = κ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ κ ^ b := Real.rpow_le_rpow_of_exponent_ge hκp hκ1' (by linarith)
        _ ≤ Y ^ b := Real.rpow_le_rpow hκp.le hY (by linarith)
    have h12 : X ^ a ≤ Q := by
      have h13 : X ^ a * κ ≤ 1 / c := (by gcongr : X ^ a * κ ≤ X ^ a * Y ^ b).trans hP
      rw [hQ]; refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hc] at h13; linarith
    calc X = (X ^ a) ^ (1 / a) := by
          rw [← Real.rpow_mul hX0.le, mul_one_div, div_self ha0.ne', Real.rpow_one]
      _ ≤ Q ^ (1 / a) := by gcongr
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ1 (by gcongr)
  refine ⟨⟨hX, key _ _ _ _ hX hY h1 h2 (by ring) hprod⟩, hY, key _ _ _ _ hY hX h2 h1 (by ring) ?_⟩
  rw [mul_comm]; exact hprod

/-- **Separation, as a lower limit.**  Every sequence with `b_0 → M` satisfies
`liminf |(1/2) ln (y / x)| ≥ ln (M / D)`. -/
theorem imbalance_liminf {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM)) :
    Real.log (expM / expD) ≤ liminf (fun i => |imb (G i)|) atTop := by
  have hM := expM_pos
  obtain ⟨κ, K, hκ, hκK, h⟩ := scale (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < expM / 2 by positivity)
  have hK : 0 < K := hκ.trans_le hκK
  have hbd : Bd atTop (fun i => |imb (G i)|) := by
    refine ⟨Real.log (K * (2 * expM)), ?_⟩
    filter_upwards [hn.eventually h, hn.eventually_ge_atTop 2,
      hb.eventually (lt_mem_nhds (show expM / 2 < expM by linarith)),
      hb.eventually (gt_mem_nhds (show expM < 2 * expM by linarith))] with i h1 h2 h3 h4
    have := fin_nonempty (show 1 ≤ n i by omega)
    have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h2)
    obtain ⟨⟨-, a⟩, -, b⟩ := h1 (G i) 0 (by norm_num) (by norm_num) h3.le
    rw [div_le_iff₀ hl] at a b
    have h5 := max_eq_imb (G i)
    rw [Fintype.card_fin] at h5
    rw [abs_abs, Real.le_log_iff_exp_le (by positivity)]
    refine le_of_mul_le_mul_left ?_ hl
    rw [← h5]
    calc max (xG (G i)) (yG (G i)) * bp (G i) 0 ≤ K * lg (n i) * (2 * expM) := by
          gcongr
          · linarith
          · exact max_le a b
      _ = _ := by ring
  exact le_of_forall_pos_le_add fun ε hε => by
    linarith [hbd.le_liminf (imbalance_ge hn hb hε)]

/-- The linear functional `-(1/2) ln (X Y) + (p/2) ln (Y / X)`. -/
noncomputable def line (p : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(1 / 2) * Real.log (z.1 * z.2) + p / 2 * Real.log (z.2 / z.1)

/-- The normalized pair `(x / log n, y / log n)`. -/
noncomputable def pair {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ × ℝ := (xG G / lg n, yG G / lg n)

theorem log_bp {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (p : ℝ) :
    Real.log (bp G p) = line p (pair G) := by
  have := fin_nonempty (show 1 ≤ n by omega)
  have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
  have hx : 0 < xG G := by linarith [one_le_x G]
  have hy : 0 < yG G := by linarith [one_le_y G]
  rw [bp, line, pair, Fintype.card_fin]
  dsimp only
  rw [Real.log_div hl.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hx, Real.log_rpow hy,
    Real.log_mul (by positivity) (by positivity), Real.log_div (div_pos hy hl).ne' (div_pos hx hl).ne',
    Real.log_div hx.ne' hl.ne', Real.log_div hy.ne' hl.ne']
  ring

theorem bp_pos {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (p : ℝ) : 0 < bp G p := by
  have := fin_nonempty (show 1 ≤ n by omega)
  have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
  have hx : 0 < xG G := by linarith [one_le_x G]
  have hy : 0 < yG G := by linarith [one_le_y G]
  rw [bp, Fintype.card_fin]; positivity

theorem line_continuousAt (p : ℝ) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) :
    ContinuousAt (fun q : ℝ × (ℝ × ℝ) => line q.1 q.2) (p, z) := by
  have c1 : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.2.1) (p, z) := by fun_prop
  have c2 : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.2.2) (p, z) := by fun_prop
  have c3 : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.1) (p, z) := by fun_prop
  exact (continuousAt_const.mul ((c1.mul c2).log (mul_pos h1 h2).ne')).add
    ((c3.div_const 2).mul ((c2.div c1 h1.ne').log (div_pos h2 h1).ne'))

theorem line_tendsto {P : ℕ → ℝ} {u : ℕ → ℝ × ℝ} {p : ℝ} {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2)
    (hP : Tendsto P atTop (𝓝 p)) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun i => line (P i) (u i)) atTop (𝓝 (line p z)) :=
  Tendsto.comp (f := fun i => (P i, u i)) (g := fun q : ℝ × (ℝ × ℝ) => line q.1 q.2)
    (line_continuousAt p h1 h2).tendsto (hP.prodMk_nhds hu)

/-! ### The limit set -/

/-- All limits with positive coordinates of the normalized pairs `(x / log n, y / log n)` along
sequences of graphs of growing order. -/
def limitSet : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧
  ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop ∧
    Tendsto (fun i => pair (G i)) atTop (𝓝 z)}

/-- `ln M_p`. -/
noncomputable def logM (p : ℝ) : ℝ := Real.log (Mp p)

theorem Mp_pos {p : ℝ} (hp : -1 < p) (hp' : p < 1) : 0 < Mp p := by linarith [Mp_ge hp hp']

theorem logM_zero : logM 0 = Real.log expM := by rw [logM, Mp_zero]

theorem line_le {p : ℝ} (hp : -1 < p) (hp' : p < 1) {z : ℝ × ℝ} (hz : z ∈ limitSet) :
    line p z ≤ logM p := by
  obtain ⟨h1, h2, n, G, hn, hG⟩ := hz
  have hc := cap_tendsto (bd_bmax hp hp') hn
  rw [show limsup (bmax p) atTop = Mp p from rfl] at hc
  have h3 := (Real.continuousAt_log (Mp_pos hp hp').ne').tendsto.comp hc
  have h4 : Tendsto (fun i => line p (pair (G i))) atTop (𝓝 (line p z)) :=
    line_tendsto h1 h2 tendsto_const_nhds hG
  refine le_of_tendsto_of_tendsto h4 h3 ?_
  filter_upwards [hn.eventually_ge_atTop 2] with i hi
  rw [← log_bp hi]
  exact Real.log_le_log (bp_pos hi _ _) ((bp_le_bmax _ _).trans (le_max_left _ _))

/-- Members of the limit set whose functional is not small lie in a fixed compact square. -/
theorem limitSet_bounds : ∃ κ K : ℝ, 0 < κ ∧ κ ≤ K ∧ ∀ p : ℝ, |p| ≤ 1 / 2 → ∀ z ∈ limitSet,
    line p z = logM p → z ∈ Set.Icc κ K ×ˢ Set.Icc κ K := by
  obtain ⟨κ, K, h1, h2, h⟩ := scale (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 18 by norm_num)
  refine ⟨κ, K, h1, h2, fun p hp z ⟨hz1, hz2, n, G, hn, hG⟩ hz => ?_⟩
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have h4 : Tendsto (fun i => line p (pair (G i))) atTop (𝓝 (line p z)) :=
    line_tendsto hz1 hz2 tendsto_const_nhds hG
  have h5 : Real.log (1 / 18) < line p z := by
    rw [hz]; exact Real.log_lt_log (by norm_num) (by linarith [Mp_ge (by linarith) (by linarith : p < 1)])
  refine (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto hG ?_
  filter_upwards [hn.eventually h, h4.eventually (lt_mem_nhds h5), hn.eventually_ge_atTop 2] with i h6 h7 h8
  rw [← log_bp h8] at h7
  have := h6 (G i) p (by linarith) (by linarith)
    ((Real.log_lt_log_iff (by norm_num) (bp_pos h8 _ _)).1 h7).le
  exact ⟨this.1, this.2⟩

theorem exists_maximizer {p : ℝ} (hp : -1 < p) (hp' : p < 1) : ∃ z ∈ limitSet, line p z = logM p := by
  obtain ⟨θ, hθ, h1, h2⟩ := exists_theta hp hp'
  have hM := Mp_pos hp hp'
  obtain ⟨κ, K, hκ, -, h⟩ := scale hθ (show 0 < Mp p / 2 by positivity)
  obtain ⟨n, hn, hlim⟩ := exists_seq_limsup (bd_bmax hp hp')
  change Tendsto _ _ (𝓝 (Mp p)) at hlim
  choose G hG using fun i => exists_bmax p (n i)
  have h3 : ∀ᶠ i in atTop, pair (G i) ∈ Set.Icc κ K ×ˢ Set.Icc κ K := by
    filter_upwards [hn.eventually h, hlim.eventually (lt_mem_nhds (show Mp p / 2 < Mp p by linarith))]
      with i h4 h5
    exact h4 (G i) p h1 h2 (by rw [hG]; exact h5.le)
  obtain ⟨z, hz, φ, hφ, hφ'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' h3.frequently
  have hz1 : 0 < z.1 := hκ.trans_le hz.1.1
  have hz2 : 0 < z.2 := hκ.trans_le hz.2.1
  refine ⟨z, ⟨hz1, hz2, fun i => n (φ i), fun i => G (φ i), hn.comp hφ.tendsto_atTop, hφ'⟩, ?_⟩
  have h4 : Tendsto (fun i => line p (pair (G (φ i)))) atTop (𝓝 (line p z)) :=
    line_tendsto hz1 hz2 tendsto_const_nhds hφ'
  have h5 := ((Real.continuousAt_log hM.ne').tendsto.comp hlim).comp hφ.tendsto_atTop
  refine tendsto_nhds_unique (h4.congr' ?_) h5
  filter_upwards [(hn.comp hφ.tendsto_atTop).eventually_ge_atTop 2] with i hi
  rw [← log_bp hi, hG]; rfl

/-- **The variational formula.**  `ln M_p` is the maximum over the limit set of
`-(1/2) ln (X Y) + (p/2) ln (Y / X)`. -/
theorem logM_isGreatest {p : ℝ} (hp : -1 < p) (hp' : p < 1) :
    IsGreatest (line p '' limitSet) (logM p) :=
  ⟨exists_maximizer hp hp', by rintro _ ⟨z, hz, rfl⟩; exact line_le hp hp' hz⟩

/-- The limit set is closed in the positive quadrant. -/
theorem limitSet_closed {z : ℕ → ℝ × ℝ} {w : ℝ × ℝ} (hz : ∀ j, z j ∈ limitSet)
    (h : Tendsto z atTop (𝓝 w)) (h1 : 0 < w.1) (h2 : 0 < w.2) : w ∈ limitSet := by
  have hex : ∀ j : ℕ, ∃ (m : ℕ) (G : SimpleGraph (Fin m)), j ≤ m ∧
      dist (pair G) (z j) ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨-, -, n, G, hn, hG⟩ := hz j
    obtain ⟨i, h3, h4⟩ := ((hn.eventually_ge_atTop j).and (hG.eventually
      (Metric.closedBall_mem_nhds _ (show 0 < 1 / ((j : ℝ) + 1) by positivity)))).exists
    exact ⟨n i, G i, h3, h4⟩
  choose m G h3 h4 using hex
  refine ⟨h1, h2, m, G, tendsto_atTop_mono h3 tendsto_id, ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun j => dist_triangle _ (z j) _) ?_)
  simpa using (squeeze_zero (fun _ => dist_nonneg) h4 tendsto_one_div_add_atTop_nhds_zero_nat).add
    (tendsto_iff_dist_tendsto_zero.1 h)

/-! ### One-sided derivatives at zero -/

/-- The imbalances `(1/2) ln (Y / X)` of the points of the limit set with `X Y = M⁻²`. -/
def extremalImbalances : Set ℝ :=
  (fun z : ℝ × ℝ => 1 / 2 * Real.log (z.2 / z.1)) '' {z ∈ limitSet | z.1 * z.2 = (expM ^ 2)⁻¹}

theorem line_zero_eq {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) :
    line 0 z = Real.log expM ↔ z.1 * z.2 = (expM ^ 2)⁻¹ := by
  have hM := expM_pos
  have h3 := mul_pos h1 h2
  have e : Real.log (expM ^ 2)⁻¹ = -2 * Real.log expM := by rw [Real.log_inv, Real.log_pow]; push_cast; ring
  rw [line, zero_div, zero_mul, add_zero]
  constructor
  · intro h
    refine Real.log_injOn_pos h3 (Set.mem_Ioi.2 (by positivity)) ?_
    rw [e]; linarith
  · intro h; rw [h, e]; ring

theorem line_split (p : ℝ) (z : ℝ × ℝ) : line p z = line 0 z + p * (1 / 2 * Real.log (z.2 / z.1)) := by
  rw [line, line]; ring

/-- Difference quotients of `ln M_p` at zero. -/
noncomputable def quot (p : ℝ) : ℝ := (logM p - logM 0) / p

theorem quot_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) : quot p ≤ quot q := by
  have := log_Mp_convex.secant_mono (a := 0) (x := p) (y := q) (by norm_num)
    ⟨by linarith, by linarith⟩ ⟨by linarith, hq⟩ hp.ne' (by linarith : q ≠ 0) hpq
  simpa [quot, logM] using this

theorem imbalance_le_quot {p : ℝ} (hp : 0 < p) (hp' : p < 1) {t : ℝ} (ht : t ∈ extremalImbalances) :
    t ≤ quot p := by
  obtain ⟨z, ⟨hz, h1⟩, rfl⟩ := ht
  have h2 := line_le (by linarith) hp' hz
  rw [line_split, (line_zero_eq hz.1 hz.2.1).2 h1, ← logM_zero] at h2
  rw [quot, le_div_iff₀ hp]; linarith

theorem exists_slope : ∃ s ∈ extremalImbalances, ∀ ε > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ quot q < s + ε := by
  obtain ⟨κ, K, hκ, -, hb⟩ := limitSet_bounds
  let P : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  have hP0 : ∀ j, 0 < P j := fun j => by positivity
  have hP1 : ∀ j, P j ≤ 1 / 2 := fun j => by
    simp only [P]; gcongr; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hP : Tendsto P atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop this).congr fun j => ?_
    simp [P]
  choose z hz hz' using fun j => exists_maximizer (p := P j) (by linarith [hP0 j]) (by linarith [hP1 j])
  obtain ⟨w, hw, φ, hφ, hφ'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := z) (fun j => hb (P j) (by rw [abs_of_pos (hP0 j)]; exact hP1 j) (z j) (hz j) (hz' j))
  have hw1 : 0 < w.1 := hκ.trans_le hw.1.1
  have hw2 : 0 < w.2 := hκ.trans_le hw.2.1
  have hwK : w ∈ limitSet := limitSet_closed (fun j => hz (φ j)) hφ' hw1 hw2
  have hPφ := hP.comp hφ.tendsto_atTop
  have hcont : ContinuousAt logM 0 :=
    (log_Mp_convex.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have h0 : line 0 w = Real.log expM := by
    rw [← logM_zero]
    refine tendsto_nhds_unique (line_tendsto hw1 hw2 hPφ hφ')
      ((hcont.tendsto.comp hPφ).congr fun j => (hz' (φ j)).symm)
  refine ⟨_, ⟨w, ⟨hwK, (line_zero_eq hw1 hw2).1 h0⟩, rfl⟩, fun ε hε => ?_⟩
  have c : ContinuousAt (fun z : ℝ × ℝ => 1 / 2 * Real.log (z.2 / z.1)) w :=
    continuousAt_const.mul ((continuousAt_snd.div continuousAt_fst hw1.ne').log (div_pos hw2 hw1).ne')
  obtain ⟨j, hj⟩ := ((c.tendsto.comp hφ').eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  refine ⟨P (φ j), hP0 _, by linarith [hP1 (φ j)], lt_of_le_of_lt ?_ hj⟩
  have h3 := line_le (p := 0) (by norm_num) (by norm_num) (hz (φ j))
  have h4 := hz' (φ j)
  rw [line_split] at h4
  rw [quot, div_le_iff₀ (hP0 _)]
  simp only [Function.comp_apply]
  linarith

/-- **The corner at zero.**  The maximum `s` of `(1/2) ln (Y / X)` over the points of the limit set
with `X Y = M⁻²` exists, the right derivative of `ln M_p` at zero is `s`, and the left derivative
is `-s`. -/
theorem corner : ∃ s : ℝ, IsGreatest extremalImbalances s ∧
    HasDerivWithinAt (fun p => Real.log (Mp p)) s (Set.Ioi 0) 0 ∧
    HasDerivWithinAt (fun p => Real.log (Mp p)) (-s) (Set.Iio 0) 0 := by
  obtain ⟨s, hs, h⟩ := exists_slope
  have hr : HasDerivWithinAt logM s (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have e : ∀ p, slope logM 0 p = quot p := fun p => by rw [slope_def_field, quot, sub_zero]
    simp only [funext e]
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      exact ha.trans_le (imbalance_le_quot hp.1 hp.2 hs)
    · intro a ha
      obtain ⟨q, h1, h2, h3⟩ := h (a - s) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT h1] with p hp
      linarith [quot_mono hp.1 hp.2.le h2]
  refine ⟨s, ⟨hs, fun t ht => ?_⟩, hr, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, h1, h2, h3⟩ := h ε hε
    exact (imbalance_le_quot h1 h2 ht).trans h3.le
  · have h1 : HasDerivWithinAt (fun p => logM (-p)) (s * -1) (Set.Iio 0) 0 := by
      refine HasDerivWithinAt.comp (h₂ := logM) (h := fun p : ℝ => -p) (s' := Set.Ioi 0) 0 ?_
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (fun p hp => by simpa using hp)
      rw [neg_zero]; exact hr
    rw [mul_neg_one] at h1
    refine h1.congr_of_eventuallyEq ?_ (by simp [logM])
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))]
      with p hp
    simp only [logM]; rw [Mp_even hp.1 hp.2]

theorem gap_le_quot (hmM : expm = expM) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Real.log (expM / expL) ≤ quot p := by
  have hM := expM_pos
  have hL := expL_pos
  have hMp := Mp_pos (by linarith) hp'
  have h1 := Real.log_le_log (by rw [hmM]; positivity) (growth_bound hp hp')
  rw [hmM, Real.log_mul hM.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div hM.ne' hMp.ne'] at h1
  rw [quot, logM_zero, logM, Real.log_div hM.ne' hL.ne', le_div_iff₀ hp]
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : p * (Real.log expM + 1 / p * (Real.log expM - Real.log (Mp p)))
      = p * Real.log expM + (Real.log expM - Real.log (Mp p)) := by field_simp
  rw [h3] at h2; linarith

/-- If `B` converges (`m = M`), the right derivative at zero is at least `ln (M / L)`. -/
theorem right_slope_ge (hmM : expm = expM) {s : ℝ}
    (hs : HasDerivWithinAt (fun p => Real.log (Mp p)) s (Set.Ioi 0) 0) :
    Real.log (expM / expL) ≤ s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  have := gap_le_quot hmM hp.1 hp.2
  rwa [slope_def_field, sub_zero]

/-- If `B` converges and the diagonal Ramsey limit does not exist, then `ln M_p` is not
differentiable at zero. -/
theorem not_differentiable (hmM : expm = expM) (hLM : expL < expM) :
    ¬ DifferentiableAt ℝ (fun p => Real.log (Mp p)) 0 := by
  intro hd
  obtain ⟨s, -, h1, h2⟩ := corner
  have h3 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h1 hd.hasDerivAt.hasDerivWithinAt
  have h4 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ h2 hd.hasDerivAt.hasDerivWithinAt
  have h5 := right_slope_ge hmM h1
  have h6 : 0 < Real.log (expM / expL) := Real.log_pos ((one_lt_div expL_pos).2 hLM)
  linarith

/-! ### A sufficient condition -/

/-- The logarithms of the maxima are uniformly Lipschitz in the parameter for large orders. -/
theorem log_bmax_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p q : ℝ, |p| ≤ 1 / 2 → |q| ≤ 1 / 2 →
    |Real.log (bmax p n) - Real.log (bmax q n)| ≤ C * |p - q| := by
  obtain ⟨κ, K, hκ, hκK, h⟩ := scale (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 9 by norm_num)
  refine ⟨1 / 2 * Real.log (K / κ), mul_nonneg (by norm_num) (Real.log_nonneg (by rwa [one_le_div hκ])), ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h hn
  have key : ∀ p q : ℝ, |p| ≤ 1 / 2 → |q| ≤ 1 / 2 →
      Real.log (bmax p n) - Real.log (bmax q n) ≤ 1 / 2 * Real.log (K / κ) * |p - q| := by
    intro p q hp hq
    obtain ⟨hp1, hp2⟩ := abs_le.1 hp
    obtain ⟨G, hG⟩ := exists_bmax p n
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h G p (by linarith) (by linarith)
      (by rw [hG]; exact bmax_ge (by linarith) (by linarith) hn)
    have h1 := Real.log_le_log (bp_pos hn G q) (bp_le_bmax G q)
    rw [← hG, log_bp hn, line_split]
    rw [log_bp hn, line_split] at h1
    have c1 : 0 < (pair G).1 := hκ.trans_le a1
    have c2 : 0 < (pair G).2 := hκ.trans_le b1
    have h2 : |1 / 2 * Real.log ((pair G).2 / (pair G).1)| ≤ 1 / 2 * Real.log (K / κ) := by
      have hK : 0 < K := by linarith
      have d1 := Real.log_le_log hκ a1
      have d2 := Real.log_le_log hκ b1
      have d3 := Real.log_le_log (show 0 < xG G / lg n from c1) a2
      have d4 := Real.log_le_log (show 0 < yG G / lg n from c2) b2
      rw [Real.log_div c2.ne' c1.ne', Real.log_div hK.ne' hκ.ne']
      simp only [pair]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 := (le_abs_self ((p - q) * (1 / 2 * Real.log ((pair G).2 / (pair G).1)))).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h2 (abs_nonneg (p - q))))
    linarith
  intro p q hp hq
  refine abs_le.2 ⟨?_, key p q hp hq⟩
  have := key q p hq hp
  rw [abs_sub_comm] at this; linarith

/-- **A sufficient condition for the diagonal limit.**  Suppose that the maxima of `b_p` converge
at parameters `p_j → 0` in `(0, 1)` and `ln M_{p_j} - ln M_0 = o(p_j)`.  Then `L = M` and
`(log R(k,k)) / k` converges to `M`. -/
theorem limit_of_flat {P : ℕ → ℝ} (hP0 : ∀ j, 0 < P j) (hP1 : ∀ j, P j < 1)
    (hP : Tendsto P atTop (𝓝 0)) (hconv : ∀ j, ∃ c, Tendsto (bmax (P j)) atTop (𝓝 c))
    (hflat : Tendsto (fun j => (Real.log (Mp (P j)) - Real.log (Mp 0)) / P j) atTop (𝓝 0)) :
    expL = expM ∧ Tendsto (fun k : ℕ => lg (R k k) / k) atTop (𝓝 expM) := by
  have hM := expM_pos
  have hL := expL_pos
  have hm : 0 < expm := expL_pos.trans_le expL_le_m
  obtain ⟨C, hC, hlip⟩ := log_bmax_lipschitz
  have hmM : expm = expM := by
    refine le_antisymm expm_le_M ?_
    rw [← Real.log_le_log_iff hM hm]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : Tendsto (fun j => Real.log (Mp (P j)) - Real.log (Mp 0)) atTop (𝓝 0) := by
      have := hflat.mul hP
      rw [zero_mul] at this
      refine this.congr fun j => ?_
      have := (hP0 j).ne'
      field_simp
    have h2 := hP.const_mul C
    rw [mul_zero] at h2
    obtain ⟨j, h3, h4, h5⟩ := ((h1.eventually (lt_mem_nhds (show -(ε / 3) < 0 by linarith))).and
      ((h2.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith))).and
      (hP.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
    obtain ⟨c, hc⟩ := hconv j
    have hcM : c = Mp (P j) := hc.limsup_eq.symm
    have hMj := Mp_pos (p := P j) (by linarith [hP0 j]) (hP1 j)
    rw [hcM] at hc
    have h6 := ((Real.continuousAt_log hMj.ne').tendsto.comp hc).eventually
      (lt_mem_nhds (show Real.log (Mp (P j)) - ε / 3 < Real.log (Mp (P j)) by linarith))
    have h7 : Real.exp (Real.log expM - ε) ≤ expm := by
      refine bd_B.le_liminf ?_
      filter_upwards [h6, hlip, eventually_ge_atTop 2] with n h8 h9 hn
      have h10 := abs_le.1 (h9 (P j) 0 (by rw [abs_of_pos (hP0 j)]; exact h5.le) (by norm_num))
      rw [sub_zero, abs_of_pos (hP0 j)] at h10
      have hb0 : 0 < bmax 0 n := by linarith [bmax_ge (p := 0) (by norm_num) (by norm_num) hn]
      rw [← bmax_zero (by omega), ← Real.le_log_iff_exp_le hb0]
      rw [Mp_zero] at h3
      simp only [Function.comp_apply] at h8
      linarith [h10.2]
    have := (Real.le_log_iff_exp_le hm).2 h7
    linarith
  have hLM : expL = expM := by
    refine le_antisymm (expL_le_D.trans expD_le_M) ?_
    have h1 : Real.log (expM / expL) ≤ 0 :=
      ge_of_tendsto hflat (Eventually.of_forall fun j => gap_le_quot hmM (hP0 j) (hP1 j))
    have := (Real.log_le_iff_le_exp (div_pos hM hL)).1 h1
    rw [Real.exp_zero] at this
    exact (div_le_one hL).1 this
  exact ⟨hLM, bd_R.tendsto hLM.ge expD_le_M⟩

end Erdos77RamseyLimit
