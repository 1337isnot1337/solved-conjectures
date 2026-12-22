import Conjectures.BuysOccupancyLambert
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Buys–van den Heuvel–Kang: the asymptotic occupancy bound (Conjecture 12)

`Conjectures.BuysOccupancyLambert` proves Conjecture 12 redux: a finite nonempty triangle-free
graph of average degree `d ≠ 2` has hard-core occupancy fraction
`E_t|I| / |V| ≥ (W(td) - W(2t)) / (d - 2)` for `0 < t ≤ 1`, where `W` is the nonnegative inverse
of `x ↦ x e^x`. This module deduces the asymptotic theorem of
`results/buys-van-den-heuvel-kang-occupancy/PROOF.md`.

* `log_sub_log_log_le`: `log u - log log u ≤ W(u)` for `u ≥ e`.
* `occupancy_ge_log_sub_log_log`: if `td ≥ e`, the occupancy fraction is at least
  `(log(td) - log log(td) - 1) / d`.
* `log_log_add_one_le`: `log log u + 1 ≤ ε log u` for `ε > 0` and `u ≥ threshold ε`, where
  `threshold ε = max(e, (2/ε)^(2/ε))`.
* `uniform_asymptotic`: for every `ε > 0` there is `M > 0` such that every finite nonempty
  triangle-free graph and every `0 < t ≤ 1` with `td ≥ M` satisfy
  `E_t|I| / |V| ≥ (1 - ε) log(td) / d`.
* `conjecture12`: the case `t = 1`, for a uniformly random independent set.
  `conjecture12_logDeriv` writes the expected size as `Z'(1) / Z(1)`, as the source does.
* `tendsto_lambert_quotient`: the bound that `conjecture12_redux` gives at `d = 2` is the limit of
  the quotient above as `d → 2`.
* `Mission.pointwise` and `Mission.uniform_asymptotic`: the two statements of the Prove2Me mission
  `hard-core-average-degree-occupancy`, on that mission's own definitions.

`PROOF.md` proves the asymptotic theorem by a free-energy argument. The proof here goes through
the pointwise bound instead.
-/

namespace BuysOccupancyAsymptotic
open Real Filter Topology BuysOccupancyLambert

/-! ### The Lambert function and iterated logarithms -/

/-- For `u ≥ e`, a Lambert function satisfies `log u - log log u ≤ W u`. -/
lemma log_sub_log_log_le {W : ℝ → ℝ} (hW : IsLambertW W) {u : ℝ} (hu : exp 1 ≤ u) :
    log u - log (log u) ≤ W u := by
  have hu0 : 0 < u := (exp_pos 1).trans_le hu
  have hL : 1 ≤ log u := (le_log_iff_exp_le hu0).2 hu
  have hL0 : 0 < log u := by linarith
  have hLL : 0 ≤ log (log u) := log_nonneg hL
  have hx : 0 ≤ log u - log (log u) := by linarith [log_le_sub_one_of_pos hL0]
  rw [← xexp_le_iff hx (hW.nonneg hu0.le), hW.spec hu0.le, exp_sub, exp_log hu0, exp_log hL0,
    mul_div_assoc', div_le_iff₀ hL0]
  nlinarith [mul_nonneg hLL hu0.le]

/-- The value of `td` from which the bound with factor `1 - ε` is proved. -/
noncomputable def threshold (ε : ℝ) : ℝ := max (exp 1) ((2 / ε) ^ (2 / ε))

lemma threshold_pos (ε : ℝ) : 0 < threshold ε := (exp_pos 1).trans_le (le_max_left _ _)

/-- For `ε > 0` and `u ≥ threshold ε`, `log log u + 1 ≤ ε log u`. -/
lemma log_log_add_one_le {ε u : ℝ} (hε : 0 < ε) (hu : threshold ε ≤ u) :
    log (log u) + 1 ≤ ε * log u := by
  have hu1 : exp 1 ≤ u := (le_max_left _ _).trans hu
  have hL : 0 < log u := by
    linarith [(le_log_iff_exp_le ((exp_pos 1).trans_le hu1)).2 hu1]
  have h2 : 0 < 2 / ε := by positivity
  have h3 : 2 / ε * log (2 / ε) ≤ log u := by
    rw [← log_rpow h2]
    exact log_le_log (rpow_pos_of_pos h2 _) ((le_max_right _ _).trans hu)
  have h4 : log (2 / ε) ≤ ε / 2 * log u := by
    have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε / 2 by positivity)
    rwa [← mul_assoc, show ε / 2 * (2 / ε) = 1 by field_simp, one_mul] at h
  have h5 : log (log u) = log (ε / 2 * log u) + log (2 / ε) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  linarith [log_le_sub_one_of_pos (show 0 < ε / 2 * log u by positivity)]

/-! ### The asymptotic bound -/

/-- Let `G` be a finite nonempty triangle-free graph of average degree `d`, and let `0 < t ≤ 1`
with `td ≥ e`. Then `E_t|I| / |V| ≥ (log(td) - log log(td) - 1) / d`. -/
theorem occupancy_ge_log_sub_log_log {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    exp 1 ≤ t * d →
      (log (t * d) - log (log (t * d)) - 1) / d ≤ EI / Fintype.card V := by
  intro d Z EI hd
  have hW := isLambertW_lambertW
  have hd0 : 0 ≤ d := by positivity
  have hd2 : 2 < d := by nlinarith [exp_one_gt_d9]
  have h1 : lambertW (2 * t) ≤ 1 := by
    have h := (hW.mono (by positivity) (show 2 * t ≤ 2 by linarith)).trans (W_two_le hW)
    linarith
  have h2 : lambertW (2 * t) ≤ lambertW (t * d) := hW.mono (by positivity) (by nlinarith)
  calc (log (t * d) - log (log (t * d)) - 1) / d
      ≤ (lambertW (t * d) - lambertW (2 * t)) / d := by
        apply div_le_div_of_nonneg_right _ hd0
        linarith [log_sub_log_log_le hW hd]
    _ ≤ (lambertW (t * d) - lambertW (2 * t)) / (d - 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    _ ≤ EI / Fintype.card V := (conjecture12_redux_lambertW G hG t ht0 ht1).1 hd2.ne'

/-- The uniform bound with its threshold written out. Let `ε > 0`, let `G` be a finite nonempty
triangle-free graph of average degree `d`, and let `0 < t ≤ 1` with `td ≥ threshold ε`. Then
`E_t|I| / |V| ≥ (1 - ε) log(td) / d`. -/
theorem occupancy_ge_of_threshold_le {ε : ℝ} (hε : 0 < ε)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    threshold ε ≤ t * d → (1 - ε) * log (t * d) / d ≤ EI / Fintype.card V := by
  intro d Z EI hd
  have hd0 : 0 ≤ d := by positivity
  refine le_trans (div_le_div_of_nonneg_right ?_ hd0)
    (occupancy_ge_log_sub_log_log G hG t ht0 ht1 ((le_max_left _ _).trans hd))
  linarith [log_log_add_one_le hε hd]

/-- **Uniform asymptotic lower bound for the hard-core occupancy fraction.** For every `ε > 0`
there is `M > 0`, depending only on `ε`, such that the following holds for every finite nonempty
triangle-free graph `G` and every `0 < t ≤ 1`. Let `d` be the average degree of `G`, let
`Z(t) = ∑_{I independent} t^{|I|}`, and let `E_t|I| = (∑_I |I| t^{|I|}) / Z(t)` be the expected
size of a hard-core random independent set of fugacity `t`. If `td ≥ M`, then
`E_t|I| / |V(G)| ≥ (1 - ε) log(td) / d`. -/
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ),
        G.CliqueFree 3 → 0 < t → t ≤ 1 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
        let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
        M ≤ t * d → (1 - ε) * log (t * d) / d ≤ EI / Fintype.card V :=
  ⟨threshold ε, threshold_pos ε, fun _ _ _ _ G _ t hG ht0 ht1 =>
    occupancy_ge_of_threshold_le hε G hG t ht0 ht1⟩

/-- **Conjecture 12 of Buys, van den Heuvel and Kang.** For every `ε > 0` there is `d₀ > 0` such
that every finite triangle-free graph `G` of average degree `d ≥ d₀` satisfies
`(∑_{I independent} |I|) / #{I independent} ≥ (1 - ε) |V(G)| log(d) / d`. The left side is the
expected size of a uniformly random independent set. The source writes `1 + o(1)` as `d → ∞` for
the factor `1 - ε`. The graph without vertices has average degree `0`, as in the source, so the
hypothesis `d ≥ d₀` excludes it. -/
theorem conjecture12 (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        d₀ ≤ d →
          (1 - ε) * Fintype.card V * log d / d ≤
            (∑ I ∈ indepSets G, (I.card : ℝ)) / (indepSets G).card := by
  refine ⟨threshold ε, threshold_pos ε, ?_⟩
  intro V _ _ G _ hG d hd
  rcases isEmpty_or_nonempty V with hV | hV
  · have hd0 : d = 0 := by simp [d]
    linarith [threshold_pos ε]
  · have h := occupancy_ge_of_threshold_le hε G hG 1 one_pos le_rfl (by rwa [one_mul])
    simp only [one_mul, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at h
    calc (1 - ε) * Fintype.card V * log d / d = (1 - ε) * log d / d * Fintype.card V := by ring
      _ ≤ _ := h

/-- **Conjecture 12 with the logarithmic derivative, as displayed in the source.** For every
`ε > 0` there is `d₀ > 0` such that every finite triangle-free graph `G` of average degree
`d ≥ d₀` satisfies `Z'(1) / Z(1) ≥ (1 - ε) (log(d) / d) |V(G)|`. Here `Z = partitionFn G` is the
independence polynomial `Z(t) = ∑_{I independent} t^{|I|}`. -/
theorem conjecture12_logDeriv (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        d₀ ≤ d →
          (1 - ε) * (log d / d) * Fintype.card V ≤
            deriv (partitionFn G) 1 / partitionFn G 1 := by
  obtain ⟨d₀, hd₀, h⟩ := conjecture12 ε hε
  refine ⟨d₀, hd₀, ?_⟩
  intro V _ _ G _ hG d hd
  have h1 := expectedSize_eq_logDeriv (G := G) 1
  simp only [one_mul, sizeMoment1, one_pow] at h1
  rw [h1]
  calc (1 - ε) * (log d / d) * Fintype.card V = (1 - ε) * Fintype.card V * log d / d := by ring
    _ ≤ _ := h V G hG hd
    _ = _ := by simp [partitionFn]

/-! ### The pointwise bound at average degree two -/

/-- For `t > 0`, the quotient `(W(td) - W(2t)) / (d - 2)` tends to `t e^{-W(2t)} / (1 + W(2t))`
as `d → 2`. This limit is the bound that `conjecture12_redux` gives at `d = 2`. -/
theorem tendsto_lambert_quotient {W : ℝ → ℝ} (hW : IsLambertW W) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d => (W (t * d) - W (2 * t)) / (d - 2)) (𝓝[≠] 2)
      (𝓝 (t * exp (-W (2 * t)) / (1 + W (2 * t)))) := by
  have h := (hasDerivAt_W_comp hW ht (zero_lt_two (α := ℝ))).tendsto_slope
  rw [mul_comm t 2] at h
  have hy : 0 < W (2 * t) := hW.pos (by positivity)
  have hv : t * exp (-W (2 * t)) / (1 + W (2 * t)) =
      W (2 * t) / (2 * t * (1 + W (2 * t))) * t := by
    rw [exp_neg, hW.exp_eq (by positivity)]
    field_simp
  rw [hv]
  refine h.congr fun d => ?_
  rw [slope_def_field, mul_comm t 2]

/-! ### The Prove2Me mission -/

namespace Mission

/-! The five definitions below are those of
`integrations/prove2me/Definitions/Def_Prove2MeAverageDegreeOccupancy.lean`, unchanged. The
theorems after them show that they agree with the definitions used above. -/

def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

noncomputable def avgDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) / Fintype.card V

noncomputable def independentSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

noncomputable def occupancy {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℝ :=
  let sets := independentSets G
  (∑ S ∈ sets, (S.card : ℝ) * t^S.card) / (∑ S ∈ sets, t^S.card) / Fintype.card V

noncomputable def W (x : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ w * Real.exp w = x}

/-- The mission's triangle predicate is Mathlib's `CliqueFree 3`. -/
theorem triangleFree_iff {V : Type} (G : SimpleGraph V) : TriangleFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    exact h a b c hab hbc hac.symm
  · intro h a b c hab hbc hca
    exact h {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hca.symm, hbc⟩)

/-- The mission's average degree is the mean of the vertex degrees. -/
theorem avgDegree_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ v, (G.degree v : ℝ)) / Fintype.card V := by
  have h : ∀ v, (∑ w, if G.Adj v w then (1 : ℝ) else 0) = G.degree v := fun v => by
    rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [← h]
  unfold avgDegree
  congr!

/-- The mission's independent sets are the ones used above. -/
theorem independentSets_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : independentSets G = indepSets G := by
  ext I
  simp [independentSets, mem_indepSets]

/-- The mission's occupancy is the fraction `E_t|I| / |V|`. -/
theorem occupancy_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℝ) :
    occupancy G t =
      (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / (∑ I ∈ indepSets G, t ^ I.card) /
        Fintype.card V := by
  simp only [occupancy, independentSets_eq]

/-- The mission's `W` is `lambertW`. Both are `0` at negative arguments. -/
theorem W_eq_lambertW : W = lambertW := by
  funext x
  unfold W
  rcases le_or_gt 0 x with hx | hx
  · have h : {w : ℝ | 0 ≤ w ∧ w * exp w = x} = {lambertW x} := by
      ext w
      constructor
      · rintro ⟨hw, rfl⟩
        exact (isLambertW_lambertW.apply_xexp hw).symm
      · rintro rfl
        exact isLambertW_lambertW x hx
    rw [h, csSup_singleton]
  · have h : {w : ℝ | 0 ≤ w ∧ w * exp w = x} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro w ⟨hw, rfl⟩
      exact not_le.2 hx (mul_nonneg hw (exp_pos w).le)
    rw [h, Real.sSup_empty]
    simp [lambertW, not_le.2 hx]

/-- The mission's `goal.lean`: Conjecture 12 redux. -/
theorem pointwise {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : TriangleFree G) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    let d := avgDegree G
    (if d = 2 then t * Real.exp (-W (2*t)) / (1 + W (2*t))
     else (W (t*d) - W (2*t)) / (d-2)) ≤ occupancy G t := by
  classical
  intro d
  have h := conjecture12_redux_lambertW G ((triangleFree_iff G).1 hG) t ht ht'
  rw [occupancy_eq, W_eq_lambertW, show d = _ from avgDegree_eq G]
  split_ifs with hd
  · exact h.2 hd
  · exact h.1 hd

/-- The mission's `uniform-asymptotic.lean`: the theorem `uniform_asymptotic` above for graphs on
`Fin n`. -/
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (t : ℝ),
      TriangleFree G → 0 < t → t ≤ 1 → M ≤ t*avgDegree G →
      (1-ε) * Real.log (t*avgDegree G) / avgDegree G ≤ occupancy G t := by
  classical
  obtain ⟨M, hM, h⟩ := BuysOccupancyAsymptotic.uniform_asymptotic.{0} ε hε
  refine ⟨M, hM, fun n hn G t hG ht ht' hMd => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [avgDegree_eq] at hMd ⊢
  rw [occupancy_eq]
  exact h (Fin n) G t ((triangleFree_iff G).1 hG) ht ht' hMd

end Mission

end BuysOccupancyAsymptotic
