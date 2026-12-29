import Conjectures.CodegreeRigidity.Global
import Conjectures.RandomGraphRigidity.Sparse
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Theorem 1

`random_graph_isRigid` is Theorem 1 for Mathlib's binomial random graph `G(Fin n, p n)`,
`random_graph_globallyRigid` is the version for global rigidity, and `random_graph_not_isRigid`
shows that the range of dimensions is asymptotically best possible.
-/

open Finset Filter Topology MeasureTheory unitInterval
open scoped SimpleGraph

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen IsRigid GloballyRigid row rk rs R)

set_option linter.unusedSectionVars false

/-! ## The probability of Mathlib's binomial random graph -/

section bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph with the given pairs of different vertices. -/
def gr (F : Finset {e : Sym2 V // ¬ e.IsDiag}) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h, (⟨e, h⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∈ F}

theorem edgeSet_gr (F : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    (gr F).edgeSet = Subtype.val '' (F : Set {e : Sym2 V // ¬ e.IsDiag}) := by
  rw [gr, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · rintro ⟨⟨h, he⟩, -⟩
    exact ⟨_, he, rfl⟩
  · rintro ⟨⟨e, h⟩, he, rfl⟩
    exact ⟨⟨h, he⟩, h⟩

theorem gr_bijective : Function.Bijective (gr : _ → SimpleGraph V) := by
  classical
  constructor
  · intro F F' h
    have h1 := congrArg SimpleGraph.edgeSet h
    rw [edgeSet_gr, edgeSet_gr] at h1
    exact coe_injective (Subtype.val_injective.image_injective h1)
  · intro G
    refine ⟨univ.filter fun e => e.1 ∈ G.edgeSet, SimpleGraph.edgeSet_injective ?_⟩
    rw [edgeSet_gr]
    ext e
    simp only [coe_filter, mem_univ, true_and, Set.mem_image]
    exact ⟨by rintro ⟨e, he, rfl⟩; exact he,
      fun he => ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩⟩

theorem real_singleton_gr (r : I) (F : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    (G(V, r)).real {gr F} = wt (r : ℝ) F := by
  have h1 : (gr F).edgeSet.ncard = #F := by
    rw [edgeSet_gr, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [wt_eq, Sym2.card_subtype_not_diag, measureReal_def, SimpleGraph.binomialRandom_singleton, h1,
    Nat.card_eq_fintype_card]
  simp

theorem measurableSingletonClass_simpleGraph : MeasurableSingletonClass (SimpleGraph V) := by
  refine ⟨fun G => ?_⟩
  have h : ({G} : Set (SimpleGraph V)) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
    ext H; simp
  rw [h]
  exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)

/-- The probability of an event for Mathlib's binomial random graph is the finite sum that is used
in the proof. -/
theorem real_eq_Pr (r : I) (A : SimpleGraph V → Prop) :
    (G(V, r)).real {G | A G} =
      Pr (r : ℝ) fun Q : Finset (Sym2 V) => A (SimpleGraph.fromEdgeSet (Q : Set (Sym2 V))) := by
  classical
  have h1 : ∀ Q : Finset (Sym2 V), SimpleGraph.fromEdgeSet (Q : Set (Sym2 V)) =
      gr (univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} => e.1 ∈ Q) := by
    intro Q
    ext u v
    simp [gr]
    tauto
  have h2 : Pr (r : ℝ) (fun Q : Finset (Sym2 V) => A (SimpleGraph.fromEdgeSet (Q : Set (Sym2 V)))) =
      Ex (r : ℝ) fun F : Finset {e : Sym2 V // ¬ e.IsDiag} => ind (A (gr F)) := by
    rw [← Ex_preimage (r : ℝ) (g := fun e : {e : Sym2 V // ¬ e.IsDiag} => e.1)
      Subtype.val_injective fun F => ind (A (gr F))]
    unfold Pr
    simp only [h1]
  have h3 : {G | A G} = ((univ.filter A : Finset (SimpleGraph V)) : Set (SimpleGraph V)) := by
    ext G; simp
  have := measurableSingletonClass_simpleGraph (V := V)
  rw [h2, h3, ← sum_measureReal_singleton, Finset.sum_filter, Ex]
  refine (Fintype.sum_bijective gr gr_bijective _ _ fun F => ?_).symm
  rw [real_singleton_gr]
  by_cases h : A (gr F)
  · rw [ind_true h, ite_eq_left h, mul_one]
  · rw [ind_false h, ite_eq_right h, mul_zero]

end bridge

/-- An event has probability tending to 1 if the probability of its complement is eventually
small. -/
theorem tendsto_one_of {p : ℕ → I} {A : (n : ℕ) → SimpleGraph (Fin n) → Prop}
    (h : ∀ δ > 0, ∀ᶠ n in atTop, Pr (p n : ℝ) (fun Q : Finset (Sym2 (Fin n)) =>
      ¬ A n (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n))))) ≤ δ) :
    Tendsto (fun n => G(Fin n, p n) {G | A n G}) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => (G(Fin n, p n)).real {G | A n G}) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
      lt_of_le_of_lt measureReal_le_one ha⟩
    filter_upwards [h ((1 - a) / 2) (by linarith)] with n hn
    have h2 := Pr_not (q := (p n : ℝ)) fun Q : Finset (Sym2 (Fin n)) =>
      A n (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n))))
    rw [real_eq_Pr]
    linarith
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_one] at h2
  refine h2.congr fun n => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ## Numbers -/

/-- The density of dimensions `1 - √(1 - x)`. -/
noncomputable def dens (x : ℝ) : ℝ := 1 - √(1 - x)

theorem dens_nonneg {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ dens x := by
  unfold dens
  have : √(1 - x) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  linarith

theorem dens_eq {x : ℝ} (h1 : x ≤ 1) : x = 2 * dens x - dens x ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - x by linarith)
  unfold dens
  linear_combination h

theorem dens_le_one (x : ℝ) : dens x ≤ 1 := by
  unfold dens; linarith [Real.sqrt_nonneg (1 - x)]

theorem half_le_dens {x : ℝ} (h1 : x ≤ 1) : x / 2 ≤ dens x := by
  have h := dens_eq h1
  nlinarith [sq_nonneg (dens x)]

theorem dens_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : dens x ≤ x / 2 * (1 + x) := by
  have h2 := dens_eq h1
  have h3 := dens_nonneg h0
  have h4 : dens x ≤ x := by nlinarith [dens_le_one x]
  nlinarith

theorem continuous_dens : Continuous dens := by unfold dens; fun_prop

/-! ## Theorem 1 -/

/-- The bound for all probabilities `p n`, by compactness of the unit interval. -/
theorem eventually_full {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) / Real.log n) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * dens (p n) * n →
      ∀ P : Cfg d (Fin n), IsGen P → Pr (p n : ℝ) (fun Q : Finset (Sym2 (Fin n)) =>
        ¬ ∀ e, row P e ∈ rs P (Q : Set (Sym2 (Fin n)))) ≤ δ := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (U.map p) (by simp)
  have hq' : Tendsto (fun n => (p n : ℝ)) U (𝓝 (q : ℝ)) :=
    (continuous_subtype_val.tendsto q).comp hq
  rcases q.2.1.eq_or_lt with h0 | h0
  · -- the sparse case
    obtain ⟨r₀, hr₀, C, n₀, hs⟩ := sparse (show 0 < ε / 4 by positivity) (by linarith) hδ
    have h1 : ∀ᶠ n in (U : Filter ℕ), (p n : ℝ) < min r₀ (ε / 2) :=
      hq'.eventually (gt_mem_nhds (by rw [← h0]; exact lt_min hr₀ (by positivity)))
    have h2 := hU (hp.eventually_ge_atTop (max C 1))
    filter_upwards [h1, h2, hU (eventually_ge_atTop (max n₀ 3))] with n h1 h2 hn d hd P hP
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlog] at h2
    have h3 : C * Real.log n ≤ p n * n := by
      calc C * Real.log n ≤ max C 1 * Real.log n := by gcongr; exact le_max_left _ _
        _ ≤ _ := by linarith
    have h4 : 0 < (p n : ℝ) := by
      have : 0 < max C 1 * Real.log n := mul_pos (lt_max_of_lt_right one_pos) hlog
      exact pos_of_mul_pos_right (this.trans_le h2) (by linarith)
    refine hs n ((le_max_left _ _).trans hn) _ h4 (h1.le.trans (min_le_left _ _)) (p n).2.2 h3 d
      (hd.trans ?_) P hP
    have h5 := dens_le h4.le (p n).2.2
    have h6 := h1.le.trans (min_le_right _ _)
    have h7 : (1 - ε) * dens (p n) ≤ (1 / 2 - ε / 4) * p n := by
      calc (1 - ε) * dens (p n) ≤ (1 - ε) * ((p n : ℝ) / 2 * (1 + ε / 2)) := by
            have : 0 ≤ 1 - ε := by linarith
            gcongr
            exact h5.trans (by gcongr)
        _ = (1 / 2 - ε / 4) * p n - ε ^ 2 / 4 * p n := by ring
        _ ≤ _ := by
            have : 0 ≤ ε ^ 2 / 4 * (p n : ℝ) := by positivity
            linarith
    calc _ ≤ (1 / 2 - ε / 4) * p n * n := by gcongr
      _ = _ := by ring
  · -- the dense case
    have hdq : 0 < dens q := by linarith [half_le_dens q.2.2]
    have h1 : (1 - ε) * dens q < (1 - ε / 2) * dens q := by nlinarith
    obtain ⟨r, ⟨hr0, hrq⟩, hr⟩ : ∃ r : ℝ, (0 < r ∧ r < q) ∧ (1 - ε) * dens q < (1 - ε / 2) * dens r := by
      have h2 : ∀ᶠ x : ℝ in 𝓝[<] (q : ℝ), (1 - ε) * dens q < (1 - ε / 2) * dens x :=
        ((continuous_const.mul continuous_dens).tendsto (q : ℝ)).mono_left nhdsWithin_le_nhds
          (lt_mem_nhds h1)
      have h3 : ∀ᶠ x : ℝ in 𝓝[<] (q : ℝ), 0 < x ∧ x < q := Ioo_mem_nhdsLT h0
      exact (h3.and h2).exists
    obtain ⟨n₀, hs⟩ := dense hr0 (hrq.trans_le q.2.2) (show 0 < ε / 2 by positivity)
      (by linarith) hδ
    have h2 : ∀ᶠ n in (U : Filter ℕ), r < p n := hq'.eventually (lt_mem_nhds hrq)
    have h3 : ∀ᶠ n in (U : Filter ℕ), (1 - ε) * dens (p n) < (1 - ε / 2) * dens r :=
      ((continuous_const.mul continuous_dens).tendsto (q : ℝ)).comp hq' (gt_mem_nhds hr)
    filter_upwards [h2, h3, hU (eventually_ge_atTop n₀)] with n h2 h3 hn d hd P hP
    refine (Pr_anti_param hr0.le h2.le (p n).2.2 fun F G hFG h h' => h fun e =>
      CodegreeRigidity.rs_mono P (coe_subset.2 hFG) (h' e)).trans (hs n hn d (hd.trans ?_) P hP)
    exact mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg n)

/-- **Theorem 1.** Let `0 < ε < 1` and `n p(n) / log n → ∞`.  With probability tending to 1 the
random graph `G(n, p(n))` is `d`-rigid for all `d ≤ (1 - ε) (1 - √(1 - p(n))) n`. -/
theorem random_graph_isRigid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) / Real.log n) atTop atTop) :
    Tendsto (fun n => G(Fin n, p n)
      {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - √(1 - p n)) * n → IsRigid d G}) atTop (𝓝 1) := by
  refine tendsto_one_of (A := fun n G => ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - √(1 - p n)) * n →
    IsRigid d G) fun δ hδ => ?_
  filter_upwards [eventually_full hε0 hε1 p hp hδ] with n hn
  have h0 : 0 ≤ (1 - ε) * dens (p n) * n :=
    mul_nonneg (mul_nonneg (by linarith) (dens_nonneg (p n).2.1)) (Nat.cast_nonneg n)
  obtain ⟨P, hP⟩ := CodegreeRigidity.exists_isGen ⌊(1 - ε) * dens (p n) * n⌋₊ (Fin n)
  refine (Pr_mono (p n).2.1 (p n).2.2 fun Q hQ h => hQ fun d hd => ?_).trans
    (hn _ (Nat.floor_le h0) P hP)
  exact isRigid_mono_dim (Nat.le_floor hd) ((isRigid_iff_mem hP Q).2 h)

/-- Theorem 1 for **global rigidity**. -/
theorem random_graph_globallyRigid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) / Real.log n) atTop atTop) :
    Tendsto (fun n => G(Fin n, p n)
      {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - √(1 - p n)) * n → GloballyRigid d G})
      atTop (𝓝 1) := by
  have h1 := random_graph_isRigid (show 0 < ε / 2 by positivity) (by linarith) p hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one)
  filter_upwards [hp.eventually_ge_atTop (4 / ε), eventually_ge_atTop 3] with n h2 hn
  refine measure_mono fun G hG d hd => CodegreeRigidity.IsRigid.globallyRigid (hG (d + 1) ?_)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [le_div_iff₀ (by linarith)] at h2
  have h3 : 4 / ε ≤ n * p n := le_trans (le_mul_of_one_le_right (by positivity) hlog) h2
  rw [div_le_iff₀ hε0] at h3
  have h4 := half_le_dens (p n).2.2
  have h5 : (p n : ℝ) / 2 * (ε / 2 * n) ≤ dens (p n) * (ε / 2 * n) := by gcongr
  change (d : ℝ) ≤ (1 - ε) * dens (p n) * n at hd
  change ((d + 1 : ℕ) : ℝ) ≤ (1 - ε / 2) * dens (p n) * n
  push_cast
  linarith

/-! ## Sharpness -/

/-- A `d`-rigid graph on `n ≥ d` vertices has at least `d n - d (d + 1) / 2` edges. -/
theorem card_edges_of_isRigid {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (Q : Finset (Sym2 V))
    (h : IsRigid d (SimpleGraph.fromEdgeSet (Q : Set (Sym2 V)))) :
    R d (Fintype.card V) ≤ #(Q ∩ univ.filter fun e => ¬ e.IsDiag) := by
  classical
  obtain ⟨P, hP⟩ := CodegreeRigidity.exists_isGen d V
  rw [CodegreeRigidity.isRigid_iff_rk _ hP] at h
  have h1 : (SimpleGraph.fromEdgeSet (Q : Set (Sym2 V))).edgeSet =
      ∅ ∪ ((Q ∩ univ.filter fun e => ¬ e.IsDiag : Finset _) : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e; simp
  rw [← h, h1]
  refine (CodegreeRigidity.rk_union_le P ∅ _).trans ?_
  rw [CodegreeRigidity.rk_empty, zero_add]

/-- The number of edges that is needed in dimension `d ≥ (1 + ε) (1 - √(1 - x)) n`. -/
theorem edges_needed {ε x n d ρ : ℝ} (hε : 0 < ε) (hx1 : x ≤ 1) (hx0 : 0 ≤ x) (hn : 0 < n)
    (hd : (1 + ε) * dens x * n ≤ d) (hdn : d ≤ n) (hρ : 2 * ρ + d * (d + 1) = 2 * d * n) :
    (x + x / 2 * (ε ^ 2 / (1 + ε))) * n ^ 2 - n ≤ 2 * ρ := by
  set f := dens x with hf
  have hx : x = 2 * f - f ^ 2 := dens_eq hx1
  have hf0 : 0 ≤ f := dens_nonneg hx0
  have hfx : x / 2 ≤ f := half_le_dens hx1
  have hf1 : (1 + ε) * f ≤ 1 := le_of_mul_le_mul_right (by linarith) hn
  -- `d (2 n - d)` is increasing for `d ≤ n`
  have h1 : (1 + ε) * f * n * (2 * n - (1 + ε) * f * n) ≤ d * (2 * n - d) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd) (show 0 ≤ 2 * n - d - (1 + ε) * f * n by
      nlinarith)]
  have h2 : x + f * (ε ^ 2 / (1 + ε)) ≤ (1 + ε) * f * (2 - (1 + ε) * f) := by
    have h3 : (2 + ε) * f ≤ (2 + ε) / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h4 : (2 + ε) / (1 + ε) = 2 - ε / (1 + ε) := by field_simp; ring
    have h5 : ε * f * (ε / (1 + ε)) ≤ ε * f * (2 - (2 + ε) * f) := by gcongr; linarith
    have h6 : ε * f * (ε / (1 + ε)) = f * (ε ^ 2 / (1 + ε)) := by ring
    rw [hx]
    linarith
  have h3 : (x + x / 2 * (ε ^ 2 / (1 + ε))) * n ^ 2 ≤
      (1 + ε) * f * (2 - (1 + ε) * f) * n ^ 2 := by
    gcongr
    refine le_trans ?_ h2
    gcongr
  linarith

theorem Pr_many_edges_le {V : Type*} [Fintype V] [DecidableEq V] {r κ : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Pr r (fun Q : Finset (Sym2 V) => (1 + κ) * (r * (Fintype.card V : ℝ) ^ 2 / 2) ≤
      #(Q ∩ univ.filter fun e => ¬ e.IsDiag)) ≤
      Real.exp (-(κ ^ 2 / 8 * (r * (Fintype.card V : ℝ) ^ 2))) := by
  refine (Pr_le_card h0 h1 _ (t := κ / 2) (by linarith)).trans (Real.exp_le_exp.2 ?_)
  have h2 : (#(univ.filter fun e : Sym2 V => ¬ e.IsDiag) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag]
    have : (Fintype.card V).choose 2 * 2 ≤ Fintype.card V * Fintype.card V := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have : ((Fintype.card V).choose 2 : ℝ) * 2 ≤ Fintype.card V * Fintype.card V := by
      exact_mod_cast this
    linarith
  have h3 : Real.exp (κ / 2) - 1 ≤ κ / 2 + (κ / 2) ^ 2 := by
    have h4 := Real.abs_exp_sub_one_sub_id_le (x := κ / 2)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith [le_abs_self (Real.exp (κ / 2) - 1 - κ / 2)]
  have h4 : 0 ≤ Real.exp (κ / 2) - 1 := by linarith [Real.one_le_exp (show 0 ≤ κ / 2 by linarith)]
  calc _ ≤ r * (κ / 2 + (κ / 2) ^ 2) * ((Fintype.card V : ℝ) ^ 2 / 2) -
        κ / 2 * ((1 + κ) * (r * (Fintype.card V : ℝ) ^ 2 / 2)) := by gcongr
    _ = _ := by ring

/-- **Sharpness of Theorem 1.** Let `ε > 0` and `n p(n) → ∞`.  With probability tending to 1 the
random graph `G(n, p(n))` is not `d`-rigid for any `d < n` with
`d ≥ (1 + ε) (1 - √(1 - p(n))) n`. -/
theorem random_graph_not_isRigid {ε : ℝ} (hε0 : 0 < ε) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n => G(Fin n, p n)
      {G | ∀ d : ℕ, (1 + ε) * (1 - √(1 - p n)) * n ≤ d → d < n → ¬ IsRigid d G})
      atTop (𝓝 1) := by
  refine tendsto_one_of (A := fun n G => ∀ d : ℕ, (1 + ε) * (1 - √(1 - p n)) * n ≤ d → d < n →
    ¬ IsRigid d G) fun δ hδ => ?_
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (ε ^ 2 / (1 + ε) / 4) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := hκ ▸ min_le_left _ _
  have hκ2 : κ ≤ ε ^ 2 / (1 + ε) / 4 := hκ ▸ min_le_right _ _
  filter_upwards [hp.eventually_ge_atTop (max (1 / κ) (1 / δ / (κ ^ 2 / 8))),
    eventually_ge_atTop 1] with n h1 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (le_max_left _ _).trans h1
  have h3 := (le_max_right _ _).trans h1
  rw [div_le_iff₀ hκ0] at h2
  rw [div_le_iff₀ (by positivity)] at h3
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h0 := (p n).2.1
  have h4 := Pr_many_edges_le (V := Fin n) h0 (p n).2.2 hκ0.le hκ1
  rw [hcard] at h4
  refine (Pr_mono h0 (p n).2.2 fun Q hQ => ?_).trans (h4.trans (exp_neg_le_of hδ (h3.trans ?_)))
  · push Not at hQ
    obtain ⟨d, hd, hdn, hrig⟩ := hQ
    have h5 := card_edges_of_isRigid Q hrig
    rw [hcard] at h5
    have h5' : ((R d n : ℕ) : ℝ) ≤ #(Q ∩ univ.filter fun e => ¬ e.IsDiag) := by exact_mod_cast h5
    have h6 : 2 * ((R d n : ℕ) : ℝ) + d * (d + 1) = 2 * d * n := by
      exact_mod_cast CodegreeRigidity.R_large hdn.le
    have h7 := edges_needed hε0 (p n).2.2 h0 (by linarith) hd (by exact_mod_cast hdn.le) h6
    have h8 : (p n : ℝ) / 2 * (4 * κ) ≤ p n / 2 * (ε ^ 2 / (1 + ε)) := by gcongr; linarith
    have h9 : ((p n : ℝ) + p n / 2 * (4 * κ)) * (n : ℝ) ^ 2 ≤
        (p n + p n / 2 * (ε ^ 2 / (1 + ε))) * (n : ℝ) ^ 2 := by gcongr
    have h10 : (n : ℝ) * 1 ≤ n * (n * p n * κ) := by gcongr
    linarith
  · have : n * (p n : ℝ) * 1 ≤ n * p n * n := by gcongr
    calc _ ≤ n * (p n : ℝ) * n * (κ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end RandomGraphRigidity
