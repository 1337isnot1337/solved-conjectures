import Conjectures.RandomGraphRigidity.Facts
import Conjectures.RandomGraphRigidity.Main
import Conjectures.RandomGraphRigidity.Pattern
import Conjectures.RandomGraphRigidity.Process

/-!
# Random graphs are rigid in almost every dimension that their number of edges allows

If `n p(n) / log n → ∞` and `0 < ε < 1`, then with probability tending to 1 the random graph
`G(n, p(n))` is `d`-rigid for all `d ≤ (1 - ε) (1 - √(1 - p(n))) n`.  This is Conjecture 1.11 of
Krivelevich, Lew and Michaeli.

* `random_graph_isRigid`, `random_graph_globallyRigid`, `random_graph_not_isRigid` (`Main`):
  Theorem 1, its version for global rigidity, and the sharpness of the range of `d`;
  `random_graph_isRigid_littleO` and `random_graph_half` below are the form with an error term and
  the case `p = 1 / 2`.
* `fact_two`, `locallyRigid_of_isRigid` (`Facts`): Fact 2 and the link to rigid motions.
* `rank_min_degree` (`Closure`), `exists_clique` (`Clique`): Lemmas 3 and 4.
* `lemma_five`, `lemma_nine`, `lemma_ten` (`Process`): Lemmas 5, 9 and 10.
* `sum_blk_le` (`Tensor`), `lemma_six` (`Pattern`): Lemma 6.
* `beta_tendsto` (`Density`), `lemma_eight` (`Deficit`): Proposition 7 and Lemma 8.
* `dense` (`Dense`), `sparse` (`Sparse`): the two cases of the proof of Theorem 1.
-/

namespace RandomGraphRigidity

open Finset Filter Topology MeasureTheory unitInterval
open scoped SimpleGraph
open CodegreeRigidity (Cfg IsGen IsRigid rk R)

/-- The definition of Krivelevich, Lew and Michaeli: a graph on `n ≥ d + 1` vertices is `d`-rigid if
and only if the rigidity matrix of some framework in `ℝ^d` has rank `d n - d (d + 1) / 2`. -/
theorem isRigid_iff_exists_rank {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : d + 1 ≤ Fintype.card V) (G : SimpleGraph V) :
    IsRigid d G ↔ ∃ p : Cfg d V, rk p G.edgeSet = d * Fintype.card V - (d + 1).choose 2 := by
  have h1 := CodegreeRigidity.R_large (show d ≤ Fintype.card V by omega)
  have h2 : (d + 1).choose 2 * 2 = d * (d + 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd,
      Nat.add_sub_cancel, mul_comm]
  have h3 : R d (Fintype.card V) = d * Fintype.card V - (d + 1).choose 2 := by
    rw [mul_assoc] at h1
    omega
  obtain ⟨P, hP⟩ := CodegreeRigidity.exists_isGen d V
  rw [CodegreeRigidity.isRigid_iff_rk G hP, ← h3]
  refine ⟨fun h => ⟨P, h⟩, fun ⟨p, hp⟩ => le_antisymm ?_ ?_⟩
  · rw [← rk_univ hP]
    exact CodegreeRigidity.rk_mono P (Set.subset_univ _)
  · rw [← hp]
    exact CodegreeRigidity.rk_le_gen hP p _

/-- **Conjecture 1.11** of Krivelevich, Lew and Michaeli with the error term `o(1)`: if
`n p(n) / log n → ∞`, then there is a sequence `δ(n) → 0` such that with probability tending to 1
the random graph `G(n, p(n))` is `d`-rigid for all `d ≤ (1 - δ(n)) (1 - √(1 - p(n))) n`. -/
theorem random_graph_isRigid_littleO (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) / Real.log n) atTop atTop) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => G(Fin n, p n)
        {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - δ n) * (1 - √(1 - p n)) * n → IsRigid d G}) atTop (𝓝 1) := by
  classical
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he1 : ∀ k, e k < 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact (div_lt_one (by positivity)).2 (by linarith)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let P : ℕ → ℕ → Prop := fun k n => ENNReal.ofReal (1 - e k) ≤ G(Fin n, p n)
    {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - e k) * (1 - √(1 - p n)) * n → IsRigid d G}
  have hP : ∀ k, ∃ N, ∀ n ≥ N, P k n := fun k => by
    refine eventually_atTop.1 ((random_graph_isRigid (he0 k) (he1 k) p hp).eventually
      (le_mem_nhds ?_))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    linarith [he0 k]
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∀ m ≥ n, P k m) n
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨N, hN⟩ := hP k
    filter_upwards [eventually_ge_atTop (max k N)] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn)
      fun m hm => hN m (((le_max_right _ _).trans hn).trans hm)
  refine ⟨fun n => e (K n), fun n => he0 _, he.comp hK, ?_⟩
  have h1 : Tendsto (fun n => ENNReal.ofReal (1 - e (K n))) atTop (𝓝 1) := by
    have := ENNReal.tendsto_ofReal ((he.comp hK).const_sub 1)
    rwa [sub_zero, ENNReal.ofReal_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one)
  obtain ⟨N, hN⟩ := hP 0
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Nat.findGreatest_spec (P := fun k => ∀ m ≥ n, P k m) (Nat.zero_le n)
    (fun m hm => hN m (hn.trans hm)) n le_rfl

/-- The constant for `p = 1/2`: for every `0 < ε < 1`, with probability tending to 1 the random
graph `G(n, 1/2)` is `d`-rigid for all `d ≤ (1 - ε) (1 - 1/√2) n`, and it is not `d`-rigid for any
`d < n` with `d ≥ (1 + ε) (1 - 1/√2) n`. -/
theorem random_graph_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : I) (hh : (h : ℝ) = 1 / 2) :
    Tendsto (fun n => G(Fin n, h)
      {G | ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - 1 / √2) * n → IsRigid d G}) atTop (𝓝 1) ∧
    Tendsto (fun n => G(Fin n, h)
      {G | ∀ d : ℕ, (1 + ε) * (1 - 1 / √2) * n ≤ d → d < n → ¬ IsRigid d G}) atTop (𝓝 1) := by
  have h1 : √(1 - (h : ℝ)) = 1 / √2 := by
    rw [hh, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (h : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by rw [hh]; norm_num)
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * (h : ℝ) / Real.log n) atTop atTop := by
    have h4 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      refine tendsto_atTop.2 fun c => ?_
      have h5 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (|c| + 1) by positivity)
      filter_upwards [h5, eventually_gt_atTop 1] with x h5 hx
      have hl := Real.log_pos hx
      rw [id, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by linarith), one_div_mul_eq_div,
        le_div_iff₀ (by positivity)] at h5
      rw [le_div_iff₀ hl]
      nlinarith [le_abs_self c]
    refine ((h4.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (show (0 : ℝ) < h by rw [hh]; norm_num)).congr fun n => ?_
    simp only [Function.comp]; ring
  have h6 := random_graph_isRigid hε0 hε1 (fun _ => h) h3
  have h7 := random_graph_not_isRigid hε0 (fun _ => h) h2
  simp only [h1] at h6 h7
  exact ⟨h6, h7⟩

end RandomGraphRigidity
