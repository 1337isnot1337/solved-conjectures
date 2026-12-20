import Conjectures.BrownCameronStability.RootObstruction
import Conjectures.BrownCameronStability.Assembly
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Brown–Cameron: random graphs are not almost surely stable

For every fixed `0 < p < 1` and `G ∼ G(n,p)`,

* `limsup_n Pr(I_G has a zero with positive real part) ≥ 1 - e^{-(1-p)^2}`, and
* `limsup_n Pr(the coefficients of I_G are not log-concave) ≥ 1 - e^{-(1-p)}`,

where `I_G(z) = ∑_j i_j(G) z^j` is the independence polynomial. `G(n,p)` is the finite
probability on `SimpleGraph (Fin n)` giving `G` the weight `p^{|E|} (1-p)^{binom(n,2) - |E|}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Polynomial Filter Topology

namespace BrownCameronStability

open Classical in
/-- The probability of an event under `G(n,p)` (labelled graphs on `Fin n`, independent edges). -/
noncomputable def gnpProb (n : ℕ) (p : ℝ) (A : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n),
    if A G then p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card) else 0

open Classical in
/-- `i_j(G)`: the number of independent sets of size `j`. -/
noncomputable def indepCount {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  (G.indepSetFinset j).card

/-- The independence polynomial `I_G(z) = ∑_j i_j(G) z^j`. -/
noncomputable def indepPoly {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (indepCount G j : ℝ) * Polynomial.X ^ j

/-- `I_G` has a complex zero with strictly positive real part. -/
def HasRootRePos {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ z : ℂ, aeval z (indepPoly G) = 0 ∧ 0 < z.re

/-- The coefficient sequence of `I_G` is not log-concave. -/
def NotLogConcave {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ j, 1 ≤ j ∧ indepCount G j ^ 2 < indepCount G (j - 1) * indepCount G (j + 1)

variable {n : ℕ}

/-! ### Bridge to the product space -/

lemma gnpProb_eq (p : ℝ) (A : SimpleGraph (Fin n) → Prop) :
    gnpProb n p A = pr p (fun ω => A (toGraph ω)) := by
  classical
  unfold gnpProb pr ex
  symm
  refine Fintype.sum_bijective toGraph toGraph_bijective _ _ ?_
  intro ω
  by_cases h : A (toGraph ω)
  · rw [ind_of (A := fun ω => A (toGraph ω)) h, mul_one, ite_pos' h, wt_eq]
  · rw [ind_of_not (A := fun ω => A (toGraph ω)) h, mul_zero, ite_neg' h]

lemma gnpProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : SimpleGraph (Fin n) → Prop) :
    gnpProb n p A ≤ 1 := by
  rw [gnpProb_eq]; exact pr_le_one hp0 hp1 _

lemma gnpProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : SimpleGraph (Fin n) → Prop) :
    0 ≤ gnpProb n p A := by
  rw [gnpProb_eq]; exact pr_nonneg hp0 hp1 _

lemma indepCount_toGraph (ω : Omega n) (j : ℕ) : indepCount (toGraph ω) j = X j ω := by
  classical
  unfold indepCount X
  congr 1
  ext S
  simp only [SimpleGraph.mem_indepSetFinset_iff, Finset.mem_filter, kSets,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [← isIndepSet_toGraph_iff]
  constructor
  · intro h; exact ⟨h.card_eq, h.isIndepSet⟩
  · intro h; exact ⟨h.2, h.1⟩

/-! ### The independence polynomial -/

lemma indepCount_eq_zero_of_gt (G : SimpleGraph (Fin n)) {j : ℕ} (hj : n < j) :
    indepCount G j = 0 := by
  classical
  unfold indepCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [SimpleGraph.mem_indepSetFinset_iff] at hS
  have := Finset.card_le_univ S
  rw [Fintype.card_fin, hS.card_eq] at this
  omega

lemma coeff_indepPoly (G : SimpleGraph (Fin n)) (j : ℕ) :
    (indepPoly G).coeff j = indepCount G j := by
  unfold indepPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [indepCount_eq_zero_of_gt G (by omega)]; simp

/-- Heredity: no independent `(k+1)`-set means none larger. -/
lemma indepCount_eq_zero_of_ge (G : SimpleGraph (Fin n)) {k j : ℕ} (h0 : indepCount G (k + 1) = 0)
    (hj : k + 1 ≤ j) : indepCount G j = 0 := by
  classical
  unfold indepCount at h0 ⊢
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0 ⊢
  intro S hS
  rw [SimpleGraph.mem_indepSetFinset_iff] at hS
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by rw [hS.card_eq]; exact hj)
  apply h0 T
  rw [SimpleGraph.mem_indepSetFinset_iff]
  exact ⟨hS.isIndepSet.mono (by exact_mod_cast hTS), hT⟩

/-- The four top coefficients force a zero in the open right half-plane. -/
theorem hasRootRePos_of_counts (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 3 ≤ k)
    (h1 : 1 ≤ indepCount G k) (h0 : indepCount G (k + 1) = 0)
    (hlt : indepCount G (k - 1) * indepCount G (k - 2) < indepCount G k * indepCount G (k - 3)) :
    HasRootRePos G := by
  have hdeg : (indepPoly G).natDegree = k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_indepPoly, indepCount_eq_zero_of_ge G h0 (by exact_mod_cast hN)]
      simp
    · rw [coeff_indepPoly]; exact_mod_cast (show indepCount G k ≠ 0 by omega)
  have hlead : 0 < (indepPoly G).leadingCoeff := by
    rw [leadingCoeff, hdeg, coeff_indepPoly]; exact_mod_cast h1
  apply exists_root_re_pos_of_coeff_lt (indepPoly G) k hk hdeg hlead
  simp only [coeff_indepPoly]
  exact_mod_cast hlt

/-! ### Main theorems -/

/-- Lower bound on the limsup from frequent lower bounds along the tuned orders. -/
lemma limsup_ge_of_tuned {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : ∀ n, SimpleGraph (Fin n) → Prop)
    (target : ℝ)
    (h : ∀ c < target, ∃ f : ℕ → ℕ, (∀ k, k ≤ f k) ∧ ∀ᶠ k in atTop, c ≤ gnpProb (f k) p (A (f k))) :
    target ≤ limsup (fun n => gnpProb n p (A n)) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨f, hf, hev⟩ := h c hc
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    exact ⟨f (max K N), le_trans (le_max_right K N) (hf _), hK _ (le_max_left K N)⟩
  · exact isBoundedUnder_of ⟨1, fun n => gnpProb_le_one hp0 hp1 _⟩

/-- Choosing `λ` close to a positive bound `b`. -/
lemma exists_lam {b c : ℝ} (hb : 0 < b) (hc : c < 1 - Real.exp (-b)) :
    ∃ lam δ, 0 < lam ∧ lam < b ∧ 0 < δ ∧ c ≤ 1 - Real.exp (-lam) - δ := by
  have hcont : Continuous (fun x : ℝ => 1 - Real.exp (-x)) := by fun_prop
  have hev := (hcont.tendsto b).eventually (lt_mem_nhds (show (c + 1 - Real.exp (-b)) / 2 <
    1 - Real.exp (-b) by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set lam := b - min r b / 2 with hlam
  have hmin : 0 < min r b := lt_min hr hb
  refine ⟨lam, (1 - Real.exp (-b) - c) / 2, ?_, ?_, ?_, ?_⟩
  · have := min_le_right r b; rw [hlam]; linarith
  · rw [hlam]; linarith
  · linarith
  · have hd : dist lam b < r := by
      rw [Real.dist_eq, hlam, show b - min r b / 2 - b = -(min r b / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      have := min_le_left r b; linarith
    have := hball hd
    linarith

/-- The fourth root of `1 - p`. -/
lemma exists_rho {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ^ 4 = 1 - p := by
  refine ⟨Real.sqrt (Real.sqrt (1 - p)), ?_, ?_, ?_⟩
  · apply Real.sqrt_pos.mpr; apply Real.sqrt_pos.mpr; linarith
  · rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos, one_pow]; linarith
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]

/-- **Brown–Cameron Problem 2 (negative answer).** For every fixed `0 < p < 1`,
`limsup_n Pr_{G(n,p)}(I_G has a zero with positive real part) ≥ 1 - e^{-(1-p)^2}`. -/
theorem limsup_prob_hasRootRePos_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p) ^ 2) ≤
      limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop := by
  obtain ⟨ρ, hρ0, hρ1, hρ4⟩ := exists_rho hp0 hp1
  apply limsup_ge_of_tuned hp0.le hp1.le (fun n G => HasRootRePos G)
  intro c hc
  obtain ⟨lam, δ, hlam0, hlamb, hδ, hcl⟩ := exists_lam (by nlinarith : (0:ℝ) < (1 - p) ^ 2) hc
  refine ⟨nk (ρ ^ 4) lam, fun k => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Nat.zero_le _
    · exact (nk_spec (lam := lam) (by positivity) hk).1
  · have hlq : lam < (ρ ^ 4) ^ 2 := by rw [hρ4]; exact hlamb
    filter_upwards [ev_pr_hurwitz hρ0 hρ1 hlam0 hlq hδ, eventually_ge_atTop 3] with k hk hk3
    rw [gnpProb_eq]
    refine le_trans hcl (le_trans hk ?_)
    rw [hρ4, sub_sub_cancel]
    apply pr_mono hp0.le hp1.le
    intro ω ⟨h1, h0, hlt⟩
    apply hasRootRePos_of_counts (toGraph ω) hk3 <;> simp only [indepCount_toGraph] <;> assumption

/-- **Failure of log-concavity (consequence of Brown–Cameron Conjecture 3.2).** For every fixed
`0 < p < 1`, `limsup_n Pr_{G(n,p)}(coefficients of I_G not log-concave) ≥ 1 - e^{-(1-p)}`. -/
theorem limsup_prob_notLogConcave_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p)) ≤
      limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop := by
  obtain ⟨ρ, hρ0, hρ1, hρ4⟩ := exists_rho hp0 hp1
  apply limsup_ge_of_tuned hp0.le hp1.le (fun n G => NotLogConcave G)
  intro c hc
  obtain ⟨lam, δ, hlam0, hlamb, hδ, hcl⟩ := exists_lam (by linarith : (0:ℝ) < 1 - p) hc
  refine ⟨nk (ρ ^ 4) lam, fun k => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Nat.zero_le _
    · exact (nk_spec (lam := lam) (by positivity) hk).1
  · have hlq : lam < ρ ^ 4 := by rw [hρ4]; exact hlamb
    filter_upwards [ev_pr_lc hρ0 hρ1 hlam0 hlq hδ, eventually_ge_atTop 3] with k hk hk3
    rw [gnpProb_eq]
    refine le_trans hcl (le_trans hk ?_)
    rw [hρ4, sub_sub_cancel]
    apply pr_mono hp0.le hp1.le
    intro ω ⟨h1, hlt⟩
    refine ⟨k - 1, by omega, ?_⟩
    have e1 : k - 1 - 1 = k - 2 := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2]
    simp only [indepCount_toGraph]
    exact hlt

/-- Elementary (frequently) form of the root statement. -/
theorem frequently_prob_hasRootRePos_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop,
      1 - Real.exp (-(1 - p) ^ 2) - ε ≤ gnpProb n p (fun G => HasRootRePos G) := by
  have h := limsup_prob_hasRootRePos_ge p hp0 hp1
  have hlt : 1 - Real.exp (-(1 - p) ^ 2) - ε <
      limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop := by linarith
  have := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (fun n => gnpProb_nonneg hp0.le hp1.le _)) hlt
  exact this.mono (fun n hn => hn.le)

/-- Elementary (frequently) form of the log-concavity statement. -/
theorem frequently_prob_notLogConcave_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop,
      1 - Real.exp (-(1 - p)) - ε ≤ gnpProb n p (fun G => NotLogConcave G) := by
  have h := limsup_prob_notLogConcave_ge p hp0 hp1
  have hlt : 1 - Real.exp (-(1 - p)) - ε <
      limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop := by linarith
  have := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (fun n => gnpProb_nonneg hp0.le hp1.le _)) hlt
  exact this.mono (fun n hn => hn.le)

/-- **Main theorem** (both assertions of `results/brown-cameron-stability`). -/
theorem brown_cameron_stability (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - Real.exp (-(1 - p) ^ 2) ≤
        limsup (fun n => gnpProb n p (fun G => HasRootRePos G)) atTop ∧
      1 - Real.exp (-(1 - p)) ≤
        limsup (fun n => gnpProb n p (fun G => NotLogConcave G)) atTop :=
  ⟨limsup_prob_hasRootRePos_ge p hp0 hp1, limsup_prob_notLogConcave_ge p hp0 hp1⟩

end BrownCameronStability

