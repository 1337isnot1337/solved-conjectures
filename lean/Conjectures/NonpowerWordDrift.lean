import Conjectures.NonpowerWordComparison

/-! From the two color rows to expected changes under independent cuts.
Only changes of the observable have to be bounded. In particular, the estimates
do not assume that the expected number of cycles remains bounded. -/

namespace FerayNonpower

open Finset Equiv
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n]

/-- Geometric input at an individual permutation. The same coloring must
control all matching pairs of lists, but it can depend on the permutation. -/
def CutCover (C : Type*) (w : Fin n → Bool) (b : Bool) (B : ℕ) (β η : ℝ)
    (F : Perm V → ℝ) (W : Perm V) : Prop :=
  ∃ (c : V → C) (E : Finset V), E.card ≤ B ∧ (∀ x ∉ E, c (W x) = c x) ∧
    Thin c β ∧ ColorStable c (cutChange F w b W) η

/-- The observable change averaged over both rows of pulled-back endpoints. -/
def actualChange (w : Fin n → Bool) (b : Bool) (F : Perm V → ℝ) (g : Bool → Perm V) : ℝ :=
  pairMean (fun u v => cutChange F w b (prefixPerm w g n) (cutRow w g u) (cutRow w g v))

/-- The observable change averaged over both rows of independent endpoints. -/
def referenceChange (w : Fin n → Bool) (b : Bool) (F : Perm V → ℝ) (g : Bool → Perm V) : ℝ :=
  pairMean (cutChange F w b (prefixPerm w g n))

theorem actual_stationary (w : Fin n → Bool) (b : Bool) (F : Perm V → ℝ) :
    uniformMean (actualChange w b F) = 0 := by
  unfold uniformMean actualChange pairMean
  simp only [uniformMean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have h (u : V) : ∑ g : Bool → Perm V, ∑ v : V,
      cutChange F w b (prefixPerm w g n) (cutRow w g u) (cutRow w g v) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun v _ => switch_stationary w b F u v
  simp only [h, sum_const_zero, zero_mul]

theorem pairMean_bound {X : Type*} [Fintype X] [Nonempty X] {F : X → X → ℝ} {M : ℝ}
    (h : ∀ x y, |F x y| ≤ M) : |pairMean F| ≤ M :=
  mean_bound fun x => mean_bound (h x)

variable {C : Type*} [Fintype C] [Nonempty V]

def cutCost (n : ℕ) (M β η τ : ℝ) := η + 2 * M * ((2 * (n : ℝ))^2 * β) + 4 * M * τ

theorem drift_pointwise {w : Fin n → Bool} {b : Bool} (g : Bool → Perm V)
    {B : ℕ} {M β η τ : ℝ} {F : Perm V → ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ β) (hη : 0 ≤ η) (ht : 0 ≤ τ)
    (hF : ∀ x y, |cutChange F w b (prefixPerm w g n) x y| ≤ M)
    (hc : CutCover C w b B β η F (prefixPerm w g n)) :
    |referenceChange w b F g - actualChange w b F g| ≤ cutCost n M β η τ +
      2 * M * (if PhaseException C w B τ g then 1 else 0) := by
  by_cases h : PhaseException C w B τ g
  · rw [ite_eq_left h, mul_one]
    have ha : |actualChange w b F g| ≤ M :=
      pairMean_bound fun u v => hF (cutRow w g u) (cutRow w g v)
    have hr : |referenceChange w b F g| ≤ M := pairMean_bound hF
    refine (abs_sub _ _).trans ?_
    have cost : 0 ≤ cutCost n M β η τ := by unfold cutCost; positivity
    linarith
  obtain ⟨c,E,hE,hf,hs,ho⟩ := hc
  have hu : phaseDistance (empirical (phaseArray w g c)) 0 < τ :=
    lt_of_not_ge fun he => h ⟨c,E,hE,hf,he⟩
  rw [ite_eq_right h, mul_zero, add_zero, abs_sub_comm]
  exact (cut_comparison w g hM hη hb hs hF ho).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.le (by positivity)))

/-- Average change under a full independent list of right transpositions. -/
def drift (w : Fin n → Bool) (b : Bool) (F : Perm V → ℝ) : ℝ :=
  uniformMean (referenceChange w b F)

/-- A uniform bound on the changes, with no bound on the initial statistic. -/
def BoundedChange (w : Fin n → Bool) (b : Bool) (M : ℝ) (F : Perm V → ℝ) : Prop :=
  ∀ W x y, |cutChange F w b W x y| ≤ M

theorem drift_estimate {w : Fin n → Bool} {b : Bool} {B : ℕ} {M β η τ : ℝ}
    {F : Perm V → ℝ} (hM : 0 ≤ M) (hb : 0 ≤ β) (hη : 0 ≤ η) (ht : 0 ≤ τ)
    (hF : BoundedChange w b M F) (hc : ∀ W, CutCover C w b B β η F W) :
    |drift w b F| ≤ cutCost n M β η τ + 2 * M * exceptionFraction C V w B τ := by
  have h := mean_mono fun g => drift_pointwise g hM hb hη ht
    (hF (prefixPerm w g n)) (hc (prefixPerm w g n))
  rw [mean_add, mean_const, mean_smul, mean_event] at h
  have h' := (mean_abs _).trans h
  rw [mean_sub, actual_stationary, sub_zero] at h'
  exact h'

open Filter Topology

/-- For any fixed accuracy, a fixed number of colors and exceptions suffices
in all sufficiently large degrees. Neither bound may depend on the degree. -/
def FineCovers (w : Fin n → Bool) (b : Bool) (F : (N : ℕ) → Perm (Fin N) → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ m B : ℕ, 0 < m ∧ ∀ᶠ N in atTop,
    ∀ W, CutCover (Fin m) w b B ρ ρ (F N) W

/-- Independent right cuts are asymptotically stationary for every observable
with uniformly bounded changes and sufficiently fine color covers. -/
theorem drift_tendsto_zero {w : Fin n → Bool} (hw : NonPower w) {b : Bool}
    {F : (N : ℕ) → Perm (Fin N) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ᶠ N in atTop, BoundedChange w b M (F N)) (hc : FineCovers w b F) :
    Tendsto (fun N => drift w b (F N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := 1 + 2 * M * (2 * (n : ℝ))^2 + 4 * M + 2 * M
  have hk : 0 < K := by unfold K; positivity
  let ρ := ε / (2 * K)
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m,B,hm,he⟩ := hc ρ hp
  have : NeZero m := ⟨hm.ne'⟩
  have hlim := phase_lemma (Fin m) hw B hp
  filter_upwards [he, hF, hlim.eventually (gt_mem_nhds hp), eventually_gt_atTop (0 : ℕ)]
    with N hcover hchange hl hN
  have : NeZero N := ⟨hN.ne'⟩
  rw [Real.dist_eq, sub_zero]
  refine (drift_estimate hM hp.le hp.le hp.le hchange hcover).trans_lt ?_
  calc
    _ ≤ cutCost n M ρ ρ ρ + 2 * M * ρ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.le (by positivity))
    _ = K * ρ := by unfold cutCost K; ring
    _ = ε / 2 := by
      unfold ρ
      field_simp
    _ < ε := half_lt_self hε

end
end FerayNonpower
