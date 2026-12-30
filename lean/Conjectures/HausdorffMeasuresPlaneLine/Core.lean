import Conjectures.HausdorffMeasuresPlaneLine.Step
import Conjectures.HausdorffMeasuresPlaneLine.Product

/-!
# The random sequence of nested squares

A `Core` is an infinite sequence of families with balanced labellings. We bound the distribution of
the state after finitely many random steps from above and from below.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace HausdorffMeasuresPlaneLine

/-- The families, the orders `n i` of the squares and the labellings of the construction. -/
structure Core where
  /-- order of the squares of level `i` -/
  n : ℕ → ℕ
  /-- increments of the orders -/
  d : ℕ → ℕ
  /-- the families of blocks -/
  F : ℕ → Fam
  /-- the shifts that define the labellings -/
  sh : ℕ → ℕ × ℕ → ℕ → ℕ
  n_zero : n 0 = 0
  n_succ : ∀ i, n (i + 1) = n i + d i
  d_pos : ∀ i, 0 < d i
  valid : ∀ i, (F i).Valid (n i) ((1 / 2) ^ i * (1 / 4) ^ n i)
  K_zero : (F 0).K = 0
  bal : ∀ i, Balanced (F i) (n i) (d i) (sh i) ((1 / 4) ^ (i + 1))

/-- Pairs of independent uniform variables: one for the label and one for the other choices. -/
abbrev U : Type := I × I

namespace Core

variable (S : Core)

/-- The piece of a state of level `i`. -/
abbrev P (i : ℕ) (st : St) : Set ℂ := (S.F i).pc (S.n i) st

/-- Admissible states of level `i`. -/
abbrev V (i : ℕ) (st : St) : Prop := (S.F i).V (S.n i) st

theorem eps_lt (i : ℕ) : (1 / 4 : ℝ) ^ (i + 1) < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero i)

theorem valid' (i : ℕ) :
    (S.F (i + 1)).Valid (S.n i + S.d i) ((1 / 2) ^ (i + 1) * (1 / 4) ^ S.n (i + 1)) := by
  have := S.valid (i + 1)
  rw [S.n_succ i] at this ⊢
  exact this

/-- The step for a given label. -/
noncomputable def G (i : ℕ) : St → ℕ → I → St :=
  (exists_step (S.valid' i) (S.bal i) (eps_lt i)).choose

/-- The label. -/
noncomputable def lab (i : ℕ) : I → ℕ := (exists_label (2 ^ S.d i) (Nat.two_pow_pos _)).choose

/-- The random step from level `i` to level `i + 1`. -/
noncomputable def stp (i : ℕ) (st : St) (u : U) : St := S.G i st (S.lab i u.1) u.2

theorem G_spec (i : ℕ) :
    type_of% (exists_step (S.valid' i) (S.bal i) (eps_lt i)).choose_spec :=
  (exists_step (S.valid' i) (S.bal i) (eps_lt i)).choose_spec

theorem lab_spec (i : ℕ) :
    type_of% (exists_label (2 ^ S.d i) (Nat.two_pow_pos _)).choose_spec :=
  (exists_label (2 ^ S.d i) (Nat.two_pow_pos _)).choose_spec

theorem lab_lt (i : ℕ) (u : I) : S.lab i u < 2 ^ S.d i := (S.lab_spec i).2.1 u

theorem measurable_lab (i : ℕ) : Measurable (S.lab i) := (S.lab_spec i).1

theorem measurable_stp (i : ℕ) : Measurable fun p : St × U => S.stp i p.1 p.2 := by
  refine measurable_from_prod_countable_right fun st => ?_
  have h1 : Measurable fun p : ℕ × I => S.G i st p.1 p.2 :=
    measurable_from_prod_countable_right fun t => (S.G_spec i).1 st t
  exact h1.comp (((S.measurable_lab i).comp measurable_fst).prodMk measurable_snd)

theorem stp_V {i : ℕ} {st : St} (h : S.V i st) (u : U) : S.V (i + 1) (S.stp i st u) := by
  have := (((S.G_spec i).2 st h _ (S.lab_lt i u.1)).1 u.2).1
  change (S.F (i + 1)).V (S.n (i + 1)) _
  rw [S.n_succ]
  exact this

theorem stp_child {i : ℕ} {st : St} (h : S.V i st) (u : U) :
    ∃ l < 2 ^ S.d i, (S.stp i st u).1 =
      child (2 ^ S.d i) st.1 ((S.lab i u.1 + S.sh i st.1 l) % 2 ^ S.d i) l :=
  (((S.G_spec i).2 st h _ (S.lab_lt i u.1)).1 u.2).2

/-- The ideal transition probability. -/
noncomputable def w (i : ℕ) (st st' : St) : ℝ := wt (S.F i) (S.n i) (S.F (i + 1)) (S.n (i + 1)) st st'

theorem w_nonneg (i : ℕ) (st st' : St) : 0 ≤ S.w i st st' := wt_nonneg _ _ _ _ _ _

/-- Sums over the states of level `i`. -/
noncomputable def sts (i : ℕ) : Finset St := cells (S.n i) ×ˢ Finset.range ((S.F i).K + 1)

theorem mem_sts {i : ℕ} {st : St} : st ∈ S.sts i ↔ st.1 ∈ cells (S.n i) ∧ st.2 ≤ (S.F i).K := by
  simp [sts]

theorem V.mem_sts {i : ℕ} {st : St} (h : S.V i st) : st ∈ S.sts i := S.mem_sts.2 ⟨h.1, h.2.1⟩

theorem stp_bounds {i : ℕ} {st : St} (h : S.V i st) (φ : St → ℝ≥0∞) :
    ENNReal.ofReal (1 + (1 / 4) ^ (i + 1))⁻¹ *
        ∑ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.w i st st') * φ st' ≤
      ∫⁻ u, φ (S.stp i st u) ∧
    ∫⁻ u, φ (S.stp i st u) ≤ ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ *
        ∑ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.w i st st') * φ st' := by
  have h1 := step_bounds (S.bal i) (eps_lt i) (by positivity)
    (fun st h t ht => ((S.G_spec i).2 st h t ht).2) (S.lab_spec i).2.2 h φ
  have h2 : ∫⁻ u, φ (S.stp i st u) = ∫⁻ u₁, ∫⁻ u₂, φ (S.G i st (S.lab i u₁) u₂) := by
    rw [Measure.volume_eq_prod, lintegral_prod]
    · rfl
    · exact ((measurable_of_countable φ).comp
        ((S.measurable_stp i).comp (measurable_const.prodMk measurable_id))).aemeasurable
  rw [h2, sts, Finset.sum_product, S.n_succ]
  simp only [w, S.n_succ]
  exact h1

/-- The ideal probability of ending in the set `A`. -/
noncomputable def Psi (i : ℕ) (st : St) (A : Set ℂ) : ℝ :=
  ∑ c ∈ cells (S.n (i + 1)), ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (S.P i st) *
    (ar (cell (S.n (i + 1)) c ∩ A) / ar (cell (S.n (i + 1)) c))

theorem Psi_nonneg (i : ℕ) (st : St) (A : Set ℂ) : 0 ≤ S.Psi i st A :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (ar_nonneg _) (ar_nonneg _)) (div_nonneg (ar_nonneg _) (ar_nonneg _))

theorem measurableSet_P {i : ℕ} {st : St} (h : st.2 ≤ (S.F i).K) : MeasurableSet (S.P i st) :=
  (S.valid i).measurableSet_piece h

theorem n_mono {i j : ℕ} (h : i ≤ j) : S.n i ≤ S.n j :=
  monotone_nat_of_le_succ (fun i => by rw [S.n_succ]; omega) h

theorem le_n (i : ℕ) : i ≤ S.n i := by
  induction i with
  | zero => omega
  | succ i ih => have := S.d_pos i; rw [S.n_succ]; omega

/-- Averaging over one step does not change the ideal probabilities. -/
theorem sum_w_Psi {i : ℕ} (st : St) {A : Set ℂ} (hA : MeasurableSet A) :
    ∑ st' ∈ S.sts (i + 1), S.w i st st' * S.Psi (i + 1) st' A = S.Psi i st A := by
  rw [sts, Finset.sum_product, Psi]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [w, wt, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  set N := S.n (i + 1)
  set N' := S.n (i + 1 + 1)
  have hNN : N ≤ N' := S.n_mono (Nat.le_succ _)
  have hF := S.valid (i + 1)
  have h1 : ∀ p ∈ Finset.range ((S.F (i + 1)).K + 1),
      ar (S.P (i + 1) (c, p)) / ar (cell N c) * S.Psi (i + 1) (c, p) A =
      ∑ c'' ∈ cells N', (ar (cell N' c'' ∩ A) / ar (cell N' c'') / ar (cell N c)) *
        ar (cell N' c'' ∩ (S.F (i + 1)).piece N c p) := by
    intro p hp
    rw [Psi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c'' _ => ?_
    by_cases h0 : ar (S.P (i + 1) (c, p)) = 0
    · have : ar (cell N' c'' ∩ (S.F (i + 1)).piece N c p) = 0 :=
        le_antisymm ((ar_mono inter_subset_right (Fam.piece_finite _ _)).trans h0.le) (ar_nonneg _)
      rw [h0, this]; simp
    · have hc0 := (ar_cell_pos N c).ne'
      have hc1 := (ar_cell_pos N' c'').ne'
      change ¬ ar ((S.F (i + 1)).piece N c p) = 0 at h0
      change ar ((S.F (i + 1)).piece N c p) / ar (cell N c) *
        (ar (cell N' c'' ∩ (S.F (i + 1)).piece N c p) / ar ((S.F (i + 1)).piece N c p) *
          (ar (cell N' c'' ∩ A) / ar (cell N' c''))) = _
      field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ c'' ∈ cells N', ∑ p ∈ Finset.range ((S.F (i + 1)).K + 1),
      (ar (cell N' c'' ∩ A) / ar (cell N' c'') / ar (cell N c)) *
        ar (cell N' c'' ∩ (S.F (i + 1)).piece N c p) =
      ar (cell N' c'' ∩ (cell N c ∩ A)) / ar (cell N c) := by
    intro c'' _
    rw [← Finset.mul_sum, hF.sum_piece c (measurableSet_cell _ _)]
    have hc1 := (ar_cell_pos N' c'').ne'
    rcases cell_subset_or_disjoint hNN c c'' with h | h
    · rw [inter_eq_left.2 h, ← inter_assoc, inter_eq_left.2 h]; field_simp
    · rw [← inter_assoc, h.inter_eq]; simp [ar]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_div, sum_ar_cell ((measurableSet_cell _ _).inter hA),
    inter_eq_right.2 (inter_subset_left.trans (cell_subset_unitSq hc))]

/-- The state after `j` steps, starting from `st` at level `i`. -/
noncomputable def traj (i : ℕ) (st : St) (u : ℕ → U) : ℕ → St
  | 0 => st
  | j + 1 => S.stp (i + j) (traj i st u j) (u j)

theorem traj_cons (i : ℕ) (st : St) (a : U) (u : ℕ → U) (j : ℕ) :
    S.traj i st (cons a u) (j + 1) = S.traj (i + 1) (S.stp i st a) u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [traj, ih, traj, cons_succ]
    congr 1
    omega

theorem traj_V {i : ℕ} {st : St} (h : S.V i st) (u : ℕ → U) (j : ℕ) :
    S.V (i + j) (S.traj i st u j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact S.stp_V ih _

theorem measurable_traj (i j : ℕ) :
    Measurable fun p : St × (ℕ → U) => S.traj i p.1 p.2 j := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    exact (S.measurable_stp (i + j)).comp (ih.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurableSet_traj (i j : ℕ) (st s : St) :
    MeasurableSet {u | S.traj i st u j = s} :=
  ((S.measurable_traj i j).comp (measurable_const.prodMk measurable_id) :
    Measurable fun u => S.traj i st u j) (measurableSet_singleton s)

/-- The product measure on sequences. -/
noncomputable abbrev PU : Measure (ℕ → U) := prodM volume ℕ

/-- The part of the ideal probability that a state takes in its square. -/
noncomputable def share (i : ℕ) (st : St) : ℝ := ar (S.P i st) / ar (cell (S.n i) st.1)

theorem share_nonneg (i : ℕ) (st : St) : 0 ≤ S.share i st :=
  div_nonneg (ar_nonneg _) (ar_nonneg _)

theorem w_eq (i : ℕ) (st st' : St) (h : st' ∈ S.sts (i + 1)) :
    S.w i st st' = S.Psi i st (cell (S.n (i + 1)) st'.1) * S.share (i + 1) st' := by
  have hc := (S.mem_sts.1 h).1
  rw [Psi, Finset.sum_eq_single_of_mem _ hc]
  · rw [inter_self, div_self (ar_cell_pos _ _).ne', mul_one]; rfl
  · intro c _ hcc
    rw [(cell_disjoint hcc).inter_eq]; simp [ar]

private theorem upper_const (i : ℕ) :
    (1 - (1 / 4 : ℝ) ^ (i + 1))⁻¹ * (1 + (1 / 2) ^ (i + 1)) ≤ 1 + (1 / 2) ^ i := by
  have h1 : (1 / 4 : ℝ) ^ (i + 1) = ((1 / 2) ^ i) ^ 2 / 4 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_succ]; norm_num; ring
  have h2 : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2) ^ i / 2 := by rw [pow_succ]; ring
  have h3 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  rw [h1, h2]
  set y : ℝ := (1 / 2) ^ i
  have h5 : 0 < 1 - y ^ 2 / 4 := by nlinarith
  rw [inv_mul_le_iff₀ h5]
  nlinarith [mul_nonneg h4.le (sub_nonneg.2 h3), mul_nonneg (sq_nonneg y) (sub_nonneg.2 h3)]

private theorem lower_const (i : ℕ) :
    1 - (1 / 2) ^ (i + 1) ≤ (1 + (1 / 4 : ℝ) ^ (i + 1))⁻¹ * (1 - (1 / 2) ^ (i + 1 + 1)) := by
  have h1 : (1 / 4 : ℝ) ^ (i + 1) = ((1 / 2) ^ (i + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (i + 1 + 1) = (1 / 2) ^ (i + 1) / 2 := by rw [pow_succ]; ring
  have h3 : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 := by
    rw [pow_succ]; nlinarith [pow_le_one₀ (n := i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have h4 : (0 : ℝ) < (1 / 2) ^ (i + 1) := by positivity
  rw [h1, h2]
  set y : ℝ := (1 / 2) ^ (i + 1)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h4.le (sub_nonneg.2 h3), mul_nonneg (sq_nonneg y) h4.le]

/-- Bounds for the distribution of the state after `j + 1` steps. -/
theorem traj_bounds (j : ℕ) : ∀ (i : ℕ) (st : St), S.V i st → ∀ s ∈ S.sts (i + j + 1),
    ENNReal.ofReal ((1 - (1 / 2) ^ (i + 1)) *
        (S.Psi i st (cell (S.n (i + j + 1)) s.1) * S.share (i + j + 1) s)) ≤
      PU {u | S.traj i st u (j + 1) = s} ∧
    PU {u | S.traj i st u (j + 1) = s} ≤ ENNReal.ofReal ((1 + (1 / 2) ^ i) *
        (S.Psi i st (cell (S.n (i + j + 1)) s.1) * S.share (i + j + 1) s)) := by
  induction j with
  | zero =>
    intro i st hst s hs
    have hm : MeasurableSet {u | S.traj i st u (0 + 1) = s} :=
      S.measurableSet_traj _ _ _ _
    have h1 : PU {u | S.traj i st u (0 + 1) = s} =
        ∫⁻ a, ({s} : Set St).indicator 1 (S.stp i st a) := by
      rw [← lintegral_indicator_one hm, lintegral_cons _ (measurable_one.indicator hm)]
      refine lintegral_congr fun a => ?_
      have : ∀ u : ℕ → U, {u | S.traj i st u (0 + 1) = s}.indicator (1 : (ℕ → U) → ℝ≥0∞) (cons a u)
          = ({s} : Set St).indicator 1 (S.stp i st a) := fun u => by
        simp only [indicator_apply, mem_ofPred_eq, traj_cons, mem_singleton_iff]; rfl
      simp only [this, lintegral_const, measure_univ, mul_one]
    have h2 : ∑ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.w i st st') *
        ({s} : Set St).indicator 1 st' = ENNReal.ofReal (S.w i st s) := by
      rw [Finset.sum_eq_single_of_mem s hs]
      · simp
      · intro b _ hb; simp [hb]
    have hb := S.stp_bounds hst (({s} : Set St).indicator 1)
    rw [h2] at hb
    rw [h1]
    have hw : S.w i st s = S.Psi i st (cell (S.n (i + 0 + 1)) s.1) * S.share (i + 0 + 1) s :=
      S.w_eq i st s hs
    have hw0 : 0 ≤ S.w i st s := wt_nonneg _ _ _ _ _ _
    rw [← hw]
    have hp : (0 : ℝ) < (1 / 2) ^ (i + 1 + 1) := by positivity
    have hp' : (0 : ℝ) < (1 / 2) ^ (i + 1) := by positivity
    constructor
    · refine le_trans ?_ hb.1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw0)
      refine (lower_const i).trans ?_
      have : 0 < (1 + (1 / 4 : ℝ) ^ (i + 1))⁻¹ := by positivity
      nlinarith
    · refine hb.2.trans ?_
      have h0 : 0 < (1 - (1 / 4 : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (by linarith [eps_lt i])
      rw [← ENNReal.ofReal_mul h0.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw0)
      refine le_trans ?_ (upper_const i)
      nlinarith
  | succ j ih =>
    intro i st hst s hs
    have hidx : i + (j + 1) + 1 = (i + 1) + j + 1 := by omega
    rw [hidx] at hs ⊢
    set A := cell (S.n (i + 1 + j + 1)) s.1
    set sg := S.share (i + 1 + j + 1) s
    have hA : MeasurableSet A := measurableSet_cell _ _
    have hsg : 0 ≤ sg := S.share_nonneg _ _
    have hm : MeasurableSet {u | S.traj i st u (j + 1 + 1) = s} :=
      S.measurableSet_traj _ _ _ _
    have h1 : PU {u | S.traj i st u (j + 1 + 1) = s} =
        ∫⁻ a, (fun st' => PU {u | S.traj (i + 1) st' u (j + 1) = s}) (S.stp i st a) := by
      rw [← lintegral_indicator_one hm, lintegral_cons _ (measurable_one.indicator hm)]
      refine lintegral_congr fun a => ?_
      have hm' : MeasurableSet {u | S.traj (i + 1) (S.stp i st a) u (j + 1) = s} :=
      S.measurableSet_traj _ _ _ _
      simp only
      rw [← lintegral_indicator_one hm']
      refine lintegral_congr fun u => ?_
      simp only [indicator_apply, mem_ofPred_eq, traj_cons]; rfl
    have hsum : ∀ c : ℝ, 0 ≤ c → ∑ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.w i st st') *
        ENNReal.ofReal (c * (S.Psi (i + 1) st' A * sg)) =
        ENNReal.ofReal (c * (S.Psi i st A * sg)) := by
      intro c hc
      have h2 : ∀ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.w i st st') *
          ENNReal.ofReal (c * (S.Psi (i + 1) st' A * sg)) =
          ENNReal.ofReal ((S.w i st st' * S.Psi (i + 1) st' A) * (c * sg)) := fun st' _ => by
        rw [← ENNReal.ofReal_mul (S.w_nonneg _ _ _)]; congr 1; ring
      rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun st' _ =>
        mul_nonneg (mul_nonneg (S.w_nonneg _ _ _) (S.Psi_nonneg _ _ _)) (mul_nonneg hc hsg),
        ← Finset.sum_mul, S.sum_w_Psi st hA]
      congr 1; ring
    have hzero : ∀ st' ∈ S.sts (i + 1), ¬ S.V (i + 1) st' → S.w i st st' = 0 := by
      intro st' hs' hn
      have : ar (S.P (i + 1) st') = 0 := by
        by_contra h0
        exact hn ⟨(S.mem_sts.1 hs').1, (S.mem_sts.1 hs').2, lt_of_le_of_ne (ar_nonneg _) (Ne.symm h0)⟩
      simp only [w, wt]
      rw [show ar ((S.F (i + 1)).pc (S.n (i + 1)) st') = 0 from this]; simp
    have hb := S.stp_bounds hst fun st' => PU {u | S.traj (i + 1) st' u (j + 1) = s}
    rw [h1]
    have hx : 0 ≤ S.Psi i st A * sg := mul_nonneg (S.Psi_nonneg _ _ _) hsg
    have hp : (1 / 2 : ℝ) ^ (i + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor
    · refine le_trans ?_ hb.1
      calc ENNReal.ofReal ((1 - (1 / 2) ^ (i + 1)) * (S.Psi i st A * sg))
          ≤ ENNReal.ofReal ((1 + (1 / 4) ^ (i + 1))⁻¹ *
              ((1 - (1 / 2) ^ (i + 1 + 1)) * (S.Psi i st A * sg))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact (mul_le_mul_of_nonneg_right (lower_const i) hx).trans_eq (mul_assoc _ _ _)
        _ = ENNReal.ofReal (1 + (1 / 4) ^ (i + 1))⁻¹ * ∑ st' ∈ S.sts (i + 1),
              ENNReal.ofReal (S.w i st st') *
                ENNReal.ofReal ((1 - (1 / 2) ^ (i + 1 + 1)) * (S.Psi (i + 1) st' A * sg)) := by
            rw [hsum _ (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine mul_le_mul_right (Finset.sum_le_sum fun st' hs' => ?_) _
            by_cases hv : S.V (i + 1) st'
            · exact mul_le_mul_right (ih (i + 1) st' hv s hs).1 _
            · rw [hzero st' hs' hv]; simp
    · refine hb.2.trans ?_
      have h0 : 0 < (1 - (1 / 4 : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (by linarith [eps_lt i])
      calc _ ≤ ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * ∑ st' ∈ S.sts (i + 1),
              ENNReal.ofReal (S.w i st st') *
                ENNReal.ofReal ((1 + (1 / 2) ^ (i + 1)) * (S.Psi (i + 1) st' A * sg)) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun st' hs' => ?_) _
            by_cases hv : S.V (i + 1) st'
            · exact mul_le_mul_right (ih (i + 1) st' hv s hs).2 _
            · rw [hzero st' hs' hv]; simp
        _ = ENNReal.ofReal ((1 - (1 / 4) ^ (i + 1))⁻¹ *
              ((1 + (1 / 2) ^ (i + 1)) * (S.Psi i st A * sg))) := by
            rw [hsum _ (by positivity), ← ENNReal.ofReal_mul h0.le]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (upper_const i) hx)

end Core

end HausdorffMeasuresPlaneLine
