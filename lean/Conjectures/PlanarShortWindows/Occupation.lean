import Conjectures.PlanarShortWindows.Plain
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # One-point probabilities and hitting probabilities

`P(S_i = x) ≤ 4/(i+1)`, the expected number of returns grows logarithmically, and the sum of the
hitting probabilities weighted by `√m/|x|` is `O(m / log m)`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The one-point probabilities. -/
noncomputable def pp (i : ℕ) (x : Site) : ℝ := Pr {ω | pos ω i = x}

lemma pp_nonneg (i : ℕ) (x : Site) : 0 ≤ pp i x := Pr_nonneg _

lemma pos_cons (e : Dir) (ω : Steps) (j : ℕ) : pos (cons e ω) (j + 1) = vec e + pos ω j := by
  rw [add_comm j 1, pos_shift, shift_cons]; simp [pos]

lemma meas_pos (i : ℕ) (P : Site → Prop) : MeasurableSet {ω | P (pos ω i)} :=
  ((dep_pos i).comp P).measurableSet

lemma pp_succ (i : ℕ) (x : Site) : pp (i + 1) x = avg fun e => pp i (x - vec e) := by
  classical
  have hm := meas_pos (i + 1) (· = x)
  rw [pp, Pr_eq_integral hm, integral_cons_real ((integrable_const 1).indicator hm)]
  congr 1; funext e
  rw [pp, Pr_eq_integral (meas_pos i (· = x - vec e))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have : (pos (cons e ω) (i + 1) = x) ↔ (pos ω i = x - vec e) := by
    rw [pos_cons, eq_sub_iff_add_eq, add_comm]
  simp only [indicator_apply, mem_ofPred_eq, this]

/-- The law of a one-dimensional walk. -/
noncomputable def B1 : ℕ → ℤ → ℝ
  | 0, u => if u = 0 then 1 else 0
  | i + 1, u => (B1 i (u - 1) + B1 i (u + 1)) / 2

lemma pp_eq (i : ℕ) : ∀ x : Site, pp i x = B1 i (x.1 + x.2) * B1 i (x.1 - x.2) := by
  induction i with
  | zero =>
    intro x
    have e : pp 0 x = if x = 0 then 1 else 0 := by
      by_cases h : x = 0
      · simp [pp, h, Pr]
      · have : {ω : Steps | pos ω 0 = x} = ∅ := by ext ω; simpa using fun h2 => h h2.symm
        rw [pp, this]; simp [h, Pr]
    rw [e, B1, B1]
    by_cases h : x = 0
    · simp [h]
    · rw [ite_eq_right h]
      by_cases h1 : x.1 + x.2 = 0
      · have : x.1 - x.2 ≠ 0 := fun h2 => h (Prod.ext (show x.1 = 0 by omega) (show x.2 = 0 by omega))
        simp [this]
      · simp [h1]
  | succ i ih =>
    intro x
    rw [pp_succ, avg_eq]
    simp only [ih, B1, vec]
    norm_num
    rw [show x.1 - 1 + x.2 = x.1 + x.2 - 1 by ring, show x.1 - 1 - x.2 = x.1 - x.2 - 1 by ring,
      show x.1 + 1 + x.2 = x.1 + x.2 + 1 by ring, show x.1 + 1 - x.2 = x.1 - x.2 + 1 by ring,
      show x.1 + (x.2 - 1) = x.1 + x.2 - 1 by ring, show x.1 - (x.2 - 1) = x.1 - x.2 + 1 by ring,
      show x.1 + (x.2 + 1) = x.1 + x.2 + 1 by ring, show x.1 - (x.2 + 1) = x.1 - x.2 - 1 by ring]
    ring

lemma B1_eq (i : ℕ) : ∀ u : ℤ, B1 i u * 2 ^ i =
    if 0 ≤ i + u ∧ (i + u) % 2 = 0 then (i.choose ((i + u) / 2).toNat : ℝ) else 0 := by
  induction i with
  | zero =>
    intro u
    simp only [B1, pow_zero, mul_one, Nat.cast_zero, zero_add]
    by_cases h : u = 0
    · simp [h]
    · rw [ite_eq_right h]
      split_ifs with h1
      · have : 0 < (u / 2).toNat := by omega
        rw [Nat.choose_eq_zero_of_lt this]; simp
      · rfl
  | succ i ih =>
    intro u
    have h1 := ih (u - 1)
    have h2 := ih (u + 1)
    have e : B1 (i + 1) u * 2 ^ (i + 1) = B1 i (u - 1) * 2 ^ i + B1 i (u + 1) * 2 ^ i := by
      rw [B1, pow_succ]; ring
    rw [e, h1, h2]
    have key : ∀ k : ℕ, ((i + 1).choose (k + 1) : ℝ) = i.choose k + i.choose (k + 1) := by
      intro k; rw [Nat.choose_succ_succ]; push_cast; ring
    split_ifs with a b c c b c c
    any_goals (exfalso; push_cast at *; omega)
    · have e1 : ((((i + 1 : ℕ) : ℤ) + u) / 2).toNat = (((i : ℤ) + (u - 1)) / 2).toNat + 1 := by
        push_cast at *; omega
      have e2 : (((i : ℤ) + (u + 1)) / 2).toNat = (((i : ℤ) + (u - 1)) / 2).toNat + 1 := by
        push_cast at *; omega
      rw [e1, e2, key]
    · have e1 : ((((i + 1 : ℕ) : ℤ) + u) / 2).toNat = 0 := by push_cast at *; omega
      have e2 : (((i : ℤ) + (u + 1)) / 2).toNat = 0 := by push_cast at *; omega
      rw [e1, e2]; simp
    · simp

lemma central_bd (k : ℕ) :
    ((2 * k).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 ∧
    ((2 : ℝ) ^ (2 * k)) ^ 2 ≤ ((2 * k).choose k : ℝ) ^ 2 * (4 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom, Nat.centralBinom] at h
    have h' : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) = 2 * (2 * k + 1) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast h
    set c := ((2 * k).choose k : ℝ)
    set d := ((2 * (k + 1)).choose (k + 1) : ℝ)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : ((k : ℝ) + 1) ^ 2 * d ^ 2 = 4 * (2 * k + 1) ^ 2 * c ^ 2 := by
      rw [← mul_pow, h']; ring
    have e : ((2 : ℝ) ^ (2 * (k + 1))) ^ 2 = 16 * (2 ^ (2 * k)) ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
    have hc := sq_nonneg c
    have hp : (0 : ℝ) < (k + 1) ^ 2 := by positivity
    rw [e]
    push_cast
    constructor
    · refine le_of_mul_le_mul_left ?_ hp
      calc ((k : ℝ) + 1) ^ 2 * (d ^ 2 * (2 * (k + 1) + 1)) =
            (c ^ 2 * (2 * k + 1)) * (4 * (2 * k + 1) * (2 * k + 3)) := by linear_combination (2 * (k : ℝ) + 3) * h2
        _ ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 * (4 * (2 * (k : ℝ) + 1) * (2 * k + 3)) := by gcongr; exact ih.1
        _ ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 * (16 * ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = _ := by ring
    · refine le_of_mul_le_mul_left ?_ hp
      calc ((k : ℝ) + 1) ^ 2 * (16 * (2 ^ (2 * k)) ^ 2) ≤ ((k : ℝ) + 1) ^ 2 * (16 * (c ^ 2 * (4 * k + 1))) := by
            gcongr; exact ih.2
        _ = c ^ 2 * (16 * (k + 1) ^ 2 * (4 * k + 1)) := by ring
        _ ≤ c ^ 2 * (4 * (2 * k + 1) ^ 2 * (4 * (k + 1) + 1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hc
        _ = _ := by linear_combination (-(4 * ((k : ℝ) + 1) + 1)) * h2

lemma choose_sq_bd (i k : ℕ) : (i.choose k : ℝ) ^ 2 * (i + 1) ≤ 2 * (2 ^ i) ^ 2 := by
  have h1 : (i.choose k : ℝ) ≤ (i.choose (i / 2) : ℝ) := by exact_mod_cast Nat.choose_le_middle k i
  have h2 : (i.choose (i / 2) : ℝ) ^ 2 * (i + 1) ≤ 2 * (2 ^ i) ^ 2 := by
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have := (central_bd j).1
      rw [show 2 * j / 2 = j by omega]; push_cast at this ⊢
      nlinarith [sq_nonneg ((2 : ℝ) ^ (2 * j))]
    · rw [show (2 * j + 1) / 2 = j by omega]
      have h3 := (central_bd (j + 1)).1
      have h4 : (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ,
          ← Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = (j + 1) + j)]; ring
      rw [h4, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ (2 : ℝ) (2 * j + 1)] at h3
      push_cast at h3 ⊢
      nlinarith [sq_nonneg ((2 * j + 1).choose j : ℝ), Nat.cast_nonneg (α := ℝ) j]
  refine le_trans ?_ h2
  gcongr

lemma B1_sq_le (i : ℕ) (u : ℤ) : B1 i u ^ 2 * (i + 1) ≤ 2 := by
  have h := B1_eq i u
  have h2 : (B1 i u * 2 ^ i) ^ 2 * (i + 1) ≤ 2 * (2 ^ i) ^ 2 := by
    rw [h]; split_ifs
    · exact choose_sq_bd _ _
    · simp
  have h3 : (0 : ℝ) < (2 ^ i) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h3
  calc B1 i u ^ 2 * (i + 1) * (2 ^ i) ^ 2 = (B1 i u * 2 ^ i) ^ 2 * (i + 1) := by ring
    _ ≤ _ := h2

/-- **The local upper bound.** -/
lemma pp_le (i : ℕ) (x : Site) : pp i x ≤ 2 / (i + 1) := by
  rw [pp_eq, le_div_iff₀ (by positivity)]
  have h1 := B1_sq_le i (x.1 + x.2)
  have h2 := B1_sq_le i (x.1 - x.2)
  have : (0 : ℝ) ≤ i + 1 := by positivity
  nlinarith [sq_nonneg (B1 i (x.1 + x.2) - B1 i (x.1 - x.2))]

/-- The expected number of visits to the origin through time `m`. -/
noncomputable def gg (m : ℕ) : ℝ := ∑ i ∈ Finset.range (m + 1), pp i 0

lemma pp_even (k : ℕ) : 1 / (4 * k + 1) ≤ pp (2 * k) 0 := by
  rw [pp_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero]
  have h := B1_eq (2 * k) 0
  rw [ite_eq_left (by push_cast; omega), show ((((2 * k : ℕ) : ℤ) + 0) / 2).toNat = k by push_cast; omega] at h
  have h2 := (central_bd k).2
  rw [← h] at h2
  have h3 : (0 : ℝ) < (2 ^ (2 * k)) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ h3
  linarith [h2, (by ring : (B1 (2 * k) 0 * 2 ^ (2 * k)) ^ 2 * (4 * (k : ℝ) + 1) =
    B1 (2 * k) 0 * B1 (2 * k) 0 * (4 * k + 1) * (2 ^ (2 * k)) ^ 2)]

lemma gg_ge {m : ℕ} (hm : 1 ≤ m) : Real.log m / 8 ≤ gg m := by
  have h1 : ∑ k ∈ Finset.range (m / 2 + 1), pp (2 * k) 0 ≤ gg m := by
    have : ∑ k ∈ Finset.range (m / 2 + 1), pp (2 * k) 0 =
        ∑ i ∈ (Finset.range (m / 2 + 1)).image (2 * ·), pp i 0 :=
      (Finset.sum_image (f := fun i => pp i 0) (g := fun k => 2 * k) fun a _ b _ h => by
        simpa using h).symm
    rw [this]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pp_nonneg _ _
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_range.1 hk
    exact Finset.mem_range.2 (by omega)
  have h2 : ∑ k ∈ Finset.range (m / 2 + 1), 1 / 4 * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.range (m / 2 + 1), pp (2 * k) 0 := by
    refine Finset.sum_le_sum fun k _ => le_trans ?_ (pp_even k)
    push_cast
    rw [← one_div, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 := log_add_one_le_harmonic (m / 2 + 1)
  rw [harmonic] at h3
  push_cast at h3 h2
  rw [← Finset.mul_sum] at h2
  have h4 : Real.log m ≤ Real.log (((m / 2 : ℕ) : ℝ) + 1 + 1) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by exact_mod_cast hm) ?_
    have : m ≤ (m / 2 + 1 + 1) * 2 := by omega
    exact_mod_cast this
  have h5 : Real.log 2 ≤ Real.log (((m / 2 : ℕ) : ℝ) + 1 + 1) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (m / 2)])
  linarith

/-- The probability of a visit to `x` through time `m`. -/
noncomputable def hh (m : ℕ) (x : Site) : ℝ := Pr {ω | ∃ i ≤ m, pos ω i = x}

lemma hh_nonneg (m : ℕ) (x : Site) : 0 ≤ hh m x := Pr_nonneg _
lemma hh_le_one (m : ℕ) (x : Site) : hh m x ≤ 1 := Pr_le_one _

/-- The first visit to `x` is at time `k`. -/
def FirstHit (x : Site) (k : ℕ) (ω : Steps) : Prop := pos ω k = x ∧ ∀ j < k, pos ω j ≠ x

lemma dep_firstHit (x : Site) (k : ℕ) : Dep k (FirstHit x k) := by
  intro ω ω' h
  have e : ∀ l ≤ k, pos ω l = pos ω' l := fun l hl => (dep_pos l).mono hl ω ω' h
  refine propext (and_congr (by rw [e k le_rfl]) (forall₂_congr fun l hl => by rw [e l hl.le]))

lemma firstHit_disj (x : Site) {i j : ℕ} (hij : i ≠ j) :
    Disjoint {ω | FirstHit x i ω} {ω | FirstHit x j ω} := by
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact h2.2 i h h1.1
  · exact h1.2 j h h2.1

lemma hh_eq (m : ℕ) (x : Site) : hh m x = ∑ k ∈ Finset.range (m + 1), Pr {ω | FirstHit x k ω} := by
  classical
  have : {ω | ∃ i ≤ m, pos ω i = x} = ⋃ k ∈ Finset.range (m + 1), {ω | FirstHit x k ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨i, hi, hx⟩
      have h' : ∃ i, pos ω i = x := ⟨i, hx⟩
      exact ⟨Nat.find h', by have := Nat.find_min' h' hx; omega, Nat.find_spec h', fun j hj => Nat.find_min h' hj⟩
    · rintro ⟨k, hk, h⟩; exact ⟨k, by omega, h.1⟩
  rw [hh, this]
  exact measureReal_biUnion_finset (fun i _ j _ hij => firstHit_disj x hij)
    fun k _ => (dep_firstHit x k).measurableSet

lemma Pr_indep {k : ℕ} {D Q : Set Steps} (hD : Dep k (· ∈ D)) (hQ : MeasurableSet Q) :
    Pr {ω | ω ∈ D ∧ shift k ω ∈ Q} = Pr D * Pr Q := by
  rw [Pr_restart (Q := fun _ => Q) hD (fun _ _ _ => rfl) (fun _ => hQ), Pr_eq_integral (A := D) hD.measurableSet,
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  classical
  simp only [indicator_apply]; split_ifs <;> simp

lemma gg_hh (m : ℕ) (x : Site) : gg m * hh m x ≤ ∑ i ∈ Finset.range (2 * m + 1), pp i x := by
  have h1 : ∀ i, ∑ k ∈ Finset.range (m + 1),
      (if k ≤ i then Pr {ω | FirstHit x k ω} * pp (i - k) 0 else 0) ≤ pp i x := by
    intro i
    have e : ∀ k ∈ Finset.range (m + 1),
        (if k ≤ i then Pr {ω | FirstHit x k ω} * pp (i - k) 0 else 0) =
        Pr ({ω | FirstHit x k ω} ∩ {ω | k ≤ i ∧ pos ω i = x}) := by
      intro k _
      split_ifs with hk
      · have h3 := Pr_indep (D := {ω | FirstHit x k ω}) (dep_firstHit x k) (meas_pos (i - k) (· = 0))
        rw [pp, ← h3]
        congr 1; ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, hk, true_and]
        refine and_congr_right fun h => ?_
        have := pos_shift ω k (i - k)
        rw [Nat.add_sub_cancel' hk, h.1] at this
        rw [this]; simp
      · simp [hk, Pr]
    rw [Finset.sum_congr rfl e]
    have h2 := measureReal_biUnion_finset (μ := W) (s := Finset.range (m + 1))
      (f := fun k => {ω | FirstHit x k ω} ∩ {ω | k ≤ i ∧ pos ω i = x})
      (fun i _ j _ hij => (firstHit_disj x hij).mono inter_subset_left inter_subset_left)
      (fun k _ => (dep_firstHit x k).measurableSet.inter (meas_pos i fun z => k ≤ i ∧ z = x))
    unfold Pr
    rw [← h2]
    exact Pr_mono (iUnion₂_subset fun k _ ω h => h.2.2)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h1 i)
  rw [Finset.sum_comm, hh_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [mul_comm, gg, Finset.mul_sum]
  have e2 : ∑ i ∈ Finset.range (m + 1), Pr {ω | FirstHit x k ω} * pp i 0 =
      ∑ i ∈ (Finset.range (m + 1)).image (k + ·),
        (if k ≤ i then Pr {ω | FirstHit x k ω} * pp (i - k) 0 else 0) := by
    rw [Finset.sum_image fun a _ b _ h => by simpa using h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [e2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have := Finset.mem_range.1 hj
    exact Finset.mem_range.2 (by omega)
  · split_ifs
    · exact mul_nonneg (Pr_nonneg _) (pp_nonneg _ _)
    · exact le_rfl

/-! ### The weighted sum -/

lemma sum_inv_sqrt (N : ℕ) : ∑ k ∈ Finset.range N, 1 / √((k : ℝ) + 1) ≤ 2 * √N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1)
    have h3 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h4 : 1 / √((N : ℝ) + 1) ≤ 2 * (√((N : ℝ) + 1) - √N) := by
      rw [div_le_iff₀ h3]
      nlinarith [sq_nonneg (√((N : ℝ) + 1) - √N)]
    push_cast; linarith

/-- The weight `|a|^{-1/2}`, equal to one at zero. -/
noncomputable def wt (a : ℤ) : ℝ := 1 / √(max (|(a : ℝ)|) 1)

lemma wt_nonneg (a : ℤ) : 0 ≤ wt a := by unfold wt; positivity

lemma sum_wt (N : ℕ) : ∑ a ∈ Finset.Icc (-(N : ℤ)) N, wt a ≤ 6 * √((N : ℝ) + 1) := by
  have h1 : ∑ a ∈ Finset.Icc (-(N : ℤ)) N, wt a ≤
      ∑ k ∈ Finset.range (N + 1), (wt k + wt (-(k : ℤ))) := by
    have hsub : Finset.Icc (-(N : ℤ)) N ⊆ (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ)) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases le_total 0 a with h | h
      · left; exact ⟨a.toNat, by omega, by omega⟩
      · right; exact ⟨(-a).toNat, by omega, by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => wt_nonneg a).trans ?_
    have h2 := Finset.sum_union_inter (f := wt) (s₁ := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)))
      (s₂ := (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ)))
    have h3 : ∀ s : Finset ℤ, 0 ≤ ∑ a ∈ s, wt a := fun s => Finset.sum_nonneg fun a _ => wt_nonneg a
    rw [Finset.sum_image (f := wt) fun a _ b _ h => by simpa using h,
      Finset.sum_image (f := wt) fun a _ b _ h => by simpa using h] at h2
    rw [Finset.sum_add_distrib, ← h2]
    exact le_add_of_nonneg_right (h3 _)
  refine h1.trans ?_
  have h2 : ∀ k : ℕ, wt k + wt (-(k : ℤ)) ≤ 2 * (if k = 0 then 1 else 1 / √(k : ℝ)) := by
    intro k
    have e1 : |((k : ℤ) : ℝ)| = k := by simp
    have e2 : |((-(k : ℤ) : ℤ) : ℝ)| = k := by simp
    rw [wt, wt, e1, e2]
    by_cases hk : k = 0
    · subst hk; simp; norm_num
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      rw [max_eq_left this, ite_eq_right hk]; linarith
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true]
  have h3 := sum_inv_sqrt N
  have h4 : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h5 : 1 ≤ √((N : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) N])
  push_cast
  linarith

lemma inv_nm_le {x : Site} (h : x ≠ 0) : 1 / nm x ≤ wt x.1 * wt x.2 := by
  have h1 := one_le_nm h
  rw [wt, wt, div_mul_div_comm, one_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨nm_nonneg x, ?_⟩
  have h2 : max |(x.1 : ℝ)| 1 ≤ nm x := max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 : ℝ)])) h1
  have h3 : max |(x.2 : ℝ)| 1 ≤ nm x := max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 : ℝ)])) h1
  rw [sq]; exact mul_le_mul h2 h3 (by positivity) (nm_nonneg x)

lemma sum_pp_le (i : ℕ) (A : Finset Site) : ∑ x ∈ A, pp i x ≤ 1 := by
  classical
  have h2 := measureReal_biUnion_finset (μ := W) (s := A) (f := fun x => {ω | pos ω i = x})
    (fun x _ y _ hxy => Set.disjoint_left.2 fun ω h1 h2 => hxy (h1.symm.trans h2))
    (fun x _ => meas_pos i (· = x))
  have : ∑ x ∈ A, pp i x = _ := h2.symm
  rw [this]; exact Pr_le_one _

lemma sum_pp_inv (i : ℕ) (A : Finset Site) (hA : (0 : Site) ∉ A) :
    ∑ x ∈ A, pp i x * (1 / nm x) ≤ 145 / √((i : ℝ) + 1) := by
  classical
  set ρ := √((i : ℝ) + 1) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hρ2 : ρ ^ 2 = i + 1 := Real.sq_sqrt (by positivity)
  set N := ⌊ρ⌋₊ with hN
  have hNρ : (N : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  let B : Finset Site := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have h1 : ∀ x ∈ A, pp i x * (1 / nm x) ≤
      (if x ∈ B then 2 / (i + 1) * (wt x.1 * wt x.2) else 0) + pp i x * (1 / ρ) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hA (h ▸ hx)
    have hp := pp_nonneg i x
    split_ifs with hB
    · have := mul_le_mul (pp_le i x) (inv_nm_le hx0) (by have := nm_nonneg x; positivity) (by positivity)
      have h3 : 0 ≤ pp i x * (1 / ρ) := by positivity
      linarith
    · have : ρ ≤ nm x := by
        by_contra h
        push Not at h
        apply hB
        have h2 : ∀ a : ℤ, |(a : ℝ)| ≤ nm x → a ∈ Finset.Icc (-(N : ℤ)) N := by
          intro a ha
          have : ((a.natAbs : ℕ) : ℝ) ≤ ρ := by rw [Nat.cast_natAbs]; push_cast; linarith
          have := Nat.le_floor this
          rw [Finset.mem_Icc]; omega
        exact Finset.mem_product.2 ⟨h2 _ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 : ℝ)])),
          h2 _ (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 : ℝ)]))⟩
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) this) hp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  have h2 : ∑ x ∈ A.filter (· ∈ B), 2 / ((i : ℝ) + 1) * (wt x.1 * wt x.2) ≤ 144 / ρ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := B) (fun x hx => (Finset.mem_filter.1 hx).2)
      fun x _ _ => mul_nonneg (by positivity) (mul_nonneg (wt_nonneg _) (wt_nonneg _))).trans ?_
    rw [← Finset.mul_sum]
    have e : ∑ x ∈ B, wt x.1 * wt x.2 = (∑ a ∈ Finset.Icc (-(N : ℤ)) N, wt a) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    rw [e, ← hρ2]
    have h3 := sum_wt N
    have h4 : 0 ≤ ∑ a ∈ Finset.Icc (-(N : ℤ)) N, wt a := Finset.sum_nonneg fun a _ => wt_nonneg a
    have h5 := pow_le_pow_left₀ h4 h3 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h5
    calc 2 / ρ ^ 2 * (∑ a ∈ Finset.Icc (-(N : ℤ)) N, wt a) ^ 2 ≤ 2 / ρ ^ 2 * (72 * ρ) := by
          gcongr; nlinarith
      _ = _ := by field_simp; norm_num
  have h3 : (∑ x ∈ A, pp i x) * (1 / ρ) ≤ 1 / ρ := mul_le_of_le_one_left (by positivity) (sum_pp_le i A)
  calc _ ≤ 144 / ρ + 1 / ρ := add_le_add h2 h3
    _ = _ := by ring

/-- **The weighted sum of hitting probabilities.** -/
lemma sum_hh_inv {m : ℕ} (hm : 2 ≤ m) (A : Finset Site) (hA : (0 : Site) ∉ A) :
    ∑ x ∈ A, hh m x * (√m / nm x) ≤ 5000 * m / Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hg := gg_ge (by omega : 1 ≤ m)
  have h1 : Real.log m / 8 * ∑ x ∈ A, hh m x * (1 / nm x) ≤ 145 * (2 * √((2 * m + 1 : ℕ) : ℝ)) := by
    calc Real.log m / 8 * ∑ x ∈ A, hh m x * (1 / nm x)
        ≤ gg m * ∑ x ∈ A, hh m x * (1 / nm x) := by
          refine mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg fun x _ => ?_)
          have := nm_nonneg x; have := hh_nonneg m x; positivity
      _ = ∑ x ∈ A, (gg m * hh m x) * (1 / nm x) := by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ ≤ ∑ x ∈ A, (∑ i ∈ Finset.range (2 * m + 1), pp i x) * (1 / nm x) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (gg_hh m x) ?_
          have := nm_nonneg x; positivity
      _ = ∑ i ∈ Finset.range (2 * m + 1), ∑ x ∈ A, pp i x * (1 / nm x) := by
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ Finset.range (2 * m + 1), 145 * (1 / √((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ => (sum_pp_inv i A hA).trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_sqrt _) (by norm_num)
  have h2 : √((2 * m + 1 : ℕ) : ℝ) ≤ 2 * √m := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hm0.le]; push_cast
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h3 : ∑ x ∈ A, hh m x * (√m / nm x) = √m * ∑ x ∈ A, hh m x * (1 / nm x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  rw [h3, le_div_iff₀ hl]
  have h4 := Real.sq_sqrt hm0.le
  have h5 : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  nlinarith

end PlanarShortWindows
