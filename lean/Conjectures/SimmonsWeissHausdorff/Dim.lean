import Conjectures.SimmonsWeissHausdorff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Hausdorff measure of `F_N` in its dimension

`F_N` is coded by `ℕ → Fin N`. A pressure argument on the sums `∑ q_w^{-2t}` gives a
dimension `δ` with `0 < μH[δ] F_N < ∞`, and every two further digits keep a fixed
proportion of the measure of a cylinder.
-/

open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace SimmonsWeissHausdorff

variable {N : ℕ}

/-- The digits `1, …, N` coded by `ω`. -/
def dig (ω : ℕ → Fin N) : ℕ → ℕ := fun i => (ω i).val + 1

lemma dig_pos (ω : ℕ → Fin N) : Pos (dig ω) := fun i => by simp [dig]

lemma dig_le (ω : ℕ → Fin N) (i) : dig ω i ≤ N := (ω i).isLt

/-- The point of `F_N` coded by `ω`. -/
noncomputable def pt (ω : ℕ → Fin N) : ℝ := val (dig ω)

/-- The cylinder of the first `n` letters of `ω`. -/
def cyl {α : Type*} (ω : ℕ → α) (n : ℕ) : Set (ℕ → α) := {ω' | ∀ i < n, ω' i = ω i}

lemma self_mem_cyl {α : Type*} (ω : ℕ → α) (n : ℕ) : ω ∈ cyl ω n := fun _ _ => rfl

lemma isOpen_cyl {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (ω : ℕ → α) (n : ℕ) :
    IsOpen (cyl ω n) := by
  have : cyl ω n = (Set.Iio n).pi fun i => {ω i} := by ext; simp [cyl, Set.mem_pi]
  rw [this]
  exact isOpen_set_pi (Set.finite_Iio n) fun _ _ => isOpen_discrete _

/-- Every open set around `ω` contains a cylinder of `ω`. -/
lemma exists_cyl_subset {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {ω : ℕ → α}
    {U : Set (ℕ → α)} (hU : IsOpen U) (hω : ω ∈ U) : ∃ n, ∀ m ≥ n, cyl ω m ⊆ U := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hU ω hω
  refine ⟨I.sup id + 1, fun m hm ω' hω' => hsub fun i hi => ?_⟩
  have : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [hω' i (by omega)]
  exact (hu i hi).2

lemma contin_congr {a b : ℕ → ℕ} {u0 u1 n : ℕ} (h : ∀ i, i + 1 < n → a i = b i) :
    contin a u0 u1 n = contin b u0 u1 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      show a n * contin a u0 u1 (n + 1) + contin a u0 u1 n = _
      rw [ih (n + 1) (by omega) fun i hi => h i (by omega),
        ih n (by omega) fun i hi => h i (by omega), h n (by omega)]
      rfl

lemma frac_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) (t : ℝ) :
    frac a n t = frac b n t := by
  unfold frac pp qq
  rw [contin_congr (a := a) (b := b) (n := n) fun i hi => h i (by omega),
    contin_congr (a := a) (b := b) (n := n + 1) fun i hi => h i (by omega),
    contin_congr (a := a) (b := b) (n := n) (u0 := 0) fun i hi => h i (by omega),
    contin_congr (a := a) (b := b) (n := n + 1) (u0 := 0) fun i hi => h i (by omega)]

lemma pt_eq_frac (ω : ℕ → Fin N) (n : ℕ) :
    pt ω = frac (dig ω) n (pt fun i => ω (n + i)) :=
  val_eq_frac (dig_pos ω) n

lemma image_pt_cyl (ω : ℕ → Fin N) (n : ℕ) :
    pt '' cyl ω n = frac (dig ω) n '' Set.range (pt (N := N)) := by
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨_, ⟨fun i => σ (n + i), rfl⟩, ?_⟩
    rw [pt_eq_frac σ n]
    exact frac_congr (fun i hi => by simp [dig, hσ i hi]) _
  · rintro ⟨y, ⟨τ, rfl⟩, rfl⟩
    let σ : ℕ → Fin N := fun i => if i < n then ω i else τ (i - n)
    have hσ : σ ∈ cyl ω n := fun i hi => ite_eq_left hi
    refine ⟨σ, hσ, ?_⟩
    have ht : (fun i => σ (n + i)) = τ := by
      funext i
      simp [σ]
    rw [pt_eq_frac σ n, ht]
    exact frac_congr (fun i hi => by simp [dig, hσ i hi]) _

/-- The denominator `q_n` of the word `ω 0, …, ω (n-1)`. -/
noncomputable def Q (ω : ℕ → Fin N) (n : ℕ) : ℝ := qq (dig ω) (n + 1)

lemma one_le_Q (ω : ℕ → Fin N) (n) : 1 ≤ Q ω n := by
  unfold Q
  exact_mod_cast qq_pos (dig_pos ω) n

lemma Q_pos (ω : ℕ → Fin N) (n) : 0 < Q ω n := lt_of_lt_of_le one_pos (one_le_Q ω n)

lemma Q_congr {ω σ : ℕ → Fin N} {n} (h : ∀ i < n, ω i = σ i) : Q ω n = Q σ n := by
  unfold Q qq
  rw [contin_congr (a := dig ω) (b := dig σ) (n := n + 1) fun i hi => by
    simp [dig, h i (by omega)]]

lemma Q_le_pow (ω : ℕ → Fin N) (n) : Q ω n ≤ ((N : ℝ) + 1) ^ n := by
  have : qq (dig ω) (n + 1) ≤ (N + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [qq_add_two, pow_succ']
      have h1 := Nat.mul_le_mul (dig_le ω n) ih
      have h2 := le_trans (qq_mono (dig_pos ω) n) ih
      rw [add_mul, one_mul]
      omega
  unfold Q
  exact_mod_cast this

lemma pow_le_Q (ω : ℕ → Fin N) (k n) (h : 2 * k ≤ n) : (2 : ℝ) ^ k ≤ Q ω n := by
  have : 2 ^ k ≤ qq (dig ω) (n + 1) := by
    induction k generalizing n with
    | zero => simpa using qq_pos (dig_pos ω) n
    | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have h1 := ih m (by omega)
      have h2 := qq_mono (dig_pos ω) (m + 1)
      have h3 := Nat.mul_le_mul_right (qq (dig ω) (m + 2)) (dig_pos ω (m + 1))
      rw [qq_add_two (dig ω) (m + 1), pow_succ]
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 ⊢
      omega
  unfold Q
  exact_mod_cast this

lemma mat_add (a : ℕ → ℕ) (n m : ℕ) : mat a (n + m) = mat a n * mat (shift n a) m := by
  induction m with
  | zero => simp [mat_zero]
  | succ m ih => rw [← Nat.add_assoc, mat_succ, ih, mat_succ, mul_assoc]; rfl

lemma Q_add (ω : ℕ → Fin N) (n m) :
    Q ω n * Q (fun i => ω (n + i)) m ≤ Q ω (n + m) ∧
      Q ω (n + m) ≤ 2 * (Q ω n * Q (fun i => ω (n + i)) m) := by
  set a := dig ω with ha
  set b := dig (fun i => ω (n + i)) with hb
  have h := congrFun (congrFun (mat_add a n m) 1) 1
  have hab : shift n a = b := rfl
  rw [hab, Matrix.mul_apply, Fin.sum_univ_two] at h
  simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  have h' : qq a (n + m + 1) = qq a n * pp b (m + 1) + qq a (n + 1) * qq b (m + 1) := by
    exact_mod_cast h
  have h1 := Nat.mul_le_mul (qq_mono (dig_pos ω) n) (pp_le_qq (dig_pos fun i => ω (n + i)) m)
  rw [← ha, ← hb] at h1
  unfold Q
  rw [← ha, ← hb]
  constructor
  · exact_mod_cast (show qq a (n + 1) * qq b (m + 1) ≤ qq a (n + m + 1) by omega)
  · exact_mod_cast (show qq a (n + m + 1) ≤ 2 * (qq a (n + 1) * qq b (m + 1)) by omega)

/-! ## The partition sums -/

section Pressure

variable [NeZero N]

/-- A word extended to a sequence. -/
def pad {n : ℕ} (w : Fin n → Fin N) : ℕ → Fin N := fun i => if h : i < n then w ⟨i, h⟩ else 0

/-- The weight `q_w^{-2t}`. -/
noncomputable def weight (t : ℝ) (ω : ℕ → Fin N) (n : ℕ) : ℝ := Q ω n ^ (-(2 * t))

/-- The partition sum over words of length `n`. -/
noncomputable def Z (N : ℕ) [NeZero N] (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin N, weight t (pad w) n

omit [NeZero N] in
lemma weight_pos (t : ℝ) (ω : ℕ → Fin N) (n) : 0 < weight t ω n :=
  Real.rpow_pos_of_pos (Q_pos ω n) _

lemma weight_append {t : ℝ} (ht : 0 ≤ t) {n m} (u : Fin n → Fin N) (v : Fin m → Fin N) :
    weight t (pad (Fin.append u v)) (n + m) ≤ weight t (pad u) n * weight t (pad v) m ∧
      (4 : ℝ) ^ (-t) * (weight t (pad u) n * weight t (pad v) m)
        ≤ weight t (pad (Fin.append u v)) (n + m) := by
  have h := Q_add (pad (Fin.append u v)) n m
  have e1 : Q (pad (Fin.append u v)) n = Q (pad u) n := by
    refine Q_congr fun i hi => ?_
    have : i < n + m := by omega
    simp only [pad, dite_eq_left hi, dite_eq_left this]
    exact Fin.append_left u v ⟨i, hi⟩
  have e2 : Q (fun i => pad (Fin.append u v) (n + i)) m = Q (pad v) m := by
    refine Q_congr fun i hi => ?_
    have : n + i < n + m := by omega
    simp only [pad, dite_eq_left hi, dite_eq_left this]
    exact Fin.append_right u v ⟨i, hi⟩
  rw [e1, e2] at h
  have hu := Q_pos (pad u) n
  have hv := Q_pos (pad v) m
  have hz : -(2 * t) ≤ 0 := by linarith
  unfold weight
  rw [← Real.mul_rpow hu.le hv.le]
  refine ⟨Real.rpow_le_rpow_of_nonpos (mul_pos hu hv) h.1 hz, ?_⟩
  have h4 : (4 : ℝ) ^ (-t) = (2 : ℝ) ^ (-(2 * t)) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [h4, ← Real.mul_rpow (by norm_num) (mul_pos hu hv).le]
  exact Real.rpow_le_rpow_of_nonpos (Q_pos _ _) h.2 hz

lemma Z_add_eq (t : ℝ) (n m) :
    Z N t (n + m) = ∑ u : Fin n → Fin N, ∑ v : Fin m → Fin N,
      weight t (pad (Fin.append u v)) (n + m) := by
  unfold Z
  rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  rfl

lemma Z_add {t : ℝ} (ht : 0 ≤ t) (n m) :
    Z N t (n + m) ≤ Z N t n * Z N t m ∧ (4 : ℝ) ^ (-t) * (Z N t n * Z N t m) ≤ Z N t (n + m) := by
  rw [Z_add_eq]
  unfold Z
  rw [Finset.sum_mul_sum]
  constructor
  · exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (weight_append ht u v).1
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (weight_append ht u v).2

lemma Z_zero (t : ℝ) : Z N t 0 = 1 := by simp [Z, weight, Q]

lemma Z_pos (t : ℝ) (n) : 0 < Z N t n :=
  Finset.sum_pos (fun _ _ => weight_pos _ _ _) Finset.univ_nonempty

lemma Z_mul_le {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) : Z N t (n * k) ≤ Z N t n ^ k := by
  induction k with
  | zero => simp [Z_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact le_trans (Z_add ht _ _).1 (mul_le_mul_of_nonneg_right ih (Z_pos _ _).le)

lemma le_Z_mul {t : ℝ} (ht : 0 ≤ t) (m k : ℕ) :
    ((4 : ℝ) ^ (-t) * Z N t m) ^ k * Z N t m ≤ Z N t (m * (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : (0 : ℝ) < 4 ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
    have hm := Z_pos (N := N) t m
    have h := (Z_add (N := N) ht (m * (k + 1)) m).2
    rw [Nat.mul_succ m (k + 1)]
    refine le_trans ?_ h
    calc ((4 : ℝ) ^ (-t) * Z N t m) ^ (k + 1) * Z N t m
        = 4 ^ (-t) * ((((4 : ℝ) ^ (-t) * Z N t m) ^ k * Z N t m) * Z N t m) := by ring
      _ ≤ _ := by gcongr

lemma continuous_Z (n) : Continuous fun t => Z N t n := by
  unfold Z weight
  refine continuous_finsetSum _ fun w _ => ?_
  exact Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl (Q_pos _ _).ne'

/-- The dimension: a `δ > 0` for which all partition sums are bounded above and below. -/
lemma exists_dimension (hN : 2 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, 1 ≤ Z N δ n ∧ Z N δ n ≤ 4 ^ δ := by
  set T : Set ℝ := {t | 0 ≤ t ∧ ∀ m, 1 ≤ m → Z N t m ≤ 4 ^ t} with hT
  have hne : T.Nonempty := by
    refine ⟨N, Nat.cast_nonneg _, fun m _ => ?_⟩
    have h4N : (4 : ℝ) ^ (N : ℝ) = 4 ^ N := Real.rpow_natCast 4 N
    have hN2 : N ^ 2 ≤ 4 ^ N := by
      have := Nat.lt_two_pow_self (n := N)
      calc N ^ 2 ≤ (2 ^ N) ^ 2 := Nat.pow_le_pow_left this.le 2
        _ = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hN1 : N ≤ 4 ^ N := le_trans (Nat.le_self_pow two_ne_zero N) hN2
    set k := m / 2 with hk
    have hbound : ∀ w : Fin m → Fin N,
        weight (N : ℝ) (pad w) m ≤ ((2 : ℝ) ^ k) ^ (-(2 * (N : ℝ))) := fun w =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_Q _ _ _ (by omega))
        (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith)
    have hsum : Z N N m ≤ (N : ℝ) ^ m * ((2 : ℝ) ^ k) ^ (-(2 * (N : ℝ))) := by
      refine le_trans (Finset.sum_le_sum fun w _ => hbound w) (le_of_eq ?_)
      simp
    have hr : ((2 : ℝ) ^ k) ^ (-(2 * (N : ℝ))) = (((4 : ℝ) ^ N) ^ k)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, ← pow_mul, ← pow_mul,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring_nf
    have hmk : (N : ℝ) ^ m ≤ ((N : ℝ) ^ 2) ^ k * N := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega)
    rw [h4N]
    refine le_trans hsum ?_
    rw [hr, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine le_trans hmk (le_trans (le_of_eq (mul_comm _ _)) ?_)
    gcongr
    · exact_mod_cast hN1
    · exact_mod_cast hN2
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  have hclosed : IsClosed T := by
    have : T = Set.Ici 0 ∩ ⋂ m, ⋂ _ : 1 ≤ m, {t | Z N t m ≤ 4 ^ t} := by
      ext t
      simp [hT]
    rw [this]
    refine isClosed_Ici.inter (isClosed_iInter fun m => isClosed_iInter fun _ => ?_)
    exact isClosed_le (continuous_Z m)
      (Continuous.rpow continuous_const continuous_id fun _ => Or.inl (by norm_num))
  set δ := sInf T with hδ
  have hmem : δ ∈ T := hclosed.csInf_mem hne hbdd
  have hZ1 : Z N 0 1 = N := by simp [Z, weight]
  have hpos : 0 < δ := by
    refine lt_of_le_of_ne hmem.1 fun h => ?_
    have := hmem.2 1 le_rfl
    rw [← h, hZ1, Real.rpow_zero] at this
    have : N ≤ 1 := by exact_mod_cast this
    omega
  refine ⟨δ, hpos, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by rw [Z_zero], by rw [Z_zero]; exact Real.one_le_rpow (by norm_num) hpos.le⟩
  refine ⟨?_, hmem.2 n hn⟩
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in 𝓝 δ, Z N t n < 1 ∧ 0 < t :=
    (((continuous_Z n).tendsto δ).eventually (gt_mem_nhds hlt)).and (lt_mem_nhds hpos)
  obtain ⟨t, ⟨ht1, ht0⟩, htδ⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Iio δ))).and self_mem_nhdsWithin).exists
  have htT : t ∉ T := fun h => absurd (csInf_le hbdd h) (not_le.mpr htδ)
  simp only [hT, Set.mem_ofPred_eq, not_and, not_forall, not_le] at htT
  obtain ⟨m, hm, hbig⟩ := htT ht0.le
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hup : Z N t (m * (j + 1)) ≤ 1 := by
    rw [mul_comm]
    exact le_trans (Z_mul_le ht0.le _ _) (pow_le_one₀ (Z_pos _ _).le ht1.le)
  have hlow := le_Z_mul (N := N) ht0.le m j
  have h4 : (4 : ℝ) ^ (-t) * 4 ^ t = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have h1 : 1 ≤ (4 : ℝ) ^ (-t) * Z N t m := by
    rw [← h4]
    exact mul_le_mul_of_nonneg_left hbig.le (Real.rpow_nonneg (by norm_num) _)
  have h2 : 1 < Z N t m := lt_of_le_of_lt (Real.one_le_rpow (by norm_num) ht0.le) hbig
  have h3 : 1 < ((4 : ℝ) ^ (-t) * Z N t m) ^ j * Z N t m :=
    lt_of_lt_of_le h2 (le_mul_of_one_le_left (Z_pos _ _).le (one_le_pow₀ h1))
  linarith

end Pressure

end SimmonsWeissHausdorff
