import Conjectures.RothbergerPropertySorgenfrey.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Instances.Int
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A copy of the irrational numbers that is closed in the Sorgenfrey line

For `k : ℤ` and `f : ℕ → Bool` let `pt k f = 2 k - ∑ f n 3⁻ⁿ`.  The set of all these points is
closed in the usual topology, and a point with only finitely many digits `true` is isolated from
the right in it.  So the points with infinitely many digits `true` form a closed subset of the
Sorgenfrey line.

The map `code` sends a real number `x` to `pt ⌊x⌋ f`, where `f n` records whether the integers
`⌊2ⁿ x⌋` and `⌊2ⁿ⁺¹ x⌋` have different parities.  Numbers that are not dyadic rationals go to points
with infinitely many digits `true`, all these points are reached, and `⌊x⌋` with the first `N`
digits determines `x` up to an error less than `2⁻ᴺ`.  The map preserves strong measure zero.  This
replaces the compact set and the continued fractions of the written proof.
-/

open Set Topology

namespace RothbergerPropertySorgenfrey

/-- The number `∑ f n 3⁻ⁿ`. -/
noncomputable def sig (f : ℕ → Bool) : ℝ := Cardinal.cantorFunction (1 / 3) f

/-- The point `2 k - ∑ f n 3⁻ⁿ`. -/
noncomputable def pt (k : ℤ) (f : ℕ → Bool) : ℝ := 2 * k - sig f

/-- `f` takes the value `true` infinitely often. -/
def InfOften (f : ℕ → Bool) : Prop := ∀ m, ∃ n, m ≤ n ∧ f n = true

theorem sig_succ (f : ℕ → Bool) :
    sig f = cond (f 0) 1 0 + 1 / 3 * sig fun n => f (n + 1) :=
  Cardinal.cantorFunction_succ f (by norm_num) (by norm_num)

theorem sig_nonneg (f : ℕ → Bool) : 0 ≤ sig f :=
  tsum_nonneg fun _ => Cardinal.cantorFunctionAux_nonneg (by norm_num)

theorem sig_le (f : ℕ → Bool) : sig f ≤ 3 / 2 := by
  have h := Cardinal.cantorFunction_le (c := 1 / 3) (f := f) (g := fun _ => true)
    (by norm_num) (by norm_num) (fun _ _ => rfl)
  have h2 : Cardinal.cantorFunction (1 / 3) (fun _ => true) = 3 / 2 := by
    have := sig_succ (fun _ => true)
    simp only [sig, Bool.cond_true] at this
    linarith
  exact h.trans h2.le

theorem sig_add_le {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) (hf : f n = false)
    (hg : g n = true) : sig f + (1 / 3) ^ n / 2 ≤ sig g := by
  induction n generalizing f g with
  | zero =>
    rw [sig_succ f, sig_succ g, hf, hg]
    simp only [Bool.cond_true, Bool.cond_false, pow_zero]
    linarith [sig_le fun n => f (n + 1), sig_nonneg fun n => g (n + 1)]
  | succ n ih =>
    have := ih (f := fun n => f (n + 1)) (g := fun n => g (n + 1))
      (fun i hi => h _ (Nat.succ_lt_succ hi)) hf hg
    rw [sig_succ f, sig_succ g, h 0 (Nat.succ_pos n), pow_succ]
    linarith

theorem abs_sig_sub_le {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    |sig f - sig g| ≤ (1 / 3) ^ n * (3 / 2) := by
  induction n generalizing f g with
  | zero =>
    rw [abs_le, pow_zero]
    constructor <;> linarith [sig_le f, sig_le g, sig_nonneg f, sig_nonneg g]
  | succ n ih =>
    have := ih (f := fun n => f (n + 1)) (g := fun n => g (n + 1))
      (fun i hi => h _ (Nat.succ_lt_succ hi))
    rw [sig_succ f, sig_succ g, h 0 (Nat.succ_pos n), pow_succ]
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

/-- The first place where two different sequences differ. -/
theorem exists_first_diff {f g : ℕ → Bool} (h : ∃ i, f i ≠ g i) :
    ∃ n, (∀ i < n, f i = g i) ∧ f n ≠ g n := by
  classical
  exact ⟨Nat.find h, fun i hi => not_not.1 (Nat.find_min h hi), Nat.find_spec h⟩

theorem agree_of_abs_pt_lt {k l : ℤ} {f g : ℕ → Bool} {N : ℕ}
    (h : |pt k f - pt l g| < (1 / 3) ^ N / 2) : k = l ∧ ∀ i < N, f i = g i := by
  have hN : ((1 : ℝ) / 3) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hf := sig_le f
  have hg := sig_le g
  have hf' := sig_nonneg f
  have hg' := sig_nonneg g
  unfold pt at h
  rw [abs_lt] at h
  have hkl : k = l := by
    rcases lt_trichotomy k l with h1 | h1 | h1
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h1
      linarith [h.1]
    · exact h1
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h1
      linarith [h.2]
  subst hkl
  refine ⟨rfl, fun i hi => ?_⟩
  by_contra hne
  obtain ⟨n, hn, hd⟩ := exists_first_diff ⟨i, hne⟩
  have hni : n ≤ i := by
    by_contra hlt
    exact hne (hn i (not_le.1 hlt))
  have hp : ((1 : ℝ) / 3) ^ N ≤ (1 / 3) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hni.trans hi.le)
  cases hfn : f n <;> cases hgn : g n <;> simp only [hfn, hgn, ne_eq, not_true_eq_false] at hd
  · linarith [sig_add_le hn hfn hgn, h.2]
  · linarith [sig_add_le (fun i hi => (hn i hi).symm) hgn hfn, h.1]

/-- A point with finitely many digits `true` is isolated from the right in the set of all `pt`. -/
theorem eq_of_pt_mem_Ico {k l : ℤ} {f g : ℕ → Bool} {N : ℕ} (hf : ∀ n ≥ N, f n = false)
    (h : pt l g ∈ Ico (pt k f) (pt k f + (1 / 3) ^ N / 2)) : g = f := by
  obtain ⟨rfl, hfg⟩ := agree_of_abs_pt_lt (k := k) (l := l) (f := f) (g := g) (N := N) (by
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2, show (0 : ℝ) < (1 / 3) ^ N by positivity])
  by_contra hne
  obtain ⟨n, hn, hd⟩ := exists_first_diff (Function.ne_iff.1 (Ne.symm hne))
  have hfn : f n = false := by
    refine hf n ?_
    by_contra hlt
    exact hd (hfg n (not_le.1 hlt))
  have hgn : g n = true := by
    cases hg : g n
    · exact absurd (hfn.trans hg.symm) hd
    · rfl
  have := sig_add_le hn hfn hgn
  have hp : (0 : ℝ) < (1 / 3) ^ n := by positivity
  have h1 := h.1
  unfold pt at h1
  linarith

theorem continuous_sig : Continuous sig := by
  unfold sig Cardinal.cantorFunction
  refine continuous_tsum (u := fun n => (1 / 3 : ℝ) ^ n) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun n f => ?_)
  · unfold Cardinal.cantorFunctionAux
    exact (continuous_of_discreteTopology (f := fun b : Bool => cond b ((1 / 3 : ℝ) ^ n) 0)).comp
      (continuous_apply n)
  · unfold Cardinal.cantorFunctionAux
    cases f n
    · simp only [Bool.cond_false, norm_zero]
      positivity
    · simp only [Bool.cond_true, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]

theorem isClosed_pt : IsClosed {y | ∃ k f, y = pt k f} := by
  have h1 : IsClosed (range fun k : ℤ => (2 : ℝ) * k) := by
    have := Int.isClosedEmbedding_coe_real.isClosed_range
    have h2 := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isClosedMap _ this
    rwa [← range_comp] at h2
  have h2 : IsCompact (range fun f : ℕ → Bool => -sig f) :=
    isCompact_range continuous_sig.neg
  convert h1.add_right_of_isCompact h2 using 1
  ext y
  simp only [mem_ofPred_eq, mem_add, mem_range, exists_exists_eq_and, pt, sub_eq_add_neg]
  exact ⟨fun ⟨k, f, h⟩ => ⟨k, f, h.symm⟩, fun ⟨k, f, h⟩ => ⟨k, f, h.symm⟩⟩

/-- Every real number either has a Sorgenfrey neighbourhood without points `pt k f` with infinitely
many digits `true`, or it is such a point, and usual neighbourhoods of it determine `k` and any
finite number of digits. -/
theorem local_structure (y : ℝ) :
    (∃ U, IsOpen[sorgenfrey] U ∧ y ∈ U ∧ ∀ k f, InfOften f → pt k f ∉ U) ∨
    ∃ k f, InfOften f ∧ y = pt k f ∧
      ∀ N, ∃ U, IsOpen U ∧ y ∈ U ∧ ∀ l g, pt l g ∈ U → l = k ∧ ∀ i < N, g i = f i := by
  by_cases hy : ∃ k f, y = pt k f
  · obtain ⟨k, f, rfl⟩ := hy
    by_cases hf : InfOften f
    · refine Or.inr ⟨k, f, hf, rfl, fun N => ⟨Metric.ball (pt k f) ((1 / 3) ^ N / 2),
        Metric.isOpen_ball, Metric.mem_ball_self (by positivity), fun l g h => ?_⟩⟩
      exact agree_of_abs_pt_lt (by rwa [Metric.mem_ball, Real.dist_eq] at h)
    · unfold InfOften at hf
      push Not at hf
      obtain ⟨N, hN⟩ := hf
      refine Or.inl ⟨Ico (pt k f) (pt k f + (1 / 3) ^ N / 2),
        TopologicalSpace.GenerateOpen.basic _ ⟨_, _, rfl⟩,
        ⟨le_rfl, by linarith [show (0 : ℝ) < (1 / 3) ^ N by positivity]⟩, fun l g hg h => ?_⟩
      have := eq_of_pt_mem_Ico (fun n hn => by simpa using hN n hn) h
      subst this
      obtain ⟨n, hn, hgn⟩ := hg N
      exact hN n hn hgn
  · exact Or.inl ⟨{y | ∃ k f, y = pt k f}ᶜ, isOpen_sorgenfrey_of_isOpen isClosed_pt.isOpen_compl,
      hy, fun k f _ h => h ⟨k, f, rfl⟩⟩

/-! ### Binary digits -/

/-- The integer `⌊2ⁿ x⌋`. -/
noncomputable def fl (x : ℝ) (n : ℕ) : ℤ := ⌊(2 : ℝ) ^ n * x⌋

/-- `dig x n` records whether `⌊2ⁿ x⌋` and `⌊2ⁿ⁺¹ x⌋` have different parities. -/
noncomputable def dig (x : ℝ) (n : ℕ) : Bool := decide ((fl x n + fl x (n + 1)) % 2 = 1)

/-- The coding map of the line. -/
noncomputable def code (x : ℝ) : ℝ := pt (fl x 0) (dig x)

/-- The set of dyadic rationals. -/
def dyadic : Set ℝ := {x | ∃ (n : ℕ) (m : ℤ), (2 : ℝ) ^ n * x = m}

theorem fl_le (x : ℝ) (n : ℕ) : (fl x n : ℝ) ≤ 2 ^ n * x := Int.floor_le _

theorem lt_fl (x : ℝ) (n : ℕ) : (2 : ℝ) ^ n * x < fl x n + 1 := Int.lt_floor_add_one _

theorem fl_succ (x : ℝ) (n : ℕ) : fl x (n + 1) = 2 * fl x n ∨ fl x (n + 1) = 2 * fl x n + 1 := by
  have h1 := fl_le x n
  have h2 := lt_fl x n
  have h3 := fl_le x (n + 1)
  have h4 := lt_fl x (n + 1)
  rw [pow_succ] at h3 h4
  have h5 : 2 * fl x n < fl x (n + 1) + 1 := by
    have : (2 * fl x n : ℝ) < fl x (n + 1) + 1 := by linarith
    exact_mod_cast this
  have h6 : fl x (n + 1) < 2 * fl x n + 2 := by
    have : (fl x (n + 1) : ℝ) < 2 * fl x n + 2 := by linarith
    exact_mod_cast this
  omega

theorem fl_eq_of_fl_eq {x y : ℝ} {N : ℕ} (h : fl x N = fl y N) : ∀ n ≤ N, fl x n = fl y n := by
  induction N with
  | zero => intro n hn; rwa [Nat.le_zero.1 hn]
  | succ N ih =>
    intro n hn
    rcases Nat.of_le_succ hn with h1 | rfl
    · refine ih ?_ n h1
      have := fl_succ x N
      have := fl_succ y N
      omega
    · exact h

theorem fl_eq_of_dig_eq {x y : ℝ} {N : ℕ} (h0 : fl x 0 = fl y 0) (h : ∀ i < N, dig x i = dig y i) :
    fl x N = fl y N := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    have h1 := ih fun i hi => h i (hi.trans (Nat.lt_succ_self N))
    have h2 := h N (Nat.lt_succ_self N)
    unfold dig at h2
    rw [decide_eq_decide] at h2
    have := fl_succ x N
    have := fl_succ y N
    omega

theorem abs_sub_lt_of_fl_eq {x y : ℝ} {N : ℕ} (h : fl x N = fl y N) : |x - y| < (1 / 2) ^ N := by
  have h1 := fl_le x N
  have h2 := lt_fl x N
  have h3 := fl_le y N
  have h4 := lt_fl y N
  rw [h] at h1 h2
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have h5 : (2 : ℝ) ^ N * (1 / 2) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [abs_lt]
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hp.le
    linarith
  · refine lt_of_mul_lt_mul_left ?_ hp.le
    linarith

/-- Infinitely many digits `true` for every number that is not a dyadic rational. -/
theorem infOften_dig {x : ℝ} (hx : x ∉ dyadic) : InfOften (dig x) := by
  by_contra hcon
  unfold InfOften at hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := hcon
  obtain ⟨d, hd, hdm⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ fl x m % 2 = d :=
    ⟨fl x m % 2, by omega, rfl⟩
  have key : ∀ j, fl x (m + j) % 2 = d ∧ fl x (m + j) + d = 2 ^ j * (fl x m + d) := by
    intro j
    induction j with
    | zero => exact ⟨hdm, by simp⟩
    | succ j ih =>
      have h1 := hm (m + j) (Nat.le_add_right _ _)
      simp only [dig, ne_eq, decide_eq_true_eq] at h1
      have h2 := fl_succ x (m + j)
      rw [← Nat.add_assoc, pow_succ, mul_comm ((2 : ℤ) ^ j) 2, mul_assoc, ← ih.2]
      omega
  refine hx ⟨m, fl x m + d, ?_⟩
  have hbound : ∀ j : ℕ, |(2 : ℝ) ^ m * x - (fl x m + d)| ≤ 2 * (1 / 2) ^ j := by
    intro j
    have h1 := fl_le x (m + j)
    have h2 := lt_fl x (m + j)
    have h3 : (fl x (m + j) : ℝ) + d = 2 ^ j * (fl x m + d) := by exact_mod_cast (key j).2
    have hd' : (0 : ℝ) ≤ d ∧ (d : ℝ) ≤ 1 := by rcases hd with rfl | rfl <;> norm_num
    rw [pow_add] at h1 h2
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have h5 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hp
      linarith
    · refine le_of_mul_le_mul_left ?_ hp
      linarith
  have hlim : Filter.Tendsto (fun j : ℕ => (2 : ℝ) * (1 / 2) ^ j) Filter.atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  have h0 := ge_of_tendsto' hlim hbound
  rw [mul_zero] at h0
  have := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
  push_cast
  linarith

/-- The integers `⌊2ⁿ x⌋` of the number with integer part `k` and digits `f`. -/
def build (k : ℤ) (f : ℕ → Bool) : ℕ → ℤ
  | 0 => k
  | n + 1 => 2 * build k f n +
      (if f n = true then 1 - build k f n % 2 else build k f n % 2)

/-- Every point with infinitely many digits `true` is a value of `code`. -/
theorem exists_code_eq (k : ℤ) {f : ℕ → Bool} (hf : InfOften f) :
    ∃ x, x ∉ dyadic ∧ fl x 0 = k ∧ dig x = f := by
  set a := build k f with ha
  have hstep : ∀ n, a (n + 1) = 2 * a n ∨ a (n + 1) = 2 * a n + 1 := by
    intro n
    simp only [ha, build]
    split_ifs <;> omega
  have hpar : ∀ n, (a n + a (n + 1)) % 2 = 1 ↔ f n = true := by
    intro n
    simp only [ha, build]
    split_ifs with h
    · exact iff_of_true (by omega) h
    · exact iff_of_false (by omega) h
  have hp : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  let l : ℕ → ℝ := fun n => a n / 2 ^ n
  let u : ℕ → ℝ := fun n => (a n + 1) / 2 ^ n
  have hl1 : ∀ n, l n ≤ l (n + 1) := by
    intro n
    simp only [l]
    rw [div_le_div_iff₀ (hp _) (hp _), pow_succ]
    have : (2 * a n : ℝ) ≤ a (n + 1) := by exact_mod_cast (by have := hstep n; omega)
    nlinarith [hp n]
  have hu1 : ∀ n, u (n + 1) ≤ u n := by
    intro n
    simp only [u]
    rw [div_le_div_iff₀ (hp _) (hp _), pow_succ]
    have : (a (n + 1) : ℝ) ≤ 2 * a n + 1 := by exact_mod_cast (by have := hstep n; omega)
    nlinarith [hp n]
  have hl : Monotone l := monotone_nat_of_le_succ hl1
  have hu : Antitone u := antitone_nat_of_succ_le hu1
  have hlu : ∀ m n, l m ≤ u n := by
    intro m n
    have h1 : l (max m n) ≤ u (max m n) := by
      simp only [l, u]
      have := hp (max m n)
      gcongr
      linarith
    exact (hl (le_max_left m n)).trans (h1.trans (hu (le_max_right m n)))
  have hbdd : BddAbove (range l) := ⟨u 0, by rintro _ ⟨m, rfl⟩; exact hlu m 0⟩
  set x := ⨆ n, l n with hx
  have hlx : ∀ n, l n ≤ x := fun n => le_ciSup hbdd n
  have hxu : ∀ n, x ≤ u n := fun n => ciSup_le fun m => hlu m n
  -- a digit `1` makes the lower bound strict, a digit `0` the upper bound
  have hone : ∀ n, a (n + 1) = 2 * a n + 1 → l n < x := by
    intro n hn
    refine lt_of_lt_of_le ?_ (hlx (n + 1))
    simp only [l]
    rw [div_lt_div_iff₀ (hp _) (hp _), pow_succ, hn]
    push_cast
    nlinarith [hp n]
  have hzero : ∀ n, a (n + 1) = 2 * a n → x < u n := by
    intro n hn
    refine lt_of_le_of_lt (hxu (n + 1)) ?_
    simp only [u]
    rw [div_lt_div_iff₀ (hp _) (hp _), pow_succ, hn]
    push_cast
    nlinarith [hp n]
  have hboth : ∀ m, l m < x ∧ x < u m := by
    intro m
    obtain ⟨n, hn, hfn⟩ := hf (m + 1)
    obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    have h1 := (hpar (n + 1)).2 hfn
    have hm1 : m ≤ n := by omega
    have hm2 : m ≤ n + 1 := by omega
    rcases hstep n with h2 | h2 <;> rcases hstep (n + 1) with h3 | h3
    · omega
    · exact ⟨(hl hm2).trans_lt (hone _ h3), (hzero _ h2).trans_le (hu hm1)⟩
    · exact ⟨(hl hm1).trans_lt (hone _ h2), (hzero _ h3).trans_le (hu hm2)⟩
    · omega
  have hb : ∀ n, (a n : ℝ) < 2 ^ n * x ∧ 2 ^ n * x < a n + 1 := by
    intro n
    obtain ⟨h1, h2⟩ := hboth n
    simp only [l, u] at h1 h2
    rw [div_lt_iff₀ (hp n)] at h1
    rw [lt_div_iff₀ (hp n)] at h2
    constructor <;> linarith
  have hfl : ∀ n, fl x n = a n := fun n => Int.floor_eq_iff.2 ⟨(hb n).1.le, (hb n).2⟩
  refine ⟨x, ?_, hfl 0, ?_⟩
  · rintro ⟨n, m, h⟩
    obtain ⟨h1, h2⟩ := hb n
    rw [h] at h1 h2
    have h1' : a n < m := by exact_mod_cast h1
    have h2' : m < a n + 1 := by exact_mod_cast h2
    omega
  · funext n
    unfold dig
    rw [hfl, hfl]
    cases h : f n
    · exact decide_eq_false fun h1 => by simp [(hpar n).1 h1] at h
    · exact decide_eq_true ((hpar n).2 h)

theorem abs_code_sub_le {x y : ℝ} {N : ℕ} (h : fl x N = fl y N) :
    |code x - code y| ≤ (1 / 3) ^ N * (3 / 2) := by
  have h1 := fl_eq_of_fl_eq h
  have h2 : ∀ i < N, dig y i = dig x i := by
    intro i hi
    unfold dig
    rw [h1 i hi.le, h1 (i + 1) hi]
  have h3 : code x - code y = sig (dig y) - sig (dig x) := by
    unfold code pt
    rw [h1 0 (Nat.zero_le N)]
    ring
  rw [h3]
  exact abs_sig_sub_le h2

/-- `code` maps sets of strong measure zero to sets of strong measure zero. -/
theorem StrongMeasureZero.code_image {S : Set ℝ} (hS : StrongMeasureZero S) :
    StrongMeasureZero (code '' S) := by
  intro ε hε
  have h1 : ∀ n, ∃ N : ℕ, ((1 : ℝ) / 3) ^ N * (3 / 2) ≤ min (ε (2 * n)) (ε (2 * n + 1)) := by
    intro n
    have hpos : 0 < min (ε (2 * n)) (ε (2 * n + 1)) := lt_min (hε _) (hε _)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (ε (2 * n)) (ε (2 * n + 1)) * (2 / 3) by
      positivity) (show (1 : ℝ) / 3 < 1 by norm_num)
    exact ⟨N, by linarith⟩
  choose N hN using h1
  obtain ⟨I, hI, hSI⟩ := hS (fun n => (1 / 2) ^ N n) fun n => by positivity
  let J : ℕ → Set ℝ := fun n =>
    code '' {x | x ∈ I (n / 2) ∧ fl x (N (n / 2)) % 2 = ((n % 2 : ℕ) : ℤ)}
  refine ⟨J, ?_, ?_⟩
  · rintro n _ ⟨x, ⟨hx, hx2⟩, rfl⟩ _ ⟨y, ⟨hy, hy2⟩, rfl⟩
    have hfl : fl x (N (n / 2)) = fl y (N (n / 2)) := by
      have h1 := hI _ x hx y hy
      rw [Real.dist_eq, abs_le] at h1
      set M := N (n / 2)
      have hp : (0 : ℝ) < 2 ^ M := by positivity
      have h5 : (2 : ℝ) ^ M * (1 / 2) ^ M = 1 := by rw [← mul_pow]; norm_num
      have h6 := mul_le_mul_of_nonneg_left h1.1 hp.le
      have h7 := mul_le_mul_of_nonneg_left h1.2 hp.le
      have hx3 := fl_le x M
      have hx4 := lt_fl x M
      have hy3 := fl_le y M
      have hy4 := lt_fl y M
      have h8 : fl x M < fl y M + 2 := by
        have : (fl x M : ℝ) < fl y M + 2 := by linarith
        exact_mod_cast this
      have h9 : fl y M < fl x M + 2 := by
        have : (fl y M : ℝ) < fl x M + 2 := by linarith
        exact_mod_cast this
      omega
    rw [Real.dist_eq]
    refine (abs_code_sub_le hfl).trans ((hN _).trans ?_)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact (min_le_left _ _).trans_eq (by congr 1; omega)
    · exact (min_le_right _ _).trans_eq (by congr 1; omega)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hSI hx)
    rcases Int.emod_two_eq_zero_or_one (fl x (N n)) with h | h
    · refine mem_iUnion.2 ⟨2 * n, x, ?_, rfl⟩
      rw [mem_ofPred_eq, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]
      exact ⟨hn, h⟩
    · refine mem_iUnion.2 ⟨2 * n + 1, x, ?_, rfl⟩
      rw [mem_ofPred_eq, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]
      exact ⟨hn, h⟩

theorem dyadic_countable : dyadic.Countable := by
  have : dyadic ⊆ range fun p : ℕ × ℤ => (p.2 : ℝ) / 2 ^ p.1 := by
    rintro x ⟨n, m, h⟩
    refine ⟨(n, m), ?_⟩
    simp only
    rw [← h]
    field_simp
  exact (countable_range _).mono this

theorem dyadic_dense : Dense dyadic := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (show (1 : ℝ) / 2 < 1 by norm_num)
  have hp : (2 : ℝ) ^ N ≠ 0 := by positivity
  have h : (2 : ℝ) ^ N * (fl x N / 2 ^ N) = fl x N := by field_simp
  refine ⟨fl x N / 2 ^ N, ?_, N, fl x N, h⟩
  rw [Metric.mem_ball, Real.dist_eq]
  refine (abs_sub_lt_of_fl_eq (N := N) ?_).trans hN
  unfold fl at h ⊢
  rw [h, Int.floor_intCast]

end RothbergerPropertySorgenfrey
