import Conjectures.ErdosReddyRational.Newman
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.PSeries

/-!
# Lemma 3: degree of rational approximation from two derivative norms

`lemma3` is Lemma 3: for `k ≥ 1` and `1/(k+1) < p < 1/k`, a `C^{k+1}` function supported in
`[-2, 2]` with `|g| ≤ V`, `‖g^{(k)}‖₁ ≤ V` and `‖g^{(k+1)}‖₁ ≤ W V` (`W ≥ 1`) is, for every
`e > 0`, within `e` of a real rational function without real poles of degree at most
`C_{k,p} W^{1-kp} (V/e)^p`. It is proved by dyadic piecewise polynomial interpolation.
-/

open Polynomial Set Real Finset MeasureTheory

namespace ErdosReddyRational

/-! ## The reference cell -/

/-- The interpolation nodes `i/k` of the cell `[0, 1]`. -/
noncomputable def cellNode (k i : ℕ) : ℝ := i / k

/-- The Lagrange basis polynomial of degree `k` for the nodes `i/k`. -/
noncomputable def cellBasis (k i : ℕ) : ℝ[X] := Lagrange.basis (range (k + 1)) (cellNode k) i

lemma cellNode_injOn {k : ℕ} (hk : k ≠ 0) (s : Set ℕ) : Set.InjOn (cellNode k) s := by
  intro a _ b _ h
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  unfold cellNode at h
  rw [div_left_inj' hk'] at h
  exact_mod_cast h

lemma cellBasis_eval_node {k i j : ℕ} (hk : k ≠ 0) (hi : i ≤ k) (hj : j ≤ k) :
    (cellBasis k i).eval (cellNode k j) = if i = j then 1 else 0 := by
  unfold cellBasis
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (cellNode_injOn hk _) (mem_range.2 (Nat.lt_succ_of_le hi))
  · exact Lagrange.eval_basis_of_ne h (mem_range.2 (Nat.lt_succ_of_le hj))

lemma cellBasis_eval_zero {k i : ℕ} (hk : k ≠ 0) (hi : i ≤ k) :
    (cellBasis k i).eval 0 = if i = 0 then 1 else 0 := by
  have := cellBasis_eval_node hk hi (Nat.zero_le k)
  simpa [cellNode] using this

lemma cellBasis_eval_one {k i : ℕ} (hk : k ≠ 0) (hi : i ≤ k) :
    (cellBasis k i).eval 1 = if i = k then 1 else 0 := by
  have h := cellBasis_eval_node hk hi le_rfl
  have : cellNode k k = 1 := div_self (Nat.cast_ne_zero.2 hk)
  rwa [this] at h

/-- The interpolant of degree `≤ k` reproduces polynomials of degree `≤ k`. -/
lemma sum_cellBasis_reproduce {k : ℕ} (hk : k ≠ 0) (p : ℝ[X]) (hp : p.natDegree ≤ k) (t : ℝ) :
    ∑ i ∈ range (k + 1), p.eval (cellNode k i) * (cellBasis k i).eval t = p.eval t := by
  have h := Lagrange.eq_interpolate (s := range (k + 1)) (v := cellNode k) (f := p)
    (cellNode_injOn hk _) (by
      rw [card_range]
      exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self k))
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  rfl

lemma sum_cellBasis {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    ∑ i ∈ range (k + 1), (cellBasis k i).eval t = 1 := by
  simpa using sum_cellBasis_reproduce hk 1 (by simp) t

/-- The Lebesgue constant bound of the reference cell. -/
lemma exists_lebesgue (k : ℕ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ∑ i ∈ range (k + 1), |(cellBasis k i).eval t| ≤ Λ := by
  have hc : Continuous fun t : ℝ => ∑ i ∈ range (k + 1), |(cellBasis k i).eval t| :=
    continuous_finsetSum _ fun i _ => (cellBasis k i).continuous.abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  exact (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))

/-! ## The nodal basis functions -/

/-- The nodal basis function centred at a node of residue `i` modulo `k`. -/
noncomputable def nodal (k i : ℕ) (t : ℝ) : ℝ :=
  if i = 0 then
    trunc ((cellBasis k k).comp (X + C 1)) (-1) t
      + trunc (cellBasis k 0 - (cellBasis k k).comp (X + C 1)) 0 t
      + trunc (-cellBasis k 0) 1 t
  else
    trunc ((cellBasis k i).comp (X + C (cellNode k i))) (-cellNode k i) t
      + trunc (-(cellBasis k i).comp (X + C (cellNode k i))) (1 - cellNode k i) t

lemma nodal_zero_apply (k : ℕ) (t : ℝ) :
    nodal k 0 t = if -1 ≤ t ∧ t < 0 then (cellBasis k k).eval (t + 1)
      else if 0 ≤ t ∧ t < 1 then (cellBasis k 0).eval t else 0 := by
  unfold nodal trunc
  rw [ite_eq_left rfl]
  simp only [eval_sub, eval_neg, eval_comp, eval_add, eval_X, eval_C]
  by_cases h1 : -1 ≤ t
  · by_cases h2 : 0 ≤ t
    · by_cases h3 : 1 ≤ t
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3,
          ite_eq_right (by push Not; intro; exact h2),
          ite_eq_right (by push Not; intro; exact h3)]
        ring
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3,
          ite_eq_right (by push Not; intro; exact h2),
          ite_eq_left ⟨h2, lt_of_not_ge h3⟩]
        ring
    · have h3 : ¬ 1 ≤ t := fun h => h2 (zero_le_one.trans h)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left ⟨h1, lt_of_not_ge h2⟩]
      ring
  · have h2 : ¬ 0 ≤ t := fun h => h1 (le_trans (by norm_num) h)
    have h3 : ¬ 1 ≤ t := fun h => h2 (zero_le_one.trans h)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (fun h => h1 h.1),
      ite_eq_right (fun h => h2 h.1)]
    ring

lemma nodal_pos_apply {k i : ℕ} (hi : i ≠ 0) (t : ℝ) :
    nodal k i t = if -cellNode k i ≤ t ∧ t < 1 - cellNode k i
      then (cellBasis k i).eval (t + cellNode k i) else 0 := by
  unfold nodal trunc
  rw [ite_eq_right hi]
  simp only [eval_neg, eval_comp, eval_add, eval_X, eval_C]
  by_cases h1 : -cellNode k i ≤ t
  · by_cases h2 : 1 - cellNode k i ≤ t
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (fun h => not_lt.2 h2 h.2), add_neg_cancel]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨h1, lt_of_not_ge h2⟩, add_zero]
  · have h2 : ¬ 1 - cellNode k i ≤ t := fun h => h1 (le_trans (by linarith) h)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1), add_zero]

lemma cellNode_mem {k i : ℕ} (hi : i ≤ k) : 0 ≤ cellNode k i ∧ cellNode k i ≤ 1 := by
  refine ⟨by unfold cellNode; positivity, ?_⟩
  unfold cellNode
  exact div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)

lemma nodal_eq_zero {k i : ℕ} (hi : i < k) {t : ℝ} (ht : 1 < |t|) :
    nodal k i t = 0 := by
  rcases eq_or_ne i 0 with rfl | h0
  · rw [nodal_zero_apply, ite_eq_right, ite_eq_right]
    · rintro ⟨h1, h2⟩
      exact absurd ht (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
    · rintro ⟨h1, h2⟩
      exact absurd ht (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
  · rw [nodal_pos_apply h0, ite_eq_right]
    rintro ⟨h1, h2⟩
    obtain ⟨c0, c1⟩ := cellNode_mem hi.le
    exact absurd ht (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))

lemma isSpline_nodal {k i : ℕ} (hk : k ≠ 0) (hi : i < k) : IsSpline 2 (nodal k i) := by
  have hz : ∀ u : ℝ, 2 < |u| → nodal k i u = 0 := fun u hu =>
    nodal_eq_zero hi (lt_trans one_lt_two hu)
  have h00 := cellBasis_eval_zero hk (Nat.zero_le k)
  have h01 := cellBasis_eval_one hk (Nat.zero_le k)
  have hk0 := cellBasis_eval_zero hk (le_refl k)
  have hk1 := cellBasis_eval_one hk (le_refl k)
  rw [ite_eq_left rfl] at h00
  rw [ite_eq_right (Ne.symm hk)] at h01
  rw [ite_eq_right hk] at hk0
  rw [ite_eq_left rfl] at hk1
  rcases eq_or_ne i 0 with rfl | h0
  · refine ⟨[(-1, (cellBasis k k).comp (X + C 1)),
      (0, cellBasis k 0 - (cellBasis k k).comp (X + C 1)), (1, -cellBasis k 0)], ?_, ?_, hz⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · refine ⟨by norm_num, ?_⟩
        simp [eval_comp, hk0]
      · refine ⟨by norm_num, ?_⟩
        simp [eval_comp, h00, hk1]
      · refine ⟨by norm_num, ?_⟩
        simp [h01]
    · intro u
      simp [nodal, add_assoc]
  · have hi0 := cellBasis_eval_zero hk hi.le
    have hi1 := cellBasis_eval_one hk hi.le
    rw [ite_eq_right h0] at hi0
    rw [ite_eq_right hi.ne] at hi1
    obtain ⟨c0, c1⟩ := cellNode_mem (k := k) hi.le
    refine ⟨[(-cellNode k i, (cellBasis k i).comp (X + C (cellNode k i))),
      (1 - cellNode k i, -(cellBasis k i).comp (X + C (cellNode k i)))], ?_, ?_, hz⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
        simp [eval_comp, hi0]
      · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
        simp [eval_comp, hi1]
    · intro u
      simp [nodal, h0]

/-! ## Interpolation on the dyadic grid -/

/-- The piecewise interpolant of degree `≤ k` with mesh `h`. -/
noncomputable def interp (k : ℕ) (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (k + 1), g ((⌊x / h⌋ + cellNode k i) * h)
    * (cellBasis k i).eval (x / h - ⌊x / h⌋)

lemma interp_sub (k : ℕ) (h : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    interp k h (fun y => g₁ y - g₂ y) x = interp k h g₁ x - interp k h g₂ x := by
  unfold interp
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- On a closed cell the interpolant is the Lagrange interpolant of that cell. -/
lemma interp_eq_cell {k : ℕ} (hk : k ≠ 0) {h : ℝ} (hh : 0 < h) (g : ℝ → ℝ) (J : ℤ) {y : ℝ}
    (h1 : J * h ≤ y) (h2 : y ≤ (J + 1) * h) :
    interp k h g y
      = ∑ i ∈ range (k + 1), g ((J + cellNode k i) * h) * (cellBasis k i).eval (y / h - J) := by
  have hj1 : (J : ℝ) ≤ y / h := (le_div_iff₀ hh).2 h1
  have hj2 : y / h ≤ J + 1 := (div_le_iff₀ hh).2 h2
  rcases hj2.lt_or_eq with hlt | heq
  · have : ⌊y / h⌋ = J := Int.floor_eq_iff.2 ⟨hj1, hlt⟩
    rw [interp, this]
  · have hfl : ⌊y / h⌋ = J + 1 := by
      rw [heq]; exact_mod_cast Int.floor_intCast (R := ℝ) (J + 1)
    have hz : (0 : ℝ) = cellNode k 0 := by simp [cellNode]
    have h1' : (1 : ℝ) = cellNode k k := (div_self (Nat.cast_ne_zero.2 hk)).symm
    rw [interp, hfl, heq]
    have e1 : (J : ℝ) + 1 - ((J + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
    have e2 : (J : ℝ) + 1 - (J : ℝ) = 1 := by ring
    rw [e1, e2, sum_eq_single 0, sum_eq_single k]
    · rw [cellBasis_eval_zero hk (Nat.zero_le _), cellBasis_eval_one hk le_rfl, ite_eq_left rfl,
        ite_eq_left rfl, ← hz, ← h1']
      push_cast
      ring_nf
    · intro i hi hik
      rw [cellBasis_eval_one hk (Nat.lt_succ_iff.1 (mem_range.1 hi)), ite_eq_right hik, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self k)) h
    · intro i hi hi0
      rw [cellBasis_eval_zero hk (Nat.lt_succ_iff.1 (mem_range.1 hi)), ite_eq_right hi0, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.succ_pos k)) h

/-- The interpolant in the nodal basis. -/
lemma interp_eq_sum {k : ℕ} (hk : k ≠ 0) {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ} (N : ℤ)
    (hg : ∀ n : ℤ, n ∉ Finset.Icc (-N) N → g (n * h / k) = 0) (x : ℝ) :
    interp k h g x = ∑ n ∈ Finset.Icc (-N) N,
      g (n * h / k) * nodal k (n % k).toNat (x / h - n / k) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk
  set j := ⌊x / h⌋ with hj
  set t := x / h - j with ht
  have ht0 : 0 ≤ t := sub_nonneg.2 (Int.floor_le _)
  have ht1 : t < 1 := by
    have := Int.lt_floor_add_one (x / h)
    rw [ht]; linarith
  have hxh : x / h = j + t := by rw [ht]; ring
  set F : ℤ → ℝ := fun n => g (n * h / k) * nodal k (n % k).toNat (x / h - n / k) with hF
  set S : Finset ℤ := (range (k + 1)).image fun i : ℕ => j * k + i with hS
  have hout : ∀ n, n ∉ S → nodal k (n % k).toNat (x / h - n / k) = 0 := by
    intro n hn
    set m := n / (k : ℤ) with hm
    set r := (n % (k : ℤ)).toNat with hr
    have hr0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg _ hkz
    have hrk : r < k := by
      have := Int.emod_lt_of_pos n (show (0 : ℤ) < k by exact_mod_cast Nat.pos_of_ne_zero hk)
      omega
    have hn' : n = m * k + r := by
      have := Int.mul_ediv_add_emod n (k : ℤ)
      rw [hm, hr, Int.toNat_of_nonneg hr0]
      linarith [mul_comm (k : ℤ) (n / k)]
    have hmem : ∀ i : ℕ, i ≤ k → n ≠ j * k + i := fun i hi h =>
      hn (mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), h.symm⟩)
    have harg : x / h - n / k = (j - m : ℤ) + t - cellNode k r := by
      have : (n : ℝ) = m * k + r := by exact_mod_cast hn'
      rw [hxh, this, cellNode]
      push_cast
      field_simp
      ring
    rw [harg]
    rcases eq_or_ne r 0 with hr00 | hr00
    · rw [hr00, nodal_zero_apply]
      have hc : cellNode k 0 = 0 := by simp [cellNode]
      rw [hc, sub_zero]
      have hmj : m ≠ j := fun h => hmem 0 (Nat.zero_le _) (by rw [hn', h, hr00])
      have hmj1 : m ≠ j + 1 ∨ t ≠ 0 := by
        by_contra hc'
        push Not at hc'
        refine hmem 0 (Nat.zero_le _) ?_
        exfalso
        refine hn (mem_image.2 ⟨k, mem_range.2 (Nat.lt_succ_self _), ?_⟩)
        rw [hn', hc'.1, hr00]
        push_cast
        ring
      have hmj1' : m ≠ j + 1 := fun h => by
        refine hn (mem_image.2 ⟨k, mem_range.2 (Nat.lt_succ_self _), ?_⟩)
        rw [hn', h, hr00]
        push_cast
        ring
      rw [ite_eq_right, ite_eq_right]
      · rintro ⟨a, b⟩
        have h1 : ((j - m : ℤ) : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < ((j - m : ℤ) : ℝ) := by linarith
        have h3 : j - m < 1 := by exact_mod_cast h1
        have h4 : -1 < j - m := by exact_mod_cast h2
        omega
      · rintro ⟨a, b⟩
        have h1 : ((j - m : ℤ) : ℝ) < 0 := by linarith
        have h2 : (-2 : ℝ) < ((j - m : ℤ) : ℝ) := by linarith
        have h3 : j - m < 0 := by exact_mod_cast h1
        have h4 : -2 < j - m := by exact_mod_cast h2
        omega
    · rw [nodal_pos_apply hr00, ite_eq_right]
      rintro ⟨a, b⟩
      have h1 : ((j - m : ℤ) : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < ((j - m : ℤ) : ℝ) := by linarith
      have h3 : j - m < 1 := by exact_mod_cast h1
      have h4 : -1 < j - m := by exact_mod_cast h2
      have hmj : m = j := by omega
      exact hmem r hrk.le (by rw [← hmj]; exact hn')
  have hin : ∀ i ∈ range (k + 1), nodal k ((j * k + i : ℤ) % k).toNat
      (x / h - ((j * k + i : ℤ) : ℝ) / k) = (cellBasis k i).eval t := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have harg : x / h - ((j * k + i : ℤ) : ℝ) / k = t - cellNode k i := by
      rw [hxh, cellNode]
      push_cast
      field_simp
      ring
    have hmod : ((j * k + i : ℤ) % k).toNat = i % k := by
      rw [add_comm, Int.add_mul_emod_self_right]
      norm_cast
    rw [harg, hmod]
    rcases hik.lt_or_eq with hlt | rfl
    · rw [Nat.mod_eq_of_lt hlt]
      rcases eq_or_ne i 0 with rfl | h0
      · have hc : cellNode k 0 = 0 := by simp [cellNode]
        rw [hc, sub_zero, nodal_zero_apply, ite_eq_right (fun h => not_lt.2 ht0 h.2),
          ite_eq_left ⟨ht0, ht1⟩]
      · rw [nodal_pos_apply h0, ite_eq_left ⟨by linarith, by linarith⟩, sub_add_cancel]
    · have hc : cellNode i i = 1 := div_self hk0.ne'
      rw [Nat.mod_self, hc, nodal_zero_apply, ite_eq_left ⟨by linarith, by linarith⟩,
        sub_add_cancel]
  have h1 : interp k h g x = ∑ n ∈ S, F n := by
    rw [hS, sum_image (fun a _ b _ hab => by simpa using hab)]
    refine sum_congr rfl fun i hi => ?_
    simp only [hF]
    rw [hin i hi]
    congr 2
    rw [← hj, cellNode]
    push_cast
    field_simp
  rw [h1]
  have h2 : ∑ n ∈ S, F n = ∑ n ∈ S ∪ Finset.Icc (-N) N, F n :=
    sum_subset subset_union_left fun n _ hn => by simp only [hF, hout n hn, mul_zero]
  have h3 : ∑ n ∈ Finset.Icc (-N) N, F n = ∑ n ∈ S ∪ Finset.Icc (-N) N, F n :=
    sum_subset subset_union_right fun n _ hn => by simp only [hF, hg n hn, zero_mul]
  rw [h2, ← h3]

/-! ## Coefficient bounds -/

/-- The Taylor remainder bound of order `r ≥ 1` in integral form. -/
lemma exists_taylor_remainder {g : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r) (hg : ContDiff ℝ r g) {a H : ℝ}
    (hH : 0 < H) : ∃ T : ℝ[X], T.natDegree ≤ r - 1 ∧ ∀ y ∈ Icc a (a + H),
      |g y - T.eval y| ≤ H ^ (r - 1) * ∫ t in a..(a + H), |iteratedDeriv r g t| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  set T : ℝ[X] := ∑ i ∈ range (n + 1),
    C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i g a) * (X - C a) ^ i with hT
  have hcont : Continuous (iteratedDeriv (n + 1) g) := hg.continuous_iteratedDeriv _ le_rfl
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t => |iteratedDeriv (n + 1) g t|) volume u v :=
    fun u v => hcont.abs.intervalIntegrable _ _
  refine ⟨T, ?_, fun y hy => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    rw [natDegree_X_sub_C, mul_one]
    have := mem_range.1 hi
    omega
  have hnn : 0 ≤ ∫ t in a..(a + H), |iteratedDeriv (n + 1) g t| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  simp only [add_tsub_cancel_right]
  rcases hy.1.eq_or_lt with h | hay
  · have : T.eval y = g y := by
      rw [hT, eval_finsetSum, sum_range_succ', ← h]
      simp
    rw [this, sub_self, abs_zero]
    positivity
  have hu : UniqueDiffOn ℝ (uIcc a y) := by
    rw [uIcc_of_le hay.le]; exact uniqueDiffOn_Icc hay
  have hid : ∀ i ≤ n + 1, ∀ t ∈ uIcc a y,
      iteratedDerivWithin i g (uIcc a y) t = iteratedDeriv i g t := fun i hi t ht =>
    iteratedDerivWithin_eq_iteratedDeriv hu
      ((hg.of_le (by exact_mod_cast hi)).contDiffAt) ht
  have hTy : T.eval y = taylorWithinEval g n (uIcc a y) a y := by
    rw [taylor_within_apply, hT, eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    rw [hid i (by have := mem_range.1 hi; omega) a left_mem_uIcc]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
    ring
  have hrem := taylor_integral_remainder (f := g) (x₀ := a) (x := y) (n := n) hg.contDiffOn
  rw [← hTy] at hrem
  rw [hrem, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ t ∂volume, t ∈ Ioc a y →
      ‖((y - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) g (uIcc a y) t‖
        ≤ H ^ n * |iteratedDeriv (n + 1) g t| := by
    refine ae_of_all _ fun t ht => ?_
    have htm : t ∈ uIcc a y := by
      rw [uIcc_of_le hay.le]; exact ⟨ht.1.le, ht.2⟩
    rw [hid _ le_rfl t htm, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : 0 ≤ y - t := by linarith [ht.2]
    have h2 : y - t ≤ H := by linarith [ht.1, hy.2]
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ h1 h2 n)
    exact_mod_cast n.factorial_pos
  refine (intervalIntegral.norm_integral_le_of_norm_le hay.le hbound
    ((hint a y).const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_interval le_rfl hay.le hy.2
    (ae_of_all _ fun _ => abs_nonneg _) (hint _ _)

/-- A coefficient of a difference of interpolants: the error of the parent interpolant. -/
lemma abs_sub_interp_le {k : ℕ} (hk : k ≠ 0) {Λ : ℝ} (hΛ : ∀ t ∈ Icc (0 : ℝ) 1,
      ∑ i ∈ range (k + 1), |(cellBasis k i).eval t| ≤ Λ)
    {g : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k + 1) (hg : ContDiff ℝ r g) {H : ℝ}
    (hH : 0 < H) (J : ℤ) {y : ℝ} (hy1 : J * H ≤ y) (hy2 : y ≤ (J + 1) * H) :
    |g y - interp k H g y|
      ≤ (1 + Λ) * (H ^ (r - 1) * ∫ t in (J * H)..((J + 1) * H), |iteratedDeriv r g t|) := by
  have hJ : ((J : ℝ) + 1) * H = J * H + H := by ring
  obtain ⟨T, hT, hR⟩ := exists_taylor_remainder hr hg (a := J * H) hH
  rw [hJ] at hy2 ⊢
  set B := H ^ (r - 1) * ∫ t in (J * H)..(J * H + H), |iteratedDeriv r g t| with hB
  have ht : y / H - J ∈ Icc (0 : ℝ) 1 := by
    have h1 : (J : ℝ) ≤ y / H := (le_div_iff₀ hH).2 hy1
    have h2 : y / H ≤ J + 1 := (div_le_iff₀ hH).2 (by rw [hJ]; exact hy2)
    exact ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B :=
    le_trans (abs_nonneg _) (hR y ⟨hy1, hy2⟩)
  have hTI : ∑ i ∈ range (k + 1), T.eval ((J + cellNode k i) * H)
      * (cellBasis k i).eval (y / H - J) = T.eval y := by
    set U := T.comp (C H * (X + C (J : ℝ))) with hU
    have hUd : U.natDegree ≤ k := by
      refine natDegree_comp_le.trans ?_
      have h1 : (C H * (X + C (J : ℝ))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_add_C _).le
      calc T.natDegree * (C H * (X + C (J : ℝ))).natDegree ≤ (r - 1) * 1 := Nat.mul_le_mul hT h1
        _ ≤ k := by omega
    have hUe : ∀ s : ℝ, U.eval s = T.eval ((J + s) * H) := fun s => by
      simp [hU, eval_comp]
      ring_nf
    have := sum_cellBasis_reproduce hk U hUd (y / H - J)
    simp only [hUe] at this
    rw [this]
    congr 1
    field_simp
    ring
  have hdiff : interp k H g y - T.eval y = ∑ i ∈ range (k + 1),
      (g ((J + cellNode k i) * H) - T.eval ((J + cellNode k i) * H))
        * (cellBasis k i).eval (y / H - J) := by
    rw [interp_eq_cell hk hH g J hy1 (by rw [hJ]; exact hy2), ← hTI, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hI : |interp k H g y - T.eval y| ≤ Λ * B := by
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ range (k + 1),
        |(g ((J + cellNode k i) * H) - T.eval ((J + cellNode k i) * H))
          * (cellBasis k i).eval (y / H - J)| ≤ B * |(cellBasis k i).eval (y / H - J)| := by
      intro i hi
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (hR _ ?_) (abs_nonneg _)
      obtain ⟨c0, c1⟩ := cellNode_mem (k := k) (Nat.lt_succ_iff.1 (mem_range.1 hi))
      constructor <;> nlinarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, mul_comm Λ]
    exact mul_le_mul_of_nonneg_left (hΛ _ ht) hB0
  have h1 := hR y ⟨hy1, hy2⟩
  have e : g y - interp k H g y = (g y - T.eval y) - (interp k H g y - T.eval y) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- A function vanishing outside `(-2, 2)` has interpolants vanishing there, on dyadic meshes. -/
lemma interp_eq_zero {k : ℕ} (hk : k ≠ 0) {g : ℝ → ℝ} (hg : ∀ x, 2 ≤ |x| → g x = 0) (l : ℕ)
    {x : ℝ} (hx : 2 ≤ |x|) : interp k ((1 / 2) ^ l) g x = 0 := by
  set h : ℝ := (1 / 2) ^ l with hh
  have hh0 : 0 < h := by positivity
  set M : ℤ := 2 ^ (l + 1) with hM
  have hMh : (M : ℝ) * h = 2 := by
    rw [hM, hh, pow_succ]
    push_cast
    rw [mul_right_comm, ← mul_pow]
    norm_num
  have hzero : ∀ J : ℤ, (M ≤ J ∨ J + 1 ≤ -M) → J * h ≤ x → x ≤ (J + 1) * h →
      interp k h g x = 0 := by
    intro J hJ h1 h2
    rw [interp_eq_cell hk hh0 g J h1 h2]
    refine sum_eq_zero fun i hi => ?_
    rw [hg, zero_mul]
    obtain ⟨c0, c1⟩ := cellNode_mem (k := k) (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rcases hJ with hJ | hJ
    · have : (M : ℝ) ≤ J := by exact_mod_cast hJ
      have : 2 ≤ (J + cellNode k i) * h := by
        rw [← hMh]
        exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
      exact this.trans (le_abs_self _)
    · have : (J : ℝ) + 1 ≤ -M := by exact_mod_cast hJ
      have : (J + cellNode k i) * h ≤ -2 := by
        rw [← hMh, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
      exact le_trans (by linarith) (neg_le_abs _)
  rcases le_abs.1 hx with hx | hx
  · refine hzero ⌊x / h⌋ (Or.inl (Int.le_floor.2 ((le_div_iff₀ hh0).2 (by rw [hMh]; exact hx))))
      ((le_div_iff₀ hh0).1 (Int.floor_le _)) ((div_le_iff₀ hh0).1 (Int.lt_floor_add_one _).le)
  · have h1 : x / h ≤ -M := (div_le_iff₀ hh0).2 (by rw [neg_mul, hMh]; linarith)
    refine hzero (⌈x / h⌉ - 1) (Or.inr ?_) ?_ ?_
    · rw [sub_add_cancel]
      exact Int.ceil_le.2 (by exact_mod_cast h1)
    · refine (le_div_iff₀ hh0).1 ?_
      have := Int.ceil_lt_add_one (x / h)
      push_cast; linarith
    · refine (div_le_iff₀ hh0).1 ?_
      have := Int.le_ceil (x / h)
      push_cast; linarith

lemma exists_modulus_bound {k : ℕ} (hk : k ≠ 0) {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ x, 2 ≤ |x| → g x = 0) {e : ℝ} (he : 0 < e) :
    ∃ L0 : ℕ, ∀ l ≥ L0, ∀ x, |g x - interp k ((1 / 2) ^ l) g x| ≤ e := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_lebesgue k
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun x hx => by
        by_contra h
        exact hx (hsupp x (by
          rw [Set.mem_Icc, ← abs_le, not_le] at h
          exact h.le))
  have huc := hcs.uniformContinuous_of_continuous hg
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 huc (e / (Λ + 1)) (by positivity)
  obtain ⟨L0, hL0⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨L0, fun l hl x => ?_⟩
  set h : ℝ := (1 / 2) ^ l with hh
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) hL0
  set j := ⌊x / h⌋ with hj
  have h1 : (j : ℝ) * h ≤ x := (le_div_iff₀ hh0).1 (Int.floor_le _)
  have h2 : x < (j + 1) * h := (div_lt_iff₀ hh0).1 (Int.lt_floor_add_one _)
  have ht : x / h - j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.2 (Int.floor_le _), ?_⟩
    have := Int.lt_floor_add_one (x / h)
    rw [hj]; linarith
  have e1 : g x - interp k h g x = ∑ i ∈ range (k + 1),
      (g x - g ((j + cellNode k i) * h)) * (cellBasis k i).eval (x / h - j) := by
    rw [interp, ← hj]
    simp only [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, sum_cellBasis hk, mul_one]
  rw [e1]
  have hb : ∀ i ∈ range (k + 1),
      |(g x - g ((j + cellNode k i) * h)) * (cellBasis k i).eval (x / h - j)|
        ≤ e / (Λ + 1) * |(cellBasis k i).eval (x / h - j)| := by
    intro i hi
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨c0, c1⟩ := cellNode_mem (k := k) (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have hd : dist x ((j + cellNode k i) * h) < δ := by
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hhδ <;> nlinarith
    exact (hδg hd).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hΛ _ ht) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end ErdosReddyRational
