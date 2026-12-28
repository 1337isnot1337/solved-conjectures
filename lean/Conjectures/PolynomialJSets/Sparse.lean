import Conjectures.PolynomialJSets.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The sparse sequence and the placement of finite patterns

The sequence is `M i = 2 ^ (i + 2)!` for `i = 0, 1, …`, which is `M_j = 2 ^ (j + 1)!` for
`j = i + 1 ≥ 1` in the written proof. `sparse_unique` is Lemma 1 of `PROOF.md`.
-/

namespace PolynomialJSets

/-- The sparse sequence, indexed from zero. -/
def M (i : ℕ) : ℕ := 2 ^ (i + 2).factorial

/-- The nonempty finite sums of terms of `M`, no index repeated, with all indices in `T`. -/
def FSum (T : Set ℕ) : Set ℕ :=
  {s | ∃ J : Finset ℕ, J.Nonempty ∧ (∀ i ∈ J, i ∈ T) ∧ s = ∑ i ∈ J, M i}

/-- The set `E` of all nonempty finite subsums. -/
def E : Set ℕ := FSum Set.univ

theorem FSum_subset (T : Set ℕ) : FSum T ⊆ E := by
  rintro s ⟨J, h1, -, h3⟩
  exact ⟨J, h1, by simp, h3⟩

theorem M_succ (i : ℕ) : M (i + 1) = M i ^ (i + 3) := by
  rw [M, M, ← pow_mul, show i + 1 + 2 = (i + 2) + 1 by ring, Nat.factorial_succ]
  congr 1
  ring

theorem lt_M (i : ℕ) : i < M i :=
  calc i < i + 2 := by omega
    _ ≤ (i + 2).factorial := Nat.self_le_factorial _
    _ < 2 ^ (i + 2).factorial := Nat.lt_two_pow_self

theorem four_le_M (i : ℕ) : 4 ≤ M i := by
  have : 2 ≤ (i + 2).factorial := le_trans (by omega) (Nat.self_le_factorial (i + 2))
  calc 4 = 2 ^ 2 := rfl
    _ ≤ M i := Nat.pow_le_pow_right (by norm_num) this

theorem four_mul_M_le (i : ℕ) : 4 * M i ≤ M (i + 1) := by
  rw [M_succ, pow_succ]
  have h := four_le_M i
  have : M i ^ 1 ≤ M i ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at this
  nlinarith

theorem M_mono : Monotone M :=
  monotone_nat_of_le_succ fun i => by have := four_mul_M_le i; omega

theorem sum_range_M (m : ℕ) : ∑ i ∈ Finset.range (m + 1), M i ≤ 2 * M m := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := four_mul_M_le m
    omega

/-- A finite sum is close to its largest summand. -/
theorem FSum_top {T : Set ℕ} {s : ℕ} (h : s ∈ FSum T) :
    ∃ m ∈ T, ∃ r, s = M m + r ∧ s ≤ 2 * M m ∧ ∀ k, k + 1 = m → r ≤ 2 * M k := by
  obtain ⟨J, hJ, hT, rfl⟩ := h
  have hm := J.max'_mem hJ
  set m := J.max' hJ
  have hle : ∀ i ∈ J, i ≤ m := fun i hi => J.le_max' i hi
  refine ⟨m, hT m hm, ∑ i ∈ J.erase m, M i, (Finset.add_sum_erase _ _ hm).symm, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum_of_subset fun i hi => ?_) (sum_range_M m)
    have := hle i hi
    exact Finset.mem_range.2 (by omega)
  · intro k hk
    refine le_trans (Finset.sum_le_sum_of_subset fun i hi => ?_) (sum_range_M k)
    have := hle i (Finset.mem_of_mem_erase hi)
    have := Finset.ne_of_mem_erase hi
    exact Finset.mem_range.2 (by omega)

theorem FSum_pos {T : Set ℕ} {s : ℕ} (h : s ∈ FSum T) : 0 < s := by
  obtain ⟨m, -, r, h1, -⟩ := FSum_top h
  have := four_le_M m
  omega

/-- The next term exceeds any fixed power of the current one, up to a constant factor. -/
theorem M_growth (d C j : ℕ) (hj : d + C ≤ j) : C * M j ^ d < M (j + 1) := by
  have h1 := lt_M j
  calc C * M j ^ d < M j * M j ^ d :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = M j ^ (d + 1) := by ring
    _ ≤ M j ^ (j + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = M (j + 1) := (M_succ j).symm

/-- Two large members of `E` that are bounded by powers of each other, and whose difference is not
much smaller than they are, are equal. -/
theorem sparse_nat (d C : ℕ) : ∃ N, ∀ s ∈ E, ∀ r ∈ E, N ≤ s → r ≤ C * s ^ d → s ≤ C * r ^ d →
    s ≤ C * ((s : ℤ) - r).natAbs ^ d → s = r := by
  let J := d + C * 2 ^ d
  refine ⟨2 * M J + 1, ?_⟩
  intro s hs r hr hN h1 h2 h3
  obtain ⟨m, -, s', a1, a2, a3⟩ := FSum_top hs
  obtain ⟨k, -, r', b1, b2, b3⟩ := FSum_top hr
  have hJm : J < m := by
    by_contra h
    have := M_mono (not_lt.1 h)
    omega
  have grow : ∀ j, J ≤ j → ∀ x, x ≤ 2 * M j → C * x ^ d < M (j + 1) := by
    intro j hj x hx
    calc C * x ^ d ≤ C * (2 * M j) ^ d := by gcongr
      _ = C * 2 ^ d * M j ^ d := by rw [mul_pow]; ring
      _ < M (j + 1) := M_growth _ _ _ hj
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases lt_trichotomy (m + 1) k with h | h | h
  · have := grow (m + 1) hJm.le s a2
    have := M_mono (show m + 1 + 1 ≤ k by omega)
    omega
  · subst h
    have e1 := a3 m rfl
    have e2 := b3 m rfl
    have := grow m (by omega) ((s : ℤ) - r).natAbs (by omega)
    omega
  · have := M_mono (show k ≤ m by omega)
    have := grow m (by omega) r (by omega)
    omega

open Polynomial Filter in
theorem eventually_le_pow (p p' : ℚ[X]) (hp : p ≠ 0) (h0 : p.eval 0 = 0) (d : ℕ)
    (hd : p'.natDegree ≤ d) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, |p'.eval (n : ℚ)| ≤ C * |p.eval (n : ℚ)| ^ d := by
  have hdeg : 1 ≤ p.natDegree := by
    by_contra h
    have h1 : p.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at h1
    obtain ⟨c, rfl⟩ := h1
    simp at h0
    exact hp (by rw [h0, C_0])
  have h1 : p'.degree ≤ (p ^ d).degree := by
    rw [Polynomial.degree_eq_natDegree (pow_ne_zero d hp), natDegree_pow]
    refine degree_le_natDegree.trans ?_
    exact_mod_cast le_trans hd (Nat.le_mul_of_pos_right d hdeg)
  have h2 := (Polynomial.isBigO_atTop_of_degree_le (𝕜 := ℝ) (p'.map (algebraMap ℚ ℝ))
    ((p ^ d).map (algebraMap ℚ ℝ)) (by
      rwa [degree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
        degree_map_eq_of_injective (algebraMap ℚ ℝ).injective])).comp_tendsto
      tendsto_natCast_atTop_atTop
  obtain ⟨c, hc⟩ := h2.bound
  obtain ⟨C, hC⟩ := exists_nat_ge c
  refine ⟨C, hc.mono fun n hn => ?_⟩
  simp only [Function.comp_apply, eval_natCast_map, eval_pow, Polynomial.map_pow,
    norm_pow, Real.norm_eq_abs, eq_ratCast] at hn
  have : |((p'.eval (n : ℚ) : ℚ) : ℝ)| ≤ C * |((p.eval (n : ℚ) : ℚ) : ℝ)| ^ d :=
    hn.trans (by gcongr)
  exact_mod_cast this

open Polynomial Filter in
/-- **Lemma 1 of `PROOF.md`.** Two rational polynomials vanishing at zero that take values in `E`
simultaneously at arbitrarily large natural numbers are equal. -/
theorem sparse_unique (q r : ℚ[X]) (hq : q.eval 0 = 0) (hr : r.eval 0 = 0)
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ (∃ s ∈ E, q.eval (n : ℚ) = s) ∧ ∃ t ∈ E, r.eval (n : ℚ) = t) :
    q = r := by
  by_contra hne
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨n, -, ⟨s, hs, h1⟩, -⟩ := h 0
    have := FSum_pos hs
    simp only [eval_zero] at h1
    have : s = 0 := by exact_mod_cast h1.symm
    omega
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨n, -, -, s, hs, h1⟩ := h 0
    have := FSum_pos hs
    simp only [eval_zero] at h1
    have : s = 0 := by exact_mod_cast h1.symm
    omega
  let d := q.natDegree + r.natDegree + 1
  obtain ⟨C1, h1⟩ := eventually_le_pow q r hq0 hq d (by omega)
  obtain ⟨C2, h2⟩ := eventually_le_pow r q hr0 hr d (by omega)
  obtain ⟨C3, h3⟩ := eventually_le_pow (q - r) q (sub_ne_zero.2 hne) (by simp [hq, hr]) d (by omega)
  obtain ⟨C4, h4⟩ := eventually_le_pow q X hq0 hq d (by simp [d])
  obtain ⟨N, hN⟩ := sparse_nat d (C1 + C2 + C3)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and h4)))
  obtain ⟨n, hn, ⟨s, hs, es⟩, t, ht, et⟩ := h (n0 + C4 * N ^ d + 1)
  obtain ⟨g1, g2, g3, g4⟩ := hn0 n (by omega)
  rw [eval_sub] at g3
  rw [eval_X] at g4
  rw [es, et] at *
  have k1 : t ≤ C1 * s ^ d := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at g1; exact_mod_cast g1
  have k2 : s ≤ C2 * t ^ d := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at g2; exact_mod_cast g2
  have k4 : n ≤ C4 * s ^ d := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at g4; exact_mod_cast g4
  have k3 : s ≤ C3 * ((s : ℤ) - t).natAbs ^ d := by
    rw [abs_of_nonneg (by positivity)] at g3
    have : ((((s : ℤ) - t).natAbs : ℕ) : ℚ) = |(s : ℚ) - t| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [← this] at g3
    exact_mod_cast g3
  have hsN : N ≤ s := by
    by_contra hlt
    have : s ^ d ≤ N ^ d := Nat.pow_le_pow_left (by omega) _
    have := Nat.mul_le_mul_left C4 this
    omega
  have hst := hN s hs t ht hsN
    (k1.trans (Nat.mul_le_mul_right _ (by omega))) (k2.trans (Nat.mul_le_mul_right _ (by omega)))
    (k3.trans (Nat.mul_le_mul_right _ (by omega)))
  subst hst
  have := FSum_pos hs
  rw [sub_self, Int.natAbs_zero, zero_pow (by omega)] at k3
  omega

/-! ### Placing patterns far apart -/

/-- The complement of `Δ` has arbitrarily long intervals arbitrarily far out. -/
def Thin (Δ : Set ℤ) : Prop := ∀ K N : ℤ, ∃ s, N ≤ s ∧ ∀ z, |z - s| ≤ K → z ∉ Δ

theorem thin_of_gaps (Δ : Set ℤ) (J : ℕ)
    (h : ∀ j, J ≤ j → ∀ z ∈ Δ, z ≤ 16 * (M j : ℤ) ^ 3 ∨ (M (j + 1) : ℤ) ≤ 2 * z) : Thin Δ := by
  intro K N
  let j := J + 103 + K.natAbs + N.natAbs
  have h1 := lt_M j
  have h2 := M_growth 3 100 j (by omega)
  have h3 : (M j : ℤ) ≤ (M j : ℤ) ^ 3 := le_self_pow₀ (by omega) (by norm_num)
  have h2' : 100 * (M j : ℤ) ^ 3 < M (j + 1) := by exact_mod_cast h2
  refine ⟨16 * (M j : ℤ) ^ 3 + |K| + |N| + 1, ?_, ?_⟩
  · have := le_abs_self N
    have := abs_nonneg K
    omega
  · intro z hz hzΔ
    have h4 : |K| + |N| < M j := by
      rw [Int.abs_eq_natAbs K, Int.abs_eq_natAbs N]; omega
    have := abs_nonneg N
    have := abs_nonneg K
    have := le_abs_self K
    rw [abs_le] at hz
    rcases h j (by omega) z hzΔ with h5 | h5 <;> omega

/-- Finite sets of integers can be translated, one after the other, so that all points are positive
and increase from each step to the next, and no difference between two steps lies in `Δ`. -/
theorem placement {Δ : Set ℤ} (hΔ : Thin Δ) (r : ℕ → Finset ℤ) :
    ∃ s : ℕ → ℤ, ∀ n : ℕ, (n : ℤ) ≤ s n ∧ (∀ y ∈ r n, 0 < s n + y) ∧
      ∀ m < n, ∀ x ∈ r m, ∀ y ∈ r n,
        0 < (s n + y) - (s m + x) ∧ (s n + y) - (s m + x) ∉ Δ := by
  refine exists_greedy (fun n g s => (n : ℤ) ≤ s ∧ (∀ y ∈ r n, 0 < s + y) ∧
      ∀ m < n, ∀ x ∈ r m, ∀ y ∈ r n, 0 < (s + y) - (g m + x) ∧ (s + y) - (g m + x) ∉ Δ) ?_ ?_
  · rintro n g g' hg x ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun m hm => ?_⟩
    rw [← hg m hm]
    exact h3 m hm
  · intro n g
    let K1 := ∑ m ∈ Finset.range n, ∑ x ∈ r m, |g m + x|
    let K2 := ∑ y ∈ r n, |y|
    have hK1 : 0 ≤ K1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hy : ∀ y ∈ r n, |y| ≤ K2 :=
      fun y hy => Finset.single_le_sum (f := fun y => |y|) (fun _ _ => abs_nonneg _) hy
    have hx : ∀ m < n, ∀ x ∈ r m, |g m + x| ≤ K1 := by
      intro m hm x hx
      refine le_trans (Finset.single_le_sum (f := fun x => |g m + x|) (fun _ _ => abs_nonneg _) hx) ?_
      exact Finset.single_le_sum (f := fun m => ∑ x ∈ r m, |g m + x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm)
    obtain ⟨s, hs, h⟩ := hΔ (K1 + K2) (K1 + K2 + n + 1)
    have hK2 : 0 ≤ K2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨s, by omega, fun y hy' => ?_, fun m hm x hx' y hy' => ?_⟩
    · have := abs_le.1 (hy y hy')
      omega
    · have a := abs_le.1 (hy y hy')
      have b := abs_le.1 (hx m hm x hx')
      refine ⟨by omega, h _ ?_⟩
      rw [abs_le]
      constructor <;> omega

/-- Every element of a countable type can be listed infinitely often. -/
theorem exists_listing (α : Type*) [Countable α] [Nonempty α] :
    ∃ e : ℕ → α, ∀ a, ∀ N, ∃ n, N ≤ n ∧ e n = a := by
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  refine ⟨fun n => f n.unpair.1, fun a N => ?_⟩
  obtain ⟨m, hm⟩ := hf a
  exact ⟨Nat.pair m N, Nat.right_le_pair _ _, by simp [hm]⟩

end PolynomialJSets
