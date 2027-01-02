import Conjectures.Green27NoUniqueSums.Bounds

/-!
# The determinant test with three lists of marks (Section 1)

Marks are copies of labels (elements of `A`), indexed by a finite type `J` with `lab j ∈ A`, and
divided into three lists by `lst : J → Fin 3` (the lists `S, T, W` of the written proof).  Every
label `a` is given an integer linear form `f a` in the marks, correct in `ZMod p`.  If the sum of
absolute coefficients of every form in list `V` is at most `H V ≥ 1`, then
`log p ≤ ∑ V, |V| * log (7 * H V)`.

**Constant.**  The written note states the bound with `6 * H V` and asserts that every scaled row
has Euclidean norm at most `6`.  A row `f a + f b - f c - f d` has coefficient mass at most
`4 * H V` in each list, so after scaling its squared norm is at most `3 * 4 ^ 2 = 48`; the bound
`6` would need squared norm `36`.  We prove the test with `√48 < 7`, which suffices for the
asymptotic argument (only the constant inside the logarithm changes).
-/

open Finset Matrix

namespace Green27NoUniqueSums

/-- Squared scaled norm of a row whose coefficient mass in each list is at most `K` times the
height of the list. -/
theorem scaled_row_bound {J : Type*} [Fintype J] (lst : J → Fin 3) (H : Fin 3 → ℝ)
    (hH : ∀ V, 0 < H V) (g : J → ℝ) (K : ℝ)
    (hg : ∀ V, ∑ j ∈ univ.filter (fun j => lst j = V), |g j| ≤ K * H V) :
    ∑ j, (g j / H (lst j)) ^ 2 ≤ 3 * K ^ 2 := by
  classical
  rw [← sum_fiberwise univ lst]
  have hK : ∀ V : Fin 3, ∑ j ∈ univ.filter (fun j => lst j = V), (g j / H (lst j)) ^ 2 ≤ K ^ 2 := by
    intro V
    have h1 : ∑ j ∈ univ.filter (fun j => lst j = V), (g j / H (lst j)) ^ 2 =
        ∑ j ∈ univ.filter (fun j => lst j = V), (|g j| / H V) ^ 2 := by
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.1 hj).2, div_pow, div_pow, sq_abs]
    rw [h1]
    have hK0 : 0 ≤ K := by
      have := hg V
      have h0 : 0 ≤ ∑ j ∈ univ.filter (fun j => lst j = V), |g j| :=
        sum_nonneg fun j _ => abs_nonneg _
      by_contra hneg
      push Not at hneg
      nlinarith [hH V]
    calc ∑ j ∈ univ.filter (fun j => lst j = V), (|g j| / H V) ^ 2
        ≤ (∑ j ∈ univ.filter (fun j => lst j = V), |g j| / H V) ^ 2 :=
          sum_sq_le_sq_sum _ _ fun j _ => div_nonneg (abs_nonneg _) (hH V).le
      _ = ((∑ j ∈ univ.filter (fun j => lst j = V), |g j|) / H V) ^ 2 := by rw [sum_div]
      _ ≤ K ^ 2 := by
          refine pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => abs_nonneg _) (hH V).le) ?_ 2
          rw [div_le_iff₀ (hH V)]; exact hg V
  calc ∑ V, ∑ j ∈ univ.filter (fun j => lst j = V), (g j / H (lst j)) ^ 2
      ≤ ∑ _V : Fin 3, K ^ 2 := sum_le_sum fun V _ => hK V
    _ = 3 * K ^ 2 := by simp

/-- **The determinant test (Section 1), with constant `7`.**  Let `A ⊆ ZMod p` be an
inclusion-minimal admissible set containing `0`.  Let the marks be indexed by `J`, with
`lab j ∈ A` the label marked by `j` (a label may be marked several times) and `lst j` its list.
Suppose every `a ∈ A` satisfies `a = ∑ j, f a j * lab j` in `ZMod p` and the sum of the absolute
coefficients of `f a` in list `V` is at most `H V`, where `H V ≥ 1`.  Then
`log p ≤ ∑ V, |V| * log (7 * H V)`, where `|V|` is the number of marks in list `V`. -/
theorem determinant_test {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hA : IsMinimalAdmissible A) (h0 : (0 : ZMod p) ∈ A)
    {J : Type*} [Fintype J] [DecidableEq J] (lab : J → ZMod p) (hlab : ∀ j, lab j ∈ A)
    (lst : J → Fin 3) (f : ZMod p → J → ℤ) (hf : ∀ a ∈ A, ∑ j, (f a j : ZMod p) * lab j = a)
    (H : Fin 3 → ℝ) (hH1 : ∀ V, 1 ≤ H V)
    (hH : ∀ a ∈ A, ∀ V, ∑ j ∈ univ.filter (fun j => lst j = V), |(f a j : ℝ)| ≤ H V) :
    Real.log p ≤ ∑ V, ((univ.filter (fun j => lst j = V)).card : ℝ) * Real.log (7 * H V) := by
  classical
  obtain ⟨R⟩ := exists_rowSystem hA.1
  have hHpos : ∀ V, 0 < H V := fun V => lt_of_lt_of_le one_pos (hH1 V)
  let ι := {q // q ∈ A.sym2} ⊕ (Unit ⊕ J)
  -- coefficient of mark `j` in the form of a pair
  let fs : Sym2 (ZMod p) → J → ℤ := fun q j => ∑ a ∈ A, cnt q a * f a j
  let M : Matrix ι J ℤ := Sum.elim (fun q j => fs q.1 j - fs (R.μ q.1) j)
    (Sum.elim (fun _ j => f 0 j) (fun k j => (if j = k then 1 else 0) - f (lab k) j))
  have hMq : ∀ q j, M (Sum.inl q) j = fs q.1 j - fs (R.μ q.1) j := fun _ _ => rfl
  have hM0 : ∀ j, M (Sum.inr (Sum.inl ())) j = f 0 j := fun _ => rfl
  have hMk : ∀ k j, M (Sum.inr (Sum.inr k)) j = (if j = k then 1 else 0) - f (lab k) j :=
    fun _ _ => rfl
  -- evaluating a pair form against a vector
  have fs_eval : ∀ {T : Type} [CommRing T] (x : J → T) (q : Sym2 (ZMod p)), q ∈ A.sym2 →
      ∑ j, ((fs q j : ℤ) : T) * x j = zsum (fun a => ∑ j, (f a j : T) * x j) q := by
    intro T _ x q hq
    rw [← sum_cnt_eq_zsum A _ q hq]
    simp only [fs, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
    ring
  have hQ : ∀ x : J → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 → x = 0 := by
    intro x hx
    let z : ZMod p → ℚ := fun a => ∑ j, (f a j : ℚ) * x j
    have hrow : ∀ q ∈ A.sym2, zsum z (R.μ q) = zsum z q := by
      intro q hq
      have h1 := congrFun hx (Sum.inl ⟨q, hq⟩)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hMq,
        Int.cast_sub, sub_mul, sum_sub_distrib] at h1
      rw [fs_eval x q hq, fs_eval x _ (R.mapsTo q hq)] at h1
      exact (sub_eq_zero.1 h1).symm
    have hz0 : z 0 = 0 := by
      have h1 := congrFun hx (Sum.inr (Sum.inl ()))
      simpa [Matrix.mulVec, dotProduct, hM0, z] using h1
    have hconst := rigidity hA R z hrow
    funext k
    have h1 := congrFun hx (Sum.inr (Sum.inr k))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hMk,
      Int.cast_sub, sub_mul, sum_sub_distrib] at h1
    have h2 : ∑ j, ((if j = k then (1 : ℤ) else 0 : ℤ) : ℚ) * x j = x k := by
      simp
    rw [h2] at h1
    have h3 : ∑ j, ((f (lab k) j : ℤ) : ℚ) * x j = 0 := by
      change z (lab k) = 0
      rw [hconst _ (hlab k) 0 h0, hz0]
    rw [h3, sub_zero] at h1
    exact h1
  let v : J → ZMod p := lab
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨a, ha, hane⟩ := hA.1.exists_ne 0
    apply hane
    rw [← hf a ha]
    simp [v] at h
    simp [h]
  have hv : (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rcases i with q | (_ | k)
    · simp only [hMq, Int.cast_sub, sub_mul, sum_sub_distrib]
      rw [fs_eval v q.1 q.2, fs_eval v _ (R.mapsTo q.1 q.2)]
      have hz : ∀ q' ∈ A.sym2, zsum (fun a => ∑ j, (f a j : ZMod p) * v j) q' = pairSum q' := by
        intro q' hq'
        obtain ⟨a, b, rfl⟩ := sym2_exists_mk q'
        rw [mk_mem_sym2_iff] at hq'
        simp only [zsum_mk, pairSum_mk, v]
        rw [hf a hq'.1, hf b hq'.2]
      rw [hz _ q.2, hz _ (R.mapsTo q.1 q.2), R.sum_eq _ q.2, sub_self]
    · simpa [hM0, v] using hf 0 h0
    · simp only [hMk, Int.cast_sub, sub_mul, sum_sub_distrib]
      simp [v, hf _ (hlab k)]
  -- the row bounds
  have hB : ∀ i, ∑ j, ((M i j : ℝ) / H (lst j)) ^ 2 ≤ 48 := by
    intro i
    rcases i with q | (_ | k)
    · obtain ⟨c, d, hcd⟩ := sym2_exists_mk (R.μ q.1)
      obtain ⟨a, b, hab⟩ := sym2_exists_mk q.1
      have hq := q.2
      have hq' := R.mapsTo q.1 q.2
      rw [hab] at hq
      rw [hcd] at hq'
      rw [mk_mem_sym2_iff] at hq hq'
      have hrowe : ∀ j, (M (Sum.inl q) j : ℝ) = f a j + f b j - f c j - f d j := by
        intro j
        have e1 : fs q.1 j = f a j + f b j := by
          rw [hab]; have := sum_cnt_mul A (fun x => f x j) a b hq.1 hq.2; simpa [fs] using this
        have e2 : fs (R.μ q.1) j = f c j + f d j := by
          rw [hcd]; have := sum_cnt_mul A (fun x => f x j) c d hq'.1 hq'.2; simpa [fs] using this
        rw [hMq, e1, e2]; push_cast; ring
      have := scaled_row_bound lst H hHpos (fun j => (M (Sum.inl q) j : ℝ)) 4 (by
        intro V
        simp_rw [hrowe]
        calc ∑ j ∈ univ.filter (fun j => lst j = V),
              |(f a j : ℝ) + f b j - f c j - f d j|
            ≤ ∑ j ∈ univ.filter (fun j => lst j = V),
              (|(f a j : ℝ)| + |(f b j : ℝ)| + |(f c j : ℝ)| + |(f d j : ℝ)|) := by
              refine sum_le_sum fun j _ => ?_
              have h1 := abs_sub ((f a j : ℝ) + f b j - f c j) (f d j)
              have h2 := abs_sub ((f a j : ℝ) + f b j) (f c j)
              have h3 := abs_add_le (f a j : ℝ) (f b j)
              linarith
          _ ≤ 4 * H V := by
              simp only [sum_add_distrib]
              linarith [hH a hq.1 V, hH b hq.2 V, hH c hq'.1 V, hH d hq'.2 V])
      linarith
    · have := scaled_row_bound lst H hHpos (fun j => (M (Sum.inr (Sum.inl ())) j : ℝ)) 1 (by
        intro V
        simpa [hM0] using hH 0 h0 V)
      linarith
    · have := scaled_row_bound lst H hHpos (fun j => (M (Sum.inr (Sum.inr k)) j : ℝ)) 2 (by
        intro V
        calc ∑ j ∈ univ.filter (fun j => lst j = V), |(M (Sum.inr (Sum.inr k)) j : ℝ)|
            ≤ ∑ j ∈ univ.filter (fun j => lst j = V),
              (|((if j = k then (1 : ℤ) else 0 : ℤ) : ℝ)| + |(f (lab k) j : ℝ)|) := by
              refine sum_le_sum fun j _ => ?_
              rw [hMk]; push_cast
              exact abs_sub _ _
          _ ≤ 1 + H V := by
              rw [sum_add_distrib]
              have h1 : ∑ j ∈ univ.filter (fun j => lst j = V),
                  |((if j = k then (1 : ℤ) else 0 : ℤ) : ℝ)| ≤ 1 := by
                calc _ ≤ ∑ j ∈ (univ : Finset J), |((if j = k then (1 : ℤ) else 0 : ℤ) : ℝ)| :=
                      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                        (fun _ _ _ => abs_nonneg _)
                  _ = 1 := by
                      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
                      simp
              linarith [hH _ (hlab k) V]
          _ ≤ 2 * H V := by linarith [hH1 V])
      linarith
  have key := prime_sq_le M p hQ v hv0 hv (fun j => H (lst j)) (fun j => hHpos _) 48 hB
  -- taking logarithms
  have hprodpos : 0 < ∏ j, H (lst j) := prod_pos fun j _ => hHpos _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlog := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod (fun j _ => (hHpos _).ne')] at hlog
  have hsumV : ∑ j, Real.log (H (lst j)) =
      ∑ V, ((univ.filter (fun j => lst j = V)).card : ℝ) * Real.log (H V) := by
    rw [← sum_fiberwise univ lst]
    refine sum_congr rfl fun V _ => ?_
    rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  have hcardJ : (Fintype.card J : ℝ) = ∑ V, ((univ.filter (fun j => lst j = V)).card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := lst) (t := univ) (fun _ _ => mem_univ _)]
  have h48 : Real.log 48 ≤ 2 * Real.log 7 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hrhs : ∑ V, ((univ.filter (fun j => lst j = V)).card : ℝ) * Real.log (7 * H V) =
      (Fintype.card J : ℝ) * Real.log 7 + ∑ j, Real.log (H (lst j)) := by
    rw [hsumV, hcardJ, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun V _ => ?_
    rw [Real.log_mul (by norm_num) (hHpos V).ne']
    ring
  rw [hrhs]
  have hJ0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  push_cast at hlog
  nlinarith

end Green27NoUniqueSums
