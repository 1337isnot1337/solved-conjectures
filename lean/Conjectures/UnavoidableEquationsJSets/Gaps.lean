import Conjectures.SplittingRichSets.Polynomial
import Conjectures.UnavoidableEquationsJSets.Basic
import Conjectures.UnavoidableEquationsJSets.Build
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A PP-rich set that fails the J-set test

Section 8 of `PROOF.md`. The obstruction is the set of nonempty finite subsums of a rapidly growing
sequence, which misses long intervals.
-/

open Finset Filter
open scoped Pointwise Nat

namespace UnavoidableEquationsJSets

open JSetsPrescribedDifferences Polynomial

/-- The sequence `M_j = 2 ^ (j + 1)!` for `j ≥ 1`, numbered from zero. -/
def bigM (i : ℕ) : ℕ := 2 ^ (i + 2)!

/-- The nonempty finite subsums of the sequence `bigM`. -/
def subsums : Set ℕ := {e | ∃ I : Finset ℕ, I.Nonempty ∧ e = ∑ i ∈ I, bigM i}

theorem bigM_succ (i : ℕ) : bigM (i + 1) = bigM i ^ (i + 3) := by
  rw [bigM, bigM, ← pow_mul, mul_comm, ← Nat.factorial_succ]

theorem lt_bigM (i : ℕ) : i + 2 < bigM i :=
  (Nat.self_le_factorial _).trans_lt Nat.lt_two_pow_self

theorem bigM_lt_succ (i : ℕ) : 4 * bigM i < bigM (i + 1) := by
  have h1 := lt_bigM i
  have h2 : bigM i ^ 3 ≤ bigM (i + 1) := by
    rw [bigM_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [Nat.mul_le_mul (show 3 ≤ bigM i by omega) (show 3 ≤ bigM i by omega)]

theorem bigM_strictMono : StrictMono bigM := strictMono_nat_of_lt_succ fun i => by
  have := bigM_lt_succ i
  omega

theorem sum_bigM_lt (n : ℕ) : ∑ i ∈ range (n + 1), bigM i < 2 * bigM n := by
  induction n with
  | zero =>
    have := lt_bigM 0
    simp only [zero_add, sum_range_one]
    omega
  | succ n ih =>
    rw [sum_range_succ]
    have := bigM_lt_succ n
    omega

/-- The interval from `2 M_j` to `M_{j+1}` contains no finite subsum. -/
theorem subsums_gap {e : ℕ} (he : e ∈ subsums) (j : ℕ) :
    e < 2 * bigM j ∨ bigM (j + 1) ≤ e := by
  obtain ⟨I, hI, rfl⟩ := he
  by_cases h : ∃ i ∈ I, j + 1 ≤ i
  · obtain ⟨i, hi, hj⟩ := h
    exact Or.inr ((bigM_strictMono.monotone hj).trans
      (single_le_sum (f := bigM) (fun _ _ => Nat.zero_le _) hi))
  · push Not at h
    exact Or.inl ((sum_le_sum_of_subset fun i hi => mem_range.2 (h i hi)).trans_lt (sum_bigM_lt j))

theorem subsums_pos {e : ℕ} (he : e ∈ subsums) : 0 < e := by
  obtain ⟨I, hI, rfl⟩ := he
  exact sum_pos (fun i _ => by have := lt_bigM i; omega) hI

/-- The finite nonempty sets of integers with no positive difference in `subsums`. -/
def gapClass : Set (Finset ℤ) :=
  {P | P.Nonempty ∧ ∀ a ∈ P, ∀ b ∈ P, ∀ e ∈ subsums, b - a ≠ (e : ℤ)}

theorem farClass_gapClass : FarClass gapClass where
  nonempty := ⟨{0}, singleton_nonempty 0, fun a ha b hb e he h => by
    have := subsums_pos he
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at h
    omega⟩
  ne P hP := hP.1
  shift := by
    rintro P ⟨hP, h⟩ t
    refine ⟨hP.image _, fun a ha b hb e he => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
    simpa using h y hy z hz e he
  sub := fun P ⟨_, h⟩ Q hQ hQ' => ⟨hQ', fun a ha b hb => h a (hQ ha) b (hQ hb)⟩
  join := by
    rintro U ⟨hU, hUd⟩ V ⟨-, hVd⟩ N
    let C := ∑ q ∈ U ×ˢ V, (q.2 - q.1).natAbs
    have hC : ∀ u ∈ U, ∀ v ∈ V, (v - u).natAbs ≤ C := fun u hu v hv =>
      single_le_sum (f := fun q : ℤ × ℤ => (q.2 - q.1).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_product.2 ⟨hu, hv⟩ : (u, v) ∈ U ×ˢ V)
    have h1 := lt_bigM (C + N)
    have h2 := bigM_lt_succ (C + N)
    refine ⟨3 * bigM (C + N), by omega, hU.mono subset_union_left, ?_⟩
    intro a ha b hb e he h
    have he0 := subsums_pos he
    have hgap := subsums_gap he (C + N)
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hUd a ha b hb e he h
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      have := hC a ha v hv
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have := hC b hb v hv
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      exact hVd v hv w hw e he (by omega)

/-! ### Partition regularity of PP-rich sets -/

theorem IsPPRichInt.mono {A B : Set ℕ} (h : IsPPRichInt A) (hAB : A ⊆ B) : IsPPRichInt B :=
  fun T hT hP =>
    let ⟨a, x, ha, hx, h1⟩ := h T hT hP
    ⟨a, x, ha, hx, fun P hP' => (h1 P hP').imp fun _ hb => ⟨hAB hb.1, hb.2⟩⟩

/-- If a PP-rich set is covered by two sets, one of them is PP-rich. -/
theorem IsPPRichInt.split {A B C : Set ℕ} (hA : IsPPRichInt A) (hABC : A ⊆ B ∪ C) :
    IsPPRichInt B ∨ IsPPRichInt C := by
  classical
  by_contra hcon
  simp only [IsPPRichInt, not_or, not_forall] at hcon
  obtain ⟨⟨T, hT, hT0, hB⟩, T', hT', hT0', hC⟩ := hcon
  have h0 : ∀ f ∈ T ∪ T', f.eval 0 = 0 := fun f hf => (mem_union.1 hf).elim (hT0 f) (hT0' f)
  obtain ⟨W, hW, hc⟩ := SplittingRichSets.exists_formal_patterns (T ∪ T') h0 2
  let G : Finset ℤ[X] := W.biUnion fun p =>
    insert p.1 ((T ∪ T').image fun f => p.1 + f.comp ((p.2 : ℤ[X]) * X))
  have hpG : ∀ p ∈ W, p.1 ∈ G := fun p hp => mem_biUnion.2 ⟨p, hp, mem_insert_self _ _⟩
  have hfG : ∀ p ∈ W, ∀ f ∈ T ∪ T', p.1 + f.comp ((p.2 : ℤ[X]) * X) ∈ G := fun p hp f hf =>
    mem_biUnion.2 ⟨p, hp, mem_insert_of_mem (mem_image_of_mem _ hf)⟩
  have hG : G.Nonempty := by
    obtain ⟨p, hp, -⟩ := hc fun _ => 0
    exact ⟨_, hpG p hp⟩
  obtain ⟨a, x, ha, hx, h1⟩ := hA G hG (by
    intro g hg
    obtain ⟨p, hp, hg⟩ := mem_biUnion.1 hg
    rcases mem_insert.1 hg with rfl | hg
    · exact (hW p hp).1
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    rw [eval_add, (hW p hp).1, eval_comp]
    simpa using h0 f hf)
  choose! v hv hv0 hva using h1
  obtain ⟨p, hp, hmono⟩ := hc fun g => if v g ∈ B then 0 else 1
  have hx' : 0 < p.2 * x := Nat.mul_pos (hW p hp).2 hx
  have hval : ∀ f ∈ T ∪ T', ((v (p.1 + f.comp ((p.2 : ℤ[X]) * X)) : ℕ) : ℤ) =
      v p.1 + f.eval ((p.2 * x : ℕ) : ℤ) := fun f hf => by
    rw [hva _ (hfG p hp f hf), hva _ (hpG p hp), eval_add, eval_comp, add_assoc]
    simp
  by_cases hpB : v p.1 ∈ B
  · refine hB ⟨v p.1, p.2 * x, hv0 _ (hpG p hp), hx', fun f hf => ?_⟩
    have hf' := mem_union_left T' hf
    have h2 := hmono f hf'
    refine ⟨_, ?_, hv0 _ (hfG p hp f hf'), hval f hf'⟩
    by_contra h3
    simp [hpB, h3] at h2
  · refine hC ⟨v p.1, p.2 * x, hv0 _ (hpG p hp), hx', fun f hf => ?_⟩
    have hf' := mem_union_right T hf
    have h2 := hmono f hf'
    refine ⟨_, (hABC (hv _ (hfG p hp f hf'))).resolve_left fun h3 => ?_, hv0 _ (hfG p hp f hf'),
      hval f hf'⟩
    simp [hpB, h3] at h2

theorem regular_isPPRichInt : Regular IsPPRichInt where
  empty h := by
    obtain ⟨a, x, -, -, h1⟩ := h {0} (singleton_nonempty _) (by simp)
    obtain ⟨b, hb, -⟩ := h1 0 (mem_singleton_self _)
    exact hb
  split := IsPPRichInt.split
  shift x C h T hT hP := by
    obtain ⟨a, y, ha, hy, h1⟩ := h T hT hP
    refine ⟨x + a, y, by omega, hy, fun P hP' => ?_⟩
    obtain ⟨b, hb, hb0, h2⟩ := h1 P hP'
    exact ⟨x + b, hb, by omega, by push_cast; rw [h2]; ring⟩

/-! ### Polynomial values in the gaps -/

theorem exists_eval_bound (D : ℤ[X]) :
    ∃ A k : ℕ, ∀ x : ℕ, 0 < x → (D.eval (x : ℤ)).natAbs ≤ A * x ^ k := by
  refine ⟨∑ n ∈ range (D.natDegree + 1), (D.coeff n).natAbs, D.natDegree, fun x hx => ?_⟩
  rw [eval_eq_sum_range, sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.lt_succ_iff.1 (mem_range.1 hn)))

/-- The values at `x = M_j ^ 2` of a nonzero polynomial without constant term, perturbed by a
bounded amount, avoid the finite subsums for all large `j`. -/
theorem eventually_avoid_subsums {D : ℤ[X]} (hD : D ≠ 0) (h0 : D.eval 0 = 0) (c : ℤ) :
    ∀ᶠ j in atTop, ∀ e ∈ subsums, c + D.eval ((bigM j ^ 2 : ℕ) : ℤ) ≠ (e : ℤ) := by
  obtain ⟨A, k, hAk⟩ := exists_eval_bound D
  have hinj : Function.Injective fun j : ℕ => ((bigM j ^ 2 : ℕ) : ℤ) := fun a b hab =>
    bigM_strictMono.injective (Nat.pow_left_injective (n := 2) (by norm_num) (Int.ofNat.inj hab))
  have hfin : {j : ℕ | D.eval ((bigM j ^ 2 : ℕ) : ℤ) = 0}.Finite := by
    refine ((D.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun t ht => ?_
    simpa [hD] using ht
  have hroot := hfin.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at hroot
  filter_upwards [hroot, eventually_ge_atTop (A + c.natAbs + 2 * k + 2)] with j hj hjk e he heq
  have hm := lt_bigM j
  have hgap := subsums_gap he j
  have he0 := subsums_pos he
  set m := bigM j with hmdef
  have hxpos : 0 < m ^ 2 := Nat.pow_pos (by omega)
  have hdvd : ((m ^ 2 : ℕ) : ℤ) ∣ D.eval ((m ^ 2 : ℕ) : ℤ) := by
    have := sub_dvd_eval_sub ((m ^ 2 : ℕ) : ℤ) 0 D
    rwa [h0, sub_zero, sub_zero] at this
  have hlow : m ^ 2 ≤ (D.eval ((m ^ 2 : ℕ) : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hj) (Int.natCast_dvd.1 hdvd)
  have hsq : 2 * m + c.natAbs < m ^ 2 := by nlinarith
  have hupp : (D.eval ((m ^ 2 : ℕ) : ℤ)).natAbs + c.natAbs < bigM (j + 1) := by
    have h1 := hAk (m ^ 2) hxpos
    have h2 : 1 ≤ (m ^ 2) ^ k := Nat.one_le_pow _ _ hxpos
    calc (D.eval ((m ^ 2 : ℕ) : ℤ)).natAbs + c.natAbs
        ≤ A * (m ^ 2) ^ k + c.natAbs * (m ^ 2) ^ k :=
          Nat.add_le_add h1 (Nat.le_mul_of_pos_right _ h2)
      _ = (A + c.natAbs) * (m ^ 2) ^ k := by ring
      _ ≤ m * (m ^ 2) ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ (2 * k + 1) := by rw [← pow_mul, pow_succ']
      _ < m ^ (j + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = bigM (j + 1) := by rw [bigM_succ]
  omega

/-- A set that contains translates of all patterns `P` with `U + P` in the class is PP-rich, even
for polynomials with signed coefficients. -/
theorem detects_gapClass : Detects IsPPRichInt gapClass := by
  classical
  rintro U ⟨hU, hUd⟩ B hB T hT hP
  let T' := insert 0 T
  have hT'P : ∀ P ∈ T', P.eval 0 = 0 := fun P hP' => by
    rcases mem_insert.1 hP' with rfl | hP'
    · simp
    · exact hP P hP'
  have hev : ∀ᶠ j in atTop, ∀ P ∈ T', ∀ Q ∈ T', ∀ u ∈ U, ∀ u' ∈ U, P ≠ Q → ∀ e ∈ subsums,
      (u' - u) + (Q - P).eval ((bigM j ^ 2 : ℕ) : ℤ) ≠ (e : ℤ) :=
    (eventually_all_finset T').2 fun P hP' => (eventually_all_finset T').2 fun Q hQ =>
      (eventually_all_finset U).2 fun u _ => (eventually_all_finset U).2 fun u' _ => by
        by_cases hPQ : P = Q
        · exact Eventually.of_forall fun _ h => absurd hPQ h
        · filter_upwards [eventually_avoid_subsums (sub_ne_zero.2 (Ne.symm hPQ))
            (by rw [eval_sub, hT'P P hP', hT'P Q hQ, sub_zero]) (u' - u)] with j hj _ using hj
  obtain ⟨j, hj⟩ := hev.exists
  set x := bigM j ^ 2 with hx
  have hx0 : 0 < x := by
    have := lt_bigM j
    exact Nat.pow_pos (by omega)
  obtain ⟨P₁, hP₁, hmin⟩ := exists_min_image T' (fun P => P.eval (x : ℤ)) (insert_nonempty _ _)
  have hmin0 : P₁.eval (x : ℤ) ≤ 0 := by simpa using hmin 0 (mem_insert_self _ _)
  let q : ℤ[X] → ℕ := fun P => (P.eval (x : ℤ) - P₁.eval (x : ℤ)).toNat
  have hq : ∀ P ∈ T', (q P : ℤ) = P.eval (x : ℤ) - P₁.eval (x : ℤ) := fun P hP' => by
    have := hmin P hP'
    simp only [q]
    omega
  obtain ⟨T₀, hT₀, hTB⟩ := hB (T'.image q) ((insert_nonempty _ _).image _) (by
    have hmem : ∀ y ∈ U + toInt (T'.image q), ∃ u ∈ U, ∃ P ∈ T',
        y = u + (P.eval (x : ℤ) - P₁.eval (x : ℤ)) := by
      intro y hy
      obtain ⟨u, hu, z, hz, rfl⟩ := mem_add.1 hy
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
      obtain ⟨P, hP', rfl⟩ := mem_image.1 hn
      exact ⟨u, hu, P, hP', by rw [hq P hP']⟩
    refine ⟨hU.add (((insert_nonempty _ _).image _).image _), fun a ha b hb e he h => ?_⟩
    obtain ⟨u, hu, P, hP', rfl⟩ := hmem a ha
    obtain ⟨u', hu', Q, hQ, rfl⟩ := hmem b hb
    by_cases hPQ : P = Q
    · subst hPQ
      exact hUd u hu u' hu' e he (by linarith)
    · refine hj P hP' Q hQ u hu u' hu' hPQ e he ?_
      rw [eval_sub]
      linarith)
  refine ⟨T₀ + (-P₁.eval (x : ℤ)).toNat, x, by omega, hx0, fun P hP' => ?_⟩
  have hP'' : P ∈ T' := mem_insert_of_mem hP'
  refine ⟨T₀ + q P, hTB _ (mem_image_of_mem _ hP''), by omega, ?_⟩
  have := hq P hP''
  push_cast
  omega

/-- The two sequences of Section 8: the constant one, and one plus `x`. -/
def twoColumns (x : ℕ → ℕ) : Fin 2 → ℕ → ℕ := ![fun _ => 1, fun t => 1 + x t]

/-- **Section 8.** A set of positive integers in an idempotent ultrafilter of PP-rich sets, none of
whose differences is a nonempty finite subsum of the sequence `bigM`. -/
theorem exists_isPPRich_gap : ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ Essential IsPPRich A ∧
    ∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, bigM i ∉ diff A := by
  classical
  obtain ⟨A, hA, hess, hfin⟩ := farClass_gapClass.exists_essential regular_isPPRichInt
    detects_gapClass
  refine ⟨A, hA, essential_imp (fun B hB => hB.isPPRichZero.isPPRich) hess, ?_⟩
  rintro I hI ⟨-, a, ha, had⟩
  refine (hfin {a, a + ∑ i ∈ I, bigM i} ?_).2 a ?_ ((a + ∑ i ∈ I, bigM i : ℕ) : ℤ) ?_ _
    ⟨I, hI, rfl⟩ (by push_cast; ring)
  · intro b hb
    rcases mem_insert.1 (mem_coe.1 hb) with rfl | hb
    · exact ha
    · rw [mem_singleton.1 hb]
      exact had
  · exact mem_insert_of_mem (mem_toInt.2 (mem_insert_self _ _))
  · exact mem_insert_of_mem (mem_toInt.2 (mem_insert_of_mem (mem_singleton_self _)))

/-- A set whose differences miss all finite subsums of `x` fails the test with two sequences. -/
theorem not_passes_twoColumns {A : Set ℕ} {x : ℕ → ℕ} (hx : ∀ i, 0 < x i)
    (hA : ∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, x i ∉ diff A) (H : Finset ℕ) :
    ¬ Passes A (twoColumns x) H := by
  rintro ⟨hH, a, -, h⟩
  have h0 := h 0
  have h1 := h 1
  simp only [twoColumns, Matrix.cons_val_zero, Matrix.cons_val_one, sum_add_distrib] at h0 h1
  exact hA H hH ⟨sum_pos (fun i _ => hx i) hH, _, h0, by rwa [add_assoc]⟩

end UnavoidableEquationsJSets
