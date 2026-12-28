import Conjectures.UnavoidableEquationsJSets.Defs
import Conjectures.JSetsPrescribedDifferences.Large
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Relations between the conditions, and sufficiency

The implications between the conditions of `Defs`, the identification of `J(1)` with the J-sets and
of `U(1)` with the combinatorially rich sets, and the easy direction of the criterion.
-/

namespace UnavoidableEquationsJSets

open Polynomial JSetsPrescribedDifferences

/-- An evaluation of a polynomial with natural coefficients, seen in the integers. -/
theorem cast_eval (P : ℕ[X]) (n : ℕ) :
    ((P.eval n : ℕ) : ℤ) = (P.map (Nat.castRingHom ℤ)).eval (n : ℤ) := by
  rw [eval_natCast_map]; simp

/-- A common polynomial `W` makes all members of a finite family of integer polynomials without
constant term nonzero with nonnegative coefficients, within the same degree bound. -/
theorem exists_common_shift (S : Finset ℤ[X]) {d : ℕ∞} (hd : 1 ≤ d)
    (hS : ∀ f ∈ S, f.eval 0 = 0 ∧ (f.natDegree : ℕ∞) ≤ d) :
    ∃ (W : ℕ[X]) (σ : ℤ[X] → ℕ[X]), (W ≠ 0 ∧ W.eval 0 = 0 ∧ (W.natDegree : ℕ∞) ≤ d) ∧
      ∀ f ∈ S, (σ f ≠ 0 ∧ (σ f).eval 0 = 0 ∧ ((σ f).natDegree : ℕ∞) ≤ d) ∧
        ∀ n : ℕ, (((σ f).eval n : ℕ) : ℤ) = (W.eval n : ℕ) + f.eval (n : ℤ) := by
  classical
  let D := max 1 (S.sup natDegree)
  have hD : (D : ℕ∞) ≤ d := by
    rcases le_total 1 (S.sup natDegree) with h | h
    · obtain ⟨f, hf, h1⟩ := Finset.exists_mem_eq_sup S
        (Finset.nonempty_iff_ne_empty.2 (by rintro rfl; simp at h)) natDegree
      simp only [D, max_eq_right h, h1]
      exact (hS f hf).2
    · simpa [D, max_eq_left h] using hd
  let c : ℕ := 1 + ∑ f ∈ S, ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs
  have hc : ∀ f ∈ S, ∀ n ∈ Finset.Icc 1 D, 0 < (c : ℤ) + f.coeff n := fun f hf n hn => by
    have h1 : (f.coeff n).natAbs ≤ ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs :=
      Finset.single_le_sum (f := fun n => (f.coeff n).natAbs) (fun _ _ => Nat.zero_le _) hn
    have h2 : ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs ≤
        ∑ f ∈ S, ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs :=
      Finset.single_le_sum (f := fun f : ℤ[X] => ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs)
        (fun _ _ => Nat.zero_le _) hf
    have h3 : c = 1 + ∑ f ∈ S, ∑ n ∈ Finset.Icc 1 D, (f.coeff n).natAbs := rfl
    omega
  have gen : ∀ g : ℕ → ℕ, 0 < g 1 →
      (∑ n ∈ Finset.Icc 1 D, monomial n (g n) : ℕ[X]) ≠ 0 ∧
      (∑ n ∈ Finset.Icc 1 D, monomial n (g n) : ℕ[X]).eval 0 = 0 ∧
      (((∑ n ∈ Finset.Icc 1 D, monomial n (g n) : ℕ[X])).natDegree : ℕ∞) ≤ d := by
    intro g hg
    refine ⟨fun h => ?_, ?_, le_trans ?_ hD⟩
    · have := congrArg (fun p => p.coeff 1) h
      simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', coeff_zero] at this
      rw [ite_eq_left (by simp [D])] at this
      omega
    · rw [eval_finsetSum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have := (Finset.mem_Icc.1 hn).1
      rw [eval_monomial, zero_pow (by omega), mul_zero]
    · refine Nat.cast_le.2 (natDegree_sum_le_of_forall_le _ _ fun n hn => ?_)
      exact (natDegree_monomial_le _).trans (Finset.mem_Icc.1 hn).2
  refine ⟨∑ n ∈ Finset.Icc 1 D, monomial n c,
    fun f => ∑ n ∈ Finset.Icc 1 D, monomial n ((c : ℤ) + f.coeff n).toNat,
    gen (fun _ => c) (by simp [c]), fun f hf => ⟨gen _ ?_, fun x => ?_⟩⟩
  · have := hc f hf 1 (by simp [D])
    omega
  · have h1 : f.eval (x : ℤ) = ∑ n ∈ Finset.Icc 1 D, f.coeff n * (x : ℤ) ^ n := by
      rw [eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le
        ((Finset.le_sup (f := natDegree) hf).trans (le_max_right _ _))), Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), coeff_zero_eq_eval_zero, (hS f hf).1]
      simp only [zero_mul, zero_add]
      rfl
    rw [h1, eval_finsetSum, eval_finsetSum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := hc f hf n hn
    rw [eval_monomial, eval_monomial, Nat.cast_mul, Int.toNat_of_nonneg this.le]
    push_cast
    ring

/-! ### Implications between the conditions -/

theorem IsUd.isJdZero {d : ℕ∞} {A : Set ℕ} (h : IsUd d A) : IsJdZero d A := by
  classical
  intro k f T hk hT _ hP
  obtain ⟨N, hN⟩ := h k (T.image (Polynomial.map (Nat.castRingHom ℤ))) hk (hT.image _) (by
    intro P hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
    refine ⟨?_, le_trans (Nat.cast_le.2 natDegree_map_le) (hP Q hQ).2⟩
    have := cast_eval Q 0
    rw [(hP Q hQ).1] at this
    simpa using this.symm)
  obtain ⟨a, ha, H, -, hH, h1⟩ := hN fun i t => (f i t : ℤ)
  refine ⟨a, ha, H, hH, fun i P hP' => ?_⟩
  obtain ⟨b, hb, h2⟩ := h1 i _ (Finset.mem_image_of_mem _ hP')
  rw [← Nat.cast_sum, ← cast_eval] at h2
  have : b = a + P.eval (∑ t ∈ H, f i t) := by exact_mod_cast h2
  rwa [← this]

theorem IsJdZero.isJd {d : ℕ∞} {A : Set ℕ} (h : IsJdZero d A) : IsJd d A :=
  fun k f T hk hT hf hP => h k f T hk hT hf fun P hP' => (hP P hP').2

theorem IsJd.anti {d e : ℕ∞} (hde : d ≤ e) {A : Set ℕ} (h : IsJd e A) : IsJd d A :=
  fun k f T hk hT hf hP => h k f T hk hT hf fun P hP' =>
    ⟨(hP P hP').1, (hP P hP').2.1, (hP P hP').2.2.trans hde⟩

theorem IsUd.anti {d e : ℕ∞} (hde : d ≤ e) {A : Set ℕ} (h : IsUd e A) : IsUd d A :=
  fun k T hk hT hP => h k T hk hT fun P hP' => ⟨(hP P hP').1, (hP P hP').2.trans hde⟩

theorem IsJdZero.isPPRichZero {A : Set ℕ} (h : IsJdZero ⊤ A) : IsPPRichZero A := by
  intro T hT hP
  obtain ⟨a, ha, H, hH, h1⟩ := h 1 (fun _ _ => 1) T one_pos hT (fun _ _ => one_pos)
    fun P hP' => ⟨hP P hP', le_top⟩
  exact ⟨a, _, ha, by simpa using hH, h1 0⟩

/-- A polynomial J-set is PP-rich. -/
theorem IsJd.isPPRich {A : Set ℕ} (h : IsJd ⊤ A) : IsPPRich A := by
  intro T hT hP
  obtain ⟨a, ha, H, hH, h1⟩ := h 1 (fun _ _ => 1) T one_pos hT (fun _ _ => one_pos)
    fun P hP' => ⟨(hP P hP').1, (hP P hP').2, le_top⟩
  exact ⟨a, _, ha, by simpa using hH, h1 0⟩

theorem IsPPRichZero.isPPRich {A : Set ℕ} (h : IsPPRichZero A) : IsPPRich A :=
  fun T hT hP => h T hT fun P hP' => (hP P hP').2

/-- Allowing integer coefficients gives the same family of PP-rich sets. -/
theorem IsPPRich.isPPRichInt {A : Set ℕ} (h : IsPPRich A) : IsPPRichInt A := by
  classical
  intro T hT hP
  obtain ⟨W, σ, -, hσ⟩ := exists_common_shift T (d := ⊤) le_top fun f hf => ⟨hP f hf, le_top⟩
  obtain ⟨a, x, ha, hx, h1⟩ := h (T.image σ) (hT.image _) (by
    intro P hP'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP'
    exact ⟨(hσ f hf).1.1, (hσ f hf).1.2.1⟩)
  refine ⟨a + W.eval x, x, by omega, hx, fun P hP' => ?_⟩
  refine ⟨_, h1 _ (Finset.mem_image_of_mem _ hP'), by omega, ?_⟩
  rw [Nat.cast_add, (hσ P hP').2 x]
  push_cast
  ring

theorem IsPPRichInt.isPPRichZero {A : Set ℕ} (h : IsPPRichInt A) : IsPPRichZero A := by
  classical
  intro T hT hP
  obtain ⟨a, x, ha, hx, h1⟩ := h (T.image (Polynomial.map (Nat.castRingHom ℤ))) (hT.image _) (by
    intro P hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP'
    have := cast_eval Q 0
    rw [hP Q hQ] at this
    simpa using this.symm)
  refine ⟨a, x, ha, hx, fun P hP' => ?_⟩
  obtain ⟨b, hb, -, h2⟩ := h1 _ (Finset.mem_image_of_mem _ hP')
  rw [← cast_eval] at h2
  have : b = a + P.eval x := by exact_mod_cast h2
  rwa [← this]

/-! ### Degree one -/

theorem eval_of_natDegree_le_one {S : Type*} [CommSemiring S] {P : S[X]} (h0 : P.eval 0 = 0)
    (h1 : P.natDegree ≤ 1) (x : S) : P.eval x = P.coeff 1 * x := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one,
    coeff_zero_eq_eval_zero, h0]
  simp

/-- A J-set passes the tests by polynomials of degree at most one, the zero polynomial included. -/
theorem isJdZero_one_of_isJSet {A : Set ℕ} (h : IsJSet A) : IsJdZero 1 A := by
  intro k f T _ _ _ hP
  obtain ⟨H, hH, a, ha, h1⟩ := h.exists_passes
    (fun (q : Fin k × T) t => 1 + q.2.1.coeff 1 * f q.1 t) fun _ _ => by omega
  refine ⟨a + H.card, by omega, H, hH, fun i P hP' => ?_⟩
  have h2 := h1 (i, ⟨P, hP'⟩)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [eval_of_natDegree_le_one (hP P hP').1 (by exact_mod_cast (hP P hP').2)]
  simpa [add_assoc] using h2

theorem IsJd.isJSet {d : ℕ∞} (hd : 1 ≤ d) {A : Set ℕ} (h : IsJd d A) : IsJSet A := by
  intro k f hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨{0}, Finset.singleton_nonempty 0, 1, one_pos, fun i => i.elim0⟩
  obtain ⟨a, ha, H, hH, h1⟩ := h k f {X} hk (Finset.singleton_nonempty _) hf (by
    intro P hP
    obtain rfl := Finset.mem_singleton.1 hP
    exact ⟨X_ne_zero, by simp, by simpa using hd⟩)
  exact ⟨H, hH, a, ha, fun i => by simpa using h1 i X (Finset.mem_singleton_self _)⟩

/-- `J(1)` is the ordinary J-set condition. -/
theorem isJd_one_iff (A : Set ℕ) : IsJd 1 A ↔ IsJSet A :=
  ⟨fun h => h.isJSet le_rfl, fun h => (isJdZero_one_of_isJSet h).isJd⟩

theorem IsUd.isCR {d : ℕ∞} (hd : 1 ≤ d) {A : Set ℕ} (h : IsUd d A) : IsCR A := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun f _ => ⟨{0}, by simp, Finset.singleton_nonempty 0, 1, one_pos,
      fun i => i.elim0⟩⟩
  obtain ⟨N, hN⟩ := h k {X} hk (Finset.singleton_nonempty _) (by
    intro P hP
    obtain rfl := Finset.mem_singleton.1 hP
    exact ⟨by simp, by simpa using hd⟩)
  refine ⟨N, fun f _ => ?_⟩
  obtain ⟨a, ha, H, hHN, hH, h1⟩ := hN fun i t => (f i t : ℤ)
  refine ⟨H, hHN, hH, a, ha, fun i => ?_⟩
  obtain ⟨b, hb, h2⟩ := h1 i X (Finset.mem_singleton_self _)
  rw [eval_X] at h2
  have : b = a + ∑ t ∈ H, f i t := by exact_mod_cast h2
  rwa [← this]

/-- `U(1)` is combinatorial richness. -/
theorem isUd_one_iff (A : Set ℕ) : IsUd 1 A ↔ IsCR A := by
  refine ⟨fun h => h.isCR le_rfl, fun h k T _ _ hP => ?_⟩
  obtain ⟨N, hN⟩ := h.exists_bound (Fin k × T)
  refine ⟨N, fun f => ?_⟩
  let s : ℕ → ℕ := fun t => 1 + ∑ q : Fin k × T, (q.2.1.coeff 1 * f q.1 t).natAbs
  have hs : ∀ q : Fin k × T, ∀ t, 0 < (s t : ℤ) + q.2.1.coeff 1 * f q.1 t := fun q t => by
    have : (q.2.1.coeff 1 * f q.1 t).natAbs ≤
        ∑ q : Fin k × T, (q.2.1.coeff 1 * f q.1 t).natAbs :=
      Finset.single_le_sum (f := fun q : Fin k × T => (q.2.1.coeff 1 * f q.1 t).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have h3 : s t = 1 + ∑ q : Fin k × T, (q.2.1.coeff 1 * f q.1 t).natAbs := rfl
    omega
  obtain ⟨H, hHN, hH, a, ha, h1⟩ := hN
    (fun q t => ((s t : ℤ) + q.2.1.coeff 1 * f q.1 t).toNat) fun q t => by
      have := hs q t
      omega
  refine ⟨a + ∑ t ∈ H, s t, by omega, H, hHN, hH, fun i P hP' => ⟨_, h1 (i, ⟨P, hP'⟩), ?_⟩⟩
  rw [eval_of_natDegree_le_one (hP P hP').1 (by exact_mod_cast (hP P hP').2), Nat.cast_add,
    Nat.cast_sum, Finset.sum_congr rfl fun t _ => Int.toNat_of_nonneg (hs (i, ⟨P, hP'⟩) t).le,
    Finset.sum_add_distrib, Finset.mul_sum]
  push_cast
  ring

/-! ### Sufficiency -/

/-- After a dilation of the variable a rational polynomial without constant term has integer
coefficients. -/
theorem exists_dilation {ι : Type*} [Finite ι] (p : ι → ℚ[X]) (h0 : ∀ i, (p i).eval 0 = 0) :
    ∃ c : ℕ, 0 < c ∧ ∃ q : ι → ℤ[X], ∀ i, (q i).map (Int.castRingHom ℚ) =
      (p i).comp (C (c : ℚ) * X) := by
  classical
  have := Fintype.ofFinite ι
  let c : ℕ := ∏ i, ∏ n ∈ (p i).support, ((p i).coeff n).den
  have hc : 0 < c := Finset.prod_pos fun i _ => Finset.prod_pos fun n _ => Rat.den_pos _
  refine ⟨c, hc, ?_⟩
  have h : ∀ i, (p i).comp (C (c : ℚ) * X) ∈ lifts (Int.castRingHom ℚ) := by
    intro i
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [comp_C_mul_X_coeff]
    rcases n with _ | n
    · exact ⟨0, by rw [coeff_zero_eq_eval_zero, h0 i]; simp⟩
    by_cases hn : n + 1 ∈ (p i).support
    · obtain ⟨m, hm⟩ : ((p i).coeff (n + 1)).den ∣ c :=
        (Finset.dvd_prod_of_mem (fun n => ((p i).coeff n).den) hn).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ n ∈ (p i).support, ((p i).coeff n).den)
            (Finset.mem_univ i))
      refine ⟨((p i).coeff (n + 1)).num * m * c ^ n, ?_⟩
      have h1 : (p i).coeff (n + 1) * (c : ℚ) = ((p i).coeff (n + 1)).num * m := by
        rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
      rw [pow_succ', ← mul_assoc, h1]
      simp
    · exact ⟨0, by rw [notMem_support_iff.1 hn]; simp⟩
  choose q hq using fun i => (mem_lifts _).1 (h i)
  exact ⟨q, hq⟩

/-- The integer form of a curve: a finite family of polynomials with nonnegative coefficients that
produces a solution at every positive argument. -/
theorem Curve.exists_family {s : ℕ} {R : MvPolynomial (Fin s) ℤ} {d : ℕ∞} (h : Curve R d) :
    ∃ T : Finset ℕ[X], T.Nonempty ∧ (∀ P ∈ T, P ≠ 0 ∧ P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d) ∧
      ∀ A : Set ℕ, ∀ a t : ℕ, 0 < t → (∀ P ∈ T, a + P.eval t ∈ A) → Solves R A := by
  classical
  obtain ⟨p, ⟨i₀, hi₀⟩, hp, hR⟩ := h
  obtain ⟨c, hc, q, hq⟩ := exists_dilation p fun i => (hp i).1
  have hqe : ∀ i, ∀ z : ℤ, (((q i).eval z : ℤ) : ℚ) = (p i).eval (c * z : ℚ) := by
    intro i z
    have := congrArg (eval (z : ℚ)) (hq i)
    rw [eval_intCast_map, eval_comp] at this
    simpa using this
  have hd : 1 ≤ d := by
    refine le_trans ?_ (hp i₀).2
    rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero]
    intro h
    rw [natDegree_eq_zero] at h
    obtain ⟨x, hx⟩ := h
    have := (hp i₀).1
    rw [← hx, eval_C] at this
    exact hi₀ (by rw [← hx, this, C_0])
  let n := (p i₀).natDegree
  let g : Fin s × ℕ → ℤ[X] := fun z => (q z.1).comp (C (z.2 : ℤ) * X)
  let S : Finset ℤ[X] := (Finset.univ ×ˢ Finset.Icc 1 (n + 1)).image g
  have hS : ∀ f ∈ S, f.eval 0 = 0 ∧ (f.natDegree : ℕ∞) ≤ d := by
    intro f hf
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hf
    constructor
    · have := hqe i 0
      simp only [Int.cast_zero, mul_zero, (hp i).1] at this
      simpa [g, eval_comp] using this
    · refine le_trans (Nat.cast_le.2 ?_) (hp i).2
      have h1 : (q i).natDegree ≤ (p i).natDegree := by
        rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective (q i), hq i]
        refine natDegree_comp_le.trans ?_
        simpa using Nat.mul_le_mul_left _ (natDegree_C_mul_le (c : ℚ) X)
      refine natDegree_comp_le.trans (le_trans ?_ h1)
      simpa using Nat.mul_le_mul_left _ (natDegree_C_mul_le (j : ℤ) X)
  obtain ⟨W, σ, hW, hσ⟩ := exists_common_shift S hd hS
  refine ⟨insert W (S.image σ), Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact hW
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP
      exact (hσ f hf).1
  intro A a t ht hA
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ Finset.Icc 1 (n + 1), (p i₀).eval ((c : ℚ) * (j * t)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hi₀ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((Finset.Icc 1 (n + 1)).image fun j : ℕ => (c : ℚ) * (j * t)) ?_ ?_)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hcon j hj
    · rw [Finset.card_image_of_injective _ fun x y hxy => ?_]
      · simp [n]
      have h1 : (c : ℚ) ≠ 0 := by positivity
      have h2 : (t : ℚ) ≠ 0 := by positivity
      simpa [h1, h2] using hxy
  have hmem : ∀ i, g (i, j) ∈ S := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, hj⟩)
  have hval : ∀ i, (((a + (σ (g (i, j))).eval t : ℕ) : ℤ)) - ((a + W.eval t : ℕ) : ℤ) =
      (q i).eval ((j * t : ℕ) : ℤ) := by
    intro i
    rw [Nat.cast_add, (hσ _ (hmem i)).2 t]
    simp only [g, eval_comp, eval_mul, eval_C, eval_X]
    push_cast
    ring
  refine ⟨_, hA W (Finset.mem_insert_self _ _), fun i => a + (σ (g (i, j))).eval t, fun i =>
    hA _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hmem i))), ⟨i₀, fun h => hj0 ?_⟩, ?_⟩
  · have h1 := hval i₀
    rw [show a + (σ (g (i₀, j))).eval t = a + W.eval t from h, sub_self] at h1
    have h2 := hqe i₀ ((j * t : ℕ) : ℤ)
    rw [← h1] at h2
    push_cast at h2
    exact h2.symm
  · simp only [Rel, hval]
    apply Int.cast_injective (α := ℚ)
    have h1 := congrArg (eval ((c : ℚ) * ((j * t : ℕ) : ℤ))) hR
    rw [eval_zero, MvPolynomial.aeval_def, ← coe_evalRingHom, MvPolynomial.hom_eval₂] at h1
    rw [Int.cast_zero, ← h1, ← eq_intCast (Int.castRingHom ℚ), MvPolynomial.eval,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      simp only [eq_intCast, hqe, coe_evalRingHom]

/-- Sufficiency for the condition `J(d)`. -/
theorem Curve.solves {s : ℕ} {R : MvPolynomial (Fin s) ℤ} {d : ℕ∞} (h : Curve R d) {A : Set ℕ}
    (hA : IsJd d A) : Solves R A := by
  obtain ⟨T, hT, hP, h1⟩ := h.exists_family
  obtain ⟨a, -, H, hH, h2⟩ := hA 1 (fun _ _ => 1) T one_pos hT (fun _ _ => one_pos) hP
  exact h1 A a _ (by simpa using hH) (h2 0)

/-- Sufficiency for PP-rich sets. -/
theorem Curve.solves_of_isPPRich {s : ℕ} {R : MvPolynomial (Fin s) ℤ} (h : Curve R ⊤) {A : Set ℕ}
    (hA : IsPPRich A) : Solves R A := by
  obtain ⟨T, hT, hP, h1⟩ := h.exists_family
  obtain ⟨a, x, -, hx, h2⟩ := hA T hT fun P hP' => ⟨(hP P hP').1, (hP P hP').2.1⟩
  exact h1 A a x hx h2

end UnavoidableEquationsJSets
