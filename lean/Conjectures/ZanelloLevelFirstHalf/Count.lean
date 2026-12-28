import Conjectures.ZanelloLevelFirstHalf.CommonFactor
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Counting the elements outside the common factor

The elements of `J_i` that are not multiples of the common factor `p` of degree `s` come from the
extra generators. Their number modulo multiples of `p` is at most half of
`N_i - 2 N_(i-s) + N_(i-2s)`, where `N_a` is the number of monomials of degree `a` in three
variables.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol)

variable {K : Type*} [Field K]

/-- The dimension of the forms of degree `a` in three variables. -/
theorem two_mul_finrank_pol (a : ℕ) :
    2 * finrank K (Pol (Fin 3) K a) = (a + 1) * (a + 2) := by
  rw [ZanelloLevelInterval.finrank_pol, Fintype.card_fin, Nat.multichoose_eq,
    show 3 + a - 1 = a + 2 by omega, Nat.choose_symm_add (a := a) (b := 2), Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, mul_comm]
  rfl

/-- A weighted sum of positive integers with bounded total. -/
theorem weighted_sum_le (w : ℕ → ℕ) (M T : ℕ) (h1 : ∀ k ≤ M, 1 ≤ w k)
    (h2 : ∑ k ∈ Finset.range (M + 1), w k ≤ T) :
    2 * ∑ k ∈ Finset.range M, (M - k) * w k + M * (M + 1) ≤ 2 * (M * T) := by
  have h3 : ∑ k ∈ Finset.range (M + 1), (M - k) * w k =
      ∑ k ∈ Finset.range M, (M - k) * w k := by
    rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, add_zero]
  have h4 : ∑ k ∈ Finset.range (M + 1), (M - k) * w k + ∑ k ∈ Finset.range (M + 1), k * w k =
      M * ∑ k ∈ Finset.range (M + 1), w k := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have h5 : ∑ k ∈ Finset.range (M + 1), k ≤ ∑ k ∈ Finset.range (M + 1), k * w k :=
    Finset.sum_le_sum fun k hk =>
      Nat.le_mul_of_pos_right k (h1 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have h6 := Finset.sum_range_id_mul_two (M + 1)
  rw [Nat.add_sub_cancel] at h6
  have h7 := Nat.mul_le_mul_left M h2
  rw [← h3]
  nlinarith

/-- The final inequality of the count. -/
theorem count_arith {i s M g : ℕ} (hsi : s ≤ i) (hM : M + 2 ≤ s) (hMi : M + s ≤ i + 1)
    (hg : 2 * g + M * (M + 1) ≤ 2 * (M * (s - 1))) :
    2 * (2 * g) + 2 * ((i - s + 1) * (i - s + 2)) ≤
      (i + 1) * (i + 2) + if 2 * s ≤ i then (i - 2 * s + 1) * (i - 2 * s + 2) else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsi
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_sub_cancel_left]
  rw [show M + 2 + u - 1 = M + 1 + u by omega] at hg
  split_ifs with h
  · obtain ⟨v, rfl⟩ : ∃ v, r = M + 2 + u + v := ⟨r - (M + 2 + u), by omega⟩
    rw [show M + 2 + u + (M + 2 + u + v) - 2 * (M + 2 + u) = v by omega]
    nlinarith
  · obtain ⟨v, hv⟩ : ∃ v, r + 1 = M + v := ⟨r + 1 - M, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, u + 2 = v + w := ⟨u + 2 - v, by omega⟩
    zify at hg hv hw ⊢
    have h1 : (r : ℤ) = M + v - 1 := by omega
    have h2 : (u : ℤ) = v + w - 2 := by omega
    rw [h2] at hg
    rw [h1, h2]
    have h3 : (0 : ℤ) ≤ v * w := by positivity
    nlinarith [sq_nonneg (v : ℤ), sq_nonneg (w : ℤ)]

theorem finite_yz_pow (m : ℕ) : FiniteDimensional K ↥(yz K ^ m) :=
  Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 (finite_yz (K := K))).pow m)

/-- The powers of the span of `y` and `z`. -/
theorem finrank_yz_pow_le (m : ℕ) : finrank K ↥(yz K ^ m) ≤ m + 1 := by
  have h : yz K ^ m ≤ span K (Set.range fun j : Fin (m + 1) =>
      (X 1 : MvPolynomial (Fin 3) K) ^ (j : ℕ) * X 2 ^ (m - j)) := by
    induction m with
    | zero =>
      rw [pow_zero, one_eq_span, span_le]
      rintro _ rfl
      exact subset_span ⟨0, by simp⟩
    | succ m ih =>
      rw [pow_succ', yz_mul]
      refine sup_le ?_ ?_
      · refine (map_mono ih).trans ?_
        rw [map_span, span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        refine subset_span ⟨j.succ, ?_⟩
        simp only [Fin.val_succ, LinearMap.mulLeft_apply, Nat.add_sub_add_right]
        ring
      · refine (map_mono ih).trans ?_
        rw [map_span, span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        refine subset_span ⟨j.castSucc, ?_⟩
        have := j.2
        simp only [Fin.val_castSucc, LinearMap.mulLeft_apply]
        rw [show m + 1 - (j : ℕ) = m - j + 1 by omega]
        ring
  have : FiniteDimensional K (span K (Set.range fun j : Fin (m + 1) =>
      (X 1 : MvPolynomial (Fin 3) K) ^ (j : ℕ) * X 2 ^ (m - j))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact (finrank_mono h).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))

theorem finrank_mul_le (P U : Submodule K (MvPolynomial (Fin 3) K)) [FiniteDimensional K P]
    [FiniteDimensional K U] : finrank K ↥(P * U) ≤ finrank K P * finrank K U := by
  let f : TensorProduct K P U →ₗ[K] MvPolynomial (Fin 3) K := Submodule.mulMap P U
  have h : LinearMap.range f = P * U := Submodule.mulMap_range P U
  rw [← h, ← finrank_tensorProduct]
  exact LinearMap.finrank_range_le f

theorem finrank_finset_sup_le {ι V : Type*} [AddCommGroup V] [Module K V] (s : Finset ι)
    (f : ι → Submodule K V) (hf : ∀ j ∈ s, FiniteDimensional K (f j)) :
    FiniteDimensional K ↥(s.sup f) ∧ finrank K ↥(s.sup f) ≤ ∑ j ∈ s, finrank K (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, finrank_bot]
    exact ⟨inferInstance, Nat.zero_le _⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := hf a (Finset.mem_insert_self a s)
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact ⟨inferInstance, (finrank_add_le_finrank_add_finrank _ _).trans (by omega)⟩

/-- The multiples of `p` as a subspace. -/
noncomputable def multiples (p : MvPolynomial (Fin 3) K) :
    Submodule K (MvPolynomial (Fin 3) K) := (Ideal.span {p}).restrictScalars K

theorem mem_multiples {p f : MvPolynomial (Fin 3) K} : f ∈ multiples p ↔ p ∣ f :=
  Ideal.mem_span_singleton

namespace Setting

variable {J : Ideal (MvPolynomial (Fin 3) K)} {i d : ℕ} {q : MvPolynomial (Fin 3) K}

/-- The last degree without extra generators. -/
theorem exists_last (h : Setting J i d q) : ∃ a ≤ i + 1,
    (a + 1 = d ∨ d ≤ a ∧ diff J (a - 1) = diff J a) ∧
      ∀ b, a < b → b ≤ i + 1 → diff J b + 1 ≤ diff J (b - 1) := by
  classical
  have hd := h.pos
  have hdi := h.le
  let P : ℕ → Prop := fun a => a + 1 = d ∨ d ≤ a ∧ diff J (a - 1) = diff J a
  have h0 : P (d - 1) := Or.inl (by omega)
  refine ⟨Nat.findGreatest P (i + 1), Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := P) (by omega : d - 1 ≤ i + 1) h0, fun b hb hbi => ?_⟩
  have h1 := Nat.findGreatest_is_greatest hb hbi
  have h2 : d - 1 ≤ Nat.findGreatest P (i + 1) := Nat.le_findGreatest (by omega) h0
  obtain ⟨G, -, -, hG⟩ := h.exists_extra (b := b) (by omega) hbi
  have h3 : diff J (b - 1) ≠ diff J b := fun h3 => h1 (Or.inr ⟨by omega, h3⟩)
  omega

/-- **Lemma 1 in special coordinates.** The piece `J_i` is contained in the sum of the multiples of
a form `p` and a space `H` whose dimension is small. -/
theorem exists_factor_count (h : Setting J i d q) :
    ∃ (p : MvPolynomial (Fin 3) K) (s : ℕ) (H : Submodule K (MvPolynomial (Fin 3) K)),
      1 ≤ s ∧ s ≤ i ∧ p ≠ 0 ∧ p ∈ Pol (Fin 3) K s ∧ FiniteDimensional K H ∧
      piece J i ≤ multiples p ⊔ H ∧
      2 * (2 * finrank K H) + 2 * ((i - s + 1) * (i - s + 2)) ≤
        (i + 1) * (i + 2) + if 2 * s ≤ i then (i - 2 * s + 1) * (i - 2 * s + 2) else 0 := by
  have hd := h.pos
  have hdi := h.le
  obtain ⟨a, hai, ha, hlast⟩ := h.exists_last
  obtain ⟨p, hp, hpq, hpJ, hps⟩ := h.exists_common_factor hai ha
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := h.eval
    rw [map_zero] at this
    exact zero_ne_one this
  obtain ⟨hqm, hqd⟩ := toPoly_monic h.mem.1 h.eval
  set s := (toPoly p).natDegree
  have hsd : s ≤ d := by
    rw [← hqd]
    exact hp.natDegree_le_of_dvd hqm.ne_zero (dvd_iff_toPoly.1 hpq)
  obtain ⟨c, hc⟩ := exists_mem_pol_of_dvd h.mem.1 hq0 hpq
  have hpS := mem_pol_natDegree hc hp
  have hp0 : p ≠ 0 := fun h0 => hq0 (zero_dvd_iff.1 (h0 ▸ hpq))
  -- the first differences decrease after degree `a`
  have hdec : ∀ n, a + n ≤ i + 1 → diff J (a + n) + n ≤ diff J a := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := hlast (a + (n + 1)) (by omega) hn
      rw [show a + (n + 1) - 1 = a + n by omega] at h1
      have h2 := ih (by omega)
      push_cast
      omega
  have hgrow := h.growth
  have hs1 : 1 ≤ s := by
    have := hdec (i + 1 - a) (by omega)
    rw [show a + (i + 1 - a) = i + 1 by omega] at this
    omega
  refine ⟨p, s, ?_⟩
  by_cases hia : i < a
  · refine ⟨⊥, hs1, hsd.trans hdi, hp0, hpS, inferInstance, ?_, ?_⟩
    · rw [sup_bot_eq]
      intro f hf
      obtain rfl : a = i + 1 := by omega
      exact mem_multiples.2 (dvd_of_dvd_piece hp 1 i hpJ f hf)
    · rw [finrank_bot]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (hsd.trans hdi)
      rw [Nat.add_sub_cancel_left]
      split_ifs with h1
      · obtain ⟨v, rfl⟩ : ∃ v, r = s + v := ⟨r - s, by omega⟩
        rw [show s + (s + v) - 2 * s = v by omega]
        nlinarith
      · nlinarith
  -- the extra generators after degree `a`
  have hG : ∀ k, ∃ G : Submodule K (MvPolynomial (Fin 3) K), a + 1 + k ≤ i + 1 →
      FiniteDimensional K G ∧ piece J (a + k + 1) =
        yz K * piece J (a + k) ⊔ K ∙ (X 0 ^ (a + k + 1 - d) * q) ⊔ G ∧
      (finrank K G : ℤ) = diff J (a + k) - diff J (a + k + 1) := by
    intro k
    by_cases hk : a + 1 + k ≤ i + 1
    · obtain ⟨G, h1, h2, h3⟩ := h.exists_extra (b := a + k + 1) (by omega) (by omega)
      exact ⟨G, fun _ => ⟨finiteDimensional_of_le h1, h2, h3⟩⟩
    · exact ⟨⊥, fun h1 => absurd h1 hk⟩
  choose G hG using hG
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hia)
  let T : ℕ → Submodule K (MvPolynomial (Fin 3) K) := fun n =>
    (Finset.range n).sup fun k => yz K ^ (n - 1 - k) * G k
  have hT : ∀ n ≤ M, piece J (a + n) ≤ multiples p ⊔ T n := by
    intro n
    induction n with
    | zero =>
      intro _ f hf
      exact mem_sup_left (mem_multiples.2 (hpJ f hf))
    | succ n ih =>
      intro hn
      obtain ⟨-, h1, -⟩ := hG n (by omega)
      rw [← add_assoc, h1]
      have h2 : T (n + 1) = ((Finset.range n).sup fun k => yz K ^ (n - k) * G k) ⊔ G n := by
        simp only [T]
        rw [Finset.range_add_one, Finset.sup_insert, sup_comm, Nat.add_sub_cancel, Nat.sub_self,
          pow_zero, one_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · refine (mul_le_mul_right (ih (by omega)) _).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
        · rw [mul_le]
          intro u _ v hv
          exact mem_multiples.2 ((mem_multiples.1 hv).mul_left u)
        · rw [h2]
          refine le_sup_of_le_left ?_
          rw [mul_comm, ← Submodule.le_div_iff_mul_le, Finset.sup_le_iff]
          intro k hk
          rw [Submodule.le_div_iff_mul_le]
          refine le_trans (le_of_eq ?_)
            (Finset.le_sup (f := fun k => yz K ^ (n - k) * G k) hk)
          have h3 := Finset.mem_range.1 hk
          rw [mul_right_comm, ← pow_succ]
          congr 2
          omega
      · rw [span_singleton_le_iff_mem]
        exact mem_sup_left (mem_multiples.2 (hpq.mul_left _))
      · rw [h2]
        exact le_sup_of_le_right le_sup_right
  have hfin : ∀ k ∈ Finset.range M, FiniteDimensional K ↥(yz K ^ (M - 1 - k) * G k) := by
    intro k hk
    have := (hG k (by have := Finset.mem_range.1 hk; omega)).1
    have := finite_yz_pow (K := K) (M - 1 - k)
    exact finite_mul _ _
  obtain ⟨hT1, hT2⟩ := finrank_finset_sup_le _ _ hfin
  refine ⟨T M, hs1, hsd.trans hdi, hp0, hpS, hT1, hT M le_rfl, ?_⟩
  have hsum : ∀ n ≤ M + 1,
      ((∑ k ∈ Finset.range n, finrank K (G k) : ℕ) : ℤ) = diff J a - diff J (a + n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := (hG n (by omega)).2.2
      have h2 := ih (by omega)
      rw [Finset.sum_range_succ, ← add_assoc]
      push_cast at h2 ⊢
      omega
  have h1 := hsum (M + 1) le_rfl
  rw [← add_assoc] at h1
  have h2 := hdec (M + 1) (by omega)
  rw [← add_assoc] at h2
  push_cast at h2
  have h3 := weighted_sum_le (fun k => finrank K (G k)) M (s - 1) (fun k hk => by
    have h4 := (hG k (by omega)).2.2
    have h5 := hlast (a + k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h5
    omega) (by omega)
  refine count_arith (hsd.trans hdi) (by omega) (by omega) (le_trans ?_ h3)
  refine Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (hT2.trans (Finset.sum_le_sum fun k hk => ?_))) _
  have h4 := Finset.mem_range.1 hk
  have h5 := (hG k (by omega)).1
  have h6 := finite_yz_pow (K := K) (M - 1 - k)
  refine (finrank_mul_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_yz_pow_le _).trans ?_))
  omega

end Setting

end ZanelloLevelFirstHalf
