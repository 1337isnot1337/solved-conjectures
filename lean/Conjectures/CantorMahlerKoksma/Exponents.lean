import Conjectures.CantorMahlerKoksma.Heights

/-!
# From finiteness statements to the exponents

The four exponents are computed from finiteness and infinitude statements about primitive irreducible
polynomials and real algebraic numbers in each exact degree. For `w_n` the passage from irreducible
polynomials to all polynomials uses multiplicativity of the Mahler measure.
-/

namespace CantorMahlerKoksma

open Polynomial Set

noncomputable section

/-- Only finitely many irreducible polynomials of degree `k` have `|P(ξ)| ≤ H(P)^(-w)`, for each
`w > W`. -/
def PolyUpper (k : ℕ) (W ξ : ℝ) : Prop :=
  ∀ w, W < w → {P : ℤ[X] | Irreducible P ∧ P.natDegree = k ∧
    |aeval ξ P| ≤ (height P : ℝ) ^ (-w)}.Finite

/-- Infinitely many irreducible polynomials of degree `k` have `|P(ξ)| ≤ H(P)^(-w)`, for each
`w < W`. -/
def PolyLower (k : ℕ) (W ξ : ℝ) : Prop :=
  ∀ w, w < W → {P : ℤ[X] | Irreducible P ∧ P.natDegree = k ∧
    |aeval ξ P| ≤ (height P : ℝ) ^ (-w)}.Infinite

/-- Only finitely many real algebraic numbers of degree `k` have `|ξ - α| ≤ H(α)^(-v-1)`, for each
`v > V`. -/
def RootUpper (k : ℕ) (V ξ : ℝ) : Prop :=
  ∀ v, V < v → {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α = k ∧
    |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)}.Finite

/-- Infinitely many real algebraic numbers of degree `k` have `|ξ - α| ≤ H(α)^(-v-1)`, for each
`v < V`. -/
def RootLower (k : ℕ) (V ξ : ℝ) : Prop :=
  ∀ v, v < V → {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α = k ∧
    |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)}.Infinite

theorem iSup_coe_eq {S : Set ℝ} {V : ℝ} (h1 : ∀ v, V < v → v ∉ S) (h2 : ∀ v, v < V → v ∈ S) :
    (⨆ v ∈ S, (v : EReal)) = V := by
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    by_contra h
    exact h1 v (by exact_mod_cast not_le.1 h) hv
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
    have hz' : z < V := by exact_mod_cast hz
    exact le_iSup₂ (f := fun (v : ℝ) (_ : v ∈ S) => (v : EReal)) z (h2 z hz')

theorem aeval_ne_zero {ξ : ℝ} (hξ : Transcendental ℚ ξ) {P : ℤ[X]} (hP : P ≠ 0) :
    aeval ξ P ≠ 0 := by
  intro h
  refine hξ ⟨P.map (Int.castRingHom ℚ), ?_, by rwa [aeval_mapQ]⟩
  exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hP

theorem sub_ne_zero_of_alg {ξ α : ℝ} (hξ : Transcendental ℚ ξ) (hα : IsAlgebraic ℚ α) :
    ξ - α ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; exact hξ (h ▸ hα)

theorem eExp_eq {k : ℕ} (hk : k ≠ 0) {W ξ : ℝ} (hξ : Transcendental ℚ ξ) (h1 : PolyUpper k W ξ)
    (h2 : PolyLower k W ξ) : eExp k ξ = W := by
  have key : ∀ w : ℝ, {P : ℤ[X] | P.IsPrimitive ∧ Irreducible P ∧ P.natDegree = k ∧
      0 < |aeval ξ P| ∧ |aeval ξ P| ≤ (height P : ℝ) ^ (-w)} =
      {P : ℤ[X] | Irreducible P ∧ P.natDegree = k ∧ |aeval ξ P| ≤ (height P : ℝ) ^ (-w)} := by
    intro w; ext P
    constructor
    · rintro ⟨-, a, b, -, c⟩; exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a.isPrimitive (b ▸ hk), a, b, abs_pos.2 (aeval_ne_zero hξ a.ne_zero), c⟩
  refine iSup_coe_eq (fun w hw => ?_) fun w hw => ?_
  · rw [mem_ofPred_eq, key, not_infinite]; exact h1 w hw
  · rw [mem_ofPred_eq, key]; exact h2 w hw

theorem eStar_eq {k : ℕ} {V ξ : ℝ} (hξ : Transcendental ℚ ξ) (h1 : RootUpper k V ξ)
    (h2 : RootLower k V ξ) : eStar k ξ = V := by
  have key : ∀ v : ℝ, {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α = k ∧ 0 < |ξ - α| ∧
      |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)} = {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α = k ∧
      |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)} := by
    intro v; ext α
    constructor
    · rintro ⟨a, b, -, c⟩; exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, abs_pos.2 (sub_ne_zero_of_alg hξ a), c⟩
  refine iSup_coe_eq (fun w hw => ?_) fun w hw => ?_
  · rw [mem_ofPred_eq, key, not_infinite]; exact h1 w hw
  · rw [mem_ofPred_eq, key]; exact h2 w hw

/-- The largest of finitely many real numbers, for the nonempty index range `1, …, n`. -/
theorem exists_max {n : ℕ} (hn : 1 ≤ n) (V : ℕ → ℝ) :
    ∃ k ∈ Finset.Icc 1 n, ∀ i ∈ Finset.Icc 1 n, V i ≤ V k :=
  Finset.exists_max_image _ V ⟨1, by simp [hn]⟩

theorem biSup_eq_of_max {n k : ℕ} {V : ℕ → ℝ} (hk : k ∈ Finset.Icc 1 n)
    (h : ∀ i ∈ Finset.Icc 1 n, V i ≤ V k) :
    (⨆ i ∈ Finset.Icc 1 n, (V i : EReal)) = V k :=
  le_antisymm (iSup₂_le fun i hi => by exact_mod_cast h i hi)
    (le_iSup₂ (f := fun i (_ : i ∈ Finset.Icc 1 n) => (V i : EReal)) k hk)

theorem wStar_eq {n : ℕ} (hn : 1 ≤ n) {V : ℕ → ℝ} {ξ : ℝ} (hξ : Transcendental ℚ ξ)
    (h1 : ∀ k ∈ Finset.Icc 1 n, RootUpper k (V k) ξ)
    (h2 : ∀ k ∈ Finset.Icc 1 n, RootLower k (V k) ξ) :
    wStar n ξ = ⨆ i ∈ Finset.Icc 1 n, (V i : EReal) := by
  obtain ⟨k, hk, hmax⟩ := exists_max hn V
  rw [biSup_eq_of_max hk hmax]
  refine iSup_coe_eq (fun w hw => ?_) fun w hw => ?_
  · rw [mem_ofPred_eq, not_infinite]
    refine ((Finset.Icc 1 n).finite_toSet.biUnion fun i hi =>
      h1 i hi w ((hmax i hi).trans_lt hw)).subset ?_
    rintro α ⟨a, b, -, c⟩
    exact mem_biUnion (x := algDegree α)
      (by simpa using ⟨algDegree_pos a, b⟩) ⟨a, rfl, c⟩
  · refine (h2 k hk w hw).mono ?_
    rintro α ⟨a, b, c⟩
    exact ⟨a, b.trans_le (Finset.mem_Icc.1 hk).2, abs_pos.2 (sub_ne_zero_of_alg hξ a), c⟩

/-- A lower bound for every nonzero polynomial of degree at most `n`, from the irreducible ones. -/
theorem all_poly_lower {n : ℕ} {W ξ : ℝ} (hW : 0 ≤ W)
    (h : ∀ k ∈ Finset.Icc 1 n, ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], Irreducible P → P.natDegree = k →
      c * mm P ^ (-W) ≤ |aeval ξ P|) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n → c * mm P ^ (-W) ≤ |aeval ξ P| := by
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ P : ℤ[X], Irreducible P →
      P.natDegree ∈ Finset.Icc 1 n → c * mm P ^ (-W) ≤ |aeval ξ P| := by
    choose! f hf0 hf using h
    have : ∀ s ⊆ Finset.Icc 1 n, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ k ∈ s, c ≤ f k := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨1, one_pos, le_rfl, by simp⟩
      | insert a s _ ih =>
        intro hs
        obtain ⟨c, h0, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hs)
        have ha := hf0 a (hs (Finset.mem_insert_self _ _))
        refine ⟨min c (f a), lt_min h0 ha, (min_le_left _ _).trans h1, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 k hk)
    obtain ⟨c, h0, h1, h2⟩ := this _ subset_rfl
    refine ⟨c, h0, h1, fun P hP hd => (mul_le_mul_of_nonneg_right (h2 _ hd) ?_).trans
      (hf _ hd P hP rfl)⟩
    exact Real.rpow_nonneg (zero_le_one.trans (one_le_mm hP.ne_zero)) _
  have main : ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n →
      c ^ P.natDegree * mm P ^ (-W) ≤ |aeval ξ P| := by
    intro P
    induction P using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ u hu =>
      intro h0 _
      have h1 := one_le_mm h0
      obtain ⟨r, hr, rfl⟩ := isUnit_iff.1 hu
      have h2 : mm (C r) ^ (-W) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      rcases Int.isUnit_iff.1 hr with rfl | rfl <;> simpa using h2
    | h₃ a p ha hp ih =>
      intro _ hd
      have hp0 := hp.ne_zero
      rw [natDegree_mul hp0 ha] at hd ⊢
      have ih' := ih ha (by omega)
      have hmp := one_le_mm hp0
      have hma := one_le_mm ha
      have hfac : c ^ p.natDegree * mm p ^ (-W) ≤ |aeval ξ p| := by
        by_cases h0 : p.natDegree = 0
        · rw [h0, pow_zero, one_mul]
          refine (Real.rpow_le_one_of_one_le_of_nonpos hmp (by linarith)).trans ?_
          rw [eq_C_of_natDegree_eq_zero h0] at hp0 ⊢
          have : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [h, C_0])
          rw [aeval_C]
          simp only [algebraMap_int_eq, eq_intCast]
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs this
        · refine le_trans ?_ (hc p hp.irreducible (by simp; omega))
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
          exact pow_le_of_le_one hc0.le hc1 h0
      rw [map_mul, abs_mul, mm_mul, Real.mul_rpow (by linarith) (by linarith), pow_add]
      calc _ = (c ^ p.natDegree * mm p ^ (-W)) * (c ^ a.natDegree * mm a ^ (-W)) := by ring
        _ ≤ _ := mul_le_mul hfac ih' (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by linarith) _)) (abs_nonneg _)
  refine ⟨c ^ n, by positivity, fun P hP hd => (mul_le_mul_of_nonneg_right ?_ ?_).trans
    (main P hP hd)⟩
  · exact pow_le_pow_of_le_one hc0.le hc1 hd
  · exact Real.rpow_nonneg (zero_le_one.trans (one_le_mm hP)) _

theorem wExp_eq {n : ℕ} (hn : 1 ≤ n) {W : ℕ → ℝ} {ξ : ℝ} (hξ : Transcendental ℚ ξ)
    (h0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ W k)
    (h1 : ∀ k ∈ Finset.Icc 1 n, PolyUpper k (W k) ξ)
    (h2 : ∀ k ∈ Finset.Icc 1 n, PolyLower k (W k) ξ) :
    wExp n ξ = ⨆ i ∈ Finset.Icc 1 n, (W i : EReal) := by
  obtain ⟨k, hk, hmax⟩ := exists_max hn W
  rw [biSup_eq_of_max hk hmax]
  refine iSup_coe_eq (fun w hw => ?_) fun w hw => ?_
  swap
  · refine (h2 k hk w hw).mono ?_
    rintro P ⟨a, b, c⟩
    exact ⟨b.trans_le (Finset.mem_Icc.1 hk).2, abs_pos.2 (aeval_ne_zero hξ a.ne_zero), c⟩
  rw [mem_ofPred_eq, not_infinite]
  obtain ⟨w', hw1, hw2⟩ := exists_between hw
  have hw0 : 0 ≤ w' := (h0 k hk).trans hw1.le
  have hirr : ∀ i ∈ Finset.Icc 1 n, ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], Irreducible P →
      P.natDegree = i → c * mm P ^ (-w') ≤ |aeval ξ P| := by
    intro i hi
    have hfin := h1 i hi w' ((hmax i hi).trans_lt hw1)
    -- a constant for the exceptions
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ P ∈ {P : ℤ[X] | Irreducible P ∧ P.natDegree = i ∧
        |aeval ξ P| ≤ (height P : ℝ) ^ (-w')}, c ≤ |aeval ξ P| := by
      rcases Set.eq_empty_or_nonempty {P : ℤ[X] | Irreducible P ∧ P.natDegree = i ∧
        |aeval ξ P| ≤ (height P : ℝ) ^ (-w')} with he | hne
      · exact ⟨1, one_pos, by rw [he]; simp⟩
      · obtain ⟨P, hP, hm⟩ := Set.exists_min_image _ (fun P : ℤ[X] => |aeval ξ P|) hfin hne
        exact ⟨_, abs_pos.2 (aeval_ne_zero hξ hP.1.ne_zero), hm⟩
    refine ⟨min c ((2 ^ i) ^ (-w')), lt_min hc0 (by positivity), fun P hP hd => ?_⟩
    have hm := one_le_mm hP.ne_zero
    by_cases hb : |aeval ξ P| ≤ (height P : ℝ) ^ (-w')
    · have h3 := hc P ⟨hP, hd, hb⟩
      have h4 : mm P ^ (-w') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith)
      have h5 : 0 ≤ mm P ^ (-w') := Real.rpow_nonneg (by linarith) _
      calc _ ≤ c * 1 := mul_le_mul (min_le_left _ _) h4 h5 hc0.le
        _ ≤ _ := by linarith
    · refine le_trans ?_ (not_le.1 hb).le
      have h5 := height_le_mm P
      rw [hd] at h5
      have h6 := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_height hP.ne_zero)) h5
        (by linarith : -w' ≤ 0)
      rw [Real.mul_rpow (by positivity) (by linarith)] at h6
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (by linarith) _)).trans h6
  obtain ⟨c, hc0, hc⟩ := all_poly_lower hw0 hirr
  set c' : ℝ := c * (n + 1 : ℝ) ^ (-w') with hc'
  have hc'0 : 0 < c' := by positivity
  refine finite_of_height_le (n := n) (B := (c'⁻¹) ^ ((w - w')⁻¹)) ?_
  rintro P ⟨hd, hpos, hle⟩
  refine ⟨hd, ?_⟩
  have hP : P ≠ 0 := by rintro rfl; simp at hpos
  have hH := one_le_height hP
  have hm := one_le_mm hP
  have h3 : mm P ≤ (n + 1) * height P := (mm_le P).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  have h4 := Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by linarith : -w' ≤ 0)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h4
  have h5 : c' * (height P : ℝ) ^ (-w') ≤ (height P : ℝ) ^ (-w) := by
    calc _ = c * ((n + 1 : ℝ) ^ (-w') * (height P : ℝ) ^ (-w')) := by rw [hc']; ring
      _ ≤ c * mm P ^ (-w') := by gcongr
      _ ≤ _ := (hc P hP hd).trans hle
  have hH0 : (0 : ℝ) < height P := by linarith
  have h6 : (height P : ℝ) ^ (w - w') ≤ c'⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hc'0]
    rw [← Real.rpow_neg hH0.le, show -(w - w') = -w + w' by ring, Real.rpow_add hH0]
    have : c' = c' * (height P : ℝ) ^ (-w') * (height P : ℝ) ^ w' := by
      rw [mul_assoc, ← Real.rpow_add hH0]; simp
    rw [this]
    gcongr
  rw [Real.le_rpow_inv_iff_of_pos hH0.le (by positivity) (by linarith)]
  exact h6

end

end CantorMahlerKoksma
