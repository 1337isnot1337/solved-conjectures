import Conjectures.BerndtssonZeros.Coord

/-!
# The dyadic shells of the counterexample
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)}

/-- Every block meets a bounded number of dyadic shells, and the blocks move out. -/
lemma dyadic {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) : ∃ H : ℕ, 1 ≤ H ∧ ∀ R : ℕ → ℕ,
    (∀ j, 1 ≤ α * R j) → (∀ j, 2 ^ H * R j ≤ R (j + 1)) → ∃ k₀ : ℕ → ℕ,
      (∀ j, (2:ℝ) ^ k₀ j ≤ α * R j) ∧ (∀ j, k₀ j + H ≤ k₀ (j + 1)) ∧
      ∀ j y, α * R j ≤ y → y ≤ β * R j →
        ∃ k ∈ Finset.Ico (k₀ j) (k₀ j + H), 2 ^ k ≤ y ∧ y < 2 ^ (k + 1) := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt (2 * β / α) one_lt_two
  have hH1 : 1 ≤ H := by
    by_contra h
    have : H = 0 := by omega
    rw [this, pow_zero, div_lt_one hα] at hH; linarith
  refine ⟨H, hH1, fun R h1 h2 => ?_⟩
  have ex := fun j => exists_nat_pow_near (h1 j) (one_lt_two (α := ℝ))
  choose k₀ a b using ex
  refine ⟨k₀, a, fun j => ?_, fun j y hy1 hy2 => ?_⟩
  · have c1 : (2:ℝ) ^ H * R j ≤ R (j + 1) := by exact_mod_cast h2 j
    have c2 : (2:ℝ) ^ (k₀ j + H) < 2 ^ (k₀ (j + 1) + 1) := by
      refine lt_of_le_of_lt ?_ (b (j + 1))
      rw [pow_add]
      calc _ ≤ α * R j * 2 ^ H := by gcongr; exact a j
        _ = α * (2 ^ H * R j) := by ring
        _ ≤ _ := by gcongr
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 c2
    omega
  · obtain ⟨k, c1, c2⟩ := exists_nat_pow_near ((h1 j).trans hy1) (one_lt_two (α := ℝ))
    refine ⟨k, ?_, c1, c2⟩
    have d1 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (((a j).trans hy1).trans_lt c2)
    have d2 : (2:ℝ) ^ k < 2 ^ (k₀ j + H) := by
      rw [div_lt_iff₀ hα] at hH
      have hb := b j
      have hR : 0 < (R j : ℝ) := by
        by_contra h'; have := h1 j; nlinarith
      rw [pow_succ] at hb
      rw [pow_add]
      calc (2:ℝ) ^ k ≤ β * R j := c1.trans hy2
        _ = (2 * β) * R j / 2 := by ring
        _ ≤ (2 ^ H * α) * R j / 2 := by gcongr
        _ = (α * R j) / 2 * 2 ^ H := by ring
        _ < 2 ^ k₀ j * 2 ^ H := by gcongr; linarith
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 d2
    rw [Finset.mem_Ico]; omega

lemma strictMono_of_ico {k₀ k : ℕ → ℕ} {H : ℕ} (h : ∀ j, k₀ j + H ≤ k₀ (j + 1))
    (hk : ∀ j, k j ∈ Finset.Ico (k₀ j) (k₀ j + H)) : StrictMono k := strictMono_nat_of_lt_succ fun j => by
  have a := Finset.mem_Ico.1 (hk j); have b := Finset.mem_Ico.1 (hk (j + 1)); have := h j; omega

lemma doubling_iter {t : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r) (H : ℕ)
    {r : ℝ} (hr : 1 ≤ r) : t (2 ^ H * r) ≤ D ^ H * t r := by
  induction H with
  | zero => simp
  | succ H ih =>
    have h1 : 1 ≤ 2 ^ H * r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr
    have := h _ h1
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact this.trans (by gcongr)

/-- **The counterexample, with the lower bounds for the shells.** -/
theorem counterexample {A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {r C : ℝ} {i₀ i₁ : Fin n}
    (h : Geo K K' A r C) (hK : IsOpenConvexCone K) (hK' : WellInside K' K) (hn : 0 < n)
    (h01 : i₀ ≠ i₁) {κ : ℕ → ℝ} (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => κ j ^ 2) :
    ∃ q : Par, 6 * q.η ≤ r ∧
      (∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs (FF q A i₀ i₁)) (Tube K) μ →
        ∃ c > 0, ∃ k : ℕ → ℕ, StrictMono k ∧
          ∀ᶠ j in atTop, ENNReal.ofReal (c * κ j) ≤ shell μ K' t (k j)) ∧
      ∃ E ⊆ K', E ⊆ K ∧ (∀ a ∈ E, FF q A i₀ i₁ (cpx a 0) = 0) ∧
        (∀ a ∈ E, ∀ i, i ≠ i₁ → ∃ m : ℤ, A a i = m) ∧ (∀ a ∈ E, ∀ i, 4 ≤ A a i) ∧
        (∀ a ∈ E, ∀ b ∈ E, a ≠ b → 1 ≤ euc (A a - A b)) ∧
        (∀ k : ℕ, {a ∈ E | 2 ^ k ≤ euc a ∧ euc a < 2 ^ (k + 1)}.Finite) ∧
        ∃ c > 0, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, c * κ j ≤ shellCount E (k j) / 2 ^ (k j * n) := by
  classical
  have hr0 := h.r_pos; have hr1 := h.r_le
  have hC : 0 < C := one_pos.trans_le h.C_ge
  have hpi := Real.pi_pos
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set η := min (1 / 4) (r / 6) with hηd
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hηr : 6 * η ≤ r := by have := min_le_right (1 / 4) (r / 6); linarith
  set s2 := ∑' j, κ j ^ 2 with hs2
  have hs20 : 0 ≤ s2 := tsum_nonneg fun _ => sq_nonneg _
  set l := η / (1 + √s2) with hl
  have hl0 : 0 < l := by positivity
  have hκl : ∀ j, l * κ j ≤ η := fun j => by
    have h1 : κ j ≤ √s2 := Real.le_sqrt_of_sq_le (hs.le_tsum j fun _ _ => sq_nonneg _)
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr; linarith
  set α := 1 / (2 * C) with hα
  set β := 2 * C * √n with hβ
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one (by positivity)]; linarith [h.C_ge]
  have hαβ : α ≤ β := hα1.trans (by
    rw [hβ]; refine one_le_mul_of_one_le_of_one_le ?_ hsn1; linarith [h.C_ge])
  obtain ⟨H, hH1, hdy⟩ := dyadic hα0 hαβ
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_par hη hη1 (fun j => mul_pos hl0 (hκ j)) hκl
    (by simpa only [mul_pow] using hs.mul_left (l ^ 2)) (4 * 2 ^ H) (fun _ => 1 / α)
  have hR1 : ∀ j, 1 ≤ α * q.R j := fun j => by
    have := hq3 j; rw [div_le_iff₀ hα0] at this; linarith
  have h2H : 0 < 2 ^ H := by positivity
  obtain ⟨k₀, hk1, hk2, hk3⟩ := hdy q.R hR1 fun j => by
    refine le_trans ?_ (hq4 j); rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hR4 : ∀ j, 4 * q.R j ≤ q.R (j + 1) := fun j => by
    refine le_trans ?_ (hq4 j); gcongr; exact Nat.le_mul_of_pos_right _ h2H
  have hqr : 6 * q.η ≤ r := by rw [hq1]; exact hηr
  have hκq : ∀ j, q.κ j = l * κ j := fun j => by rw [hq2]
  have pw : ∀ j, ∀ k ∈ Finset.Ico (k₀ j) (k₀ j + H), (2:ℝ) ^ k ≤ 2 ^ H * (α * q.R j) ∧
      (2:ℝ) ^ (k + 1) ≤ 2 ^ H * (α * q.R j) := fun j k hk => by
    have h1 := Finset.mem_Ico.1 hk
    have h2 : (2:ℝ) ^ (k₀ j + H) ≤ 2 ^ H * (α * q.R j) := by
      rw [pow_add, mul_comm]; gcongr; exact hk1 j
    exact ⟨(pow_le_pow_right₀ one_le_two (by omega)).trans h2,
      (pow_le_pow_right₀ one_le_two (by omega)).trans h2⟩
  have hHR : (0:ℝ) < H := by exact_mod_cast hH1
  refine ⟨q, hqr, fun t ht μ hμ => ?_, ?_⟩
  · obtain ⟨c, hc, hmass⟩ := h.mass hK hn h01 (i₀ := i₀) (i₁ := i₁) η hη hηr
    obtain ⟨D₀, hD₀⟩ := ht.doubling
    set D := max D₀ 1 with hD
    have hD1 : 0 < D := lt_max_of_lt_right one_pos
    have hdb : ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r := fun r hr => (hD₀ r hr).trans (by
      have := ht.pos r hr; gcongr; exact le_max_left _ _)
    set c' := c * l / ((2 ^ H * α) ^ n * (D ^ H) ^ (n - 1)) / H with hc'
    have hc'0 : 0 < c' := by positivity
    have small : ∀ᶠ j in atTop, t (α * q.R j) ≤ r / 2 * q.R j := by
      have t1 : Tendsto (fun j => α * (q.R j : ℝ)) atTop atTop := by
        have mono : StrictMono q.R := strictMono_nat_of_lt_succ fun j => by
          have := hR4 j
          have : 0 < q.R j := by exact_mod_cast q.R_pos j
          omega
        exact (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).const_mul_atTop hα0
      filter_upwards [(ht.tendsto.comp t1).eventually (gt_mem_nhds (half_pos hr0))] with j hj
      have hj' : t (α * q.R j) / (α * q.R j) < r / 2 := hj
      rw [div_lt_iff₀ (by linarith [hR1 j])] at hj'
      refine hj'.le.trans ?_
      gcongr
      exact mul_le_of_le_one_left (q.R_pos j).le hα1
    have key : ∀ j, t (α * q.R j) ≤ r / 2 * q.R j → ∃ k ∈ Finset.Ico (k₀ j) (k₀ j + H),
        ENNReal.ofReal (c' * κ j) ≤ shell μ K' t k := by
      intro j hj
      have hR := q.R_pos j
      have ha1 := hR1 j
      set ε := t (α * q.R j) with hε
      have hε0 : 0 < ε := ht.pos _ ha1
      set T := 2 ^ H * (α * q.R j) with hT
      have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ha1
      have htT : t T ≤ D ^ H * ε := doubling_iter hD1.le hdb H ha1
      have htT0 := ht.pos _ hT1
      have m1 := hmass q hq1 μ hμ j ε hε0 hj
      set w := (T ^ n * t T ^ (n - 1))⁻¹ with hw
      have hw0 : 0 < w := by positivity
      have m2 : μ {z | reV z ∈ K' ∧ q.R j / (2 * C) ≤ euc (reV z) ∧ euc (reV z) ≤ 2 * C * √n * q.R j ∧
          euc (imV z) < ε} ≤ ∑ k ∈ Finset.Ico (k₀ j) (k₀ j + H), μ (shellSet K' t k) := by
        refine (measure_mono fun z hz => ?_).trans (measure_biUnion_finset_le _ _)
        obtain ⟨z1, z2, z3, z4⟩ := hz
        have z2' : α * q.R j ≤ euc (reV z) := by rw [hα, one_div_mul_eq_div]; exact z2
        obtain ⟨k, hk, y1, y2⟩ := hk3 j _ z2' z3
        exact mem_iUnion₂.2 ⟨k, hk, z1, y1, y2, z4.trans_le (ht.mono ha1 (ha1.trans z2') z2')⟩
      have m3 : ∀ k ∈ Finset.Ico (k₀ j) (k₀ j + H),
          ENNReal.ofReal w * μ (shellSet K' t k) ≤ shell μ K' t k := fun k hk => by
        refine le_trans ?_ (shell_lower hK'.isOpen ht.pos ht.mono μ k)
        have p1 : (1:ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
        have p2 := (pw j k hk).2
        have p3 := ht.pos _ p1
        have p4 := ht.mono p1 hT1 p2
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [hw]
        exact inv_anti₀ (by positivity) (by gcongr)
      have total : ENNReal.ofReal (H * (c' * κ j)) ≤
          ∑ k ∈ Finset.Ico (k₀ j) (k₀ j + H), shell μ K' t k := by
        calc _ ≤ ENNReal.ofReal (w * (c * q.κ j * q.R j ^ n * ε ^ (n - 1))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hκj := hκ j
              have w1 : ((2 ^ H * α) ^ n * q.R j ^ n * ((D ^ H) ^ (n - 1) * ε ^ (n - 1)))⁻¹ ≤ w := by
                have e : 2 ^ H * α * q.R j = T := by rw [hT, mul_assoc]
                rw [hw, ← mul_pow, ← mul_pow, e]
                exact inv_anti₀ (by positivity) (by gcongr)
              refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right w1 (by
                rw [hκq]; positivity))
              rw [hc', hκq]; field_simp
          _ = ENNReal.ofReal w * ENNReal.ofReal (c * q.κ j * q.R j ^ n * ε ^ (n - 1)) :=
              ENNReal.ofReal_mul hw0.le
          _ ≤ ENNReal.ofReal w * ∑ k ∈ Finset.Ico (k₀ j) (k₀ j + H), μ (shellSet K' t k) := by
              gcongr; exact m1.trans m2
          _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum m3
      by_contra! hcon
      have hne : (Finset.Ico (k₀ j) (k₀ j + H)).Nonempty := ⟨k₀ j, by simp; omega⟩
      have := ENNReal.sum_lt_sum_of_nonempty hne hcon
      rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hHR.le] at this
      exact absurd total (not_le.2 this)
    choose! k hkI hkle using key
    refine ⟨c', hc'0, fun j => if t (α * q.R j) ≤ r / 2 * q.R j then k j else k₀ j,
      strictMono_of_ico hk2 fun j => ?_, ?_⟩
    · split_ifs with h'
      · exact hkI j h'
      · rw [Finset.mem_Ico]; omega
    · filter_upwards [small] with j hj
      rw [ite_eq_left hj]; exact hkle j hj
  · obtain ⟨S, hS, hcard, hsep⟩ := h.points hn h01 q hqr hR4
    set E : Set (Fin n → ℝ) := ⋃ j, (S j : Set (Fin n → ℝ)) with hE
    have hmem : ∀ a ∈ E, ∃ j, a ∈ S j := fun a ha => by simpa [hE] using ha
    have hsub : ∀ j, ∀ a ∈ S j, a ∈ E := fun j a ha => mem_iUnion.2 ⟨j, ha⟩
    have hfin : ∀ k : ℕ, {a ∈ E | 2 ^ k ≤ euc a ∧ euc a < 2 ^ (k + 1)}.Finite := fun k => by
      refine ((Finset.range (k + 1)).biUnion S).finite_toSet.subset fun a ha => ?_
      obtain ⟨j, hj⟩ := hmem a ha.1
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨j, ?_, hj⟩
      have a1 := (hS j a hj).2.2.2.2.2.1
      have a2 : α * q.R j ≤ euc a := by rw [hα, one_div_mul_eq_div]; exact a1
      have a3 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1
        (((hk1 j).trans a2).trans_lt ha.2.2)
      have a4 : j ≤ k₀ j := (strictMono_of_ico hk2 (k := k₀) fun j => by
        rw [Finset.mem_Ico]; omega).le_apply
      rw [Finset.mem_range]; omega
    set c' := q.η ^ n / (4 * Real.pi) * l / (2 ^ H * α) ^ n / H with hc'
    have hqη := q.η_pos
    have hc'0 : 0 < c' := by positivity
    have key : ∀ j, ∃ k ∈ Finset.Ico (k₀ j) (k₀ j + H),
        c' * κ j ≤ shellCount E k / 2 ^ (k * n) := by
      intro j
      have hR := q.R_pos j
      have hκj := hκ j
      have cov : S j ⊆ (Finset.Ico (k₀ j) (k₀ j + H)).biUnion fun k => (hfin k).toFinset := by
        intro a ha
        obtain ⟨-, -, -, -, -, a1, a2⟩ := hS j a ha
        have a3 : α * q.R j ≤ euc a := by rw [hα, one_div_mul_eq_div]; exact a1
        obtain ⟨k, hk, y1, y2⟩ := hk3 j _ a3 a2
        exact Finset.mem_biUnion.2 ⟨k, hk, (hfin k).mem_toFinset.2 ⟨hsub j a ha, y1, y2⟩⟩
      have c1 : ((S j).card : ℝ) ≤ ∑ k ∈ Finset.Ico (k₀ j) (k₀ j + H), (shellCount E k : ℝ) := by
        have := (Finset.card_le_card cov).trans Finset.card_biUnion_le
        simp only [shellCount, Set.ncard_eq_toFinset_card _ (hfin _)]
        exact_mod_cast this
      by_contra! hcon
      have hne : (Finset.Ico (k₀ j) (k₀ j + H)).Nonempty := ⟨k₀ j, by simp; omega⟩
      have hT0 : 0 < 2 ^ H * (α * q.R j) := by have := hR1 j; positivity
      have c2 : ∀ k ∈ Finset.Ico (k₀ j) (k₀ j + H),
          (shellCount E k : ℝ) < c' * κ j * (2 ^ H * (α * q.R j)) ^ n := fun k hk => by
        have := hcon k hk
        rw [div_lt_iff₀ (by positivity), pow_mul] at this
        refine this.trans_le ?_
        gcongr
        exact (pw j k hk).1
      have c3 := Finset.sum_lt_sum_of_nonempty hne c2
      rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul] at c3
      have c4 := hcard j
      have c5 : H * (c' * κ j * (2 ^ H * (α * q.R j)) ^ n) =
          q.η ^ n / (4 * Real.pi) * q.κ j * q.R j ^ n := by
        rw [hc', hκq, ← mul_assoc (2 ^ H : ℝ), mul_pow (2 ^ H * α)]
        field_simp
      linarith
    choose k hkI hkle using key
    refine ⟨E, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      fun a ha b hb hab => ?_,
      hfin, c', hc'0, k, strictMono_of_ico hk2 hkI, hkle⟩
    · obtain ⟨j, hj⟩ := hmem a ha; exact (hS j a hj).1
    · obtain ⟨j, hj⟩ := hmem a ha; exact (hS j a hj).2.1
    · obtain ⟨j, hj⟩ := hmem a ha; exact (hS j a hj).2.2.1
    · obtain ⟨j, hj⟩ := hmem a ha; exact (hS j a hj).2.2.2.1
    · obtain ⟨j, hj⟩ := hmem a ha; exact (hS j a hj).2.2.2.2.1
    · obtain ⟨j, hj⟩ := hmem a ha; obtain ⟨k, hk⟩ := hmem b hb
      exact hsep j k a hj b hk hab

end BerndtssonZeros
