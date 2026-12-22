import Conjectures.YanPengDisjointUnions.Estimates

/-!
# Very unequal orders: the gain on the complement of a small set
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

theorem compl_sum {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (A : Finset V) :
    ∑ i ∈ Aᶜ, f i = ∑ i, f i - ∑ i ∈ A, f i := by
  rw [← sum_add_sum_compl A f]; ring

/-- Second-order bound for a negative power of `1 - y`. -/
theorem inv_pow_expand (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
    (1 / (1 - y)) ^ n ≤ 1 + n * y + c * y ^ 2 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun y _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨2 + 2 * n + 2 * c, by positivity, fun y h0 h1 => ?_⟩
    have h2 : 1 / (1 - y) ≤ 1 + y + 2 * y ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]
    have h3 : 0 ≤ 1 / (1 - y) := div_nonneg zero_le_one (by linarith)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ]
    calc _ ≤ (1 + n * y + c * y ^ 2) * (1 + y + 2 * y ^ 2) :=
          mul_le_mul (ih y h0 h1) h2 h3 (by positivity)
      _ = 1 + (n + 1) * y + y ^ 2 * (2 + n + c + (2 * n + c) * y + 2 * c * y ^ 2) := by ring
      _ ≤ 1 + (n + 1) * y + y ^ 2 * (2 + 2 * n + 2 * c) := by
          have e1 : (2 * n + c) * y ≤ (2 * n + c) * (1 / 2) := by gcongr
          have e2 : 2 * c * y ^ 2 ≤ 2 * c * (1 / 2) ^ 2 := by gcongr
          have e3 := mul_le_mul_of_nonneg_left (by linarith : 2 + n + c + (2 * n + c) * y +
            2 * c * y ^ 2 ≤ 2 + 2 * n + 2 * c) (sq_nonneg y)
          linarith
      _ = _ := by push_cast; ring

/-- Pairs of points of `A` in a common missing edge. -/
noncomputable def RR (r : ℕ) (N : ℝ) {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (E : Finset (Finset V)) (z : V → ℝ) : ℝ :=
  pol (E.sigma fun e => powersetCard 2 e) (fun x => x.2) (fun x => ell r N w x.1) z

theorem RR_ind {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (N : ℝ) (w : V → ℝ)
    (E : Finset (Finset V)) (A : Finset V) : RR r N w E (ind A) =
      ∑ e ∈ E, ell r N w e * ((e ∩ A).card.choose 2 : ℝ) := by
  unfold RR pol
  rw [sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  rw [← mul_sum]
  congr 1
  simp_rw [prod_ind]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← card_powersetCard]
  congr 1
  ext f
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

theorem sum_DD_subset {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (N : ℝ) (w : V → ℝ)
    (E : Finset (Finset V)) (A : Finset V) : ∑ i ∈ A, DD r N w E i =
      ∑ e ∈ E, ell r N w e * ((e ∩ A).card : ℝ) := by
  unfold DD coefAt
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext i; simp [and_comm]

theorem QQ_compl_le {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r) {N : ℝ}
    (hN : 0 < N) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (E : Finset (Finset V)) (A : Finset V) :
    QQ r N w E Aᶜ ≤ QQ r N w E univ - ∑ i ∈ A, DD r N w E i + RR r N w E (ind A) := by
  rw [sum_DD_subset, RR_ind]
  unfold QQ
  rw [pol_ind, pol_ind, filter_true_of_mem (fun e _ => subset_univ _), sum_filter,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have h0 := ell_nonneg hr hN hw e
  have key : (if id e ⊆ Aᶜ then (1 : ℝ) else 0) ≤
      1 - ((e ∩ A).card : ℝ) + ((e ∩ A).card.choose 2 : ℝ) := by
    by_cases h : e ⊆ Aᶜ
    · have : e ∩ A = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]; exact subset_compl_iff_disjoint_right.1 h
      simp [h, this]
    · have h1 : (e ∩ A).card ≠ 0 := by
        intro h2
        exact h (subset_compl_iff_disjoint_right.2
          (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h2)))
      simp only [id, h, ite_false]
      set k := (e ∩ A).card
      have h2 : k ≤ 1 + k.choose 2 := by
        obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hm, Nat.choose_succ_succ' m 1, Nat.choose_one_right]
        omega
      have h3 : (k : ℝ) ≤ 1 + (k.choose 2 : ℝ) := by exact_mod_cast h2
      linarith
  have := mul_le_mul_of_nonneg_left key h0
  split_ifs at this ⊢ <;> linarith

/-- As `dense_of_gain`, keeping the exact remainder. -/
theorem dense_of_gain' {r : ℕ} (hr : 3 ≤ r) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : ℝ) (w : V → ℝ) (E : Finset (Finset V))
      (X : Finset V) (u : ℝ), 0 < N → (∀ i, 0 ≤ w i) → 1 ≤ ss X w → 1 ≤ u →
      0 < ss X w / u * (ss X w - u) - c * |ss X w - u| * (1 / u + ss X w / u ^ 2) + MM X w
        + Ex r X w - (N / ss X w) ^ (r - 2) * QQ r N w E X → Dense r E X u := by
  obtain ⟨c, hc, h⟩ := density_lower hr
  have hC := CC_ge hr
  refine ⟨c, hc, ?_⟩
  intro V _ _ N w E X u hN h0 hs hu hpos
  have hs0 : 0 < ss X w := by linarith
  refine ⟨w, h0, hs0, ?_⟩
  set m := (r.factorial : ℝ) * ∑ e ∈ E.filter (fun e => e ⊆ X), ∏ i ∈ e, w i with hm
  have h1 := h X w u m hs hu
  have h2 : m / (CC r * ss X w ^ (r - 2)) = (N / ss X w) ^ (r - 2) * QQ r N w E X := by
    rw [QQ_eq, div_pow, ← hm]; field_simp
  rw [h2] at h1
  by_contra hcon
  push Not at hcon
  have h7 : ss X w ^ 2 * ((II r X w - m) / ss X w ^ r - Dp r (1 / u)) / CC r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- The gain on the complement of a small set (estimate (12) of the written proof). -/
theorem gain_compl {r : ℕ} (hr : 3 ≤ r) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) : ∃ c p₀ : ℝ, 0 ≤ c ∧ 0 < p₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V))
      (A : Finset V) (p : ℝ), Cfg r N P w E → Est c₀ r N P w E → (A.card : ℝ) = p * N →
      1 ≤ A.card → p ≤ p₀ →
      0 < ∑ i ∈ A, (1 - w i ^ 2) - RR r N w E (ind A) -
        c * (p ^ 2 * MM univ w + (∑ i ∈ A, (|mm w i| + |1 - w i|)) / N) →
      Dense r E Aᶜ ((1 - p) * N) := by
  obtain ⟨c1, hc1, hd⟩ := dense_of_gain' hr
  have hC := CC_ge hr
  set C := CC r
  have hC0 : 0 < C := by linarith
  obtain ⟨c2, hc2, -, hEx⟩ := Ex_bounds hC0.le hr
  obtain ⟨c3, hc3, hinv⟩ := inv_pow_expand (r - 2)
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub (by omega)]; simp
  set cM : ℝ := c2 * C * c₀ + c₀ * C + r * c₀ * C + 2 * c3 * C ^ 2 with hcM
  have hcM0 : 0 ≤ cM := by positivity
  refine ⟨cM + (c2 + c₀) + 6 * c1, 1 / (4 * C), by positivity, by positivity, ?_⟩
  intro V _ _ N P w E A p h hE hAp hA1 hp hpos
  set M := MM univ w with hM
  have hM0 : 0 < M := hE.M0
  have hMN : M ≤ N := by
    rw [← h.sum]
    refine sum_le_sum fun i _ => ?_
    unfold mm; nlinarith [mul_nonneg (h.w0 i) (h.w0 i)]
  have hN0 : 0 < N := by linarith
  have hA1' : (1 : ℝ) ≤ A.card := by exact_mod_cast hA1
  have hpN : 1 ≤ p * N := by linarith
  have hp0 : 0 < p := pos_of_mul_pos_left (by linarith) hN0.le
  have hiN : 1 / N ≤ p := by rw [div_le_iff₀ hN0]; exact hpN
  have hCp : C * p ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hp; linarith
  have hp4 : p ≤ 1 / 12 := by nlinarith
  have hN12 : 12 ≤ N := by nlinarith
  -- the removed mass
  set sA := ss A w with hsA
  have hsA0 : 0 ≤ sA := sum_nonneg fun i _ => h.w0 i
  have hsA1 : sA ≤ C * p * N := by
    calc sA ≤ ∑ _i ∈ A, C := sum_le_sum fun i _ => h.wW i
      _ = _ := by rw [sum_const, nsmul_eq_mul, hAp]; ring
  set y := sA / N with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ C * p := by rw [hy, div_le_iff₀ hN0]; exact hsA1
  have hy2 : y ≤ 1 / 4 := hy1.trans hCp
  have hsAy : sA = y * N := by rw [hy]; field_simp
  have hB : ss Aᶜ w = N - sA := by rw [← h.sum]; exact compl_sum w A
  have hBy : ss Aᶜ w = (1 - y) * N := by rw [hB, hsAy]; ring
  have hMB : MM Aᶜ w = M - MM A w := compl_sum (mm w) A
  set s := ss Aᶜ w with hs
  set u := (1 - p) * N with hu
  have hsN : s ≤ N := by rw [hB]; linarith
  have hs2 : N / 2 ≤ s := by rw [hBy]; nlinarith
  have hu2 : N / 2 ≤ u := by rw [hu]; nlinarith
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by linarith
  apply hd N w E Aᶜ u hN0 h.w0 (by rw [← hs]; linarith) (by linarith)
  rw [← hs]
  -- first term
  set T := ∑ i ∈ A, (1 - w i) with hT
  have hsu : s - u = T := by
    rw [hB, hu, hT, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hAp, hsA]; unfold ss; ring
  set TA := ∑ i ∈ A, |1 - w i| with hTA
  have hTA0 : 0 ≤ TA := sum_nonneg fun _ _ => abs_nonneg _
  have hTT : |T| ≤ TA := abs_sum_le_sum_abs _ _
  rw [hsu]
  have t1 : T ≤ s / u * T := by
    have : s / u * T = T + T ^ 2 / u := by rw [← hsu]; field_simp; ring
    rw [this]; have : 0 ≤ T ^ 2 / u := by positivity
    linarith
  have t2 : c1 * |T| * (1 / u + s / u ^ 2) ≤ 6 * c1 * (TA / N) := by
    have e1 : 1 / u ≤ 2 / N := by rw [div_le_div_iff₀ hu0 hN0]; linarith
    have e2 : s / u ^ 2 ≤ N * (2 / N) ^ 2 := by
      have : s / u ^ 2 = s * (1 / u) ^ 2 := by field_simp
      rw [this]; gcongr
    calc c1 * |T| * (1 / u + s / u ^ 2) ≤ c1 * TA * (2 / N + N * (2 / N) ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  -- the remainder
  set UA := UU A w with hUA
  have hUA0 : 0 ≤ UA := UU_nonneg _ _
  have hU0 : 0 ≤ UU univ w := UU_nonneg _ _
  have t3 : Ex r univ w - c2 * (UA / N) - c2 * C * c₀ * (p ^ 2 * M) ≤ Ex r Aᶜ w := by
    have e1 := hEx univ A w (fun i _ => h.w0 i) (fun i _ => h.wW i) (subset_univ A)
      (by rw [h.sum]; linarith) (by rw [h.sum, ← compl_eq_univ_sdiff]; exact hs2)
    rw [h.sum, ← compl_eq_univ_sdiff] at e1
    have e2 := (abs_le.1 e1).1
    have e3 : ss A w / N * (UU univ w / N) ≤ C * c₀ * (p ^ 2 * M) := by
      calc ss A w / N * (UU univ w / N) = y * (UU univ w * (1 / N)) := by rw [hy]; ring
        _ ≤ (C * p) * ((c₀ * M) * p) := by
            gcongr
            exact hE.U
        _ = _ := by ring
    have e4 := mul_le_mul_of_nonneg_left e3 hc2
    rw [mul_add] at e2; linarith
  -- the missing weight
  set Q := QQ r N w E univ with hQ
  have hQ0 : 0 ≤ Q := QQ_nonneg hr hN0 h.w0 E univ
  set SD := ∑ i ∈ A, DD r N w E i with hSD
  set R := RR r N w E (ind A) with hR
  set G := GG r N P with hG
  have hG0 : 0 ≤ G := hE.g0
  have t4 : (N / s) ^ (r - 2) * QQ r N w E Aᶜ ≤
      Q - SD + R + (r - 2) * y * Q + 2 * c3 * C ^ 2 * (p ^ 2 * M) := by
    have e1 : N / s = 1 / (1 - y) := by
      have : 1 - y ≠ 0 := by linarith
      rw [hBy]; field_simp
    have e2 := hinv y hy0 (by linarith)
    rw [hr2] at e2
    have hQB0 := QQ_nonneg hr hN0 h.w0 E Aᶜ
    have hQB1 : QQ r N w E Aᶜ ≤ Q := QQ_mono hr hN0 h.w0 E (subset_univ _)
    have hQB2 := QQ_compl_le hr hN0 h.w0 E A
    have e3 : 0 ≤ (r - 2) * y + c3 * y ^ 2 := by
      have : (0 : ℝ) ≤ r - 2 := by linarith
      positivity
    have e4 : c3 * y ^ 2 * Q ≤ c3 * (C * p) ^ 2 * (2 * M) := by gcongr; exact hE.q
    rw [e1]
    calc _ ≤ (1 + (r - 2) * y + c3 * y ^ 2) * QQ r N w E Aᶜ := by gcongr
      _ = QQ r N w E Aᶜ + ((r - 2) * y + c3 * y ^ 2) * QQ r N w E Aᶜ := by ring
      _ ≤ (Q - SD + R) + ((r - 2) * y + c3 * y ^ 2) * Q := by gcongr
      _ = Q - SD + R + (r - 2) * y * Q + c3 * y ^ 2 * Q := by ring
      _ ≤ _ := by linarith
  have hyM : y * M / N ≤ C * (p ^ 2 * M) := by
    calc y * M / N = y * M * (1 / N) := by ring
      _ ≤ (C * p) * M * p := by gcongr
      _ = _ := by ring
  have t5 : 2 * MM A w + y * ((r - 2) * M - r * G) - c₀ * (UA / N) - c₀ * C * (p ^ 2 * M) ≤ SD := by
    have e1 : ∑ i ∈ A, (2 * mm w i + w i / N * ((r - 2) * M - r * G) -
        c₀ * (|mm w i| / N + w i * M / N ^ 2)) ≤ SD := sum_le_sum fun i _ => hE.d2 i
    have e2 : ∑ i ∈ A, (2 * mm w i + w i / N * ((r - 2) * M - r * G) -
        c₀ * (|mm w i| / N + w i * M / N ^ 2)) =
        2 * MM A w + y * ((r - 2) * M - r * G) - c₀ * (UA / N + y * M / N) := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_add_distrib,
        ← sum_div, ← sum_div, ← sum_div, ← sum_mul, hy]
      have : ∑ i ∈ A, w i * M / N ^ 2 = sA * M / N ^ 2 := by rw [← sum_div, ← sum_mul]; rfl
      rw [hsA, hUA]
      unfold MM UU ss
      field_simp
    rw [e2] at e1
    have := mul_le_mul_of_nonneg_left hyM (by linarith : 0 ≤ c₀)
    linarith
  have t6 : (r - 2) * y * Ex r univ w ≤ r * c₀ * C * (p ^ 2 * M) := by
    have e1 := (abs_le.1 hE.ex).2
    have e2 : 0 ≤ (r - 2) * y := mul_nonneg (by linarith) hy0
    have e0 : 0 ≤ c₀ * M / N := by positivity
    calc _ ≤ (r - 2) * y * (c₀ * M / N) := by gcongr
      _ ≤ r * y * (c₀ * M / N) := by gcongr; linarith
      _ = r * c₀ * (y * M / N) := by ring
      _ ≤ r * c₀ * (C * (p ^ 2 * M)) := by gcongr
      _ = _ := by ring
  have hQe : Q = M + Ex r univ w - G := by have := hE.g; linarith
  have hG2 : 0 ≤ G * (1 - 2 * y) := mul_nonneg hG0 (by linarith)
  have hTm : ∑ i ∈ A, (1 - w i ^ 2) = T + MM A w := by
    rw [hT]; unfold MM mm; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hsplit : (∑ i ∈ A, (|mm w i| + |1 - w i|)) / N = UA / N + TA / N := by
    rw [sum_add_distrib, add_div]; rfl
  rw [hTm, hsplit] at hpos
  have p1 : 0 ≤ p ^ 2 * M := by positivity
  have p2 : 0 ≤ UA / N := by positivity
  have p3 : 0 ≤ TA / N := by positivity
  have hfin : cM * (p ^ 2 * M) + (c2 + c₀) * (UA / N) + 6 * c1 * (TA / N) ≤
      (cM + (c2 + c₀) + 6 * c1) * (p ^ 2 * M + (UA / N + TA / N)) := by
    have q1 : 0 ≤ (c2 + c₀) + 6 * c1 := by positivity
    have q2 : 0 ≤ cM + 6 * c1 := by positivity
    have q3 : 0 ≤ cM + (c2 + c₀) := by positivity
    have := mul_nonneg q1 p1
    have := mul_nonneg q2 p2
    have := mul_nonneg q3 p3
    linarith
  have hcMe : cM * (p ^ 2 * M) = c2 * C * c₀ * (p ^ 2 * M) + c₀ * C * (p ^ 2 * M) +
      r * c₀ * C * (p ^ 2 * M) + 2 * c3 * C ^ 2 * (p ^ 2 * M) := by rw [hcM]; ring
  have hQy : (r - 2) * y * Q = (r - 2) * y * M + (r - 2) * y * Ex r univ w - (r - 2) * y * G := by
    rw [hQe]; ring
  have hyG : y * ((r - 2) * M - r * G) = (r - 2) * y * M - r * y * G := by ring
  have hGe : G * (1 - 2 * y) = G - r * y * G + (r - 2) * y * G := by ring
  rw [hQy] at t4
  rw [hyG] at t5
  rw [hGe] at hG2
  rw [hMB]
  linarith

end YanPengDisjointUnions
