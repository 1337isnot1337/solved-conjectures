import Conjectures.AckelsbergRichterStability.Shift

/-!
# The choice of a common length

This file assembles the energy decrement and the lemma on separated lengths into `shift_choice`,
the statement (1) of `COMPARISON.md`.
-/

namespace AckelsbergRichterStability

open Finset

theorem badBlocks_subset (f : Fin 2 → ℕ → ℂ) (P : Fin 2 → ℕ → ℕ → ℂ) (τ : ℝ) (M R t : ℕ) :
    badBlocks f P τ M R t ⊆ range (M * R) := by
  classical exact filter_subset _ _

/-- The mass of the residuals on the bad fine blocks. -/
theorem residual_mass {f : Fin 2 → ℕ → ℂ} {P : Fin 2 → ℕ → ℕ → ℂ} {τ s : ℝ} {M R t : ℕ}
    (hR : 0 < R) (ht : 0 < t) (hs : 0 < s) :
    ∑ x ∈ range (M * (R * t)), (if x / t ∈ badBlocks f P τ M R t then
        ∑ i, ‖f i x - P i (x / (R * t)) x‖ else 0)
      ≤ s / 2 * ∑ i, ∑ b ∈ range M, ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t),
          ‖f i x - P i b x‖ ^ 2 + #(badBlocks f P τ M R t) * t / s := by
  set Bd := badBlocks f P τ M R t
  have h1 : ∀ x ∈ range (M * (R * t)), (if x / t ∈ Bd then
        ∑ i, ‖f i x - P i (x / (R * t)) x‖ else 0)
      ≤ s / 2 * ∑ i, ‖f i x - P i (x / (R * t)) x‖ ^ 2 + (if x / t ∈ Bd then 1 / s else 0) := by
    intro x _
    split_ifs
    · rw [mul_sum]
      simp only [Fin.sum_univ_two]
      have key : ∀ y : ℝ, y ≤ s / 2 * y ^ 2 + 1 / (2 * s) := by
        intro y
        have : 0 ≤ (s * y - 1) ^ 2 / (2 * s) := by positivity
        have e : (s * y - 1) ^ 2 / (2 * s) = s / 2 * y ^ 2 + 1 / (2 * s) - y := by
          field_simp; ring
        linarith
      have h1 := key ‖f 0 x - P 0 (x / (R * t)) x‖
      have h2 := key ‖f 1 x - P 1 (x / (R * t)) x‖
      have h3 : 1 / s = 1 / (2 * s) + 1 / (2 * s) := by field_simp; norm_num
      rw [h3]; linarith
    · have : 0 ≤ ∑ i, ‖f i x - P i (x / (R * t)) x‖ ^ 2 := sum_nonneg fun _ _ => by positivity
      positivity
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  have hT : 0 < R * t := Nat.mul_pos hR ht
  refine add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)) (le_of_eq ?_)
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_range_blocks]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_Ico_block]
    refine sum_congr rfl fun j hj => ?_
    have : (b * (R * t) + j) / (R * t) = b := by
      rw [mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
    rw [this]
  · rw [← mul_assoc, sum_range_blocks]
    have : ∀ v ∈ range (M * R), ∑ i ∈ range t, (if (v * t + i) / t ∈ Bd then 1 / s else 0)
        = if v ∈ Bd then (t : ℝ) / s else 0 := by
      intro v _
      have : ∀ i ∈ range t, (if (v * t + i) / t ∈ Bd then 1 / s else 0)
          = if v ∈ Bd then 1 / s else 0 := by
        intro i hi
        rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt (mem_range.1 hi), add_zero]
      rw [sum_congr rfl this]
      split_ifs <;> simp [div_eq_mul_inv]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : (range (M * R)).filter (· ∈ Bd) = Bd := by
      rw [filter_mem_eq_inter]; exact inter_eq_right.2 (badBlocks_subset ..)
    rw [h3]; ring

set_option maxHeartbeats 1000000 in
/-- The conclusion for one level of the decrement. -/
theorem stage {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {D p J₀ R₀ H₀ : ℕ} (hp : 0 < p)
    (hR0 : 1 ≤ R₀)
    (hrec : ∀ (ω : Fin 2 × Fin p → ℂ), (∀ j, ‖ω j‖ = 1) → ∀ (F : ℕ → ℕ),
      (∀ k, H₀ ≤ F k) → (∀ i j, i < j → R₀ * F i ≤ F j) → ∀ (S : Finset ℕ),
      (∀ k ∈ S, ¬ ∃ Q, D ∣ Q ∧ F k ≤ Q ∧ (Q : ℝ) ≤ (1 + η) * F k ∧
        ∀ j, ‖ω j ^ Q - 1‖ ≤ η / (8 * p)) → #S ≤ J₀)
    {c₀ J R t M N : ℕ} (ht0 : 0 < t) (ht : H₀ ≤ t) (hc1 : 1 ≤ c₀) (hc : 32 * (1 + p) ≤ η * c₀)
    (hJ0 : 0 < J) (hJ : 16 * J₀ ≤ η * J) (hR : 48 * (c₀ * R₀ ^ J : ℕ) ≤ η * R)
    (hN : N ≤ M * (R * t)) (hX : M * (R * t) ≤ 2 * N) (hT : R * t ≤ N)
    {f : Fin 2 → ℕ → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1)
    {P : Fin 2 → ℕ → ℕ → ℂ} (hP : ∀ i b, IsExpo p (P i b))
    (hEn : ∑ i, ∑ b ∈ range M, ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t),
      ‖f i x - P i b x‖ ^ 2 ≤ 4 * (M * (R * t) : ℕ))
    (hBd : #(badBlocks f P (η / 16) M R t) * (t : ℝ)
      ≤ (η ^ 2 / 1600) * (η ^ 2 / 800) * (M * (R * t) : ℕ)) :
    ∃ H, t ≤ H ∧ H ≤ R * t ∧ ∃ bad : Finset ℕ, (#bad : ℝ) ≤ η * N ∧
      ∀ n ∈ Icc 1 N, n ∉ bad → H ≤ n ∧ ∃ Q, D ∣ Q ∧ H ≤ Q ∧ (Q : ℝ) ≤ (1 + η) * H ∧
        ∀ i, ∀ z : ℂ, ‖z‖ = 1 →
          ‖∑ u ∈ range H, (f i (n - H + u + Q) - f i (n - H + u)) * z ^ u‖ ≤ η * H := by
  classical
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hRpos : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at hR
      have h1 : 0 < c₀ * R₀ ^ J := by positivity
      have h2 : (0 : ℝ) < (c₀ * R₀ ^ J : ℕ) := by exact_mod_cast h1
      push_cast at hR h2
      linarith
    · exact h
  set Bd := badBlocks f P (η / 16) M R t
  set Tot : ℝ := ((M * (R * t) : ℕ) : ℝ)
  set r : Fin 2 → ℕ → ℂ := fun i x => f i x - P i (x / (R * t)) x
  set g : ℕ → ℝ := fun x => if x / t ∈ Bd then ∑ i, ‖r i x‖ else 0
  have hg : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact sum_nonneg fun _ _ => norm_nonneg _
    · exact le_rfl
  have hmass : ∑ x ∈ range (M * (R * t)), g x ≤ η ^ 2 / 400 * Tot := by
    refine (residual_mass hRpos ht0 (s := η ^ 2 / 1600) (by positivity)).trans ?_
    have h1 : η ^ 2 / 1600 / 2 * ∑ i, ∑ b ∈ range M,
        ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t), ‖f i x - P i b x‖ ^ 2
        ≤ η ^ 2 / 1600 / 2 * (4 * Tot) := by gcongr
    have h2 : #(badBlocks f P (η / 16) M R t) * (t : ℝ) / (η ^ 2 / 1600) ≤ η ^ 2 / 800 * Tot := by
      rw [div_le_iff₀ (by positivity)]
      refine hBd.trans (le_of_eq ?_)
      ring
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  have hg0 : ∀ x, M * (R * t) ≤ x → g x = 0 := by
    intro x hx
    simp only [g]
    rw [ite_eq_right_iff]
    intro h
    have h1 := mem_range.1 (mem_filter.1 h).1
    rw [Nat.div_lt_iff_lt_mul ht0] at h1
    rw [← mul_assoc] at hx
    omega
  have hr1 : ∀ i x, ‖r i x‖ ≤ 1 + p := fun i x =>
    (norm_sub_le _ _).trans (add_le_add (hf i x) ((hP i _).norm_le x))
  -- choose the exponentials
  choose c z hc' hz hPz using hP
  set F : ℕ → ℕ := fun k => c₀ * R₀ ^ k * t
  have hF1 : ∀ k, t ≤ F k := fun k => by
    have : 1 ≤ c₀ * R₀ ^ k := Nat.mul_pos hc1 (pow_pos hR0 k)
    exact Nat.le_mul_of_pos_left _ this
  have hF2 : ∀ i j, i < j → R₀ * F i ≤ F j := by
    intro i j hij
    have : R₀ ^ (i + 1) ≤ R₀ ^ j := Nat.pow_le_pow_right hR0 hij
    calc R₀ * F i = c₀ * R₀ ^ (i + 1) * t := by simp only [F]; ring
      _ ≤ F j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have hF3 : ∀ k < J, 48 * (F k : ℝ) ≤ η * (R * t : ℕ) := by
    intro k hk
    have h1 : c₀ * R₀ ^ k ≤ c₀ * R₀ ^ J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR0 hk.le)
    have h2 : ((c₀ * R₀ ^ k : ℕ) : ℝ) ≤ (c₀ * R₀ ^ J : ℕ) := by exact_mod_cast h1
    have h3 : (F k : ℝ) = (c₀ * R₀ ^ k : ℕ) * t := by simp only [F]; push_cast; ring
    rw [h3]
    calc 48 * (((c₀ * R₀ ^ k : ℕ) : ℝ) * t) ≤ 48 * (c₀ * R₀ ^ J : ℕ) * t := by
          rw [← mul_assoc]; gcongr
      _ ≤ η * R * t := by gcongr
      _ = η * (R * t : ℕ) := by push_cast; ring
  set fail : ℕ → ℕ → Prop := fun b k => ¬ ∃ Q, D ∣ Q ∧ F k ≤ Q ∧ (Q : ℝ) ≤ (1 + η) * F k ∧
        ∀ j : Fin 2 × Fin p, ‖z j.1 b j.2 ^ Q - 1‖ ≤ η / (8 * p)
  obtain ⟨k, hkJ, hk⟩ := exists_good_index (M := M) hJ0 fail fun b _ =>
    hrec (fun j => z j.1 b j.2) (fun j => hz _ _ _) F (fun k => ht.trans (hF1 k)) hF2 _
      fun k hk => (mem_filter.1 hk).2
  set H := F k
  have hH : 48 * (H : ℝ) ≤ η * (R * t : ℕ) := hF3 k hkJ
  have hH0 : 0 < H := ht0.trans_le (hF1 k)
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
  have hHc : 32 * (1 + p) * (t : ℝ) ≤ η * H := by
    have h1 : c₀ * t ≤ H := by
      calc c₀ * t = c₀ * 1 * t := by ring
        _ ≤ H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hR0))
    have h2 : (c₀ : ℝ) * t ≤ H := by exact_mod_cast h1
    calc 32 * (1 + p) * (t : ℝ) ≤ η * c₀ * t := by gcongr
      _ = η * (c₀ * t) := by ring
      _ ≤ η * H := by gcongr
  have hHT : H ≤ R * t := by
    have h1 : η * ((R * t : ℕ) : ℝ) ≤ 1 * (R * t : ℕ) := by gcongr
    have h2 : (H : ℝ) ≤ (R * t : ℕ) := by linarith
    exact_mod_cast h2
  set T := R * t
  set G1 := (range (M * T)).filter fun m => T < m % T + 3 * H
  set G2 := (range (M * T)).filter fun m => fail (m / T) k
  set G3 := (range (M * T)).filter fun m => η * H / 8 < ∑ x ∈ Ico m (m + 3 * H), g x
  have hT0 : 0 < T := Nat.mul_pos hRpos ht0
  have c1 : #G1 ≤ M * (3 * H) := by
    simp only [G1]
    rw [card_filter_blocks]
    have : ∀ b ∈ range M, #((range T).filter fun i => T < (b * T + i) % T + 3 * H) ≤ 3 * H := by
      intro b _
      calc #((range T).filter fun i => T < (b * T + i) % T + 3 * H)
          ≤ #(Ico (T - 3 * H) T) := by
            refine card_le_card fun i hi => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hi
            have h1 := mem_range.1 h1
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1] at h2
            rw [mem_Ico]; omega
        _ ≤ 3 * H := by rw [Nat.card_Ico]; omega
    simpa using sum_le_card_nsmul _ _ _ this
  have c2 : #G2 = #((range M).filter fun b => fail b k) * T := by
    simp only [G2]
    rw [card_filter_blocks]
    have : ∀ b ∈ range M, #((range T).filter fun i => fail ((b * T + i) / T) k)
        = if fail b k then T else 0 := by
      intro b _
      have : ∀ i ∈ range T, (fail ((b * T + i) / T) k ↔ fail b k) := fun i hi => by
        rw [mul_comm, Nat.mul_add_div hT0, Nat.div_eq_of_lt (mem_range.1 hi), add_zero]
      rw [filter_congr this]
      split_ifs with h <;> simp [h]
    rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
  have c3 := card_heavy_windows hg hg0 (W := 3 * H) (c := η * H / 8)
  have hTot2 : Tot ≤ 2 * N := by simp only [Tot]; exact_mod_cast hX
  have hMT : Tot = (M : ℝ) * T := Nat.cast_mul M T
  have hN0 : (T : ℝ) ≤ N := by exact_mod_cast hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hNpos : (0 : ℝ) < N := hT'.trans_le hN0
  have d1 : (#G1 : ℝ) ≤ η * N / 8 := by
    have h1 : (#G1 : ℝ) ≤ M * (3 * H) := by exact_mod_cast c1
    have h2 : (M : ℝ) * (48 * H) ≤ M * (η * T) := by gcongr
    have h3 : η * Tot ≤ η * (2 * N) := by gcongr
    rw [hMT] at h3
    linarith
  have d2 : (#G2 : ℝ) ≤ η * N / 8 := by
    have h1 : (#G2 : ℝ) = #((range M).filter fun b => fail b k) * T := by exact_mod_cast c2
    have h2 : (J : ℝ) * #((range M).filter fun b => fail b k) ≤ M * J₀ := by exact_mod_cast hk
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
    have h3 : 16 * (J * (#((range M).filter fun b => fail b k) : ℝ)) ≤ J * (η * M) := by
      have : (M : ℝ) * (16 * J₀) ≤ M * (η * J) := by gcongr
      linarith
    have h4 : 16 * (#((range M).filter fun b => fail b k) : ℝ) ≤ η * M := by
      refine le_of_mul_le_mul_left ?_ hJ'
      linarith
    have h5 : 16 * (#((range M).filter fun b => fail b k) : ℝ) * T ≤ η * M * T := by gcongr
    have h6 : η * Tot ≤ η * (2 * N) := by gcongr
    rw [hMT] at h6
    rw [h1]; linarith
  have d3 : (#G3 : ℝ) ≤ η * N / 8 := by
    have h1 : (#G3 : ℝ) * (η * H / 8) ≤ (3 * H : ℕ) * (η ^ 2 / 400 * Tot) :=
      c3.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    have h2 : (#G3 : ℝ) * (η * H / 8) ≤ (η * N / 8) * (η * H / 8) := by
      refine h1.trans ?_
      push_cast
      have : 3 * (H : ℝ) * (η ^ 2 / 400 * Tot) ≤ 3 * H * (η ^ 2 / 400 * (2 * N)) := by gcongr
      refine this.trans ?_
      have : 0 ≤ (H : ℝ) * η ^ 2 * N := by positivity
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨H, hF1 k, hHT, (range H) ∪ (G1 ∪ G2 ∪ G3).image (· + H), ?_, ?_⟩
  · have h1 : #((range H) ∪ (G1 ∪ G2 ∪ G3).image (· + H)) ≤ H + (#G1 + #G2 + #G3) := by
      refine (card_union_le _ _).trans ?_
      rw [card_range]
      have h2 := card_union_le (G1 ∪ G2) G3
      have h3 := card_union_le G1 G2
      have h4 : #((G1 ∪ G2 ∪ G3).image (· + H)) ≤ #(G1 ∪ G2 ∪ G3) := card_image_le
      omega
    have h2 : (#((range H) ∪ (G1 ∪ G2 ∪ G3).image (· + H)) : ℝ) ≤ H + (#G1 + #G2 + #G3) := by
      exact_mod_cast h1
    have h3 : η * (T : ℝ) ≤ η * N := by gcongr
    nlinarith
  · intro n hn hnb
    rw [mem_union, not_or, mem_range, not_lt] at hnb
    obtain ⟨hnH, hnb⟩ := hnb
    refine ⟨hnH, ?_⟩
    set m := n - H
    have hmem : m ∈ range (M * T) := mem_range.2 (by have := (mem_Icc.1 hn).2; omega)
    have hm : m ∉ G1 ∪ G2 ∪ G3 := fun h => hnb (mem_image.2 ⟨m, h, by omega⟩)
    simp only [mem_union, not_or] at hm
    obtain ⟨⟨m1, m2⟩, m3⟩ := hm
    have m1 : m % T + 3 * H ≤ T := by
      by_contra h; exact m1 (mem_filter.2 ⟨hmem, not_le.1 h⟩)
    have m2 : ¬ fail (m / T) k := fun h => m2 (mem_filter.2 ⟨hmem, h⟩)
    have m3 : ∑ x ∈ Ico m (m + 3 * H), g x ≤ η * H / 8 := by
      by_contra h; exact m3 (mem_filter.2 ⟨hmem, not_le.1 h⟩)
    obtain ⟨Q, q1, q2, q3, q4⟩ := not_not.1 m2
    refine ⟨Q, q1, q2, q3, fun i w hw => ?_⟩
    set b := m / T
    have hdm := Nat.div_add_mod m T
    have hmb : m < M * T := mem_range.1 hmem
    have hbM : b < M := (Nat.div_lt_iff_lt_mul hT0).2 hmb
    have hend : m + 3 * H ≤ (M * R) * t := by
      have h1 : (b + 1) * T ≤ M * T := Nat.mul_le_mul_right _ hbM
      have h2 : (b + 1) * T = T * b + T := by ring
      have h3 : M * R * t = M * T := by simp only [T]; ring
      have h4 : T * (m / T) = T * b := rfl
      omega
    have hQ2 : Q ≤ 2 * H := by
      have : (Q : ℝ) ≤ 2 * H := q3.trans (by nlinarith)
      exact_mod_cast this
    refine fourier_shift (P := P i b) (r := r i) (p := p) (γ := η / (8 * p))
      (E := η / 16 * H + η * H / 8 + 2 * (1 + p) * t)
      ⟨c i b, z i b, hc' i b, hz i b, fun j => q4 (i, j), hPz i b⟩ ?_ hQ2 ?_ ?_ hw
    · intro x hx1 hx2
      have : x / T = b := by
        rw [Nat.div_eq_iff hT0]
        have h4 : T * (m / T) = T * b := rfl
        have h5 : b * T = T * b := mul_comm _ _
        constructor <;> omega
      change f i x = P i b x + (f i x - P i (x / T) x)
      rw [this]; ring
    · intro a ha1 ha2 y hy
      have h1 := norm_sum_interval_le (u := fun x => r i x * y ^ x) (g := g) (C := 1 + p)
        (c := η / 16) (n := M * R) ht0 (by positivity) (by positivity)
        (fun x => by rw [norm_mul, norm_pow, hy, one_pow, mul_one]; exact hr1 i x) hg (by
          intro v hv
          have hdiv : ∀ x ∈ Ico (v * t) (v * t + t), x / t = v := by
            intro x hx
            rw [mem_Ico] at hx
            rw [Nat.div_eq_iff ht0]; omega
          have hdivT : ∀ x ∈ Ico (v * t) (v * t + t), x / T = v / R := by
            intro x hx
            rw [show T = t * R by simp only [T]; ring, ← Nat.div_div_eq_div_mul, hdiv x hx]
          by_cases hvB : v ∈ Bd
          · have h2 : ∑ x ∈ Ico (v * t) (v * t + t), ‖r i x * y ^ x‖
                ≤ ∑ x ∈ Ico (v * t) (v * t + t), g x := by
              refine sum_le_sum fun x hx => ?_
              rw [norm_mul, norm_pow, hy, one_pow, mul_one]
              simp only [g, hdiv x hx, hvB, ite_true]
              exact single_le_sum (f := fun i => ‖r i x‖) (fun _ _ => norm_nonneg _) (mem_univ i)
            have h3 : 0 ≤ η / 16 * (t : ℝ) := by positivity
            exact ((norm_sum_le _ _).trans h2).trans (by linarith)
          · have h2 : ‖∑ x ∈ Ico (v * t) (v * t + t), r i x * y ^ x‖ ≤ η / 16 * t := by
              by_contra hcon
              refine hvB (mem_filter.2 ⟨mem_range.2 hv, i, y, hy, ?_⟩)
              rw [not_le] at hcon
              have e : ∑ x ∈ Ico (v * t) (v * t + t), (f i x - P i (v / R) x) * y ^ x
                  = ∑ x ∈ Ico (v * t) (v * t + t), r i x * y ^ x := sum_congr rfl fun x hx => by
                change _ = (f i x - P i (x / T) x) * _
                rw [hdivT x hx]
              rw [e]; exact hcon
            have h3 : 0 ≤ ∑ x ∈ Ico (v * t) (v * t + t), g x := sum_nonneg fun _ _ => hg _
            linarith) (a := a) (H := H) (by omega)
      refine h1.trans ?_
      have h2 : ∑ x ∈ Ico a (a + H), g x ≤ ∑ x ∈ Ico m (m + 3 * H), g x :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha1 ha2) fun _ _ _ => hg _
      linarith
    · have h1 : (p : ℝ) * (η / (8 * p)) = η / 8 := by field_simp
      rw [h1]
      nlinarith

theorem exists_approx (f : Fin 2 → ℕ → ℂ) (p T : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ P : Fin 2 → ℕ → ℕ → ℂ, (∀ i b, IsExpo p (P i b)) ∧
      ∀ i b, ∑ x ∈ Ico (b * T) (b * T + T), ‖f i x - P i b x‖ ^ 2
        ≤ energy (f i) p (b * T) T + ζ := by
  choose P h1 h2 using fun (i : Fin 2) (b : ℕ) => exists_near (f i) p (b * T) T hζ
  exact ⟨P, h1, h2⟩

theorem totalEnergy_succ_le (f : Fin 2 → ℕ → ℂ) (p M : ℕ) {R : ℕ} (t : ℕ) (hR : 0 < R) :
    totalEnergy f (p + 1) (M * R) t ≤ totalEnergy f p M (R * t) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, h1, h2⟩ := exists_approx f p (R * t) (ζ := ε / (2 * (M + 1))) (by positivity)
  have h3 := bad_blocks (M := M) hR zero_lt_one le_rfl h1 h2
  have h4 : 0 ≤ #(badBlocks f P 1 M R t) * ((1 : ℝ) ^ 2 * t) := by positivity
  have h5 : 2 * M * (ε / (2 * (M + 1))) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem totalEnergy_zero_le {f : Fin 2 → ℕ → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1) (M T : ℕ) :
    totalEnergy f 0 M T ≤ 2 * (M * T : ℕ) := by
  have h : ∀ i, ∑ b ∈ range M, energy (f i) 0 (b * T) T ≤ (M * T : ℕ) := by
    intro i
    have : ∀ b ∈ range M, energy (f i) 0 (b * T) T ≤ T := by
      intro b _
      refine (energy_le (isExpo_zero 0) _ _).trans ?_
      have := sum_le_card_nsmul (Ico (b * T) (b * T + T)) (fun x => ‖f i x - (0 : ℕ → ℂ) x‖ ^ 2) 1
        fun x _ => by
          simp only [Pi.zero_apply, sub_zero]
          exact pow_le_one₀ (norm_nonneg _) (hf i x)
      simpa using this
    have := sum_le_card_nsmul _ _ _ this
    push_cast
    simpa using this
  rw [totalEnergy, Fin.sum_univ_two]
  linarith [h 0, h 1]

/-- **A shift with small Fourier error.** The length `H` is common to both functions and comparable
to the base scale `τ`. At all but `η N` starts some multiple of `D` between `H` and `(1 + η) H`
shifts both functions with small Fourier error. -/
theorem shift_choice {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (D : ℕ) (hD : 0 < D) :
    ∃ K τ₀ : ℕ, 0 < K ∧ 0 < τ₀ ∧ ∀ τ ≥ τ₀, ∀ N, K * τ ≤ N →
      ∀ f : Fin 2 → ℕ → ℂ, (∀ i x, ‖f i x‖ ≤ 1) →
      ∃ H, τ ≤ H ∧ H ≤ K * τ ∧ ∃ bad : Finset ℕ, (#bad : ℝ) ≤ η * N ∧
        ∀ n ∈ Icc 1 N, n ∉ bad → H ≤ n ∧ ∃ Q, D ∣ Q ∧ H ≤ Q ∧ (Q : ℝ) ≤ (1 + η) * H ∧
          ∀ i, ∀ z : ℂ, ‖z‖ = 1 →
            ‖∑ u ∈ range H, (f i (n - H + u + Q) - f i (n - H + u)) * z ^ u‖ ≤ η * H := by
  set p : ℕ := ⌈1024 * 1600 * 800 / η ^ 6⌉₊ + 1
  have hp : 0 < p := Nat.succ_pos _
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpb : 1024 * 1600 * 800 ≤ η ^ 6 * p := by
    have h1 : 1024 * 1600 * 800 / η ^ 6 ≤ (⌈1024 * 1600 * 800 / η ^ 6⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1024 * 1600 * 800 / η ^ 6 ≤ p := by simp only [p]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨J₀, R₀, H₀, hR0, hH0, hrec⟩ := exists_common_period (Fin 2 × Fin p)
    (γ := η / (8 * p)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hη D hD
  have ceil : ∀ a : ℝ, ∃ c : ℕ, 1 ≤ c ∧ a ≤ η * c := by
    intro a
    refine ⟨⌈a / η⌉₊ + 1, by omega, ?_⟩
    have h1 : a / η ≤ (⌈a / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : a / η ≤ ((⌈a / η⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    rwa [div_le_iff₀ hη, mul_comm] at h2
  obtain ⟨c₀, hc1, hc⟩ := ceil (32 * (1 + p))
  obtain ⟨J, hJ0, hJ⟩ := ceil (16 * J₀)
  obtain ⟨R, hR1, hR⟩ := ceil (48 * (c₀ * R₀ ^ J : ℕ))
  refine ⟨R ^ p, H₀, by positivity, hH0, ?_⟩
  intro τ hτ N hN f hf
  have hτ0 : 0 < τ := hH0.trans_le hτ
  set T₀ := R ^ p * τ
  have hT0 : 0 < T₀ := by positivity
  set B := N / T₀ + 1
  have hB1 : N ≤ B * T₀ := by
    have := Nat.lt_div_mul_add hT0 (a := N)
    simp only [B]; rw [add_mul, one_mul]; exact this.le
  have hB2 : B * T₀ ≤ 2 * N := by
    have := Nat.div_mul_le_self N T₀
    simp only [B]; rw [add_mul, one_mul]; omega
  set e : ℕ → ℝ := fun j => totalEnergy f j (B * R ^ j) (R ^ (p - j) * τ)
  have hT : ∀ j < p, R ^ (p - j) * τ = R * (R ^ (p - (j + 1)) * τ) := by
    intro j hj
    rw [show p - j = (p - (j + 1)) + 1 by omega, pow_succ]; ring
  have hstep : ∀ j < p, e (j + 1) ≤ e j := by
    intro j hj
    simp only [e]
    rw [hT j hj, pow_succ, ← mul_assoc]
    exact totalEnergy_succ_le f j _ _ hR1
  have he0 : e 0 ≤ 2 * (B * T₀ : ℕ) := by
    have := totalEnergy_zero_le hf B T₀
    simpa [e, T₀] using this
  have hele : ∀ j ≤ p, e j ≤ e 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact (hstep j (by omega)).trans (ih (by omega))
  have hepos : 0 ≤ e p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => energy_nonneg _ _ _ _
  obtain ⟨j, hj, hdrop⟩ : ∃ j ∈ range p, e j - e (j + 1) ≤ 2 * (B * T₀ : ℕ) / p := by
    refine exists_le_of_sum_le ⟨0, mem_range.2 hp⟩ ?_
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hp'.ne']
    linarith
  have hj := mem_range.1 hj
  set t := R ^ (p - (j + 1)) * τ
  set M := B * R ^ j
  have hMT : M * (R * t) = B * T₀ := by
    have : R ^ p = R ^ j * R ^ (p - j) := by rw [← pow_add]; congr 1; omega
    simp only [M, T₀]
    rw [← hT j hj, this]; ring
  have ht : τ ≤ t := Nat.le_mul_of_pos_left _ (pow_pos hR1 _)
  have hTle : R * t ≤ T₀ := by
    rw [← hT j hj]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR1 (by omega))
  have hRt : 0 < R * t := Nat.mul_pos hR1 (hτ0.trans_le ht)
  have hRt' : (0 : ℝ) < (R * t : ℕ) := by exact_mod_cast hRt
  obtain ⟨P, hP1, hP2⟩ := exists_approx f j (R * t) (ζ := (R * t : ℕ) / p) (by positivity)
  have hbad := bad_blocks (M := M) (τ := η / 16) hR1 (by positivity) (by linarith) hP1 hP2
  set X : ℝ := ((B * T₀ : ℕ) : ℝ)
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hXe : (M : ℝ) * (R * t : ℕ) = X := by
    simp only [X]; rw [← hMT]; push_cast; ring
  have hζ : 2 * (M : ℝ) * ((R * t : ℕ) / p) = 2 * X / p := by rw [← hXe]; ring
  have he1 : totalEnergy f j M (R * t) = e j := by simp only [e, M, hT j hj, t]
  have he2 : totalEnergy f (j + 1) (M * R) t = e (j + 1) := by
    simp only [e, M, t, pow_succ, mul_assoc]
  rw [he1, he2, hζ] at hbad
  have hXp : X / p ≤ X := div_le_self hX0 hp1
  obtain ⟨H, h1, h2, h3⟩ := stage (N := N) hη hη1 hp (by omega) hrec (hτ0.trans_le ht)
    (hτ.trans ht) hc1 hc hJ0 hJ hR (hB1.trans hMT.ge) (hMT.le.trans hB2) (hTle.trans hN) hf
    (fun i b => (hP1 i b).mono hj.le) (by
      have : ∑ i, ∑ b ∈ range M, ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t),
          ‖f i x - P i b x‖ ^ 2 ≤ e j + 2 * M * ((R * t : ℕ) / p) := by
        rw [← he1]
        refine (sum_le_sum fun i _ => sum_le_sum fun b _ => hP2 i b).trans (le_of_eq ?_)
        simp only [sum_add_distrib, totalEnergy, sum_const, card_range, nsmul_eq_mul, card_univ,
          Fintype.card_fin]
        push_cast; ring
      refine this.trans ?_
      rw [hζ, hMT]
      have h1 := hele j hj.le
      have h2 : 2 * X / p = 2 * (X / p) := by ring
      change e j + 2 * X / p ≤ 4 * X
      linarith) (by
      rw [hMT]
      change _ ≤ (η ^ 2 / 1600) * (η ^ 2 / 800) * X
      set S : ℝ := #(badBlocks f P (η / 16) M R t) * (t : ℝ)
      have h1 : S * (η / 16) ^ 2 ≤ 4 * X / p := by
        have h2 : S * (η / 16) ^ 2 = #(badBlocks f P (η / 16) M R t) * ((η / 16) ^ 2 * t) := by
          simp only [S]; ring
        have h3 : 4 * X / p = 2 * X / p + 2 * X / p := by ring
        rw [h2, h3]; linarith
      rw [le_div_iff₀ hp'] at h1
      have h2 : 1024 * 1600 * 800 * S ≤ η ^ 6 * p * S := by
        have : 0 ≤ S := by positivity
        gcongr
      have h3 : η ^ 6 * p * S ≤ 1024 * η ^ 4 * X := by
        have h4 : η ^ 6 * p * S = 256 * η ^ 4 * (S * (η / 16) ^ 2 * p) := by ring
        rw [h4]
        calc 256 * η ^ 4 * (S * (η / 16) ^ 2 * p) ≤ 256 * η ^ 4 * (4 * X) := by gcongr
          _ = 1024 * η ^ 4 * X := by ring
      linarith)
  exact ⟨H, ht.trans h1, h2.trans hTle, h3⟩

end AckelsbergRichterStability
