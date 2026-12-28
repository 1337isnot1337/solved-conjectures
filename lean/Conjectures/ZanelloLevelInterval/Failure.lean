import Conjectures.ZanelloLevelInterval.Quartic
import Conjectures.ZanelloLevelInterval.Higher

/-!
# Failure in every socle degree from four on

For all `e ≥ 4` and `M ≥ 1` there are two level Hilbert functions of socle degree `e` that agree
outside degree `e - 2` and have at least `M` consecutive excluded values between them.
-/

namespace ZanelloLevelInterval

/-- The numerical condition on the common space. -/
theorem mul_multichoose_le {d k p : ℕ} (hd : 1 ≤ d)
    (h : k * Nat.multichoose k (d - 1) ≤ d * p) : ∀ α, α < k → k * Nat.multichoose α d ≤ p * α := by
  intro α hα
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have h1 := succ_mul_multichoose α m
  have h2 := multichoose_mono (Nat.succ_le_of_lt hα) m
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
  calc (m + 1) * (k * Nat.multichoose α (m + 1)) =
      k * ((m + 1) * Nat.multichoose α (m + 1)) := by ring
    _ = α * (k * Nat.multichoose (α + 1) m) := by rw [h1]; ring
    _ ≤ α * (k * Nat.multichoose k m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ ≤ α * ((m + 1) * p) := Nat.mul_le_mul_left _ h
    _ = (m + 1) * (p * α) := by ring

/-- The number of big monomials is bounded by the number of multiples of the two generators. -/
theorem multichoose_le_small {k : ℕ} {z b : Fin k} (hbz : b ≠ z) (j : ℕ) :
    Nat.multichoose k (j + 3) ≤
      small z b (j + 3) + Nat.multichoose k (j + 1) + Nat.multichoose k j := by
  classical
  have h1 := card_big_add_small z b (j + 3)
  have h2 := card_big hbz j
  omega

variable (K : Type*) [Field K]

/-- The gap theorem with explicit parameters, for forms of degree `d + 1`. -/
theorem higher_gap {k t d : ℕ} (hd : 4 ≤ d) (hk : 3 ≤ k) (ht : 2 ≤ t) {z a b : Fin k}
    (haz : a ≠ z) (hab : a ≠ b) (hbz : b ≠ z) (htk : k * t < k + (small z b d + 1))
    (hN : k * Nat.multichoose k (d - 1) ≤ d * (small z b d + 1))
    (hq : Nat.multichoose k d <
      small z b d + 1 + Nat.multichoose k (d - 2) + Nat.multichoose (k - 1) (d - 2)) :
    let h := entries (fun j => small z b j + 1) k t d
    IsLevelHilbert K (d + 1) (h (t * (Nat.multichoose k 2 - 1) + (small z b (d - 1) + 1) + 1)) ∧
      IsLevelHilbert K (d + 1) (h (t * Nat.multichoose k 2 + (small z b (d - 1) + 1))) ∧
      ∀ x, IsLevelHilbert K (d + 1) (h x) →
        x ≤ t * (Nat.multichoose k 2 - 1) + Nat.multichoose k (d - 1) ∨
          t * Nat.multichoose k 2 + (small z b (d - 1) + 1) ≤ x :=
  ⟨level_lower K hd (by omega) haz hab hbz, level_upper K hd (by omega) haz hab hbz,
    fun _ => entry_of_level K hd (by omega) ht htk (mul_multichoose_le (by omega) hN) hq⟩

/-- Parameters for which the gap has any prescribed length. -/
theorem exists_parameters {d M : ℕ} (hd : 4 ≤ d) : ∃ k t : ℕ, 3 ≤ k ∧ 2 ≤ t ∧
    ∀ z b : Fin k, b ≠ z → k * t < k + (small z b d + 1) ∧
      k * Nat.multichoose k (d - 1) ≤ d * (small z b d + 1) ∧
      Nat.multichoose k d <
        small z b d + 1 + Nat.multichoose k (d - 2) + Nat.multichoose (k - 1) (d - 2) ∧
      Nat.multichoose k (d - 1) + M + 1 ≤ t + (small z b (d - 1) + 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, d = l + 4 := ⟨d - 4, by omega⟩
  set k := (l + 4) ^ 2 * (M + 3) with hkdef
  have hkl : 2 * (l + 4) ≤ k := by
    rw [hkdef]
    calc 2 * (l + 4) ≤ (l + 4) * (l + 4) := Nat.mul_le_mul_right _ (by omega)
      _ = (l + 4) ^ 2 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hk0 : 0 < k := by omega
  let t := 2 * Nat.multichoose k (l + 1) + M + 2
  refine ⟨k, t, by omega, by omega, fun z b hbz => ?_⟩
  have e1 : Nat.multichoose k (l + 4) ≤
      small z b (l + 4) + Nat.multichoose k (l + 2) + Nat.multichoose k (l + 1) :=
    multichoose_le_small hbz (l + 1)
  have e2 := multichoose_le_small hbz l
  have m1 : Nat.multichoose k (l + 1) ≤ Nat.multichoose k (l + 2) :=
    multichoose_le_succ hk0 (l + 1)
  have m0 := multichoose_le_succ hk0 l
  have hpos : 1 ≤ Nat.multichoose k (l + 1) := by
    have : Nat.multichoose 1 (l + 1) ≤ _ := multichoose_mono (show 1 ≤ k by omega) (l + 1)
    rwa [Nat.multichoose_one] at this
  rw [show l + 4 - 1 = l + 3 by omega, show l + 4 - 2 = l + 2 by omega]
  -- the common space is almost everything
  have a1 : k * Nat.multichoose k (l + 3) ≤ (l + 4) * (small z b (l + 4) + 1) := by
    have h1 := succ_mul_multichoose k (l + 3)
    have h2 : Nat.multichoose (k + 1) (l + 3) =
      Nat.multichoose k (l + 3) + Nat.multichoose (k + 1) (l + 2) :=
        Nat.multichoose_succ_succ k (l + 2)
    have h3 : Nat.multichoose k (l + 2) ≤ Nat.multichoose (k + 1) (l + 2) :=
      multichoose_mono (Nat.le_succ k) (l + 2)
    have h4 : (l + 4) * Nat.multichoose k (l + 4) ≤
        (l + 4) * (small z b (l + 4) + 2 * Nat.multichoose k (l + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : 2 * (l + 4) * Nat.multichoose k (l + 2) ≤ k * Nat.multichoose (k + 1) (l + 2) :=
      Nat.mul_le_mul hkl h3
    rw [show l + 4 = l + 3 + 1 by omega, h1, h2] at h4
    rw [show l + 4 = l + 3 + 1 by omega] at h5 ⊢
    nlinarith
  have a2 : (l + 4) * (t - 1) < Nat.multichoose k (l + 3) := by
    have h1 := succ_mul_multichoose k (l + 2)
    have h2 := succ_mul_multichoose k (l + 1)
    have h3 : Nat.multichoose k (l + 2) ≤ Nat.multichoose (k + 1) (l + 2) :=
      multichoose_mono (Nat.le_succ k) (l + 2)
    have h4 := multichoose_mono (Nat.le_succ k) (l + 1)
    set A := Nat.multichoose k (l + 1)
    have h5 : k * k * A ≤ (l + 3) * ((l + 2) * Nat.multichoose k (l + 3)) := by
      calc k * k * A = k * (k * A) := by ring
        _ ≤ k * ((l + 2) * Nat.multichoose k (l + 2)) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [show l + 2 = l + 1 + 1 by omega, h2]
          exact Nat.mul_le_mul_left _ h4
        _ = (l + 2) * (k * Nat.multichoose k (l + 2)) := by ring
        _ ≤ (l + 2) * (k * Nat.multichoose (k + 1) (l + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = (l + 2) * ((l + 3) * Nat.multichoose k (l + 3)) := by rw [← h1]
        _ = _ := by ring
    have h6 : (l + 3) * ((l + 2) * ((l + 4) * (t - 1))) < k * k * A := by
      have h7 : t - 1 ≤ (M + 3) * A := by
        have : M + 1 ≤ (M + 1) * A := Nat.le_mul_of_pos_right _ hpos
        have h8 : (M + 3) * A = (M + 1) * A + 2 * A := by ring
        change 2 * A + M + 2 - 1 ≤ _
        omega
      calc (l + 3) * ((l + 2) * ((l + 4) * (t - 1)))
          ≤ (l + 4) * ((l + 4) * ((l + 4) * ((M + 3) * A))) := by gcongr <;> omega
        _ = (l + 4) ^ 3 * (M + 3) * A * 1 := by ring
        _ < (l + 4) ^ 3 * (M + 3) * A * ((l + 4) * (M + 3)) :=
          Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
        _ = k * k * A := by rw [hkdef]; ring
    have h9 := h6.trans_le h5
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h9)
  refine ⟨?_, a1, ?_, ?_⟩
  · have h1 : (l + 4) * (k * (t - 1)) < (l + 4) * (small z b (l + 4) + 1) := by
      refine lt_of_lt_of_le ?_ a1
      calc (l + 4) * (k * (t - 1)) = k * ((l + 4) * (t - 1)) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left a2 hk0
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    have h3 : k * t = k + k * (t - 1) := by
      obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [hu, Nat.add_sub_cancel]; ring
    omega
  · have h1 := succ_mul_multichoose (k - 1) (l + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
    have h2 : (l + 1 + 1) * Nat.multichoose k (l + 1) ≤ (k - 1) * Nat.multichoose k (l + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← h1] at h2
    have h3 : Nat.multichoose k (l + 1) ≤ Nat.multichoose (k - 1) (l + 2) :=
      Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos _)
    omega
  · change _ ≤ 2 * Nat.multichoose k (l + 1) + M + 2 + _
    omega

/-- Two functions `entries` with different middle values differ only there. -/
theorem entries_eq_update {s : ℕ → ℕ} {k t d : ℕ} (hd : 4 ≤ d) (x y : ℕ) :
    entries s k t d y = Function.update (entries s k t d x) (d - 1) y := by
  funext j
  rw [Function.update_apply]
  by_cases hj : j = d - 1
  · rw [ite_eq_left hj]
    simp only [entries]
    split_ifs <;> omega
  · rw [ite_eq_right hj]
    simp only [entries]
    split_ifs <;> omega

theorem entries_apply {s : ℕ → ℕ} {k t d : ℕ} (hd : 4 ≤ d) (x : ℕ) :
    entries s k t d x (d - 1) = x := by
  simp only [entries]
  split_ifs <;> omega

/-- The gap between the two upper values of `quartic_gap_iff`. -/
theorem quartic_long_gap {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (htk : 6 * t < (k + 1) * (k + 2)) :
    ∃ (h h' : ℕ → ℕ) (c : ℕ), IsLevelHilbert K 4 h ∧ IsLevelHilbert K 4 h' ∧
      (∀ j, j ≠ 2 → h j = h' j) ∧ h 2 < c ∧ c + (t - 1) ≤ h' 2 ∧
      ∀ m, c ≤ m → m < c + (t - 1) → ¬ IsLevelHilbert K 4 (Function.update h 2 m) := by
  have hiff := quartic_gap_iff K hk ht htk
  have hn : 0 < (k + 1).choose 2 := Nat.choose_pos (by omega)
  generalize (k + 2).choose 3 - k = p at hiff
  generalize (k + 1).choose 2 = n at hiff hn
  generalize t * p + k = r at hiff
  generalize p + t * k = a at hiff
  have hge : t + 1 ≤ (t + 1) * n := Nat.le_mul_of_pos_right _ hn
  have hge' : (t + 1) * (n - 1) + (t + 1) = (t + 1) * n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hupd : ∀ x y : ℕ, Function.update (fun j => [1, r, x, a, t].getD j 0) 2 y =
      fun j => [1, r, y, a, t].getD j 0 := by
    intro x y
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;> rfl
  refine ⟨fun j => [1, r, (t + 1) * n - t, a, t].getD j 0,
    fun j => [1, r, (t + 1) * n, a, t].getD j 0, (t + 1) * n - t + 1,
    (hiff _).2 (Or.inr (Or.inl rfl)), (hiff _).2 (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | j <;> first | rfl | exact absurd rfl hj
  · exact Nat.lt_succ_self _
  · change _ ≤ (t + 1) * n
    omega
  · intro m h1 h2 hm
    rw [hupd] at hm
    rcases (hiff m).1 hm with h | h | h <;> omega

/-- **Failure in every socle degree from four on.** For every `e ≥ 4` and `M` there are two level
Hilbert functions of socle degree `e` that agree outside degree `e - 2`, and `M` consecutive
integers strictly between their values in that degree that do not occur with the same other
entries. -/
theorem exists_long_gap {e : ℕ} (he : 4 ≤ e) (M : ℕ) :
    ∃ (h h' : ℕ → ℕ) (c : ℕ), IsLevelHilbert K e h ∧ IsLevelHilbert K e h' ∧
      (∀ j, j ≠ e - 2 → h j = h' j) ∧ h (e - 2) < c ∧ c + M ≤ h' (e - 2) ∧
      ∀ m, c ≤ m → m < c + M → ¬ IsLevelHilbert K e (Function.update h (e - 2) m) := by
  obtain rfl | he' : e = 4 ∨ 5 ≤ e := by omega
  · have hk : 3 ≤ 6 * (M + 2) := by omega
    have htk : 6 * (M + 2) < (6 * (M + 2) + 1) * (6 * (M + 2) + 2) :=
      (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨h, h', c, h1, h2, h3, h4, h5, h6⟩ := quartic_long_gap K hk (by omega) htk
    rw [show M + 2 - 1 = M + 1 by omega] at h5 h6
    exact ⟨h, h', c, h1, h2, h3, h4, (Nat.add_le_add_left (Nat.le_succ M) c).trans h5,
      fun m h7 h8 => h6 m h7 (by omega)⟩
  · -- higher degrees
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have hd : 4 ≤ d := by omega
    obtain ⟨k, t, hk, ht, hpar⟩ := exists_parameters (M := M) hd
    obtain ⟨z, a, b, haz, hab, hbz⟩ : ∃ z a b : Fin k, a ≠ z ∧ a ≠ b ∧ b ≠ z :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
    obtain ⟨h1, h2, h3, h4⟩ := hpar z b hbz
    obtain ⟨g1, g2, g3⟩ := higher_gap K hd hk ht haz hab hbz h1 h2 h3
    have hn : 1 ≤ Nat.multichoose k 2 := by
      have := multichoose_mono (show 1 ≤ k by omega) 2
      rwa [Nat.multichoose_one] at this
    have hn' : t * (Nat.multichoose k 2 - 1) + t = t * Nat.multichoose k 2 := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have h5 := g3 _ g1
    rw [show d + 1 - 2 = d - 1 by omega]
    refine ⟨_, _, t * (Nat.multichoose k 2 - 1) + Nat.multichoose k (d - 1) + 1, g1, g2,
      ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [entries_eq_update hd (t * Nat.multichoose k 2 + (small z b (d - 1) + 1)),
        Function.update_of_ne hj]
    · rw [entries_apply hd]
      omega
    · rw [entries_apply hd]
      omega
    · intro m h6 h7 hm
      rw [← entries_eq_update hd] at hm
      rcases g3 m hm with h | h <;> omega

/-- Zanello's Interval Conjecture 1.1(i) fails in every socle degree from four on, over every
field. -/
theorem not_intervalProperty {e : ℕ} (he : 4 ≤ e) : ¬ IntervalProperty K e := by
  intro hI
  obtain ⟨h, h', c, h1, h2, h3, h4, h5, h6⟩ := exists_long_gap K he 1
  exact h6 c le_rfl (Nat.lt_succ_self c) (hI h h' (e - 2) h1 h2 h3 c h4.le (by omega))

/-- The displayed example in socle degree five: 71 and 76 occur and 75 does not. -/
theorem quintic_example :
    IsLevelVector K [1, 136, 106, 71, 46, 6] ∧ IsLevelVector K [1, 136, 106, 76, 46, 6] ∧
      ¬ IsLevelVector K [1, 136, 106, 75, 46, 6] := by
  classical
  have hbz : (2 : Fin 4) ≠ 0 := by decide
  have m2 : Nat.multichoose 4 2 = 10 := by rw [Nat.multichoose_eq]; rfl
  have m3 : Nat.multichoose 4 3 = 20 := by rw [Nat.multichoose_eq]; rfl
  have m4 : Nat.multichoose 4 4 = 35 := by rw [Nat.multichoose_eq]; rfl
  have m2' : Nat.multichoose 3 2 = 6 := by rw [Nat.multichoose_eq]; rfl
  have s3 : small (0 : Fin 4) 2 3 = 15 := by
    have h1 := card_big_add_small (0 : Fin 4) 2 3
    rw [card_big_small_degree hbz (j := 0) (by omega), Nat.multichoose_one_right,
      Nat.multichoose_zero_right, m3] at h1
    omega
  have s4 : small (0 : Fin 4) 2 4 = 21 := by
    have h1 := card_big_add_small (0 : Fin 4) 2 4
    rw [card_big_small_degree hbz (j := 1) (by omega), Nat.multichoose_one_right, m2, m4] at h1
    omega
  obtain ⟨h1, h2, h3⟩ := higher_gap K (k := 4) (t := 6) (d := 4) (z := 0) (a := 1) (b := 2) le_rfl
    (by omega) (by omega) (by decide) (by decide) hbz (by rw [s4]; omega)
    (by rw [s4, m3]; omega) (by rw [s4, m4, m2, m2']; omega)
  have key : ∀ x, entries (fun j => small (0 : Fin 4) 2 j + 1) 4 6 4 x =
      fun j => [1, 136, 106, x, 46, 6].getD j 0 := by
    intro x
    funext j
    rcases j with _ | _ | _ | _ | _ | _ | j
    · rfl
    · simp [entries, s4]
    · simp [entries, s3, m2]
    · simp [entries]
    · simp [entries, s4]
    · simp [entries]
    · simp [entries]
  rw [key] at h1 h2
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [m2, s3] at h1
    exact h1
  · rw [m2, s3] at h2
    exact h2
  · have h4 := h3 75 (by rw [key]; exact h)
    rw [m2, s3, m3] at h4
    omega

end ZanelloLevelInterval
