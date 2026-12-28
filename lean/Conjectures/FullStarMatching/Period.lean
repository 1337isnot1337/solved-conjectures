import Conjectures.FullStarMatching.Templates

/-!
# The eventual formula and size bounds

The formula (1) with a computable threshold, period (6), rational slope and rational constants, and
bounds for the threshold and the length of the list.
-/

namespace FullStarMatching

open Finset

/-- The period (6): `q * lcm {1, ..., s ^ (1 + s (q - 1))}`. -/
def period (s q : ℕ) : ℕ := q * (Icc 1 (s ^ (1 + s * (q - 1)))).lcm id

/-- An argument above the threshold in the residue class of `i`. -/
def sample (s q i : ℕ) : ℕ := (threshold s q + 1) * period s q + i

/-- The linear coefficient, computed from two extremal numbers. -/
def slope (s q : ℕ) : ℚ :=
  ((E s q (sample s q (period s q)) : ℚ) - E s q (sample s q 0)) / period s q -
    s * (q - 1) / (2 * q) * (2 * sample s q 0 + period s q)

/-- The constant of the residue class of `i`, computed from one more extremal number. -/
def gam (s q i : ℕ) : ℚ :=
  E s q (sample s q i) - s * (q - 1) / (2 * q) * (sample s q i : ℚ) ^ 2 - slope s q * sample s q i

variable {s q : ℕ}

theorem period_pos (hq : 1 ≤ q) : 1 ≤ period s q := by
  refine Nat.mul_pos hq (Nat.pos_of_ne_zero fun h => ?_)
  rw [Finset.lcm_eq_zero_iff] at h
  simp at h

theorem dvd_period {g : ℕ} (h1 : 1 ≤ g) (h2 : g ≤ denBound s q) : q * g ∣ period s q :=
  Nat.mul_dvd_mul_left _ (dvd_lcm (f := id) (mem_Icc.2 ⟨h1, h2⟩))

theorem threshold_lt_sample (hq : 1 ≤ q) (i : ℕ) : threshold s q < sample s q i := by
  have := Nat.le_mul_of_pos_right (threshold s q + 1) (period_pos (s := s) hq)
  unfold sample; omega

theorem E_eq_rest (hq : 1 ≤ q) (m : ℕ) : (E s q m : ℝ) =
    s * (q - 1) / (2 * q) * m ^ 2 + rho s q * m + rest s q m := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [rest, mainTerm, lam]; field_simp; ring

theorem rest_eq (hs : 1 ≤ s) (hq : 2 ≤ q) {m m' : ℕ} (hm : threshold s q < m)
    (hm' : threshold s q < m') (h : m ≡ m' [MOD period s q]) : rest s q m = rest s q m' :=
  rest_periodic hs hq (fun _ h1 h2 => dvd_period h1 h2) hm hm' h

/-- The computable slope is the optimum `ρ` of the linear programs. -/
theorem slope_eq_rho (hs : 1 ≤ s) (hq : 2 ≤ q) : (slope s q : ℝ) = rho s q := by
  have hq1 : 1 ≤ q := by omega
  have hP : (period s q : ℝ) ≠ 0 := by
    have := period_pos (s := s) hq1
    positivity
  have h1 := rest_eq hs hq (threshold_lt_sample (s := s) hq1 (period s q))
    (threshold_lt_sample hq1 0) (by simp [sample, Nat.ModEq])
  have h2 := E_eq_rest (s := s) hq1 (sample s q (period s q))
  have h3 := E_eq_rest (s := s) hq1 (sample s q 0)
  have h4 : (sample s q (period s q) : ℝ) = sample s q 0 + period s q := by
    simp [sample]
  rw [h1, h4] at h2
  rw [slope]; push_cast
  rw [h2, h3]; field_simp; ring

/-- Formula (1) with explicit computable data. -/
theorem E_eq_quadratic (hs : 1 ≤ s) (hq : 2 ≤ q) {m : ℕ} (hm : threshold s q < m) :
    (E s q m : ℚ) = s * (q - 1) / (2 * q) * m ^ 2 + slope s q * m + gam s q (m % period s q) := by
  have hq1 : 1 ≤ q := by omega
  have h1 := rest_eq hs hq hm (threshold_lt_sample (s := s) hq1 (m % period s q))
    (by simp [sample, Nat.ModEq])
  have h2 := E_eq_rest (s := s) hq1 m
  have h3 := E_eq_rest (s := s) hq1 (sample s q (m % period s q))
  have h4 : (E s q m : ℝ) = ((s * (q - 1) / (2 * q) * m ^ 2 + slope s q * m +
      gam s q (m % period s q) : ℚ) : ℝ) := by
    rw [gam]; push_cast
    rw [slope_eq_rho hs hq, h2, h3, h1]; ring
  exact_mod_cast h4

/-! ### Bounds for the threshold and the list -/

theorem denBound_le (hs : 1 ≤ s) (hq : 2 ≤ q) : denBound s q ≤ (2 ^ (s * q)) ^ (s * q) := by
  have h1 : s ≤ 2 ^ (s * q) :=
    (Nat.le_mul_of_pos_right s (by omega)).trans Nat.lt_two_pow_self.le
  have h2 : 1 + s * (q - 1) ≤ s * q := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; nlinarith
  exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) h2)

theorem threshold_le_aux {D d : ℕ} (hD : 1 ≤ D) (hs : s ≤ D) (hq : q ≤ D)
    (hG : denBound s q ≤ D ^ d) (hp : s ^ (s * q) ≤ D ^ d) :
    threshold s q ≤ 550 * D ^ (3 * d + 13) := by
  have mono : ∀ {a b : ℕ}, a ≤ b → D ^ a ≤ D ^ b := fun h => Nat.pow_le_pow_right hD h
  have hdev : devB s q ≤ 6 * D ^ 5 := by
    calc 6 * s ^ 3 * q ^ 2 ≤ 6 * D ^ 3 * D ^ 2 := by gcongr
      _ = 6 * D ^ 5 := by ring
  have hfreq : freqB s q ≤ 8 * D ^ (d + 6) := by
    calc denBound s q + s * devB s q + 1 ≤ D ^ d + D * (6 * D ^ 5) + 1 := by gcongr
      _ = D ^ d + 6 * D ^ 6 + D ^ 0 := by ring
      _ ≤ D ^ (d + 6) + 6 * D ^ (d + 6) + D ^ (d + 6) := by
        gcongr <;> omega
      _ = _ := by ring
  have hrest : restB s q ≤ 64 * D ^ (d + 10) := by
    calc 32 * s ^ 5 * q ^ 4 + 4 * (s * q) ^ 2 * freqB s q ≤
        32 * D ^ 5 * D ^ 4 + 4 * (D * D) ^ 2 * (8 * D ^ (d + 6)) := by gcongr
      _ = 32 * D ^ 9 + 32 * D ^ (d + 10) := by ring
      _ ≤ 32 * D ^ (d + 10) + 32 * D ^ (d + 10) := by
        gcongr; omega
      _ = _ := by ring
  have hloss : lossB s q ≤ 148 * D ^ (d + 12) := by
    calc s ^ 2 * (q * devB s q) + 2 * s ^ 3 * q ^ 3 + restB s q * s ^ 2 +
          s * q * (2 * devB s q + restB s q) ≤
        D ^ 2 * (D * (6 * D ^ 5)) + 2 * D ^ 3 * D ^ 3 + 64 * D ^ (d + 10) * D ^ 2 +
          D * D * (2 * (6 * D ^ 5) + 64 * D ^ (d + 10)) := by gcongr
      _ = 6 * D ^ 8 + 2 * D ^ 6 + 128 * D ^ (d + 12) + 12 * D ^ 7 := by ring
      _ ≤ 6 * D ^ (d + 12) + 2 * D ^ (d + 12) + 128 * D ^ (d + 12) + 12 * D ^ (d + 12) := by
        gcongr <;> omega
      _ = _ := by ring
  calc threshold s q = 400 * s ^ 3 * q ^ 4 + lossB s q * (q * denBound s q * s ^ (s * q)) +
        q * (denBound s q + 1) * denBound s q ^ 2 := rfl
    _ ≤ 400 * D ^ 3 * D ^ 4 + 148 * D ^ (d + 12) * (D * D ^ d * D ^ d) +
        D * (D ^ d + D ^ d) * (D ^ d) ^ 2 := by
      have := Nat.one_le_pow d D hD
      gcongr
    _ = 400 * D ^ 7 + 148 * D ^ (3 * d + 13) + 2 * D ^ (3 * d + 1) := by ring
    _ ≤ 400 * D ^ (3 * d + 13) + 148 * D ^ (3 * d + 13) + 2 * D ^ (3 * d + 13) := by
      gcongr <;> omega
    _ = _ := by ring

/-- The threshold is at most `2 ^ poly(sq)`. -/
theorem threshold_succ_le (hs : 1 ≤ s) (hq : 2 ≤ q) :
    threshold s q + 1 ≤ 2 ^ (13 * (s * q) ^ 2) := by
  have hd : 2 ≤ s * q := by nlinarith
  have h1 : s ≤ 2 ^ (s * q) :=
    (Nat.le_mul_of_pos_right s (by omega)).trans Nat.lt_two_pow_self.le
  have h2 : q ≤ 2 ^ (s * q) :=
    (Nat.le_mul_of_pos_left q (by omega)).trans Nat.lt_two_pow_self.le
  have h3 := threshold_le_aux (Nat.one_le_two_pow (n := s * q)) h1 h2 (denBound_le hs hq)
    (Nat.pow_le_pow_left h1 _)
  set d := s * q
  have h4 : 550 * (2 ^ d) ^ (3 * d + 13) + 1 ≤ 2 ^ 10 * (2 ^ d) ^ (3 * d + 13) := by
    have := Nat.one_le_pow (3 * d + 13) (2 ^ d) Nat.one_le_two_pow
    omega
  calc threshold s q + 1 ≤ 2 ^ 10 * (2 ^ d) ^ (3 * d + 13) := by omega
    _ = 2 ^ (10 + d * (3 * d + 13)) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem card_vectors_le (l n : ℕ) : (vectors l n).card ≤ (n + 1) ^ l := by
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]; simp

theorem card_covered_le (s q l : ℕ) :
    (univ.filter (Covered s q l)).card ≤ 2 ^ (s + l) ^ 3 := by
  have h1 : univ.filter (Covered s q l) ⊆ (powersetCard 3 univ).powerset := by
    intro T hT
    rw [mem_powerset]
    exact fun e he => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hT).2.1 e he⟩
  refine (card_le_card h1).trans ?_
  rw [card_powerset, card_powersetCard, card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_pow _ _)

/-- The list has at most `2 ^ poly(sq)` entries. -/
theorem card_entries_le (hs : 1 ≤ s) (hq : 2 ≤ q) :
    (entries s q).card ≤ 2 ^ (51641 * (s * q) ^ 15) := by
  have hd : 2 ≤ s * q := by nlinarith
  have hT := threshold_succ_le hs hq
  have hG := denBound_le hs hq
  have hG1 := denBound_pos (q := q) hs
  have hsd : s ≤ s * q := Nat.le_mul_of_pos_right s (by omega)
  have hsq : s ^ 5 * q ^ 4 ≤ (s * q) ^ 5 := by
    calc s ^ 5 * q ^ 4 ≤ s ^ 5 * q ^ 5 := by gcongr; omega
      _ = _ := by ring
  have hqG : q * denBound s q + 1 ≤ threshold s q + 1 := by
    have : q * denBound s q ≤ q * (denBound s q + 1) * denBound s q ^ 2 := by
      calc q * denBound s q ≤ q * (denBound s q + 1) * 1 := by rw [mul_one]; gcongr; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hG1)
    unfold threshold; omega
  set d := s * q with hdd
  have mono : ∀ {a b : ℕ}, a ≤ b → d ^ a ≤ d ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hvec : ∀ l ≤ 36 * d ^ 5, ∀ n, n + 1 ≤ threshold s q + 1 →
      (vectors l n).card ≤ 2 ^ (468 * d ^ 7) := by
    intro l hl n hn
    calc (vectors l n).card ≤ (n + 1) ^ l := card_vectors_le l n
      _ ≤ (2 ^ (13 * d ^ 2)) ^ l := Nat.pow_le_pow_left (hn.trans hT) _
      _ ≤ (2 ^ (13 * d ^ 2)) ^ (36 * d ^ 5) := Nat.pow_le_pow_right Nat.one_le_two_pow hl
      _ = _ := by rw [← pow_mul]; ring_nf
  have hray : ∀ l ≤ 36 * d ^ 5, (rayEntries s q l).card ≤
      2 ^ (50653 * d ^ 15) * (2 ^ (13 * d ^ 2) * (2 ^ d ^ 2 * (2 ^ (468 * d ^ 7) *
        2 ^ (468 * d ^ 7)))) := by
    intro l hl
    have h0 : (univ.filter (Covered s q l)).card ≤ 2 ^ (50653 * d ^ 15) := by
      refine (card_covered_le s q l).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      have : s + l ≤ 37 * d ^ 5 := by
        have := Nat.le_self_pow (show 5 ≠ 0 by norm_num) d
        omega
      calc (s + l) ^ 3 ≤ (37 * d ^ 5) ^ 3 := Nat.pow_le_pow_left this _
        _ = _ := by ring
    have h1 : (range (threshold s q + 1)).card ≤ 2 ^ (13 * d ^ 2) := by rwa [card_range]
    have h2 : (Icc 1 (denBound s q)).card ≤ 2 ^ d ^ 2 := by
      rw [Nat.card_Icc, Nat.add_sub_cancel, pow_two, pow_mul]; exact hG
    refine (card_biUnion_le_card_mul _ _ _ fun T _ => ?_).trans (Nat.mul_le_mul_right _ h0)
    refine (card_biUnion_le_card_mul _ _ _ fun m₀ hm₀ => ?_).trans (Nat.mul_le_mul_right _ h1)
    refine (card_biUnion_le_card_mul _ _ _ fun g hg => ?_).trans (Nat.mul_le_mul_right _ h2)
    refine (card_biUnion_le_card_mul _ _ _ fun x _ => ?_).trans (Nat.mul_le_mul_right _
      (hvec l hl _ (by have := mem_range.1 hm₀; omega)))
    refine card_image_le.trans (hvec l hl _ (le_trans ?_ hqG))
    have := Nat.mul_le_mul_left q (mem_Icc.1 hg).2
    omega
  have h1 : 36 * s ^ 5 * q ^ 4 ≤ 36 * d ^ 5 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsq
  have h2 : 36 * s ^ 5 * q ^ 4 + 1 ≤ 2 ^ (36 * d ^ 5) :=
    (Nat.succ_le_succ h1).trans Nat.lt_two_pow_self
  have h3 : ((range (36 * s ^ 5 * q ^ 4 + 1)).biUnion (rayEntries s q)).card ≤
      2 ^ (51640 * d ^ 15) := by
    refine (card_biUnion_le_card_mul _ _ _ fun l hl => hray l (by
      have := mem_range.1 hl; omega)).trans ?_
    rw [card_range]
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    simp only [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have a1 := mono (show 5 ≤ 15 by norm_num)
    have a2 := mono (show 2 ≤ 15 by norm_num)
    have a3 := mono (show 7 ≤ 15 by norm_num)
    omega
  have h4 : ((range (threshold s q + 1)).image fun m => (⟨m, 0, 0, 0, E s q m⟩ : Entry)).card ≤
      2 ^ (51640 * d ^ 15) := by
    refine card_image_le.trans ?_
    rw [card_range]
    refine hT.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have a2 := mono (show 2 ≤ 15 by norm_num)
    omega
  calc (entries s q).card ≤ 2 ^ (51640 * d ^ 15) + 2 ^ (51640 * d ^ 15) :=
        (card_union_le _ _).trans (Nat.add_le_add h4 h3)
    _ = 2 ^ (51640 * d ^ 15 + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
      have := Nat.one_le_pow 15 d (by omega); omega)

end FullStarMatching
