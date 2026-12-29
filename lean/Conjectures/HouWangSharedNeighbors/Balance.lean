import Conjectures.HouWangSharedNeighbors.Losses
import Conjectures.HouWangSharedNeighbors.Stability

/-!
# The balance of gains and losses

For a family of at least the size of `meet r W`, the number of bad points is bounded, and each bad
point and each absent pair inside `W` costs `C(n, r-2)` up to lower order.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- A power is negligible against a later binomial coefficient. -/
lemma pow_lt_choose (K s a : ℕ) : ∃ n₀, ∀ n ≥ n₀, K * n ^ s < (n - a).choose (s + 1) := by
  obtain ⟨K₀, n₀, hK, h⟩ := pow_le_mul_choose (s + 1) a
  refine ⟨n₀ + K * K₀ + 1, fun n hn => ?_⟩
  have h1 := h n (by omega)
  rw [pow_succ] at h1
  have h2 : 0 < n ^ s := Nat.pow_pos (by omega)
  have h3 : n ^ s * (K * K₀ + 1) ≤ n ^ s * n := Nat.mul_le_mul_left _ (by omega)
  by_contra hcon; push Not at hcon
  have h4 := Nat.mul_le_mul_left K₀ hcon
  nlinarith

variable {n r L : ℕ} {F : Family n} {W : Finset (Fin n)}

lemma count_split (hr : ∀ E ∈ F, E.card = r) :
    F.card + (miss r F W).card = (offGood F L W).card + (offBad F L W).card + (meet r W).card := by
  have h1 := card_filter_add_card_filter_not (s := F) (fun E => Disjoint E W)
  have h2 := card_filter_add_card_filter_not (s := F.filter fun E => Disjoint E W)
    (fun E => 2 ≤ (E ∩ goods F L W).card)
  rw [filter_filter, filter_filter] at h2
  have h3 : F.filter (fun E => ¬ Disjoint E W) = F ∩ meet r W := by
    ext E; simp only [mem_filter, mem_inter, meet, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun h => ⟨h.1, hr E h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h4 := card_sdiff_add_card_inter (meet r W) F
  rw [inter_comm, ← h3] at h4
  simp only [offGood, offBad, miss]
  omega

/-- **Balance.** -/
theorem balance (r m L q U : ℕ) (hr : 4 ≤ r) : ∃ M, 2 ≤ M ∧ ∀ C₁, ∃ n₀ C₃ z₁, ∀ n ≥ n₀,
    ∀ (F : Family n) (W : Finset (Fin n)), (∀ E ∈ F, E.card = r) → W.card = q →
      (∀ X, (prsIn (richG F L) X).card ≤ m * X.card) → M * (n - (goods F L W).card) ≤ n →
      (offGood F L W).card ≤ U * n.choose (r - 2) + C₁ * n ^ (r - 3) →
      (meet r W).card ≤ F.card → (bad F L W).card ≤ z₁ ∧
        F.card + ((bad F L W).card + (W.powersetCard 2 \ richIn F L W).card) * n.choose (r - 2) ≤
          (meet r W).card + (offGood F L W).card + C₃ * n ^ (r - 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 4 := ⟨r - 4, by omega⟩
  rw [show t + 4 - 2 = t + 2 by omega, show t + 4 - 3 = t + 1 by omega]
  obtain ⟨K, n₁, hK, hpow⟩ := pow_le_mul_choose (t + 2) (q + 1)
  obtain ⟨n₂, hsm⟩ := pow_lt_choose (4 * L) (t + 1) (q + 1)
  set z₁ := 4 * (t + 4) * (U + 1) * K with hz₁
  set h₀ := q.choose 2 with hh₀
  refine ⟨4 * (t + 4) * (L + m) * K + 2, by omega, fun C₁ => ?_⟩
  refine ⟨n₁ + n₂ + C₁ + 1, ((z₁ + h₀) * L + z₁ * z₁) + (z₁ + h₀) * (q + 1) +
    2 * (L + m) * z₁ ^ (t + 2), z₁, fun n hn F W hrF hW hsp hgood hoG hD => ?_⟩
  set z := (bad F L W).card with hz
  set h := (W.powersetCard 2 \ richIn F L W).card with hh
  have hsplit := count_split (L := L) (W := W) hrF
  have hoB := offBad_card hrF hr (hsp (bad F L W))
  obtain ⟨hm1, hm2⟩ := miss_card (L := L) (W := W) hrF (by omega)
  rw [← hz, show t + 4 - 2 = t + 2 by omega] at hoB
  rw [hW, ← hz, show t + 4 - 2 = t + 2 by omega, show t + 4 - 3 = t + 1 by omega] at hm1 hm2
  set D := (n - (q + 1)).choose (t + 2) with hDdef
  have hzn : (4 * (t + 4) * (L + m) * K + 2) * z ≤ n := by
    refine (Nat.mul_le_mul_left _ ?_).trans hgood
    have := bad_card (F := F) (L := L) (W := W); omega
  have hn0 : 0 < n := by omega
  have hnK := hpow n (by omega)
  rw [← hDdef] at hnK
  have hsmall := hsm n (by omega)
  rw [show t + 1 + 1 = t + 2 by omega, ← hDdef] at hsmall
  have hD0 : 0 < D := by omega
  set oB := (offBad F L W).card with hoBd
  set oG := (offGood F L W).card with hoGd
  set ms := (miss (t + 4) F W).card with hms
  have hmo : ms ≤ oG + oB := by omega
  -- the bad members are few
  have a1 : 2 * (t + 4) * oB ≤ z * D := by
    have hzz : z ≤ n := by
      have : z ≤ (4 * (t + 4) * (L + m) * K + 2) * z := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have e1 : (4 * (t + 4) * (L + m) * K + 2) * (n * z ^ (t + 2)) ≤ z * n ^ (t + 2) := by
      calc _ = n * z ^ (t + 1) * ((4 * (t + 4) * (L + m) * K + 2) * z) := by rw [pow_succ]; ring
        _ ≤ n * z ^ (t + 1) * n := Nat.mul_le_mul_left _ hzn
        _ = z * (n * n * z ^ t) := by rw [pow_succ]; ring
        _ ≤ z * (n * n * n ^ t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hzz _))
        _ = _ := by rw [pow_add]; ring
    have e2 : (4 * (t + 4) * (L + m) * K + 2) * (2 * (t + 4) * oB) ≤
        (4 * (t + 4) * (L + m) * K + 2) * (z * D) := by
      calc _ ≤ (4 * (t + 4) * (L + m) * K + 2) *
              (2 * (t + 4) * (2 * (L + m) * (n * z ^ (t + 2)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hoB)
        _ = 4 * (t + 4) * (L + m) * ((4 * (t + 4) * (L + m) * K + 2) * (n * z ^ (t + 2))) := by ring
        _ ≤ 4 * (t + 4) * (L + m) * (z * n ^ (t + 2)) := Nat.mul_le_mul_left _ e1
        _ ≤ 4 * (t + 4) * (L + m) * (z * (K * D)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnK)
        _ = (4 * (t + 4) * (L + m) * K) * (z * D) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left e2 (by omega)
  have a2 : 4 * (z * (L * n ^ (t + 1))) ≤ z * D := by
    calc _ = z * (4 * L * n ^ (t + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall.le
  have a3 : z * D ≤ 4 * (t + 4) * oG := by
    have e1 := Nat.mul_le_mul_left (t + 4) hmo
    rw [mul_add] at e1
    have e2 : 2 * (t + 4) * oB = 2 * ((t + 4) * oB) := by ring
    have e3 : 4 * (t + 4) * oG = 4 * ((t + 4) * oG) := by ring
    rw [e2] at a1; rw [e3]; omega
  have hoG' : oG ≤ (U + 1) * n ^ (t + 2) := by
    have e1 := Nat.mul_le_mul_left U (Nat.choose_le_pow n (t + 2))
    have e2 : C₁ * n ^ (t + 1) ≤ n * n ^ (t + 1) := Nat.mul_le_mul_right _ (by omega)
    have e3 : n * n ^ (t + 1) = n ^ (t + 2) := by rw [pow_succ n (t + 1)]; ring
    rw [add_mul, one_mul]; omega
  have hzz : z ≤ z₁ := by
    refine Nat.le_of_mul_le_mul_right (c := D) ?_ hD0
    calc _ ≤ 4 * (t + 4) * oG := a3
      _ ≤ 4 * (t + 4) * ((U + 1) * (K * D)) :=
          Nat.mul_le_mul_left _ (hoG'.trans (Nat.mul_le_mul_left _ hnK))
      _ = _ := by rw [hz₁]; ring
  refine ⟨hzz, ?_⟩
  have hhh : h ≤ h₀ := by
    refine (card_le_card sdiff_subset).trans ?_
    rw [card_powersetCard, hW]
  have b1 : oB ≤ 2 * (L + m) * z₁ ^ (t + 2) * n ^ (t + 1) := by
    calc oB ≤ 2 * (L + m) * (n * z ^ (t + 2)) := hoB
      _ ≤ 2 * (L + m) * (n ^ (t + 1) * z₁ ^ (t + 2)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hzz _))
          exact Nat.le_self_pow (by omega) n
      _ = _ := by ring
  have b2 : (z + h) * n.choose (t + 2) ≤ (z + h) * D + (z₁ + h₀) * (q + 1) * n ^ (t + 1) := by
    calc _ ≤ (z + h) * (D + (q + 1) * n ^ (t + 1)) :=
          Nat.mul_le_mul_left _ (choose_shift n (q + 1) (t + 1))
      _ = (z + h) * D + (z + h) * ((q + 1) * n ^ (t + 1)) := by ring
      _ ≤ (z + h) * D + (z₁ + h₀) * ((q + 1) * n ^ (t + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add hzz hhh)) _
      _ = _ := by ring
  have b3 : ((z + h) * L + z * z) * n ^ (t + 1) ≤ ((z₁ + h₀) * L + z₁ * z₁) * n ^ (t + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hzz hhh))
      (Nat.mul_le_mul hzz hzz))
  have b4 : (((z₁ + h₀) * L + z₁ * z₁) + (z₁ + h₀) * (q + 1) + 2 * (L + m) * z₁ ^ (t + 2)) *
      n ^ (t + 1) = ((z₁ + h₀) * L + z₁ * z₁) * n ^ (t + 1) + (z₁ + h₀) * (q + 1) * n ^ (t + 1) +
        2 * (L + m) * z₁ ^ (t + 2) * n ^ (t + 1) := by ring
  rw [← hh] at hm2
  rw [b4]
  omega

end

end HouWangSharedNeighbors
