import Conjectures.ZanelloLevelInterval.Necessity
import Conjectures.ZanelloLevelInterval.MonomialLevel
import Conjectures.ZanelloLevelInterval.Counting
import Mathlib.Tactic.IntervalCases

/-!
# Gaps in socle degree four
-/

namespace ZanelloLevelInterval

variable (K : Type*) [Field K]

/-- The middle entry of a quartic level vector with these outer entries, when the numerical
argument applies. The number `s` is the dimension of the quadrics derived from the common space of
cubics. -/
theorem middle_of_quartic {k t p h : ℕ} (ht : 2 ≤ t) (hnum : NumericalStep 3 t k p)
    (hh : IsLevelVector K [1, t * p + k, h, p + t * k, t]) :
    ∃ s q, h = t * s + q ∧ s ≤ q ∧ q ≤ Nat.multichoose k 2 ∧
      (1 ≤ k → s + 2 ≤ Nat.multichoose k 2 → p + 2 * k ≤ Nat.multichoose k 3 + 1) := by
  obtain ⟨s, q, -, h2, h3⟩ := entries_of_outer (e := 3) (t := t) (k := k) (p := p) hh ht hnum
    rfl rfl rfl
  obtain ⟨h4, h5, h6⟩ := h2 2 2 rfl (by omega) (by omega)
  refine ⟨s 2, q 2, h4, h5, h6, fun hk hs => ?_⟩
  have h7 := h3 (k - 1) 1 (by omega) rfl hs
  rw [Nat.multichoose_one_right, Nat.multichoose_one_right] at h7
  omega

/-- The quartic level vectors given by a set of cubic monomials. -/
theorem quartic_of_monomials {k t p : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hp : 0 < p) (z : Fin k)
    {M : Finset (Fin k →₀ ℕ)} (hM : ∀ m ∈ M, m.degree = 3) (hcard : M.card = p)
    (h2 : (monos (Fin k) 2).erase (Finsupp.single z 2) ⊆ divs M 2) (P : Prop) {h : ℕ}
    (hP : P → Finsupp.single z 2 ∉ divs M 2 → h = t * (divs M 2).card + (divs M 2).card + 1)
    (hP' : ¬ (P ∧ Finsupp.single z 2 ∉ divs M 2) → h = t * (divs M 2).card + (divs M 2).card) :
    IsLevelVector K [1, t * p + k, h, p + t * k, t] := by
  have h1 : divs M 1 = monos (Fin k) 1 := divs_one hk z h2
  have hc1 : (divs M 1).card = k := by rw [h1, card_monos_fin, Nat.multichoose_one_right]
  have hc3 : (divs M 3).card = p := by rw [divs_self hM, hcard]
  have hz1 : Finsupp.single z 1 ∈ divs M 1 := by
    rw [h1, mem_monos, Finsupp.degree_single]
  refine isLevelHilbert_of_monomials K (e := 3) (t := t) hM (Finset.card_pos.1 (hcard ▸ hp)) ht z P
    rfl rfl (fun j hj => ?_) (fun i j hij hi hj hPt hzi hzj => ?_) fun i j hij hi hj hn => ?_
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 5 ≤ j by omega)]
    rfl
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 2 ∨ i = 3 ∧ j = 1 := by omega
    · exact absurd hz1 hzi
    · exact hP hPt hzi
    · exact absurd hz1 hzj
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 2 ∨ i = 3 ∧ j = 1 := by omega
    · rw [hc1, hc3]; exact add_comm _ _
    · exact hP' fun h => hn ⟨h.1, h.2, h.2⟩
    · rw [hc1, hc3]; rfl

/-- The value `(t + 1) (n - 1)`, or one more with a pure power. -/
theorem quartic_lower {k t p : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hp : 0 < p)
    (h1 : Nat.multichoose k 2 ≤ p + 1) (h2 : p + k ≤ Nat.multichoose k 3) (P : Prop) [Decidable P] :
    IsLevelVector K [1, t * p + k, (t + 1) * (Nat.multichoose k 2 - 1) + if P then 1 else 0,
      p + t * k, t] := by
  obtain ⟨M, hM, hcard, hdiv⟩ := exists_lower (⟨0, by omega⟩ : Fin k) h1 h2
  have hz : Finsupp.single (⟨0, by omega⟩ : Fin k) 2 ∈ monos (Fin k) 2 :=
    mem_monos.2 (Finsupp.degree_single _ _)
  have hc : (divs M 2).card = Nat.multichoose k 2 - 1 := by
    rw [hdiv, Finset.card_erase_of_mem hz, card_monos_fin]
  have hn : Finsupp.single (⟨0, by omega⟩ : Fin k) 2 ∉ divs M 2 := by
    rw [hdiv]; exact Finset.notMem_erase _ _
  refine quartic_of_monomials K hk ht hp _ hM hcard hdiv.ge P (fun h _ => ?_) fun h => ?_
  · rw [ite_eq_left h, hc]; ring
  · rw [ite_eq_right fun h' => h ⟨h', hn⟩, hc]; ring

/-- The value `(t + 1) n`. -/
theorem quartic_upper {k t p : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hp : 0 < p)
    (h1 : Nat.multichoose k 2 ≤ p) (h2 : p ≤ Nat.multichoose k 3) :
    IsLevelVector K [1, t * p + k, (t + 1) * Nat.multichoose k 2, p + t * k, t] := by
  obtain ⟨M, hM, hcard, hdiv⟩ := exists_upper h1 h2
  refine quartic_of_monomials K hk ht hp (⟨0, by omega⟩ : Fin k) hM hcard
    (by rw [hdiv]; exact Finset.erase_subset _ _) False (fun h => h.elim) fun _ => ?_
  rw [hdiv, card_monos_fin]
  ring

/-- **Longer gaps in socle degree four.** Write `n` for the number of quadratic monomials and `p`
for the number of cubic monomials minus `k`, in `k ≥ 3` variables. For
`2 ≤ t < (k + 1) (k + 2) / 6` exactly three middle entries occur with the outer entries
`1, t p + k, p + t k, t`. -/
theorem quartic_gap_iff {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (htk : 6 * t < (k + 1) * (k + 2))
    (h : ℕ) :
    IsLevelVector K [1, t * ((k + 2).choose 3 - k) + k, h, ((k + 2).choose 3 - k) + t * k, t] ↔
      h = (t + 1) * ((k + 1).choose 2 - 1) ∨ h = (t + 1) * (k + 1).choose 2 - t ∨
        h = (t + 1) * (k + 1).choose 2 := by
  have hn : (k + 1).choose 2 = Nat.multichoose k 2 := by rw [Nat.multichoose_eq]; rfl
  have hN : (k + 2).choose 3 = Nat.multichoose k 3 := by rw [Nat.multichoose_eq]; rfl
  rw [hn, hN]
  have e2 := two_mul_multichoose k
  have e3 := six_mul_multichoose k
  set n := Nat.multichoose k 2
  set N := Nat.multichoose k 3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hnk : n + (3 + l) ≤ N := by
    have : 6 * (n + (3 + l)) ≤ 6 * N := by rw [e3]; nlinarith [Nat.zero_le (l ^ 3)]
    omega
  have hn1 : 6 ≤ n := by
    have : 2 * 6 ≤ 2 * n := by rw [e2]; nlinarith
    omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show 3 + l ≤ N by omega)
  rw [hp, Nat.add_sub_cancel_left]
  constructor
  · intro hh
    have hnum : NumericalStep 3 t (3 + l) p := by
      refine numericalStep_of_le (by omega) ht ?_ fun α hα => ?_
      · have : 6 * ((3 + l) * t) < 6 * (3 + l + p) := by
          rw [← hp, e3]
          calc 6 * ((3 + l) * t) = (3 + l) * (6 * t) := by ring
            _ < (3 + l) * ((3 + l + 1) * (3 + l + 2)) := Nat.mul_lt_mul_of_pos_left htk (by omega)
            _ = _ := by ring
        omega
      · have e4 := six_mul_multichoose α
        have h1 : (α + 1) * (α + 2) ≤ (3 + l) * (3 + l + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (3 + l) * ((3 + l) * (3 + l + 1)) ≤ 6 * p := by
          have : 6 * (3 + l) + 6 * p = (3 + l) * (3 + l + 1) * (3 + l + 2) := by
            rw [← e3, hp]; ring
          nlinarith
        have : 6 * ((3 + l) * Nat.multichoose α 3) ≤ 6 * (p * α) := by
          calc 6 * ((3 + l) * Nat.multichoose α 3) = (3 + l) * (6 * Nat.multichoose α 3) := by ring
            _ = α * ((3 + l) * ((α + 1) * (α + 2))) := by rw [e4]; ring
            _ ≤ α * ((3 + l) * ((3 + l) * (3 + l + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
            _ ≤ α * (6 * p) := Nat.mul_le_mul_left _ h2
            _ = _ := by ring
        omega
    obtain ⟨s, q, h1, h2, h3, h4⟩ := middle_of_quartic K ht hnum hh
    have h5 : ¬ s + 2 ≤ n := fun h => by
      have := h4 (by omega) h
      omega
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hn', Nat.add_sub_cancel]
    have h6 : (t + 1) * (n' + 1) = t * n' + n' + t + 1 := by ring
    have h7 : (t + 1) * n' = t * n' + n' := by ring
    rw [h6, h7]
    obtain rfl | rfl : s = n' ∨ s = n' + 1 := by omega
    · omega
    · rw [mul_add, mul_one] at h1
      omega
  · have h1 : ∀ P : Prop, ∀ _ : Decidable P, _ := fun P _ =>
      quartic_lower K (k := 3 + l) (t := t) (p := p) (by omega) (by omega) (by omega)
        (by change n ≤ _; omega) (by change _ ≤ N; omega) P
    change ∀ P : Prop, ∀ _ : Decidable P, IsLevelVector K
      [1, t * p + (3 + l), (t + 1) * (n - 1) + _, p + t * (3 + l), t] at h1
    rintro (rfl | rfl | rfl)
    · simpa using h1 False inferInstance
    · have h2 := h1 True inferInstance
      have : (t + 1) * n - t = (t + 1) * (n - 1) + 1 := by
        obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [hn', Nat.add_sub_cancel, mul_add, mul_one]
        omega
      rw [this]
      simpa using h2
    · exact quartic_upper K (by omega) (by omega) (by omega) (by change n ≤ _; omega)
        (by change _ ≤ N; omega)

/-- **The failure of the Interval Conjecture for type two.** For every `k ≥ 3` put
`n = (k + 1).choose 2` and `p = (k + 1).choose 3 + (k - 1)`. Among the vectors
`(1, 2 p + k, h, p + 2 k, 2)` the values `h = 3 n - 2` and `h = 3 n` occur and `h = 3 n - 1` does
not. -/
theorem quartic_type_two {k : ℕ} (hk : 3 ≤ k) :
    IsLevelVector K [1, 2 * ((k + 1).choose 3 + (k - 1)) + k, 3 * (k + 1).choose 2 - 2,
        (k + 1).choose 3 + (k - 1) + 2 * k, 2] ∧
      IsLevelVector K [1, 2 * ((k + 1).choose 3 + (k - 1)) + k, 3 * (k + 1).choose 2,
        (k + 1).choose 3 + (k - 1) + 2 * k, 2] ∧
      ¬ IsLevelVector K [1, 2 * ((k + 1).choose 3 + (k - 1)) + k, 3 * (k + 1).choose 2 - 1,
        (k + 1).choose 3 + (k - 1) + 2 * k, 2] := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hn : (l + 1 + 1).choose 2 = Nat.multichoose (l + 1) 2 := by rw [Nat.multichoose_eq]; rfl
  have hN : (l + 1 + 1).choose 3 = Nat.multichoose l 3 := by rw [Nat.multichoose_eq]; rfl
  rw [hn, hN, Nat.add_sub_cancel]
  have e2 := two_mul_multichoose (l + 1)
  have e3 := six_mul_multichoose l
  have e4 := six_mul_multichoose (l + 1)
  have e5 := Nat.multichoose_succ_succ l 2
  have hl : 2 ≤ l := by omega
  set n := Nat.multichoose (l + 1) 2
  set p := Nat.multichoose l 3 + l with hp
  have hnp : n ≤ p := by
    have : 6 * n ≤ 6 * p := by
      rw [hp, mul_add, e3]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
      have : 6 * n = 3 * ((2 + m + 1) * (2 + m + 1 + 1)) := by rw [← e2]; ring
      rw [this]
      nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    omega
  have hn1 : 6 ≤ n := by
    have : 2 * 6 ≤ 2 * n := by rw [e2]; nlinarith
    omega
  have hpN : p + (l + 1) ≤ Nat.multichoose (l + 1) 3 := by
    rw [e5]
    have h1 : 2 * (l + 1) ≤ n := by
      have : 2 * (2 * (l + 1)) ≤ 2 * n := by rw [e2]; nlinarith
      omega
    change Nat.multichoose l 3 + l + (l + 1) ≤ Nat.multichoose l 3 + n
    omega
  refine ⟨?_, ?_, fun hh => ?_⟩
  · have h1 := quartic_lower K (k := l + 1) (t := 2) (p := p) (by omega) (by omega) (by omega)
      (by change n ≤ _; omega) hpN True
    have h2 : (2 + 1) * (n - 1) + (if True then 1 else 0) = 3 * n - 2 := by
      rw [ite_eq_left trivial]; omega
    change IsLevelVector K [1, 2 * p + (l + 1), (2 + 1) * (n - 1) + _, p + 2 * (l + 1), 2] at h1
    rwa [h2] at h1
  · exact quartic_upper K (k := l + 1) (t := 2) (p := p) (by omega) (by omega) (by omega) hnp
      (by omega)
  · have hmono : ∀ α, α < l + 1 → Nat.multichoose α 3 + (l + 1) < p + α := by
      intro α hα
      obtain rfl | hα' : α = l ∨ α + 1 ≤ l := by omega
      · omega
      · have h1 : 6 * Nat.multichoose (α + 1) 3 ≤ 6 * Nat.multichoose l 3 := by
          rw [six_mul_multichoose, e3]
          gcongr
        have h2 : Nat.multichoose (α + 1) 3 = Nat.multichoose α 3 + Nat.multichoose (α + 1) 2 :=
          Nat.multichoose_succ_succ α 2
        have h3 := two_mul_multichoose (α + 1)
        have h4 : (α + 1) * 2 ≤ (α + 1) * (α + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        have h5 : 1 ≤ α → 2 * 3 ≤ (α + 1) * (α + 1 + 1) := fun h =>
          Nat.mul_le_mul (by omega) (by omega)
        rcases Nat.eq_zero_or_pos α with rfl | h
        · have h6 : 6 * 4 ≤ 6 * Nat.multichoose l 3 := by
            rw [e3]
            calc 6 * 4 = 2 * (2 + 1) * (2 + 2) := rfl
              _ ≤ _ := by gcongr
          simp only [Nat.multichoose_zero_succ]
          omega
        · have := h5 h
          omega
    obtain ⟨s, q, h1, h2, h3, -⟩ := middle_of_quartic K le_rfl (numericalStep_two hmono) hh
    change q ≤ n at h3
    omega

/-- The displayed counterexample over every field. -/
theorem level_15_16_12_2 : IsLevelVector K [1, 15, 16, 12, 2] := (quartic_type_two K le_rfl).1

theorem level_15_18_12_2 : IsLevelVector K [1, 15, 18, 12, 2] := (quartic_type_two K le_rfl).2.1

theorem not_level_15_17_12_2 : ¬ IsLevelVector K [1, 15, 17, 12, 2] :=
  (quartic_type_two K le_rfl).2.2

end ZanelloLevelInterval
