import Conjectures.MisereDominationGame.Heap

namespace MisereDominationGame

theorem HB_O1a (R : Sm) (g : ℕ) (hg : g = 1 ∨ g = 5) (hS : (R + sig g).S % 2 = 1)
    (href : refP (R + sig g)) : isP (R + sig (g - 1)) := by
  rcases href with href | href
  · apply isP_of_P2; prep2; gsig g; gsig (g - 1); crunch
  · apply isP_of_P3; prep2; gsig g; gsig (g - 1); crunch

theorem HB_O1b (R : Sm) (h : ℕ) (hR : Inv R) (hodd : h % 2 = 1) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (href : refP (R + sig h))
    (hc : (R + sig h).W % 2 = 1 ∨ (sig h).E + 1 ≤ (R + sig h).W) :
    isP (R + sig (h - 1)) := by
  rcases href with href | href
  · apply isP_of_P2; prep2; gsig h; gsig (h - 1); crunch
  · apply isP_of_P3; prep2; gsig h; gsig (h - 1); crunch

theorem HB_O1c (R : Sm) (h : ℕ) (hR : Inv R) (hodd : h % 2 = 1) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (hK : 2 ≤ (R + sig h).K) (_hE : (R + sig h).E ≤ (R + sig h).W + 1)
    (hW : (R + sig h).W % 2 = 0) (he : (sig h).E = (R + sig h).W + 1) :
    4 ≤ h ∧ P3 (R + (sig 1 + sig (h - 4))) := by
  prep2; gsig h; gsig 1; gsig (h - 4); crunch

theorem HB_O2 (R : Sm) (p q : ℕ) (hR : Inv R) (hS : (R + sig p + sig q).S % 2 = 1)
    (hW : (R + sig p + sig q).W % 2 = 0) (hq : (sig q).K = 1)
    (hpE : (R + sig p + sig q).W + 3 ≤ (sig p).E) :
    (q % 2 = 0 → P2 (R + sig p + sig (q - 1))) ∧
    (q % 2 = 1 → 3 ≤ q ∧ P2 (R + sig p + (sig (q - 3) + sig 0))) := by
  constructor
  · intro hq2; prep2; gsig p; gsig q; gsig (q - 1); crunch
  · intro hq2; rw [sig_zero, add_zero]; prep2; gsig p; gsig q; gsig (q - 3); crunch

theorem HB_O3ab (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 1)
    (hW : (R + sig q).W % 2 = 1) (hK : 2 ≤ (R + sig q).K) (hq : (sig q).K = 1)
    (hqE : (sig q).E = (R + sig q).W + 2) :
    (q % 2 = 1 → P2 (R + sig (q - 1))) ∧ (q % 2 = 0 → P3 (R + sig (q - 1))) := by
  constructor
  · intro hq2; prep2; gsig q; gsig (q - 1); crunch
  · intro hq2; prep2; gsig q; gsig (q - 1); crunch

theorem HB_O3c (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 1)
    (hW : (R + sig q).W % 2 = 1) (hq : (sig q).K = 1)
    (hRE : R.E ≤ (R + sig q).W) (hqE : (sig q).E ≤ (R + sig q).W)
    (hc : 2 ≤ (sig q).W ∨ 2 ≤ R.K) :
    (q % 2 = 0 → P3 (R + sig (q - 1))) ∧
    (q % 2 = 1 → 3 ≤ q ∧ P3 (R + (sig (q - 3) + sig 0))) := by
  constructor
  · intro hq2; prep2; gsig q; gsig (q - 1); crunch
  · intro hq2; rw [sig_zero, add_zero]; prep2; gsig q; gsig (q - 3); crunch

theorem HB_O4big (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (h14 : 14 ≤ h)
    (hS : (R + sig h).S % 2 = 1)
    (hN : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E)) :
    (h % 2 = 0 → P2 (R + sig (h - 1))) ∧
    (h % 2 = 1 → P2 (R + (sig (h - 3) + sig 0))) := by
  constructor
  · intro hq2; prep2; gsig h; gsig (h - 1); crunch
  · intro hq2; rw [sig_zero, add_zero]; prep2; gsig h; gsig (h - 3); crunch


theorem HB_O4 (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 1) (hN : ¬ refP (R + sig h)) : ∃ C, Opt h C ∧ isP (R + C) := by
  by_cases h13 : h ≤ 13
  · interval_cases h
    · exfalso; small
    · exfalso; small
    · exact ⟨sig 0, opt2 (by norm_num), by small⟩
    · exact ⟨sig 1, opt2 (by norm_num), by small⟩
    · exfalso; small
    · exfalso; small
    · exact ⟨sig 4, opt2 (by norm_num), by small⟩
    · exact ⟨sig 5, opt2 (by norm_num), by small⟩
    · exact ⟨sig 2 + sig 3, opt3 2 3 (by norm_num), by small⟩
    · exact ⟨sig 3 + sig 3, opt3 3 3 (by norm_num), by small⟩
    · exfalso; exact hN (by small)
    · exact ⟨sig 10, opt1 (by norm_num), by small⟩
    · exact ⟨sig 3 + sig 6, opt3 3 6 (by norm_num), by small⟩
    · exact ⟨sig 10 + sig 0, opt3 10 0 (by norm_num), by small⟩
  · have hN' : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E) := by
      intro hc; apply hN
      have := hR; simp only [Inv, IN] at this
      simp only [refP, Sm.add_K, Sm.add_W, Sm.add_E]; omega
    have key := HB_O4big R h hR hRK (by omega) hS hN'
    rcases Nat.mod_two_eq_zero_or_one h with he | ho
    · exact ⟨sig (h - 1), opt1 (by omega), isP_of_P2 (key.1 he)⟩
    · exact ⟨sig (h - 3) + sig 0, opt3 (h - 3) 0 (by omega), isP_of_P2 (key.2 ho)⟩

end MisereDominationGame
