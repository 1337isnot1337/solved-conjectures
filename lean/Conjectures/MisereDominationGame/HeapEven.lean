import Conjectures.MisereDominationGame.Heap

namespace MisereDominationGame

theorem HB_E2big (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0)
    (_h14 : 14 ≤ h) (hS : (R + sig h).S % 2 = 0)
    (hN : ¬ ((sig h).W % 2 = 1 ∧ (sig h).W + 4 ≤ (sig h).E)) :
    P2 (R + sig (h - 2)) := by
  prep2; gsig h; gsig (h - 2); crunch

theorem HB_E3a (R : Sm) (p : ℕ) (hR : Inv R) (hS : (R + sig p).S % 2 = 0)
    (hK : 2 ≤ (R + sig p).K) (hW : (R + sig p).W % 2 = 0)
    (hbig : (R + sig p).W + 5 ≤ (sig p).E) : P2 (R + sig (p - 2)) := by
  prep2; gsig p; gsig (p - 2); crunch

theorem HB_E3b (R : Sm) (p q : ℕ) (hR : Inv R) (hS : (R + sig p + sig q).S % 2 = 0)
    (hW : (R + sig p + sig q).W % 2 = 0) (hq : (sig q).K = 1)
    (hpE : (sig p).E = (R + sig p + sig q).W + 3) :
    P2 (R + sig p + sig (q - 2)) := by
  prep2; gsig p; gsig q; gsig (q - 2); crunch

theorem HB_E4a (R : Sm) (p : ℕ) (hR : Inv R) (hS : (R + sig p).S % 2 = 0)
    (hK : 2 ≤ (R + sig p).K) (hW : (R + sig p).W % 2 = 1) (hp : (sig p).K = 1)
    (hpE : (sig p).E = (R + sig p).W + 2) :
    P3 (R + sig (p - 2)) := by
  prep2; gsig p; gsig (p - 2); crunch

theorem HB_E4b (R : Sm) (q : ℕ) (hR : Inv R) (hS : (R + sig q).S % 2 = 0)
    (hW : (R + sig q).W % 2 = 1) (hq : (sig q).K = 1)
    (hRE : R.E ≤ (R + sig q).W) (hqE : (sig q).E ≤ (R + sig q).W)
    (hc : 2 ≤ (sig q).W ∨ 2 ≤ R.K) :
    P3 (R + sig (q - 2)) := by
  prep2; gsig q; gsig (q - 2); crunch

theorem HB_E1 (R : Sm) (h : ℕ) (hRK : R.K = 0) (hk : (sig h).K = 0) (h0 : h ≠ 0)
    (hS : (R + sig h).S % 2 = 0) : ∃ C, Opt h C ∧ isP (R + C) := by
  have hc := sig_SC h
  have : h = 1 ∨ h = 4 ∨ h = 5 := by simp only [SC] at hc; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨sig 0, opt1 (by norm_num), by small⟩
  · exact ⟨sig 0 + sig 1, opt3 0 1 (by norm_num), by small⟩
  · exact ⟨sig 4, opt1 (by norm_num), by small⟩

theorem HB_E2 (R : Sm) (h : ℕ) (hR : Inv R) (hRK : R.K = 0) (hk : (sig h).K = 1)
    (hS : (R + sig h).S % 2 = 0) (hN : ¬ isP (R + sig h)) : ∃ C, Opt h C ∧ isP (R + C) := by
  by_cases h13 : h ≤ 13
  · interval_cases h
    · exfalso; small
    · exfalso; small
    · exact ⟨sig 1, opt1 (by norm_num), by small⟩
    · exact ⟨sig 0 + sig 0, opt3 0 0 (by norm_num), by small⟩
    · exfalso; small
    · exfalso; small
    · exact ⟨sig 5, opt1 (by norm_num), by small⟩
    · exact ⟨sig 0 + sig 4, opt3 0 4 (by norm_num), by small⟩
    · exact ⟨sig 0 + sig 5, opt3 0 5 (by norm_num), by small⟩
    · exact ⟨sig 1 + sig 5, opt3 1 5 (by norm_num), by small⟩
    · exfalso; exact hN (by small)
    · exact ⟨sig 4 + sig 4, opt3 4 4 (by norm_num), by small⟩
    · exact ⟨sig 4 + sig 5, opt3 4 5 (by norm_num), by small⟩
    · exact ⟨sig 5 + sig 5, opt3 5 5 (by norm_num), by small⟩
  · refine ⟨sig (h - 2), opt2 (by omega), isP_of_P2 (HB_E2big R h hR hRK (by omega) hS ?_)⟩
    intro hc; apply hN; apply isP_of_P2
    have := hR; simp only [Inv, IN] at this
    simp only [P2, Sm.add_S, Sm.add_K, Sm.add_W, Sm.add_E] at hS ⊢; omega

end MisereDominationGame
