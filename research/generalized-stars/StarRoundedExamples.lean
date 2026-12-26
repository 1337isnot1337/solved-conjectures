import StarTwentyThree
import StarSixtyFour
import StarRoundedCliques

/-!
# Explicit rounded maxima for four-sets and for cliques of triples

On 23 points each point belongs to five full blocks and two uncovered
pairs, giving 5 × 4 = 20 incidences with four-sets. On 64 points each
point belongs to twelve full blocks and one short block, giving
12 × 10 + 1 = 121 incidences. Dividing the totals by four gives the
same maxima for four-cliques in triples under the pair degree bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {t m : ℕ}

/-- Apply the two shadow constructions to the same rounded block family. -/
private theorem pair_optima (blocks : ∃ B : Finset (Finset A), RoundedBlocks univ B 1 t 4)
    (fit : 4 ≤ 1+1+t) (value : Fintype.card A * rounded (Fintype.card A-1) (t+1) 3 = m * 4) :
    IsGreatest {a : ℕ | ∃ E : Finset (Finset A), Uniform E 4 ∧ ShortLinks E 2 t ∧
      E.card = a} m ∧
    IsGreatest {a : ℕ | ∃ H : Finset (Finset A), Uniform H 3 ∧
      (∀ P : Finset A, P.card = 2 → linkDegree H P ≤ t) ∧ (cliques H 2 4).card = a} m := by
  obtain ⟨B, d⟩ := blocks
  have upper {E : Finset (Finset A)} (u : Uniform E 4) (cap : ShortLinks E 2 t) :
      E.card ≤ m := by
    have count := ShortLinks.rounded_bound (i := 1) cap u (by decide)
    rw [Nat.choose_one_right, Nat.choose_one_right] at count
    exact Nat.le_of_mul_le_mul_right (count.trans_eq value) (by decide)
  constructor
  · constructor
    · obtain ⟨u, cap, _, eq⟩ := d.attain (by decide) fit
      rw [card_univ, Nat.choose_one_right, Nat.choose_one_right] at eq
      exact ⟨_, u, cap, Nat.eq_of_mul_eq_mul_right (by decide) (eq.trans value)⟩
    rintro a ⟨E, u, cap, rfl⟩
    exact upper u cap
  constructor
  · obtain ⟨u, degree, eq⟩ := d.attain_cliques (j := 2) (by decide) fit
      (by decide) (by decide) (.inl rfl)
    rw [Nat.choose_one_right, Nat.choose_one_right] at eq
    change ∀ P : Finset A, P.card = 2 → linkDegree _ P ≤ t.choose 1 at degree
    simp only [Nat.choose_one_right] at degree
    exact ⟨_, u, degree, Nat.eq_of_mul_eq_mul_right (by decide) (eq.trans value)⟩
  rintro a ⟨H, _, degree, rfl⟩
  exact upper (cliques_uniform H 2 4) (cliques_short degree 4)

/-- At most three other vertices in the support through each pair. -/
theorem twenty_three_links :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (ZMod 23)), Uniform E 4 ∧ ShortLinks E 2 3 ∧
      E.card = m} 115 :=
  (pair_optima (m := 115) twenty_three_blocks (by decide) (by rw [ZMod.card]; decide)).1

/-- Triples with each pair in at most three edges. -/
theorem twenty_three_cliques :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (ZMod 23)), Uniform H 3 ∧
      (∀ P : Finset (ZMod 23), P.card = 2 → linkDegree H P ≤ 3) ∧ (cliques H 2 4).card = m} 115 :=
  (pair_optima (m := 115) twenty_three_blocks (by decide) (by rw [ZMod.card]; decide)).2

/-- At most four other vertices in the support through each pair. -/
theorem sixty_four_links :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (ZMod 8 × ZMod 8)), Uniform E 4 ∧ ShortLinks E 2 4 ∧
      E.card = m} 1936 :=
  (pair_optima (m := 1936) sixty_four_blocks (by decide)
    (by rw [Fintype.card_prod, ZMod.card]; decide)).1

/-- Triples with each pair in at most four edges. -/
theorem sixty_four_cliques :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (ZMod 8 × ZMod 8)), Uniform H 3 ∧
      (∀ P : Finset (ZMod 8 × ZMod 8), P.card = 2 → linkDegree H P ≤ 4) ∧
      (cliques H 2 4).card = m} 1936 :=
  (pair_optima (m := 1936) sixty_four_blocks (by decide)
    (by rw [Fintype.card_prod, ZMod.card]; decide)).2

end Stars
