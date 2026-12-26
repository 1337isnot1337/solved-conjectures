import WildMixedPrice

/-!
# At most four mixed colours

The prior theorem for at most three mixed colours and the overlap
tables for the two extremal cases remain external. The new inputs
are the local selection and price checks for the middle case.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  {F : Factorization V C} {R : Finset V} {z : V} {test : PriceTest}

theorem MiddleTeams.survivor (h : F.MiddleTeams R) (nv : Fintype.card V = 16)
    (hz : z ∈ R) (select : MixedRow.Selection V C test) (prices : F.MixedPrices test) :
    ∃ a b c P, F.MixedAnchor R z a b c ∧ TeamLayout R z a b c P ∧ F.Surviving z P := by
  obtain ⟨a, b, c, q, pass⟩ := h.anchor nv hz select
  obtain ⟨P, layout, good⟩ := (prices R h z a b c q (q.multiplicities h) (q.query h pass)).survivor
  exact ⟨a, b, c, P, q, layout, good⟩

/-- In the five-inside, six-across case only the two new checks are needed. -/
theorem MiddleTeams.winning (h : F.MiddleTeams R) (nv : Fintype.card V = 16)
    (select : MixedRow.Selection V C test) (prices : F.MixedPrices test) (z : V) :
    F.Winning z := by
  by_cases hz : z ∈ R
  · obtain ⟨_, _, _, _, _, _, good⟩ := h.survivor nv hz select prices
    exact F.winning_of_surviving nv good
  obtain ⟨_, _, _, _, _, _, good⟩ := (h.flip nv).survivor nv (mem_compl.mpr hz) select prices
  exact F.winning_of_surviving nv good

omit [Fintype V] [DecidableEq C] in
theorem team_number (F : Factorization V C) (R : Finset V) (nc : Fintype.card C = 15) :
    (F.insideTeam R).card + (F.acrossTeam R).card + (F.mixedTeam R).card = 15 := by
  have count := F.team_sum R (fun _ => 1)
  simpa [nc] using count.symm

/-- Conditional prescribed-deletion result in the mixed-colour form. -/
theorem at_most_four_mixed (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (prior : F.FewMixedWins) (across : F.TeamTables 6) (inside : F.TeamTables 2)
    (select : MixedRow.Selection V C test) (prices : F.MixedPrices test) (sz : R.card = 8)
    (few : (F.mixedTeam R).card ≤ 4) (z : V) : F.Winning z := by
  by_cases old : (F.mixedTeam R).card ≤ 3
  · exact prior R sz old z
  by_cases seven : 7 ≤ (F.acrossTeam R).card
  · exact seven_across nv nc prior across sz seven z
  by_cases six : 6 ≤ (F.insideTeam R).card
  · exact six_inside nv nc prior inside sz six z
  have count := F.team_number R nc
  have h : F.MiddleTeams R := ⟨sz, by omega, by omega, by omega⟩
  exact h.winning nv select prices z

/-- If at least eleven colours are entirely inside or entirely across
the two teams, ten wild edges suffice after any prescribed deletion,
subject to the earlier result and four stated finite inputs. -/
theorem eleven_regular (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (prior : F.FewMixedWins) (across : F.TeamTables 6) (inside : F.TeamTables 2)
    (select : MixedRow.Selection V C test) (prices : F.MixedPrices test) (sz : R.card = 8)
    (many : 11 ≤ (F.insideTeam R).card + (F.acrossTeam R).card) (z : V) : F.Winning z := by
  have count := F.team_number R nc
  exact at_most_four_mixed nv nc prior across inside select prices sz (by omega) z

end WildFour.Factorization
