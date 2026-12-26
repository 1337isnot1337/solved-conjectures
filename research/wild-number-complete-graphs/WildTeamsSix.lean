import WildTeamsCharge
import WildTeamsSeven

/-!
# Six internal colours

The table input here concerns the case of two internal endpoints per
mixed colour. The three-exception result is needed only for the final
prescribed-deletion statement.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype V]
  {F : Factorization V C} {R : Finset V} {z : V}

private theorem inside_red (nv : Fintype.card V = 16) (tables : F.TeamTables 2)
    (h : F.FourMixed R 2) (hz : z ∈ R) : F.ManyLayouts z 26 := by
  obtain ⟨a, b, c, B, D, q⟩ := inside_anchor nv h hz
  obtain ⟨L, t⟩ := tables R h _ _ _ _ q.toTeamQuartet
  obtain ⟨S, _, size, good⟩ := q.survivors nv h t
  exact ⟨S, size, good⟩

/-- In the four-exception case at least 26 distinct partitions survive
for every prescribed root. -/
theorem six_inside_layouts (nv : Fintype.card V = 16) (tables : F.TeamTables 2)
    (h : F.FourMixed R 2) (z : V) : F.ManyLayouts z 26 := by
  by_cases hz : z ∈ R
  · exact inside_red nv tables h hz
  exact inside_red nv tables (h.flip nv) (mem_compl.mpr hz)

/-- Conditional six-inside theorem from the earlier
three-exception theorem and the overlap table for this mixed pattern. -/
theorem six_inside (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (prior : F.FewMixedWins) (tables : F.TeamTables 2) (sz : R.card = 8)
    (many : 6 ≤ (F.insideTeam R).card) (z : V) : F.Winning z := by
  rcases F.team_cases nc sz (Or.inr many) with few | h | h
  · exact prior R sz few z
  · have low : (F.insideTeam R).card = 4 := h.inside
    omega
  exact (six_inside_layouts nv tables h z).winning nv (by decide)

end WildFour.Factorization
