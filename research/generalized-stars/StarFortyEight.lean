import StarDeletion
import Mathlib.Algebra.Field.ZMod

/-!
# Two sharp counts on 48 points

Remove zero from the affine plane on 49 points. At each surviving point
the seven other lines through it contribute 20 four-sets each, and the
shortened line contributes 10. The resulting 150 incidences per point
give 1800 four-sets, also realized as the four-cliques of the triples.
-/

namespace Stars
open Finset

/-- Equality in the affine-plane construction over the field of seven
elements supplies a Steiner system with 49 points and blocks of order 7. -/
private theorem plane_seven : ∃ B : Finset (Finset (Fin 49)), IsSteiner B 2 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have top : linkMaximum 4 49 2 5 = 1960 :=
    plane_maximum (q := 7) (ZMod 7) (ZMod.card _) (by decide) (by decide)
  apply (linkMaximum_eq_iff_steiner (n := 49) (i := 2) (r := 4) (t := 5)
    (by decide) (by decide)).mp
  rw [top]
  decide

private theorem deleted_plane {B : Finset (Finset (Fin 49))} (design : IsSteiner B 2 7) :
    let E := puncture B 0 4
    Uniform E 4 ∧ ShortLinks E 2 5 ∧ (∀ e ∈ E, 0 ∉ e) ∧ E.card = 1800 := by
  obtain ⟨u, cap, out, count⟩ := IsSteiner.deleted (i := 1) (r := 4) (t := 5)
    design 0 (by decide) (by decide)
  refine ⟨u, cap, out, ?_⟩
  rw [Fintype.card_fin] at count
  change (puncture B 0 4).card * 4 = 7200 at count
  omega

/-- The maximum number of four-sets when each pair has at most five
other vertices in its link support on the 48 nonzero points. -/
theorem forty_eight_links :
    IsGreatest {m : ℕ | ∃ E : Finset (Finset (Fin 49)), Uniform E 4 ∧ ShortLinks E 2 5 ∧
      (∀ e ∈ E, 0 ∉ e) ∧ E.card = m} 1800 := by
  constructor
  · obtain ⟨B, design⟩ := plane_seven
    exact ⟨puncture B 0 4, deleted_plane design⟩
  rintro m ⟨E, u, cap, out, rfl⟩
  have bound := ShortLinks.rounded_avoid (i := 1) cap u (by decide) 0 out
  rw [Fintype.card_fin] at bound
  change E.card * 4 ≤ 7200 at bound
  omega

/-- The maximum number of four-cliques in triples on the 48 nonzero
points when every pair has degree at most five. -/
theorem forty_eight_cliques :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin 49)), Uniform H 3 ∧
      (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 5) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 2 4).card = m} 1800 := by
  constructor
  · obtain ⟨B, design⟩ := plane_seven
    obtain ⟨u, deg, out, eq⟩ := IsSteiner.deleted_cliques (i := 1) (r := 4) (t := 5)
      design 0 (by decide) (by decide)
    exact ⟨_, u, deg, out, (congrArg card eq).trans (deleted_plane design).2.2.2⟩
  rintro m ⟨H, _, deg, out, rfl⟩
  exact forty_eight_links.2 ⟨_, cliques_uniform H 2 4, cliques_short deg 4,
    cliques_avoid (i := 1) 0 out (by decide), rfl⟩

end Stars
