import StarRankPuncture
import StarFortyEight

/-!
# Six-cliques in 4-uniform hosts on 48 points

The 48 points are the nonzero elements of Fin 49. With pair degrees at
most ten, the residual rank condition is 10 + choose(2,2) < 2 choose(4,2).
The rounded count is 43 six-cliques through each surviving point at
equality, giving 48 times 43 divided by six. The extremal hosts are
precisely the punctured 4-shadows of Steiner systems S(2,7,49).
-/

namespace Stars
open Finset

variable {H : Finset (Finset (Fin 49))}

private theorem rank_gap_four : HostRankGap 4 2 5 := by
  unfold HostRankGap HostRankRoom
  decide

/-- Classification of all equality hosts, including all their edges. -/
theorem forty_eight_rank_cliques_iff :
    (Uniform H 4 ∧ (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = 344) ↔
    ∃ D, IsSteiner D 2 7 ∧ H = puncture D 0 4 := by
  have classify := punctured_rank_cliques_iff (H := H) (i := 1) (j := 3) (r := 6) (t := 5)
    0 (by decide) (by decide) (by decide) (by decide) rank_gap_four
    (by rw [Fintype.card_fin])
  rw [Fintype.card_fin] at classify
  rw [show (cliques H 3 6).card = 344 ↔ (cliques H 3 6).card * 6 = 2064 by omega]
  exact classify

/-- The extremal hosts coincide with the 1800-edge extremizers of
the pair-support problem on the same ground set. -/
theorem forty_eight_rank_cliques_iff_links :
    (Uniform H 4 ∧ (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = 344) ↔
    (Uniform H 4 ∧ ShortLinks H 2 5 ∧ (∀ e ∈ H, 0 ∉ e) ∧ H.card = 1800) := by
  have classify := punctured_iff (E := H) (i := 1) (r := 4) (t := 5)
    0 (by decide) (by decide) (by rw [Fintype.card_fin])
  rw [Fintype.card_fin] at classify
  rw [forty_eight_rank_cliques_iff, show H.card = 1800 ↔ H.card * 4 = 7200 by omega]
  exact classify.symm

/-- The maximum number of six-cliques in a 4-uniform family on the
48 nonzero points with pair degrees at most ten. -/
theorem forty_eight_rank_cliques :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin 49)), Uniform H 4 ∧
      (∀ P : Finset (Fin 49), P.card = 2 → linkDegree H P ≤ 10) ∧
      (∀ e ∈ H, 0 ∉ e) ∧ (cliques H 3 6).card = m} 344 := by
  constructor
  · obtain ⟨E, witness⟩ := forty_eight_links.1
    exact ⟨E, forty_eight_rank_cliques_iff_links.mpr witness⟩
  rintro m ⟨H, _, degree, out, rfl⟩
  have bound := cliques_rounded_avoid_of_room (H := H) (i := 1) (j := 3)
    (r := 6) (t := 5) (D := 10) 0 out degree (by decide) (by decide) (by decide)
    (by decide) rank_gap_four
  rw [Fintype.card_fin] at bound
  change (cliques H 3 6).card * 6 ≤ 2064 at bound
  omega

end Stars
