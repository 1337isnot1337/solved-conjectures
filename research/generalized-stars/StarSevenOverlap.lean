import StarFourLocal

/-!
# Intersections among three four-cliques through one vertex

At degree seven, any one of three cliques through a common vertex
must share a triple with another. In particular there are at least
two such pairs, and the three cliques share at least two vertices.
-/

namespace Stars
open Finset
variable {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    {F G K : Finset A} {x : A}

/-- Among three cliques through x, F meets G or K in a triple. -/
theorem seven_near (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (f : F ∈ cliques H 2 4)
    (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4) (fg : F ≠ G) (fk : F ≠ K) (gk : G ≠ K) :
    (F ∩ G).card = 3 ∨ (F ∩ K).card = 3 := by
  have a := cliques_uniform H 2 4 F f
  have b := cliques_uniform H 2 4 G g
  have c := cliques_uniform H 2 4 K k
  have cnt := through_three_cost degree u v w f g k
  have ab := (meet_pair a b fg u v).2
  have ac := (meet_pair a c fk u w).2
  have bc := (meet_pair b c gk v w).1
  omega

omit [Fintype A] in
private theorem common_pair (size : F.card = 4) (fg : (F ∩ G).card = 3)
    (fk : (F ∩ K).card = 3) : 2 ≤ (F ∩ G ∩ K).card := by
  have bound := card_le_card (show (F ∩ G) ∪ (F ∩ K) ⊆ F from
    union_subset inter_subset_left inter_subset_left)
  have count := card_union_add_card_inter (F ∩ G) (F ∩ K)
  rw [show (F ∩ G) ∩ (F ∩ K) = F ∩ G ∩ K by ext; simp; tauto] at count
  omega

/-- The common intersection contains at least one further vertex. -/
theorem seven_core (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (f : F ∈ cliques H 2 4)
    (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4) (fg : F ≠ G) (fk : F ≠ K) (gk : G ≠ K) :
    2 ≤ (F ∩ G ∩ K).card := by
  have nearF := seven_near degree u v w f g k fg fk gk
  have nearG := seven_near degree v u w g f k fg.symm gk fk
  have nearK := seven_near degree w u v k f g fk.symm gk.symm fg
  by_cases a : (F ∩ G).card = 3
  · rcases nearK with b | b
    · exact common_pair (cliques_uniform _ _ _ _ f) a (by rwa [inter_comm])
    · rw [inter_comm F G]
      exact common_pair (cliques_uniform _ _ _ _ g) (by rwa [inter_comm]) (by rwa [inter_comm])
  have kg : (K ∩ G).card = 3 := by
    rw [inter_comm]
    exact nearG.resolve_left (by rwa [inter_comm])
  rw [show F ∩ G ∩ K = K ∩ F ∩ G by ext; simp; tauto]
  exact common_pair (cliques_uniform _ _ _ _ k) (by rw [inter_comm]; exact nearF.resolve_left a) kg

end Stars
