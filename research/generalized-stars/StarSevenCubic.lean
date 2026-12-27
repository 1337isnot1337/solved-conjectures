import StarSevenOverlap

/-!
# Three four-cliques at every vertex are impossible at degree seven

A point in three cliques determines a group with a common core of
at least two points. In a three-regular family the other cliques
avoid that core. They cannot share a triple with one of the group.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H E : Finset (Finset A)}
    {V : Finset A}

/-- No nonempty ground set can have clique degree three everywhere. -/
theorem seven_not_cubic (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) (ne : V.Nonempty) :
    ¬ ∀ x ∈ V, linkDegree E {x} = 3 := by
  intro cubic
  obtain ⟨x, xv⟩ := ne
  let group (a : A) := E.filter ({a} ⊆ ·)
  have size (a : A) (av : a ∈ V) : (group a).card = 3 := cubic a av
  obtain ⟨F, G, K, fg, fk, gk, eq⟩ := card_eq_three.mp (size x xv)
  have data (a : A) (T : Finset A) (ht : T ∈ group a) :
      T ∈ E ∧ T ∈ cliques H 2 4 ∧ a ∈ T := by
    obtain ⟨t, at'⟩ := mem_filter.mp ht
    exact ⟨t, sub t, singleton_subset_iff.mp at'⟩
  have fx : F ∈ group x := by rw [eq]; simp
  have gx : G ∈ group x := by rw [eq]; simp
  obtain ⟨ef, f, u⟩ := data x F fx
  obtain ⟨_, g, v⟩ := data x G gx
  obtain ⟨_, k, w⟩ := data x K (by rw [eq]; simp)
  let Y := F ∩ G ∩ K
  have core : 2 ≤ Y.card := seven_core degree u v w f g k fg fk gk
  have common (T : Finset A) (ht : T ∈ group x) : Y ⊆ T := by
    rw [eq] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact inter_subset_left.trans inter_subset_left
    · exact inter_subset_left.trans inter_subset_right
    exact inter_subset_right
  have stable (a : A) (ay : a ∈ Y) : group a = group x := by
    have av := onV _ ef (common _ fx ay)
    refine Eq.symm (eq_of_subset_of_card_le ?_ (by rw [size a av, size x xv]))
    exact fun T ht => mem_filter.mpr ⟨(data x _ ht).1, singleton_subset_iff.mpr (common T ht ay)⟩
  have cross (P Q : Finset A) (p : P ∈ group x) (q : Q ∈ E) (out : Q ∉ group x) :
      (P ∩ Q).card ≠ 3 := by
    have bound := card_le_card (show P ∩ Q ⊆ P \ Y from by
      intro a ha
      obtain ⟨ap, aq⟩ := mem_inter.mp ha
      refine mem_sdiff.mpr ⟨ap, fun ay => out ?_⟩
      rw [← stable a ay]
      exact mem_filter.mpr ⟨q, singleton_subset_iff.mpr aq⟩)
    rw [card_sdiff_of_subset (common P p), cliques_uniform _ _ _ _ (data _ _ p).2.1] at bound
    omega
  obtain ⟨y, yf, yg⟩ := not_subset.mp (show ¬ F ⊆ G from fun h =>
    fg (eq_of_subset_of_card_le h (by rw [cliques_uniform _ _ _ _ f, cliques_uniform _ _ _ _ g])))
  have sy := size y (onV _ ef yf)
  have out : ¬ group y ⊆ group x := by
    intro inc
    have eq' := eq_of_subset_of_card_le inc (by rw [size x xv, sy])
    exact yg (data y G (eq'.symm ▸ gx)).2.2
  obtain ⟨T, ty, tx⟩ := not_subset.mp out
  obtain ⟨et, t, yt⟩ := data y T ty
  obtain ⟨B, by', diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({F,T} : Finset (Finset A)).card < (group y).card by
      rw [sy]; exact lt_of_le_of_lt card_le_two (by decide))
  obtain ⟨eb, b, yb⟩ := data y B by'
  have ft : F ≠ T := fun e => tx (e ▸ fx)
  have fb : F ≠ B := fun e => diff (by simp [e])
  have tb : T ≠ B := fun e => diff (by simp [e])
  by_cases bx : B ∈ group x
  · rcases seven_near degree yt yf yb t f b ft.symm tb fb with h | h
    · exact cross F T fx et tx (by rwa [inter_comm])
    exact cross B T bx et tx (by rwa [inter_comm])
  exact (seven_near degree yf yt yb f t b ft fb tb).elim
    (cross F T fx et tx) (cross F B fx eb bx)

end Stars
