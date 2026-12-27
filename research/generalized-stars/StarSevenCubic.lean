import StarSevenGrouping
import StarSevenIncidence

/-!
# Disjoint groups of three four-cliques

The three cliques at a point of clique degree three have a common
core of at least two points. A clique outside the group avoids that
core. A second vertex of clique degree three therefore cannot see
cliques both in and outside the group.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H E : Finset (Finset A)}
    {V : Finset A}

private theorem seven_at_apart (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (light : ∀ x : A, linkDegree E {x} ≤ 3)
    {x y : A} (hx : linkDegree E {x} = 3) (hy : linkDegree E {y} = 3)
    (ne : sevenAt E x ≠ sevenAt E y) : Disjoint (sevenAt E x) (sevenAt E y) := by
  have sx : (sevenAt E x).card = 3 := hx
  have sy : (sevenAt E y).card = 3 := hy
  obtain ⟨F, G, K, fg, fk, gk, eq⟩ := card_eq_three.mp sx
  have data (a : A) (T : Finset A) (ht : T ∈ sevenAt E a) :
      T ∈ E ∧ T ∈ cliques H 2 4 ∧ a ∈ T := by
    obtain ⟨t, at'⟩ := mem_filter.mp ht
    exact ⟨t, sub t, singleton_subset_iff.mp at'⟩
  have fx : F ∈ sevenAt E x := by rw [eq]; simp
  have gx : G ∈ sevenAt E x := by rw [eq]; simp
  obtain ⟨_, f, u⟩ := data x F fx
  obtain ⟨_, g, v⟩ := data x G gx
  obtain ⟨_, k, w⟩ := data x K (by rw [eq]; simp)
  let Y := F ∩ G ∩ K
  have core : 2 ≤ Y.card := seven_core degree u v w f g k fg fk gk
  have common (T : Finset A) (ht : T ∈ sevenAt E x) : Y ⊆ T := by
    rw [eq] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact inter_subset_left.trans inter_subset_left
    · exact inter_subset_left.trans inter_subset_right
    exact inter_subset_right
  have stable (a : A) (ay : a ∈ Y) : sevenAt E a = sevenAt E x := by
    refine Eq.symm (eq_of_subset_of_card_le ?_ (by rw [sx]; exact light a))
    exact fun T ht => mem_filter.mpr ⟨(data x _ ht).1, singleton_subset_iff.mpr (common T ht ay)⟩
  have cross (P Q : Finset A) (p : P ∈ sevenAt E x) (q : Q ∈ E) (out : Q ∉ sevenAt E x) :
      (P ∩ Q).card ≠ 3 := by
    have bound := card_le_card (show P ∩ Q ⊆ P \ Y from by
      intro a ha
      obtain ⟨ap, aq⟩ := mem_inter.mp ha
      refine mem_sdiff.mpr ⟨ap, fun ay => out ?_⟩
      rw [← stable a ay]
      exact mem_filter.mpr ⟨q, singleton_subset_iff.mpr aq⟩)
    rw [card_sdiff_of_subset (common P p), cliques_uniform _ _ _ _ (data _ _ p).2.1] at bound
    omega
  by_contra meet
  obtain ⟨P, px, py⟩ := not_disjoint_iff.mp meet
  obtain ⟨_, p, yp⟩ := data y P py
  have out : ¬ sevenAt E y ⊆ sevenAt E x :=
    fun inc => ne (eq_of_subset_of_card_le inc (by rw [sx, sy])).symm
  obtain ⟨T, ty, tx⟩ := not_subset.mp out
  obtain ⟨et, t, yt⟩ := data y T ty
  obtain ⟨B, by', diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({P,T} : Finset (Finset A)).card < (sevenAt E y).card by
      rw [sy]; exact lt_of_le_of_lt card_le_two (by decide))
  obtain ⟨eb, b, yb⟩ := data y B by'
  have pt : P ≠ T := fun e => tx (e ▸ px)
  have pb : P ≠ B := fun e => diff (by simp [e])
  have tb : T ≠ B := fun e => diff (by simp [e])
  by_cases bx : B ∈ sevenAt E x
  · rcases seven_near degree yt yp yb t p b pt.symm tb pb with h | h
    · exact cross P T px et tx (by rwa [inter_comm])
    exact cross B T bx et tx (by rwa [inter_comm])
  exact (seven_near degree yp yt yb p t b pt pb tb).elim
    (cross P T px et tx) (cross P B px eb bx)

/-- If no vertex sees four cliques, any two distinct groups are disjoint
as families of cliques. Their sets of vertices may intersect. -/
theorem seven_groups_disjoint (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (light : ∀ x : A, linkDegree E {x} ≤ 3) :
    ∀ G ∈ sevenGroups V E, ∀ K ∈ sevenGroups V E, G ≠ K → Disjoint G K := by
  intro G hg K hk ne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
  exact seven_at_apart degree sub light (x := x) (y := y)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne

/-- In particular the degrees on a nonempty ground set cannot all be three. -/
theorem seven_not_cubic (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) (ne : V.Nonempty) :
    ¬ ∀ x ∈ V, linkDegree E {x} = 3 := by
  intro cubic
  have light (x : A) : linkDegree E {x} ≤ 3 := by
    by_cases h : x ∈ V
    · exact (cubic x h).le
    have empty : sevenAt E x = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      intro F hf hit
      exact h (onV F hf (singleton_subset_iff.mp hit))
    change (sevenAt E x).card ≤ 3
    rw [empty, card_empty]
    decide
  have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
  have high : sevenHigh V E = V := filter_true_of_mem cubic
  obtain ⟨families, pts, _⟩ := seven_grouping u
    (seven_groups_disjoint (V := V) degree sub light)
  have inc := seven_incidence u onV light
  rw [high] at inc pts
  have := card_pos.mpr ne
  omega

end Stars
