import StarSevenDefs

/-!
# Two triples and their common set of three leaves

When two groups on nine vertices have disjoint cores of size three,
each group avoids the other core. Its three distinct four-sets must
therefore use each of the remaining three vertices exactly once.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {G : Finset (Finset A)} {P Q V : Finset A}

private theorem seven_complete_group (size : G.card = 3) (core : P.card = 3)
    (leaves : (V \ (P ∪ Q)).card = 3)
    (inside : ∀ F ∈ G, F.card = 4 ∧ F ⊆ V ∧ P ⊆ F ∧ Disjoint F Q) :
    G = (V \ (P ∪ Q)).image (fun x => insert x P) := by
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans (by rw [leaves, size]))
  intro F hf
  obtain ⟨four, fv, pf, avoid⟩ := inside F hf
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (F \ P).card = 1 by
    rw [card_sdiff_of_subset pf, four, core])
  obtain ⟨xf, xp⟩ := mem_sdiff.mp (show x ∈ F \ P by rw [hx]; simp)
  have xq := disjoint_left.mp avoid xf
  have out : x ∉ P ∪ Q := fun h => (mem_union.mp h).elim xp xq
  refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨fv xf, out⟩, ?_⟩
  rw [insert_eq, ← hx, sdiff_union_of_subset pf]

variable {E : Finset (Finset A)}

/-- Two disjoint groups of size three with triple cores exhaust the
six four-sets on this nine-vertex remainder. -/
theorem seven_nine (u : Uniform E 4) (onV : ∀ F ∈ E, F ⊆ V)
    (apart : ∀ G ∈ sevenGroups V E, ∀ K ∈ sevenGroups V E, G ≠ K → Disjoint G K)
    (sv : V.card = 9) (se : E.card = 6) (sg : (sevenGroups V E).card = 2)
    (cores : ∀ G ∈ sevenGroups V E, (sevenCore V E G).card = 3) :
    SevenNine V E := by
  obtain ⟨G, K, ne, groups⟩ := card_eq_two.mp sg
  have g : G ∈ sevenGroups V E := by rw [groups]; simp
  have k : K ∈ sevenGroups V E := by rw [groups]; simp
  obtain ⟨ge, gs⟩ := seven_group_data g
  obtain ⟨ke, ks⟩ := seven_group_data k
  have dis := apart G g K k ne
  have all : E = G ∪ K := by
    refine (eq_of_subset_of_card_le (union_subset ge ke) ?_).symm
    rw [card_union_of_disjoint dis, se, gs, ks]
  let P := sevenCore V E G
  let Q := sevenCore V E K
  let L := V \ (P ∪ Q)
  have p : P.card = 3 := cores G g
  have q : Q.card = 3 := cores K k
  have pq : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x xp xq
    exact ne ((mem_filter.mp xp).2.symm.trans (mem_filter.mp xq).2)
  have sub : P ∪ Q ⊆ V := union_subset
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
  have size : L.card = 3 := by
    rw [show L = V \ (P ∪ Q) from rfl, card_sdiff_of_subset sub,
      card_union_of_disjoint pq, sv, p, q]
  have inside {B C : Finset (Finset A)} (be : B ⊆ E) (bc : Disjoint B C)
      (F) (f : F ∈ B) :
      F.card = 4 ∧ F ⊆ V ∧ sevenCore V E B ⊆ F ∧ Disjoint F (sevenCore V E C) := by
    refine ⟨u F (be f), onV F (be f), seven_core_subset f, disjoint_left.mpr ?_⟩
    intro x xf xc
    apply disjoint_left.mp bc f
    rw [← (mem_filter.mp xc).2]
    exact mem_filter.mpr ⟨be f, singleton_subset_iff.mpr xf⟩
  refine ⟨P, Q, L, p, q, size, pq, disjoint_of_subset_left subset_union_left disjoint_sdiff,
    disjoint_of_subset_left subset_union_right disjoint_sdiff, (union_sdiff_of_subset sub).symm, ?_⟩
  have first := seven_complete_group gs p size (inside ge dis)
  have size' : (V \ (Q ∪ P)).card = 3 := by rw [union_comm]; exact size
  have second := seven_complete_group ks q size' (inside ke dis.symm)
  rw [union_comm Q P] at second
  exact all.trans (congrArg₂ (· ∪ ·) first second)

end Stars
