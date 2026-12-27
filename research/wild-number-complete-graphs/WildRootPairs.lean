import WildRootBasic
import WildRootOmissions

/-!
# Pairs of supported faces

Two different triples in a four-set share a pair. The other two
vertices are exactly those omitted by the two triples. Count such
configurations first by four-set and then by shared pair.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [Fintype V]
    (F : Factorization V C) (z : V) {Q P B : Finset V}

private def omitted (Q : Finset V) : Finset V :=
  Q.filter fun x => 0 < wt F z (Q.erase x)

private def extensions (P : Finset V) : Finset V :=
  (pool z \ P).filter fun x => 0 < wt F z (insert x P)

/-- Each point of B extends the common pair to the face omitting
the other point of B. -/
private theorem two_omissions (sub : Q ⊆ pool z) (inc : B ⊆ Q) (size : B.card = 2) :
    B ⊆ omitted F z Q ↔ B ⊆ extensions F z (Q \ B) := by
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp size
  obtain ⟨hx, hy⟩ := insert_subset_iff.mp inc
  have yq := singleton_subset_iff.mp hy
  have left : insert x (Q \ {x,y}) = Q.erase y := by
    rw [show Q \ {x,y} = (Q.erase y).erase x by ext; simp; tauto,
      insert_erase (mem_erase.mpr ⟨ne, hx⟩)]
  have right : insert y (Q \ {x,y}) = Q.erase x := by
    rw [show Q \ {x,y} = (Q.erase x).erase y by ext; simp; tauto,
      insert_erase (mem_erase.mpr ⟨ne.symm, yq⟩)]
  simp [omitted, extensions, insert_subset_iff, left, right, hx, yq, sub hx, sub yq, and_comm]

/-- Send the four-set and its two omissions to the shared pair and
the two distinct extensions. The inverse takes the union. -/
private theorem same_pairs :
    (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card.choose 2) =
      ∑ P ∈ (pool z).powersetCard 2, (extensions F z P).card.choose 2 := by
  let A := (pool z).powersetCard 4
  let D := (pool z).powersetCard 2
  let X := A.sigma (fun Q => (omitted F z Q).powersetCard 2)
  let Y := D.sigma (fun P => (extensions F z P).powersetCard 2)
  have xy : X.card = Y.card := by
    refine card_bij' (fun t _ => ⟨t.1 \ t.2, t.2⟩)
      (fun t _ => ⟨t.1 ∪ t.2, t.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨Q, B⟩ ht
      obtain ⟨hq, hb⟩ := mem_sigma.mp ht
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
      obtain ⟨om, two⟩ := mem_powersetCard.mp hb
      have inc : B ⊆ Q := om.trans (filter_subset _ _)
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans sub, by
        rw [card_sdiff_of_subset inc, size, two]⟩,
        mem_powersetCard.mpr ⟨(two_omissions F z sub inc two).mp om, two⟩⟩
    · rintro ⟨P, B⟩ ht
      obtain ⟨hp, hb⟩ := mem_sigma.mp ht
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
      obtain ⟨ex, two⟩ := mem_powersetCard.mp hb
      have inc : B ⊆ pool z \ P := ex.trans (filter_subset _ _)
      have dis : Disjoint P B := disjoint_right.mpr (fun _ h => (mem_sdiff.mp (inc h)).2)
      have all := union_subset sub (inc.trans sdiff_subset)
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨all, by
        rw [card_union_of_disjoint dis, size, two]⟩, mem_powersetCard.mpr ⟨?_, two⟩⟩
      apply (two_omissions F z all subset_union_right two).mpr
      rwa [Finset.union_sdiff_right, sdiff_eq_self_of_disjoint dis]
    · rintro ⟨Q, B⟩ ht
      have om := (mem_powersetCard.mp (mem_sigma.mp ht).2).1
      have inc : B ⊆ Q := om.trans (filter_subset _ _)
      dsimp only
      rw [Finset.sdiff_union_of_subset inc]
    · rintro ⟨P, B⟩ ht
      have ex := (mem_powersetCard.mp (mem_sigma.mp ht).2).1
      have inc : B ⊆ pool z \ P := ex.trans (filter_subset _ _)
      have dis : Disjoint P B := disjoint_right.mpr (fun _ h => (mem_sdiff.mp (inc h)).2)
      dsimp only
      rw [Finset.union_sdiff_right, sdiff_eq_self_of_disjoint dis]
  simp only [X, Y, A, D, card_sigma, card_powersetCard] at xy
  refine Eq.trans (sum_congr rfl fun Q hq => ?_) xy
  rw [← omitted_card F z (mem_powersetCard.mp hq).2]
  rfl

/-- A pair has three extensions with multiplicity. Each repetition
can reduce the number of pairs of distinct extensions by at most two. -/
private theorem cost (mass : (∑ x ∈ pool z \ P, wt F z (insert x P)) = 3) :
    3 ≤ (extensions F z P).card.choose 2 +
      2 * ∑ x ∈ pool z \ P, repeatAt F z (insert x P) := by
  have h : (extensions F z P).card + (∑ x ∈ pool z \ P, repeatAt F z (insert x P)) = 3 := by
    rw [extensions, card_filter, ← sum_add_distrib, ← mass]
    refine sum_congr rfl ?_
    intro x _
    unfold repeatAt
    split <;> omega
  have few : (extensions F z P).card = 0 ∨ (extensions F z P).card = 1 ∨
      (extensions F z P).card = 2 ∨ (extensions F z P).card = 3 := by omega
  rcases few with k | k | k | k <;> rw [k] <;> simp [Nat.choose] <;> omega

variable [DecidableEq C]

/-- Count the pairs of supported faces and charge the loss at the
three pairs of every repeated triple. -/
theorem pairs (nv : Fintype.card V = 16) :
    315 ≤ (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card.choose 2) +
      6 * reps F z := by
  have rep : (∑ P ∈ (pool z).powersetCard 2,
      ∑ x ∈ pool z \ P, repeatAt F z (insert x P)) = 3 * reps F z := by
    rw [← face_sum (S := pool z) 2 (fun T _ => repeatAt F z T), reps, mul_sum]
    refine sum_congr rfl ?_
    intro T hT
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, (mem_powersetCard.mp hT).2]
    rfl
  have total := sum_le_sum (s := (pool z).powersetCard 2)
    (fun P hP => cost F z (pair_mass F z hP))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, pool_size z nv,
    sum_add_distrib, ← mul_sum, rep] at total
  rw [same_pairs, show 6 * reps F z = 2 * (3 * reps F z) by omega]
  exact total

end WildFour.Factorization.Rooted
