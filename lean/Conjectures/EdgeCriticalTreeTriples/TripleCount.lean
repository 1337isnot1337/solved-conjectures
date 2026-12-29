import Conjectures.EdgeCriticalTreeTriples.Count
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Counting triples by the pairs of a graph they contain
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {β : Type*} [Fintype β] [DecidableEq β] (Q : SimpleGraph β) [DecidableRel Q.Adj]

/-- The number of ordered triangles at `x`. -/
def triAt (x : β) : ℕ := ∑ y ∈ Q.neighborFinset x, #(Q.neighborFinset x ∩ Q.neighborFinset y)

/-- The members with two pairs of `Q` at one of their points. -/
def badTriples (T : Finset (Finset β)) : Finset (Finset β) :=
  {t ∈ T | ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, y ≠ z ∧ Q.Adj x y ∧ Q.Adj x z}

variable {Q}

omit [Fintype β] in
lemma mem_badTriples {T : Finset (Finset β)} {x y z : β} (h : {x, y, z} ∈ T) (hyz : y ≠ z)
    (h1 : Q.Adj x y) (h2 : Q.Adj x z) : {x, y, z} ∈ badTriples Q T :=
  mem_filter.2 ⟨h, x, by simp, y, by simp, z, by simp, hyz, h1, h2⟩

omit [Fintype β] in
lemma badTriples_cases {T : Finset (Finset β)} {t : Finset β} (hT : IsTripleSystem T)
    (h : t ∈ badTriples Q T) : ∃ x y z, t = {x, y, z} ∧ y ≠ z ∧ Q.Adj x y ∧ Q.Adj x z := by
  obtain ⟨ht, x, hx, y, hy, z, hz, hyz, h1, h2⟩ := mem_filter.1 h
  refine ⟨x, y, z, (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy, hz]) ?_).symm,
    hyz, h1, h2⟩
  rw [hT t ht, card_insert_of_notMem (by simp [h1.ne, h2.ne]), card_pair hyz]

lemma card_ordered_triangles :
    #{p : β × β × β | Q.Adj p.1 p.2.1 ∧ Q.Adj p.1 p.2.2 ∧ Q.Adj p.2.1 p.2.2} =
      ∑ x, triAt Q x := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, triAt, ← sum_subset (subset_univ (Q.neighborFinset x))]
  · refine sum_congr rfl fun y hy => ?_
    rw [← card_filter]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset] at hy
    simp [hy]
  · intro y _ hy
    simp only [SimpleGraph.mem_neighborFinset] at hy
    simp [hy]

omit [Fintype β] [DecidableEq β] in
lemma card_offDiag_eq (s : Finset β) : #s.offDiag = #s * (#s - 1) := by
  rw [offDiag_card, Nat.mul_sub_one]

lemma card_ordered_cherries :
    #{p : β × β × β | Q.Adj p.1 p.2.1 ∧ Q.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2} =
      ∑ x, #(Q.neighborFinset x) * (#(Q.neighborFinset x) - 1) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_offDiag_eq (Q.neighborFinset x), ← card_filter]
  congr 1; ext ⟨y, z⟩; simp

lemma card_ordered_distinct :
    #{p : β × β × β | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} =
      Fintype.card β * ((Fintype.card β - 1) * (Fintype.card β - 2)) := by
  rw [card_filter, Fintype.sum_prod_type, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have h := card_offDiag_eq ((univ : Finset β).erase x)
  rw [card_erase_of_mem (mem_univ _), Nat.sub_sub] at h
  rw [← h]
  congr 1; ext ⟨y, z⟩; simp [eq_comm]

/-- Six times the number of triples, compared with the pairs and triangles of `Q`. -/
theorem six_mul_card_le (T : Finset (Finset β)) (hT : IsTripleSystem T) :
    6 * #T + 3 * ∑ x, #(Q.neighborFinset x) * (#(Q.neighborFinset x) - 1) ≤
      Fintype.card β * ((Fintype.card β - 1) * (Fintype.card β - 2)) + 2 * ∑ x, triAt Q x +
        6 * #(badTriples Q T) := by
  have hbad : IsTripleSystem (badTriples Q T) := fun t ht => hT t (mem_filter.1 ht).1
  rw [← card_ordered T hT, ← card_ordered _ hbad, ← card_ordered_distinct,
    ← card_ordered_triangles]
  have e2 : #{p : β × β × β | Q.Adj p.2.1 p.1 ∧ Q.Adj p.2.1 p.2.2 ∧ p.1 ≠ p.2.2} =
      #{p : β × β × β | Q.Adj p.1 p.2.1 ∧ Q.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2} :=
    card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2))
      (fun p hp => by simpa using hp) (fun p hp => by simpa using hp) (fun _ _ => rfl)
      fun _ _ => rfl
  have e3 : #{p : β × β × β | Q.Adj p.2.2 p.1 ∧ Q.Adj p.2.2 p.2.1 ∧ p.1 ≠ p.2.1} =
      #{p : β × β × β | Q.Adj p.1 p.2.1 ∧ Q.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2} :=
    card_nbij' (fun p => (p.2.2, p.1, p.2.1)) (fun p => (p.2.1, p.2.2, p.1))
      (fun p hp => by simpa using hp) (fun p hp => by simpa using hp) (fun _ _ => rfl)
      fun _ _ => rfl
  have e : ∀ a b c : ℕ, b = a → c = a → 3 * a = a + b + c := by intros; omega
  rw [← card_ordered_cherries, e _ _ _ e2 e3]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ⟨x, y, z⟩ _ => ?_
  dsimp only
  by_cases ht : {x, y, z} ∈ T
  · obtain ⟨n1, n2, n3⟩ := triple_ne hT ht
    have b1 : Q.Adj x y → Q.Adj x z → {x, y, z} ∈ badTriples Q T := mem_badTriples ht n3
    have b2 : Q.Adj y x → Q.Adj y z → {x, y, z} ∈ badTriples Q T := fun h h' => by
      have e : ({x, y, z} : Finset β) = {y, x, z} := Finset.insert_comm _ _ _
      rw [e] at ht ⊢; exact mem_badTriples ht n2 h h'
    have b3 : Q.Adj z x → Q.Adj z y → {x, y, z} ∈ badTriples Q T := fun h h' => by
      have e : ({x, y, z} : Finset β) = {z, x, y} := by
        rw [Finset.pair_comm, Finset.insert_comm]
      rw [e] at ht ⊢; exact mem_badTriples ht n1 h h'
    rw [Q.adj_comm y x] at b2
    rw [Q.adj_comm z x, Q.adj_comm z y] at b3
    simp only [Q.adj_comm y x, Q.adj_comm z x, Q.adj_comm z y]
    by_cases h1 : Q.Adj x y <;> by_cases h2 : Q.Adj x z <;> by_cases h3 : Q.Adj y z <;>
      simp_all
  · simp only [ht, Q.adj_comm y x, Q.adj_comm z x, Q.adj_comm z y]
    have l1 : Q.Adj x y → x ≠ y := fun h => h.ne
    have l2 : Q.Adj x z → x ≠ z := fun h => h.ne
    have l3 : Q.Adj y z → y ≠ z := fun h => h.ne
    by_cases h1 : Q.Adj x y <;> by_cases h2 : Q.Adj x z <;> by_cases h3 : Q.Adj y z <;>
      by_cases n1 : x = y <;> by_cases n2 : x = z <;> by_cases n3 : y = z <;> simp_all

section
variable {x : β}

lemma inter_subset_erase (y : β) :
    Q.neighborFinset x ∩ Q.neighborFinset y ⊆ (Q.neighborFinset x).erase y := by
  intro z hz
  simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase] at hz ⊢
  exact ⟨hz.2.ne.symm, hz.1⟩

/-- At a vertex of degree three there are at most six ordered triangles. -/
lemma triAt_le (d : ℕ) (hx : #(Q.neighborFinset x) = d) : triAt Q x ≤ d * (d - 1) := by
  rw [triAt, ← smul_eq_mul, ← hx]
  refine sum_le_card_nsmul _ _ _ fun y hy => ?_
  rw [← card_erase_of_mem hy]
  exact card_le_card (inter_subset_erase y)

/-- A missing pair among three neighbours destroys two ordered triangles. -/
lemma triAt_le_four (hx : #(Q.neighborFinset x) = 3) {y z : β} (hy : Q.Adj x y) (hz : Q.Adj x z)
    (hne : y ≠ z) (h : ¬ Q.Adj y z) : triAt Q x ≤ 4 := by
  have hy' : y ∈ Q.neighborFinset x := by simpa using hy
  have hz' : z ∈ (Q.neighborFinset x).erase y := by simpa [hne.symm] using hz
  have aux : ∀ y z, y ∈ Q.neighborFinset x → z ∈ (Q.neighborFinset x).erase y → ¬ Q.Adj y z →
      #(Q.neighborFinset x ∩ Q.neighborFinset y) ≤ 1 := by
    intro y z hy hz h
    have : Q.neighborFinset x ∩ Q.neighborFinset y ⊆ ((Q.neighborFinset x).erase y).erase z := by
      intro v hv
      refine mem_erase.2 ⟨?_, inter_subset_erase y hv⟩
      rintro rfl; exact h (by simpa using (mem_inter.1 hv).2)
    have := card_le_card this
    rw [card_erase_of_mem hz, card_erase_of_mem hy, hx] at this; exact this
  rw [triAt, ← insert_erase hy', sum_insert (notMem_erase _ _), ← insert_erase hz',
    sum_insert (notMem_erase _ _)]
  simp only [insert_erase hz', insert_erase hy']
  have h1 := aux y z hy' hz' h
  have h2 := aux z y (mem_erase.1 hz').2 (mem_erase.2 ⟨hne, hy'⟩) fun h' => h h'.symm
  have h3 : ∑ v ∈ ((Q.neighborFinset x).erase y).erase z,
      #(Q.neighborFinset x ∩ Q.neighborFinset v) ≤
      #(((Q.neighborFinset x).erase y).erase z) • 2 := by
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    have hv' := (mem_erase.1 (mem_erase.1 hv).2).2
    have := card_le_card (inter_subset_erase (Q := Q) (x := x) v)
    rwa [card_erase_of_mem hv', hx] at this
  rw [card_erase_of_mem hz', card_erase_of_mem hy', hx] at h3
  simp at h3
  omega

end

end EdgeCriticalTreeTriples
