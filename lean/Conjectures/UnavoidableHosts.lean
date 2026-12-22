import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose

/-!
# Finite hosts bounding the number of nonisolated vertices

A single clique bounds the number of vertices directly. A second bound
combines two different copies of H, one in disjoint cliques and one among
all edges meeting a fixed small set.
-/

namespace UnavoidableHosts
open Finset
open scoped Classical
noncomputable section

variable {r n e : ℕ} {A : Type} {H : Finset (Finset A)}

/-- An e-edge hypothesis applies to any larger host by trimming. -/
theorem trim
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S)
    (S : Finset (Finset (Fin n))) (uniform : ∀ E ∈ S, E.card = r) (he : e ≤ S.card) :
    ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S := by
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq he
  obtain ⟨f,hf⟩ := unavoid T (fun E hE => uniform E (ht hE)) ht'
  exact ⟨f, fun E hE => ht (hf E hE)⟩

private theorem choose_ratio {m : ℕ} (hr : 1 ≤ r) (hm : m ≤ n) :
    n * m.choose r ≤ m * n.choose r := by
  have hid (u : ℕ) : u.choose r * r = u * (u-1).choose (r-1) := by
    cases r with
    | zero => omega
    | succ k =>
      cases u with
      | zero => simp
      | succ u => simpa using (Nat.add_one_mul_choose_eq u k).symm
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.mul_assoc, hid, Nat.mul_assoc m, hid, Nat.mul_left_comm m]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.choose_le_choose _ (Nat.sub_le_sub_right hm 1)))

/-- At least the fraction b/n of all r-edges meet any prescribed b-set. -/
theorem hit_count {b : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (hb : b ≤ n)
    (hh : n * e ≤ b * n.choose r) :
    e ≤ n.choose r - (n-b).choose r := by
  have h := choose_ratio hr (Nat.sub_le n b)
  have he : n * (e + (n-b).choose r) ≤ n * n.choose r := by
    rw [Nat.mul_add]
    refine (Nat.add_le_add hh h).trans ?_
    rw [← Nat.add_mul, Nat.add_sub_of_le hb]
  have hu := Nat.le_of_mul_le_mul_left he hn
  omega

/-- A copy in the host of edges meeting a fixed b-set. -/
private theorem hit_copy
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S)
    {b : ℕ} (hr : 1 ≤ r) (hn : 0 < n) (hb : b ≤ n) (hh : n * e ≤ b * n.choose r) :
    ∃ B : Finset (Fin n), B.card = b ∧ ∃ f : A ↪ Fin n, ∀ E ∈ H, ∃ a ∈ E, f a ∈ B := by
  obtain ⟨B,hB,hb'⟩ := exists_subset_card_eq
    (show b ≤ (univ : Finset (Fin n)).card by simpa)
  let S := univ.powersetCard r \ (univ \ B).powersetCard r
  have hsub : (univ \ B).powersetCard r ⊆ univ.powersetCard r := by
    intro E hE
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hE).2⟩
  have he : e ≤ S.card := by
    unfold S
    rw [card_sdiff_of_subset hsub, card_powersetCard,
      card_powersetCard, card_sdiff_of_subset hB, hb', card_univ, Fintype.card_fin]
    exact hit_count hr hn hb hh
  obtain ⟨f,hf⟩ := trim unavoid S
    (fun E hE => (mem_powersetCard.mp (mem_sdiff.mp hE).1).2) he
  refine ⟨B,hb',f,?_⟩
  intro E hE
  obtain ⟨hin,hout⟩ := mem_sdiff.mp (hf E hE)
  by_contra! h
  refine hout (mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp hin).2⟩)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _,h a ha⟩

/-- Disjoint s-sets give exactly ⌊n/s⌋ times the size of one clique. -/
private theorem blocks {s : ℕ} (hr : 1 ≤ r) :
    ∃ B : Fin (n/s) → Finset (Fin n),
      (∀ i, (B i).card = s) ∧
      (∀ i j x, x ∈ B i → x ∈ B j → i = j) ∧
      (univ.biUnion (fun i => (B i).powersetCard r)).card = (n/s) * s.choose r := by
  obtain ⟨f⟩ : Nonempty ((Fin (n/s) × Fin s) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.div_mul_le_self n s)
  let g (i : Fin (n/s)) : Fin s ↪ Fin n :=
    ⟨fun j => f (i,j), fun j k h => congrArg Prod.snd (f.injective h)⟩
  let B (i) := univ.map (g i)
  have size (i) : (B i).card = s := by simp [B]
  have unique (i j x) (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    obtain ⟨v,_,rfl⟩ := mem_map.mp hi
    obtain ⟨u,_,hu⟩ := mem_map.mp hj
    exact congrArg Prod.fst (f.injective (show f (i,v) = f (j,u) from hu.symm))
  refine ⟨B,size,unique,?_⟩
  rw [card_biUnion]
  · simp [card_powersetCard, size]
  intro i _ j _ hij
  refine disjoint_left.mpr fun E hi hj => ?_
  obtain ⟨hsub,he⟩ := mem_powersetCard.mp hi
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
  exact hij (unique i j x (hsub hx) ((mem_powersetCard.mp hj).1 hx))

variable [Fintype A]

/-- Embed in the clique on m vertices, with all other vertices isolated. -/
theorem clique_bound (active : ∀ a : A, ∃ E ∈ H, a ∈ E)
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S)
    {m : ℕ} (hm : m ≤ n) (he : e ≤ m.choose r) : Fintype.card A ≤ m := by
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin n)).card by simpa using hm)
  obtain ⟨f,hf⟩ := trim unavoid (B.powersetCard r)
    (fun E hE => (mem_powersetCard.mp hE).2) (by rw [card_powersetCard,hb]; exact he)
  have sub : univ.map f ⊆ B := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨E,hE,ha⟩ := active a
    exact (mem_powersetCard.mp (hf E hE)).1 (mem_map_of_mem f ha)
  simpa only [card_map, card_univ, hb] using card_le_card sub

/-- Each occupied block in the first copy contains the image of a vertex
sent to the b-set by the second copy. There are at most b such vertices. -/
theorem block_bound (active : ∀ a : A, ∃ E ∈ H, a ∈ E)
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S)
    {b s : ℕ} (hr : 1 ≤ r) (hb : b ≤ n) (hs : 0 < s) (hsn : s ≤ n)
    (he : e ≤ (n/s) * s.choose r) (hh : n * e ≤ b * n.choose r) :
    Fintype.card A ≤ b * s := by
  obtain ⟨B,size,unique,count⟩ := blocks (n := n) (s := s) hr
  obtain ⟨f,hf⟩ := trim unavoid (univ.biUnion fun i => (B i).powersetCard r)
    (fun E hE => by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hE
      exact (mem_powersetCard.mp hi).2) (he.trans_eq count.symm)
  have block (E) (hE : E ∈ H) : ∃ i, E.map f ⊆ B i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hf E hE)
    exact ⟨i,(mem_powersetCard.mp hi).1⟩
  have occupied (a : A) : ∃ i, f a ∈ B i := by
    obtain ⟨E,hE,ha⟩ := active a
    obtain ⟨i,hi⟩ := block E hE
    exact ⟨i,hi (mem_map_of_mem f ha)⟩
  choose index atBlock using occupied
  obtain ⟨C,hC,g,hg⟩ := hit_copy unavoid hr (hs.trans_le hsn) hb hh
  let P := univ.filter fun a => g a ∈ C
  have hP : P.card ≤ b := by
    have sub : P.map g ⊆ C := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ha).2
    simpa only [card_map,hC] using card_le_card sub
  have sub : univ.map f ⊆ (P.image index).biUnion B := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨E,hE,ha⟩ := active a
    obtain ⟨i,hi⟩ := block E hE
    obtain ⟨v,hv,hg'⟩ := hg E hE
    have eq := unique (index v) i (f v) (atBlock v) (hi (mem_map_of_mem f hv))
    exact mem_biUnion.mpr ⟨i,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hg'⟩,eq⟩,
      hi (mem_map_of_mem f ha)⟩
  calc
    Fintype.card A = (univ.map f).card := by rw [card_map,card_univ]
    _ ≤ ((P.image index).biUnion B).card := card_le_card sub
    _ ≤ ∑ i ∈ P.image index, (B i).card := card_biUnion_le
    _ = (P.image index).card * s := by simp [size]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_image_le.trans hP)

end
end UnavoidableHosts
