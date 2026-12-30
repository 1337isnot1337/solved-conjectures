import Conjectures.ErdosNathansonSimultaneousOrders.Coverage
import Conjectures.ErdosNathansonSimultaneousOrders.Tools
import Conjectures.ErdosNathansonSimultaneousOrders.Generic

/-!
# One stage of the construction (`stage.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- The bound for the number of new labels, depending only on `w`, `Q` and `|O|`. -/
def labelBound (w Q o : ℕ) : ℕ :=
  (o + (2 * Q + 2 * o)) + o * (o + (2 * Q + 2 * o)) ^ 2 * w +
    (2 + (w + 2) * 2 ^ (o + 2) * (w + 3)) + w * (o + (2 * Q + 2 * o) + 1) ^ (w + 1)

/-- A basis of order `h` with distinct summands, after removing `b` omits `n`, and the shifts
needed for finite deletions. -/
structure StageOut (w : ℕ) (α : ℝ) (P R : Set ℕ) (O : Finset ℕ) (Q c b N M n : ℕ)
    (W : Finset ℕ) (R' : Set ℕ) : Prop where
  card : W.card ≤ labelBound w Q O.card
  new : ∀ x ∈ W, M < x ∧ x ∉ O ∧ x ∉ R
  sub : R' ⊆ R
  keep : R ∩ Set.Iic M ⊆ R'
  sidon : Sidon (↑O ∪ ↑W ∪ R')
  sparse : Sparse w α P R'
  cover : ∀ m, N ≤ m → DSumRep (↑O ∪ ↑W ∪ (R' ∩ cls Q c)) (w + 1) m
  omit_n : ¬ SumRep ((↑O ∪ ↑W ∪ (R' ∩ cls Q c)) \ {b}) (w + 2) n
  shift : ∃ a1 ∈ W, ∃ a2 ∈ W, a1 ≠ a2 ∧ n < a1 ∧ n < a2 ∧
    ∀ I ⊆ insert a1 (insert a2 O), I.Nonempty → I.card ≤ w + 1 →
      ∃ G : Fin (w + 2) → Finset ℕ, (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
        ∀ i, G i ⊆ W ∧ (G i).card = I.card + 2 ∧ ∑ x ∈ G i, x = a1 + a2 + ∑ x ∈ I, x

/-- Two multisets with equal sum, one of which contains an element of `O` that the other does not,
cannot each have two members from `O ∪ U ∪ R`. -/
lemma no_pair {R : Set ℕ} [DecidablePred (· ∈ R)] {O U : Finset ℕ} {Y : ℕ}
    (hI : Indep R O Y U) (hS : Sidon (↑O ∪ R)) {x : ℕ} (hxU : x ∉ U)
    (A B : Multiset ℕ) (hA : A.card = 2) (hB : B.card = 2)
    (hmem : ∀ a ∈ A + B, a ∈ O ∨ a ∈ U ∨ (a ∈ R ∧ a ≤ Y)) (hR : (A + B).countP (· ∈ R) ≤ 2)
    (hsum : A.sum = B.sum) (hxA : x ∈ A) (hxB : x ∉ B) : False := by
  have hcount := hI A B (by omega) (by omega) hmem hR hsum
  have hUeq : A.filter (· ∈ U) = B.filter (· ∈ U) := by
    refine Multiset.ext.2 fun u => ?_
    by_cases hu : u ∈ U
    · rw [Multiset.count_filter_of_pos (p := (· ∈ U)) hu,
        Multiset.count_filter_of_pos (p := (· ∈ U)) hu]
      exact hcount u hu
    · rw [Multiset.count_filter_of_neg (p := (· ∈ U)) hu,
        Multiset.count_filter_of_neg (p := (· ∈ U)) hu]
  set A' := A.filter (· ∉ U) with hA'
  set B' := B.filter (· ∉ U) with hB'
  have hsA := Multiset.filter_add_not (· ∈ U) A
  have hsB := Multiset.filter_add_not (· ∈ U) B
  rw [← hA'] at hsA
  rw [← hB', ← hUeq] at hsB
  have hsum' : A'.sum = B'.sum := by
    have h1 := congrArg Multiset.sum hsA
    have h2 := congrArg Multiset.sum hsB
    rw [Multiset.sum_add] at h1 h2
    omega
  have hcard : A'.card = B'.card := by
    have h1 := congrArg Multiset.card hsA
    have h2 := congrArg Multiset.card hsB
    rw [Multiset.card_add] at h1 h2
    omega
  have hle : A'.card ≤ 2 := hA ▸ Multiset.card_le_card (Multiset.filter_le _ _)
  have hxA' : x ∈ A' := Multiset.mem_filter.2 ⟨hxA, hxU⟩
  have hxB' : x ∉ B' := fun h => hxB (Multiset.mem_of_mem_filter h)
  have hOR : ∀ a, a ∈ A' ∨ a ∈ B' → a ∈ (↑O ∪ R : Set ℕ) := by
    intro a ha
    have h : a ∈ A + B ∧ a ∉ U := by
      rcases ha with h | h <;> obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 h
      exacts [⟨Multiset.mem_add.2 (Or.inl h1), h2⟩, ⟨Multiset.mem_add.2 (Or.inr h1), h2⟩]
    rcases hmem a h.1 with h' | h' | h'
    exacts [Or.inl h', (h.2 h').elim, Or.inr h'.1]
  have hpos : 0 < A'.card := Multiset.card_pos_iff_exists_mem.2 ⟨x, hxA'⟩
  rcases (by omega : A'.card = 1 ∨ A'.card = 2) with h | h
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
    obtain ⟨e, he⟩ := Multiset.card_eq_one.1 (hcard ▸ h)
    rw [ha, he, Multiset.sum_singleton, Multiset.sum_singleton] at hsum'
    rw [ha, Multiset.mem_singleton] at hxA'
    rw [he, Multiset.mem_singleton] at hxB'
    exact hxB' (hxA'.trans hsum')
  · obtain ⟨a, a', ha⟩ := Multiset.card_eq_two.1 h
    obtain ⟨e, e', he⟩ := Multiset.card_eq_two.1 (hcard ▸ h)
    rw [ha, he] at hsum'
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum'
    have hm : ∀ z, z = a ∨ z = a' → z ∈ A' := by
      intro z hz; rw [ha]; simpa using hz
    have hm' : ∀ z, z = e ∨ z = e' → z ∈ B' := by
      intro z hz; rw [he]; simpa using hz
    have hxa : x = a ∨ x = a' := by
      rw [ha] at hxA'; simpa using hxA'
    have hxe : x ≠ e ∧ x ≠ e' := by
      rw [he] at hxB'; simpa using hxB'
    rcases hS a (hOR a (Or.inl (hm a (Or.inl rfl)))) a' (hOR a' (Or.inl (hm a' (Or.inr rfl))))
      e (hOR e (Or.inr (hm' e (Or.inl rfl)))) e' (hOR e' (Or.inr (hm' e' (Or.inr rfl)))) hsum'
      with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hxa with h3 | h3
    exacts [hxe.1 (h3.trans h1), hxe.2 (h3.trans h2), hxe.2 (h3.trans h1), hxe.1 (h3.trans h2)]

/-- A representation whose residue forces two members of `F'`. -/
lemma two_old {Q : ℕ} {b c : ZMod Q} (hbc : c ≠ b) {F : Finset ℕ}
    (hF : ∀ f ∈ F, (f : ZMod Q) ≠ b) (D : Multiset ℕ)
    (hmem : ∀ d ∈ D, d ∈ F ∨ (d : ZMod Q) = c)
    (hsum : (D.sum : ZMod Q) = b + ((D.card : ZMod Q) - 1) * c) :
    2 ≤ D.countP (· ∈ F) := by
  have hrest : ∀ E : Multiset ℕ, (∀ d ∈ E, (d : ZMod Q) = c) → (E.sum : ZMod Q) = E.card * c := by
    intro E hE
    induction E using Multiset.induction with
    | empty => simp
    | cons a E ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, ih fun d hd =>
        hE d (Multiset.mem_cons_of_mem hd), hE a (Multiset.mem_cons_self _ _)]
      push_cast; ring
  by_contra h
  have hsplit := Multiset.filter_add_not (· ∈ F) D
  have hsn : ((D.filter (· ∉ F)).sum : ZMod Q) = (D.filter (· ∉ F)).card * c :=
    hrest _ fun d hd => by
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hd
      exact (hmem d h1).resolve_left h2
  have hs : (D.sum : ZMod Q) = ((D.filter (· ∈ F)).sum : ZMod Q) + (D.filter (· ∉ F)).card * c := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.sum_add, Nat.cast_add, hsn]
  have hc : D.card = (D.filter (· ∈ F)).card + (D.filter (· ∉ F)).card := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.card_add]
  rw [Multiset.countP_eq_card_filter] at h
  rcases (by omega : (D.filter (· ∈ F)).card = 0 ∨ (D.filter (· ∈ F)).card = 1) with h0 | h1
  · rw [Multiset.card_eq_zero] at h0
    rw [hs, hc, h0] at hsum
    simp only [Multiset.sum_zero, Nat.cast_zero, zero_add, Multiset.card_zero] at hsum
    exact hbc (by linear_combination hsum)
  · obtain ⟨f, hf⟩ := Multiset.card_eq_one.1 h1
    have hfm := Multiset.mem_filter.1 (hf ▸ Multiset.mem_singleton_self f :
      f ∈ D.filter (· ∈ F))
    rw [hs, hc, hf] at hsum
    simp only [Multiset.sum_singleton, Multiset.card_singleton] at hsum
    push_cast at hsum
    exact hF f hfm.2 (by linear_combination hsum)

/-- A pair of distinct residues from a set containing more than half of all classes. -/
lemma exists_two_classes {Q : ℕ} [NeZero Q] (A : Finset (ZMod Q)) (hA : Q < 2 * A.card)
    (t : ZMod Q) : ∃ r1 ∈ A, ∃ r2 ∈ A, r1 + r2 = t := by
  have h : ∃ r1 ∈ A, r1 ∈ A.image (fun r => t - r) := by
    by_contra h
    push Not at h
    have hd : Disjoint A (A.image fun r => t - r) := disjoint_left.2 h
    have h1 := card_union_of_disjoint hd
    rw [card_image_of_injective _ sub_right_injective] at h1
    have h2 := card_le_univ (A ∪ A.image fun r => t - r)
    rw [ZMod.card] at h2
    omega
  obtain ⟨r1, h1, h2⟩ := h
  obtain ⟨r2, h3, rfl⟩ := mem_image.1 h2
  exact ⟨_, h1, r2, h3, by ring⟩

end ErdosNathansonSimultaneousOrders
