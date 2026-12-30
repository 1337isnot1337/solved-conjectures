import Conjectures.FaithfulUniversalGraphs.Minors

/-!
# Two chains with the same ends

`lemma_six`: if two chains of linked cliques in a graph without a `K_t` minor have the same first and the same last
clique, then the cliques with the same index are almost equal.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {V : Type u} {G : SimpleGraph V} {t κ q a β m : ℕ} {Q Q' : ℕ → Finset V}

/-- The separation `(L, R)` that belongs to the inner clique `Q i`, with Step 1 of the written proof as the last
property. -/
lemma exists_sides [Fintype V] (hp : Params t κ q a β) (hG : NoMinor t G) (h : Chain G a q m Q)
    (h' : Chain G a q m Q') {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    ∃ L R : Set V, (∀ K : Finset V, G.IsClique (K : Set V) → (K : Set V) ⊆ L ∨ (K : Set V) ⊆ R) ∧
      (∀ j < i, (Q j : Set V) ⊆ L) ∧ (∀ l, i < l → l ≤ m → (Q l : Set V) ⊆ R) ∧
      (∀ K : Finset V, (K : Set V) ⊆ L → (K : Set V) ⊆ R → (K \ Q i).card < κ) ∧
      ∀ j < m, ((Q' j : Set V) ⊆ L ∧ (Q' (j + 1) : Set V) ⊆ R ∨
          (Q' j : Set V) ⊆ R ∧ (Q' (j + 1) : Set V) ⊆ L) →
        q ≤ (Q' j ∩ Q i).card + κ + a ∨ q ≤ (Q' (j + 1) ∩ Q i).card + κ + a := by
  obtain ⟨J, -, hJc, hJ⟩ := lemma_five hp hG h hi0 him
  let S := Q i ∪ J
  let A : Set V := {v | v ∉ Q i ∧ v ∉ J}
  have hA : ∀ v, v ∉ S → v ∈ A := fun v hv => by
    simp only [S, mem_union, not_or] at hv; exact hv
  let M : Set V := {v | v ∉ S ∧ ∃ j < i, ∃ x ∈ Q j, x ∉ S ∧ Reach G A x v}
  have hMadj : ∀ x ∈ M, ∀ y, y ∉ S → G.Adj x y → y ∈ M := by
    rintro x ⟨-, j, hj, z, hz, hzS, hzx⟩ y hy hxy
    exact ⟨hy, j, hj, z, hz, hzS, hzx.tail ⟨hxy, hA y hy⟩⟩
  have hSQ : ∀ K : Finset V, (K : Set V) ⊆ S → (K \ Q i).card < κ := fun K hK =>
    (card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      exact (mem_union.1 (hK h1)).resolve_left h2).trans_lt hJc
  refine ⟨{v | v ∈ S ∨ v ∈ M}, {v | v ∈ S ∨ v ∉ M}, fun K hK => ?_, fun j hj x hx => ?_,
    fun l hl hlm x hx => ?_, fun K h1 h2 => ?_, fun j hj hside => ?_⟩
  · by_cases hc : ∃ x ∈ K, x ∈ M
    · obtain ⟨x, hx, hxM⟩ := hc
      refine .inl fun y hy => ?_
      by_cases hyS : y ∈ S
      · exact .inl hyS
      · by_cases hxy : x = y
        · exact .inr (hxy ▸ hxM)
        · exact .inr (hMadj x hxM y hyS (hK hx hy hxy))
    · push Not at hc
      exact .inr fun y hy => .inr (hc y hy)
  · by_cases hxS : x ∈ S
    · exact .inl hxS
    · exact .inr ⟨hxS, j, hj, x, hx, hxS, .refl⟩
  · refine .inr ?_
    rintro ⟨-, j, hj, z, hz, hzS, hzx⟩
    exact hJ j hj l hl hlm z hz x hx (fun h1 => hzS (mem_union_right _ h1)) hzx
  · refine hSQ K fun x hx => ?_
    rcases h1 hx with h3 | h3
    · exact h3
    · exact (h2 hx).resolve_right fun h4 => h4 h3
  · have hno : ∀ x ∈ Q' j \ S, ∀ y ∈ Q' (j + 1) \ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := (h1 hx1).resolve_left hx2
        exact ((h2 hy1).resolve_left hy2) (hMadj x h3 y hy2 hxy)
      · have h3 := (h2 hy1).resolve_left hy2
        exact ((h1 hx1).resolve_left hx2) (hMadj y h3 x hx2 hxy.symm)
    have hcase : (Q' j \ S).card < a ∨ (Q' (j + 1) \ S).card < a := by
      by_contra! hc
      have h1 := (h'.link j hj).right _ sdiff_subset hc.1
      exact absurd (h1.trans_le hc.2) (not_lt.2 (card_le_card fun y hy => by
        simp only [mem_filter]
        exact ⟨(mem_sdiff.1 hy).1, fun x hx => hno x hx y hy⟩))
    have key : ∀ K : Finset V, K.card = q → (K \ S).card < a → q ≤ (K ∩ Q i).card + κ + a := by
      intro K hK h1
      have h2 : K ⊆ (K \ S) ∪ ((K ∩ Q i) ∪ J) := fun x hx => by
        simp only [S, mem_union, mem_sdiff, mem_inter]; tauto
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h4 := card_union_le (K ∩ Q i) J
      omega
    exact hcase.imp (key _ (h'.link j hj).card_left) (key _ (h'.link j hj).card_right)

/-- **Lemma 6.** Two chains with the same first and the same last clique have almost the same cliques. -/
theorem lemma_six [Fintype V] (hp : Params t κ q a β) (hG : NoMinor t G) (hm : 0 < m)
    (h : Chain G a q m Q) (h' : Chain G a q m Q') (h0 : Q 0 = Q' 0) (h1 : Q m = Q' m) {i : ℕ} (hi : i ≤ m) :
    q ≤ (Q i ∩ Q' i).card + κ + a := by
  obtain ⟨-, ha, haκ, hκ, -, -⟩ := id hp
  let Big : ℕ → ℕ → Prop := fun i j => q ≤ (Q' j ∩ Q i).card + κ + a
  have hQc : ∀ i ≤ m, (Q i).card = q := fun i => h.card hm
  have hQc' : ∀ i ≤ m, (Q' i).card = q := fun i => h'.card hm
  -- uniqueness in both arguments
  have huniq : ∀ i ≤ m, ∀ j ≤ m, ∀ j' ≤ m, Big i j → Big i j' → j = j' := by
    intro i hi j hj j' hj' hb hb'
    by_contra hne
    have h2 : Disjoint (Q' j ∩ Q i) (Q' j' ∩ Q i) :=
      (h'.disj j hj j' hj' hne).mono inter_subset_left inter_subset_left
    have h3 := card_le_card (union_subset (inter_subset_right : Q' j ∩ Q i ⊆ Q i)
      (inter_subset_right : Q' j' ∩ Q i ⊆ Q i))
    rw [card_union_of_disjoint h2, hQc i hi] at h3
    simp only [Big] at hb hb'
    omega
  have huniq' : ∀ i ≤ m, ∀ i' ≤ m, ∀ j ≤ m, Big i j → Big i' j → i = i' := by
    intro i hi i' hi' j hj hb hb'
    by_contra hne
    have h2 : Disjoint (Q' j ∩ Q i) (Q' j ∩ Q i') :=
      (h.disj i hi i' hi' hne).mono inter_subset_right inter_subset_right
    have h3 := card_le_card (union_subset (inter_subset_left : Q' j ∩ Q i ⊆ Q' j)
      (inter_subset_left : Q' j ∩ Q i' ⊆ Q' j))
    rw [card_union_of_disjoint h2, hQc' j hj] at h3
    simp only [Big] at hb hb'
    omega
  have hb0 : Big 0 0 := by
    simp only [Big, h0, inter_self, hQc' 0 (Nat.zero_le _)]; omega
  have hbm : Big m m := by
    simp only [Big, h1, inter_self, hQc' m le_rfl]; omega
  -- Step 2
  have hstep2 : ∀ i ≤ m, ∃ j ≤ m, Big i j := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨0, Nat.zero_le _, hb0⟩
    rcases hi.lt_or_eq with him | rfl
    swap
    · exact ⟨i, le_rfl, hbm⟩
    obtain ⟨L, R, c1, c2, c3, c4, c5⟩ := exists_sides hp hG h h' hi0 him
    have hmL : ¬ (Q' m : Set V) ⊆ L := fun hL => by
      rw [← h1] at hL
      have h2 := c4 _ hL (c3 m him le_rfl)
      rw [sdiff_eq_self_of_disjoint (h.disj m le_rfl i hi him.ne'), hQc m le_rfl] at h2
      omega
    obtain ⟨j, hj, hjL, hjL'⟩ : ∃ j < m, (Q' j : Set V) ⊆ L ∧ ¬ (Q' (j + 1) : Set V) ⊆ L := by
      by_contra! hc
      have : ∀ j ≤ m, (Q' j : Set V) ⊆ L := fun j => by
        induction j with
        | zero => exact fun _ => h0 ▸ c2 0 hi0
        | succ j ih => exact fun hj => hc j hj (ih (by omega))
      exact hmL (this m le_rfl)
    rcases c5 j hj (.inl ⟨hjL, (c1 _ (h'.isClique hm (by omega))).resolve_left hjL'⟩) with h2 | h2
    exacts [⟨j, hj.le, h2⟩, ⟨j + 1, hj, h2⟩]
  choose! f hf hfB using hstep2
  have hf0 : f 0 = 0 := huniq 0 (Nat.zero_le _) _ (hf 0 (Nat.zero_le _)) _ (Nat.zero_le _)
    (hfB 0 (Nat.zero_le _)) hb0
  have hfm : f m = m := huniq m le_rfl _ (hf m le_rfl) _ le_rfl (hfB m le_rfl) hbm
  -- Steps 3 and 4
  have hmono : ∀ i i', i < i' → i' ≤ m → f i < f i' := by
    intro i i' hii hi'
    have hne : f i ≠ f i' := fun h2 => hii.ne (huniq' i (by omega) i' hi' (f i) (hf i (by omega))
      (hfB i (by omega)) (h2 ▸ hfB i' hi'))
    refine lt_of_le_of_ne ?_ hne
    rcases hi'.lt_or_eq with him | rfl
    swap
    · rw [hfm]; exact hf i hii.le
    obtain ⟨L, R, c1, c2, c3, c4, c5⟩ := exists_sides hp hG h h' (by omega : 0 < i') him
    by_contra! hlt
    -- Step 3
    have hstep3 : ∀ d j, j + d = m → f i' < j → (Q' j : Set V) ⊆ R := by
      intro d
      induction d with
      | zero =>
        intro j hj _
        rw [add_zero] at hj
        rw [hj, ← h1]; exact c3 m him le_rfl
      | succ d ih =>
        intro j hj hfj
        by_contra hR
        have hL := (c1 _ (h'.isClique hm (by omega : j ≤ m))).resolve_right hR
        rcases c5 j (by omega) (.inl ⟨hL, ih (j + 1) (by omega) (by omega)⟩) with h2 | h2
        · have := huniq i' hi' _ (hf i' hi') j (by omega) (hfB i' hi') h2
          omega
        · have := huniq i' hi' _ (hf i' hi') (j + 1) (by omega) (hfB i' hi') h2
          omega
    have hR := hstep3 (m - f i) (f i) (by have := hf i (by omega); omega) hlt
    have h2 := c4 (Q' (f i) ∩ Q i)
      ((coe_subset.2 inter_subset_right).trans (c2 i hii)) ((coe_subset.2 inter_subset_left).trans hR)
    have h3 : Disjoint (Q' (f i) ∩ Q i) (Q i') :=
      (h.disj i (by omega) i' hi' hii.ne).mono_left inter_subset_right
    rw [sdiff_eq_self_of_disjoint h3] at h2
    have h4 := hfB i (by omega)
    simp only [Big] at h4
    omega
  have hlow : ∀ i ≤ m, i ≤ f i := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hmono i (i + 1) (by omega) hi
      omega
  have hhigh : ∀ d i, i + d = m → f i ≤ i := fun d => by
    induction d with
    | zero => intro i hi; rw [add_zero] at hi; rw [hi, hfm]
    | succ d ih =>
      intro i hi
      have := ih (i + 1) (by omega)
      have := hmono i (i + 1) (by omega) (by omega)
      omega
  have hfi : f i = i := le_antisymm (hhigh (m - i) i (by omega)) (hlow i hi)
  have := hfB i hi
  rw [hfi] at this
  rw [inter_comm]
  exact this

end FaithfulUniversalGraphs
