import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

/-!
# Disjoint saturated chains between two levels

The theorem of Lehman and Ron: if the members of two families of sets, of sizes `s` and `s + d`, are
matched by inclusion, then there are pairwise disjoint saturated chains that join the two families.
The chains need not join the matched pairs.
-/

open Finset

namespace DeepIntersectingShadows

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The sets of size `l` between a lower and an upper member with indices in `I`. -/
def btw (b u : ℕ → Finset α) (l : ℕ) (I : Finset ℕ) : Finset (Finset α) :=
  univ.filter fun q => #q = l ∧ (∃ i ∈ I, b i ⊆ q) ∧ ∃ j ∈ I, q ⊆ u j

lemma mem_btw {b u : ℕ → Finset α} {l : ℕ} {I : Finset ℕ} {q : Finset α} :
    q ∈ btw b u l I ↔ #q = l ∧ (∃ i ∈ I, b i ⊆ q) ∧ ∃ j ∈ I, q ⊆ u j := by simp [btw]

/-- A matching by inclusion between the sets `b i` of size `s` and the sets `u i` of size `s + d`. -/
structure Matched (b u : ℕ → Finset α) (s d : ℕ) (I : Finset ℕ) : Prop where
  injb : Set.InjOn b I
  inju : Set.InjOn u I
  cardb : ∀ i ∈ I, #(b i) = s
  cardu : ∀ i ∈ I, #(u i) = s + d
  sub : ∀ i ∈ I, b i ⊆ u i

/-- Disjoint saturated chains `c 0 i ⊂ ⋯ ⊂ c d i` from the sets `b i` to the sets `u i`. -/
structure Joined (b u : ℕ → Finset α) (s d : ℕ) (I : Finset ℕ) (c : ℕ → ℕ → Finset α) : Prop where
  first : ∀ i ∈ I, c 0 i = b i
  last : ∀ i ∈ I, c d i ∈ I.image u
  inj : ∀ j ≤ d, Set.InjOn (c j) I
  card : ∀ j ≤ d, ∀ i ∈ I, #(c j i) = s + j
  step : ∀ j < d, ∀ i ∈ I, c j i ⊆ c (j + 1) i

variable {b u : ℕ → Finset α} {s d : ℕ} {I : Finset ℕ}

omit [DecidableEq α] [Fintype α] in
lemma Matched.mono (h : Matched b u s d I) {J : Finset ℕ} (hJ : J ⊆ I) : Matched b u s d J :=
  ⟨h.injb.mono (coe_subset.2 hJ), h.inju.mono (coe_subset.2 hJ), fun i hi => h.cardb i (hJ hi),
    fun i hi => h.cardu i (hJ hi), fun i hi => h.sub i (hJ hi)⟩

omit [Fintype α] in
lemma Joined.subset {c : ℕ → ℕ → Finset α} (h : Joined b u s d I c) {i : ℕ} (hi : i ∈ I) :
    ∀ {j k : ℕ}, j ≤ k → k ≤ d → c j i ⊆ c k i := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; exact Subset.rfl
  | succ k _ ih => intro hk; exact (ih (by omega)).trans (h.step k (by omega) i hi)

lemma Joined.mem_btw {c : ℕ → ℕ → Finset α} (h : Joined b u s d I c) {i j : ℕ} (hi : i ∈ I)
    (hj : j ≤ d) : c j i ∈ btw b u (s + j) I := by
  obtain ⟨k, hk, hk'⟩ := mem_image.1 (h.last i hi)
  exact DeepIntersectingShadows.mem_btw.2 ⟨h.card j hj i hi,
    ⟨i, hi, by rw [← h.first i hi]; exact h.subset hi (Nat.zero_le _) hj⟩,
    ⟨k, hk, by rw [hk']; exact h.subset hi hj le_rfl⟩⟩

/-- If every part of the matching has enough sets on an intermediate level, that level can be
inserted. -/
lemma exists_middle (h : Matched b u s d I) {l : ℕ} (hl : ∀ J ⊆ I, #J ≤ #(btw b u l J)) :
    ∃ q : ℕ → Finset α, Set.InjOn q I ∧ (∀ i ∈ I, #(q i) = l ∧ b i ⊆ q i) ∧
      ∃ u' : ℕ → Finset α, Set.InjOn u' I ∧ ∀ i ∈ I, u' i ∈ I.image u ∧ q i ⊆ u' i := by
  classical
  set P := btw b u l I
  -- the split graph: a middle set is matched with itself or used by a path
  let N : ↥I ⊕ ↥P → Finset (↥P ⊕ ↥I) := fun x => match x with
    | .inl i => univ.filter fun y => match y with
      | .inl p => b i ⊆ p
      | .inr _ => False
    | .inr p => univ.filter fun y => match y with
      | .inl p' => p' = p
      | .inr j => (p : Finset α) ⊆ u j
  have hN1 : ∀ (i : ↥I) (p : ↥P), .inl p ∈ N (.inl i) ↔ b i ⊆ p := fun i p => by simp [N]
  have hN2 : ∀ i j : ↥I, .inr j ∉ N (.inl i) := fun i j => by simp [N]
  have hN3 : ∀ p p' : ↥P, .inl p' ∈ N (.inr p) ↔ p' = p := fun i p => by simp [N]
  have hN4 : ∀ (p : ↥P) (j : ↥I), .inr j ∈ N (.inr p) ↔ (p : Finset α) ⊆ u j := fun i p => by simp [N]
  obtain ⟨f, hf1, hf2⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 (by
    intro S
    set SB := univ.filter fun i : ↥I => Sum.inl i ∈ S with hSB
    set SP := univ.filter fun p : ↥P => Sum.inr p ∈ S with hSP
    have hS : #S = #SB + #SP := by
      rw [← card_toLeft_add_card_toRight]
      congr 2 <;> ext x <;> simp [SB, SP]
    set NP := univ.filter fun p : ↥P => ∃ i ∈ SB, b i ⊆ p with hNP
    set NU := univ.filter fun j : ↥I => ∃ p ∈ SP, (p : Finset α) ⊆ u j with hNU
    have hNS : #(NP ∪ SP) + #NU ≤ #(S.biUnion N) := by
      rw [← card_toLeft_add_card_toRight]
      refine Nat.add_le_add (card_le_card fun p hp => ?_) (card_le_card fun j hj => ?_)
      · rw [mem_toLeft, mem_biUnion]
        rcases mem_union.1 hp with hp | hp
        · obtain ⟨-, i, hi, h1⟩ := mem_filter.1 hp
          exact ⟨_, (mem_filter.1 hi).2, (hN1 i p).2 h1⟩
        · exact ⟨_, (mem_filter.1 hp).2, (hN3 p p).2 rfl⟩
      · rw [mem_toRight, mem_biUnion]
        obtain ⟨-, p, hp, h1⟩ := mem_filter.1 hj
        exact ⟨_, (mem_filter.1 hp).2, (hN4 p j).2 h1⟩
    -- the pairs that are not covered by `NU`
    set J := (SB \ NU).map (Function.Embedding.subtype _) with hJ
    have hJI : J ⊆ I := fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.1 hi; exact i'.2
    have h1 : #(btw b u l J) ≤ #(NP \ SP) := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun q hq => ?_
      obtain ⟨h2, ⟨i, hi, h3⟩, j, hj, h4⟩ := mem_btw.1 hq
      have hqP : q ∈ P := mem_btw.2 ⟨h2, ⟨i, hJI hi, h3⟩, j, hJI hj, h4⟩
      obtain ⟨i', hi', rfl⟩ := mem_map.1 hi
      obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
      refine mem_map.2 ⟨⟨q, hqP⟩, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, i', (mem_sdiff.1 hi').1, h3⟩,
        fun h5 => (mem_sdiff.1 hj').2 (mem_filter.2 ⟨mem_univ _, _, h5, h4⟩)⟩, rfl⟩
    have h2 := hl J hJI
    rw [hJ, card_map] at h2
    have h3 : #SB ≤ #(SB \ NU) + #NU := by
      have := card_sdiff_add_card (s := SB) (t := NU)
      have := card_le_card (subset_union_left : SB ⊆ SB ∪ NU)
      omega
    have h4 := card_sdiff_add_card (s := NP) (t := SP)
    rw [← hJ] at h2
    omega)
  -- the matching is perfect
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hf1, by simp [add_comm]⟩
  have hB : ∀ i : ↥I, ∃ p : ↥P, f (.inl i) = .inl p ∧ b i ⊆ p := fun i => by
    have h1 := hf2 (.inl i)
    rcases h2 : f (.inl i) with p | j
    · rw [h2, hN1] at h1; exact ⟨p, rfl, h1⟩
    · rw [h2] at h1; exact absurd h1 (hN2 i j)
  choose p hp1 hp2 using hB
  have hP : ∀ i : ↥I, ∃ j : ↥I, f (.inr (p i)) = .inr j ∧ (p i : Finset α) ⊆ u j := fun i => by
    have h1 := hf2 (.inr (p i))
    rcases h2 : f (.inr (p i)) with p' | j
    · rw [h2, hN3] at h1
      rw [h1, ← hp1 i] at h2
      exact absurd (hf1 h2) (by simp)
    · rw [h2, hN4] at h1; exact ⟨j, rfl, h1⟩
  choose w hw1 hw2 using hP
  have hpi : Function.Injective p := fun i j hij => by
    have : f (.inl i) = f (.inl j) := by rw [hp1, hp1, hij]
    simpa using hf1 this
  have hwi : Function.Injective w := fun i j hij => by
    have : f (.inr (p i)) = f (.inr (p j)) := by rw [hw1, hw1, hij]
    exact hpi (by simpa using hf1 this)
  refine ⟨fun i => if hi : i ∈ I then p ⟨i, hi⟩ else ∅, fun i hi j hj hij => ?_, fun i hi => ?_,
    fun i => if hi : i ∈ I then u (w ⟨i, hi⟩) else ∅, fun i hi j hj hij => ?_, fun i hi => ?_⟩
  · rw [mem_coe] at hi hj
    simp only [hi, hj, dite_true] at hij
    exact congrArg Subtype.val (hpi (Subtype.ext hij))
  · simp only [hi, dite_true]
    exact ⟨(mem_btw.1 (p ⟨i, hi⟩).2).1, hp2 ⟨i, hi⟩⟩
  · rw [mem_coe] at hi hj
    simp only [hi, hj, dite_true] at hij
    exact congrArg Subtype.val (hwi (Subtype.ext (h.inju (w _).2 (w _).2 hij)))
  · simp only [hi, dite_true]
    exact ⟨mem_image_of_mem _ (w _).2, hw2 _⟩

omit [Fintype α] in
/-- Chains through an inserted level. -/
lemma Joined.trans {q u' : ℕ → Finset α} {d₁ d₂ : ℕ} {c₁ c₂ : ℕ → ℕ → Finset α}
    (h₁ : Joined b q s d₁ I c₁) (h₂ : Joined q u' (s + d₁) d₂ I c₂)
    (hu : ∀ i ∈ I, u' i ∈ I.image u) : ∃ c, Joined b u s (d₁ + d₂) I c := by
  classical
  -- the index of the second chain that continues the first one
  have hex : ∀ i ∈ I, ∃ k ∈ I, q k = c₁ d₁ i := fun i hi => mem_image.1 (h₁.last i hi)
  choose! κ hκ1 hκ2 using hex
  have hκi : Set.InjOn κ I := fun i hi j hj hij => by
    refine h₁.inj d₁ le_rfl hi hj ?_
    rw [← hκ2 i hi, ← hκ2 j hj, hij]
  have hglue : ∀ i ∈ I, c₂ 0 (κ i) = c₁ d₁ i := fun i hi => by rw [h₂.first _ (hκ1 i hi), hκ2 i hi]
  let c : ℕ → ℕ → Finset α := fun j i => if j ≤ d₁ then c₁ j i else c₂ (j - d₁) (κ i)
  have hc1 : ∀ {j}, j ≤ d₁ → c j = c₁ j := fun hj => by funext i; simp only [c]; rw [ite_eq_left hj]
  have hc2 : ∀ {j}, d₁ ≤ j → ∀ i ∈ I, c j i = c₂ (j - d₁) (κ i) := fun {j} hj i hi => by
    rcases eq_or_lt_of_le hj with rfl | h
    · rw [hc1 le_rfl, Nat.sub_self, hglue i hi]
    · simp only [c]; rw [ite_eq_right (by omega)]
  refine ⟨c, fun i hi => by rw [hc1 (Nat.zero_le _)]; exact h₁.first i hi, fun i hi => ?_,
    fun j hj => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_⟩
  · rw [hc2 (by omega) i hi, Nat.add_sub_cancel_left]
    obtain ⟨k, hk, hk'⟩ := mem_image.1 (h₂.last _ (hκ1 i hi))
    rw [← hk']; exact hu k hk
  · rcases le_total j d₁ with h | h
    · rw [hc1 h]; exact h₁.inj j h
    · intro i hi i' hi' hii
      rw [hc2 h i hi, hc2 h i' hi'] at hii
      exact hκi hi hi' (h₂.inj (j - d₁) (by omega) (hκ1 i hi) (hκ1 i' hi') hii)
  · rcases le_total j d₁ with h | h
    · rw [hc1 h]; exact h₁.card j h i hi
    · rw [hc2 h i hi, h₂.card (j - d₁) (by omega) _ (hκ1 i hi)]; omega
  · rcases lt_or_ge j d₁ with h | h
    · rw [hc1 h.le, hc1 h]; exact h₁.step j h i hi
    · rw [hc2 h i hi, hc2 (by omega) i hi, show j + 1 - d₁ = j - d₁ + 1 by omega]
      exact h₂.step _ (by omega) _ (hκ1 i hi)

/-- **The theorem of Lehman and Ron.** -/
theorem exists_chains : ∀ (m : ℕ) {b u : ℕ → Finset α} {s d : ℕ} {I : Finset ℕ}, #I = m →
    Matched b u s d I → ∃ c, Joined b u s d I c := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro b u s d
  induction d using Nat.strong_induction_on generalizing b u s with
  | _ d ihd =>
  intro I hI h
  rcases Nat.lt_or_ge d 2 with hd | hd
  · -- at most one step
    refine ⟨fun j => if j = 0 then b else u, fun i _ => rfl, fun i hi => ?_, fun j hj => ?_,
      fun j hj i hi => ?_, fun j hj i hi => ?_⟩
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · refine mem_image.2 ⟨i, hi, (eq_of_subset_of_card_le (h.sub i hi) ?_).symm⟩
        rw [h.cardb i hi, h.cardu i hi, add_zero]
      · exact mem_image_of_mem _ hi
    · split_ifs; exacts [h.injb, h.inju]
    · split_ifs with h0
      · rw [h.cardb i hi, h0, add_zero]
      · rw [h.cardu i hi]; omega
    · obtain rfl : j = 0 := by omega
      simpa using h.sub i hi
  -- the insertion of one level
  have key : ∀ e, 1 ≤ e → e < d → m ≤ #(btw b u (s + e) I) → ∃ c, Joined b u s d I c := by
    intro e he1 he2 he3
    obtain ⟨q, hq1, hq2, u', hu1, hu2⟩ := exists_middle h (l := s + e) fun J hJ => by
      rcases eq_or_ne J I with rfl | hne
      · rw [hI]; exact he3
      · have hlt : #J < m := hI ▸ card_lt_card (hJ.ssubset_of_ne hne)
        obtain ⟨c, hc⟩ := ihm _ hlt rfl (h.mono hJ)
        exact card_le_card_of_injOn (c e) (fun i hi => hc.mem_btw hi he2.le) (hc.inj e he2.le)
    have hcu : ∀ i ∈ I, #(u' i) = s + d := fun i hi => by
      obtain ⟨k, hk, hk'⟩ := mem_image.1 (hu2 i hi).1
      rw [← hk']; exact h.cardu k hk
    obtain ⟨c₁, h1⟩ := ihd e he2 (b := b) (u := q) (s := s) hI
      ⟨h.injb, hq1, h.cardb, fun i hi => (hq2 i hi).1, fun i hi => (hq2 i hi).2⟩
    obtain ⟨c₂, h2⟩ := ihd (d - e) (by omega) (b := q) (u := u') (s := s + e) hI
      ⟨hq1, hu1, fun i hi => (hq2 i hi).1, fun i hi => by rw [hcu i hi]; omega,
        fun i hi => (hu2 i hi).2⟩
    have := h1.trans h2 fun i hi => (hu2 i hi).1
    rwa [show e + (d - e) = d by omega] at this
  by_contra hcon
  have hP : #(btw b u (s + 1) I) < m := by
    by_contra hge; exact hcon (key 1 le_rfl (by omega) (not_lt.1 hge))
  have hR : #(btw b u (s + (d - 1)) I) < m := by
    by_contra hge; exact hcon (key (d - 1) (by omega) (by omega) (not_lt.1 hge))
  set P := btw b u (s + 1) I
  set R := btw b u (s + (d - 1)) I
  obtain ⟨o, ho⟩ : I.Nonempty := card_pos.1 (by omega)
  set J := I.erase o with hJ
  have hJI : J ⊆ I := erase_subset _ _
  have hJc : #J + 1 = m := by rw [hJ, card_erase_of_mem ho, hI]; omega
  obtain ⟨c, hc⟩ := ihm #J (by omega) rfl (h.mono hJI)
  have hsubP : ∀ {l : ℕ}, btw b u l J ⊆ btw b u l I := by
    intro l q hq
    obtain ⟨h1, ⟨i, hi, h2⟩, j, hj, h3⟩ := mem_btw.1 hq
    exact mem_btw.2 ⟨h1, ⟨i, hJI hi, h2⟩, j, hJI hj, h3⟩
  -- the chains of the smaller family cover both levels
  have hPc : J.image (c 1) = P := eq_of_subset_of_card_le
    (image_subset_iff.2 fun i hi => hsubP (hc.mem_btw hi (by omega)))
    (by rw [card_image_of_injOn (hc.inj 1 (by omega))]; omega)
  have hRc : J.image (c (d - 1)) = R := eq_of_subset_of_card_le
    (image_subset_iff.2 fun i hi => hsubP (hc.mem_btw hi (by omega)))
    (by rw [card_image_of_injOn (hc.inj (d - 1) (by omega))]; omega)
  have hUc : J.image (c d) = J.image u := eq_of_subset_of_card_le
    (image_subset_iff.2 fun i hi => hc.last i hi)
    (by rw [card_image_of_injOn (hc.inj d le_rfl)]; exact card_image_le)
  let A : Finset α → ℕ := fun x => #(P.filter fun p => x ⊆ p)
  let Z : Finset α → ℕ := fun x => #(R.filter fun q => q ⊆ x)
  -- the degree inequalities along a chain
  have hA : ∀ i ∈ J, #(I.filter fun j => c (d - 1) i ⊆ u j) + 1 ≤ A (b i) := by
    intro i hi
    have hsub : ∀ {j}, j ≤ d → b i ⊆ c j i := fun hj => by
      rw [← hc.first i hi]; exact hc.subset hi (Nat.zero_le _) hj
    have h1 : c 1 i ⊆ c (d - 1) i := hc.subset hi (by omega) (by omega)
    have h2 : c 1 i ∉ (I.filter fun j => c (d - 1) i ⊆ u j).image
        (fun j => b i ∪ (u j \ c (d - 1) i)) := fun hm => by
      obtain ⟨j, hj, he⟩ := mem_image.1 hm
      obtain ⟨hjI, hj'⟩ := mem_filter.1 hj
      have h3 : u j \ c (d - 1) i ⊆ ∅ := fun x hx => by
        have : x ∈ c 1 i := he ▸ mem_union_right _ hx
        exact absurd (h1 this) (mem_sdiff.1 hx).2
      have h4 := card_sdiff_of_subset hj'
      rw [subset_empty.1 h3, card_empty, h.cardu j hjI, hc.card (d - 1) (by omega) i hi] at h4
      omega
    rw [← card_image_of_injOn (s := I.filter fun j => c (d - 1) i ⊆ u j)
      (f := fun j => b i ∪ (u j \ c (d - 1) i)), ← card_insert_of_notMem h2]
    · refine card_le_card fun q hq => ?_
      rcases mem_insert.1 hq with rfl | hq
      · exact mem_filter.2 ⟨hsubP (hc.mem_btw hi (by omega)), hsub (by omega)⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
        obtain ⟨hjI, hj'⟩ := mem_filter.1 hj
        refine mem_filter.2 ⟨mem_btw.2 ⟨?_, ⟨i, hJI hi, subset_union_left⟩, j, hjI,
          union_subset ((hsub (by omega)).trans hj') sdiff_subset⟩, subset_union_left⟩
        rw [card_union_of_disjoint, h.cardb i (hJI hi), card_sdiff_of_subset hj', h.cardu j hjI,
          hc.card (d - 1) (by omega) i hi]
        · omega
        · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (hsub (by omega) hx)
    · intro j hj j' hj' he
      obtain ⟨hjI, h3⟩ := mem_filter.1 (mem_coe.1 hj)
      obtain ⟨hjI', h3'⟩ := mem_filter.1 (mem_coe.1 hj')
      refine h.inju hjI hjI' ?_
      have hs : ∀ {k}, c (d - 1) i ⊆ u k → c (d - 1) i ∪ (b i ∪ (u k \ c (d - 1) i)) = u k := fun hk => by
        rw [← union_assoc, union_eq_left.2 (hsub (by omega)), union_sdiff_of_subset hk]
      simp only at he
      rw [← hs h3, he, hs h3']
  have hZ : ∀ i ∈ J, #(I.filter fun j => b j ⊆ c 1 i) + 1 ≤ Z (c d i) := by
    intro i hi
    have hsub : ∀ {j}, j ≤ d → c j i ⊆ c d i := fun hj => hc.subset hi hj le_rfl
    have h1 : c 1 i ⊆ c (d - 1) i := hc.subset hi (by omega) (by omega)
    obtain ⟨k, hk, hk'⟩ := mem_image.1 (hc.last i hi)
    have h2 : c (d - 1) i ∉ (I.filter fun j => b j ⊆ c 1 i).image
        (fun j => c d i \ (c 1 i \ b j)) := fun hm => by
      obtain ⟨j, hj, he⟩ := mem_image.1 hm
      obtain ⟨hjI, hj'⟩ := mem_filter.1 hj
      have h3 : c 1 i \ b j ⊆ ∅ := fun x hx => by
        have : x ∈ c (d - 1) i := h1 (mem_sdiff.1 hx).1
        rw [← he] at this
        exact absurd hx (mem_sdiff.1 this).2
      have h4 := card_sdiff_of_subset hj'
      rw [subset_empty.1 h3, card_empty, h.cardb j hjI, hc.card 1 (by omega) i hi] at h4
      omega
    rw [← card_image_of_injOn (s := I.filter fun j => b j ⊆ c 1 i)
      (f := fun j => c d i \ (c 1 i \ b j)), ← card_insert_of_notMem h2]
    · refine card_le_card fun q hq => ?_
      rcases mem_insert.1 hq with rfl | hq
      · exact mem_filter.2 ⟨hsubP (hc.mem_btw hi (by omega)), hsub (by omega)⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
        obtain ⟨hjI, hj'⟩ := mem_filter.1 hj
        have h5 : c 1 i \ b j ⊆ c d i := sdiff_subset.trans (hsub (by omega))
        refine mem_filter.2 ⟨mem_btw.2 ⟨?_, ⟨j, hjI, fun x hx => ?_⟩, k, hJI hk,
          hk' ▸ sdiff_subset⟩, sdiff_subset⟩
        · rw [card_sdiff_of_subset h5, card_sdiff_of_subset hj', hc.card d le_rfl i hi,
            hc.card 1 (by omega) i hi, h.cardb j hjI]
          omega
        · exact mem_sdiff.2 ⟨hsub (by omega) (hj' hx), fun h6 => (mem_sdiff.1 h6).2 hx⟩
    · intro j hj j' hj' he
      obtain ⟨hjI, h3⟩ := mem_filter.1 (mem_coe.1 hj)
      obtain ⟨hjI', h3'⟩ := mem_filter.1 (mem_coe.1 hj')
      refine h.injb hjI hjI' ?_
      have hs : ∀ {k}, b k ⊆ c 1 i → c 1 i ∩ (c d i \ (c 1 i \ b k)) = b k := fun {k} hk => by
        ext x
        simp only [mem_inter, mem_sdiff, not_and, not_not]
        exact ⟨fun h => h.2.2 h.1, fun h => ⟨hk h, hsub (by omega) (hk h), fun _ => h⟩⟩
      simp only at he
      rw [← hs h3, he, hs h3']
  -- double counting on both levels
  have e1 : ∑ i ∈ J, #(I.filter fun j => c (d - 1) i ⊆ u j) = ∑ j ∈ I, Z (u j) := by
    rw [← sum_image (f := fun q => #(I.filter fun j => q ⊆ u j)) (hc.inj (d - 1) (by omega)), hRc]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun q j => q ⊆ u j)
  have e2 : ∑ i ∈ J, #(I.filter fun j => b j ⊆ c 1 i) = ∑ j ∈ I, A (b j) := by
    rw [← sum_image (f := fun q => #(I.filter fun j => b j ⊆ q)) (hc.inj 1 (by omega)), hPc]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun q j => b j ⊆ q)
  have e3 : ∑ i ∈ J, Z (c d i) = ∑ j ∈ J, Z (u j) := by
    rw [← sum_image (f := Z) (hc.inj d le_rfl), hUc,
      sum_image (h.inju.mono (coe_subset.2 hJI))]
  have f1 := sum_le_sum hA
  have f2 := sum_le_sum hZ
  rw [sum_add_distrib, e1] at f1
  rw [sum_add_distrib, e2, e3] at f2
  have g1 := sum_erase_add I (fun j => Z (u j)) ho
  have g2 := sum_erase_add I (fun j => A (b j)) ho
  rw [← hJ] at g1 g2
  have g3 : 1 ≤ A (b o) := by
    have hbu : #(b o) < #(u o) := by rw [h.cardb o ho, h.cardu o ho]; omega
    obtain ⟨q, h3, h4, h5⟩ := exists_subsuperset_card_eq (h.sub o ho) (n := s + 1)
      (by rw [h.cardb o ho]; omega) (by rw [h.cardu o ho]; omega)
    exact card_pos.2 ⟨q, mem_filter.2 ⟨mem_btw.2 ⟨h5, ⟨o, ho, h3⟩, o, ho, h4⟩, h3⟩⟩
  omega

end DeepIntersectingShadows
