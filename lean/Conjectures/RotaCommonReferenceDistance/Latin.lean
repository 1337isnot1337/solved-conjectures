import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Latin squares with prescribed cells in distinct symbol classes

For fewer than `n` cells of an `n × n` array there is a Latin square of order `n` whose entries in
those cells are pairwise distinct (`exists_latin_injOn`).  This is the case of the Evans completion
theorem in which every prescribed symbol is used once.  The proof is Smetaniuk's bordering
argument: one prescribed cell goes on the diagonal, the others go below it, and a square of order
`n - 1` is extended by repairing its columns one at a time.
-/

open Finset

namespace RotaCommonReferenceDistance

section Chain

variable {ι S : Type*} [DecidableEq ι] [DecidableEq S]

/-- Following the chain `s₀ = m i₁`, `a i₁ = m i₂`, … until it leaves the values of `m`. -/
lemma exists_chain (I : Finset ι) (m a : ι → S) (hm : Set.InjOn m I) :
    ∀ s₀ : S, (∀ i ∈ I, a i ≠ s₀) → Set.InjOn a I →
      ∃ J ⊆ I, ∃ t, (∀ i ∈ I, m i ≠ t) ∧
        insert t (J.image m) = insert s₀ (J.image a) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    intro s₀ h0 ha
    by_cases h : ∃ i ∈ I, m i = s₀
    · obtain ⟨i, hi, his⟩ := h
      obtain ⟨J, hJ, t, ht, he⟩ := ih (I.erase i) (erase_ssubset hi)
        (hm.mono (by simp)) (a i)
        (fun k hk hki => (mem_erase.1 hk).1 (ha (mem_erase.1 hk).2 hi hki))
        (ha.mono (by simp))
      refine ⟨insert i J, insert_subset hi (hJ.trans (erase_subset _ _)), t, ?_, ?_⟩
      · intro k hk hkt
        by_cases hki : k = i
        · subst hki
          have h1 : t ∈ insert (a k) (J.image a) := he ▸ mem_insert_self _ _
          rw [← hkt, his] at h1
          rcases mem_insert.1 h1 with h1 | h1
          · exact h0 k hk h1.symm
          · obtain ⟨l, hl, hls⟩ := mem_image.1 h1
            exact h0 l (mem_of_mem_erase (hJ hl)) hls
        · exact ht k (mem_erase.2 ⟨hki, hk⟩) hkt
      · rw [image_insert, image_insert, his, Finset.insert_comm, he]
    · push Not at h
      exact ⟨∅, empty_subset _, s₀, h, by simp⟩

end Chain

section Border

variable {S : Type*} [DecidableEq S]

/-- The state after the columns before `j` have been repaired.  Rows `1, …, N` and columns
`0, …, N - 1` of the smaller square are `A`; `L i c` are the new entries above the diagonal, and
`m i` is the symbol of row `i` of `A` still missing from row `i`. -/
structure Repaired (A : ℕ → ℕ → S) (j : ℕ) (L : ℕ → ℕ → S) (m : ℕ → S) : Prop where
  col : ∀ c < j, (range c).image (fun i => L i c) = (Icc 1 c).image (fun i => A i c)
  top : (Ico 1 j).image (L 0) = (Ico 1 j).image m
  row : ∀ i, 1 ≤ i → i < j →
    insert (m i) ((Ioo i j).image (L i)) = (Ico i j).image (A i)
  inj : Set.InjOn m (Ico 1 j : Finset ℕ)

lemma Repaired.succ {A : ℕ → ℕ → S} {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N)
    (hcol : ∀ c < N, Set.InjOn (fun i => A i c) (Icc 1 N : Finset ℕ)) {L : ℕ → ℕ → S} {m : ℕ → S}
    (h : Repaired A j L m) : ∃ L' m', Repaired A (j + 1) L' m' := by
  have hc := hcol j hjN
  obtain ⟨J, hJ, t, ht, he⟩ := exists_chain (Ico 1 j) m (fun i => A i j) h.inj (A j j)
    (fun i hi hij => by
      have hi := mem_Ico.1 hi
      have := hc (by simp; omega) (by simp; omega) hij
      omega)
    (hc.mono (by intro i; simp; omega))
  have hJ' : ∀ i ∈ J, 1 ≤ i ∧ i < j := fun i hi => mem_Ico.1 (hJ hi)
  have hout : ∀ s, (s = t ∨ ∃ i ∈ J, m i = s) ↔ (s = A j j ∨ ∃ i ∈ J, A i j = s) := by
    intro s
    have := congrArg (s ∈ ·) he
    simpa using this
  have htop : (insert t ((Ico 1 j).image m)) =
      (Ico 1 (j + 1)).image (fun i => if i = j then A j j else if i ∈ J then A i j else m i) := by
    ext s
    simp only [mem_insert, mem_image, mem_Ico]
    constructor
    · intro hs
      by_cases h1 : s = t ∨ ∃ i ∈ J, m i = s
      · rcases (hout s).1 h1 with h2 | ⟨i, hi, h2⟩
        · exact ⟨j, by omega, by simp [h2]⟩
        · have := hJ' i hi
          exact ⟨i, by omega, by rw [ite_eq_right (by omega), ite_eq_left hi, h2]⟩
      · rw [not_or] at h1
        rcases hs with hs | ⟨i, hi, his⟩
        · exact absurd hs h1.1
        · exact ⟨i, by omega, by
            rw [ite_eq_right (by omega), ite_eq_right (fun hh => h1.2 ⟨i, hh, his⟩), his]⟩
    · rintro ⟨i, hi, his⟩
      by_cases hij : i = j
      · rw [ite_eq_left hij] at his
        rcases (hout s).2 (Or.inl his.symm) with h2 | ⟨k, hk, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, hJ' k hk, h2⟩
      · rw [ite_eq_right hij] at his
        by_cases hiJ : i ∈ J
        · rw [ite_eq_left hiJ] at his
          rcases (hout s).2 (Or.inr ⟨i, hiJ, his⟩) with h2 | ⟨k, hk, h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨k, hJ' k hk, h2⟩
        · rw [ite_eq_right hiJ] at his
          exact Or.inr ⟨i, by omega, his⟩
  refine ⟨fun i c => if c = j then (if i = 0 then t else if i ∈ J then m i else A i j) else L i c,
    fun i => if i = j then A j j else if i ∈ J then A i j else m i, ?_, ?_, ?_, ?_⟩
  · intro c hcj
    by_cases hc' : c = j
    · subst hc'
      ext s
      simp only [ite_true, mem_image, mem_range, mem_Icc]
      constructor
      · rintro ⟨i, hi, his⟩
        have key : (s = t ∨ ∃ i ∈ J, m i = s) → ∃ a, (1 ≤ a ∧ a ≤ c) ∧ A a c = s := by
          intro h1
          rcases (hout s).1 h1 with h2 | ⟨i, hi, h2⟩
          · exact ⟨c, by omega, h2.symm⟩
          · have := hJ' i hi
            exact ⟨i, by omega, h2⟩
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0] at his
          exact key (Or.inl his.symm)
        · rw [ite_eq_right hi0] at his
          by_cases hiJ : i ∈ J
          · rw [ite_eq_left hiJ] at his
            exact key (Or.inr ⟨i, hiJ, his⟩)
          · rw [ite_eq_right hiJ] at his
            exact ⟨i, by omega, his⟩
      · rintro ⟨i, hi, his⟩
        have key : (s = A c c ∨ ∃ i ∈ J, A i c = s) →
            ∃ a < c, (if a = 0 then t else if a ∈ J then m a else A a c) = s := by
          intro h1
          rcases (hout s).2 h1 with h2 | ⟨i, hi, h2⟩
          · exact ⟨0, by omega, by simp [h2]⟩
          · have := hJ' i hi
            exact ⟨i, by omega, by rw [ite_eq_right (by omega), ite_eq_left hi, h2]⟩
        by_cases hic : i = c
        · subst hic
          exact key (Or.inl his.symm)
        · by_cases hiJ : i ∈ J
          · exact key (Or.inr ⟨i, hiJ, his⟩)
          · exact ⟨i, by omega, by rw [ite_eq_right (by omega), ite_eq_right hiJ, his]⟩
    · simp only [ite_eq_right hc']
      exact h.col c (by omega)
  · rw [← htop, ← h.top, Nat.Ico_succ_right_eq_insert_Ico hj1, image_insert]
    simp only [ite_true]
    congr 1
    exact image_congr fun c hc => by
      have : c < j := (mem_Ico.1 hc).2
      simp [this.ne]
  · intro i hi1 hij
    by_cases hij' : i = j
    · subst hij'
      have e0 : Ioo i (i + 1) = ∅ := by ext; simp; omega
      simp [e0]
    · have hlt : i < j := by omega
      have hr := h.row i hi1 hlt
      have e1 : Ioo i (j + 1) = insert j (Ioo i j) := by ext; simp; omega
      have e2 : Ico i (j + 1) = insert j (Ico i j) := by ext; simp; omega
      have e3 : (Ioo i j).image (fun c => if c = j then
          (if i = 0 then t else if i ∈ J then m i else A i j) else L i c) =
          (Ioo i j).image (L i) :=
        image_congr fun c hc => by
          have : c < j := (mem_Ioo.1 hc).2
          simp [this.ne]
      rw [e1, e2, image_insert, image_insert, e3, ← hr]
      simp only [ite_true, ite_eq_right hij', ite_eq_right (by omega : ¬ i = 0)]
      by_cases hiJ : i ∈ J
      · simp [hiJ]
      · simp only [ite_eq_right hiJ]
        rw [Finset.insert_comm]
  · rw [← card_image_iff, ← htop, card_insert_of_notMem, card_image_iff.2 h.inj]
    · simp; omega
    · intro hh
      obtain ⟨i, hi, hit⟩ := mem_image.1 hh
      exact ht i hi hit

/-- Smetaniuk's bordering: a Latin square `A` of order `N` (rows `1, …, N`, columns
`0, …, N - 1`) gives one of order `N + 1` that agrees with `A` strictly below the diagonal and has
the new symbol `none` on the diagonal. -/
theorem exists_border [Fintype S] {N : ℕ} (hN : 1 ≤ N) (hS : Fintype.card S = N)
    (A : ℕ → ℕ → S) (hrow : ∀ i, 1 ≤ i → i ≤ N → Set.InjOn (A i) (Iio N : Finset ℕ))
    (hcol : ∀ c < N, Set.InjOn (fun i => A i c) (Icc 1 N : Finset ℕ)) :
    ∃ F : ℕ → ℕ → Option S,
      (∀ i ≤ N, Set.InjOn (F i) (Iic N : Finset ℕ)) ∧
      (∀ c ≤ N, Set.InjOn (fun i => F i c) (Iic N : Finset ℕ)) ∧
      (∀ i ≤ N, ∀ c < i, F i c = some (A i c)) ∧ ∀ i ≤ N, F i i = none := by
  have main : ∀ j, 1 ≤ j → j ≤ N → ∃ L m, Repaired A j L m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨A, fun i => A i 0, ⟨?_, by simp, ?_, by simp⟩⟩
      · intro c hc
        obtain rfl : c = 0 := by omega
        simp
      · intro i h1 h2; omega
    | succ j hj ih =>
      intro hjN
      obtain ⟨L, m, h⟩ := ih (by omega)
      exact h.succ hj (by omega) hcol
  obtain ⟨L, m, h⟩ := main N hN le_rfl
  obtain ⟨z, hz⟩ : ∃ z, z ∉ (Ico 1 N).image m := by
    by_contra hh
    push Not at hh
    have h1 : (univ : Finset S) ⊆ (Ico 1 N).image m := fun s _ => hh s
    have h2 := (card_le_card h1).trans card_image_le
    rw [card_univ, hS, Nat.card_Ico] at h2
    omega
  have hL : ∀ c < N, Set.InjOn (fun i => L i c) (range c : Finset ℕ) := by
    intro c hc
    rw [← card_image_iff, h.col c hc, card_image_iff.2 ((hcol c hc).mono _)]
    · simp
    · intro i; simp; omega
  have hL0 : Set.InjOn (L 0) (Ico 1 N : Finset ℕ) := by
    rw [← card_image_iff, h.top, card_image_iff.2 h.inj]
  have hLrow : ∀ i, 1 ≤ i → i < N → Set.InjOn (L i) (Ioo i N : Finset ℕ) ∧
      m i ∉ (Ioo i N).image (L i) := by
    intro i hi1 hiN
    have h1 := congrArg card (h.row i hi1 hiN)
    rw [card_image_iff.2 ((hrow i hi1 hiN.le).mono (by intro c; simp)), Nat.card_Ico] at h1
    have h2 : ((Ioo i N).image (L i)).card ≤ N - i - 1 := by
      simpa using (card_image_le (s := Ioo i N) (f := L i))
    have h3 := card_insert_le (m i) ((Ioo i N).image (L i))
    constructor
    · rw [← card_image_iff, Nat.card_Ioo]; omega
    · intro hh
      rw [insert_eq_of_mem hh] at h1
      omega
  have hLA : ∀ i, 1 ≤ i → i < N → ∀ c, i < c → c < N → ∀ d < i, L i c ≠ A i d := by
    intro i hi1 hiN c hc hcN d hd hh
    have h1 : L i c ∈ (Ico i N).image (A i) := by
      rw [← h.row i hi1 hiN]
      exact mem_insert_of_mem (mem_image_of_mem _ (by simp; omega))
    obtain ⟨e, he, hee⟩ := mem_image.1 h1
    have he := mem_Ico.1 he
    have := hrow i hi1 hiN.le (by simp; omega) (by simp; omega) (hee.trans hh)
    omega
  have hmA : ∀ i, 1 ≤ i → i < N → ∀ d < i, m i ≠ A i d := by
    intro i hi1 hiN d hd hh
    have h1 : m i ∈ (Ico i N).image (A i) := by
      rw [← h.row i hi1 hiN]
      exact mem_insert_self _ _
    obtain ⟨e, he, hee⟩ := mem_image.1 h1
    have he := mem_Ico.1 he
    have := hrow i hi1 hiN.le (by simp; omega) (by simp; omega) (hee.trans hh)
    omega
  have hcolA : ∀ c < N, ∀ i < c, ∀ k, c < k → k ≤ N → L i c ≠ A k c := by
    intro c hc i hi k hk hkN hh
    have h1 : L i c ∈ (Icc 1 c).image (fun i => A i c) := by
      rw [← h.col c hc]
      exact mem_image.2 ⟨i, by simpa using hi, rfl⟩
    obtain ⟨e, he, hee⟩ := mem_image.1 h1
    have he := mem_Icc.1 he
    have := hcol c hc (by simp; omega) (by simp; omega) (hee.trans hh)
    omega
  let U : ℕ → ℕ → S := fun i c => if c = N then (if i = 0 then z else m i) else L i c
  refine ⟨fun i c => if c < i then some (A i c) else if i = c then none else some (U i c),
    ?_, ?_, ?_, ?_⟩
  · -- rows
    intro i hi
    have hU : ∀ c, i < c → c ≤ N → ∀ d, i < d → d ≤ N → U i c = U i d → c = d := by
      have aux : ∀ c, i < c → c < N → U i c ≠ U i N := by
        intro c hc hcN hh
        simp only [U, ite_eq_right hcN.ne, ite_true] at hh
        by_cases hi0 : i = 0
        · subst hi0
          rw [ite_eq_left rfl] at hh
          apply hz
          rw [← h.top, ← hh]
          exact mem_image_of_mem _ (by simp; omega)
        · rw [ite_eq_right hi0] at hh
          apply (hLrow i (by omega) (by omega)).2
          rw [← hh]
          exact mem_image_of_mem _ (by simp; omega)
      intro c hc hcN d hd hdN hh
      rcases hcN.lt_or_eq with h1 | h1 <;> rcases hdN.lt_or_eq with h2 | h2
      · simp only [U, ite_eq_right h1.ne, ite_eq_right h2.ne] at hh
        by_cases hi0 : i = 0
        · subst hi0
          exact hL0 (by simp; omega) (by simp; omega) hh
        · exact (hLrow i (by omega) (by omega)).1 (by simp; omega) (by simp; omega) hh
      · subst h2; exact absurd hh (aux c hc h1)
      · subst h1; exact absurd hh.symm (aux d hd h2)
      · omega
    have hUA : ∀ c, i < c → c ≤ N → ∀ d < i, U i c ≠ A i d := by
      intro c hc hcN d hd
      rcases hcN.lt_or_eq with h1 | h1
      · simp only [U, ite_eq_right h1.ne]
        exact hLA i (by omega) (by omega) c hc h1 d hd
      · simp only [U, ite_eq_left h1, ite_eq_right (by omega : ¬ i = 0)]
        exact hmA i (by omega) (by omega) d hd
    intro c hc d hd hcd
    have hc : c ≤ N := by simpa using hc
    have hd : d ≤ N := by simpa using hd
    dsimp only at hcd
    rcases lt_trichotomy c i with h1 | h1 | h1 <;> rcases lt_trichotomy d i with h2 | h2 | h2
    · rw [ite_eq_left h1, ite_eq_left h2, Option.some_inj] at hcd
      exact hrow i (by omega) hi (by simp; omega) (by simp; omega) hcd
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h2.symm] at hcd; simp at hcd
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), Option.some_inj] at hcd
      exact absurd hcd.symm (hUA d h2 hd c h1)
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left h1.symm] at hcd; simp at hcd
    · omega
    · rw [ite_eq_right (by omega : ¬ c < i), ite_eq_left h1.symm, ite_eq_right (by omega), ite_eq_right (by omega)] at hcd
      simp at hcd
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), Option.some_inj] at hcd
      exact absurd hcd (hUA c h1 hc d h2)
    · rw [ite_eq_right (by omega : ¬ d < i), ite_eq_left h2.symm, ite_eq_right (by omega), ite_eq_right (by omega)] at hcd
      simp at hcd
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Option.some_inj] at hcd
      exact hU c h1 hc d h2 hd hcd
  · -- columns
    intro c hc
    have hU : ∀ i < c, ∀ k < c, U i c = U k c → i = k := by
      intro i hi k hk hh
      rcases hc.lt_or_eq with h1 | h1
      · simp only [U, ite_eq_right h1.ne] at hh
        exact hL c h1 (by simpa using hi) (by simpa using hk) hh
      · simp only [U, ite_eq_left h1] at hh
        subst h1
        by_cases hi0 : i = 0 <;> by_cases hk0 : k = 0
        · omega
        · rw [ite_eq_left hi0, ite_eq_right hk0] at hh
          exact absurd (hh ▸ mem_image_of_mem m (by simp; omega)) hz
        · rw [ite_eq_right hi0, ite_eq_left hk0] at hh
          exact absurd (hh ▸ mem_image_of_mem m (by simp; omega)) hz
        · rw [ite_eq_right hi0, ite_eq_right hk0] at hh
          exact h.inj (by simp; omega) (by simp; omega) hh
    have hUA : ∀ i < c, ∀ k, c < k → k ≤ N → U i c ≠ A k c := by
      intro i hi k hk hkN
      simp only [U, ite_eq_right (by omega : ¬ c = N)]
      exact hcolA c (by omega) i hi k hk hkN
    intro i hi k hk hik
    have hi : i ≤ N := by simpa using hi
    have hk : k ≤ N := by simpa using hk
    dsimp only at hik
    rcases lt_trichotomy c i with h1 | h1 | h1 <;> rcases lt_trichotomy c k with h2 | h2 | h2
    · rw [ite_eq_left h1, ite_eq_left h2, Option.some_inj] at hik
      exact hcol c (by omega) (by simp; omega) (by simp; omega) hik
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h2.symm] at hik; simp at hik
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), Option.some_inj] at hik
      exact absurd hik.symm (hUA k h2 i h1 hi)
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left h1.symm] at hik; simp at hik
    · omega
    · rw [ite_eq_right (by omega : ¬ c < i), ite_eq_left h1.symm, ite_eq_right (by omega), ite_eq_right (by omega)] at hik
      simp at hik
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), Option.some_inj] at hik
      exact absurd hik (hUA i h1 k h2 hk)
    · rw [ite_eq_right (by omega : ¬ c < k), ite_eq_left h2.symm, ite_eq_right (by omega), ite_eq_right (by omega)] at hik
      simp at hik
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Option.some_inj] at hik
      exact hU i h1 k h2 hik
  · intro i _ c hc
    exact ite_eq_left hc
  · intro i _
    simp

end Border

section Order

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

lemma exists_enum {X : Type*} (s : Finset X) :
    ∃ f : X → ℕ, Set.InjOn f s ∧ ∀ x ∈ s, f x < s.card := by
  classical
  refine ⟨fun x => if h : x ∈ s then s.equivFin ⟨x, h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx : x ∈ s := hx
    have hy : y ∈ s := hy
    simp only [dite_eq_left hx, dite_eq_left hy] at hxy
    simpa using s.equivFin.injective (Fin.ext hxy)
  · intro x hx
    simp [hx]

/-- Rows and columns can be ordered so that one given cell is on the diagonal and all the others
are strictly below it, provided that there are fewer than `n` cells altogether. -/
lemma exists_order : ∀ (n : ℕ) (X : Finset R) (Y : Finset C), X.card = n → Y.card = n →
    ∀ (e : R × C) (Q : Finset (R × C)), e.1 ∈ X → e.2 ∈ Y → e ∉ Q → Q ⊆ X ×ˢ Y → Q.card + 1 < n →
    ∃ (ρ : R → ℕ) (κ : C → ℕ), Set.InjOn ρ X ∧ Set.InjOn κ Y ∧ (∀ x ∈ X, ρ x < n) ∧
      (∀ y ∈ Y, κ y < n) ∧ ρ e.1 = κ e.2 ∧ ∀ q ∈ Q, κ q.2 < ρ q.1 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro X Y hX hY e Q heX heY heQ hQ hcard
    -- adding a new first row and column
    have key : ∀ r ∈ X, ∀ c ∈ Y, ∀ (ρ : R → ℕ) (κ : C → ℕ), Set.InjOn ρ (X.erase r : Finset R) →
        Set.InjOn κ (Y.erase c : Finset C) → (∀ x ∈ X.erase r, ρ x < n) →
        (∀ y ∈ Y.erase c, κ y < n) →
        Set.InjOn (fun x => if x = r then 0 else ρ x + 1) (X : Set R) ∧
        Set.InjOn (fun y => if y = c then 0 else κ y + 1) (Y : Set C) ∧
        (∀ x ∈ X, (if x = r then 0 else ρ x + 1) < n + 1) ∧
        ∀ y ∈ Y, (if y = c then 0 else κ y + 1) < n + 1 := by
      intro r _ c _ ρ κ h1 h2 h3 h4
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        dsimp only at hxy
        by_cases hxr : x = r <;> by_cases hyr : y = r
        · rw [hxr, hyr]
        · simp [hxr, hyr] at hxy
        · simp [hxr, hyr] at hxy
        · rw [ite_eq_right hxr, ite_eq_right hyr] at hxy
          exact h1 (by simpa using ⟨hx, hxr⟩) (by simpa using ⟨hy, hyr⟩) (by omega)
      · intro x hx y hy hxy
        dsimp only at hxy
        by_cases hxr : x = c <;> by_cases hyr : y = c
        · rw [hxr, hyr]
        · simp [hxr, hyr] at hxy
        · simp [hxr, hyr] at hxy
        · rw [ite_eq_right hxr, ite_eq_right hyr] at hxy
          exact h2 (by simpa using ⟨hx, hxr⟩) (by simpa using ⟨hy, hyr⟩) (by omega)
      · intro x hx
        split_ifs with hxr
        · omega
        · have := h3 x (mem_erase.2 ⟨hxr, hx⟩); omega
      · intro x hx
        split_ifs with hxr
        · omega
        · have := h4 x (mem_erase.2 ⟨hxr, hx⟩); omega
    by_cases hq : ∃ q ∈ Q, q.2 ≠ e.2
    · obtain ⟨q, hqQ, hqe⟩ := hq
      obtain ⟨r, hrX, hr⟩ : ∃ r ∈ X, r ∉ insert e.1 (Q.image Prod.fst) := by
        apply exists_mem_notMem_of_card_lt_card
        have h1 := card_insert_le e.1 (Q.image Prod.fst)
        have h2 := card_image_le (s := Q) (f := Prod.fst)
        omega
      rw [mem_insert, not_or] at hr
      have hrQ : ∀ p ∈ Q, p.1 ≠ r := fun p hp h => hr.2 (h ▸ mem_image_of_mem _ hp)
      have hqY : q.2 ∈ Y := (mem_product.1 (hQ hqQ)).2
      have hlt : (Q.filter (fun p => p.2 ≠ q.2)).card < Q.card :=
        card_lt_card (filter_ssubset.2 ⟨q, hqQ, by simp⟩)
      obtain ⟨ρ, κ, h1, h2, h3, h4, h5, h6⟩ := ih (X.erase r) (Y.erase q.2)
        (by rw [card_erase_of_mem hrX]; omega) (by rw [card_erase_of_mem hqY]; omega) e
        (Q.filter (fun p => p.2 ≠ q.2)) (mem_erase.2 ⟨Ne.symm hr.1, heX⟩)
        (mem_erase.2 ⟨hqe.symm, heY⟩) (fun h => heQ (mem_filter.1 h).1)
        (by
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          have := mem_product.1 (hQ hp1)
          exact mem_product.2 ⟨mem_erase.2 ⟨hrQ p hp1, this.1⟩, mem_erase.2 ⟨hp2, this.2⟩⟩)
        (by omega)
      obtain ⟨k1, k2, k3, k4⟩ := key r hrX q.2 hqY ρ κ h1 h2 h3 h4
      refine ⟨_, _, k1, k2, k3, k4, ?_, ?_⟩
      · simp only [ite_eq_right (Ne.symm hr.1), ite_eq_right hqe.symm, h5]
      · intro p hp
        simp only [ite_eq_right (hrQ p hp)]
        split_ifs with h
        · omega
        · have := h6 p (mem_filter.2 ⟨hp, h⟩); omega
    · push Not at hq
      obtain ⟨ρ, h1, h3⟩ := exists_enum (X.erase e.1)
      obtain ⟨κ, h2, h4⟩ := exists_enum (Y.erase e.2)
      have cX : (X.erase e.1).card = n := by rw [card_erase_of_mem heX]; omega
      have cY : (Y.erase e.2).card = n := by rw [card_erase_of_mem heY]; omega
      rw [cX] at h3
      rw [cY] at h4
      obtain ⟨k1, k2, k3, k4⟩ := key e.1 heX e.2 heY ρ κ h1 h2 h3 h4
      refine ⟨_, _, k1, k2, k3, k4, by simp, ?_⟩
      intro p hp
      have : p.1 ≠ e.1 := fun h => heQ (by rw [← Prod.ext h (hq p hp)]; exact hp)
      simp [hq p hp, this]

end Order

/-- **Evans' theorem for symbols used once.**  For fewer than `n` cells of an `n × n` array there
is a Latin square with pairwise distinct entries in those cells. -/
theorem exists_latin_injOn : ∀ (n : ℕ) (P : Finset (Fin n × Fin n)), P.card < n →
    ∃ L : Fin n → Fin n → Fin n, (∀ i, Function.Injective (L i)) ∧
      (∀ c, Function.Injective fun i => L i c) ∧ Set.InjOn (fun p : Fin n × Fin n => L p.1 p.2) P := by
  intro n
  induction n with
  | zero => intro P h; omega
  | succ n ih =>
    intro P hP
    rcases P.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨fun i c => i + c, fun i => add_right_injective i, fun c => add_left_injective c,
        by simp⟩
    have hcP := card_erase_of_mem he
    have hpos : 0 < P.card := card_pos.2 ⟨e, he⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun i c => i + c, fun i => add_right_injective i, fun c => add_left_injective c,
        fun p _ q _ _ => Subsingleton.elim (α := Fin 1 × Fin 1) p q⟩
    by_cases hQ : (P.erase e).card + 1 < n + 1
    swap
    · omega
    obtain ⟨ρ, κ, h1, h2, h3, h4, h5, h6⟩ := exists_order (n + 1) (univ : Finset (Fin (n + 1)))
      (univ : Finset (Fin (n + 1))) (by simp) (by simp) e (P.erase e) (mem_univ _) (mem_univ _)
      (by simp) (by intro p _; simp) hQ
    replace h1 : Function.Injective ρ := by simpa [Set.injOn_univ] using h1
    replace h2 : Function.Injective κ := by simpa [Set.injOn_univ] using h2
    replace h3 := fun x => h3 x (mem_univ x)
    replace h4 := fun x => h4 x (mem_univ x)
    have hlt : ∀ q ∈ P.erase e, ρ q.1 - 1 < n ∧ κ q.2 < n ∧ 1 ≤ ρ q.1 := by
      intro q hq
      have a1 := h6 q hq
      have a2 := h3 q.1
      omega
    let g : Fin (n + 1) × Fin (n + 1) → Fin n × Fin n := fun q =>
      (⟨(ρ q.1 - 1) % n, Nat.mod_lt _ hn⟩, ⟨κ q.2 % n, Nat.mod_lt _ hn⟩)
    obtain ⟨L, hL1, hL2, hL3⟩ := ih ((P.erase e).image g)
      (card_image_le.trans_lt (by omega))
    let A : ℕ → ℕ → Fin n := fun i c =>
      L ⟨(i - 1) % n, Nat.mod_lt _ hn⟩ ⟨c % n, Nat.mod_lt _ hn⟩
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_border hn (Fintype.card_fin n) A
      (by
        intro i _ _ c hc d hd hcd
        have hc : c < n := by simpa using hc
        have hd : d < n := by simpa using hd
        have := congrArg Fin.val (hL1 _ hcd)
        simpa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] using this)
      (by
        intro c _ i hi k hk hik
        have hi : 1 ≤ i ∧ i ≤ n := by simpa using hi
        have hk : 1 ≤ k ∧ k ≤ n := by simpa using hk
        have := congrArg Fin.val (hL2 _ hik)
        simp only [Nat.mod_eq_of_lt (by omega : i - 1 < n),
          Nat.mod_eq_of_lt (by omega : k - 1 < n)] at this
        omega)
    let E : Option (Fin n) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun i c => E (F (ρ i) (κ c)), ?_, ?_, ?_⟩
    · intro i c d hcd
      exact h2 (hF1 _ (Nat.lt_succ_iff.1 (h3 i)) (by simpa using Nat.lt_succ_iff.1 (h4 c))
        (by simpa using Nat.lt_succ_iff.1 (h4 d)) (E.injective hcd))
    · intro c i k hik
      exact h1 (hF2 _ (Nat.lt_succ_iff.1 (h4 c)) (by simpa using Nat.lt_succ_iff.1 (h3 i))
        (by simpa using Nat.lt_succ_iff.1 (h3 k)) (E.injective hik))
    · have hFe : F (ρ e.1) (κ e.2) = none := by
        rw [← h5]; exact hF4 _ (Nat.lt_succ_iff.1 (h3 _))
      have hFq : ∀ q ∈ P.erase e, F (ρ q.1) (κ q.2) = some (L (g q).1 (g q).2) := fun q hq =>
        hF3 _ (Nat.lt_succ_iff.1 (h3 _)) _ (h6 q hq)
      intro p hp q hq hpq
      have hpq : F (ρ p.1) (κ p.2) = F (ρ q.1) (κ q.2) := E.injective hpq
      by_cases hpe : p = e <;> by_cases hqe : q = e
      · rw [hpe, hqe]
      · rw [hpe, hFe, hFq q (mem_erase.2 ⟨hqe, hq⟩)] at hpq; simp at hpq
      · rw [hqe, hFe, hFq p (mem_erase.2 ⟨hpe, hp⟩)] at hpq; simp at hpq
      · have hp' := mem_erase.2 ⟨hpe, hp⟩
        have hq' := mem_erase.2 ⟨hqe, hq⟩
        rw [hFq p hp', hFq q hq', Option.some_inj] at hpq
        have := hL3 (mem_coe.2 (mem_image_of_mem g hp')) (mem_coe.2 (mem_image_of_mem g hq')) hpq
        have b1 := congrArg (fun x => (x.1 : ℕ)) this
        have b2 := congrArg (fun x => (x.2 : ℕ)) this
        obtain ⟨c1, c2, c3⟩ := hlt p hp'
        obtain ⟨d1, d2, d3⟩ := hlt q hq'
        simp only [g, Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt d1, Nat.mod_eq_of_lt c2,
          Nat.mod_eq_of_lt d2] at b1 b2
        exact Prod.ext (h1 (by omega)) (h2 b2)

/-- The bound in `exists_latin_injOn` is sharp.  If `n` cells all lie in row `i₀` or in column `x`
but `(i₀, x)` is not one of them, no Latin square has distinct entries in those cells. -/
theorem not_exists_latin_injOn {n : ℕ} (P : Finset (Fin n × Fin n)) (i₀ x : Fin n)
    (hx : (i₀, x) ∉ P) (hP : ∀ p ∈ P, p.1 = i₀ ∨ p.2 = x) (hc : P.card = n) :
    ¬ ∃ L : Fin n → Fin n → Fin n, (∀ i, Function.Injective (L i)) ∧
      (∀ c, Function.Injective fun i => L i c) ∧
      Set.InjOn (fun p : Fin n × Fin n => L p.1 p.2) P := by
  rintro ⟨L, h1, h2, h3⟩
  have h4 : P.image (fun p => L p.1 p.2) = univ := by
    rw [← card_eq_iff_eq_univ, card_image_of_injOn h3, hc, Fintype.card_fin]
  obtain ⟨p, hp, hpx⟩ := mem_image.1 (h4 ▸ mem_univ (L i₀ x))
  rcases hP p hp with h | h
  · rw [h] at hpx
    exact hx (by rw [← h, ← h1 i₀ hpx]; exact hp)
  · rw [h] at hpx
    exact hx (by rw [← h2 x hpx, ← h]; exact hp)

end RotaCommonReferenceDistance
