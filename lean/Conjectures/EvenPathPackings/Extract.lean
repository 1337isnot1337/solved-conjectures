import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extracting sequences with a common core

A large finite family of injective sequences contains many members that agree on a set `J` of
positions and are otherwise disjoint, and every common value is shared by many members of the
family. This is the selection argument of Lemma 3.
-/

namespace EvenPathPackings

open Finset

variable {α V : Type*} {n : ℕ}

/-- Two sequences are disjoint outside `J` if equal values only occur at positions in `J`. -/
def DisjOutside (J : Finset (Fin n)) (p q : Fin n → V) : Prop :=
  ∀ j j', p j = q j' → j ∈ J ∧ j' ∈ J

/-- The members of `t` are pairwise disjoint outside `J`. -/
def PairDisj (J : Finset (Fin n)) (p : α → Fin n → V) (t : Finset α) : Prop :=
  ∀ i ∈ t, ∀ i' ∈ t, i ≠ i' → DisjOutside J (p i) (p i')

/-- Let the members of `s` be injective sequences that agree on `J`. If `s` is large, there are a
subfamily `t` with `m` members and a set `J' ⊇ J` such that the members of `t` agree on `J'` and
are pairwise disjoint outside `J'`, and each value of `t` at a position in `J' \ J` is shared by
more than `D` members of `s`. -/
theorem exists_core (m E D : ℕ) (hm : m ≤ E) (hD : D ≤ E) (p : α → Fin n → V)
    (hp : ∀ i, Function.Injective (p i)) (r : ℕ) :
    ∀ (s : Finset α) (J : Finset (Fin n)), (univ \ J).card = r →
      (∀ i ∈ s, ∀ i' ∈ s, ∀ j ∈ J, p i j = p i' j) →
      E * (m * (n * n) + 1) ^ r < s.card →
      ∃ t ⊆ s, ∃ J', J ⊆ J' ∧ t.card = m ∧
        (∀ i ∈ t, ∀ i' ∈ t, ∀ j ∈ J', p i j = p i' j) ∧
        PairDisj J' p t ∧
        ∀ j ∈ J', j ∉ J → ∃ u ⊆ s, D < u.card ∧ ∀ i ∈ u, ∀ i' ∈ t, p i j = p i' j := by
  classical
  induction r with
  | zero =>
    intro s J hJ hs hc
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (s := s) (n := m) (by simp at hc; omega)
    have hJ : ∀ j, j ∈ J := fun j => by
      by_contra h
      exact notMem_empty j (card_eq_zero.mp hJ ▸ mem_sdiff.mpr ⟨mem_univ j, h⟩)
    exact ⟨t, ht, J, Subset.rfl, htc, fun i hi i' hi' => hs i (ht hi) i' (ht hi'),
      fun _ _ _ _ _ j j' _ => ⟨hJ j, hJ j'⟩, fun j hj hn => absurd hj hn⟩
  | succ r ih =>
    intro s J hJ hs hc
    have hpow : 1 ≤ (m * (n * n) + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpow' : 1 ≤ (m * (n * n) + 1) ^ (r + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    -- a largest subfamily that is pairwise disjoint outside `J`
    let P := s.powerset.filter (PairDisj J p)
    obtain ⟨t, htP, hmax⟩ := P.exists_max_image card ⟨∅, by simp [P, PairDisj]⟩
    obtain ⟨hts, ht⟩ := mem_filter.mp htP
    rw [mem_powerset] at hts
    by_cases hbig : m ≤ t.card
    · obtain ⟨t', ht', hc'⟩ := exists_subset_card_eq hbig
      exact ⟨t', ht'.trans hts, J, Subset.rfl, hc',
        fun i hi i' hi' => hs i (hts (ht' hi)) i' (hts (ht' hi')),
        fun i hi i' hi' => ht i (ht' hi) i' (ht' hi'), fun j hj hn => absurd hj hn⟩
    push Not at hbig
    -- every member of `s` shares a value outside `J` with a member of `t`
    have hcov : ∀ i ∈ s, ∃ x : α × Fin n × Fin n, x.1 ∈ t ∧ x.2.2 ∉ J ∧
        p i x.2.2 = p x.1 x.2.1 := by
      intro i hi
      by_cases hit : i ∈ t
      · have : ∃ j, j ∉ J := by
          have : 0 < (univ \ J).card := by omega
          obtain ⟨j, hj⟩ := card_pos.mp this
          exact ⟨j, (mem_sdiff.mp hj).2⟩
        obtain ⟨j, hj⟩ := this
        exact ⟨(i, j, j), hit, hj, rfl⟩
      · have hn : insert i t ∉ P := fun h => by
          have := hmax _ h
          rw [card_insert_of_notMem hit] at this
          omega
        have hn' : ∃ i' ∈ t, ∃ j j', p i j = p i' j' ∧ ¬ (j ∈ J ∧ j' ∈ J) := by
          by_contra hcon
          push Not at hcon
          refine hn (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hts), ?_⟩)
          intro a ha b hb hab
          rcases mem_insert.mp ha with ha' | ha' <;>
            rcases mem_insert.mp hb with hb' | hb'
          · exact absurd (ha'.trans hb'.symm) hab
          · subst ha'
            intro j j' e
            have := hcon b hb' j j' e
            exact ⟨this.1, this.2⟩
          · subst hb'
            intro j j' e
            have := hcon a ha' j' j e.symm
            exact ⟨this.2, this.1⟩
          · exact ht a ha' b hb' hab
        obtain ⟨i', hi', j, j', e, hne⟩ := hn'
        refine ⟨(i', j', j), hi', fun hj => hne ⟨hj, ?_⟩, e⟩
        have := hp i' ((hs i' (hts hi') i hi j hj).trans e)
        exact this ▸ hj
    obtain ⟨i₂, hi₂⟩ : s.Nonempty := card_pos.mp (by omega)
    have : Nonempty (α × Fin n × Fin n) := ⟨(hcov i₂ hi₂).choose⟩
    choose! f hf using hcov
    obtain ⟨⟨i₀, j', j⟩, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := s) (t := t ×ˢ (univ : Finset (Fin n × Fin n))) (f := f)
      (n := E * (m * (n * n) + 1) ^ r)
      (fun i hi => mem_product.mpr ⟨(hf i hi).1, mem_univ _⟩) (by
        refine lt_of_le_of_lt ?_ hc
        rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ]
        calc t.card * (n * n) * (E * (m * (n * n) + 1) ^ r)
            ≤ (m * (n * n) + 1) * (E * (m * (n * n) + 1) ^ r) :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hbig.le).trans (Nat.le_succ _))
          _ = _ := by ring)
    set s' := s.filter fun i => f i = (i₀, j', j) with hs'
    have hval : ∀ i ∈ s', j ∉ J ∧ p i j = p i₀ j' := by
      intro i hi
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      have := (hf i hi).2
      rw [e] at this
      exact this
    have hs's : s' ⊆ s := filter_subset _ _
    obtain ⟨i₁, hi₁⟩ : s'.Nonempty := card_pos.mp (by omega)
    have hjJ := (hval i₁ hi₁).1
    have hagree : ∀ i ∈ s', ∀ i' ∈ s', ∀ l ∈ insert j J, p i l = p i' l := by
      intro i hi i' hi' l hl
      rcases mem_insert.mp hl with rfl | hl
      · rw [(hval i hi).2, (hval i' hi').2]
      · exact hs i (hs's hi) i' (hs's hi') l hl
    obtain ⟨T, hT, J', hJJ', h1, h2, h3, h4⟩ := ih s' (insert j J) (by
      have : univ \ insert j J = (univ \ J).erase j := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase, mem_univ, true_and, not_or]
      rw [this, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hjJ⟩)]
      omega) hagree hy
    refine ⟨T, hT.trans hs's, J', (subset_insert _ _).trans hJJ', h1, h2, h3, ?_⟩
    intro l hl hlJ
    by_cases hlj : l = j
    · subst hlj
      refine ⟨s', hs's, ?_, fun i hi i' hi' => hagree i hi i' (hT hi') l (mem_insert_self _ _)⟩
      exact lt_of_le_of_lt (hD.trans (Nat.le_mul_of_pos_right _ hpow)) hy
    · obtain ⟨u, hu, hu'⟩ := h4 l hl (by simp [hlj, hlJ])
      exact ⟨u, hu.trans hs's, hu'⟩

end EvenPathPackings
