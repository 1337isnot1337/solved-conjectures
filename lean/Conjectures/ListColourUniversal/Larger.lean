import Conjectures.ListColourUniversal.Sparse
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFounded

/-!
# Larger lists

For every `d` some countable graph with a finite choice number contains all countable `d`-choosable
graphs. By Alon's theorem these graphs are `D`-degenerate for a fixed `D`. A countable
`D`-degenerate graph has a well-founded ordering in which every vertex has at most `k` earlier
neighbours, where `k = (D + 1) ^ 2 + D`. So it embeds in the graph on `ℕ` in which every set of at
most `k` numbers is the earlier neighbourhood of infinitely many numbers.
-/

namespace ListColourUniversal

open Finset
open scoped SimpleGraph

/-- The earlier neighbours of `n` in `backGraph`: the set with code `n.unpair.1`, if it has at most
`k` members. -/
def back (k n : ℕ) : Finset ℕ :=
  if #(n.unpair.1.bitIndices.toFinset) ≤ k then n.unpair.1.bitIndices.toFinset else ∅

lemma lt_of_mem_back {k n p : ℕ} (h : p ∈ back k n) : p < n := by
  have h1 : p ∈ n.unpair.1.bitIndices.toFinset := by
    rw [back] at h
    split_ifs at h with h2
    · exact h
    · simp at h
  have h3 : 2 ^ p ≤ n.unpair.1 := by
    conv_rhs => rw [← Finset.sum_toFinset_bitIndices_two_pow n.unpair.1]
    exact single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) h1
  exact Nat.lt_two_pow_self.trans_le (h3.trans (Nat.unpair_left_le n))

lemma card_back_le (k n : ℕ) : #(back k n) ≤ k := by
  rw [back]
  split_ifs with h
  · exact h
  · simp

lemma back_pair {k : ℕ} {P : Finset ℕ} (hP : #P ≤ k) (m : ℕ) :
    back k (Nat.pair (∑ i ∈ P, 2 ^ i) m) = P := by
  rw [back, Nat.unpair_pair]
  simp only [Finset.toFinset_bitIndices_sum_two_pow, hP, ite_true]

/-- The graph on `ℕ` in which the earlier neighbours of `n` are the members of `back k n`. -/
def backGraph (k : ℕ) : SimpleGraph ℕ where
  Adj m n := m ∈ back k n ∨ n ∈ back k m
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim lt_of_mem_back lt_of_mem_back).false⟩

lemma backGraph_choosable (k : ℕ) : Choosable (backGraph k) (k + 1) := by
  refine Degenerate.choosable fun S hS => ⟨S.max' hS, S.max'_mem hS, ?_⟩
  refine le_trans ?_ (card_back_le k (S.max' hS))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rintro u ⟨hu, h | h⟩
  · exact absurd (lt_of_mem_back h) (not_lt.2 (S.le_max' u hu))
  · exact h

variable {V : Type*} {G : SimpleGraph V}

/-- A graph with a well-founded ordering in which every vertex has at most `k` earlier neighbours is
contained in `backGraph k`. -/
lemma isContained_backGraph [Countable V] {k : ℕ} {o : Type*} [LinearOrder o] [WellFoundedLT o]
    (ρ : V → o) (hρ : Function.Injective ρ)
    (hk : ∀ v, ∃ P : Finset V, #P ≤ k ∧ ∀ u, G.Adj v u → ρ u < ρ v → u ∈ P) :
    G ⊑ backGraph k := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  choose P hP hPu using hk
  let N : V → Finset V := fun v => (P v).filter fun u => ρ u < ρ v
  have hwf : WellFounded fun u v : V => ρ u < ρ v := InvImage.wf ρ wellFounded_lt
  let f : V → ℕ := hwf.fix fun v ih =>
    Nat.pair (∑ i ∈ (N v).attach.image fun u : {u // u ∈ N v} => ih u.1 (mem_filter.1 u.2).2,
      2 ^ i) (e v)
  have hf : ∀ v, f v = Nat.pair (∑ i ∈ (N v).image f, 2 ^ i) (e v) := by
    intro v
    change hwf.fix _ v = _
    rw [WellFounded.fix_eq]
    congr 2
    ext m
    simp only [mem_image, mem_attach, true_and, Subtype.exists, exists_prop]
    rfl
  have hback : ∀ v, back k (f v) = (N v).image f := fun v => by
    rw [hf v]
    exact back_pair (card_image_le.trans ((card_filter_le _ _).trans (hP v))) _
  have hlt : ∀ u v, G.Adj v u → ρ u < ρ v → f u ∈ back k (f v) := fun u v huv h => by
    rw [hback]
    exact mem_image_of_mem _ (mem_filter.2 ⟨hPu v u huv h, h⟩)
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
  · rcases lt_or_gt_of_ne (fun h => huv.ne (hρ h)) with h | h
    · exact Or.inl (hlt u v huv.symm h)
    · exact Or.inr (hlt v u huv h)
  · have huv : f u = f v := huv
    rw [hf u, hf v] at huv
    exact he (Nat.pair_eq_pair.1 huv).2

/-- Every finite set lies in a finite set `S` such that all other vertices have at most
`(D + 1) ^ 2` neighbours in `S`. -/
lemma Degenerate.exists_closed {D : ℕ} (h : Degenerate G D) (F : Finset V) :
    ∃ S, F ⊆ S ∧ ∀ v ∉ S, {u ∈ (S : Set V) | G.Adj v u}.ncard ≤ (D + 1) ^ 2 := by
  classical
  by_contra! hcon
  have hgrow : ∀ n, ∃ S, F ⊆ S ∧ #S = #F + n ∧
      ((D + 1) ^ 2 + 1) * n ≤ #(cliqueMaps G S 2) := by
    intro n
    induction n with
    | zero => exact ⟨F, Subset.rfl, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨S, hFS, hS, hn⟩ := ih
      obtain ⟨v, hvS, hv⟩ := hcon S hFS
      refine ⟨insert v S, hFS.trans (subset_insert _ _), by
        rw [card_insert_of_notMem hvS, hS]; ring, ?_⟩
      let N := (S.filter fun u => G.Adj v u).image fun u => (![v, u] : Fin 2 → V)
      have hN : (D + 1) ^ 2 + 1 ≤ #N := by
        rw [card_image_of_injective _ fun a b h => congrFun h 1, ← Set.ncard_coe_finset]
        simpa using hv
      have hdisj : Disjoint (cliqueMaps G S 2) N := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨u, -, rfl⟩ := mem_image.1 hx'
        exact hvS ((mem_cliqueMaps.1 hx).1 0)
      have hsub : cliqueMaps G S 2 ∪ N ⊆ cliqueMaps G (insert v S) 2 := by
        refine union_subset (fun x hx => ?_) fun x hx => ?_
        · obtain ⟨h1, h2⟩ := mem_cliqueMaps.1 hx
          exact mem_cliqueMaps.2 ⟨fun i => mem_insert_of_mem (h1 i), h2⟩
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
          obtain ⟨hu, hvu⟩ := mem_filter.1 hu
          refine mem_cliqueMaps.2 ⟨fun i => ?_, fun i j hij => ?_⟩
          · fin_cases i
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem hu
          · fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hvu
            · exact hvu.symm
            · exact absurd rfl hij
      calc _ = ((D + 1) ^ 2 + 1) * n + ((D + 1) ^ 2 + 1) := by ring
        _ ≤ _ := Nat.add_le_add hn hN
        _ = _ := (card_union_of_disjoint hdisj).symm
        _ ≤ _ := card_le_card hsub
  obtain ⟨S, -, hS, hn⟩ := hgrow ((D + 1) ^ 2 * #F + 1)
  have := hn.trans (card_cliqueMaps_le h S two_pos)
  rw [hS] at this
  nlinarith

/-- A finite set in a degenerate graph can be ordered such that every vertex has at most `D` earlier
neighbours. -/
lemma Degenerate.exists_order {D : ℕ} (h : Degenerate G D) (T : Finset V) :
    ∃ pos : V → ℕ, Set.InjOn pos T ∧
      ∀ v ∈ T, {u ∈ (T : Set V) | G.Adj v u ∧ pos u < pos v}.ncard ≤ D := by
  classical
  induction hn : #T generalizing T with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, hvT, hv⟩ := h T (card_pos.1 (by omega))
    obtain ⟨pos, hpos, hD⟩ := ih (T.erase v) (by rw [card_erase_of_mem hvT]; omega)
    let m := (T.sup pos) + 1
    have hm : ∀ u ∈ T, pos u < m := fun u hu => Nat.lt_succ_of_le (le_sup (f := pos) hu)
    refine ⟨Function.update pos v m, fun a ha b hb hab => ?_, fun u hu => ?_⟩
    · rcases eq_or_ne a v with rfl | hav <;> rcases eq_or_ne b a with rfl | hba
      · rfl
      · rw [Function.update_self, Function.update_of_ne hba] at hab
        exact absurd hab (hm b hb).ne'
      · rfl
      · rcases eq_or_ne b v with rfl | hbv
        · rw [Function.update_self, Function.update_of_ne hav] at hab
          exact absurd hab (hm a ha).ne
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv] at hab
          exact hpos (mem_erase.2 ⟨hav, ha⟩) (mem_erase.2 ⟨hbv, hb⟩) hab
    · rcases eq_or_ne u v with rfl | huv
      · have hsub : {x ∈ (T : Set V) | G.Adj u x ∧ Function.update pos u m x <
            Function.update pos u m u} ⊆ {x ∈ (T : Set V) | G.Adj u x} :=
          fun x hx => ⟨hx.1, hx.2.1⟩
        exact (Set.ncard_le_ncard hsub (T.finite_toSet.subset fun x hx => hx.1)).trans hv
      · refine (Set.ncard_le_ncard (fun x hx => ?_)
          ((T.erase v).finite_toSet.subset fun x hx => hx.1)).trans
          (hD u (mem_erase.2 ⟨huv, hu⟩))
        obtain ⟨h1, h2, h3⟩ := hx
        rw [Function.update_of_ne huv] at h3
        have hxv : x ≠ v := fun hxv => by
          rw [hxv, Function.update_self] at h3
          exact absurd (hm u hu) h3.not_gt
        rw [Function.update_of_ne hxv] at h3
        exact ⟨mem_coe.2 (mem_erase.2 ⟨hxv, h1⟩), h2, h3⟩

/-- Every countable `D`-degenerate graph is contained in one fixed graph. -/
theorem Degenerate.isContained [Countable V] {D : ℕ} (h : Degenerate G D) :
    G ⊑ backGraph ((D + 1) ^ 2 + D) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  choose cl hcl hclD using h.exists_closed
  have hfin : ∀ n, {v | e v = n}.Finite := fun n =>
    Set.Subsingleton.finite fun a ha b hb => he (ha.trans hb.symm)
  let S : ℕ → Finset V := fun n =>
    Nat.rec (motive := fun _ => Finset V) (cl ∅) (fun n T => cl (T ∪ (hfin n).toFinset)) n
  have hSsucc : ∀ n, S (n + 1) = cl (S n ∪ (hfin n).toFinset) := fun n => rfl
  have hSclosed : ∀ n, ∃ F, S n = cl F := fun n => by
    cases n with
    | zero => exact ⟨∅, rfl⟩
    | succ n => exact ⟨_, rfl⟩
  have hSmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hSsucc]
    exact subset_union_left.trans (hcl _)
  have hmem : ∀ v, ∃ n, v ∈ S n := fun v => ⟨e v + 1, by
    rw [hSsucc]
    exact hcl _ (mem_union_right _ (by simp))⟩
  choose pos hpos hposD using fun n => h.exists_order (S n)
  let st : V → ℕ := fun v => Nat.find (hmem v)
  have hst : ∀ v, v ∈ S (st v) := fun v => Nat.find_spec (hmem v)
  let ρ : V → ℕ ×ₗ ℕ := fun v => toLex (st v, pos (st v) v)
  refine isContained_backGraph ρ (fun u v huv => ?_) fun v => ?_
  · have huv : (st u, pos (st u) u) = (st v, pos (st v) v) := toLex.injective huv
    obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ huv
    rw [h1] at h2
    exact hpos _ (h1 ▸ hst u) (hst v) h2
  · let P₁ : Set V := {u ∈ (S (st v) : Set V) | G.Adj v u ∧ pos (st v) u < pos (st v) v}
    let P₂ : Set V := {u ∈ (S (st v - 1) : Set V) | st v ≠ 0 ∧ G.Adj v u}
    have hf1 : P₁.Finite := (S (st v)).finite_toSet.subset fun x hx => hx.1
    have hf2 : P₂.Finite := (S (st v - 1)).finite_toSet.subset fun x hx => hx.1
    have hc1 : P₁.ncard ≤ D := hposD _ v (hst v)
    have hc2 : P₂.ncard ≤ (D + 1) ^ 2 := by
      by_cases h0 : st v = 0
      · have : P₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hx.2.1 h0
        simp [this]
      · have hv : v ∉ S (st v - 1) := Nat.find_min (hmem v) (Nat.sub_lt (Nat.pos_of_ne_zero h0)
          one_pos)
        have hsub : P₂ ⊆ {u ∈ (S (st v - 1) : Set V) | G.Adj v u} := fun x hx => ⟨hx.1, hx.2.2⟩
        refine (Set.ncard_le_ncard hsub
          ((S (st v - 1)).finite_toSet.subset fun x hx => hx.1)).trans ?_
        obtain ⟨F, hF⟩ := hSclosed (st v - 1)
        rw [hF] at hv ⊢
        exact hclD F v hv
    refine ⟨hf2.toFinset ∪ hf1.toFinset, (card_union_le _ _).trans (Nat.add_le_add ?_ ?_),
      fun u huv hlt => ?_⟩
    · rwa [← Set.ncard_eq_toFinset_card _ hf2]
    · rwa [← Set.ncard_eq_toFinset_card _ hf1]
    · rcases Prod.Lex.toLex_lt_toLex.1 hlt with h1 | ⟨h1, h2⟩
      · refine mem_union_left _ (hf2.mem_toFinset.2 ⟨?_, by simp only at h1; omega, huv⟩)
        exact hSmono (by simp only at h1; omega) (hst u)
      · simp only at h1 h2
        refine mem_union_right _ (hf1.mem_toFinset.2 ⟨h1 ▸ hst u, huv, ?_⟩)
        rwa [h1] at h2

/-- **Larger lists.** For every `d` there are a number `k` and a countable `k`-choosable graph that
contains every countable `d`-choosable graph. -/
theorem exists_larger_lists (d : ℕ) : ∃ (k : ℕ) (U : SimpleGraph ℕ), Choosable U k ∧
    ∀ (W : Type*) [Countable W] (G : SimpleGraph W), Choosable G d → G ⊑ U := by
  obtain ⟨D, hD⟩ := exists_degenerate d
  exact ⟨_, _, backGraph_choosable ((D + 1) ^ 2 + D), fun W _ G hG => (hD hG).isContained⟩

end ListColourUniversal
