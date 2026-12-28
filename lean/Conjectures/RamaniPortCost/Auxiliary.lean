import Conjectures.RamaniPortCost.Product
import Mathlib.Data.Fintype.Powerset

/-!
# The auxiliary graph `Q_N(J)`

Equation (4): `P_N = N w(V) - α(Q_N(J))`, for every graph and every number of rows.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*}

/-- Vertices of `Q_N(J)`: a column together with a set of at least two rows. -/
abbrev AuxVertex (V : Type*) (N : ℕ) : Type _ := V × {S : Finset (Fin N) // 2 ≤ S.card}

/-- The graph `Q_N(J)`: row sets in the same column conflict when they meet, and row sets in
adjacent columns conflict when they share two rows. -/
def auxGraph (J : SimpleGraph V) (N : ℕ) : SimpleGraph (AuxVertex V N) := by
  classical exact {
    Adj := fun x y => x ≠ y ∧ ((x.1 = y.1 ∧ (x.2.1 ∩ y.2.1).Nonempty) ∨
      (J.Adj x.1 y.1 ∧ 2 ≤ (x.2.1 ∩ y.2.1).card))
    symm := ⟨by
      rintro x y ⟨h, h'⟩
      refine ⟨h.symm, ?_⟩
      rw [inter_comm]
      exact h'.imp (fun h => ⟨h.1.symm, h.2⟩) fun h => ⟨h.1.symm, h.2⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }

/-- The weight `w_i (|S| - 1)` of the vertex `(i, S)`. -/
def auxWeight (w : V → ℝ) (N : ℕ) (x : AuxVertex V N) : ℝ := w x.1 * ((x.2.1.card : ℝ) - 1)

variable [Fintype V]

/-- `Q_N(J)` has `|V| (2^N - N - 1)` vertices. -/
theorem card_auxVertex (N : ℕ) :
    Fintype.card (AuxVertex V N) = Fintype.card V * (2 ^ N - N - 1) := by
  classical
  have : Fintype.card {S : Finset (Fin N) // 2 ≤ S.card} = 2 ^ N - N - 1 := by
    rw [Fintype.card_subtype]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin N))))
      (fun S => 2 ≤ S.card)
    have h2 : (univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card) =
        powersetCard 0 univ ∪ powersetCard 1 univ := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
      omega
    have h3 : Disjoint (powersetCard 0 (univ : Finset (Fin N))) (powersetCard 1 univ) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rw [mem_powersetCard] at h1 h2; omega
    rw [h2, card_union_of_disjoint h3, card_powersetCard, card_powersetCard] at h
    simp at h
    omega
  rw [← this]
  exact Fintype.card_prod _ _

/-- Rows of a column that share a symbol with some other row, grouped by symbol, form an
independent set of the auxiliary graph with the expected saving. -/
theorem auxSaving_of_array {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    {a : V → ℕ} (ha : Realizable J N a) :
    N * ∑ i, w i - indepWeight (auxGraph J N) (auxWeight w N) univ ≤ cost w a := by
  classical
  obtain ⟨ψ, hψ⟩ := ha
  let fib : ∀ i, Fin (a i) → Finset (Fin N) := fun i x => univ.filter fun r => ψ i r = x
  let I : Finset (AuxVertex V N) := univ.filter fun p => ∃ x, fib p.1 x = p.2.1
  have hI : (auxGraph J N).IsIndepSet (I : Set (AuxVertex V N)) := by
    rw [isIndepSet_iff]
    rintro ⟨i, S, hS⟩ hi ⟨j, T, hT⟩ hj ⟨hne, h⟩
    simp only [I, mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨x, rfl⟩ := hi
    obtain ⟨y, rfl⟩ := hj
    rcases h with ⟨hij, r, hr⟩ | ⟨hij, h2⟩
    · dsimp only at hij
      subst hij
      simp only [fib, mem_inter, mem_filter, mem_univ, true_and] at hr
      have : x = y := hr.1.symm.trans hr.2
      subst this
      exact hne rfl
    · obtain ⟨r, hr, s, hs, hrs⟩ := one_lt_card.1 h2
      simp only [fib, mem_inter, mem_filter, mem_univ, true_and] at hr hs
      exact hrs (hψ i j hij (Prod.ext (hr.1.trans hs.1.symm) (hr.2.trans hs.2.symm)))
  have hle := wt_le_indepWeight (w := auxWeight w N) (subset_univ I) hI
  suffices h : N * ∑ i, w i - wt (auxWeight w N) I ≤ cost w a by linarith
  have hwt : wt (auxWeight w N) I = ∑ i, ∑ x : Fin (a i),
      if 2 ≤ (fib i x).card then w i * (((fib i x).card : ℝ) - 1) else 0 := by
    rw [← Fintype.sum_sigma']
    rw [← sum_filter, wt]
    symm
    refine sum_bij (fun (p : Σ i, Fin (a i)) hp =>
      ((p.1, ⟨fib p.1 p.2, (mem_filter.1 hp).2⟩) : AuxVertex V N)) ?_ ?_ ?_ ?_
    · rintro ⟨i, x⟩ hp
      exact mem_filter.2 ⟨mem_univ _, x, rfl⟩
    · rintro ⟨i, x⟩ hp ⟨j, y⟩ hq h
      have h1 : i = j := congrArg Prod.fst h
      have h3 : fib i x = fib j y := congrArg (fun p : AuxVertex V N => p.2.1) h
      have h4 : 2 ≤ (fib i x).card := (mem_filter.1 hp).2
      clear h hp hq
      subst h1
      obtain ⟨r, hr⟩ : (fib i x).Nonempty := card_pos.1 (by omega)
      have hr' := h3 ▸ hr
      simp only [fib, mem_filter, mem_univ, true_and] at hr hr'
      rw [← hr, ← hr']
    · rintro ⟨i, S, hS⟩ hp
      obtain ⟨x, hx⟩ := (mem_filter.1 hp).2
      exact ⟨⟨i, x⟩, mem_filter.2 ⟨mem_univ _, by rw [hx]; exact hS⟩,
        Prod.ext rfl (Subtype.ext hx)⟩
    · rintro ⟨i, x⟩ hp
      rfl
  rw [hwt, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hN : (N : ℝ) = ∑ x : Fin (a i), ((fib i x).card : ℝ) := by
    have := card_eq_sum_card_fiberwise (f := ψ i) (s := univ) (t := univ) (by simp)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have : w i * (a i : ℝ) = ∑ _x : Fin (a i), w i := by simp [mul_comm]
  rw [hN, sum_mul, ← sum_sub_distrib, this]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · linarith
  · have : ((fib i x).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (fib i x).card ≤ 1)
    nlinarith [hw i]

/-- An independent set of the auxiliary graph gives an array with the expected saving. -/
theorem array_of_aux_indep {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    {I : Finset (AuxVertex V N)}
    (hI : (auxGraph J N).IsIndepSet (I : Set (AuxVertex V N))) :
    ∃ a, Realizable J N a ∧ cost w a ≤ N * ∑ i, w i - wt (auxWeight w N) I := by
  classical
  have hne : ∀ p : AuxVertex V N, p.2.1.Nonempty := fun p =>
    card_pos.1 (by have := p.2.2; omega)
  let mn : AuxVertex V N → Fin N := fun p => p.2.1.min' (hne p)
  have hmn : ∀ p, mn p ∈ p.2.1 := fun p => min'_mem _ _
  have huniq : ∀ p ∈ I, ∀ q ∈ I, p.1 = q.1 → ∀ z, z ∈ p.2.1 → z ∈ q.2.1 → p = q := by
    intro p hp q hq h z hz hz'
    by_contra hpq
    exact isIndepSet_iff.1 hI p hp q hq ⟨hpq, .inl ⟨h, z, mem_inter.2 ⟨hz, hz'⟩⟩⟩
  let rep : V → Fin N → Fin N := fun i r =>
    if h : ∃ p ∈ I, p.1 = i ∧ r ∈ p.2.1 then mn h.choose else r
  have hrep : ∀ i r, (∃ p ∈ I, p.1 = i ∧ r ∈ p.2.1 ∧ rep i r = mn p) ∨
      ((∀ p ∈ I, p.1 = i → r ∉ p.2.1) ∧ rep i r = r) := by
    intro i r
    by_cases h : ∃ p ∈ I, p.1 = i ∧ r ∈ p.2.1
    · exact .inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2,
        by simp only [rep, dite_eq_left h]⟩
    · refine .inr ⟨fun p hp h1 h2 => h ⟨p, hp, h1, h2⟩, by simp only [rep, dite_eq_right h]⟩
  have hsame : ∀ i r s, r ≠ s → rep i r = rep i s →
      ∃ p ∈ I, p.1 = i ∧ r ∈ p.2.1 ∧ s ∈ p.2.1 := by
    intro i r s hrs h
    rcases hrep i r with ⟨p, hp, hpi, hr, e⟩ | ⟨h1, e⟩ <;>
      rcases hrep i s with ⟨q, hq, hqi, hs, e'⟩ | ⟨h1', e'⟩
    · have : p = q := huniq p hp q hq (hpi.trans hqi.symm) (mn p) (hmn p)
        (by rw [← e, h, e']; exact hmn q)
      subst this
      exact ⟨p, hp, hpi, hr, hs⟩
    · exact absurd (by rw [← e', ← h, e]; exact hmn p) (h1' p hp hpi)
    · exact absurd (by rw [← e, h, e']; exact hmn q) (h1 q hq hqi)
    · exact absurd (by rw [← e, h, e']) hrs
  refine ⟨fun i => (univ.image (rep i)).card, ⟨fun i r =>
    (univ.image (rep i)).equivFin ⟨rep i r, mem_image_of_mem _ (mem_univ r)⟩, ?_⟩, ?_⟩
  · intro i j hij r s hrs
    by_contra hne'
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at hrs
    obtain ⟨p, hp, hpi, hr, hs⟩ := hsame i r s hne' hrs.1
    obtain ⟨q, hq, hqj, hr', hs'⟩ := hsame j r s hne' hrs.2
    refine isIndepSet_iff.1 hI p hp q hq ⟨?_, .inr ⟨by rw [hpi, hqj]; exact hij, ?_⟩⟩
    · rintro rfl
      exact hij.ne (hpi.symm.trans hqj)
    · exact one_lt_card.2 ⟨r, mem_inter.2 ⟨hr, hr'⟩, s, mem_inter.2 ⟨hs, hs'⟩, hne'⟩
  · have hcol : ∀ i, (univ.image (rep i)).card +
        ∑ p ∈ I.filter (fun p => p.1 = i), (p.2.1.card - 1) ≤ N := by
      intro i
      have h1 : ((I.filter fun p => p.1 = i).biUnion fun p => p.2.1.erase (mn p)).card =
          ∑ p ∈ I.filter (fun p => p.1 = i), (p.2.1.card - 1) := by
        rw [card_biUnion]
        · exact sum_congr rfl fun p _ => card_erase_of_mem (hmn p)
        · intro p hp q hq hpq
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz hz'
          have hp := mem_filter.1 hp
          have hq := mem_filter.1 hq
          exact hpq (huniq p hp.1 q hq.1 (hp.2.trans hq.2.symm) z (mem_of_mem_erase hz)
            (mem_of_mem_erase hz'))
      rw [← h1, ← card_union_of_disjoint]
      · exact (card_le_univ _).trans (by simp)
      · rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨r, -, rfl⟩ := mem_image.1 hz
        obtain ⟨q, hq, hzq⟩ := mem_biUnion.1 hz'
        obtain ⟨hq, hqi⟩ := mem_filter.1 hq
        obtain ⟨hz1, hz2⟩ := mem_erase.1 hzq
        rcases hrep i r with ⟨p, hp, hpi, hr, e⟩ | ⟨h1, e⟩
        · have : p = q := huniq p hp q hq (hpi.trans hqi.symm) (mn p) (hmn p) (e ▸ hz2)
          exact hz1 (this ▸ e)
        · exact h1 q hq hqi (e ▸ hz2)
    have hw' : wt (auxWeight w N) I =
        ∑ i, w i * ((∑ p ∈ I.filter (fun p => p.1 = i), (p.2.1.card - 1) : ℕ) : ℝ) := by
      rw [wt, ← sum_fiberwise I (fun p => p.1)]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [auxWeight, (mem_filter.1 hp).2, Nat.cast_sub (by have := p.2.2; omega), Nat.cast_one]
    rw [hw', cost, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hcol i
    have h2 : (((univ.image (rep i)).card : ℕ) : ℝ) +
        ((∑ p ∈ I.filter (fun p => p.1 = i), (p.2.1.card - 1) : ℕ) : ℝ) ≤ N := by
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h2 (hw i).le
    linarith

/-- **Equation (4).** -/
theorem portCost_eq_aux (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) (N : ℕ) :
    portCost J w N = N * ∑ i, w i - indepWeight (auxGraph J N) (auxWeight w N) univ := by
  classical
  apply le_antisymm
  · obtain ⟨I, -, hI, hIw⟩ := exists_indepWeight (auxGraph J N) (auxWeight w N) univ
    obtain ⟨a, ha, hc⟩ := array_of_aux_indep hw hI
    exact ((portCost_isLeast J hw N).2 ⟨a, ha, rfl⟩).trans (hIw ▸ hc)
  · obtain ⟨a, ha, hc⟩ := (portCost_isLeast J hw N).1
    exact hc ▸ auxSaving_of_array hw ha

/-- For two rows the cost is `2 w(V) - α_w(J)`, a weighted independent set problem on `J`. -/
theorem portCost_two (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    portCost J w 2 = 2 * ∑ i, w i - indepWeight J w univ := by
  classical
  have hU : ∀ x : AuxVertex V 2, x.2.1 = univ := fun x =>
    eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using x.2.2))
  let f : V → AuxVertex V 2 := fun i => (i, ⟨univ, by simp⟩)
  have hf : ∀ x, f x.1 = x := fun x => Prod.ext rfl (Subtype.ext (hU x).symm)
  have hadj : ∀ i j, (auxGraph J 2).Adj (f i) (f j) ↔ J.Adj i j := by
    intro i j
    simp only [auxGraph, f, ne_eq, Prod.mk.injEq, and_true, inter_self]
    constructor
    · rintro ⟨h, h' | h'⟩
      · exact absurd h'.1 h
      · exact h'.1
    · exact fun h => ⟨h.ne, .inr ⟨h, by simp⟩⟩
  have hwt : ∀ S : Finset V, wt (auxWeight w 2) (S.image f) = wt w S := by
    intro S
    rw [wt, sum_image fun i _ j _ h => congrArg Prod.fst h]
    exact sum_congr rfl fun i _ => by simp [auxWeight, f]; norm_num
  rw [portCost_eq_aux J hw]
  congr 1
  apply le_antisymm
  · obtain ⟨I, -, hI, hIw⟩ := exists_indepWeight (auxGraph J 2) (auxWeight w 2) univ
    have hIS : I = (I.image Prod.fst).image f := by
      rw [image_image]
      conv_lhs => rw [← image_id (s := I)]
      exact image_congr fun x _ => (hf x).symm
    rw [← hIw, hIS, hwt]
    refine wt_le_indepWeight (subset_univ _) ?_
    rw [isIndepSet_iff] at *
    intro i hi j hj hij
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
    have := (hadj _ _).2 hij
    rw [hf, hf] at this
    exact hI x hx y hy this
  · obtain ⟨S, -, hS, hSw⟩ := exists_indepWeight J w univ
    rw [← hSw, ← hwt]
    refine wt_le_indepWeight (subset_univ _) ?_
    rw [isIndepSet_iff] at *
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact hS i hi j hj ((hadj i j).1 hxy)

end RamaniPortCost
