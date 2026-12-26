import GrekosDensityDefs

/-!
# Ordered pairs differing at one coordinate

Partition the rows by the chosen coordinate, the surviving labels and the
row with that coordinate set to zero. A class together with the value at
the chosen coordinate determines the entire row.
-/

namespace GrekosDensity
open Finset

variable {α β γ : Type*}

/-- Counting ordered pairs within each class, once by class and once by
first element. The diagonal is included. -/
private theorem sum_fiber_sq [DecidableEq β] (s : Finset α) (q : Finset β)
    (key : α → β) (h : ∀ x ∈ s, key x ∈ q) :
    (∑ j ∈ q, #(s.filter fun x => key x = j) ^ 2) =
      ∑ x ∈ s, #(s.filter fun y => key y = key x) := by
  rw [← sum_fiberwise_of_maps_to h (fun x => #(s.filter fun y => key y = key x))]
  refine sum_congr rfl fun j _ => ?_
  rw [sq]
  symm
  exact sum_const_nat fun x hx => by rw [(mem_filter.mp hx).2]

/-- A candidate and a class identify at most one second element. For each
first element, charge a forbidden candidate once and count every other
candidate against the set of first elements on which it succeeds. -/
private theorem fiber_pick (s : Finset α) (q : Finset β) (t : Finset γ)
    (key : α → β) (val : α → γ) (bad : α → Finset γ) {Q R K : ℕ}
    (hkey : ∀ x ∈ s, key x ∈ q) (hval : ∀ x ∈ s, val x ∈ t)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, key x = key y → val x = val y → x = y)
    (hbad : ∀ x ∈ s, (bad x).card ≤ K)
    (hq : q.card ≤ Q) (ht : t.card ≤ R) (hne : t.Nonempty)
    (hsmall : 2 * Q * (K * s.card) ≤ s.card ^ 2) :
    ∃ c ∈ t, ∃ u ⊆ s, s.card ^ 2 ≤ 2 * Q * R * u.card ∧
      ∀ x ∈ u, c ∉ bad x ∧ ∃ y ∈ s, key y = key x ∧ val y = c := by
  classical
  let ok (x : α) (c : γ) := c ∉ bad x ∧ ∃ y ∈ s, key y = key x ∧ val y = c
  let f (j : β) := #(s.filter fun x => key x = j)
  let g (c : γ) := #(s.filter fun x => ok x c)
  have total : ∑ j ∈ q, f j = s.card := (card_eq_sum_card_fiberwise hkey).symm
  have each (x : α) (hx : x ∈ s) : f (key x) ≤ K + #(t.filter (ok x)) := by
    refine le_trans ?_ (Nat.add_le_add_right (hbad x hx) _)
    refine le_trans ?_ (card_union_le (bad x) (t.filter (ok x)))
    refine card_le_card_of_injOn val ?_ ?_
    · intro y hy
      obtain ⟨hy, h⟩ := mem_filter.mp hy
      by_cases hb : val y ∈ bad x
      · exact mem_union_left _ hb
      exact mem_union_right _ (mem_filter.mpr ⟨hval y hy, hb, y, hy, h, rfl⟩)
    · intro y hy z hz heq
      obtain ⟨hy, hyx⟩ := mem_filter.mp hy
      obtain ⟨hz, hzx⟩ := mem_filter.mp hz
      exact hinj y hy z hz (hyx.trans hzx.symm) heq
  have drop : ∑ j ∈ q, f j ^ 2 ≤ K * s.card + ∑ c ∈ t, g c := by
    refine (sum_fiber_sq s q key hkey).le.trans ((sum_le_sum each).trans_eq ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm s.card]
    simp only [g, card_filter]
    rw [sum_comm (s := s)]
  obtain ⟨c, hc, h⟩ := pair_selection q t f g hq ht hne drop (by rwa [total])
  rw [total] at h
  exact ⟨c, hc, _, filter_subset _ s, h, fun _ hx => (mem_filter.mp hx).2⟩

variable {H : Type*} {m n : ℕ} {S : Fin n → Finset H}

private theorem rows_card (hS : ∀ k, (S k).card = N m) :
    (Fintype.piFinset S).card = N m ^ n := by
  rw [Fintype.card_piFinset, prod_eq_pow_card (fun k _ => hS k), card_univ, Fintype.card_fin]

private theorem fixed_rows_card [Zero H] (hS : ∀ k, (S k).card = N m) (k : Fin n) :
    (Fintype.piFinset (Function.update S k {0})).card = N m ^ (n-1) := by
  rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ k), Function.update_self,
    card_singleton, one_mul]
  rw [prod_eq_pow_card (b := N m) ?_, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1, hS]

/-- Choose one replacement value for many distinct first rows. Each row
can change only its designated coordinate. The partner has the same
designated coordinate and the same set of surviving labels. -/
theorem fiber_pairs {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
    {S : Fin n → Finset H} (hm : 2 ≤ m) (hS : ∀ k, (S k).card = N m) :
    PairRule m S := by
  classical
  intro I U M i F hI hU hi hF hsmall
  let key (t : Row H n) := (i t, M t, Function.update t (i t) 0)
  let val (t : Row H n) := t (i t)
  let bad (t : Row H n) := insert (val t) (F t)
  let classes := I.biUnion fun k => {k} ×ˢ (univ : Finset (Grid m)).powerset ×ˢ
    Fintype.piFinset (Function.update S k {0})
  have hkey : ∀ t ∈ U, key t ∈ classes := by
    intro t ht
    refine mem_biUnion.mpr ⟨i t, hi t ht, mem_product.mpr ⟨mem_singleton_self _,
      mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), Fintype.mem_piFinset.mpr ?_⟩⟩⟩
    intro k
    by_cases h : k = i t
    · simp [h, key]
    simpa only [key, Function.update_of_ne h] using Fintype.mem_piFinset.mp (hU ht) k
  have hq : classes.card ≤ Q m n I.card := by
    rw [Q, mul_assoc]
    apply card_biUnion_le_card_mul
    intro k _
    rw [card_product, card_product, card_singleton, one_mul, card_powerset,
      card_univ, card_grid, fixed_rows_card hS]
  have hval : ∀ t ∈ U, val t ∈ I.biUnion S :=
    fun t ht => mem_biUnion.mpr ⟨i t, hi t ht, Fintype.mem_piFinset.mp (hU ht) (i t)⟩
  have hr : (I.biUnion S).card ≤ R m I.card :=
    card_biUnion_le_card_mul I S _ (fun k _ => (hS k).le)
  have hG : 0 < G m := Nat.pow_pos (by omega)
  have hN : 0 < N m := lt_of_lt_of_le (by positivity) (reflection_capacity hm).2
  have hne : (I.biUnion S).Nonempty :=
    hI.biUnion fun k _ => card_pos.mp ((hS k).symm ▸ hN)
  have partner (t u : Row H n) (he : key u = key t) :
      i u = i t ∧ M u = M t ∧ u = Function.update t (i t) (val u) := by
    obtain ⟨hi', he'⟩ := Prod.mk.inj he
    obtain ⟨hm', hu⟩ := Prod.mk.inj he'
    refine ⟨hi', hm', ?_⟩
    calc
      u = Function.update (Function.update u (i u) 0) (i u) (val u) := by
        rw [Function.update_idem]
        exact (Function.update_eq_self _ _).symm
      _ = Function.update (Function.update t (i t) 0) (i t) (val u) := by rw [hu, hi']
      _ = _ := Function.update_idem _ _ _
  have hinj : ∀ t ∈ U, ∀ u ∈ U, key t = key u → val t = val u → t = u := by
    intro t _ u _ he hv
    rw [(partner u t he).2.2, hv]
    exact Function.update_eq_self _ _
  have hbad : ∀ t ∈ U, (bad t).card ≤ 1 + m * G m := by
    intro t ht
    exact (card_insert_le _ _).trans (by have := hF t ht; omega)
  have hUcard := (card_le_card hU).trans_eq (rows_card hS)
  have hsize : 2 * Q m n I.card * ((1 + m * G m) * U.card) ≤ U.card^2 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUcard)).trans hsmall
  obtain ⟨c, hc, V, hV, hbound, hgood⟩ :=
    fiber_pick U classes (I.biUnion S) key val bad hkey hval hinj hbad hq hr hne hsize
  obtain ⟨k, _, hc⟩ := mem_biUnion.mp hc
  refine ⟨c, V, ⟨k, hc⟩, hV, hbound, ?_⟩
  intro t ht
  obtain ⟨hb, u, hu, he, hv⟩ := hgood t ht
  obtain ⟨hi', hm', ht'⟩ := partner t u he
  rw [hv] at ht'
  simp only [bad, mem_insert, not_or, val] at hb
  exact ⟨hb.1, hb.2, ht' ▸ hu, ht' ▸ hm', ht' ▸ hi'⟩

end GrekosDensity
