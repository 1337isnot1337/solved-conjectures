import GPPairDefs

/-!
# Choosing the cut for a target score

The anchored capacity increases by at most one per added vertex.
Allowing the distinguished vertex in the target set is optional.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {A B H M R W : Finset V} {U D : Arcs V} {p q : V} {r : V → ℕ}

theorem anchored_max (o : Orients U D) (q : V) (H : Finset V) :
    ∃ M ⊆ H, Anchored U q M ∧ M.card = anchoredCap U q H := by
  classical
  have ne : (H.powerset.filter (Anchored U q)).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), D, o, ?_, ?_⟩⟩ <;>
      simp [TransitiveOn]
  obtain ⟨M, hm, eq⟩ := exists_mem_eq_sup _ ne card
  exact ⟨M, mem_powerset.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2, eq.symm⟩

theorem anchored_ordinary (o : Orients U D) (hq : q ∉ H) :
    anchoredCap U q H = cap U H := by
  classical
  apply le_antisymm
  · obtain ⟨M, sub, ⟨E, oe, tr, _⟩, size⟩ := anchored_max o q H
    rw [← size, cap]
    exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, E, oe, tr⟩)
  · obtain ⟨M, E, sub, oe, tr, size⟩ := cap_attained U D o H
    rw [← size]
    exact anchored_le sub ⟨E, oe, tr, fun h => (hq (sub h)).elim⟩

theorem anchored_mono (o : Orients U D) (q : V) (sub : H ⊆ R) :
    anchoredCap U q H ≤ anchoredCap U q R := by
  obtain ⟨M, hm, ok, size⟩ := anchored_max o q H
  exact size.symm.trans_le (anchored_le (hm.trans sub) ok)

variable [DecidableEq V]

theorem anchored_step (o : Orients U D) (q x : V) (H : Finset V) :
    anchoredCap U q (insert x H) ≤ anchoredCap U q H + 1 := by
  obtain ⟨M, hm, ⟨E, oe, tr, sink⟩, size⟩ := anchored_max o q (insert x H)
  have sub : M.erase x ⊆ H := fun _ hy =>
    (mem_insert.mp (hm (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
  have ok : Anchored U q (M.erase x) :=
    ⟨E, oe, fun _ ha _ hb _ hc =>
      tr _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc),
      fun h _ hy => sink (mem_of_mem_erase h) _ (mem_of_mem_erase hy)⟩
  have := anchored_le sub ok
  rw [card_erase_eq_ite] at this
  split at this <;> omega

def region (q : V) (e : ℕ) (B : Finset V) := if e = 0 then B else insert q B

theorem region_sub (q : V) (e : ℕ) (B : Finset V) : region q e B ⊆ insert q B := by
  unfold region
  split
  · exact subset_insert _ _
  exact Subset.rfl

def before (A : Finset V) (r : V → ℕ) (k : ℕ) := A.filter fun x => r x < k

/-- Restriction to an initial segment leaves two ordered paths. -/
theorem path_parts (path : PathOrder U A r) {k : ℕ} (le : k ≤ A.card) :
    (A \ before A r k).card = A.card - k ∧
    PathOrder U (A \ before A r k) (fun x => r x - k) ∧
      PathOrder U (before A r k) r := by
  let B := before A r k
  have ba : B ⊆ A := filter_subset _ _
  have cb : B.card = k := by
    refine (card_bij (t := range k) (fun x _ => r x)
      (fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
      (fun u hu v hv => path.inj u (ba hu) v (ba hv)) ?_).trans (card_range _)
    intro j hj
    have lt := mem_range.mp hj
    obtain ⟨v, hv, eq⟩ := path.onto j (by omega)
    exact ⟨v, mem_filter.mpr ⟨hv, eq.trans_lt lt⟩, eq⟩
  have ca : (A \ B).card = A.card - k := by rw [card_sdiff_of_subset ba, cb]
  have atRank (x : V) : x ∈ A \ B ↔ x ∈ A ∧ k ≤ r x := by
    simp [B, before]
    grind
  have part : PathOrder U (A \ B) (fun x => r x - k) := by
    constructor
    · intro x hx
      have := path.lt x (mem_sdiff.mp hx).1
      have := ((atRank x).mp hx).2
      omega
    · intro j hj
      obtain ⟨x, hx, eq⟩ := path.onto (k+j) (by omega)
      exact ⟨x, (atRank _).mpr ⟨hx, by omega⟩, by omega⟩
    · intro u hu v hv eq
      obtain ⟨ua, lu⟩ := (atRank _).mp hu
      obtain ⟨va, lv⟩ := (atRank _).mp hv
      exact path.inj u ua v va (by omega)
    · intro u hu v hv eq
      obtain ⟨ua, lu⟩ := (atRank _).mp hu
      obtain ⟨va, lv⟩ := (atRank _).mp hv
      exact path.next u ua v va (by omega)
  refine ⟨ca, part, ?_⟩
  change PathOrder U B r
  refine ⟨fun x hx => ((mem_filter.mp hx).2 : r x < k).trans_eq cb.symm, ?_,
    fun u hu v hv => path.inj u (ba hu) v (ba hv),
    fun u hu v hv => path.next u (ba hu) v (ba hv)⟩
  intro j hj
  obtain ⟨x, hx, eq⟩ := path.onto j (by omega)
  exact ⟨x, mem_filter.mpr ⟨hx, eq.trans_lt (hj.trans_eq cb)⟩, eq⟩

private theorem move_cut (base : Cut U A ∅ W p q r) {k : ℕ} (le : k ≤ r p) :
    Cut U (A \ before A r k) (before A r k) W p q (fun x => r x - k) ∧
      HasPath U (before A r k) := by
  let B := before A r k
  have ba : B ⊆ A := filter_subset _ _
  have last := base.last
  have hp : p ∈ A \ B := mem_sdiff.mpr ⟨base.hp, fun h =>
    Nat.not_lt_of_le le (mem_filter.mp h).2⟩
  obtain ⟨ca, part, first⟩ := path_parts base.path (show k ≤ A.card by omega)
  refine ⟨⟨base.sym, base.loopless, part, hp, ?_, sdiff_disjoint,
    disjoint_of_subset_left sdiff_subset base.aw, disjoint_of_subset_left ba base.aw,
    fun h => base.qa (sdiff_subset h), fun h => base.qa (ba h), base.qw, ?_, ?_,
    fun _ h => base.gate _ (sdiff_subset h)⟩, r, first⟩
  · change r p - k + 1 = (A \ B).card
    change (A \ B).card = _ at ca
    omega
  · intro x
    rcases base.cover x with hx | hx | hx | hx
    · by_cases h : x ∈ B
      · exact .inr (.inl h)
      exact .inl (mem_sdiff.mpr ⟨hx, h⟩)
    · exact (notMem_empty _ hx).elim
    · exact .inr (.inr (.inl hx))
    exact .inr (.inr (.inr hx))
  · intro x hx y hy edge
    exact (mem_sdiff.mp hp).2 ((base.gate x (ba hx) y hy edge) ▸ hx)

/-- Choose a nonempty prefix with the requested capacity, and keep the
cut obtained by returning the last vertex of that prefix to the path. -/
theorem choose_cut (base : Cut U A ∅ W p q r) (adj : ∃ x ∈ A, U x q)
    (o : Orients U D) (e l : ℕ) (lo : 2 ≤ l) (hi : l ≤ cap U (A.erase p)) :
    ∃ C B f y h, Cut U C B W p q f ∧ HasPath U B ∧
      anchoredCap U q (region q e B) = l ∧ y ∈ B ∧
      Cut U (insert y C) (B.erase y) W p q h ∧ h y = 0 ∧
      ((∀ x ∈ B, ¬ U x q) → ∃ x ∈ C, U x q) := by
  classical
  let b := before A r
  let c := fun j => anchoredCap U q (region q e (b j))
  have last := base.last
  have final : b (r p) = A.erase p := by
    ext x
    rw [mem_erase, show b (r p) = A.filter (fun u => r u < r p) from rfl, mem_filter]
    constructor
    · exact fun ⟨hx, h⟩ => ⟨fun eq => h.ne (congrArg r eq), hx⟩
    rintro ⟨ne, hx⟩
    have := base.path.lt x hx
    have diff : r x ≠ r p := fun eq => ne (base.path.inj x hx p base.hp eq)
    exact ⟨hx, by omega⟩
  have endcap : l ≤ c (r p) := by
    have hq : q ∉ A.erase p := fun h => base.qa (mem_of_mem_erase h)
    unfold c
    rw [final]
    rw [← anchored_ordinary o hq] at hi
    exact hi.trans (anchored_mono o q (by unfold region; split; exact Subset.rfl; exact subset_insert _ _))
  have ex : ∃ j, l ≤ c j := ⟨_, endcap⟩
  have low : c 0 ≤ 1 := by
    obtain ⟨M, sub, _, size⟩ := anchored_max o q (region q e (b 0))
    have h := card_le_card (sub.trans (region_sub _ _ _))
    change anchoredCap U q (region q e (b 0)) ≤ 1
    rw [← size]
    exact h.trans (by simp [b, before])
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro h
    have bad := Nat.find_spec ex
    rw [h] at bad
    omega)
  have le : j+1 ≤ r p := by rw [← Nat.succ_eq_add_one, ← eq]; exact Nat.find_min' ex endcap
  obtain ⟨y, ya, hy⟩ := base.path.onto j (by omega)
  have step : b (j+1) = insert y (b j) := by
    ext x
    simp only [b, before, mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, lt⟩
      exact (lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (fun h => .inr ⟨hx,h⟩)
        (fun h => .inl (base.path.inj x hx y ya (h.trans hy.symm)))
    rintro (rfl | ⟨h, l⟩)
    · exact ⟨ya, by omega⟩
    exact ⟨h, by omega⟩
  have yout : y ∉ b j := by simp [b, before, hy]
  have reached : c (j+1) = l := by
    have big : l ≤ c (j+1) := by rw [← Nat.succ_eq_add_one, ← eq]; exact Nat.find_spec ex
    have small : ¬ l ≤ c j := Nat.find_min ex (by omega)
    have inc : c (j+1) ≤ c j + 1 := by
      have h : region q e (b (j+1)) = insert y (region q e (b j)) := by
        rw [step]
        unfold region
        split
        · rfl
        rw [insert_comm]
      unfold c
      rw [h]
      exact anchored_step o _ _ _
    omega
  obtain ⟨cut, path⟩ := move_cut base le
  refine ⟨A \ b (j+1), b (j+1), _, y, fun x => r x - j, cut, path, reached,
    by rw [step]; exact mem_insert_self _ _, ?_, by simp [hy], ?_⟩
  · have moved : insert y (A \ b (j+1)) = A \ b j := by
      rw [step]
      ext x
      simp only [mem_insert, mem_sdiff]
      grind
    rw [moved, step, erase_insert yout]
    exact (move_cut base (by omega : j ≤ r p)).1
  · intro miss
    obtain ⟨x, hx, edge⟩ := adj
    exact ⟨x, mem_sdiff.mpr ⟨hx, fun h => miss x h edge⟩, edge⟩

end GPInterval.Rank.Pair
