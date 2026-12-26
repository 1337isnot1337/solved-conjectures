import WildStructure

/-!
# The ordered nonedge deficit on twelve vertices

Count the two endpoint deficits on every ordered nonedge and add the number
of common neighbors. In the tight degree case two open wedges suffice.
-/

namespace WildThree
open Finset

variable {V : Type*} [DecidableEq V] {S : Finset V} {N : V → Finset V}

/-- With six vertices of degree three we must have an open wedge.
Otherwise the closed neighborhoods of the degree-three vertices would
partition these six vertices into four-element blocks. -/
private theorem open_wedge
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (six : (S.filter fun c => (N c).card = 3).card = 6) :
    ∃ c ∈ S, ∃ d ∈ S, c ≠ d ∧ d ∉ N c ∧ (N c ∩ N d).Nonempty := by
  by_contra none
  let B (c : V) := insert c (N c)
  have nested (c) (hc : c ∈ S) (d) (hd : d ∈ S) (edge : d ∈ N c) : B d ⊆ B c := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_insert_of_mem edge
    by_contra miss
    obtain ⟨ne, out⟩ := not_or.mp (mt mem_insert.mpr miss)
    have hs := sub d hd hw
    exact none ⟨c, hc, w, hs, Ne.symm ne, out,
      d, mem_inter.mpr ⟨edge, (sym d hd w hs).mp hw⟩⟩
  have card (c) (hc : c ∈ S) : (B c).card = (N c).card + 1 :=
    card_insert_of_notMem (off c hc)
  have div : 4 ∣ (S.filter fun c => (N c).card = 3).card := by
    apply WildStructure.fourBlocks _ B
    · intro c hc
      obtain ⟨hs, h⟩ := mem_filter.mp hc
      rw [card c hs, h]
    · exact fun c _ => mem_insert_self _ _
    · intro c hc d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨hc, rfl⟩
      obtain ⟨hs, h⟩ := mem_filter.mp hc
      have ht := sub c hs hd
      have eq := Subset.antisymm (nested d ht c hs ((sym c hs d ht).mp hd)) (nested c hs d ht hd)
      have counts := congrArg Finset.card eq
      rw [card c hs, card d ht] at counts
      exact ⟨mem_filter.mpr ⟨ht, by omega⟩, eq⟩
  omega

/-- The two orders of each of two different pairs give four summands. -/
private theorem two_pairs (f : V → V → ℕ) {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a ≠ b) (cd : c ≠ d) (ca : c ≠ a) (cb : c ≠ b)
    (one : 0 < f a b) (two : 0 < f b a) (three : 0 < f c d) (four : 0 < f d c) :
    4 ≤ ∑ x ∈ S, ∑ y ∈ S, f x y := by
  have sub : ({(a,b), (b,a), (c,d), (d,c)} : Finset (V × V)) ⊆ S ×ˢ S := by
    simp [insert_subset_iff, ha, hb, hc, hd]
  have h := sum_le_sum_of_subset (f := fun p => f p.1 p.2) sub
  rw [sum_product, sum_insert (by simp [ab, ca.symm, cb.symm]),
    sum_insert (by simp [ca.symm, cb.symm]), sum_pair (by simp [cd])] at h
  exact le_trans (by dsimp; omega) h

private def shared (N : V → Finset V) (c d : V) : ℕ :=
  if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0

/-- From one open wedge c-x-d, take another neighbor y of c. We get
another nonedge with a common neighbor, or y also joins c and d. -/
private theorem four_wedges
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (two : ∀ c ∈ S, 2 ≤ (N c).card)
    (six : (S.filter fun c => (N c).card = 3).card = 6) :
    4 ≤ ∑ c ∈ S, ∑ d ∈ S, shared N c d := by
  obtain ⟨c, hc, d, hd, ne, out, x, hx⟩ := open_wedge sub off sym six
  obtain ⟨xc, xd⟩ := mem_inter.mp hx
  have xs := sub c hc xc
  obtain ⟨y, yc, yx⟩ := exists_mem_ne (two c hc) x
  have ys := sub c hc yc
  have yn : y ≠ c := fun e => off c hc (e ▸ yc)
  have yd : y ≠ d := fun e => out (e ▸ yc)
  have swap (a) (ha : a ∈ S) (b) (hb : b ∈ S) : shared N a b = shared N b a := by
    simp only [shared, sym a ha b hb, ne_comm (a := a) (b := b), inter_comm (N a) (N b)]
  have val : shared N c d = (N c ∩ N d).card := ite_eq_left ⟨ne, out⟩
  have pos : 0 < shared N c d := val.symm ▸ card_pos.mpr ⟨x, hx⟩
  have rev : 0 < shared N d c := (swap c hc d hd) ▸ pos
  have other (w) (hw : w ∈ S) (yw : y ≠ w) (miss : y ∉ N w)
      (via : (N w ∩ N y).Nonempty) : 4 ≤ ∑ a ∈ S, ∑ b ∈ S, shared N a b := by
    have hit : 0 < shared N w y := by
      rw [shared, ite_eq_left ⟨yw.symm, miss⟩]
      exact card_pos.mpr via
    exact two_pairs (shared N) hc hd ys hw ne yw yn yd pos rev ((swap w hw y ys) ▸ hit) hit
  by_cases yxn : y ∈ N x
  · by_cases ydn : y ∈ N d
    · have sub' : ({(c,d), (d,c)} : Finset (V × V)) ⊆ S ×ˢ S := by
        simp [insert_subset_iff, hc, hd]
      have h := sum_le_sum_of_subset (f := fun p => shared N p.1 p.2) sub'
      have big : 1 < (N c ∩ N d).card :=
        one_lt_card.mpr ⟨y, mem_inter.mpr ⟨yc, ydn⟩, x, hx, yx⟩
      rw [sum_product, sum_pair (by simp [ne]), swap d hd c hc, val] at h
      dsimp only at h
      omega
    · exact other d hd yd ydn ⟨x, mem_inter.mpr ⟨xd, (sym x xs y ys).mp yxn⟩⟩
  · exact other x xs yx yxn ⟨c, mem_inter.mpr ⟨(sym c hc x xs).mp xc, (sym c hc y ys).mp yc⟩⟩

/-- A vertex of degree 3−δ has 8+δ nonneighbors other than itself. -/
private theorem row_count (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (deg : ∀ c ∈ S, (N c).card ≤ 3) (c : V) (hc : c ∈ S) :
    (S.filter fun d => c ≠ d ∧ d ∉ N c).card = 8 + (3 - (N c).card) := by
  have eq : (S.filter fun d => c ≠ d ∧ d ∉ N c) = S \ insert c (N c) := by
    ext d
    simp [ne_comm (a := c) (b := d)]
  rw [eq, card_sdiff_of_subset (insert_subset_iff.mpr ⟨hc, sub c hc⟩),
    size, card_insert_of_notMem (off c hc)]
  have := deg c hc
  omega

/-- The endpoint deficits give at least 9δ per row, and two more
whenever the degree is at most one. -/
private theorem endpoint_sum (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (deg : ∀ c ∈ S, (N c).card ≤ 3) :
    9 * (∑ c ∈ S, (3 - (N c).card)) + (∑ c ∈ S, if (N c).card ≤ 1 then 2 else 0) ≤
    ∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 3 - (N c).card else 0 := by
  have nine : (∑ c ∈ S, 9 * (3 - (N c).card)) = 9 * ∑ c ∈ S, (3 - (N c).card) :=
    sum_nsmul S 9 (fun c => 3 - (N c).card)
  rw [← nine, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  rw [← sum_filter, sum_const_nat (m := 3 - (N c).card) (fun _ _ => rfl),
    row_count size sub off deg c hc]
  have h := deg c hc
  have : (N c).card = 0 ∨ (N c).card = 1 ∨ (N c).card = 2 ∨ (N c).card = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- For total deficit six we get four further units, either from
a degree at most one or from open wedges. -/
private theorem extra_four (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (eq : (∑ c ∈ S, (3 - (N c).card)) = 6) :
    4 ≤ 2 * (∑ c ∈ S, if (N c).card ≤ 1 then 2 else 0) +
      ∑ c ∈ S, ∑ d ∈ S, shared N c d := by
  by_cases low : ∃ c ∈ S, (N c).card ≤ 1
  · obtain ⟨c, hc, h⟩ := low
    have bonus := single_le_sum (f := fun a => if (N a).card ≤ 1 then 2 else 0)
      (fun _ _ => Nat.zero_le _) hc
    rw [ite_eq_left h] at bonus
    omega
  have two (c) (hc : c ∈ S) : 2 ≤ (N c).card :=
    Nat.lt_of_not_ge (fun h => low ⟨c, hc, h⟩)
  have count (c) (hc : c ∈ S) :
      (if (N c).card = 3 then 1 else 0) + (3 - (N c).card) = 1 := by
    have := two c hc
    have := deg c hc
    split <;> omega
  have sum := sum_const_nat count
  rw [sum_add_distrib, ← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), eq, size] at sum
  have six : (S.filter fun c => (N c).card = 3).card = 6 := by omega
  exact (four_wedges sub off sym two six).trans (Nat.le_add_left _ _)

/-- Ordered nonedge inequality. The bound 6 ≤ 2e + D gives the result
directly unless e = 0 and D = 6, when the extra four units are needed. -/
theorem deficit_bound (S : Finset V) (N : V → Finset V) (e : ℕ)
    (size : S.card = 12) (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (loss : 6 ≤ 2*e + ∑ c ∈ S, (3 - (N c).card)) :
    (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 1 else 0) + 10 ≤
      (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 6 - (N c ∪ N d).card else 0) + 38*e := by
  let F (c d : V) := if c ≠ d ∧ d ∉ N c then 3 - (N c).card else 0
  have count (c : V) (hc : c ∈ S) :
      (∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 1 else 0) = 8 + (3 - (N c).card) := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
    exact row_count size sub off deg c hc
  have value (c) (hc : c ∈ S) (d) (hd : d ∈ S) :
      (if c ≠ d ∧ d ∉ N c then 6 - (N c ∪ N d).card else 0) =
        F c d + F d c + shared N c d := by
    simp only [F, shared, sym c hc d hd, ne_comm (a := c) (b := d)]
    have := card_union_add_card_inter (N c) (N d)
    have := deg c hc
    have := deg d hd
    split <;> omega
  have total := sum_congr (s₁ := S) rfl (fun c hc => sum_congr rfl (value c hc))
  simp only [sum_add_distrib] at total
  have swap : (∑ c ∈ S, ∑ d ∈ S, F d c) = ∑ c ∈ S, ∑ d ∈ S, F c d := sum_comm
  rw [swap] at total
  rw [sum_congr rfl count, sum_add_distrib, sum_const_nat (m := 8) (fun _ _ => rfl),
    size, total]
  have endpoint := endpoint_sum size sub off deg
  change _ ≤ ∑ c ∈ S, ∑ d ∈ S, F c d at endpoint
  by_cases eq : (∑ c ∈ S, (3 - (N c).card)) = 6
  · have := extra_four size sub off sym deg eq
    omega
  omega

end WildThree
