import WildFourDefs

/-!
# Bounds for the ordered weight of a subcubic graph

The first applies on five vertices. The second charges an ordered open
wedge for each degree-two vertex whose neighbours are adjacent, as long
as those three vertices do not form a component.
-/

namespace WildFour
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {S : Finset V} {N : V → Finset V}

/-- The deficit of the two endpoints and their number of common
neighbours sum to at least three on each ordered nonedge. -/
theorem rainbow_five_bound (R : Finset V) (N : V → Finset V) (size : R.card = 5)
    (sub : ∀ c ∈ R, N c ⊆ R) (off : ∀ c ∈ R, c ∉ N c)
    (sym : ∀ c ∈ R, ∀ d ∈ R, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ R, (N c).card ≤ 3) :
    15 + 17 * (∑ c ∈ R, (3 - (N c).card)) ≤
      2 * (∑ c ∈ R, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ R, ∑ d ∈ R, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  let δ (c : V) := 3 - (N c).card
  let f (c d : V) := if c ≠ d ∧ d ∉ N c then δ c else 0
  let g (c d : V) := if c ≠ d ∧ d ∉ N c then 3 else 0
  let w (c d : V) := if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0
  have share (c) (hc : c ∈ R) (d) (hd : d ∈ R) : g c d ≤ f c d + f d c + w c d := by
    simp only [g, f, w, ne_comm (a := d) (b := c), ← sym c hc d hd]
    split
    · next h =>
        obtain ⟨ne, miss⟩ := h
        have avoids : N c ∪ N d ⊆ R \ {c,d} := by
          intro x hx
          refine mem_sdiff.mpr ⟨union_subset (sub c hc) (sub d hd) hx, ?_⟩
          simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl)
          · exact (mem_union.mp hx).elim (off _ hc) (fun h => miss ((sym _ hc _ hd).mpr h))
          · exact (mem_union.mp hx).elim miss (off _ hd)
        have pair : ({c,d} : Finset V) ⊆ R := by simp [insert_subset_iff, hc, hd]
        have bound := card_le_card avoids
        rw [card_sdiff_of_subset pair, size, card_pair ne] at bound
        have := card_union_add_card_inter (N c) (N d)
        unfold δ
        omega
    · exact Nat.zero_le _
  have row (c : V) (hc : c ∈ R) :
      (R.filter fun d => c ≠ d ∧ d ∉ N c).card = 1 + δ c := by
    have eq : (R.filter fun d => c ≠ d ∧ d ∉ N c) = R \ insert c (N c) := by
      ext d
      simp [ne_comm (a := c) (b := d)]
    rw [eq, card_sdiff_of_subset (insert_subset_iff.mpr ⟨hc, sub c hc⟩),
      size, card_insert_of_notMem (off c hc)]
    have := deg c hc
    unfold δ
    omega
  have cost (c) (hc : c ∈ R) : (∑ d ∈ R, f c d) + 7 * δ c = δ c * (8 + δ c) := by
    unfold f
    rw [← sum_filter, sum_const_nat (m := δ c) (fun _ _ => rfl), row c hc,
      ← Nat.add_mul, show 1 + δ c + 7 = 8 + δ c by omega, Nat.mul_comm]
  have count (c) (hc : c ∈ R) : (∑ d ∈ R, g c d) = 3 + 3 * δ c := by
    unfold g
    rw [← sum_filter, sum_const_nat (m := 3) (fun _ _ => rfl), row c hc,
      Nat.add_mul, Nat.one_mul, Nat.mul_comm (δ c)]
  have total := sum_le_sum (s := R) fun c hc => sum_le_sum (s := R) (share c hc)
  have flip : (∑ c ∈ R, ∑ d ∈ R, f d c) = ∑ c ∈ R, ∑ d ∈ R, f c d := sum_comm
  have weights := sum_congr (s₁ := R) rfl cost
  rw [sum_add_distrib, show (∑ c ∈ R, 7 * δ c) = 7 * ∑ c ∈ R, δ c from sum_nsmul R 7 δ]
    at weights
  rw [sum_congr rfl count, sum_add_distrib, sum_const_nat (m := 3) (fun _ _ => rfl),
    size, show (∑ c ∈ R, 3 * δ c) = 3 * ∑ c ∈ R, δ c from sum_nsmul R 3 δ] at total
  simp only [sum_add_distrib, flip] at total
  change 15 + 17 * (∑ c ∈ R, δ c) ≤
    2 * (∑ c ∈ R, δ c * (8 + δ c)) + (∑ c ∈ R, ∑ d ∈ R, w c d)
  omega

namespace Rainbow

private def wedge (N : V → Finset V) (x c d : V) : ℕ :=
  if c ∈ N x ∧ d ∈ N x ∧ c ≠ d ∧ d ∉ N c then 1 else 0

private def closed (N : V → Finset V) (x : V) : Prop :=
  ∀ c ∈ N x, ∀ d ∈ N x, c ≠ d → d ∈ N c

/-- Count the common neighbor of a nonedge as the center of a wedge. -/
private theorem wedge_sum
    (sub : ∀ c ∈ S, N c ⊆ S)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d) :
    (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) =
      ∑ x ∈ S, ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
  have entry (c : V) (hc : c ∈ S) (d : V) (hd : d ∈ S) :
      (if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) =
        ∑ x ∈ S, wedge N x c d := by
    by_cases h : c ≠ d ∧ d ∉ N c
    · have eq : S.filter (fun x => x ∈ N c ∩ N d) = N c ∩ N d := by
        rw [filter_mem_eq_inter]
        exact inter_eq_right.mpr (fun x hx => sub c hc (mem_inter.mp hx).1)
      rw [ite_eq_left h]
      have count : (N c ∩ N d).card = ∑ x ∈ S, if x ∈ N c ∩ N d then 1 else 0 := by
        rw [← sum_filter, eq, sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
      rw [count]
      refine sum_congr rfl fun x hx => ?_
      simp [wedge, sym c hc x hx, sym d hd x hx, h.1, h.2]
    · rw [ite_eq_right h]
      exact (sum_eq_zero fun x _ => ite_eq_right fun h' => h h'.2.2).symm
  rw [sum_congr rfl (fun c hc => sum_congr rfl (entry c hc)),
    sum_congr rfl (fun c _ => sum_comm (f := fun d x => wedge N x c d)), sum_comm]

/-- A vertex with a nonclique neighborhood gives both orders of a wedge. -/
private theorem open_pair
    (sub : ∀ c ∈ S, N c ⊆ S)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (x : V) (hx : x ∈ S) (h : ¬ closed N x) :
    2 ≤ ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
  unfold closed at h
  push Not at h
  obtain ⟨c, hc, d, hd, ne, out⟩ := h
  have cs := sub x hx hc
  have ds := sub x hx hd
  have pair : ({(c,d), (d,c)} : Finset (V × V)) ⊆ S ×ˢ S := by
    simp [insert_subset_iff, cs, ds]
  have le := sum_le_sum_of_subset (f := fun p => wedge N x p.1 p.2) pair
  rw [sum_product, sum_pair (by simp [ne])] at le
  have rev : c ∉ N d := fun h => out ((sym c cs d ds).mpr h)
  simpa [wedge, hc, hd, ne, ne.symm, out, rev] using le

/-- If all neighbors have degree at most the center's degree, a closed
neighborhood is a whole clique component. -/
private theorem component
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (x : V) (hx : x ∈ S) (h : closed N x)
    (mx : ∀ a ∈ N x, (N a).card ≤ (N x).card) :
    ∃ K : Finset V, K ⊆ S ∧ K.card = (N x).card + 1 ∧ ∀ a ∈ K, insert a (N a) = K := by
  refine ⟨insert x (N x), insert_subset_iff.mpr ⟨hx, sub x hx⟩,
    card_insert_of_notMem (off x hx), ?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · rfl
  have hs := sub x hx ha
  symm
  apply eq_of_subset_of_card_le
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_insert_of_mem ((sym _ hx a hs).mp ha)
    by_cases ne : a = b
    · exact mem_insert.mpr (Or.inl ne.symm)
    exact mem_insert_of_mem (h a ha b hb ne)
  · rw [card_insert_of_notMem (off a hs), card_insert_of_notMem (off x hx)]
    exact Nat.add_le_add_right (mx a ha) 1

omit [DecidableEq V] in
private theorem distribute (k : ℕ) (f : V → ℕ) :
    k * ∑ c ∈ S, f c = ∑ c ∈ S, k * f c :=
  (sum_nsmul S k f).symm

/-- With no four-clique component every degree-three vertex pays for
one degree-two vertex. There are at least six degree-three vertices. -/
private theorem no_four (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6)
    (no : ¬ ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ ∀ a ∈ K, insert a (N a) = K) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
          ∑ x ∈ S, ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
  have row (x : V) (hx : x ∈ S) :
      16 * (3 - (N x).card) + 2 ≤
        2 * ((3 - (N x).card) * (8 + (3 - (N x).card))) +
          ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
    have bound := deg x hx
    by_cases h : (N x).card = 3
    · have op : ¬ closed N x := by
        intro h'
        have k := component sub off sym x hx h' (fun a ha => h.symm ▸ deg a (sub x hx ha))
        rw [h] at k
        exact no k
      have w := open_pair sub sym x hx op
      rw [h]
      simpa using w
    have : (N x).card = 0 ∨ (N x).card = 1 ∨ (N x).card = 2 := by omega
    rcases this with h' | h' | h' <;> rw [h'] <;> exact Nat.le_add_right_of_le (by decide)
  have total := sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, ← distribute, ← distribute,
    sum_const_nat (m := 2) (fun _ _ => rfl), size] at total
  omega

private def tight (N : V → Finset V) (c : V) : Prop :=
  (N c).card = 2 ∧ closed N c

/-- At a degree-three center, assign the two orders to the tight
endpoints. If only one endpoint is tight, it receives both orders. -/
private noncomputable def pay (N : V → Finset V) (x c d : V) : ℕ :=
  if (N x).card = 3 ∧ tight N c then
    if tight N d then wedge N x c d else 2 * wedge N x c d
  else 0

private theorem pay_le
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d) (x : V) :
    (∑ c ∈ S, ∑ d ∈ S, pay N x c d) ≤ ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
  have pair (c : V) (hc : c ∈ S) (d : V) (hd : d ∈ S) :
      pay N x c d + pay N x d c ≤ wedge N x c d + wedge N x d c := by
    have eq : wedge N x d c = wedge N x c d := by
      simp only [wedge, sym d hd c hc, ne_comm (a := d) (b := c),
        and_left_comm (a := d ∈ N x) (b := c ∈ N x)]
    unfold pay
    rw [eq]
    by_cases h : (N x).card = 3 <;> by_cases i : tight N c <;> by_cases j : tight N d <;>
      simp [h, i, j, Nat.two_mul]
  have all := sum_le_sum (fun c hc => sum_le_sum (pair c hc))
  simp only [sum_add_distrib] at all
  rw [sum_comm (f := fun d c => pay N x c d),
    sum_comm (f := fun d c => wedge N x c d)] at all
  omega

/-- In a triangle c-a-b with c tight and a of degree three, c receives
at least one unit from a. If b has no other neighbor, the third neighbor
of a cannot be tight, and c receives both units. -/
private theorem receives
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (c : V) (hc : c ∈ S) (h : tight N c) (a b : V)
    (ab : a ≠ b) (pair : N c = {a,b}) (da : (N a).card = 3) :
    (if (N b).card = 3 then 1 else 2) ≤ ∑ z ∈ S, pay N a c z := by
  have ac : a ∈ N c := by simp [pair]
  have bc : b ∈ N c := by simp [pair]
  have ha := sub c hc ac
  have hb := sub c hc bc
  have ca := (sym c hc a ha).mp ac
  have ba := h.2 a ac b bc ab
  have cb : c ≠ b := fun e => off b hb (e ▸ bc)
  have small : ({c,b} : Finset V).card < (N a).card := by rw [card_pair cb, da]; decide
  obtain ⟨z, za, out⟩ := exists_mem_notMem_of_card_lt_card small
  have hz := sub a ha za
  have za' : z ≠ a := fun e => off a ha (e ▸ za)
  have zc : z ≠ c := fun e => out (e ▸ mem_insert_self _ _)
  have zb : z ≠ b := fun e => out (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have miss : z ∉ N c := by simp [pair, za', zb]
  have one : wedge N a c z = 1 := ite_eq_left ⟨ca, za, zc.symm, miss⟩
  refine le_trans ?_ (single_le_sum (f := fun z => pay N a c z) (fun _ _ => Nat.zero_le _) hz)
  rw [pay, ite_eq_left (And.intro da h), one]
  by_cases db : (N b).card = 3
  · rw [ite_eq_left db]
    split <;> decide
  have outside : ¬ tight N z := by
    intro tz
    obtain ⟨y, yz, ya⟩ := exists_mem_ne (le_of_eq tz.1.symm) a
    have az := (sym a ha z hz).mp za
    have yn := tz.2 a az y yz ya.symm
    have sy := sub z hz yz
    have sa : ({z,c,b} : Finset V) = N a := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, za, ca, ba]
      · rw [card_insert_of_notMem out, card_pair cb, da]
    have ab' := (sym a ha b hb).mp ba
    have cb' := (sym c hc b hb).mp bc
    have sb : ({a,c} : Finset V) = N b := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, ab', cb']
      · have ac' : a ≠ c := fun e => off c hc (e ▸ ac)
        rw [card_pair ac']
        have := deg b hb
        omega
    have zy := (sym z hz y sy).mp yz
    rw [← sa] at yn
    simp only [mem_insert, mem_singleton] at yn
    rcases yn with rfl | rfl | rfl
    · exact off _ hz yz
    · exact miss zy
    · rw [← sb] at zy
      simp [za', zc] at zy
  rw [ite_eq_right db, ite_eq_right outside]

private theorem tight_two
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (no : ¬ ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K)
    (c : V) (hc : c ∈ S) (h : tight N c) :
    2 ≤ ∑ a ∈ S, ∑ z ∈ S, pay N a c z := by
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp h.1
  have rev : N c = {b,a} := pair.trans (pair_comm _ _)
  have le := sum_le_sum_of_subset (f := fun a => ∑ z ∈ S, pay N a c z) (sub c hc)
  rw [pair, sum_pair ab] at le
  refine le_trans ?_ le
  by_cases da : (N a).card = 3
  · have one := receives sub off sym deg c hc h a b ab pair da
    by_cases db : (N b).card = 3
    · have two := receives sub off sym deg c hc h b a ab.symm rev db
      rw [ite_eq_left db] at one
      rw [ite_eq_left da] at two
      omega
    rw [ite_eq_right db] at one
    omega
  by_cases db : (N b).card = 3
  · have two := receives sub off sym deg c hc h b a ab.symm rev db
    rw [ite_eq_right da] at two
    omega
  have mx (y : V) (hy : y ∈ N c) : (N y).card ≤ (N c).card := by
    have := deg y (sub c hc hy)
    rw [h.1]
    rw [pair, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega
  have k := component sub off sym c hc h.2 mx
  rw [h.1] at k
  exact (no k).elim

/-- Without an isolated triangle, a degree-two vertex either contributes
two units itself or receives two from its degree-three neighbors. -/
private theorem no_three
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (no : ¬ ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
          ∑ x ∈ S, ∑ c ∈ S, ∑ d ∈ S, wedge N x c d := by
  have row (x : V) (hx : x ∈ S) :
      20 * (3 - (N x).card) + (∑ c ∈ S, ∑ d ∈ S, pay N x c d) ≤
        2 * ((3 - (N x).card) * (8 + (3 - (N x).card))) +
          (∑ c ∈ S, ∑ d ∈ S, wedge N x c d) + (∑ c ∈ S, ∑ d ∈ S, pay N c x d) := by
    have bound := deg x hx
    by_cases h : (N x).card = 3
    · have := pay_le sym x
      rw [h]
      omega
    have zero : (∑ c ∈ S, ∑ d ∈ S, pay N x c d) = 0 := by simp [pay, h]
    rw [zero]
    by_cases two : (N x).card = 2
    · rw [two]
      by_cases op : closed N x
      · have := tight_two sub off sym deg no x hx ⟨two, op⟩
        omega
      have := open_pair sub sym x hx op
      omega
    have : (N x).card = 0 ∨ (N x).card = 1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> omega
  have total := sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← distribute, ← distribute,
    sum_comm (f := fun x c => ∑ d ∈ S, pay N c x d)] at total
  exact Nat.le_of_add_le_add_right total

end Rainbow
open Rainbow

/-- When no triangle forms a component the weight estimate holds at any size. -/
theorem rainbow_no_three
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (no : ¬ ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  rw [wedge_sum sub sym]
  exact no_three sub off sym deg no

/-- Remove the two complete components. The triangle uses three units of
deficit, leaving at most three on the five remaining vertices. -/
theorem rainbow_blocks (S : Finset V) (N : V → Finset V)
    (size : S.card = 12) (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6)
    (four : ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ ∀ a ∈ K, insert a (N a) = K)
    (three : ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  obtain ⟨A, sa, ca, fa⟩ := four
  obtain ⟨B, sb, cb, fb⟩ := three
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun x ha hb => ?_
    have eq := (fa x ha).symm.trans (fb x hb)
    rw [eq, cb] at ca
    contradiction
  let R := S \ (A ∪ B)
  have sr : R ⊆ S := sdiff_subset
  have nr : R.card = 5 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (union_subset sa sb), size, card_union_of_disjoint dis, ca, cb]
  have closed (x) (hx : x ∈ R) : N x ⊆ R := by
    intro y hy
    have ys := sub x (sr hx) hy
    have xy := (sym x (sr hx) y ys).mp hy
    refine mem_sdiff.mpr ⟨ys, fun h => (mem_sdiff.mp hx).2 ?_⟩
    have mem : x ∈ insert y (N y) := mem_insert_of_mem xy
    rcases mem_union.mp h with ha | hb
    · rw [fa y ha] at mem
      exact mem_union_left _ mem
    · rw [fb y hb] at mem
      exact mem_union_right _ mem
  have bound := rainbow_five_bound R N nr closed (fun c hc => off c (sr hc))
    (fun c hc d hd => sym c (sr hc) d (sr hd)) (fun c hc => deg c (sr hc))
  have partition (f : ℕ → ℕ) :
      (∑ c ∈ S, f (3 - (N c).card)) =
        (∑ c ∈ R, f (3 - (N c).card)) + (4 * f 0 + 3 * f 1) := by
    have zero (x) (hx : x ∈ A) : f (3 - (N x).card) = f 0 := by
      have h := congrArg Finset.card (fa x hx)
      rw [card_insert_of_notMem (off x (sa hx)), ca] at h
      rw [show 3 - (N x).card = 0 by omega]
    have one (x) (hx : x ∈ B) : f (3 - (N x).card) = f 1 := by
      have h := congrArg Finset.card (fb x hx)
      rw [card_insert_of_notMem (off x (sb hx)), cb] at h
      rw [show 3 - (N x).card = 1 by omega]
    rw [← sum_sdiff (union_subset sa sb), sum_union dis, sum_const_nat zero,
      sum_const_nat one, ca, cb]
  let w (c d : V) := if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0
  have mono : (∑ c ∈ R, ∑ d ∈ R, w c d) ≤ ∑ c ∈ S, ∑ d ∈ S, w c d := by
    refine le_trans ?_ (sum_le_sum_of_subset sr)
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sr
  have mass := partition (fun x => x)
  have weights := partition (fun x => x * (8 + x))
  unfold w at mono
  omega

/-- For twelve vertices with small deficit, the same estimate holds
even in the presence of an isolated triangle. -/
theorem rainbow_small_pair (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
      (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0) := by
  by_cases four : ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ ∀ a ∈ K, insert a (N a) = K
  · by_cases three : ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K
    · exact rainbow_blocks S N size sub off sym deg small four three
    exact rainbow_no_three sub off sym deg three
  rw [wedge_sum sub sym]
  exact no_four size sub off sym deg small four

end WildFour
