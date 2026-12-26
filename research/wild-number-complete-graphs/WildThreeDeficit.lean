import WildThreeBlocks

/-!
# Ordered nonedge deficit for counting rainbow five-sets

The two endpoint deficits and the number of common neighbors add up to
the deficit of a nonedge. Count common neighbors as ordered open wedges.
For total degree deficit at most six, we need two wedge units for each
degree-two vertex. A triangle component and a four-clique component
together are treated separately on the five remaining vertices.
-/

namespace WildThree
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {S : Finset V} {N : V → Finset V}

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

private def shared (N : V → Finset V) (c d : V) : ℕ :=
  if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0

private theorem small_deficit (size : S.card = 12)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6) :
    20 * (∑ c ∈ S, (3 - (N c).card)) ≤
      2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
          ∑ c ∈ S, ∑ d ∈ S, shared N c d := by
  unfold shared
  by_cases four : ∃ K : Finset V, K ⊆ S ∧ K.card = 4 ∧ ∀ a ∈ K, insert a (N a) = K
  · by_cases three : ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K
    · exact rainbow_blocks S N size sub off sym deg small four three
    rw [wedge_sum sub sym]
    exact no_three sub off sym deg three
  rw [wedge_sum sub sym]
  exact no_four size sub off sym deg small four

end Rainbow
open Rainbow

/-- Ordered nonedge inequality. If total degree deficit D is at least
seven, the endpoint contribution alone suffices. For smaller deficits
we use the sharper bound, including the common neighbors. -/
theorem rainbow_deficit (S : Finset V) (N : V → Finset V) (e : ℕ)
    (size : S.card = 12) (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (loss : 6 ≤ 2*e + ∑ c ∈ S, (3 - (N c).card)) :
    (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 1 else 0) + 18 ≤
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
  have endpoint (c : V) (hc : c ∈ S) :
      (∑ d ∈ S, F c d) = (3 - (N c).card) * (8 + (3 - (N c).card)) := by
    unfold F
    rw [← sum_filter, sum_const_nat (m := 3 - (N c).card) (fun _ _ => rfl),
      row_count size sub off deg c hc, Nat.mul_comm]
  rw [sum_congr rfl endpoint]
  by_cases small : (∑ c ∈ S, (3 - (N c).card)) ≤ 6
  · have := small_deficit size sub off sym deg small
    omega
  have nine (c : V) (hc : c ∈ S) :
      9 * (3 - (N c).card) ≤ (3 - (N c).card) * (8 + (3 - (N c).card)) := by
    have := deg c hc
    have : (N c).card = 0 ∨ (N c).card = 1 ∨ (N c).card = 2 ∨ (N c).card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have enough := sum_le_sum nine
  rw [← distribute] at enough
  omega

end WildThree
