import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Avoiding an ordinary vertex

The fifteen vertices in this file are ordinary. The root is implicit.
The multiplicity w a b c counts colours pairing the root and a,b,c.
The interpretation of the extension slots is given in structure.md.
-/

namespace WildStructure
open Finset

variable {V : Type*} [DecidableEq V]

/-- Four-element blocks, identical at each of their elements, tile the domain. -/
theorem fourBlocks (U : Finset V) (B : V → Finset V)
    (size : ∀ a ∈ U, (B a).card = 4)
    (self : ∀ a ∈ U, a ∈ B a)
    (same : ∀ a ∈ U, ∀ b ∈ B a, b ∈ U ∧ B a = B b) :
    4 ∣ U.card := by
  have fibre (s : Finset V) (hs : s ∈ U.image B) :
      (U.filter (fun x => B x = s)).card = 4 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    have eq : U.filter (fun x => B x = B a) = B a := by
      ext x
      rw [mem_filter]
      exact ⟨fun ⟨hx, e⟩ => e ▸ self x hx,
        fun h => ⟨(same a ha x h).1, (same a ha x h).2.symm⟩⟩
    rw [eq, size a ha]
  refine ⟨(U.image B).card, ?_⟩
  have eq := sum_fiberwise_of_maps_to (s := U) (t := U.image B)
    (g := B) (fun x hx => mem_image_of_mem B hx) (fun _ => (1 : ℕ))
  simpa [sum_congr rfl fibre, Nat.mul_comm] using eq.symm

section Link
variable [Fintype V]

/-- There is a rainbow four-set containing an edge of the link at p
such that some exterior vertex receives at least two extension slots.
Only the ternary multiplicities and their three-per-pair law are used. -/
theorem repeatedSlot (p : V) (size : Fintype.card V = 15)
    (w : V → V → V → ℕ)
    (swap : ∀ a b c, w a b c = w b a c)
    (flip : ∀ a b c, w a b c = w a c b)
    (diag : ∀ a b, w a b a = 0)
    (mass : ∀ a b, a ≠ b → ∑ c, w a b c = 3) :
    ∃ a b c x, a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      0 < w a b p ∧ w a b c = 0 ∧ 1 < w a b x + w a c x := by
  let L (a b : V) := univ.filter (fun c => 0 < w a b c)
  have mem (a b c : V) : c ∈ L a b ↔ 0 < w a b c := by simp [L]
  have off (a b : V) : a ∉ L a b := by simp [mem, diag]
  have symm (a b : V) : L a b = L b a := by
    ext c
    rw [mem, mem, swap a b]
  have other (a b : V) : b ∉ L a b := by rw [symm a b]; exact off b a
  have link (a b c : V) : c ∈ L a b ↔ b ∈ L a c := by rw [mem, mem, flip a b]
  have sumL (a b : V) (ab : a ≠ b) : ∑ c ∈ L a b, w a b c = 3 := by
    unfold L
    rw [sum_filter_of_ne (fun _ _ hn => Nat.pos_of_ne_zero hn), mass a b ab]
  have upper (a b : V) (ab : a ≠ b) : (L a b).card ≤ 3 := by
    have le := sum_le_sum (s := L a b) (f := fun _ => 1) (g := w a b)
      (fun c hc => (mem a b c).mp hc)
    simpa [sumL a b ab] using le
  have full (a b : V) (ab : a ≠ b) (bound : ∀ c, w a b c ≤ 1) :
      (L a b).card = 3 := by
    apply Nat.le_antisymm (upper a b ab)
    have le := sum_le_sum (s := L a b) (fun c _ => bound c)
    simpa [sumL a b ab] using le
  by_contra fail
  have tight (a b c : V) (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (edge : p ∈ L a b) (clear : c ∉ L a b) (x : V) :
      w a b x + w a c x ≤ 1 := by
    have zero := Nat.eq_zero_of_not_pos (mt (mem a b c).mpr clear)
    exact Nat.le_of_not_gt fun big =>
      fail ⟨a, b, c, x, ha, hb, hc, ab, ac, bc, (mem a b p).mp edge, zero, big⟩

  -- A pair adjacent in the link has three distinct closure points.
  have simple (a b : V) (ha : a ≠ p) (hb : b ≠ p) (ab : a ≠ b)
      (edge : p ∈ L a b) (x : V) : w a b x ≤ 1 := by
    have small := upper a b ab
    have lt : (insert a (insert b (L a b))).card < (univ : Finset V).card := by
      rw [card_univ, size]
      have := card_insert_le b (L a b)
      have := card_insert_le a (insert b (L a b))
      omega
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert, not_or] at hc
    have cp : c ≠ p := by rintro rfl; exact hc.2.2 edge
    exact (Nat.le_add_right _ _).trans
      (tight a b c ha hb cp ab (Ne.symm hc.1) (Ne.symm hc.2.1) edge hc.2.2 x)
  have cubic (a : V) (ha : a ≠ p) : (L a p).card = 3 := by
    apply full a p ha
    intro b
    by_cases hb : b ∈ L a p
    · have ba : b ≠ a := by rintro rfl; exact off b p hb
      have bp : b ≠ p := by rintro rfl; exact other a b hb
      rw [flip a p b]
      exact simple a b ha bp ba.symm ((link a p b).mp hb) p
    · exact Nat.le_of_not_gt fun h =>
        hb ((mem a p b).mpr (lt_trans Nat.zero_lt_one h))

  -- If a nonadjacent pair's support fails to contain all three
  -- neighbours of a, use a missing neighbour to force unit weights.
  have distinct (a b : V) (ha : a ≠ p) (hb : b ≠ p) (ab : a ≠ b) :
      (L a b).card = 3 := by
    by_cases edge : p ∈ L a b
    · exact full a b ab (simple a b ha hb ab edge)
    by_cases sub : L a p ⊆ L a b
    · exact Nat.le_antisymm (upper a b ab) ((cubic a ha).symm.le.trans (card_le_card sub))
    obtain ⟨c, hc, clear⟩ := not_subset.mp sub
    have ca : c ≠ a := by rintro rfl; exact off c p hc
    have cp : c ≠ p := by rintro rfl; exact other a c hc
    have cb : c ≠ b := by rintro rfl; exact edge ((link a p c).mp hc)
    apply full a b ab
    intro x
    exact (Nat.le_add_left _ _).trans
      (tight a c b ha cp hb ca.symm ab cb ((link a p c).mp hc)
        (mt (link a c b).mp clear) x)

  -- Along an edge ab, the two other closure points are precisely
  -- the two neighbours of a other than b.
  have neighbours (a b : V) (ha : a ≠ p) (hb : b ≠ p) (ab : a ≠ b)
      (edge : p ∈ L a b) : insert b ((L a b).erase p) = L a p := by
    apply eq_of_subset_of_card_le
    · intro c hc
      rcases mem_insert.mp hc with rfl | h
      · exact (link a c p).mp edge
      obtain ⟨cp, hcab⟩ := mem_erase.mp h
      have ca : c ≠ a := by rintro rfl; exact off c b hcab
      have cb : c ≠ b := by rintro rfl; exact other a c hcab
      have eq : L a c = insert b ((L a b).erase c) := by
        apply eq_of_subset_of_card_le
        · intro d hd
          by_cases db : d = b
          · exact mem_insert.mpr (.inl db)
          have dc : d ≠ c := by rintro rfl; exact other a d hd
          apply mem_insert.mpr
          right
          apply mem_erase.mpr
          refine ⟨dc, ?_⟩
          by_contra clear
          have da : d ≠ a := by rintro rfl; exact off d c hd
          have dp : d ≠ p := by rintro rfl; exact clear edge
          have bound := tight a b d ha hb dp ab da.symm (Ne.symm db) edge clear c
          have left := (mem a b c).mp hcab
          have right := (mem a d c).mp ((link a c d).mp hd)
          omega
        · have le := card_insert_le b ((L a b).erase c)
          rw [card_erase_of_mem hcab, distinct a b ha hb ab] at le
          rw [distinct a c ha cp ca.symm]
          exact le
      apply (link a p c).mpr
      rw [eq]
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨cp.symm, edge⟩))
    · have miss : b ∉ (L a b).erase p := fun h => other a b (mem_erase.mp h).2
      rw [cubic a ha, card_insert_of_notMem miss, card_erase_of_mem edge,
          distinct a b ha hb ab]
  let B (a : V) := insert a (L a p)
  have div : 4 ∣ (univ.erase p).card := by
    apply fourBlocks _ B
    · intro a ha
      unfold B
      rw [card_insert_of_notMem (off a p), cubic a (mem_erase.mp ha).1]
    · intro a _
      exact mem_insert_self _ _
    · intro a ha b h
      rcases mem_insert.mp h with rfl | edge
      · exact ⟨ha, rfl⟩
      have ap := (mem_erase.mp ha).1
      have bp : b ≠ p := by rintro rfl; exact other a b edge
      have ba : b ≠ a := by rintro rfl; exact off b p edge
      have e := (link a p b).mp edge
      unfold B
      refine ⟨mem_erase.mpr ⟨bp, mem_univ _⟩, ?_⟩
      rw [← neighbours a b ap bp ba.symm e,
          ← neighbours b a bp ap ba (by rw [symm b a]; exact e),
          symm b a, insert_comm]
  rw [card_erase_of_mem (mem_univ p), card_univ, size] at div
  exact (by decide : ¬4 ∣ 15 - 1) div

/-- The extension count may also include coincidences of ordinary edges.
The witness y completes a rainbow five-set on which adding p repeats a colour. -/
theorem rainbowAvoid (p : V) (size : Fintype.card V = 15)
    (w : V → V → V → ℕ)
    (swap : ∀ a b c, w a b c = w b a c)
    (flip : ∀ a b c, w a b c = w a c b)
    (diag : ∀ a b, w a b a = 0)
    (mass : ∀ a b, a ≠ b → ∑ c, w a b c = 3)
    (cost : V → V → V → V → ℕ)
    (slots : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → w a b c = 0 →
      ∑ x ∈ (univ \ {a,b,c}), cost a b c x = 12)
    (marks : ∀ a b c x, w a b c = 0 → w a b x + w a c x ≤ cost a b c x) :
    ∃ a b c y, a ≠ p ∧ b ≠ p ∧ c ≠ p ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      0 < w a b p ∧ w a b c = 0 ∧ y ∉ ({a,b,c,p} : Finset V) ∧ cost a b c y = 0 := by
  obtain ⟨a, b, c, x, ap, bp, cp, ab, ac, bc, edge, clear, many⟩ :=
    repeatedSlot p size w swap flip diag mass
  let W : Finset V := univ \ {a,b,c}
  have hW : W.card = 12 := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size,
      card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have hx : x ∈ W := by
    simp only [W, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · simp [diag] at many
    · rw [swap a x x, diag, flip a c x, clear] at many
      contradiction
    · rw [clear, swap a x x, diag] at many
      contradiction
  by_contra fail
  have positive (y : V) (hy : y ∈ W) : 1 ≤ cost a b c y := by
    by_cases yp : y = p
    · subst y
      have h := marks a b c p clear
      omega
    have out := (mem_sdiff.mp hy).2
    have ne : y ∉ ({a,b,c,p} : Finset V) := by
      simp only [mem_insert, mem_singleton] at out ⊢
      tauto
    exact Nat.pos_of_ne_zero fun low =>
      fail ⟨a, b, c, y, ap, bp, cp, ab, ac, bc, edge, clear, ne, low⟩
  have bad := sum_lt_sum positive ⟨x, hx, many.trans_le (marks a b c x clear)⟩
  simp [hW] at bad
  exact Nat.lt_irrefl 12 (bad.trans_eq (slots a b c ab ac bc clear))

end Link

/-- Each absent colour occurs at five exterior vertices. At most
four of the resulting 25 uses are at the excluded point. -/
theorem coreAvoid (U : Finset V) (p : V) (hp : p ∈ U) (n : U.card = 11)
    (used : V → ℕ) (limited : used p ≤ 4) (total : ∑ x ∈ U, used x = 25) :
    ∃ x ∈ U, x ≠ p ∧ 3 ≤ used x := by
  by_contra h
  have small (x : V) (hx : x ∈ U.erase p) : used x ≤ 2 := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    exact Nat.le_of_not_gt fun big => h ⟨x, mem, ne, big⟩
  have bound := sum_le_sum small
  have eq := sum_erase_add U used hp
  simp [card_erase_of_mem hp, n] at bound
  omega

/-- A local result retaining at least three core points yields two
overlapping starts. Avoidance of a common point supplies the third. -/
theorem threeStarts (starts : Finset (Finset V)) (core valid : Finset V)
    (size : core.card = 5) (many : 6 ≤ valid.card)
    (five : ∀ t ⊆ valid, t.card = 5 → ∃ s ∈ starts,
      3 ≤ (s ∩ core).card ∧ (s \ core).Nonempty ∧ s \ core ⊆ t)
    (avoid : ∀ p ∈ core, ∃ u ∈ starts, p ∉ u) :
    3 ≤ starts.card := by
  obtain ⟨t, sub, n⟩ := exists_subset_card_eq (show 5 ≤ valid.card by omega)
  obtain ⟨a, ha, ca, ⟨x, hx⟩, inside⟩ := five t sub n
  have rem : 5 ≤ (valid.erase x).card := by
    rw [card_erase_of_mem (sub (inside hx))]
    omega
  obtain ⟨s, ss, ns⟩ := exists_subset_card_eq rem
  obtain ⟨b, hb, cb, _, away⟩ := five s (ss.trans (erase_subset x valid)) ns
  have ne : a ≠ b := by
    rintro rfl
    exact notMem_erase _ _ (ss (away hx))
  have h := card_union_add_card_inter (a ∩ core) (b ∩ core)
  have le := card_le_card (union_subset
    (inter_subset_right (s₁ := a) (s₂ := core)) (inter_subset_right (s₁ := b)))
  obtain ⟨p, hp⟩ := card_pos.mp
    (show 0 < ((a ∩ core) ∩ (b ∩ core)).card by omega)
  obtain ⟨pa, pc⟩ := mem_inter.mp (mem_inter.mp hp).1
  have pb := (mem_inter.mp (mem_inter.mp hp).2).1
  obtain ⟨c, hc, miss⟩ := avoid p pc
  have ac : a ≠ c := by rintro rfl; exact miss pa
  have bc : b ≠ c := by rintro rfl; exact miss pb
  have bound := card_le_card (show ({a,b,c} : Finset (Finset V)) ⊆ starts by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [ne, ac]), card_pair bc] at bound
  exact bound

/-- With as many slots as points, the untouched points outnumber or
tie any set whose members each receive at least two slots. -/
theorem slotSurplus (U overlap : Finset V) (f : V → ℕ)
    (inside : overlap ⊆ U) (total : ∑ v ∈ U, f v = U.card)
    (twice : ∀ v ∈ overlap, 2 ≤ f v) :
    overlap.card ≤ (U.filter (fun v => f v = 0)).card := by
  have bound (v : V) (_ : v ∈ U) :
      1 + (if v ∈ overlap then 1 else 0) ≤ f v + (if f v = 0 then 1 else 0) := by
    by_cases h : v ∈ overlap
    · have := twice v h
      split_ifs <;> omega
    · simp only [ite_eq_right h]
      split <;> omega
  have sum := sum_le_sum bound
  rw [sum_add_distrib, sum_add_distrib, total, ← sum_filter, ← sum_filter] at sum
  have eq : U.filter (· ∈ overlap) = overlap := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨inside h, h⟩⟩
  simpa [eq] using sum

/-- With n vertices after deleting the complete four-vertex components,
u isolated triangles and d pairs of triangles sharing an edge. -/
theorem residual (n u d r : ℕ) (size : (n = 10 ∧ u + 2 * d ≤ 2) ∨ n = 14)
    (packing : 3 * u + 4 * d ≤ n) (paths : 3 * n ≤ 3 * (u + 2 * d) + 3 * r) :
    8 ≤ r := by omega

/-- Two productive extensions of the same rooted rainbow five-set.
Each supplies an intersection of at least three ordinary vertices.
Two different pairwise intersections would have to be disjoint in the
absence of a common point. Thus the rainbow set recovers the intersection. -/
theorem recover (R D E : Finset V) (x u v : V)
    (card : R.card = 4) (hx : x ∈ R) (ne : u ≠ v)
    (hd : 3 ≤ D.card) (he : 3 ≤ E.card)
    (dx : x ∉ D) (ex : x ∉ E)
    (ds : D ⊆ insert u R) (es : E ⊆ insert v R)
    (different : D ≠ E → Disjoint D E) :
    R = insert x D := by
  have same : D = E := by
    by_contra h
    have sm : D ∪ E ⊆ insert u (insert v (R.erase x)) := by
      intro a ha
      rcases mem_union.mp ha with ad | ae
      · rcases mem_insert.mp (ds ad) with rfl | ar
        · exact mem_insert_self _ _
        · have ax : a ≠ x := by rintro rfl; exact dx ad
          exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_erase.mpr ⟨ax, ar⟩))))
      · rcases mem_insert.mp (es ae) with rfl | ar
        · exact mem_insert.mpr (.inr (mem_insert_self _ _))
        · have ax : a ≠ x := by rintro rfl; exact ex ae
          exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_erase.mpr ⟨ax, ar⟩))))
    have le := card_le_card sm
    rw [card_union_of_disjoint (different h)] at le
    have one := card_insert_le v (R.erase x)
    have two := card_insert_le u (insert v (R.erase x))
    rw [card_erase_of_mem hx] at one
    omega
  subst E
  have sub : D ⊆ R := by
    intro a ha
    rcases mem_insert.mp (ds ha) with rfl | ar
    · exact (mem_insert.mp (es ha)).resolve_left ne
    · exact ar
  exact (eq_of_subset_of_card_le (insert_subset hx sub)
    (by rw [card_insert_of_notMem dx]; omega)).symm

/- For a ten-vertex residual graph, encode the edge ij (i < j)
as the number 10i + j. Each row prices pairwise incompatible
nonedges by their numbers of common neighbours. -/
def adjacent (es : List Nat) (i j : Nat) : Bool :=
  es.contains (10 * min i j + max i j)

def checkRow (es ps : List Nat) (target : Nat) : Bool :=
  let vertices := List.range 10
  let edge := adjacent es
  let valid := fun (xs : List Nat) =>
    xs.eraseDups.length == xs.length && xs.all fun x => x < 100 && x / 10 < x % 10
  let weight := fun p =>
    (vertices.filter fun v => edge (p / 10) v && edge (p % 10) v).length
  let incompatible := fun (p q : Nat) =>
    let a := p / 10
    let b := p % 10
    let c := q / 10
    let d := q % 10
    p == q || ((a != c || edge b d) && (a != d || edge b c) &&
               (b != c || edge a d) && (b != d || edge a c))
  valid es && valid ps && (vertices.all fun v => (vertices.filter (edge v)).length == 3) &&
    (ps.all fun p => !es.contains p && ps.all (incompatible p)) &&
    (ps.map weight).sum == target

set_option maxHeartbeats 2000000 in
theorem tenVertices :
    (checkRow [1,2,3,12,13,24,34,45,56,57,68,69,78,79,89]
       [4,14,23,58,59,67] 14 &&
     checkRow [1,2,3,12,13,24,35,45,46,57,68,69,78,79,89]
       [4,5,14,15,23,25,34,67] 10 &&
     checkRow [1,2,3,12,13,24,35,46,47,56,58,69,78,79,89]
       [5,15,23,48,49,67,68] 11 &&
     checkRow [1,2,3,12,13,24,35,46,47,58,59,67,68,79,89]
       [5,15,23,48,49,69,78] 10 &&
     checkRow [1,2,9,12,14,27,34,35,39,45,58,67,68,69,78]
       [7,17,24,36,38,56,59,89] 8) = true := by decide +kernel

end WildStructure
